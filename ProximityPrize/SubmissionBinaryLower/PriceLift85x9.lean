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
namespace ProximityPrize.SubmissionBinaryLower.uga.Frame
open Lean (RArray)
open FQ RationalRows
set_option maxRecDepth 25000
set_option maxHeartbeats 240000000
open ube.ubf

private abbrev T0 (g:ℤ) (z:Site74) (d:Line53):=d.total g z.db (2*z.dt+z.du) z.back z.dt z.x14 ((z.x18-z.x19)/2) z.x10 (z.x17+z.x15-z.x19) (z.x15-2*z.x19) (z.x4+z.x5) z.x5 z.x6 (z.x8-z.x27) z.joint z.cr z.xr z.sr
theorem uAgK (z:Site74) (pay:∀ (d:Line53),ub6 .f 256 d → 0≤T0 256 z d):F836 z:=by
 have h:=pay ⟨5377524355,4688302098,-4494790355,1685645624,2000109753,-1225241017,-628599599,0,642997997,120,0,200,-1471312558,10,99912358,0,35722111⟩ ⟨by decide,by decide,by decide,(uAjm (P:=256) (by decide))⟩
 dsimp only [F836,holds,coords,R836,qval,coord]
 norm_num [Line53.total,Line53.offset] at h
 linear_combination (2:ℚ)*h
theorem uAyY (z:Site74) (pay:∀ (d:Line53),ub6 .f 512 d → 0≤T0 512 z d):F837 z:=by
 have h:=pay ⟨5377524355,4688302098,-4494790355,1685645624,2000109753,-1225241017,-628599599,0,642997997,120,0,200,-1471312558,10,99912358,0,35722111⟩ ⟨by decide,by decide,by decide,(uAjm (P:=512) (by decide))⟩
 dsimp only [F837,holds,coords,R837,qval,coord]
 norm_num [Line53.total,Line53.offset] at h
 linear_combination (2:ℚ)*h
theorem uCLr (z:Site74) (pay:∀ (d:Line53),ub6 .a 32 d → 0≤T0 32 z d):F838 z:=by
 have h:=pay ⟨5548128364,4773474819,-4592918645,1879380069,1879380069,-1586109066,-361883794,161005149,1206736997,5000,0,6000,-1782827109,579233858,83687178,0,96538960⟩ ⟨by decide,by decide,by decide,uCgW⟩
 dsimp only [F838,holds,coords,R838,qval,coord]
 norm_num [Line53.total,Line53.offset] at h
 linear_combination (2:ℚ)*h
theorem uCLs (z:Site74) (pay:∀ (d:Line53),ub6 .even 128 d → 0≤T0 128 z d):F839 z:=by
 have h:=pay ⟨9170945234,4130241303,-6155168893,2475753207,1788544950,-584855471,-2430304100,-181801621,596326042,5000,0,1800000006000,6000,0,0,0,0⟩ ⟨by decide,by decide,by decide,⟨by decide,by decide,uCRF⟩⟩
 dsimp only [F839,holds,coords,R839,qval,coord]
 norm_num [Line53.total,Line53.offset] at h
 linear_combination (2:ℚ)*h
theorem uCLt (z:Site74) (pay:∀ (d:Line53),ub6 .even 256 d → 0≤T0 256 z d):F839 z:=by
 have h:=pay ⟨9170945234,4130241303,-6155168893,2475753207,1788544950,-584855471,-2430304100,-181801621,596326042,5000,0,1800000006000,6000,0,0,0,0⟩ ⟨by decide,by decide,by decide,⟨by decide,by decide,uCRG⟩⟩
 dsimp only [F839,holds,coords,R839,qval,coord]
 norm_num [Line53.total,Line53.offset] at h
 linear_combination (2:ℚ)*h
theorem uCLu (z:Site74) (pay:∀ (d:Line53),ub6 .even 512 d → 0≤T0 512 z d):F839 z:=by
 have h:=pay ⟨9170945234,4130241303,-6155168893,2475753207,1788544950,-584855471,-2430304100,-181801621,596326042,5000,0,1800000006000,6000,0,0,0,0⟩ ⟨by decide,by decide,by decide,⟨by decide,by decide,uCRH⟩⟩
 dsimp only [F839,holds,coords,R839,qval,coord]
 norm_num [Line53.total,Line53.offset] at h
 linear_combination (2:ℚ)*h
theorem uAyZ (z:Site74) (pay:∀ (d:Line53),ub6 .even 1024 d → 0≤T0 1024 z d):F840 z:=by
 have h:=pay ⟨7114500519,5556563966,-5346388494,2499867070,1875515905,-3127882890,-2499249947,0,623132920,5000,0,6000,6000,0,0,0,0⟩ ⟨by decide,by decide,by decide,⟨by decide,by decide,uCgd⟩⟩
 dsimp only [F840,holds,coords,R840,qval,coord]
 norm_num [Line53.total,Line53.offset] at h
 linear_combination (2:ℚ)*h
theorem uAya (z:Site74) (pay:∀ (d:Line53),ub6 .even 256 d → 0≤T0 256 z d):F841 z:=by
 have h:=pay ⟨7133957697,5566291351,-5355747953,2519177770,1863849177,-642340097,-2506189075,0,629351603,120,0,200,200,0,0,0,0⟩ ⟨by decide,by decide,by decide,⟨by decide,by decide,uCgc⟩⟩
 dsimp only [F841,holds,coords,R841,qval,coord]
 norm_num [Line53.total,Line53.offset] at h
 linear_combination (2:ℚ)*h
theorem uAyb (z:Site74) (pay:∀ (d:Line53),ub6 .p 16 d → 0≤T0 16 z d):F842 z:=by
 have h:=pay ⟨5944339829,5944339829,-5395520094,1905129942,2625802761,-1413420126,-1290702487,227329968,333246026,5000,36952774,252056128,-1431196006,100,153868385,0,135954744⟩ ⟨by decide,by decide,by decide,uCgO⟩
 dsimp only [F842,holds,coords,R842,qval,coord]
 norm_num [Line53.total,Line53.offset] at h
 linear_combination (2:ℚ)*h
theorem uAgL (z:Site74) (pay:∀ (d:Line53),ub6 .p 64 d → 0≤T0 64 z d):F843 z:=by
 have h:=pay ⟨11569623253,784813127,-10210967464,2498004044,2607481588,-5105485232,-1797455892,0,316535647,7402002839,0,50000000200,-1103804826,101663167,18848923,73186942,134808085⟩ ⟨by decide,by decide,by decide,uCRf⟩
 dsimp only [F843,holds,coords,R843,qval,coord]
 norm_num [Line53.total,Line53.offset] at h
 linear_combination (2:ℚ)*h
theorem uCLv (z:Site74) (pay:∀ (d:Line53),ub6 .f 64 d → 0≤T0 64 z d):F844 z:=by
 have h:=pay ⟨11569623253,784813127,-10210967464,2379629865,2725855767,-5105485232,-986428309,0,884747110,6667260352,0,50000000200,-1923385771,10,112201864,0,49152617⟩ ⟨by decide,by decide,by decide,uCRe⟩
 dsimp only [F844,holds,coords,R844,qval,coord]
 norm_num [Line53.total,Line53.offset] at h
 linear_combination (2:ℚ)*h
theorem uAgM (z:Site74) (pay:∀ (d:Line53),ub6 .p 32 d → 0≤T0 32 z d):F845 z:=by
 have h:=pay ⟨11603378527,801690764,-10210967464,2589478744,2516006888,-5105485232,-1718838845,0,318592034,6996732661,0,20000000200,-1225842646,316709592,85007750,19747575,137761520⟩ ⟨by decide,by decide,by decide,uCgp⟩
 dsimp only [F845,holds,coords,R845,qval,coord]
 norm_num [Line53.total,Line53.offset] at h
 linear_combination (2:ℚ)*h
theorem uAyc (z:Site74) (pay:∀ (d:Line53),ub6 .even 512 d → 0≤T0 512 z d):F846 z:=by
 have h:=pay ⟨5366206415,3000,-6332539600,1392582201,3482726670,-4875308471,-3024158158,0,1173007845,40000000120,205723773,213138988,200,0,0,0,0⟩ ⟨by decide,by decide,by decide,⟨by decide,by decide,uCgz⟩⟩
 dsimp only [F846,holds,coords,R846,qval,coord]
 norm_num [Line53.total,Line53.offset] at h
 linear_combination (2:ℚ)*h
theorem uAT1 (z:Site74) (pay:∀ (d:Line53),ub6 .f 32 d → 0≤T0 32 z d):F847 z:=by
 have h:=pay ⟨11601606892,799835369,-10142051567,2499618374,2571409309,6642918915,-1117701023,785945816,682660580,120,0,200,-1919878594,10,195527790,0,37925588⟩ ⟨by decide,by decide,by decide,uCgn⟩
 dsimp only [F847,holds,coords,R847,qval,coord]
 norm_num [Line53.total,Line53.offset] at h
 linear_combination (2:ℚ)*h
theorem uAT2 (z:Site74) (pay:∀ (d:Line53) (C:ℤ),udV .aux 16 d C → 0≤T0 16 z d+C*z.mix):F848 z:=by
 have h:=pay ⟨3592193596,3592193596,-9999999700,2576237525,2886862715,-5025968972,-1015955791,0,1238394327,6896875887,0,0,-2279354613,633772968,112256041,0,27322006⟩ (105628828) ⟨by decide,by decide,by decide,uB7s⟩
 dsimp only [F848,holds,coords,R848,qval,coord]
 norm_num [Line53.total,Line53.offset] at h
 linear_combination (2:ℚ)*h
theorem uAyd (z:Site74) (pay:∀ (d:Line53),ub6 .even 256 d → 0≤T0 256 z d):F849 z:=by
 have h:=pay ⟨13178993633,9279409746,-23098862985,6264242074,5285194778,-1845690659,-6709631641,193488184,1701811832,0,38243561,960,118381417,0,0,0,0⟩ ⟨by decide,by decide,by decide,⟨by decide,by decide,(uDCA (P:=256) (by decide))⟩⟩
 dsimp only [F849,holds,coords,R849,qval,coord]
 norm_num [Line53.total,Line53.offset] at h
 linear_combination (1:ℚ)*h
theorem uAgN (z:Site74) (pay:∀ (d:Line53),ub6 .f 16 d → 0≤T0 16 z d):F850 z:=by
 have h:=pay ⟨8665986809,7729226918,-7259613170,2234746599,3763566188,-5998296786,-1233505709,0,988963578,3848003699,109129969,865469566,-2368878315,100,180152921,0,54942421⟩ ⟨by decide,by decide,by decide,uChV⟩
 dsimp only [F850,holds,coords,R850,qval,coord]
 norm_num [Line53.total,Line53.offset] at h
 linear_combination (2:ℚ)*h
theorem uCLw (z:Site74) (pay:∀ (d:Line53),ub6 .p 64 d → 0≤T0 64 z d):F851 z:=by
 have h:=pay ⟨7284744809,3000,-13145795054,2862786722,3876555665,-6739341987,-2124628569,169855725,230870481,120,52013241,200,-1620938111,19207723139,44860150,66241922,220116717⟩ ⟨by decide,by decide,by decide,uD1j⟩
 dsimp only [F851,holds,coords,R851,qval,coord]
 norm_num [Line53.total,Line53.offset] at h
 linear_combination (2:ℚ)*h
theorem uAye (z:Site74) (pay:∀ (d:Line53),ub6 .g 128 d → 0≤T0 128 z d):F852 z:=by
 have h:=pay ⟨27444720445,8722361722,-13484026484,2997079796,3744950946,-6742014742,-1794504737,0,77465158,5000,0,100000006000,-1987180700,100,180212364,9358548,137584622⟩ ⟨by decide,by decide,by decide,uDBJ⟩
 dsimp only [F852,holds,coords,R852,qval,coord]
 norm_num [Line53.total,Line53.offset] at h
 linear_combination (2:ℚ)*h
theorem uCLx (z:Site74) (pay:∀ (d:Line53),ub6 .g 128 d → 0≤T0 128 z d):F853 z:=by
 have h:=pay ⟨27444720445,8722361722,-13484026484,3006147007,3735883735,-6742014742,-1820156420,0,99685925,5143361072,0,100000006000,-1993128635,100,180754846,9426358,137981797⟩ ⟨by decide,by decide,by decide,uDBI⟩
 dsimp only [F853,holds,coords,R853,qval,coord]
 norm_num [Line53.total,Line53.offset] at h
 linear_combination (2:ℚ)*h
theorem uAgO (z:Site74) (pay:∀ (d:Line53),ub6 .f 128 d → 0≤T0 128 z d):F854 z:=by
 have h:=pay ⟨4233361094,8692877693,-13484026484,3083557330,3658457812,-6742014742,-1149800964,0,1175932804,9093880470,0,418109641,-2691579329,10,182922881,0,65329600⟩ ⟨by decide,by decide,by decide,(uAjo (P:=128) (by decide))⟩
 dsimp only [F854,holds,coords,R854,qval,coord]
 norm_num [Line53.total,Line53.offset] at h
 linear_combination (2:ℚ)*h
theorem uAgP (z:Site74) (pay:∀ (d:Line53),ub6 .f 256 d → 0≤T0 256 z d):F855 z:=by
 have h:=pay ⟨4233361094,8692877693,-13484026484,3083557330,3658457812,-6742014742,-1149800964,0,1175932804,9093880470,0,418109641,-2691579329,10,182922881,0,65329600⟩ ⟨by decide,by decide,by decide,(uAjo (P:=256) (by decide))⟩
 dsimp only [F855,holds,coords,R855,qval,coord]
 norm_num [Line53.total,Line53.offset] at h
 linear_combination (2:ℚ)*h
theorem uAgQ (z:Site74) (pay:∀ (d:Line53),ub6 .f 1024 d → 0≤T0 1024 z d):F856 z:=by
 have h:=pay ⟨4233361094,8692877693,-13484026484,3083557330,3658457812,-6742014742,-1149800964,0,1175932804,9093880470,0,418109641,-2691579329,10,182922881,0,65329600⟩ ⟨by decide,by decide,by decide,(uAjo (P:=1024) (by decide))⟩
 dsimp only [F856,holds,coords,R856,qval,coord]
 norm_num [Line53.total,Line53.offset] at h
 linear_combination (2:ℚ)*h
theorem uCLy (z:Site74) (pay:∀ (d:Line53),ub6 .even 64 d → 0≤T0 64 z d):F857 z:=by
 have h:=pay ⟨43166142909,15793429186,-21165737236,7905994172,5950377656,-9982261912,-7887432214,0,1918493000,1498204654,0,50000000200,200,0,0,0,0⟩ ⟨by decide,by decide,by decide,⟨by decide,by decide,uCRd⟩⟩
 dsimp only [F857,holds,coords,R857,qval,coord]
 norm_num [Line53.total,Line53.offset] at h
 linear_combination (1:ℚ)*h
theorem uCLz (z:Site74) (pay:∀ (d:Line53),ub6 .even 32 d → 0≤T0 32 z d):F858 z:=by
 have h:=pay ⟨10442324946,844254363,-13936585837,4285009282,3111238354,-985119457,-4195692889,662329053,937701534,120,47853748,200,38291538,0,0,0,0⟩ ⟨by decide,by decide,by decide,⟨by decide,by decide,uD1i⟩⟩
 dsimp only [F858,holds,coords,R858,qval,coord]
 norm_num [Line53.total,Line53.offset] at h
 linear_combination (2:ℚ)*h
theorem uAgR (z:Site74) (pay:∀ (d:Line53),ub6 .f 128 d → 0≤T0 128 z d):F859 z:=by
 have h:=pay ⟨6303629368,4733421882,-15039093880,3383300220,4147641493,-5840605311,-1327324355,0,1289531002,3312955932,0,2960,-2927359912,2120,191274374,0,72727795⟩ ⟨by decide,by decide,by decide,(uAHW (P:=128) (by decide))⟩
 dsimp only [F859,holds,coords,R859,qval,coord]
 norm_num [Line53.total,Line53.offset] at h
 linear_combination (2:ℚ)*h
theorem uAyf (z:Site74) (pay:∀ (d:Line53),ub6 .f 256 d → 0≤T0 256 z d):F860 z:=by
 have h:=pay ⟨6303629368,4733421882,-15039093880,3383300220,4147641493,-5840605311,-1327324355,0,1289531002,3312955932,0,2960,-2927359912,2120,191274374,0,72727795⟩ ⟨by decide,by decide,by decide,(uAHW (P:=256) (by decide))⟩
 dsimp only [F860,holds,coords,R860,qval,coord]
 norm_num [Line53.total,Line53.offset] at h
 linear_combination (2:ℚ)*h
theorem uAgS (z:Site74) (pay:∀ (d:Line53),ub6 .f 512 d → 0≤T0 512 z d):F861 z:=by
 have h:=pay ⟨6303629368,4733421882,-15039093880,3383300220,4147641493,-5840605311,-1327324355,0,1289531002,3312955932,0,2960,-2927359912,2120,191274374,0,72727795⟩ ⟨by decide,by decide,by decide,(uAHW (P:=512) (by decide))⟩
 dsimp only [F861,holds,coords,R861,qval,coord]
 norm_num [Line53.total,Line53.offset] at h
 linear_combination (2:ℚ)*h
theorem uAgT (z:Site74) (pay:∀ (d:Line53),ub6 .f 1024 d → 0≤T0 1024 z d):F862 z:=by
 have h:=pay ⟨6303629368,4733421882,-15039093880,3383300220,4147641493,-5840605311,-1327324355,0,1289531002,3312955932,0,2960,-2927359912,2120,191274374,0,72727795⟩ ⟨by decide,by decide,by decide,(uAHW (P:=1024) (by decide))⟩
 dsimp only [F862,holds,coords,R862,qval,coord]
 norm_num [Line53.total,Line53.offset] at h
 linear_combination (2:ℚ)*h
theorem uAT3 (z:Site74) (pay:∀ (d:Line53),ub6 .f 2048 d → 0≤T0 2048 z d):F863 z:=by
 have h:=pay ⟨6303629368,4733421882,-15039093880,3383300220,4147641493,-5840605311,-1327324355,0,1289531002,3312955932,0,2960,-2927359912,2120,191274374,0,72727795⟩ ⟨by decide,by decide,by decide,(uAHW (P:=2048) (by decide))⟩
 dsimp only [F863,holds,coords,R863,qval,coord]
 norm_num [Line53.total,Line53.offset] at h
 linear_combination (2:ℚ)*h
theorem uCL0 (z:Site74) (pay:∀ (d:Line53),ub6 .a 2048 d → 0≤T0 2048 z d):F864 z:=by
 have h:=pay ⟨9274189124,8877626426,-9208833394,3741669314,3925624404,-3127236532,-797185610,0,2299136591,0,0,312698181,-3557734147,1103587684,199693090,0,183930928⟩ ⟨by decide,by decide,by decide,(uDB8 (P:=2048) (by decide))⟩
 dsimp only [F864,holds,coords,R864,qval,coord]
 norm_num [Line53.total,Line53.offset] at h
 linear_combination (2:ℚ)*h
theorem uAyg (z:Site74) (pay:∀ (d:Line53),ub6 .f 64 d → 0≤T0 64 z d):F865 z:=by
 have h:=pay ⟨8186985563,5639395749,-15499543981,3424335887,4325441463,-5608355842,-1454629231,0,1277209468,3028553444,0,279847852,-2944849275,2120,197324002,0,73195494⟩ ⟨by decide,by decide,by decide,uDCC⟩
 dsimp only [F865,holds,coords,R865,qval,coord]
 norm_num [Line53.total,Line53.offset] at h
 linear_combination (2:ℚ)*h
theorem uAyh (z:Site74) (pay:∀ (d:Line53),ub6 .f 128 d → 0≤T0 128 z d):F866 z:=by
 have h:=pay ⟨5811179299,3000,-9467915623,3613606071,4211120463,-7824726135,-1401172256,0,1320990659,5282444377,0,50000000200,-3016563635,10,203728184,0,73388370⟩ ⟨by decide,by decide,by decide,(uBFd (P:=128) (by decide))⟩
 dsimp only [F866,holds,coords,R866,qval,coord]
 norm_num [Line53.total,Line53.offset] at h
 linear_combination (2:ℚ)*h
theorem uAyi (z:Site74) (pay:∀ (d:Line53),ub6 .f 256 d → 0≤T0 256 z d):F867 z:=by
 have h:=pay ⟨5811179299,3000,-9467915623,3613606071,4211120463,-7824726135,-1401172256,0,1320990659,5282444377,0,50000000200,-3016563635,10,203728184,0,73388370⟩ ⟨by decide,by decide,by decide,(uBFd (P:=256) (by decide))⟩
 dsimp only [F867,holds,coords,R867,qval,coord]
 norm_num [Line53.total,Line53.offset] at h
 linear_combination (2:ℚ)*h
theorem uAAu (z:Site74) (pay:∀ (d:Line53),ub6 .g 128 d → 0≤T0 128 z d):F868 z:=by
 have h:=pay ⟨10427575525,10087392561,-9405006453,3485367945,4345259858,-4117635542,-2119341383,0,144008652,1322255451,0,51463855,-2329001262,2120,219669277,10624086,157606003⟩ ⟨by decide,by decide,by decide,uDCD⟩
 dsimp only [F868,holds,coords,R868,qval,coord]
 norm_num [Line53.total,Line53.offset] at h
 linear_combination (2:ℚ)*h
theorem uAyj (z:Site74) (pay:∀ (d:Line53),ub6 .even 512 d → 0≤T0 512 z d):F869 z:=by
 have h:=pay ⟨10000003000,9790651988,-9398112841,3384421588,4291782581,-7171101552,-4544333489,0,1409638232,120,139567346,158883565,1883518,0,0,0,0⟩ ⟨by decide,by decide,by decide,⟨by decide,by decide,uCgw⟩⟩
 dsimp only [F869,holds,coords,R869,qval,coord]
 norm_num [Line53.total,Line53.offset] at h
 linear_combination (2:ℚ)*h
theorem uAyk (z:Site74) (pay:∀ (d:Line53),ub6 .even 64 d → 0≤T0 64 z d):F870 z:=by
 have h:=pay ⟨8298956808,9790651988,-15352404537,3747763439,3928440730,-6430703689,-4551190569,0,1426177371,8893077176,139567346,470900256,200,0,0,0,0⟩ ⟨by decide,by decide,by decide,⟨by decide,by decide,uCgZ⟩⟩
 dsimp only [F870,holds,coords,R870,qval,coord]
 norm_num [Line53.total,Line53.offset] at h
 linear_combination (2:ℚ)*h
theorem uCL1 (z:Site74) (pay:∀ (d:Line53) (C:ℤ),udV .psi 256 d C → 0≤T0 256 z d+C*z.mix):F871 z:=by
 have h:=pay ⟨8658779960,9789476684,-12777894290,2058638848,5660659798,-7719298246,-1524769892,0,197588616,9194488871,140982461,40000000200,-3040205477,10,299493573,0,49435939⟩ (232884655) ⟨by decide,by decide,by decide,uChR⟩
 dsimp only [F871,holds,coords,R871,qval,coord]
 norm_num [Line53.total,Line53.offset] at h
 linear_combination (2:ℚ)*h
theorem uAgU (z:Site74) (pay:∀ (d:Line53),ub6 .p 64 d → 0≤T0 64 z d):F872 z:=by
 have h:=pay ⟨10895346435,9051134202,-9721303252,3979864386,4114112771,-4730348332,-2603886901,0,383192151,2694401046,0,2960,-1994534161,500994875,82253805,159902462,197635614⟩ ⟨by decide,by decide,by decide,(uAWd (P:=64) (by decide))⟩
 dsimp only [F872,holds,coords,R872,qval,coord]
 norm_num [Line53.total,Line53.offset] at h
 linear_combination (2:ℚ)*h
theorem uAyl (z:Site74) (pay:∀ (d:Line53),ub6 .p 128 d → 0≤T0 128 z d):F873 z:=by
 have h:=pay ⟨10895346435,9051134202,-9721303252,3979864386,4114112771,-4730348332,-2603886901,0,383192151,2694401046,0,2960,-1994534161,500994875,82253805,159902462,197635614⟩ ⟨by decide,by decide,by decide,(uAWd (P:=128) (by decide))⟩
 dsimp only [F873,holds,coords,R873,qval,coord]
 norm_num [Line53.total,Line53.offset] at h
 linear_combination (2:ℚ)*h
theorem uAym (z:Site74) (pay:∀ (d:Line53),ub6 .p 512 d → 0≤T0 512 z d):F874 z:=by
 have h:=pay ⟨10895346435,9051134202,-9721303252,3979864386,4114112771,-4730348332,-2603886901,0,383192151,2694401046,0,2960,-1994534161,500994875,82253805,159902462,197635614⟩ ⟨by decide,by decide,by decide,(uAWd (P:=512) (by decide))⟩
 dsimp only [F874,holds,coords,R874,qval,coord]
 norm_num [Line53.total,Line53.offset] at h
 linear_combination (2:ℚ)*h
theorem uAyn (z:Site74) (pay:∀ (d:Line53),ub6 .p 1024 d → 0≤T0 1024 z d):F875 z:=by
 have h:=pay ⟨10895346435,9051134202,-9721303252,3979864386,4114112771,-4730348332,-2603886901,0,383192151,2694401046,0,2960,-1994534161,500994875,82253805,159902462,197635614⟩ ⟨by decide,by decide,by decide,(uAWd (P:=1024) (by decide))⟩
 dsimp only [F875,holds,coords,R875,qval,coord]
 norm_num [Line53.total,Line53.offset] at h
 linear_combination (2:ℚ)*h
theorem uAAv (z:Site74) (pay:∀ (d:Line53),ub6 .g 32 d → 0≤T0 32 z d):F876 z:=by
 have h:=pay ⟨10000003000,8267581509,-9398112841,2296733890,5379470278,-7676203768,-1644257240,0,432558877,12326803876,139567346,200628253,-3026097363,10,334871661,0,187401213⟩ ⟨by decide,by decide,by decide,uChL⟩
 dsimp only [F876,holds,coords,R876,qval,coord]
 norm_num [Line53.total,Line53.offset] at h
 linear_combination (2:ℚ)*h
theorem uAgV (z:Site74) (pay:∀ (d:Line53),ub6 .even 512 d → 0≤T0 512 z d):F877 z:=by
 have h:=pay ⟨20000003000,3000,-19999997000,4598155032,10551917396,-15150072028,-9341250206,444348993,20000000000,20000000120,632476585,200,200,0,0,0,0⟩ ⟨by decide,by decide,by decide,⟨by decide,by decide,uCgb⟩⟩
 dsimp only [F877,holds,coords,R877,qval,coord]
 norm_num [Line53.total,Line53.offset] at h
 linear_combination (1:ℚ)*h
theorem uAyo (z:Site74) (pay:∀ (d:Line53),ub6 .even 2048 d → 0≤T0 2048 z d):F878 z:=by
 have h:=pay ⟨10897593541,10688242529,-9743450159,3496721552,4697488593,-8194209745,-4877720829,172668659,1562201826,120,139567346,200,668662,0,0,0,0⟩ ⟨by decide,by decide,by decide,⟨by decide,by decide,(uCga (P:=2048) (by decide))⟩⟩
 dsimp only [F878,holds,coords,R878,qval,coord]
 norm_num [Line53.total,Line53.offset] at h
 linear_combination (2:ℚ)*h
theorem uAyp (z:Site74) (pay:∀ (d:Line53) (C:ℤ),udV .skip 128 d C → 0≤T0 128 z d+C*z.mix):F879 z:=by
 have h:=pay ⟨10000003000,3000,-9999997000,1196261098,7112256204,-8308501302,-2186744297,0,731049730,3280605709,246275695,599480154,-2827338280,100,70067017,238762956,203509702⟩ (0) ⟨by decide,by decide,by decide,uCBM⟩
 dsimp only [F879,holds,coords,R879,qval,coord]
 norm_num [Line53.total,Line53.offset] at h
 linear_combination (2:ℚ)*h
theorem uCL2 (z:Site74) (pay:∀ (d:Line53),ub6 .even 32 d → 0≤T0 32 z d):F880 z:=by
 have h:=pay ⟨33329659264,10980515155,-21632463749,6114180757,4702073118,-6131975375,-6149775033,-298143942,1483303212,6102309341,0,676682936,8000,0,0,0,0⟩ ⟨by decide,by decide,by decide,⟨by decide,by decide,uCRE⟩⟩
 dsimp only [F880,holds,coords,R880,qval,coord]
 norm_num [Line53.total,Line53.offset] at h
 linear_combination (2:ℚ)*h
theorem u2E (z:Site74) (pay:∀ (d:Line53),ub6 .g 32 d → 0≤T0 32 z d):F881 z:=by
 have h:=pay ⟨12274767480,8158260031,-23060216746,5091863207,6438250526,-5137679725,-3066378344,94070585,195221372,1152035274,0,960,-3459533873,2120,360315922,23459155,216432761⟩ ⟨by decide,by decide,by decide,uDCE⟩
 dsimp only [F881,holds,coords,R881,qval,coord]
 norm_num [Line53.total,Line53.offset] at h
 linear_combination (2:ℚ)*h
theorem uAgW (z:Site74) (pay:∀ (d:Line53),ub6 .f 32 d → 0≤T0 32 z d):F882 z:=by
 have h:=pay ⟨12044541781,7950727979,-23277198969,5035204393,6675265067,-7004502759,-2195712229,0,1790188599,3171521661,0,746595080,-4438470620,2120,363706269,0,99454923⟩ ⟨by decide,by decide,by decide,uDCB⟩
 dsimp only [F882,holds,coords,R882,qval,coord]
 norm_num [Line53.total,Line53.offset] at h
 linear_combination (2:ℚ)*h
theorem uAgX (z:Site74) (pay:∀ (d:Line53),ub6 .p 128 d → 0≤T0 128 z d):F883 z:=by
 have h:=pay ⟨30000003000,17654439558,-27686573758,6678901266,15995940347,-22674825613,-5658032266,0,1346192221,5000,476659045,706405376,-7752431604,100,323664057,532872265,809860763⟩ ⟨by decide,by decide,by decide,uCgP⟩
 dsimp only [F883,holds,coords,R883,qval,coord]
 norm_num [Line53.total,Line53.offset] at h
 linear_combination (1:ℚ)*h
theorem uAyq (z:Site74) (pay:∀ (d:Line53),ub6 .p 32 d → 0≤T0 32 z d):F884 z:=by
 have h:=pay ⟨14072809312,9990687148,-23887214711,5840446282,6378281561,-3434276745,-3599992132,0,364867523,213579947,0,463051179,-3330401495,2120,261139767,112097999,324925093⟩ ⟨by decide,by decide,by decide,uDCI⟩
 dsimp only [F884,holds,coords,R884,qval,coord]
 norm_num [Line53.total,Line53.offset] at h
 linear_combination (2:ℚ)*h
theorem uAgY (z:Site74) (pay:∀ (d:Line53),ub6 .p 32 d → 0≤T0 32 z d):F885 z:=by
 have h:=pay ⟨21154794155,5577398577,-24570021570,6091435566,6193592719,-3125109000,-3668396288,0,321572142,5000,0,6000,-3268964386,1482053253,267738187,50818005,340927270⟩ ⟨by decide,by decide,by decide,uCgo⟩
 dsimp only [F885,holds,coords,R885,qval,coord]
 norm_num [Line53.total,Line53.offset] at h
 linear_combination (2:ℚ)*h
theorem uAT4 (z:Site74) (pay:∀ (d:Line53),ub6 .g 256 d → 0≤T0 256 z d):F886 z:=by
 have h:=pay ⟨31203934204,15601968602,-24570021570,5381490481,6903537804,-12285012285,-3338924790,0,230528927,8084015582,0,100000006000,-3639736110,16012,350090408,0,248820053⟩ ⟨by decide,by decide,by decide,uDBH⟩
 dsimp only [F886,holds,coords,R886,qval,coord]
 norm_num [Line53.total,Line53.offset] at h
 linear_combination (2:ℚ)*h
theorem uCL3 (z:Site74) (pay:∀ (d:Line53),ub6 .g 128 d → 0≤T0 128 z d):F887 z:=by
 have h:=pay ⟨31203934204,15601968602,-24570021570,5432177391,6852850894,-4430800756,-3337834626,0,300611302,16715818041,0,100000006000,-3691263584,100,363242458,0,248699972⟩ ⟨by decide,by decide,by decide,uDBG⟩
 dsimp only [F887,holds,coords,R887,qval,coord]
 norm_num [Line53.total,Line53.offset] at h
 linear_combination (2:ℚ)*h
theorem uAgZ (z:Site74) (pay:∀ (d:Line53),ub6 .g 128 d → 0≤T0 128 z d):F888 z:=by
 have h:=pay ⟨21875003000,5937503000,-24999997000,5541254825,6958745575,-12500000000,-3429088624,0,242732653,16411862820,0,200,-3669129847,10,345992010,0,253906890⟩ ⟨by decide,by decide,by decide,(uA2k (P:=128) (by decide))⟩
 dsimp only [F888,holds,coords,R888,qval,coord]
 norm_num [Line53.total,Line53.offset] at h
 linear_combination (2:ℚ)*h
end ProximityPrize.SubmissionBinaryLower.uga.Frame

section
set_option maxHeartbeats 95000000
set_option maxRecDepth 7600
namespace ProximityPrize.SubmissionBinaryLower.ube.ubf
theorem cast75xj165k0:Rules53 .f 64 ⟨11234468,11234468,-14822845,2503150,9397309,-11900318,-565019,0,4292385,20732576,305411,597584,-6718484,0,441467,0,165090⟩:=by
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
  rcases cost with ⟨G,D,YO,g⟩|⟨G,D⟩|⟨tn71,D⟩
  ·rcases h.vCases with j|⟨j,YG,YN,YM,YL,YF⟩
   ·rcases h.cash67 with K|⟨K,f⟩
    ·rcases h.ucJ with ⟨P,s⟩|⟨P,s⟩|⟨P,s,YA,YC⟩|⟨P,s,YA,YC⟩|⟨P,s,YA,YC⟩|⟨P,s,YA,YC⟩|⟨P,s,YA,YC⟩
     ·linarith only[K,P]
     ·rcases step53 i (0) with M|M
      ·linarith only[A,h.q.hK,h.b0,h.bi,R,re,S,O,G,D,g,j,K]
      ·linarith only[A,N,F,h.q.hK,h.q.hs,R,S,m,D,g,K,M]
     ·linarith only[A,o,U,R,S,O,G,D,g,j,K,s,YA]
     ·linarith only[A,o,U,R,S,O,G,D,g,j,K,s,YA]
     ·linarith only[A,o,U,R,S,O,G,D,g,j,K,s,YA]
     ·linarith only[A,o,S,m,O,G,D,g,j,K,s,YA,YC]
     ·linarith only[A,o,C,S,m,O,G,D,g,K,s,YA,YC]
    ·linarith only[A,F,R,re,ue,V,O,G,D,g,j,K]
   ·linarith only[A,U,R,n,l,m,V,kz,G,D,g,j]
  ·rcases h.noGPay with j|⟨j,YG⟩|j
   ·linarith only[A,B,I,C,R,um,S,m,O,az,G,D,j]
   ·rcases h.cash67 with K|⟨K,f⟩
    ·linarith only[j,K]
    ·linarith only[A,B,I,C,N,F,h.pay.floor,av,V,O,G,D,f]
   ·rcases h.ucJ with ⟨K,f⟩|⟨K,f⟩|⟨K,f,YD,W⟩|⟨K,f,YD,W⟩|⟨K,f,YD,W⟩|⟨K,f,YD,W⟩|⟨K,f,YD,W⟩
    ·rcases h.cash67 with P|⟨P,s⟩
     ·linarith only[K,P]
     ·linarith only[A,B,I,C,N,F,av,V,O,G,D,j,s]
    ·linarith only[A,B,C,N,E,l,S,m,V,G,D,j,f]
    ·rcases h.ucM with P|P|P|P|⟨P,s⟩|P|P|P
     ·linarith only[K,P]
     ·linarith only[f,P]
     ·linarith only[A,B,C,F,S,m,O,G,D,K,YD,W,P]
     ·linarith only[A,B,I,C,F,E,S,m,O,G,D,K,P]
     ·linarith only[A,B,I,F,E,l,S,V,hz.hw,G,D,P,s]
     ·linarith only[A,B,I,N,S,V,O,hz.hw,G,D,K,YD,P]
     ·linarith only[A,B,C,N,E,l,S,V,O,hz.hw,G,D,P]
     ·linarith only[A,B,C,N,E,l,S,V,O,hz.hw,G,D,P]
    ·rcases h.zero67 with P|P|P|⟨P,s⟩|P|P|P
     ·linarith only[K,P]
     ·linarith only[f,P]
     ·rcases h.ucM with M|M|M|M|⟨M,d⟩|M|M|M
      ·linarith only[K,M]
      ·linarith only[f,M]
      ·linarith only[A,B,I,C,F,S,O,G,D,K,W,P,M]
      ·linarith only[A,B,I,C,E,S,m,V,O,G,D,K,M]
      ·linarith only[A,B,I,C,E,l,S,m,V,O,G,D,d]
      ·linarith only[A,B,I,F,S,m,V,O,G,D,K,W,M]
      ·linarith only[A,B,I,C,E,l,S,m,V,O,G,D,M]
      ·linarith only[A,B,I,C,E,l,S,m,V,O,G,D,M]
     ·rcases h.ucM with M|M|M|M|⟨M,d⟩|M|M|M
      ·linarith only[K,M]
      ·linarith only[f,M]
      ·linarith only[A,B,C,F,l,S,V,hz.hw,G,D,W,s,M]
      ·linarith only[A,B,I,C,E,S,m,V,O,G,D,K,M]
      ·linarith only[A,B,I,C,E,l,S,m,V,O,G,D,d]
      ·linarith only[A,B,I,C,l,S,m,V,hz.hw,G,D,W,M]
      ·linarith only[A,B,I,C,E,l,S,m,V,O,G,D,M]
      ·linarith only[A,B,C,N,E,l,S,V,O,hz.hw,G,D,M]
     ·linarith only[A,B,I,C,l,S,m,V,hz.hw,G,D,W,P]
     ·rcases h.ucM with M|M|M|M|⟨M,d⟩|M|M|M
      ·linarith only[K,M]
      ·linarith only[f,M]
      ·linarith only[A,B,C,F,l,S,V,hz.hw,G,D,W,P,M]
      ·linarith only[A,B,I,C,E,S,m,V,O,G,D,K,M]
      ·linarith only[A,B,I,C,E,l,S,m,V,O,G,D,d]
      ·linarith only[A,B,I,C,l,S,m,V,hz.hw,G,D,W,M]
      ·linarith only[A,B,I,C,E,l,S,m,V,O,G,D,M]
      ·linarith only[A,B,C,N,E,l,S,V,O,hz.hw,G,D,M]
     ·rcases h.ucM with M|M|M|M|⟨M,d⟩|M|M|M
      ·linarith only[K,M]
      ·linarith only[f,M]
      ·linarith only[A,B,C,F,l,S,V,hz.hw,G,D,W,P,M]
      ·linarith only[A,B,I,C,E,S,m,V,O,G,D,K,M]
      ·linarith only[A,B,C,N,E,l,S,V,O,hz.hw,G,D,d]
      ·linarith only[A,B,C,N,l,S,V,O,hz.hw,G,D,W,M]
      ·linarith only[A,B,C,N,E,l,S,V,O,hz.hw,G,D,M]
      ·linarith only[A,B,C,N,E,l,S,V,O,hz.hw,G,D,M]
    ·linarith only[A,B,C,F,re,S,m,O,G,D,K,YD,W]
    ·rcases h.vCases with P|⟨P,s,YA,YC,YQ,YP⟩
     ·rcases h.neg hz with M|⟨M,d⟩
      ·rcases h.zero67 with Q|Q|Q|⟨Q,YB⟩|Q|Q|Q
       ·linarith only[K,Q]
       ·linarith only[f,Q]
       ·rcases h.ucM with J|J|J|J|⟨J,x⟩|J|J|J
        ·linarith only[K,J]
        ·linarith only[f,J]
        ·linarith only[A,B,I,C,F,S,O,G,D,K,W,Q,J]
        ·linarith only[A,B,I,C,N,F,E,S,O,G,D,K,J]
        ·linarith only[A,B,C,N,F,E,re,S,O,G,D,K,x]
        ·linarith only[A,B,I,C,N,F,S,O,G,D,K,W,J]
        ·linarith only[A,B,C,N,F,E,re,S,O,G,D,K,J]
        ·linarith only[A,B,N,E,re,S,m,hz.hw,G,D,K,P,J]
       ·rcases h.ucM with J|J|J|J|⟨J,x⟩|J|J|J
        ·linarith only[K,J]
        ·linarith only[f,J]
        ·linarith only[A,B,F,re,S,O,G,D,K,P,Q,YB,J]
        ·linarith only[A,B,I,C,N,F,E,S,O,G,D,K,J]
        ·linarith only[A,B,F,E,S,m,O,G,D,K,P,J,x]
        ·linarith only[A,B,I,C,F,S,m,O,G,D,K,W,J]
        ·linarith only[A,B,I,C,F,E,S,m,O,G,D,K,J]
        ·linarith only[A,B,I,C,F,E,S,m,O,G,D,K,J]
       ·linarith only[A,B,F,S,m,O,hz.hw,G,D,K,W,P,Q]
       ·rcases h.ucM with J|J|J|J|⟨J,x⟩|J|J|J
        ·linarith only[K,J]
        ·linarith only[f,J]
        ·linarith only[A,B,F,re,S,O,G,D,K,W,P,Q,J]
        ·linarith only[A,B,I,C,N,F,E,S,O,G,D,K,J]
        ·linarith only[A,B,F,E,S,m,O,G,D,K,P,J,x]
        ·linarith only[A,B,F,S,m,O,hz.hw,G,D,K,W,P,J]
        ·linarith only[A,B,F,E,S,m,O,hz.hw,G,D,K,P,J]
        ·linarith only[A,B,F,E,S,m,O,hz.hw,G,D,K,P,J]
       ·rcases h.ucM with J|J|J|J|⟨J,x⟩|J|J|J
        ·linarith only[K,J]
        ·linarith only[f,J]
        ·linarith only[A,B,F,re,S,O,G,D,K,W,P,Q,J]
        ·linarith only[A,B,N,E,re,S,m,hz.hw,G,D,K,P,J]
        ·linarith only[A,B,F,E,S,m,O,G,D,K,P,J,x]
        ·linarith only[A,B,F,S,m,O,hz.hw,G,D,K,W,P,J]
        ·linarith only[A,B,F,E,S,m,O,hz.hw,G,D,K,P,J]
        ·linarith only[A,B,F,E,S,m,O,hz.hw,G,D,K,P,J]
      ·rcases h.zero67 with Q|Q|Q|⟨Q,YB⟩|Q|Q|Q
       ·linarith only[K,Q]
       ·linarith only[f,Q]
       ·linarith only[A,B,U,F,E,re,S,G,D,K,P,M,Q]
       ·linarith only[A,B,U,F,E,re,S,G,D,K,P,M,YB]
       ·linarith only[A,B,U,F,S,ue,yn,ya,G,D,K,P,M,Q]
       ·linarith only[A,B,U,F,E,re,S,G,D,K,P,M,Q]
       ·linarith only[A,B,F,E,re,S,ue,G,D,K,P,M,Q]
     ·linarith only[A,B,I,U,n,l,V,G,D,j,W,P,s]
    ·rcases h.neg hz with P|⟨P,s⟩
     ·rcases h.vCases with M|⟨M,d,YK,YJ,YI,YH⟩
      ·rcases h.zero67 with Q|Q|Q|⟨Q,YB⟩|Q|Q|Q
       ·linarith only[K,Q]
       ·linarith only[f,Q]
       ·rcases h.ucM with J|J|J|J|⟨J,x⟩|J|J|J
        ·linarith only[K,J]
        ·linarith only[f,J]
        ·linarith only[A,B,I,C,F,S,O,G,D,K,W,Q,J]
        ·linarith only[A,B,I,C,N,F,E,S,O,G,D,K,J]
        ·linarith only[A,B,C,N,F,E,re,S,O,G,D,K,x]
        ·linarith only[A,B,I,C,N,F,S,O,G,D,K,W,J]
        ·linarith only[A,B,C,N,F,E,re,S,O,G,D,K,J]
        ·linarith only[A,B,I,C,N,F,E,S,O,G,D,K,J]
       ·rcases h.ucM with J|J|J|J|⟨J,x⟩|J|J|J
        ·linarith only[K,J]
        ·linarith only[f,J]
        ·linarith only[A,B,F,re,S,O,G,D,K,W,M,YB,J]
        ·linarith only[A,B,I,C,N,F,E,S,O,G,D,K,J]
        ·linarith only[A,B,F,E,S,m,O,G,D,K,M,J,x]
        ·linarith only[A,B,I,C,F,S,m,O,G,D,K,W,J]
        ·linarith only[A,B,I,C,F,E,S,m,O,G,D,K,J]
        ·linarith only[A,B,I,C,F,E,S,m,O,G,D,K,J]
       ·linarith only[A,B,F,S,m,O,hz.hw,G,D,K,W,M,Q]
       ·rcases h.ucM with J|J|J|J|⟨J,x⟩|J|J|J
        ·linarith only[K,J]
        ·linarith only[f,J]
        ·linarith only[A,B,F,re,S,O,G,D,K,W,M,Q,J]
        ·linarith only[A,B,I,C,N,F,E,S,O,G,D,K,J]
        ·linarith only[A,B,F,E,S,m,O,G,D,K,M,J,x]
        ·linarith only[A,B,F,S,m,O,hz.hw,G,D,K,W,M,J]
        ·linarith only[A,B,F,E,S,m,O,hz.hw,G,D,K,M,J]
        ·linarith only[A,B,F,E,S,m,O,hz.hw,G,D,K,M,J]
       ·rcases h.ucM with J|J|J|J|⟨J,x⟩|J|J|J
        ·linarith only[K,J]
        ·linarith only[f,J]
        ·linarith only[A,B,F,re,S,O,G,D,K,W,M,Q,J]
        ·linarith only[A,B,I,C,N,F,E,S,O,G,D,K,J]
        ·linarith only[A,B,F,E,S,m,O,G,D,K,M,J,x]
        ·linarith only[A,B,I,C,N,F,S,O,G,D,K,W,J]
        ·linarith only[A,B,F,E,S,m,O,hz.hw,G,D,K,M,J]
        ·linarith only[A,B,F,E,S,m,O,hz.hw,G,D,K,M,J]
      ·linarith only[A,B,I,U,n,l,V,G,D,W,P,M,d]
     ·rcases h.vCases with M|⟨M,d,YK,YJ,YI,YH⟩
      ·rcases h.zero67 with Q|Q|Q|⟨Q,YB⟩|Q|Q|Q
       ·linarith only[K,Q]
       ·linarith only[f,Q]
       ·linarith only[A,B,U,F,E,re,S,G,D,K,P,M,Q]
       ·linarith only[A,B,U,F,E,re,S,G,D,K,P,M,YB]
       ·linarith only[A,B,U,F,re,S,yn,ya,G,D,K,P,M,Q]
       ·linarith only[A,B,U,F,E,re,S,G,D,K,P,M,Q]
       ·linarith only[A,B,F,E,re,S,ue,G,D,K,P,M,Q]
      ·linarith only[A,B,I,U,n,l,V,G,D,j,W,M,d]
  ·have tf:4*(k-r+w)≤ -64:=by omega
   rcases h.vCases with j|⟨j,YG,YN,YM,YL,YF⟩
   ·rcases ubS h.q.hp (by decide) (7) with K|K
    ·linarith only[C,m,YE,tf,K]
    ·rcases h.neg hz with P|⟨P,s⟩
     ·rcases ubV hb0 (by decide) (-2) with M|M
      ·linarith only[A,B,o,h.q.hK,R,n,uk,m,D,j,P,M]
      ·rcases h.cash67 with Q|⟨Q,YB⟩
       ·linarith only[A,B,o,U,h.b0,h.so,R,S,D,j,K,M,Q]
       ·linarith only[A,B,o,U,R,av,uk,D,j,K,M,Q,YB]
     ·rcases h.cash67 with M|⟨M,d⟩
      ·rcases ubV hb0 (by decide) (-2) with Q|Q
       ·linarith only[A,B,o,R,S,m,YE,D,j,P,M,Q]
       ·linarith only[A,B,U,R,S,YE,D,j,K,P,M,Q]
      ·rcases ubV hb0 (by decide) (-2) with Q|Q
       ·linarith only[A,B,o,U,R,um,av,YE,D,j,P,d,Q]
       ·linarith only[A,B,U,R,um,av,YE,D,j,K,P,d,Q]
   ·rcases h.neg hz with K|⟨K,f⟩
    ·linarith only[A,B,U,R,n,m,kz,D,tf,j,YF,K]
    ·rcases ubS h.q.hp (by decide) (8) with P|P
     ·linarith only[U,m,tf,j,f,P]
     ·linarith only[A,B,U,R,n,m,kz,D,j,YF,f,P]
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
  rcases cost with ⟨D,B⟩|⟨D,B⟩
  ·rcases hf with I|I
   ·rcases more (by omega) with C|C
    ·linarith only[F,K,J,P,O,A,E,W,R,S,N,M,Q,B,I,C]
    ·linarith only[F,J,P,O,A,V,U,j,N,M,Q,D,B,C]
   ·rcases more (by omega) with C|C
    ·linarith only[F,K,J,h.q.hv.1,P,O,A,E,W,R,S,N,M,D,B,C]
    ·linarith only[F,J,P,O,A,V,U,j,N,M,Q,D,B,C]
  ·rcases h.vCases with I|⟨I,s,o,n,m,f⟩
   ·rcases hf with C|C
    ·linarith only[F,K,P,O,A,V,U,N,M,Q,D,B,I,C]
    ·linarith only[F,K,J,P,O,A,E,W,R,S,N,M,hw,B,I,C]
   ·linarith only[F,J,P,O,A,E,N,Q,gr,her,D,B,I,f]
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
  have rv:2*v≤r:=by have :=h.q.hv;have :=h.q.hr;by_cases t:v=1<;>[have :=hv t;skip]<;>omega
  obtain ⟨M,nu,lmu,xmu,nuq,rest,eqn⟩:=cost
  rcases h.step W with K|K
  ·specialize eqn K
   simp only[Mode53.spec,ubL,ubM] at eqn
   rcases eqn with ⟨I,J⟩|⟨I,J,j,N⟩|⟨I,J,j,N⟩|⟨I,J,j⟩
   ·rcases nu with E|E
    ·linarith only[B,C,F,S,Q,P,A,D,o,d,g,W,hk,hL,I,J,E]
    ·linarith only[B,C,F,Q,P,A,n,l,W,U,hk,hL,I,J,E]
   ·rcases nu with E|E
    ·linarith only[B,C,F,S,Q,P,A,D,o,d,g,W,hk,I,J,N,E]
    ·linarith only[B,C,F,Q,P,A,n,l,W,U,hk,I,J,N,E]
   ·rcases nu with E|E
    ·linarith only[B,C,F,S,Q,P,A,D,o,d,g,W,hk,I,J,N,E]
    ·rcases step53 k (10) with V|V
     ·rcases ubS h.q.hp (by decide) (15) with O|O
      ·rcases h.cash67 with R|⟨R,f⟩
       ·linarith only[B,m,Q,P,A,n,W,U,hk,I,J,N,E,O,R]
       ·rcases ubS h.modT (by decide) (0) with x|x
        ·rcases step53 k (9) with s|s
         ·linarith only[S,h.q.hv.2,Q,P,W,hk,I,E,s]
         ·linarith only[B,m,l,o,W,hk,I,J,N,E,O,R,f,x,s]
        ·linarith only[B,Q,P,A,um,l,W,U,hk,I,J,N,E,O,x]
      ·linarith only[B,S,Q,P,A,um,n,U,hk,K,J,N,V,O]
     ·rcases ubS h.q.hp (by decide) (15) with O|O
      ·rcases h.cash67 with R|⟨R,f⟩
       ·linarith only[B,m,A,n,W,U,hk,I,J,N,E,V,O,R]
       ·linarith only[B,m,A,um,o,W,U,hk,I,J,N,E,V,O,f]
      ·rcases h.cash67 with R|⟨R,f⟩
       ·linarith only[B,C,F,A,n,U,hk,K,J,N,V,O,R]
       ·linarith only[B,C,F,A,um,o,U,hk,K,J,N,V,O,f]
   ·rcases nu with E|E
    ·linarith only[B,C,F,Q,P,A,D,un,ur,d,g,U,hk,lmu,K,j,E]
    ·linarith only[B,C,F,h.q.hr,h.q.hs,A,D,ue,U,hk,K,I,j]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,ubL,ubM] at y
   rcases nu with I|I
   ·linarith only[C,F,Q,P,A,D,o,ur,d,g,cm,U,hs,lmu,K,y,I]
   ·rcases uca nuq with E|⟨E,YA⟩
    ·linarith only[C,F,Q,P,A,n,l,cm,U,hk,lmu,K,y,I,E]
    ·linarith only[F,h.q.hr,h.q.hs,A,D,ur,cm,U,hk,rv,K,y,I,E]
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
  have hw:r+1≤w:=high.hw
  obtain ⟨lm,la,lb⟩:=h.peak high
  obtain ⟨rest,hb2,hb3,one,se⟩:=cost
  rcases h.bucket hg with I|⟨I,YD⟩|⟨I,YD⟩|⟨I,YD⟩
  ·specialize one I
   simp only[Main,Mode53.spec,ubL,ubM] at one
   rcases one with ⟨D,K,M,YG⟩|⟨D,K,M⟩|⟨D,K,M⟩|⟨D,K⟩|⟨D,K,M,YG⟩|⟨D,K,M⟩|⟨D,K,M,_⟩|⟨D,K⟩
   ·linarith only[B,n,YC,W,s,hg,hw,A,D]
   ·linarith only[B,n,YC,W,s,hg,hw,A,D]
   ·linarith only[C,B,W,s,F,g,av,hg,x,hw,A,la,D,K,M]
   ·rcases ubS h.q.hp (by decide) (28) with Q|Q
    ·linarith only[C,J,B,W,F,j,un,av,hg,x,A,la,D,K,Q]
    ·rcases h.cash67 with O|⟨O,S⟩
     ·rcases ubS (show (a-a%2)%2=0 by omega) (by decide) (0) with R|R
      ·rcases step53 k (35) with P|P
       ·linarith only[B,W,s,ay,x,A,I,D,Q,R,P]
       ·linarith only[C,J,N,F,un,g,av,x,A,I,D,K,Q,P]
      ·linarith only[C,J,E,N,W,s,F,g,ya,hg,x,A,D,K,O,R]
     ·rcases h.uCases with R|⟨R,YM,YR,Yd,Yx⟩
      ·rcases ubS h.modT (by decide) (0) with P|P
       ·linarith only[O,R,P]
       ·linarith only[C,J,E,N,W,s,F,x,I,D,K,Q,R,P]
      ·linarith only[C,J,E,N,B,W,s,F,uv,hg,A,D,K,O,YR]
   ·rcases ubS h.q.hp (by decide) (25) with Q|Q
    ·linarith only[C,B,W,F,j,un,av,hg,x,A,la,D,K,YG,Q]
    ·linarith only[C,E,N,W,s,F,g,av,x,A,I,D,K,YG,Q]
   ·rcases ubS h.q.hp (by decide) (22) with Q|Q
    ·rcases h.vCases with O|⟨O,S,d,m,YE,Yg⟩
     ·rcases step53 i (0) with R|R
      ·linarith only[C,J,B,W,F,g,av,yn,ya,hg,A,la,D,M,Q,R]
      ·rcases h.cash67 with P|⟨P,l⟩
       ·rcases ubS h.q.hp (by decide) (21) with U|U
        ·linarith only[V,B,n,YC,W,s,hg,A,D,U]
        ·linarith only[C,J,B,W,s,F,g,x,I,D,M,R,P,U]
       ·rcases ubS h.q.hp (by decide) (21) with U|U
        ·linarith only[V,B,n,YC,W,s,hg,A,D,U]
        ·rcases h.uCases with o|⟨o,Yn,YO,Ym,Yj⟩
         ·linarith only[C,J,B,W,s,F,x,I,D,M,R,P,U,o]
         ·linarith only[V,B,n,W,s,hg,A,D,Q,YO]
     ·linarith only[V,hg,A,D,Q,S,m]
    ·rcases ubS (show (a-a%2)%2=0 by omega) (by decide) (1) with O|O
     ·rcases h.cash67 with R|⟨R,YM⟩
      ·rcases ubS (show (a-a%2)%2=0 by omega) (by decide) (0) with P|P
       ·linarith only[C,J,E,N,F,g,ay,x,A,I,D,M,Q,R,P]
       ·rcases h.vCases with U|⟨U,YL,YK,YQ,YP,Yo⟩
        ·linarith only[C,J,E,N,W,s,F,g,I,D,M,Q,R,U]
        ·linarith only[ya,P,YL]
      ·rcases h.uCases with P|⟨P,l,YI,YH,Ys⟩
       ·linarith only[C,J,E,N,W,s,F,x,I,D,M,Q,R,P]
       ·rcases ubS h.q.hp (by decide) (23) with U|U
        ·linarith only[C,J,B,W,s,F,uv,hg,x,A,D,M,R,YI,U]
        ·linarith only[C,J,E,N,F,uv,ay,A,I,D,M,O,YM,P,U]
     ·linarith only[C,J,E,N,W,s,F,um,g,ya,hg,x,A,D,M,O]
   ·rcases h.vCases with Q|⟨Q,YB,Yq,Yl,YT,YS⟩
    ·rcases h.ubv high with ⟨O,S⟩|⟨O,S,d,m⟩|⟨O,S,d,m⟩|⟨O,S,d,m,YE⟩|⟨O,S,d,m,YE⟩
     ·rcases ubS h.q.hp (by decide) (21) with R|R
      ·rcases h.cash67 with P|⟨P,l⟩
       ·linarith only[O,P]
       ·rcases ubS h.modT (by decide) (23) with U|U
        ·rcases step53 i (0) with o|o
         ·linarith only[C,h.pay.floor,av,yn,ya,A,lm,I,D,K,M,Q,R,l,o]
         ·linarith only[C,B,av,x,A,f,lm,I,D,K,M,l,U,o]
        ·rcases ubS h.q.hp (by decide) (20) with o|o
         ·linarith only[V,B,n,YC,hg,lm,o]
         ·rcases h.uCases with YA|⟨YA,Yf,YN,YW,YV⟩
          ·rcases step53 i (0) with YJ|YJ
           ·linarith only[C,h.pay.floor,yn,ya,hg,A,lm,D,K,M,Q,R,U,YA,YJ]
           ·linarith only[C,B,h.pay.floor,x,A,lm,I,D,K,M,l,o,YA,YJ]
          ·linarith only[V,B,n,hg,lm,R,YN]
      ·rcases h.cash67 with P|⟨P,l⟩
       ·linarith only[O,P]
       ·rcases h.uCases with U|⟨U,YL,YK,YQ,YP⟩
        ·linarith only[C,E,N,h.pay.floor,A,lm,I,D,K,M,Q,R,l,U]
        ·linarith only[C,E,h.pay.floor,um,x,A,lm,I,D,K,M,Q,l,YK]
     ·rcases ubS h.q.hp (by decide) (21) with R|R
      ·rcases step53 i (0) with P|P
       ·rcases step53 p (194) with U|U
        ·linarith only[B,YC,D,d,m,R,P,U]
        ·linarith only[C,B,g,yn,ya,hg,A,D,K,M,O,d,R,P,U]
       ·rcases ubS h.q.hp (by decide) (20) with U|U
        ·linarith only[V,B,n,YC,hg,lm,U]
        ·rcases ubS (show (a-a%2)%2=0 by omega) (by decide) (0) with o|o
         ·rcases step53 p (158) with YA|YA
          ·linarith only[V,B,n,ay,A,I,D,S,m,o,YA]
          ·linarith only[C,B,g,ay,x,A,I,D,K,M,O,P,U,o,YA]
         ·linarith only[V,ya,hg,A,S,R,o]
      ·rcases h.ueM high with ⟨P,l⟩|P|⟨P,l,YI,YH⟩|⟨P,l,YI,YH⟩
       ·linarith only[O,P]
       ·linarith only[C,E,N,g,A,I,D,K,M,Q,O,m,R,P]
       ·linarith only[C,E,N,g,A,I,D,K,M,Q,O,S,l,YH]
       ·linarith only[C,N,g,A,I,D,K,M,Q,O,S,R,YI,YH]
     ·rcases ubS h.q.hp (by decide) (20) with R|R
      ·linarith only[V,n,YC,hg,lm,S,R]
      ·rcases step53 i (0) with P|P
       ·rcases ubS h.q.hp (by decide) (21) with U|U
        ·rcases step53 e (0) with o|o
         ·linarith only[N,hg,f,lm,S,d,U,o]
         ·rcases step53 k (53) with YA|YA
          ·linarith only[A,lm,I,D,P,o,YA]
          ·linarith only[C,W,h.bi,g,A,I,D,K,M,Q,O,m,R,o,YA]
        ·linarith only[C,W,h.bi,g,A,high.w5,I,D,K,M,Q,O,S,m,U]
       ·linarith only[V,Q,S,P]
     ·linarith only[C,E,B,g,x,A,lm,I,D,K,M,O,S,m]
     ·linarith only[C,E,B,g,x,A,lm,I,D,K,M,O,S,m]
    ·rcases h.ubv high with ⟨O,S⟩|⟨O,S,d,m⟩|⟨O,S,d,m⟩|⟨O,S,d,m,YE⟩|⟨O,S,d,m,YE⟩
     ·linarith only[YT,O]
     ·linarith only[C,N,j,x,A,f,I,D,K,M,Q,YB,YS,m]
     ·linarith only[V,N,f,Q,YB,d]
     ·linarith only[x,f,Q,YB,S]
     ·linarith only[x,f,Q,YB,S]
   ·rcases se I D with ⟨Q,YB⟩|Q
    ·simp only at YB
     rcases h.ubv high with ⟨O,S⟩|⟨O,S,d,m⟩|⟨O,S,d,m⟩|⟨O,S,d,m,YE⟩|⟨O,S,d,m,YE⟩
     ·linarith only[C,J,E,B,h.pay.floor,av,x,A,f,lm,I,D,YB,S]
     ·linarith only[C,J,E,B,g,x,A,f,I,D,YB,O,S,m]
     ·linarith only[C,J,N,g,x,f,high.w5,lm,I,D,YB,O,S,m]
     ·linarith only[C,J,E,B,g,x,A,lm,I,D,YB,O,S,m]
     ·linarith only[C,J,E,B,g,x,A,lm,I,D,YB,O,S,m]
    ·linarith only[C,J,E,B,h.pay.floor,g,av,x,A,f,lm,I,K,Q]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,ubL,ubM] at y
   linarith only[J,E,N,W,F,j,un,av,x,A,lm,la,I,YD,y]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,ubL,ubM] at y
   rcases hb3 I with YF|⟨YF,YU,Z12⟩|YF
   ·linarith only[J,E,B,W,F,j,g,av,cm,x,A,la,I,y,YF]
   ·linarith only[E,N,B,W,s,F,j,av,cm,f,lm,I,y,YF,YU]
   ·linarith only[J,E,B,h.pay.floor,g,av,cm,x,A,f,lm,I,y,YF]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,ubL,ubM] at y
   linarith only[J,E,N,W,F,j,un,av,x,A,lm,la,I,YD,y]
end ProximityPrize.SubmissionBinaryLower.ube.ubf
end
namespace ProximityPrize.SubmissionBinaryLower.uga.Frame
open Lean (RArray)
open FQ RationalRows ube.ubf
set_option maxRecDepth 25000
set_option maxHeartbeats 240000000
theorem LF5240 (z:Site74) (pay:∀ (d:Line53),ub6 .f 64 d → 0≤T0 64 z d):F5240 z:=by
 have h:=pay ⟨11234468,11234468,-14822845,2503150,9397309,-11900318,-565019,0,4292385,20732576,305411,597584,-6718484,0,441467,0,165090⟩ ⟨by decide,by decide,by decide,cast75xj165k0⟩
 dsimp only [F5240,holds,coords,R5240,qval,coord]
 norm_num [Line53.total,Line53.offset] at h
 linear_combination (2:ℚ)/1*h
end ProximityPrize.SubmissionBinaryLower.uga.Frame

section
set_option maxHeartbeats 95000000
set_option maxRecDepth 7600
namespace ProximityPrize.SubmissionBinaryLower.ube.ubf
theorem jet75ej298k0:JRulesB72 .e .psi 256 ⟨35754973,25124495,-31213099,4979577,20284177,-25263614,-4017997,0,1717909,25403293,621968,5683633,-11196715,4000000002,1087263,0,570758⟩ 49835 352984:=by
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
  rcases cost with ⟨D,F,YR,f⟩|⟨D,F⟩|⟨D,F⟩|⟨D,F⟩|⟨D,F⟩
  ·have U:0≤yJ:=by clear * - jet D h;have:=h.cz;omega
   rcases uqn (mix) D (by decide) with ⟨YD,P,YH,x⟩|⟨YD,P,YH,x,YQ⟩
   ·rcases h.ucJ with ⟨O,o⟩|⟨O,o⟩|⟨O,o,YG,YJ⟩|⟨O,o,YG,YJ⟩|⟨O,o,YG,YJ⟩|⟨O,o,YG,YJ⟩|⟨O,o,YG,YJ⟩
    ·rcases h.fix with W|⟨W,YC,YI⟩
     ·linarith only[A,O,W]
     ·rcases ubS h.modT (by decide) (0) with s|s
      ·linarith only[A,B,R,V,C,J,h.so,I,N,m,D,F,f,x,U,O,s]
      ·linarith only[A,B,M,J,I,N,re,un,ue,S,D,F,f,x,U,YC,s]
    ·rcases ubS h.q.hp (by decide) (0) with W|W
     ·rcases step53 i (0) with s|s
      ·rcases ubS (show (a-a%2)%2=0 by omega) (by decide) (0) with g|g
       ·linarith only[A,B,M,h.b0,J,I,N,re,un,j,m,S,D,F,f,x,U]
       ·linarith only[A,B,h.b0,J,I,N,K,re,un,j,ya,m,S,D,F,f,x,U,g]
      ·rcases step53 k (-1) with g|g
       ·linarith only[A,B,C,M,h.so,I,N,YE,uk,n,F,f,YD,x,U,s,g]
       ·linarith only[A,B,C,M,J,I,N,YE,n,m,D,F,f,x,U,s,g]
     ·rcases h.vCases with s|⟨s,YN,YU,YT,YS,YP⟩
      ·linarith only[A,B,R,V,J,h.so,I,N,j,D,F,f,x,U,O,W,s]
      ·linarith only[A,B,E,V,YB,J,I,N,YE,D,F,f,x,U,o,W,YN,YP]
    ·linarith only[A,B,R,V,J,I,N,j,n,S,D,F,f,x,U,O,o,YG]
    ·linarith only[A,B,R,V,J,I,N,j,n,S,D,F,f,x,U,O,o,YG]
    ·rcases ubS (show (a-a%2)%2=0 by omega) (by decide) (0) with W|W
     ·linarith only[A,B,V,J,I,N,j,ay,n,S,D,F,f,x,U,O,o,YG,W]
     ·linarith only[A,B,R,V,C,J,I,N,j,ya,S,D,F,f,x,U,O,o,W]
    ·linarith only[A,B,R,C,J,I,j,n,S,D,F,f,x,U,O,o,YG,YJ]
    ·linarith only[A,B,C,J,h.so,I,j,n,S,D,F,f,x,U,O,o,YG,YJ]
   ·linarith only[A,B,V,J,h.so,N,YE,un,ue,m,S,D,F,f,x,YQ,U]
  ·have U:-512≤yJ:=by clear * - jet D h;have:=h.cz;omega
   rcases uhz (mix) D (by decide) with ⟨YD,P⟩|⟨YD,P,YH⟩
   ·rcases h.cash67 with O|⟨O,o⟩
    ·rcases ubS h.q.hp (by decide) (42) with W|W
     ·rcases h.noGPay with s|⟨s,YN⟩|s
      ·linarith only[A,C,YB,n,az,hz.hw,D,W,s]
      ·linarith only[A,O,s]
      ·rcases h.ucJ with ⟨g,YA⟩|⟨g,YA⟩|⟨g,YA,YK,l⟩|⟨g,YA,YK,l⟩|⟨g,YA,YK,l⟩|⟨g,YA,YK,l⟩|⟨g,YA,YK,l⟩
       ·linarith only[A,O,g]
       ·linarith only[A,B,G,R,C,J,I,K,un,j,n,m,D,F,P,U,s,YA]
       ·linarith only[A,B,G,E,C,YB,M,J,I,K,j,S,D,F,P,U,O,l]
       ·rcases h.zero67 with Q|Q|Q|⟨Q,YL⟩|Q|Q|Q
        ·linarith only[A,O,Q]
        ·linarith only[A,YA,Q]
        ·linarith only[A,B,G,E,M,J,I,K,j,n,S,D,F,P,U,O,l,Q]
        ·linarith only[A,B,G,C,J,I,K,un,j,n,m,S,D,F,P,U,l,YL]
        ·linarith only[A,B,G,E,C,M,J,I,j,n,S,D,F,P,U,O,l,Q]
        ·linarith only[A,B,G,E,C,M,J,I,K,j,n,S,D,F,P,U,O,Q]
        ·linarith only[A,B,G,E,C,M,J,I,K,j,n,S,D,F,P,U,O,Q]
       ·linarith only[A,B,G,E,C,M,J,I,j,n,S,D,F,P,U,O,YK,l]
       ·rcases h.zero67 with Q|Q|Q|⟨Q,YL⟩|Q|Q|Q
        ·linarith only[A,O,Q]
        ·linarith only[A,YA,Q]
        ·linarith only[A,B,G,E,C,M,J,I,K,j,n,S,D,F,P,U,O,Q]
        ·linarith only[A,B,G,C,YB,M,J,I,K,un,j,m,hz.hw,D,F,P,U,Q]
        ·linarith only[A,B,G,E,C,M,J,I,j,n,S,D,F,P,U,O,l,Q]
        ·linarith only[A,B,G,E,C,M,J,I,K,j,n,S,D,F,P,U,O,Q]
        ·linarith only[A,B,G,E,C,M,J,I,K,j,n,S,D,F,P,U,O,Q]
       ·rcases h.zero67 with Q|Q|Q|⟨Q,YL⟩|Q|Q|Q
        ·linarith only[A,O,Q]
        ·linarith only[A,YA,Q]
        ·rcases h.ucM with d|d|d|d|⟨d,YO⟩|d|d|d
         ·linarith only[A,O,d]
         ·linarith only[A,YA,d]
         ·linarith only[A,B,G,E,C,M,J,I,j,S,D,F,P,U,O,l,Q,d]
         ·linarith only[A,B,G,E,C,J,I,K,un,j,n,m,S,D,F,P,U,d]
         ·linarith only[A,B,G,E,C,J,I,K,un,j,n,m,S,D,F,P,U,YO]
         ·linarith only[A,B,G,E,C,J,I,un,j,n,m,S,D,F,P,U,l,d]
         ·linarith only[A,B,G,E,C,J,I,K,un,j,n,m,S,D,F,P,U,d]
         ·linarith only[A,B,G,E,C,J,I,K,un,j,n,m,S,D,F,P,U,d]
        ·linarith only[A,B,G,E,M,J,I,K,j,n,S,D,F,P,U,O,Q,YL]
        ·linarith only[A,B,G,E,C,M,J,I,j,n,S,D,F,P,U,O,l,Q]
        ·linarith only[A,B,G,E,C,M,J,I,K,j,n,S,D,F,P,U,O,Q]
        ·linarith only[A,B,G,E,C,M,J,I,K,j,n,S,D,F,P,U,O,Q]
     ·linarith only[A,B,G,E,C,J,I,h.pay.floor,j,n,S,az,D,F,P,U,O,W]
    ·linarith only[A,B,G,V,M,J,I,ur,ue,S,az,hz.hw,D,F,P,U,O,o]
   ·linarith only[A,B,G,E,C,J,um,j,rb,n,m,hz.hw,D,F,P,YH,U]
  ·have U:-1024≤yJ:=by clear * - jet D h;have:=h.cz;omega
   obtain ⟨YD,P⟩:=ugc (mix) D (by decide)
   rcases h.noGPay with O|⟨O,o⟩|O
   ·linarith only[A,E,C,YB,h.b0,h.so,az,hz.hw,D,O]
   ·linarith only[A,B,G,E,M,J,I,h.pay.floor,n,m,S,az,hz.hw,D,F,P,U,o]
   ·rcases h.ucJ with ⟨W,YC⟩|⟨W,YC⟩|⟨W,YC,YI,YF⟩|⟨W,YC,YI,YF⟩|⟨W,YC,YI,YF⟩|⟨W,YC,YI,YF⟩|⟨W,YC,YI,YF⟩
    ·linarith only[A,B,G,E,C,M,J,I,n,m,az,hz.hw,D,F,P,U,O,YC]
    ·linarith only[A,B,G,R,C,J,I,K,un,j,n,m,D,F,P,U,O,YC]
    ·linarith only[A,B,G,E,C,YB,M,J,I,K,j,S,D,F,P,U,W,YF]
    ·linarith only[A,B,G,R,C,J,I,K,un,j,n,m,S,D,F,P,U,YF]
    ·linarith only[A,B,G,E,C,M,J,I,j,n,S,D,F,P,U,W,YI,YF]
    ·linarith only[A,B,G,R,V,J,I,K,un,j,n,m,D,F,P,U,O,YF]
    ·linarith only[A,B,G,R,V,J,I,K,un,j,n,m,D,F,P,U,O,YF]
  ·have U:-1024≤yJ:=by clear * - jet D h;have:=h.cz;omega
   obtain ⟨YD,P⟩:=ugT (mix) D (by decide)
   linarith only[A,B,G,E,C,J,I,um,j,rb,n,m,S,D,F,P,U]
  ·have U:-1024≤yJ:=by clear * - jet D h;have:=h.cz;omega
   rcases uqo (mix) D (by decide) with ⟨YD,P,YH⟩|⟨YD,P,YH⟩|⟨YD,P⟩
   ·linarith only[A,B,G,R,V,J,I,N,j,uk,n,kz,YM,D,F,YH,U]
   ·linarith only[A,B,G,R,V,J,N,j,uk,n,kz,YM,D,F,P,YH,U]
   ·linarith only[A,B,G,R,V,J,I,N,j,uk,n,kz,YM,F,YD,P,U]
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
  have S:-1024≤yJ:=by norm_num[urn,eSpec] at jet;exact jet
  rcases cost with ⟨B,F⟩|⟨B,F⟩|⟨B,F,W⟩|⟨B,F,W⟩|⟨B,F⟩
  ·rcases ulh (ucN mix hp) B (by decide) with ⟨R,P⟩|⟨R,P,O⟩
   ·rcases hf with J|J
    ·linarith only[A,E,I,V,h.q.hK,N,K,h.pay.floor,m,j,uk,f,n,s,lf,F,P,S,J]
    ·linarith only[A,E,M,I,x,N,Q,K,C,D,j,d,g,f,n,B,F,P,S,J]
   ·rcases hf with J|J
    ·linarith only[A,E,I,N,Q,K,C,un,m,uv,f,n,s,F,R,O,S,J]
    ·linarith only[A,E,M,I,x,N,Q,K,C,D,j,d,g,f,n,B,F,O,S,J]
  ·obtain ⟨R,P,O⟩:=uet (ucN mix hp) B (by decide)
   rcases hf with J|J
   ·linarith only[A,E,I,N,Q,K,C,un,m,uv,f,n,s,B,F,O,S,J]
   ·rcases h.far1 n more B with YA|YA
    ·rcases ubS h.q.hp (by decide) (140) with l|l
     ·linarith only[A,E,h.q.he.2,x,h.b0,Q,K,C,D,j,d,g,f,n,B,F,O,S,J,l]
     ·rcases h.bucket n with U|⟨U,o⟩|⟨U,o⟩|⟨U,o⟩
      ·linarith only[A,h.q.hc,E,M,I,N,Q,K,C,m,j,s,B,F,O,S,J,l,U]
      ·linarith only[A,E,M,I,x,N,Q,K,C,D,j,d,g,B,F,O,S,J,U,o]
      ·linarith only[A,E,M,I,N,Q,K,C,D,m,j,d,g,f,B,F,O,S,J,U]
      ·linarith only[A,E,M,I,N,Q,K,C,D,m,j,d,g,B,F,O,S,J,U,o]
    ·linarith only[A,E,M,I,N,Q,K,C,D,m,j,d,g,f,B,F,O,S,J,YA]
  ·rcases umh (ucN mix hp) B (by decide) with ⟨R,P,O⟩|⟨R,P⟩
   ·linarith only[A,I,V,N,Q,K,C,m,uv,f,s,gr,her,B,W,P,O,S]
   ·linarith only[A,E,I,V,N,K,h.pay.floor,m,uv,j,f,s,hw,gr,her,W,R,P,S]
  ·obtain ⟨R,P⟩:=uqh (ucN mix hp) B (by decide)
   linarith only[A,E,V,h.b0,N,K,h.pay.floor,m,uv,j,f,s,hw,gr,her,B,W,P,S]
  ·obtain ⟨R,P⟩:=uqi (ucN mix hp) B (by decide)
   linarith only[A,E,V,h.b0,N,K,h.pay.floor,m,uv,j,f,s,hw,gr,her,B,F,P,S]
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
  have rv:2*v≤r:=by have :=h.q.hv;have :=h.q.hr;by_cases t:v=1<;>[have :=hv t;skip]<;>omega
  obtain ⟨M,nu,lmu,xmu,nuq,rest,eqn⟩:=cost
  obtain ⟨R,nu2,lmu2,xmu2,nuq2,rest2,eqn2⟩:=mix
  obtain ⟨U67,nu,lmu,xmu,nuq,um67,ur67⟩:=uq7 nu lmu xmu nuq nu2 lmu2 xmu2 nuq2
  obtain ⟨D,nu3,lmu3,xmu3,nuq3,rest3,eqn3⟩:=jet
  rcases h.step W with I|I
  ·specialize eqn I
   simp only[Mode53.spec,ubL,ubM] at eqn
   specialize eqn2 I
   simp only[ubq,psiSpec] at eqn2
   specialize eqn3 I
   simp only[urn,eSpec] at eqn3
   obtain ⟨U75,nu,lmu,xmu,nuq,lo,ud⟩:=uq7 nu lmu xmu nuq nu3 lmu3 xmu3 nuq3
   rcases align75e1 eqn (lo.trans um67) eqn2 (lo.trans ur67) eqn3 ud (by decide) with ⟨⟨wx0,wx1⟩,⟨wx2,wx3⟩,Q⟩|⟨⟨wx0,wx1,wx2,wx3⟩,⟨wx4,wx5,wx6,wx7⟩,Q⟩|⟨⟨wx0,wx1,wx2,wx3⟩,⟨wx4,wx5,wx6,wx7⟩,Q⟩|⟨⟨wx0,wx1,wx2⟩,⟨wx3,wx4,wx5⟩,Q⟩
   ·rcases nu with F|F
    ·linarith only[A,K,J,E,V,P,N,O,C,B,n,j,f,W,hs,hL,wx0,wx1,wx3,Q,F]
    ·linarith only[A,K,E,U,P,N,O,C,B,s,W,m,hs,hL,wx0,wx1,wx3,Q,F]
   ·rcases nu with F|F
    ·linarith only[A,K,J,E,V,P,N,O,C,B,n,j,f,W,hs,wx0,wx1,wx3,wx7,Q,F]
    ·linarith only[A,K,E,U,P,N,O,C,B,s,W,m,hs,wx0,wx1,wx3,wx7,Q,F]
   ·rcases nu with F|F
    ·linarith only[A,K,J,E,V,P,N,O,C,B,n,j,f,W,hs,wx0,wx1,wx3,wx7,Q,F]
    ·linarith only[A,K,E,U,P,N,O,C,B,s,W,m,hs,wx0,wx1,wx3,wx7,Q,F]
   ·rcases nu with F|F
    ·linarith only[A,K,J,E,P,N,O,C,B,n,x,j,f,hs,rv,lmu,I,wx2,wx5,Q,F]
    ·linarith only[A,K,J,E,P,N,O,C,B,un,x,hs,rv,I,wx0,wx2,wx5,Q]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,ubL,ubM] at y
   have y2:=rest2 (by omega)
   simp only[ubq,psiSpec] at y2
   have y71:-768+3*U67≤yT:=by linarith only[y,um67]
   have w71:-512+2*U67≤yW:=by linarith only[y2,ur67]
   have Q:=rest3 (by omega)
   norm_num[urn,eSpec] at Q
   rcases nu with S|S
   ·linarith only[A,J,E,V,P,N,O,C,B,n,j,f,d,hs,hL,lmu,I,y71,w71,Q,S]
   ·rcases uca nuq with F|⟨F,g⟩
    ·linarith only[A,E,U,P,N,O,C,B,s,d,m,hs,lmu,I,y71,w71,Q,S,F]
    ·rcases ubS (show (a-a%2)%2=0 by omega) (by decide) (0) with o|o
     ·linarith only[A,J,E,P,N,O,C,B,l,x,d,hs,rv,I,y71,w71,Q,S,F]
     ·linarith only[A,E,P,N,O,C,h.limit,l,x,f,d,m,hs,rv,I,y71,w71,Q,F,g,o]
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
  have hw:r+1≤w:=high.hw
  obtain ⟨lm,la,lb⟩:=h.peak high
  obtain ⟨rest,hb2,hb3,one,se⟩:=cost
  rcases h.bucket hg with F|⟨F,YA⟩|⟨F,YA⟩|⟨F,YA⟩
  ·specialize one F
   simp only[Main,Mode53.spec,ubL,ubM] at one
   have extra:=mainY F
   simp only[Main,ubq,psiSpec] at extra
   specialize jm F
   simp only[Main,urn,eSpec] at jm
   rcases one with ⟨D,R,U,YL⟩|⟨D,R,U⟩|⟨D,R,U⟩|⟨D,R⟩|⟨D,R,U,YL⟩|⟨D,R,U⟩|⟨D,R,U,_⟩|⟨D,R⟩
   ·have o:-1024≤yJ:=by clear * - jm D;omega
    obtain ⟨g,n,s,YD⟩:=compatibleMain67x0 (extra) D (by decide)
    linarith only[A,C,O,YF,YH,l,hg,hw,B,D]
   ·have o:0≤yJ:=by clear * - jm D;omega
    obtain ⟨g,n,s⟩:=compatibleMain67x1 (extra) D (by decide)
    linarith only[A,C,O,YF,YH,l,hg,hw,B,D]
   ·have o:-512≤yJ:=by clear * - jm D;omega
    obtain ⟨g,n,s⟩:=uqj (extra) D (by decide)
    linarith only[A,E,C,YH,l,N,M,d,av,yn,ya,hg,ie,hw,B,D,R,U,s,o]
   ·have o:-512≤yJ:=by clear * - jm D;omega
    obtain ⟨g,n⟩:=uqk (extra) D (by decide)
    rcases ubS h.q.hp (by decide) (115) with W|W
    ·rcases step53 i (0) with K|K
     ·rcases step53 e (0) with f|f
      ·linarith only[A,C,YF,YH,l,hg,B,D,W,K,f]
      ·rcases ubS h.q.hp (by decide) (114) with YC|YC
       ·linarith only[A,V,C,YF,YH,hg,B,la,D,K,YC]
       ·rcases h.vCases with YG|⟨YG,YQ,Yf,YP,YW,YV⟩
        ·linarith only[A,E,J,YH,P,N,M,d,av,hg,B,la,D,R,n,o,f,YC,YG]
        ·linarith only[A,V,hg,B,D,W,YQ,YP]
     ·linarith only[A,E,J,C,YH,N,M,d,av,yn,ya,hg,ie,B,la,D,R,n,o,K]
    ·linarith only[A,E,J,I,j,P,l,N,M,d,av,ie,B,F,D,R,n,o,W]
   ·have o:-1024≤yJ:=by clear * - jm D;omega
    obtain ⟨g,n,s,YD⟩:=uql (extra) D (by decide)
    rcases ubS h.q.hp (by decide) (102) with W|W
    ·rcases step53 i (0) with K|K
     ·linarith only[A,E,C,YH,P,N,M,YI,av,yn,ya,hg,B,la,D,R,YL,YD,o,W]
     ·linarith only[A,E,C,YH,N,M,d,av,yn,ya,hg,ie,B,la,D,R,YL,YD,o,K]
    ·linarith only[A,E,I,j,P,l,N,M,d,av,ie,B,F,D,R,YL,YD,o,W]
   ·have o:0≤yJ:=by clear * - jm D;omega
    obtain ⟨g,n,s⟩:=uqm (extra) D (by decide)
    rcases ubS h.q.hp (by decide) (89) with W|W
    ·rcases step53 i (0) with K|K
     ·linarith only[A,V,C,YF,YH,hg,B,la,D,W,K]
     ·rcases ubS h.q.hp (by decide) (88) with f|f
      ·linarith only[A,V,C,O,YF,YH,l,hg,B,D,f]
      ·linarith only[A,E,J,C,l,N,M,d,av,hg,ie,B,la,D,U,s,o,K,f]
    ·rcases h.ueM high with ⟨K,Q⟩|K|⟨K,Q,x,m⟩|⟨K,Q,x,m⟩
     ·rcases h.uCases with f|⟨f,YJ,YN,YM,YR⟩
      ·linarith only[A,E,J,I,j,P,l,N,M,ie,F,D,U,s,o,W,K,f]
      ·linarith only[A,E,J,I,j,C,P,l,N,M,uv,hg,B,D,U,s,o,K,YN]
     ·rcases ubS (show (a-a%2)%2=0 by omega) (by decide) (0) with f|f
      ·rcases h.cash67 with YC|⟨YC,Yj⟩
       ·linarith only[A,E,J,I,j,P,N,M,d,ie,B,F,D,U,s,o,W,K,YC]
       ·linarith only[A,E,J,I,j,P,N,M,av,ie,B,F,D,U,s,o,W,K,YC]
      ·linarith only[A,ya,K,f]
     ·rcases h.vCases with f|⟨f,YJ,YN,YM,YR,Ym⟩
      ·linarith only[A,E,J,I,j,P,l,N,M,d,hg,B,D,U,s,o,K,Q,f]
      ·linarith only[A,Q,YJ]
     ·linarith only[A,E,J,V,j,C,YH,l,N,h.pay.floor,d,hg,B,D,U,s,o,K,x]
   ·have o:-512≤yJ:=by clear * - jm D;omega
    obtain ⟨g,n,s,_⟩:=uiO (extra) D (by decide)
    rcases h.vCases with W|⟨W,YE,Yo,Yn,YT,YS⟩
    ·rcases h.ubv high with ⟨K,Q⟩|⟨K,Q,x,m⟩|⟨K,Q,x,m⟩|⟨K,Q,x,m,YK⟩|⟨K,Q,x,m,YK⟩
     ·rcases h.cash67 with f|⟨f,YJ⟩
      ·linarith only[A,K,f]
      ·linarith only[A,E,I,P,N,av,B,S,lm,F,D,R,U,s,o,W,K,Q,YJ]
     ·rcases ubS h.q.hp (by decide) (85) with f|f
      ·rcases step53 i (0) with YC|YC
       ·linarith only[A,E,C,P,N,d,yn,ya,hg,B,D,R,U,s,o,K,x,m,f,YC]
       ·rcases ubS h.q.hp (by decide) (84) with YG|YG
        ·linarith only[A,V,C,O,YF,hg,lm,YG]
        ·linarith only[A,E,O,P,N,d,ie,B,F,D,R,U,s,o,K,Q,m,YC,YG]
      ·linarith only[A,E,I,j,P,N,d,B,F,D,R,U,s,o,W,K,Q,m,f]
     ·rcases h.ueM high with ⟨f,YJ⟩|f|⟨f,YJ,YN,YM⟩|⟨f,YJ,YN,YM⟩
      ·linarith only[A,K,f]
      ·rcases ubS h.q.hp (by decide) (85) with YC|YC
       ·rcases ubS h.q.hp (by decide) (84) with YG|YG
        ·linarith only[A,V,O,YF,hg,lm,Q,YG]
        ·linarith only[A,E,V,P,N,d,B,lm,F,D,R,U,s,o,W,K,Q,m,YG]
       ·linarith only[A,j,B,F,W,Q,x,f,YC]
      ·linarith only[A,E,j,P,N,d,B,F,D,R,U,s,o,W,K,Q,YJ,YN,YM]
      ·linarith only[A,E,V,P,N,d,B,lm,F,D,R,U,s,o,W,K,Q,YJ,YM]
     ·linarith only[A,E,I,C,P,N,d,ie,B,lm,F,D,R,U,s,o,K,Q,m]
     ·rcases ubS h.q.hp (by decide) (85) with f|f
      ·linarith only[A,C,O,hg,ie,B,lm,Q,f]
      ·linarith only[A,E,I,P,N,d,ie,B,lm,F,D,R,U,s,o,W,K,m,f]
    ·rcases h.ubv high with ⟨K,Q⟩|⟨K,Q,x,m⟩|⟨K,Q,x,m⟩|⟨K,Q,x,m,YK⟩|⟨K,Q,x,m,YK⟩
     ·linarith only[A,YT,K]
     ·linarith only[A,E,O,P,N,YI,ie,B,S,F,D,R,U,s,o,W,YE,YS,m]
     ·linarith only[A,V,j,S,W,YE,x]
     ·linarith only[A,ie,S,W,YE,Q]
     ·linarith only[A,ie,S,W,YE,Q]
   ·have o:-1024≤yJ:=by clear * - jm D;omega
    obtain ⟨g,n⟩:=ued (extra) D (by decide)
    rcases se F D with ⟨W,YE⟩|W
    ·simp only at YE
     rcases h.ubv high with ⟨K,Q⟩|⟨K,Q,x,m⟩|⟨K,Q,x,m⟩|⟨K,Q,x,m,YK⟩|⟨K,Q,x,m,YK⟩
     ·linarith only[A,E,J,C,O,P,N,h.pay.floor,av,ie,B,S,lm,F,D,n,YE,o,Q]
     ·linarith only[A,E,J,C,O,P,N,d,B,S,F,D,n,YE,o,K,Q,x,m]
     ·linarith only[A,E,J,V,O,P,N,d,B,S,high.w5,lm,F,D,n,YE,o,K,m]
     ·linarith only[A,E,J,I,C,P,N,d,ie,B,lm,F,D,n,YE,o,K,Q,m]
     ·linarith only[A,E,J,I,C,P,N,d,ie,B,lm,F,D,n,YE,o,K,Q,m]
    ·rcases h.ubv high with ⟨K,Q⟩|⟨K,Q,x,m⟩|⟨K,Q,x,m⟩|⟨K,Q,x,m,YK⟩|⟨K,Q,x,m,YK⟩
     ·linarith only[A,E,J,C,O,P,N,h.pay.floor,av,ie,B,S,lm,F,R,n,W,o,Q]
     ·linarith only[A,E,J,C,O,P,N,d,B,S,F,R,n,W,o,K,Q,x,m]
     ·linarith only[A,E,J,V,O,P,N,d,B,S,high.w5,lm,F,R,n,W,o,K,m]
     ·linarith only[A,E,J,I,C,P,N,d,ie,B,lm,F,R,n,W,o,K,Q,m]
     ·linarith only[A,E,J,I,C,P,N,d,ie,B,lm,F,R,n,W,o,K,Q,m]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,ubL,ubM] at y
   have y2:=restY (by omega)
   simp only[ubq,psiSpec] at y2
   have o:=jr (by omega)
   norm_num[urn,eSpec] at o
   rcases hb2 F with YB|⟨YB,YO⟩|YB
   ·linarith only[A,J,I,j,P,l,N,M,un,d,av,yn,ya,B,F,YA,y,y2,o,YB]
   ·linarith only[A,I,j,P,l,N,M,un,d,av,yn,ya,B,F,YA,y,y2,o,YB,YO]
   ·rcases h.ubv high with ⟨g,n⟩|⟨g,n,s,YD⟩|⟨g,n,s,YD⟩|⟨g,n,s,YD,YU⟩|⟨g,n,s,YD,YU⟩
    ·linarith only[A,J,C,O,P,N,h.pay.floor,av,ie,B,S,lm,F,YA,y,y2,o,YB,n]
    ·linarith only[A,J,C,O,P,N,d,B,S,F,YA,y,y2,o,YB,g,n,s,YD]
    ·linarith only[A,J,V,O,P,N,d,B,S,high.w5,lm,F,YA,y,y2,o,YB,g,YD]
    ·linarith only[A,J,I,C,P,N,d,ie,B,lm,F,YA,y,y2,o,YB,g,n,YD]
    ·linarith only[A,J,I,C,P,N,d,ie,B,lm,F,YA,y,y2,o,YB,g,n,YD]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,ubL,ubM] at y
   have y2:=restY (by omega)
   simp only[ubq,psiSpec] at y2
   have o:=jr (by omega)
   norm_num[urn,eSpec] at o
   rcases hb3 F with YB|⟨YB,YO,Ys⟩|YB
   ·linarith only[A,J,I,j,P,l,N,M,un,d,av,yn,ya,cm,B,F,y,y2,o,YB]
   ·linarith only[A,I,j,C,P,N,M,YI,d,av,cm,B,S,F,y,y2,o,YB,YO]
   ·linarith only[A,J,C,O,P,N,h.pay.floor,d,av,cm,ie,B,S,lm,F,y,y2,o,YB]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,ubL,ubM] at y
   have y2:=restY (by omega)
   simp only[ubq,psiSpec] at y2
   have o:=jr (by omega)
   norm_num[urn,eSpec] at o
   linarith only[A,J,I,j,C,P,l,N,M,YI,av,yn,ya,B,S,F,YA,y,y2,o]
end ProximityPrize.SubmissionBinaryLower.ube.ubf
end
namespace ProximityPrize.SubmissionBinaryLower.uga.Frame
open Lean (RArray)
open FQ RationalRows ube.ubf
set_option maxRecDepth 25000
set_option maxHeartbeats 240000000
theorem LF5198j (z:Site74) (J:ℚ) (b:J+1024≤2*(2*(z.x18-z.x19)+(z.x15-2*z.x19))) (pay:∀ (d:Line53) (C E:ℤ),ule .e .psi 256 d C E → 0≤d.total 256 z.db (2*z.dt+z.du) (z.back+z.boost) z.dt z.x14 ((z.x18-z.x19)/2) z.x10 (z.x17+z.x15-z.x19) (z.x15-2*z.x19) (z.x4+z.x5) z.x5 z.x6 (z.x8-z.x27) z.joint z.cr z.xr z.sr+C*z.mix+E*J):F5198 z:=by
 have h:=pay ⟨35754973,25124495,-31213099,4979577,20284177,-25263614,-4017997,0,1717909,25403293,621968,5683633,-11196715,4000000002,1087263,0,570758⟩ (49835) (352984) ⟨by decide,by decide,by decide,jet75ej298k0⟩
 dsimp only [F5198,holds,coords,R5198,qval,coord]
 norm_num [Line53.total,Line53.offset] at h
 linear_combination (4:ℚ)/2*h + (1411936:ℚ)/2*b
end ProximityPrize.SubmissionBinaryLower.uga.Frame

section
set_option maxHeartbeats 95000000
set_option maxRecDepth 7600
namespace ProximityPrize.SubmissionBinaryLower.ube.ubf
theorem jet75e183k20:JRulesB72 .e .psi 1024 ⟨97895237,97895237,-95070155,20159908,57033189,-77192957,-14852571,0,4000000010,270831893,1409826,21090278,-30912384,2197354,2869359,0,1734361⟩ 0 956452:=by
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
  rcases cost with ⟨C,D,YF,f⟩|⟨C,D⟩|⟨C,D⟩|⟨C,D⟩|⟨C,D⟩
  ·have S:0≤yJ:=by clear * - jet C h;have:=h.cz;omega
   rcases uqn (mix) C (by decide) with ⟨g,x,YC,YD⟩|⟨g,x,YC,YD,YG⟩
   ·rcases h.ucJ with ⟨O,m⟩|⟨O,m⟩|⟨O,m,d,YB⟩|⟨O,m,d,YB⟩|⟨O,m,d,YB⟩|⟨O,m,d,YB⟩|⟨O,m,d,YB⟩
    ·linarith only[A,B,E,I,K,l,ue,R,N,YA,C,D,f,S,O]
    ·rcases ubS h.q.hp (by decide) (0) with P|P
     ·rcases ubS (show (a-a%2)%2=0 by omega) (by decide) (0) with j|j
      ·linarith only[A,B,E,I,K,re,l,n,R,N,YA,C,D,f,S]
      ·linarith only[A,B,E,I,K,M,re,l,n,ya,R,N,C,D,f,S,j]
     ·linarith only[A,B,E,I,K,l,n,ez,R,N,kz,D,f,S,P]
    ·linarith only[A,B,J,E,I,K,n,ez,N,C,D,f,S,O,m,d]
    ·rcases ubS h.q.hp (by decide) (1) with P|P
     ·linarith only[A,B,J,E,I,K,n,ez,N,C,D,f,S,O,m,d]
     ·linarith only[A,B,E,h.b0,h.so,I,K,l,n,uv,ez,C,D,f,S,P]
    ·linarith only[A,B,J,E,I,K,n,ez,N,C,D,f,S,O,m,d]
    ·linarith only[A,B,J,E,F,I,n,N,C,D,f,S,O,m,d,YB]
    ·linarith only[A,B,J,E,F,I,n,N,C,D,f,S,O,m,d,YB]
   ·linarith only[A,B,E,K,h.pay.pole.1,l,ue,R,N,YA,C,D,f,YD,S]
  ·have S:-2048≤yJ:=by clear * - jet C h;have:=h.cz;omega
   rcases uhz (mix) C (by decide) with ⟨g,x⟩|⟨g,x,YC⟩
   ·rcases h.noGPay with O|⟨O,m⟩|O
    ·linarith only[A,Q,F,s,h.b0,h.so,az,hz.hw,C,O]
    ·linarith only[A,B,G,Q,F,s,W,I,h.pay.floor,av,R,N,C,D,S,m]
    ·rcases h.ucJ with ⟨P,V⟩|⟨P,V⟩|⟨P,V,o,U⟩|⟨P,V,o,U⟩|⟨P,V,o,U⟩|⟨P,V,o,U⟩|⟨P,V,o,U⟩
     ·linarith only[A,B,G,F,W,I,av,ez,R,N,hz.hw,C,D,S,O,V]
     ·linarith only[A,B,G,J,E,I,M,l,n,ez,R,C,D,S,O,V]
     ·linarith only[A,B,G,Q,E,F,W,I,M,n,N,C,D,S,P,U]
     ·rcases h.zero67 with j|j|j|⟨j,YE⟩|j|j|j
      ·linarith only[A,P,j]
      ·linarith only[A,V,j]
      ·linarith only[A,B,G,Q,E,F,W,I,M,n,N,C,D,S,P,j]
      ·linarith only[A,B,G,E,F,W,I,M,l,n,ue,N,C,D,S,YE]
      ·linarith only[A,B,G,E,F,W,I,n,yn,ya,N,C,D,S,P,U,j]
      ·linarith only[A,B,G,E,F,W,I,M,l,n,ue,N,C,D,S,j]
      ·linarith only[A,B,G,Q,E,F,W,I,M,n,N,C,D,S,P,j]
     ·linarith only[A,B,G,F,I,l,n,ue,yn,ya,R,N,C,D,S,o,U]
     ·linarith only[A,B,G,J,E,I,M,l,n,ez,R,C,D,S,O,U]
     ·linarith only[A,B,G,J,E,I,M,l,n,ez,R,N,C,D,S,U]
   ·linarith only[A,B,G,Q,F,s,um,n,rb,R,N,C,D,x,S]
  ·have S:-4096≤yJ:=by clear * - jet C h;have:=h.cz;omega
   obtain ⟨g,x⟩:=ugc (mix) C (by decide)
   rcases h.noGPay with O|⟨O,m⟩|O
   ·linarith only[A,Q,F,s,h.b0,h.so,az,hz.hw,C,O]
   ·linarith only[A,B,G,Q,F,s,W,I,h.pay.floor,av,R,N,C,D,S,m]
   ·rcases h.ucJ with ⟨P,V⟩|⟨P,V⟩|⟨P,V,o,U⟩|⟨P,V,o,U⟩|⟨P,V,o,U⟩|⟨P,V,o,U⟩|⟨P,V,o,U⟩
    ·linarith only[A,B,G,F,W,I,av,ez,R,N,hz.hw,C,D,S,O,V]
    ·linarith only[A,B,G,J,E,I,M,l,n,ez,R,C,D,S,O,V]
    ·linarith only[A,B,G,Q,E,F,W,I,M,n,N,C,D,S,P,U]
    ·linarith only[A,B,G,J,E,F,I,M,l,n,R,N,C,D,S,U]
    ·linarith only[A,B,G,F,I,l,n,ue,yn,ya,R,N,C,D,S,o,U]
    ·linarith only[A,B,G,J,E,I,M,l,n,ez,R,C,D,S,O,U]
    ·linarith only[A,B,G,J,E,I,M,l,n,ez,R,N,C,D,S,U]
  ·have S:-4096≤yJ:=by clear * - jet C h;have:=h.cz;omega
   obtain ⟨g,x⟩:=ugT (mix) C (by decide)
   linarith only[A,B,G,Q,F,s,I,um,n,rb,R,N,C,D,S]
  ·have S:-4096≤yJ:=by clear * - jet C h;have:=h.cz;omega
   rcases uqo (mix) C (by decide) with ⟨g,x,YC⟩|⟨g,x,YC⟩|⟨g,x⟩
   ·linarith only[A,B,G,J,E,I,K,n,uk,ez,kz,YA,C,D,S]
   ·linarith only[A,B,G,J,E,K,n,uk,ez,kz,YA,C,D,x,S]
   ·linarith only[A,B,G,J,E,I,K,n,uk,ez,kz,YA,D,g,S]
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
  have R:-4096≤yJ:=by norm_num[urn,eSpec] at jet;exact jet
  rcases cost with ⟨C,E⟩|⟨C,E⟩|⟨C,E,P⟩|⟨C,E,P⟩|⟨C,E⟩
  ·rcases ulh (ucN mix hp) C (by decide) with ⟨M,N⟩|⟨M,N,f⟩
   ·rcases hf with K|K
    ·linarith only[A,I,D,F,h.q.hK,O,B,h.pay.floor,V,x,S,Q,U,lf,E,R,K]
    ·linarith only[A,I,D,F,s,o,h.so,O,J,B,V,j,m,S,Q,C,E,R,K]
   ·rcases hf with K|K
    ·linarith only[A,I,D,F,o,h.so,O,J,W,n,S,Q,U,E,M,R,K]
    ·linarith only[A,I,D,F,s,o,h.so,O,J,B,V,j,m,S,Q,C,E,R,K]
  ·obtain ⟨M,N,f⟩:=uet (ucN mix hp) C (by decide)
   rcases hf with K|K
   ·linarith only[A,I,D,F,o,h.so,O,J,W,n,S,Q,U,C,E,R,K]
   ·linarith only[A,I,D,F,s,o,h.so,O,J,B,V,j,m,S,Q,C,E,R,K]
  ·rcases umh (ucN mix hp) C (by decide) with ⟨M,N,f⟩|⟨M,N⟩
   ·linarith only[A,D,F,o,O,J,W,n,S,Q,U,ef,gr,C,P,N,R]
   ·linarith only[A,I,D,F,O,B,h.pay.floor,W,V,S,Q,U,hw,gr,P,M,R]
  ·obtain ⟨M,N⟩:=uqh (ucN mix hp) C (by decide)
   linarith only[A,I,D,F,O,B,h.pay.floor,W,V,S,Q,U,hw,gr,C,P,R]
  ·obtain ⟨M,N⟩:=uqi (ucN mix hp) C (by decide)
   linarith only[A,I,D,F,O,B,h.pay.floor,W,V,S,Q,U,hw,gr,C,E,R]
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
  have rv:2*v≤r:=by have :=h.q.hv;have :=h.q.hr;by_cases t:v=1<;>[have :=hv t;skip]<;>omega
  obtain ⟨M,nu,lmu,xmu,nuq,rest,eqn⟩:=cost
  obtain ⟨R,nu2,lmu2,xmu2,nuq2,rest2,eqn2⟩:=mix
  obtain ⟨U67,nu,lmu,xmu,nuq,um67,ur67⟩:=uq7 nu lmu xmu nuq nu2 lmu2 xmu2 nuq2
  obtain ⟨D,nu3,lmu3,xmu3,nuq3,rest3,eqn3⟩:=jet
  rcases h.step V with K|K
  ·specialize eqn K
   simp only[Mode53.spec,ubL,ubM] at eqn
   specialize eqn2 K
   simp only[ubq,psiSpec] at eqn2
   specialize eqn3 K
   simp only[urn,eSpec] at eqn3
   obtain ⟨U75,nu,lmu,xmu,nuq,lo,ud⟩:=uq7 nu lmu xmu nuq nu3 lmu3 xmu3 nuq3
   rcases align75e1 eqn (lo.trans um67) eqn2 (lo.trans ur67) eqn3 ud (by decide) with ⟨⟨wx0,wx1⟩,⟨wx2,wx3⟩,O⟩|⟨⟨wx0,wx1,wx2,wx3⟩,⟨wx4,wx5,wx6,wx7⟩,O⟩|⟨⟨wx0,wx1,wx2,wx3⟩,⟨wx4,wx5,wx6,wx7⟩,O⟩|⟨⟨wx0,wx1,wx2⟩,⟨wx3,wx4,wx5⟩,O⟩
   ·rcases nu with I|I
    ·linarith only[A,J,C,F,S,Q,P,N,B,E,n,o,s,V,hs,hL,wx0,wx1,O,I]
    ·linarith only[A,J,C,F,Q,P,N,B,m,j,V,W,hs,hL,wx0,wx1,O,I]
   ·rcases nu with I|I
    ·linarith only[A,J,C,F,S,Q,P,N,B,E,n,o,s,V,hs,wx0,wx1,wx3,O,I]
    ·linarith only[A,J,C,F,Q,P,N,B,m,j,V,W,hs,wx0,wx1,wx3,O,I]
   ·rcases nu with I|I
    ·linarith only[A,J,C,F,S,Q,P,N,B,E,n,o,s,V,hs,wx0,wx1,wx3,O,I]
    ·rcases step53 k (170) with U|U
     ·linarith only[A,J,S,Q,P,N,B,m,j,V,W,hk,wx0,wx1,wx3,O,I,U]
     ·linarith only[A,J,C,F,N,B,m,j,V,W,hk,wx0,wx1,wx3,O,I,U]
   ·rcases nu with I|I
    ·linarith only[A,J,C,F,h.q.hs,Q,P,N,B,E,n,x,hs,rv,lmu,K,wx2,O,I]
    ·rcases uca nuq with U|⟨U,l⟩
     ·linarith only[A,J,C,F,Q,P,N,B,m,j,W,hs,K,wx0,wx2,O,I,U]
     ·linarith only[A,J,C,F,h.q.hr,Q,P,N,B,E,x,W,hs,K,wx0,wx2,O]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,ubL,ubM] at y
   have y2:=rest2 (by omega)
   simp only[ubq,psiSpec] at y2
   have y71:-3072+3*U67≤yT:=by linarith only[y,um67]
   have w71:-2048+2*U67≤yW:=by linarith only[y2,ur67]
   have O:=rest3 (by omega)
   norm_num[urn,eSpec] at O
   rcases nu with f|f
   ·linarith only[A,C,F,S,h.q.hs,Q,P,N,B,E,n,o,s,d,hs,lmu,K,y71,O,f]
   ·linarith only[A,C,F,Q,P,N,B,E,g,x,d,W,hs,lmu,K,y71,O,f]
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
  have hw:r+1≤w:=high.hw
  obtain ⟨g,la,lb⟩:=h.peak high
  obtain ⟨rest,hb2,hb3,one,se⟩:=cost
  rcases h.bucket hg with F|⟨F,YD⟩|⟨F,YD⟩|⟨F,YD⟩
  ·specialize one F
   simp only[Main,Mode53.spec,ubL,ubM] at one
   have extra:=mainY F
   simp only[Main,ubq,psiSpec] at extra
   specialize jm F
   simp only[Main,urn,eSpec] at jm
   rcases one with ⟨C,K,R,YC⟩|⟨C,K,R⟩|⟨C,K,R⟩|⟨C,K⟩|⟨C,K,R,YC⟩|⟨C,K,R⟩|⟨C,K,R,_⟩|⟨C,K⟩
   ·have V:-4096≤yJ:=by clear * - jm C;omega
    obtain ⟨YB,YA,YE,YN⟩:=compatibleMain67x0 (extra) C (by decide)
    linarith only[A,I,h.q.hv.2,h.q.ha,o,n,hg,hw,B,C]
   ·have V:0≤yJ:=by clear * - jm C;omega
    obtain ⟨YB,YA,YE⟩:=compatibleMain67x1 (extra) C (by decide)
    linarith only[A,I,h.q.hv.2,h.q.ha,o,n,hg,hw,B,C]
   ·have V:-2048≤yJ:=by clear * - jm C;omega
    obtain ⟨YB,YA,YE⟩:=uqj (extra) C (by decide)
    linarith only[A,E,I,o,n,M,N,U,av,yn,ya,hg,m,hw,B,C,K,R,V]
   ·have V:-2048≤yJ:=by clear * - jm C;omega
    obtain ⟨YB,YA⟩:=uqk (extra) C (by decide)
    rcases ubS h.q.hp (by decide) (460) with Q|Q
    ·linarith only[A,E,O,I,o,n,M,N,U,av,yn,ya,hg,m,B,C,K,V,Q]
    ·linarith only[A,E,O,D,J,o,n,M,N,s,av,m,B,F,C,K,V,Q]
   ·have V:-4096≤yJ:=by clear * - jm C;omega
    obtain ⟨YB,YA,YE,YN⟩:=uql (extra) C (by decide)
    rcases ubS h.q.hp (by decide) (410) with Q|Q
    ·rcases ubS h.q.hp (by decide) (409) with P|P
     ·linarith only[A,E,I,o,n,M,N,U,av,yn,ya,hg,m,B,C,K,YC,V,P]
     ·linarith only[A,E,D,J,o,n,M,N,s,av,m,B,F,C,K,YC,V,P]
    ·linarith only[A,E,D,J,o,n,M,N,um,s,m,F,C,K,YC,V,Q]
   ·have V:0≤yJ:=by clear * - jm C;omega
    obtain ⟨YB,YA,YE⟩:=uqm (extra) C (by decide)
    rcases ubS h.q.hp (by decide) (358) with Q|Q
    ·linarith only[A,E,O,I,o,n,M,N,U,av,yn,ya,hg,m,B,C,R,V,Q]
    ·rcases ubS (show (a-a%2)%2=0 by omega) (by decide) (0) with P|P
     ·linarith only[A,E,O,D,J,M,N,s,av,ay,m,B,F,C,R,V,Q,P]
     ·rcases ubS h.q.hp (by decide) (359) with d|d
      ·linarith only[A,E,O,D,J,o,n,M,N,s,av,ya,hg,B,C,R,V,P,d]
      ·linarith only[A,E,O,D,J,o,n,M,N,um,s,m,F,C,R,V,d]
   ·have V:-2048≤yJ:=by clear * - jm C;omega
    obtain ⟨YB,YA,YE,_⟩:=uiO (extra) C (by decide)
    rcases h.ubv high with ⟨Q,f⟩|⟨Q,f,YJ,x⟩|⟨Q,f,YJ,x⟩|⟨Q,f,YJ,x,YM⟩|⟨Q,f,YJ,x,YM⟩
    ·linarith only[A,E,D,J,M,h.pay.floor,av,m,B,S,g,F,C,K,R,V,f]
    ·rcases ubS h.q.hp (by decide) (341) with P|P
     ·linarith only[A,E,I,M,s,yn,ya,hg,m,B,S,C,K,R,V,Q,x,P]
     ·rcases step53 p (3399) with d|d
      ·rcases h.ueM high with ⟨YF,YH⟩|YF|⟨YF,YH,YL,YG⟩|⟨YF,YH,YL,YG⟩
       ·linarith only[A,h.q.he.2,un,B,F,C,Q,f,P,d,YH]
       ·linarith only[A,E,I,M,s,m,B,F,C,K,R,V,Q,x,P,d,YF]
       ·linarith only[A,E,D,J,M,s,m,B,F,C,K,R,V,Q,f,P,YG]
       ·linarith only[A,E,J,M,s,m,B,F,C,K,R,V,Q,f,P,YL,YG]
      ·linarith only[A,E,D,J,M,s,m,B,F,C,K,R,V,Q,f,P,d]
    ·linarith only[A,E,J,M,s,m,S,YK,g,F,C,K,R,V,Q,f,x]
    ·linarith only[A,E,D,I,M,s,m,B,g,F,C,K,R,V,Q,f,x]
    ·rcases ubS h.q.hp (by decide) (343) with P|P
     ·linarith only[A,E,D,I,M,s,m,B,g,F,C,K,R,V,Q,f,x]
     ·linarith only[A,E,D,J,M,s,m,B,YK,F,C,K,R,V,Q,x,P]
   ·have V:-4096≤yJ:=by clear * - jm C;omega
    obtain ⟨YB,YA⟩:=ued (extra) C (by decide)
    rcases se F C with ⟨Q,f⟩|Q
    ·simp only at f
     rcases h.ubv high with ⟨P,W⟩|⟨P,W,l,j⟩|⟨P,W,l,j⟩|⟨P,W,l,j,YI⟩|⟨P,W,l,j,YI⟩
     ·linarith only[A,E,O,D,J,M,h.pay.floor,av,m,B,S,g,F,C,f,V,W]
     ·linarith only[A,E,O,D,J,I,M,s,B,S,F,C,f,V,P,W,j]
     ·linarith only[A,E,O,J,M,s,m,S,YK,g,F,C,f,V,P,W,j]
     ·linarith only[A,E,O,D,I,M,s,m,B,g,F,C,f,V,P,W,j]
     ·linarith only[A,E,O,D,I,M,s,m,B,g,F,C,f,V,P,W,j]
    ·rcases h.ubv high with ⟨P,W⟩|⟨P,W,l,j⟩|⟨P,W,l,j⟩|⟨P,W,l,j,YI⟩|⟨P,W,l,j,YI⟩
     ·linarith only[A,E,O,D,J,M,h.pay.floor,av,m,B,S,g,F,K,Q,V,W]
     ·linarith only[A,E,O,D,J,I,M,s,B,S,F,K,Q,V,P,W,j]
     ·linarith only[A,E,O,J,M,s,m,S,YK,g,F,K,Q,V,P,W,j]
     ·linarith only[A,E,O,D,I,M,s,m,B,g,F,K,Q,V,P,W,j]
     ·linarith only[A,E,O,D,I,M,s,m,B,g,F,K,Q,V,P,W,j]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,ubL,ubM] at y
   have y2:=restY (by omega)
   simp only[ubq,psiSpec] at y2
   have V:=jr (by omega)
   norm_num[urn,eSpec] at V
   linarith only[A,O,D,J,o,n,M,N,U,un,av,B,S,g,F,YD,y,V]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,ubL,ubM] at y
   have y2:=restY (by omega)
   simp only[ubq,psiSpec] at y2
   have V:=jr (by omega)
   norm_num[urn,eSpec] at V
   linarith only[A,O,D,J,o,n,M,N,U,un,av,cm,B,S,g,F,y,V]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,ubL,ubM] at y
   have y2:=restY (by omega)
   simp only[ubq,psiSpec] at y2
   have V:=jr (by omega)
   norm_num[urn,eSpec] at V
   linarith only[A,O,D,J,o,n,M,N,U,un,av,B,S,g,F,YD,y,V]
end ProximityPrize.SubmissionBinaryLower.ube.ubf
end
namespace ProximityPrize.SubmissionBinaryLower.uga.Frame
open Lean (RArray)
open FQ RationalRows ube.ubf
set_option maxRecDepth 25000
set_option maxHeartbeats 240000000
theorem LF5244j (z:Site74) (J:ℚ) (b:J+4096≤2*(2*(z.x18-z.x19)+(z.x15-2*z.x19))) (pay:∀ (d:Line53) (C E:ℤ),ule .e .psi 1024 d C E → 0≤d.total 1024 z.db (2*z.dt+z.du) (z.back+z.boost) z.dt z.x14 ((z.x18-z.x19)/2) z.x10 (z.x17+z.x15-z.x19) (z.x15-2*z.x19) (z.x4+z.x5) z.x5 z.x6 (z.x8-z.x27) z.joint z.cr z.xr z.sr+C*z.mix+E*J):F5244 z:=by
 have h:=pay ⟨97895237,97895237,-95070155,20159908,57033189,-77192957,-14852571,0,4000000010,270831893,1409826,21090278,-30912384,2197354,2869359,0,1734361⟩ (0) (956452) ⟨by decide,by decide,by decide,jet75e183k20⟩
 dsimp only [F5244,holds,coords,R5244,qval,coord]
 norm_num [Line53.total,Line53.offset] at h
 linear_combination (4:ℚ)/2*h + (3825808:ℚ)/2*b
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
theorem LF5150 (z:Site74) (pay:∀ (d:Line53),ub6 .p 512 d → 0≤T0 512 z d):F5150 z:=by change (0:ℚ)≤0;exact le_rfl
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
theorem LF5133 (z:Site74) (pay:∀ (d:Line53),ub6 .p 1024 d → 0≤T0 1024 z d):F5133 z:=by change (0:ℚ)≤0;exact le_rfl
end ProximityPrize.SubmissionBinaryLower.uga.Frame

section
set_option maxHeartbeats 95000000
set_option maxRecDepth 7600
namespace ProximityPrize.SubmissionBinaryLower.ube.ubf
theorem cast75xs576k0:RulesSp73 .a 64 ⟨4000000500,2342844529,-3999999980,963834718,1036165397,-1999999975,-405855341,176042865,261898152,2000000010,0,139112135,-952831874,10416669,238207999,0,0⟩ 3637408501:=by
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
  rcases cost with ⟨C,D,f,M⟩|⟨C,D,f,M,YB⟩|⟨C,D⟩|⟨C,D,f⟩|⟨C,D⟩|⟨C,D,f⟩|⟨C,D,f⟩|⟨C,D⟩
  ·rcases h.vCases with F|⟨F,N,P,n,YD,YC⟩
   ·rcases h.ucJ with ⟨G,J⟩|⟨G,J⟩|⟨G,J,R,s⟩|⟨G,J,R,s⟩|⟨G,J,R,s⟩|⟨G,J,R,s⟩|⟨G,J,R,s⟩
    ·linarith only[B,A,h.q.hs,E,K,ue,S,V,I,C,D,F,G]
    ·rcases ubS h.q.hp (by decide) (0) with YA|YA
     ·linarith only[B,A,h.q.hK,E,K,re,U,S,I,C,D,F,G]
     ·linarith only[B,O,A,E,h.so,K,U,x,C,D,F,G,J,YA]
    ·linarith only[B,O,A,E,K,U,x,I,C,D,F,G,J,R]
    ·linarith only[B,O,A,E,K,U,x,I,C,D,F,G,J,R]
    ·linarith only[B,O,A,E,K,U,x,I,C,D,F,G,J,R]
    ·linarith only[B,O,A,E,K,U,x,I,C,D,F,G,J,R]
    ·linarith only[B,O,A,E,K,U,x,I,C,D,F,G,J,R]
   ·linarith only[B,A,E,K,Q,j,S,o,V,g,C,D,F]
  ·rcases h.ucJ with ⟨F,N⟩|⟨F,N⟩|⟨F,N,P,n⟩|⟨F,N,P,n⟩|⟨F,N,P,n⟩|⟨F,N,P,n⟩|⟨F,N,P,n⟩
   ·linarith only[B,A,E,j,S,V,I,g,m,C,D,M,F]
   ·linarith only[B,A,E,h.so,j,U,S,V,I,m,C,D,M]
   ·linarith only[B,A,E,h.so,j,U,S,V,I,C,D,M,N,P]
   ·linarith only[B,A,E,j,U,uv,l,S,o,I,D,M,N,P]
   ·linarith only[B,d,A,E,j,U,l,S,o,I,D,M,N,P]
   ·linarith only[B,A,E,j,U,l,S,o,I,g,D,M,N,P]
   ·linarith only[B,A,E,j,U,l,S,o,I,g,D,M,N,P]
  ·linarith only[B,W,d,A,h.q.hr,E,K,Q,j,S,V,I,C]
  ·linarith only[B,W,d,A,h.q.hr,E,Q,j,S,V,I,C,D]
  ·linarith only[B,W,d,A,h.q.hr,E,K,Q,j,S,V,I,C]
  ·rcases ubS h.q.hp (by decide) (7) with F|F
   ·linarith only[h.q.hv.1,o,m,C,F]
   ·rcases h.neg hz with G|⟨G,J⟩
    ·linarith only[B,W,A,E,h.so,K,U,l,S,x,o,C,F,G]
    ·linarith only[B,W,A,E,K,U,l,S,x,o,C,F,G,J]
  ·linarith only[B,W,A,E,h.so,U,uk,S,o,g,m,C,D]
  ·linarith only[B,W,A,E,h.so,K,U,uk,S,o,g,m,C]
 ·intro k r e w a H G c b v i p T u z L xT yT sp sn sB h lev hb0 N J hw hf hp cost
  norm_num[ubJ] at lev
  subst H
  obtain ⟨V,I,R,P,F,j,S,Q,U,E,O,f,K,W⟩:=h.basics
  have B:=h.pay.pole.1
  have M:=h.q.hi
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ef,gr,her,lf⟩:=h.outside N hw hf
  simp only[Mode53.far,Mode53.spec] at cost
  rcases ucN cost hp with ⟨A,C⟩|⟨A,C,D⟩|⟨A,C,D⟩|⟨A,C⟩
  ·linarith only[h.q.hL,M,h.b0,h.so,h.cz,B,I,F,E,K,J,gr,her,A,sB]
  ·linarith only[h.q.hL,M,h.b0,h.so,h.cz,B,I,F,E,K,J,gr,her,C,sB]
  ·linarith only[M,h.b0,h.so,h.cz,B,I,F,E,K,J,gr,her,A,C,sB]
  ·linarith only[h.q.hL,M,h.bi,h.cz,B,I,F,E,K,J,hw,gr,her,A,sB]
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
  have rv:2*v≤r:=by have :=h.q.hv;have :=h.q.hr;by_cases t:v=1<;>[have :=hv t;skip]<;>omega
  obtain ⟨M,nu,lmu,xmu,nuq,rest,eqn⟩:=cost
  rcases h.step R with E|E
  ·specialize eqn E
   simp only[Mode53.spec,ubL,ubM] at eqn
   rcases eqn with ⟨B,F⟩|⟨B,F,V,W⟩|⟨B,F,V,W⟩|⟨B,F,V⟩
   ·rcases nu with C|C
    ·linarith only[D,J,N,K,A,Q,S,U,O,R,P,hk,hs,hL,B,sB,C]
    ·linarith only[D,I,N,h.so,K,A,Q,S,O,R,P,hs,hL,B,sB,C]
   ·rcases nu with C|C
    ·linarith only[D,J,N,K,A,Q,S,U,O,R,P,hk,hs,B,F,sB,C]
    ·linarith only[D,I,N,h.so,K,A,Q,S,O,R,P,hs,B,F,sB,C]
   ·rcases nu with C|C
    ·linarith only[D,J,N,K,A,Q,S,U,O,R,P,hk,hs,B,F,sB,C]
    ·linarith only[D,I,N,h.so,K,A,Q,S,O,R,P,hs,B,F,sB,C]
   ·linarith only[D,J,N,K,A,f,m,O,P,hk,hs,rv,E,B,sn]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,ubL,ubM] at y
   rcases nu with B|B
   ·linarith only[I,J,N,K,A,Q,U,O,j,P,hk,hs,lmu,E,sn,sB,B]
   ·linarith only[I,J,N,K,f,U,O,n,j,P,hk,hs,rv,lmu,E,sn,B]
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
  have hw:r+1≤w:=high.hw
  obtain ⟨lm,la,lb⟩:=h.peak high
  obtain ⟨rest,hb2,hb3,one,se⟩:=cost
  rcases h.bucket hg with D|⟨D,j⟩|⟨D,j⟩|⟨D,j⟩
  ·specialize one D
   simp only[Main,Mode53.spec,ubL,ubM] at one
   rcases one with ⟨E,P,o,YF⟩|⟨E,P,o⟩|⟨E,P,o⟩|⟨E,P⟩|⟨E,P,o,YF⟩|⟨E,P,o⟩|⟨E,P,o,_⟩|⟨E,P⟩
   ·linarith only[YB,d,YD,n,f,hg,hw,A,E]
   ·linarith only[YB,d,YD,n,f,hg,hw,A,E]
   ·linarith only[F,YB,n,f,J,C,un,x,m,hg,W,hw,A,E,P,sB]
   ·linarith only[F,K,B,n,f,J,C,un,uv,x,m,hg,W,A,E,sB]
   ·rcases ubS h.q.hp (by decide) (25) with N|N
    ·linarith only[F,V,n,f,J,C,un,x,m,hg,A,la,E,P,sB,N]
    ·linarith only[F,B,d,Q,f,J,s,uv,g,W,A,D,E,P,sB,N]
   ·rcases ubS h.q.hp (by decide) (22) with N|N
    ·rcases ubS h.q.hp (by decide) (21) with I|I
     ·linarith only[V,YB,d,YD,n,f,hg,A,E,I]
     ·linarith only[F,K,V,n,f,J,C,un,x,m,hg,A,la,E,sB,N]
    ·rcases h.vCases with I|⟨I,M,R,S,l,YG⟩
     ·linarith only[F,K,YC,B,n,f,J,s,x,g,hg,A,E,sB,N,I]
     ·linarith only[F,K,B,d,Q,J,C,m,W,A,D,E,sB,N,M,YG]
   ·rcases h.vCases with N|⟨N,YA,YK,YJ,YI,YH⟩
    ·rcases h.ubv high with ⟨I,M⟩|⟨I,M,R,S⟩|⟨I,M,R,S⟩|⟨I,M,R,S,l⟩|⟨I,M,R,S,l⟩
     ·linarith only[F,YC,B,Q,J,x,m,A,lm,D,E,P,sn,sB,N,I]
     ·linarith only[F,B,YD,Q,J,s,m,A,lm,D,E,P,sn,N,I,M]
     ·linarith only[F,B,YD,Q,J,s,m,A,lm,D,E,P,sB,N,I,M]
     ·linarith only[F,YC,Q,J,s,g,W,A,lm,D,E,P,sB,N,I,M]
     ·linarith only[F,YC,Q,J,s,g,W,A,lm,D,E,P,sB,N,I,M]
    ·rcases h.ubv high with ⟨I,M⟩|⟨I,M,R,S⟩|⟨I,M,R,S⟩|⟨I,M,R,S,l⟩|⟨I,M,R,S,l⟩
     ·linarith only[YI,I]
     ·linarith only[F,B,Q,J,C,m,W,A,O,D,E,P,sn,N,YA,YH]
     ·linarith only[V,B,O,N,YA,R]
     ·linarith only[W,O,N,YA,M]
     ·linarith only[W,O,N,YA,M]
   ·rcases se D E with ⟨N,YA⟩|N
    ·simp only at YA
     linarith only[F,K,B,Q,J,s,x,m,g,W,A,O,lm,D,E,sn]
    ·rcases h.ubv high with ⟨I,M⟩|⟨I,M,R,S⟩|⟨I,M,R,S⟩|⟨I,M,R,S,l⟩|⟨I,M,R,S,l⟩
     ·linarith only[F,K,B,Q,J,uv,x,g,W,A,O,lm,D,N,sn,I]
     ·linarith only[F,K,B,Q,J,s,m,g,A,O,D,N,sn,I,M,R]
     ·linarith only[F,K,B,Q,J,s,g,A,O,high.w5,lm,D,N,sn,I,M]
     ·linarith only[F,K,B,Q,J,s,g,W,A,lm,D,N,sB,I,M,R]
     ·linarith only[F,K,B,Q,J,s,g,W,A,lm,D,N,sB,I,M,R]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,ubL,ubM] at y
   rcases hb2 D with U|⟨U,YE⟩|U
   ·linarith only[K,B,n,f,J,C,un,uv,x,m,W,A,D,j,sB,U]
   ·linarith only[V,B,n,J,C,uv,x,m,W,A,la,D,j,sB,U,YE]
   ·linarith only[K,B,Q,J,s,x,m,g,W,A,O,lm,D,j,sn,U]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,ubL,ubM] at y
   rcases hb3 D with U|⟨U,YE,YL⟩|U
   ·linarith only[K,B,n,f,J,C,un,uv,x,m,cm,W,A,D,sB,U]
   ·linarith only[B,Q,f,J,s,x,m,cm,W,A,O,la,D,sn,U,YE]
   ·linarith only[K,B,Q,J,s,x,m,g,cm,W,A,O,lm,D,sn,U]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,ubL,ubM] at y
   linarith only[K,V,B,Q,J,C,s,x,g,cm,W,A,O,la,j,sn]
end ProximityPrize.SubmissionBinaryLower.ube.ubf
end
namespace ProximityPrize.SubmissionBinaryLower.uga.Frame
open Lean (RArray)
open FQ RationalRows ube.ubf
set_option maxRecDepth 25000
set_option maxHeartbeats 240000000
theorem LF5161 (z:Site74) (pay:∀ (d:Line53) (E:ℤ),0≤d.n → 0≤d.p → 0≤d.l → RulesSp73 .a 64 d E → 0≤T0 64 z d+E*z.x23):F5161 z:=by
 have h:=pay ⟨4000000500,2342844529,-3999999980,963834718,1036165397,-1999999975,-405855341,176042865,261898152,2000000010,0,139112135,-952831874,10416669,238207999,0,0⟩ (3637408501) (by decide) (by decide) (by decide) cast75xs576k0
 dsimp only [F5161,holds,coords,R5161,qval,coord]
 norm_num [Line53.total,Line53.offset] at h
 linear_combination (2:ℚ)/2*h
end ProximityPrize.SubmissionBinaryLower.uga.Frame

section
set_option maxHeartbeats 95000000
set_option maxRecDepth 7600
namespace ProximityPrize.SubmissionBinaryLower.ube.ubf
theorem cast75xs849k0:RulesSp73 .g 1024 ⟨4000000500,4000000500,-3999999980,998556935,1001443180,-1999999975,-379781391,0,368555049,-3999999990,0,2238492050,-987771115,0,248407654,0,0⟩ 3855322384:=by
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
  rcases cost with ⟨C,F,YA,l⟩|⟨C,F⟩|⟨C,F⟩|⟨C,F⟩|⟨C,F⟩
  ·rcases h.vCases with D|⟨D,G,N,f,YC,YB⟩
   ·rcases h.ucJ with ⟨R,K⟩|⟨R,K⟩|⟨R,K,Q,j⟩|⟨R,K,Q,j⟩|⟨R,K,Q,j⟩|⟨R,K,Q,j⟩|⟨R,K,Q,j⟩
    ·linarith only[B,A,h.q.hs,O,ue,J,C,F,D,R]
    ·rcases ubS h.q.hp (by decide) (0) with s|s
     ·linarith only[B,A,h.q.hK,re,O,S,J,C,F,D]
     ·linarith only[B,M,A,W,V,O,S,C,F,D,s]
    ·linarith only[B,M,A,O,S,J,C,F,D,K,Q]
    ·linarith only[B,M,A,O,S,J,C,F,D,K,Q]
    ·linarith only[B,M,A,O,S,J,C,F,D,K,Q]
    ·linarith only[B,M,A,O,S,J,C,F,D,K,Q]
    ·linarith only[B,M,A,O,S,J,C,F,D,K,Q]
   ·linarith only[B,A,P,O,m,U,x,C,F,D]
  ·rcases h.noGPay with D|⟨D,G⟩|D
   ·linarith only[I,h.q.hv.1,h.q.hv.2,W,V,g,hz.hw,C,D]
   ·linarith only[B,E,I,A,h.q.hr,O,U,J,C,D]
   ·linarith only[B,E,I,A,P,O,d,U,J,C]
  ·rcases h.noGPay with D|⟨D,G⟩|D
   ·linarith only[I,h.q.hv.1,h.q.hv.2,W,V,g,hz.hw,C,D]
   ·linarith only[B,E,I,A,h.q.hr,O,U,J,C,D]
   ·linarith only[B,E,I,A,P,O,d,U,J,C]
  ·linarith only[B,E,I,A,h.q.hr,P,O,U,J,C]
  ·rcases h.ucJ with ⟨D,G⟩|⟨D,G⟩|⟨D,G,N,f⟩|⟨D,G,N,f⟩|⟨D,G,N,f⟩|⟨D,G,N,f⟩|⟨D,G,N,f⟩
   ·linarith only[B,E,A,n,uk,m,x,o,C,D]
   ·linarith only[B,E,A,W,V,O,S,m,x,o,C]
   ·linarith only[B,E,A,W,V,O,S,n,m,C,G,N]
   ·linarith only[B,E,A,W,V,O,S,n,m,C,G,N]
   ·linarith only[B,E,A,W,V,O,S,n,m,C,G,N]
   ·linarith only[B,E,A,W,V,O,S,n,m,C,G,N]
   ·linarith only[B,E,A,W,V,O,S,n,m,C,G,N]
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
  rcases cost with ⟨A,D⟩|⟨A,D⟩|⟨A,D,M⟩|⟨A,D,M⟩|⟨A,D⟩
  ·linarith only[F,C,E,B,h.b0,h.so,J,I,K,gr,her,A,sB]
  ·linarith only[F,C,E,B,h.b0,h.so,J,I,K,gr,her,A,sB]
  ·linarith only[F,C,E,B,h.b0,J,I,K,hw,ef,gr,her,sB]
  ·linarith only[F,C,E,B,J,I,K,hw,gr,her,A,sB]
  ·linarith only[F,C,E,B,J,I,K,hw,gr,her,A,sB]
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
  have rv:2*v≤r:=by have :=h.q.hv;have :=h.q.hr;by_cases t:v=1<;>[have :=hv t;skip]<;>omega
  obtain ⟨M,nu,lmu,xmu,nuq,rest,eqn⟩:=cost
  rcases h.step P with I|I
  ·specialize eqn I
   simp only[Mode53.spec,ubL,ubM] at eqn
   rcases eqn with ⟨C,J⟩|⟨C,J,R,W⟩|⟨C,J,R,W⟩|⟨C,J,R⟩
   ·rcases nu with E|E
    ·linarith only[F,A,D,N,K,B,S,U,P,O,hk,hL,C,sB,E]
    ·linarith only[F,A,D,N,K,Q,V,P,O,hk,hL,C,sB,E]
   ·rcases nu with E|E
    ·linarith only[F,A,D,N,K,B,S,U,P,O,hk,C,J,sB,E]
    ·linarith only[F,A,D,N,K,Q,V,P,O,hk,C,J,sB,E]
   ·rcases nu with E|E
    ·linarith only[F,A,D,N,K,B,S,U,P,O,hk,C,J,sB,E]
    ·linarith only[F,A,D,N,K,Q,V,P,O,hk,C,J,sB,E]
   ·linarith only[F,A,D,N,K,B,Q,j,hk,rv,I,C,sn]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,ubL,ubM] at y
   rcases nu with C|C
   ·linarith only[A,D,h.q.hv.2,N,K,B,S,U,f,hk,lmu,I,sn,sB,C]
   ·linarith only[A,D,N,K,B,Q,f,O,hk,rv,lmu,I,sn,C]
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
  have hw:r+1≤w:=high.hw
  obtain ⟨d,la,lb⟩:=h.peak high
  obtain ⟨rest,hb2,hb3,one,se⟩:=cost
  rcases h.bucket n with E|⟨E,f⟩|⟨E,f⟩|⟨E,f⟩
  ·specialize one E
   simp only[Main,Mode53.spec,ubL,ubM] at one
   rcases one with ⟨D,I,S,l⟩|⟨D,I,S⟩|⟨D,I,S⟩|⟨D,I⟩|⟨D,I,S,l⟩|⟨D,I,S⟩|⟨D,I,S,_⟩|⟨D,I⟩
   ·linarith only[h.q.hv.1,F,h.q.ha,W,V,n,hw,B,D]
   ·linarith only[h.q.hv.1,F,h.q.ha,W,V,n,hw,B,D]
   ·linarith only[K,C,W,V,A,x,o,n,hw,B,la,D,I,sB]
   ·linarith only[K,Q,C,J,F,W,V,A,x,o,n,B,D,sB]
   ·linarith only[K,C,J,F,W,V,A,x,o,n,B,D,I,sB]
   ·rcases ubS h.q.hp (by decide) (358) with M|M
    ·linarith only[K,Q,C,W,V,A,x,o,n,B,la,D,sB,M]
    ·linarith only[K,Q,J,F,W,V,A,uv,g,E,D,sB,M]
   ·rcases h.vCases with M|⟨M,j,YD,YC,YB,YA⟩
    ·rcases h.ubv high with ⟨O,P⟩|⟨O,P,R,U⟩|⟨O,P,R,U⟩|⟨O,P,R,U,s⟩|⟨O,P,R,U,s⟩
     ·linarith only[K,C,J,o,yn,ya,B,d,E,D,I,sB,M,O]
     ·linarith only[K,J,m,yn,ya,B,d,E,D,I,sB,M,O,R]
     ·linarith only[K,C,J,m,yn,ya,B,d,E,D,I,sB,M,O]
     ·linarith only[K,h.q.he.1,m,g,B,d,E,D,I,sB,M,O,P]
     ·linarith only[K,h.q.he.1,m,g,B,d,E,D,I,sB,M,O,P]
    ·rcases h.ubv high with ⟨O,P⟩|⟨O,P,R,U⟩|⟨O,P,R,U⟩|⟨O,P,R,U,s⟩|⟨O,P,R,U,s⟩
     ·linarith only[YB,O]
     ·linarith only[K,C,J,A,B,N,E,D,I,sn,M,j,YA]
     ·linarith only[C,J,N,M,j,R]
     ·linarith only[g,N,M,j,P]
     ·linarith only[g,N,M,j,P]
   ·rcases se E D with ⟨M,j⟩|M
    ·simp only at j
     linarith only[K,Q,C,J,F,A,m,N,high.w5,E,D,sn]
    ·linarith only[K,Q,C,J,F,A,m,N,high.w5,E,M,sn]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,ubL,ubM] at y
   linarith only[Q,C,J,F,W,V,A,x,o,B,N,E,f,sn]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,ubL,ubM] at y
   linarith only[Q,C,J,F,W,V,A,x,o,cm,B,N,E,sn]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,ubL,ubM] at y
   linarith only[Q,C,J,F,W,V,A,m,cm,B,N,la,f,sn]
end ProximityPrize.SubmissionBinaryLower.ube.ubf
end
namespace ProximityPrize.SubmissionBinaryLower.uga.Frame
open Lean (RArray)
open FQ RationalRows ube.ubf
set_option maxRecDepth 25000
set_option maxHeartbeats 240000000
theorem LF5210 (z:Site74) {sel:FifthJet.Trial} (pay:∀ (d:Line53) (C E:ℤ),uiA sel 1024 d C E → 0≤T0 1024 z d+C*z.mix+E*z.x23):F5210 z:=by
 have h:=pay ⟨4000000500,4000000500,-3999999980,998556935,1001443180,-1999999975,-379781391,0,368555049,-3999999990,0,2238492050,-987771115,0,248407654,0,0⟩ (0) (3855322384) ⟨by decide,by decide,by decide,gsp75 cast75xs849k0⟩
 dsimp only [F5210,holds,coords,R5210,qval,coord]
 norm_num [Line53.total,Line53.offset] at h
 linear_combination (2:ℚ)/1*h
end ProximityPrize.SubmissionBinaryLower.uga.Frame

section
set_option maxHeartbeats 95000000
set_option maxRecDepth 7600
namespace ProximityPrize.SubmissionBinaryLower.ube.ubf
theorem cast75xp632k0:EvenRules53 512 ⟨754226989,623211120,-624904727,349716883,259329975,-233703958,-347854142,-28327753,86578557,568249246,0,56655514,55448,0,0,0,0⟩:=by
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
  rcases cost with I|I|I
  ·rcases ubS h.q.hp (by decide) (9) with N|N
   ·rcases ubS h.q.hp (by decide) (0) with G|G
    ·rcases ubS (show (a-a%2)%2=0 by omega) (by decide) (0) with D|D
     ·linarith only[C,E,B,h.q.hK,L,A,R,J,K,hz.hw,D]
     ·linarith only[C,B,h.bi,L,A,F,J,M,K,I,G,D]
    ·rcases ubS (show (a-a%2)%2=0 by omega) (by decide) (1) with D|D
     ·linarith only[C,E,B,h.b0,L,A,J,U,S,I,G,D]
     ·linarith only[C,P,E,B,h.b0,L,A,F,J,M,I,G]
   ·linarith only[C,P,E,B,h.b0,L,A,F,J,M,I,N]
  ·linarith only[C,E,B,h.b0,L,A,F,J,M,K,hz.hw,I]
  ·linarith only[C,P,E,h.b0,L,A,F,J,Q,M,O,I]
 ·intro k r e w a H G c b v i p T u h lev hb0 E I hw
  norm_num[ubJ] at lev
  subst H
  obtain ⟨R,D,P,N,M,W,F,O,Q,L,C,V,U,S⟩:=h.basics
  have A:=h.pay.pole.1
  have K:=h.q.he.1
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  rcases ubV hb0 (by decide) (0) with J|J
  ·rcases ubV hb0 (by decide) (-1) with B|B
   ·linarith only[h.q.hc,K,h.q.hi,h.b0,h.so,A,h.limit,D,F,C,E,I,B]
   ·linarith only[h.q.hc,K,h.q.hi,h.q.hr,h.b0,h.so,A,h.limit,D,F,C,E,hw]
  ·linarith only[h.q.hc,K,h.q.hi,h.b0,h.so,A,h.limit,D,C,E,I,hw,J]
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
  have hw:r+1≤w:=high.hw
  obtain ⟨M,la,lb⟩:=h.peak high.toHigh53
  rcases ubV hb0 (by decide) (2) with O|O
  ·rcases ubV hb0 (by decide) (1) with D|D
   ·linarith only[C,R,Q,A,K,J,N,P,L,hw,B,la,D]
   ·rcases ubS h.q.hp (by decide) (204) with F|F
    ·linarith only[C,R,Q,A,K,J,N,P,L,B,la,O,F]
    ·linarith only[E,h.q.hi,C,R,Q,A,K,J,N,P,B,O,F]
  ·rcases h.bucket P with D|⟨D,I⟩|⟨D,I⟩|⟨D,I⟩
   ·rcases ubS h.q.hp (by decide) (170) with F|F
    ·linarith only[h.q.hc,h.q.ha,h.bi,A,K,J,L,B,high.w2,M,O,D,F]
    ·linarith only[h.q.hc,E,h.q.hi,h.bi,A,K,J,L,B,high.w5,M,O,D]
   ·linarith only[E,C,R,Q,A,K,J,L,B,M,la,D,I]
   ·linarith only[E,C,R,Q,A,K,J,N,L,B,M,la,D]
   ·linarith only[E,C,R,Q,A,K,J,N,L,B,M,la,I]
end ProximityPrize.SubmissionBinaryLower.ube.ubf
end
namespace ProximityPrize.SubmissionBinaryLower.uga.Frame
open Lean (RArray)
open FQ RationalRows ube.ubf
set_option maxRecDepth 25000
set_option maxHeartbeats 240000000
theorem LF5169 (z:Site74) (pay:∀ (d:Line53),ub6 .even 512 d → 0≤T0 512 z d):F5169 z:=by
 have h:=pay ⟨754226989,623211120,-624904727,349716883,259329975,-233703958,-347854142,-28327753,86578557,568249246,0,56655514,55448,0,0,0,0⟩ ⟨by decide,by decide,by decide,⟨by decide,by decide,cast75xp632k0⟩⟩
 dsimp only [F5169,holds,coords,R5169,qval,coord]
 norm_num [Line53.total,Line53.offset] at h
 linear_combination (2:ℚ)/1*h
end ProximityPrize.SubmissionBinaryLower.uga.Frame

section
set_option maxHeartbeats 95000000
set_option maxRecDepth 7600
namespace ProximityPrize.SubmissionBinaryLower.ube.ubf
theorem cast75xh40k0:EvenRules53 128 ⟨71590294,52524514,-75980580,25585438,18218463,-30080617,-25079967,3430788,38351296,102216285,0,-6861569,120,0,0,0,0⟩:=by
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
  rcases cost with I|I|I
  ·rcases h.ucJ with ⟨C,D⟩|⟨C,D⟩|⟨C,D,E,J⟩|⟨C,D,E,J⟩|⟨C,D,E,J⟩|⟨C,D,E,J⟩|⟨C,D,E,J⟩
   ·rcases h.uCases with O|⟨O,o,n,m,j⟩
    ·linarith only[B,A,h.q.hv.1,G,L,W,P,F,I,C,O]
    ·linarith only[B,h.q.he.2,A,G,U,S,N,R,M,I,C,O]
   ·linarith only[B,A,h.q.hv.1,h.q.hs,G,L,K,P,F,I,C]
   ·linarith only[B,A,G,L,K,N,F,M,I,C,D,E]
   ·linarith only[B,A,G,L,K,N,F,M,I,C,D,E]
   ·linarith only[B,A,G,L,K,N,F,M,I,C,D,E]
   ·linarith only[B,A,G,L,K,N,F,M,I,C,D,E]
   ·linarith only[B,A,G,L,K,N,F,M,I,C,D,E]
  ·linarith only[B,h.q.he.1,A,G,K,V,P,N,F,M,hz.hw,I]
  ·linarith only[B,h.q.he.2,A,G,L,K,S,P,f,Q,I]
 ·intro k r e w a H G c b v i p T u h lev hb0 D C hw
  norm_num[ubJ] at lev
  subst H
  obtain ⟨O,F,M,K,J,S,B,L,N,A,I,R,Q,P⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  rcases ubV hb0 (by decide) (-1) with E|E
  ·linarith only[h.q.hc,h.q.he.1,h.q.hi,h.bi,h.so,h.pay.pole.1,F,B,A,D,C,E]
  ·linarith only[h.q.hc,h.q.he.1,h.q.hi,h.q.hr,h.bi,h.so,h.pay.pole.1,B,A,D,C,hw]
 ·intro k r e w a H G c b v i p T u h lev hb0 high
  norm_num[ubJ] at lev
  subst H
  obtain ⟨f,S,U,J,Q,L,V,R,W,I,P,K,F,j⟩:=h.basics
  have C:=high.eq
  have N:=h.q.he.1
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have E:=high.hi
  have D:=high.src
  have hw:r+1≤w:=high.hw
  obtain ⟨M,la,lb⟩:=h.peak high.toHigh53
  rcases ubV hb0 (by decide) (2) with B|B
  ·rcases ubS h.q.hp (by decide) (51) with A|A
   ·linarith only[h.q.hv.1,h.q.ha,h.b0,J,L,I,F,E,D,C,la,B,A]
   ·linarith only[N,h.q.hi,h.bi,h.so,J,L,K,F,E,D,C,B,A]
  ·rcases h.cash67 with A|⟨A,O⟩
   ·linarith only[N,h.q.hi,h.bi,J,I,K,F,E,D,C,M,B,A]
   ·linarith only[N,h.q.hi,h.bi,L,I,K,F,E,D,C,M,B,A]
end ProximityPrize.SubmissionBinaryLower.ube.ubf
end
namespace ProximityPrize.SubmissionBinaryLower.uga.Frame
open Lean (RArray)
open FQ RationalRows ube.ubf
set_option maxRecDepth 25000
set_option maxHeartbeats 240000000
theorem LF5264 (z:Site74) (pay:∀ (d:Line53),ub6 .even 128 d → 0≤T0 128 z d):F5264 z:=by
 have h:=pay ⟨71590294,52524514,-75980580,25585438,18218463,-30080617,-25079967,3430788,38351296,102216285,0,-6861569,120,0,0,0,0⟩ ⟨by decide,by decide,by decide,⟨by decide,by decide,cast75xh40k0⟩⟩
 dsimp only [F5264,holds,coords,R5264,qval,coord]
 norm_num [Line53.total,Line53.offset] at h
 linear_combination (2:ℚ)/1*h
end ProximityPrize.SubmissionBinaryLower.uga.Frame

section
set_option maxHeartbeats 95000000
set_option maxRecDepth 7600
namespace ProximityPrize.SubmissionBinaryLower.ube.ubf
theorem cast76xa601k0:EvenRules53 2048 ⟨142895090,125000500,-249999980,71473553,53526562,-89210796,-71421084,0,107192796,285614438,0,0,120,0,0,0,0⟩:=by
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
  rcases cost with J|J|J
  ·rcases h.vCases with C|⟨C,D,L,K,V,U⟩
   ·linarith only[lev,A,h.q.hs,h.b0,I,G,M,F,J,C]
   ·linarith only[lev,A,E,I,G,M,P,O,J,C]
  ·rcases h.ucJ with ⟨C,D⟩|⟨C,D⟩|⟨C,D,L,K⟩|⟨C,D,L,K⟩|⟨C,D,L,K⟩|⟨C,D,L,K⟩|⟨C,D,L,K⟩
   ·linarith only[lev,A,B,E,I,G,M,F,hz.hw,J]
   ·linarith only[lev,A,h.b0,I,G,h.limit,M,Q,P,J,D]
   ·linarith only[lev,A,B,E,N,I,G,M,F,J]
   ·linarith only[lev,A,B,N,h.b0,I,G,M,F,J]
   ·linarith only[lev,A,B,E,N,I,G,M,F,J]
   ·linarith only[lev,A,B,E,I,G,M,F,hz.hw,J]
   ·linarith only[lev,A,B,E,I,G,M,F,hz.hw,J]
  ·linarith only[lev,A,h.q.he.2,E,N,I,G,M,O,J]
 ·intro k r e w a H G c b v i p T u h lev hb0 D C hw
  norm_num[ubJ] at lev
  obtain ⟨O,B,M,K,J,S,N,L,E,F,I,R,Q,P⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  rcases ubV hb0 (by omega) (0) with A|A
  ·linarith only[lev,h.q.hc,h.q.hi,h.q.hs,h.bi,h.so,B,E,D,C,A]
  ·linarith only[lev,h.q.hc,h.q.he.1,h.q.hi,h.bi,h.so,B,D,C,hw,A]
 ·intro k r e w a H G c b v i p T u h lev hb0 high
  norm_num[ubJ] at lev
  obtain ⟨Q,B,N,L,K,U,O,M,P,F,I,S,E,R⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have D:=high.hi
  have C:=high.src
  have hw:r+1≤w:=high.hw
  obtain ⟨J,la,lb⟩:=h.peak high.toHigh53
  rcases ubV hb0 (by omega) (2) with A|A
  ·linarith only[lev,h.q.he.1,h.q.hi,h.b0,h.so,B,F,I,E,D,C,high.eq,A]
  ·linarith only[lev,h.q.he.1,h.q.hi,h.bi,B,E,D,C,high.eq,high.w5,J,A]
end ProximityPrize.SubmissionBinaryLower.ube.ubf
end
namespace ProximityPrize.SubmissionBinaryLower.uga.Frame
open Lean (RArray)
open FQ RationalRows ube.ubf
set_option maxRecDepth 25000
set_option maxHeartbeats 240000000
theorem LF6017 (z:Site74) (pay:∀ (d:Line53),ub6 .even 2048 d → 0≤T0 2048 z d):F6017 z:=by
 have h:=pay ⟨142895090,125000500,-249999980,71473553,53526562,-89210796,-71421084,0,107192796,285614438,0,0,120,0,0,0,0⟩ ⟨by decide,by decide,by decide,⟨by decide,by decide,cast76xa601k0⟩⟩
 dsimp only [F6017,holds,coords,R6017,qval,coord]
 norm_num [Line53.total,Line53.offset] at h
 linear_combination (2:ℚ)/1*h
end ProximityPrize.SubmissionBinaryLower.uga.Frame

section
set_option maxHeartbeats 95000000
set_option maxRecDepth 7600
namespace ProximityPrize.SubmissionBinaryLower.ube.ubf
theorem cast76xa80k0:Rules53 .f 128 ⟨51356130,50936406,-48536977,18128879,21907239,-40035978,-7052557,0,9764742,73718396,0,990311,-15875314,0,1152110,0,375566⟩:=by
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
  rcases cost with ⟨E,C,l,K⟩|⟨E,C⟩|⟨tn71,C⟩
  ·rcases h.ucJ with ⟨G,O⟩|⟨G,O⟩|⟨G,O,Q,f⟩|⟨G,O,Q,f⟩|⟨G,O,Q,f⟩|⟨G,O,Q,f⟩|⟨G,O,Q,f⟩
   ·rcases h.uCases with F|⟨F,R,W,V,YA⟩
    ·rcases ubS h.modT (by decide) (0) with U|U
     ·linarith only[G,F,U]
     ·linarith only[B,D,A,h.q.hs,J,x,N,E,C,K,F,U]
    ·linarith only[B,I,D,J,g,s,P,E,C,K,G,F]
   ·rcases step53 k (-1) with F|F
    ·linarith only[B,A,h.q.hs,h.so,x,S,n,d,C,K,G,F]
    ·rcases step53 i (0) with U|U
     ·linarith only[B,A,h.b0,J,h.so,j,S,P,N,E,C,K]
     ·linarith only[B,h.q.hv.2,h.q.hr,J,S,n,E,C,K,G,F,U]
   ·rcases ubS h.q.hp (by decide) (0) with F|F
    ·linarith only[I,E,O,Q,F]
    ·linarith only[B,I,D,A,h.so,S,N,E,C,K,G,F]
   ·linarith only[B,I,D,A,J,S,N,E,C,K,G,O,Q]
   ·linarith only[B,I,D,A,J,S,N,E,C,K,G,O,Q]
   ·linarith only[B,I,D,A,J,S,N,E,C,K,G,O,Q]
   ·linarith only[B,I,D,A,J,S,N,E,C,K,G,O,Q]
  ·rcases h.noGPay with G|⟨G,O⟩|G
   ·linarith only[m,A,h.q.hv.2,h.b0,h.so,az,hz.hw,E,G]
   ·linarith only[B,M,D,A,J,x,ur,P,N,E,C,G]
   ·rcases h.ucJ with ⟨F,R⟩|⟨F,R⟩|⟨F,R,W,V⟩|⟨F,R,W,V⟩|⟨F,R,W,V⟩|⟨F,R,W,V⟩|⟨F,R,W,V⟩
    ·linarith only[B,M,D,A,h.q.hr,J,j,P,N,E,C,F]
    ·linarith only[B,M,I,D,J,h.limit,j,S,n,P,E,C,R]
    ·linarith only[B,M,m,D,A,J,j,S,P,N,E,C]
    ·linarith only[B,M,m,D,A,J,j,S,P,N,E,C]
    ·linarith only[B,M,m,D,A,J,j,S,P,N,E,C]
    ·linarith only[B,M,D,A,J,j,S,P,N,hz.hw,E,C]
    ·linarith only[B,M,D,A,J,j,S,P,N,hz.hw,E,C]
  ·have tf:4*(k-r+w)≤ -128:=by omega
   rcases ubS h.q.hp (by decide) (15) with G|G
   ·linarith only[A,n,o,tf,G]
   ·rcases ubV hb0 (by decide) (-2) with F|F
    ·linarith only[B,M,I,D,J,S,s,n,d,o,C,F]
    ·linarith only[B,M,D,h.so,S,g,s,n,d,C,G,F]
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
  rcases cost with ⟨B,A⟩|⟨B,A⟩
  ·rcases hf with K|K
   ·rcases more (by omega) with C|C
    ·linarith only[F,D,E,h.q.hv.1,h.b0,h.so,h.pay.pole.1,R,P,Q,J,I,A,K,C]
    ·linarith only[F,D,E,h.b0,h.so,N,M,J,I,O,B,A,C]
   ·rcases more (by omega) with C|C
    ·linarith only[F,D,E,h.q.hv.1,h.b0,h.so,h.pay.pole.1,R,P,Q,J,I,B,A,C]
    ·linarith only[F,D,E,h.b0,h.so,N,M,J,I,O,B,A,C]
  ·linarith only[F,D,E,h.b0,h.so,N,M,J,I,O,gr,B,A]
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
  have rv:2*v≤r:=by have :=h.q.hv;have :=h.q.hr;by_cases t:v=1<;>[have :=hv t;skip]<;>omega
  obtain ⟨M,nu,lmu,xmu,nuq,rest,eqn⟩:=cost
  rcases h.step P with F|F
  ·specialize eqn F
   simp only[Mode53.spec,ubL,ubM] at eqn
   rcases eqn with ⟨E,K⟩|⟨E,K,O,N⟩|⟨E,K,O,N⟩|⟨E,K,O⟩
   ·rcases nu with D|D
    ·linarith only[I,A,C,n,J,B,Q,j,m,P,hk,hs,hL,E,K,D]
    ·linarith only[I,A,C,J,V,S,P,W,hk,hs,hL,E,K,D]
   ·rcases nu with D|D
    ·linarith only[I,A,C,n,J,B,Q,j,m,P,hk,hs,E,K,N,D]
    ·linarith only[I,A,C,J,V,S,P,W,hk,hs,E,K,N,D]
   ·rcases nu with D|D
    ·linarith only[I,A,C,n,J,B,Q,j,m,P,hk,hs,E,K,N,D]
    ·linarith only[I,A,C,J,V,S,P,W,hk,hs,E,K,N,D]
   ·rcases nu with D|D
    ·linarith only[I,A,C,h.q.hs,J,B,Q,U,hk,hs,rv,lmu,F,O,D]
    ·linarith only[I,A,C,h.q.hs,J,B,U,hk,hs,rv,F,E,O]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,ubL,ubM] at y
   rcases nu with E|E
   ·linarith only[A,C,h.q.hs,J,B,o,Q,f,hk,hs,rv,lmu,F,y,E]
   ·rcases uca nuq with D|⟨D,s⟩
    ·linarith only[A,C,J,V,S,f,W,hk,hs,lmu,F,y,E,D]
    ·rcases ubS h.modT (by decide) (89) with R|R
     ·linarith only[A,C,h.q.hs,J,B,U,f,hk,hs,rv,F,y,E,D]
     ·linarith only[A,C,h.q.hs,J,U,f,hk,hs,rv,F,y,E,D,R]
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
  have hw:r+1≤w:=high.hw
  obtain ⟨d,la,lb⟩:=h.peak high
  obtain ⟨rest,hb2,hb3,one,se⟩:=cost
  rcases h.bucket g with I|⟨I,j⟩|⟨I,j⟩|⟨I,j⟩
  ·specialize one I
   simp only[Main,Mode53.spec,ubL,ubM] at one
   rcases one with ⟨C,J,M,n⟩|⟨C,J,M⟩|⟨C,J,M⟩|⟨C,J⟩|⟨C,J,M,n⟩|⟨C,J,M⟩|⟨C,J,M,_⟩|⟨C,J⟩
   ·linarith only[F,h.q.hv.2,h.q.ha,R,U,g,hw,A,C]
   ·linarith only[F,h.q.hv.2,h.q.ha,R,U,g,hw,A,C]
   ·linarith only[E,F,R,U,K,un,s,g,m,hw,A,C,J,M]
   ·linarith only[E,O,B,D,F,R,U,K,s,g,A,la,C,J]
   ·rcases h.cash67 with N|⟨N,YA⟩
    ·linarith only[E,B,D,F,R,U,x,yn,ya,g,A,C,J,n,N]
    ·rcases h.uCases with Q|⟨Q,W,o,l,YC⟩
     ·rcases ubS h.q.hp (by decide) (51) with P|P
      ·linarith only[E,F,R,yn,ya,g,m,A,la,C,J,n,N,Q,P]
      ·linarith only[E,B,D,R,U,m,I,C,J,n,N,Q,P]
     ·linarith only[E,B,D,F,R,U,uv,g,A,C,J,n,N,o]
   ·rcases ubS h.q.hp (by decide) (44) with N|N
    ·linarith only[E,O,F,R,K,un,s,g,m,A,la,C,M,N]
    ·rcases step53 k (83) with Q|Q
     ·rcases h.cash67 with P|⟨P,YF⟩
      ·linarith only[E,O,F,R,U,x,m,I,C,M,N,Q,P]
      ·linarith only[E,O,F,R,U,s,m,A,I,C,M,N,Q,P]
     ·rcases ubS h.q.hp (by decide) (45) with P|P
      ·rcases h.cash67 with YB|⟨YB,YE⟩
       ·linarith only[E,O,B,D,V,x,m,I,C,M,N,Q,YB]
       ·linarith only[E,O,D,R,U,s,m,A,I,C,M,N,Q,YB]
      ·linarith only[E,O,B,D,V,um,x,m,I,C,M,Q,P]
   ·rcases h.cash67 with N|⟨N,YA⟩
    ·rcases h.ubv high with ⟨Q,W⟩|⟨Q,W,o,l⟩|⟨Q,W,o,l⟩|⟨Q,W,o,l,YC⟩|⟨Q,W,o,l,YC⟩
     ·linarith only[N,Q]
     ·rcases ubS h.q.hp (by decide) (42) with P|P
      ·linarith only[E,h.q.he.2,F,V,x,yn,ya,g,A,S,C,J,M,N,P]
      ·linarith only[E,B,D,V,x,m,A,I,C,J,M,N,W,P]
     ·rcases ubS h.q.hp (by decide) (190) with P|P
      ·linarith only[E,D,V,x,A,S,high.w5,d,I,C,J,M,N,W]
      ·linarith only[h.q.he.2,F,R,U,hw,C,W,P]
     ·linarith only[E,B,D,V,x,m,A,d,I,C,J,M,N,W]
     ·linarith only[E,B,D,V,x,m,A,d,I,C,J,M,N,W]
    ·rcases h.uCases with Q|⟨Q,W,o,l,YC⟩
     ·rcases ubS h.q.hp (by decide) (42) with P|P
      ·linarith only[E,h.q.he.2,V,yn,ya,g,A,S,d,C,J,M,N,Q,P]
      ·linarith only[E,B,D,V,m,A,d,I,C,J,M,N,Q,P]
     ·linarith only[E,B,D,V,uv,A,d,I,C,J,M,N,Q,o]
   ·rcases se I C with ⟨N,YA⟩|N
    ·simp only at YA
     linarith only[E,O,B,D,V,x,s,m,A,S,d,I,C,YA]
    ·linarith only[E,O,B,D,V,x,s,m,A,S,d,I,J,N]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,ubL,ubM] at y
   rcases hb2 I with f|⟨f,YD⟩|f
   ·linarith only[O,B,D,F,R,U,K,s,A,la,I,j,y,f]
   ·linarith only[B,D,F,R,U,K,s,A,la,I,j,y,f,YD]
   ·linarith only[O,B,D,V,x,s,m,A,S,d,I,j,y,f]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,ubL,ubM] at y
   rcases hb3 I with f|⟨f,YD,YG⟩|f
   ·linarith only[O,B,D,F,R,U,K,s,cm,A,la,I,y,f]
   ·linarith only[B,D,R,U,K,un,s,cm,S,d,I,y,f,YD]
   ·linarith only[O,B,D,V,x,s,cm,m,A,S,d,I,y,f]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,ubL,ubM] at y
   linarith only[O,B,D,F,R,U,K,s,A,S,la,I,j,y]
end ProximityPrize.SubmissionBinaryLower.ube.ubf
end
namespace ProximityPrize.SubmissionBinaryLower.uga.Frame
open Lean (RArray)
open FQ RationalRows ube.ubf
set_option maxRecDepth 25000
set_option maxHeartbeats 240000000
theorem LF6023 (z:Site74) (pay:∀ (d:Line53),ub6 .f 128 d → 0≤T0 128 z d):F6023 z:=by
 have h:=pay ⟨51356130,50936406,-48536977,18128879,21907239,-40035978,-7052557,0,9764742,73718396,0,990311,-15875314,0,1152110,0,375566⟩ ⟨by decide,by decide,by decide,cast76xa80k0⟩
 dsimp only [F6023,holds,coords,R6023,qval,coord]
 norm_num [Line53.total,Line53.offset] at h
 linear_combination (2:ℚ)/1*h
end ProximityPrize.SubmissionBinaryLower.uga.Frame

section
set_option maxHeartbeats 95000000
set_option maxRecDepth 7600
namespace ProximityPrize.SubmissionBinaryLower.ube.ubf
theorem cast76xb33k15:Rules53 .a 64 ⟨26533635,20274335,-15252106,6701819,9724155,-16425834,-1075039,0,3553362,10,403131,1289857,-8537338,1442438,652170,989219,197407⟩:=by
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
  rcases cost with ⟨F,G,W,s⟩|⟨F,G,W,s,YC⟩|⟨F,G⟩|⟨F,G,W⟩|⟨F,G⟩|⟨F,G,W⟩|⟨F,G,W⟩|⟨F,G⟩
  ·rcases ubS (show (a-a%2)%2=0 by omega) (by decide) (3) with m|m
   ·rcases h.neg hz with O|⟨O,n⟩
    ·rcases h.cash67 with U|⟨U,YD⟩
     ·rcases ubS (show (a-a%2)%2=0 by omega) (by decide) (0) with K|K
      ·rcases h.ucJ with ⟨V,l⟩|⟨V,l⟩|⟨V,l,YG,YK⟩|⟨V,l,YG,YK⟩|⟨V,l,YG,YK⟩|⟨V,l,YG,YK⟩|⟨V,l,YG,YK⟩
       ·linarith only[U,V]
       ·rcases step53 i (0) with YF|YF
        ·linarith only[B,A,YN,J,YA,M,Q,un,j,g,S,F,G,W,s]
        ·linarith only[B,A,I,J,YA,M,Q,j,d,F,G,W,s,U,YF]
       ·linarith only[B,f,R,J,M,Q,j,ay,d,F,G,W,s,U,K,l,YG]
       ·linarith only[B,f,R,J,M,Q,j,ay,d,F,G,W,s,U,K,l,YG]
       ·linarith only[B,f,R,J,M,Q,j,ay,d,F,G,W,s,U,K,l,YG]
       ·linarith only[B,f,R,J,M,j,ay,d,F,G,W,s,U,K,l,YG,YK]
       ·linarith only[B,f,R,J,M,j,ay,d,F,G,W,s,U,K,l,YG,YK]
      ·linarith only[B,R,A,J,M,Q,N,un,j,ue,ya,S,F,G,W,s,K]
     ·linarith only[B,R,A,J,M,Q,ue,S,kz,F,G,W,s,U]
    ·linarith only[B,R,J,M,Q,YM,un,ue,g,F,G,W,s,O,n]
   ·linarith only[B,f,R,J,YA,M,Q,N,um,j,ya,d,F,G,W,s,m]
  ·rcases h.ucJ with ⟨m,YB⟩|⟨m,YB⟩|⟨m,YB,YI,YL⟩|⟨m,YB,YI,YL⟩|⟨m,YB,YI,YL⟩|⟨m,YB,YI,YL⟩|⟨m,YB,YI,YL⟩
   ·linarith only[B,R,A,J,YA,Q,un,ue,S,F,G,W,s,YC,m]
   ·rcases h.noGPay with O|⟨O,n⟩|O
    ·linarith only[B,R,A,J,Q,un,j,ue,S,kz,F,G,W,s,YC]
    ·linarith only[m,O]
    ·rcases ubS (show (a-a%2)%2=0 by omega) (by decide) (0) with U|U
     ·linarith only[B,R,A,J,Q,un,j,ue,S,kz,F,G,W,s,YC]
     ·linarith only[B,R,A,J,Q,N,un,j,ue,ya,S,F,G,W,s,YC,U]
   ·linarith only[B,f,R,A,J,Q,j,S,F,G,W,s,YC,m,YB,YI]
   ·linarith only[B,f,R,A,J,Q,j,S,F,G,W,s,YC,m,YB,YI]
   ·linarith only[B,f,R,A,J,Q,j,S,F,G,W,s,YC,m,YB,YI]
   ·linarith only[B,f,R,A,J,j,S,F,G,W,s,YC,m,YB,YI,YL]
   ·linarith only[B,A,J,YA,j,d,S,F,G,W,s,YC,m,YB,YI,YL]
  ·rcases h.noGPay with m|⟨m,YB⟩|m
   ·linarith only[B,D,E,C,A,J,M,Q,um,j,d,S,az,F,G,m]
   ·rcases h.cash67 with O|⟨O,n⟩
    ·linarith only[m,O]
    ·linarith only[B,D,E,C,R,A,J,M,h.pay.floor,av,ur,yn,ya,S,F,G,n]
   ·rcases h.ucJ with ⟨O,n⟩|⟨O,n⟩|⟨O,n,YE,x⟩|⟨O,n,YE,x⟩|⟨O,n,YE,x⟩|⟨O,n,YE,x⟩|⟨O,n,YE,x⟩
    ·rcases h.cash67 with U|⟨U,YD⟩
     ·linarith only[O,U]
     ·linarith only[B,D,E,C,A,J,M,un,ur,yn,ya,S,az,F,G,m,YD]
    ·linarith only[B,D,E,f,A,J,M,N,un,j,d,g,F,G,m,n]
    ·rcases h.ucM with U|U|U|U|⟨U,YD⟩|U|U|U
     ·linarith only[O,U]
     ·linarith only[n,U]
     ·linarith only[B,D,E,C,R,A,I,J,M,j,S,F,G,O,x,U]
     ·rcases ubS h.q.hp (by decide) (5) with K|K
      ·rcases ubS (show (a-a%2)%2=0 by omega) (by decide) (10) with V|V
       ·linarith only[B,D,E,C,A,P,I,J,M,N,j,S,F,G,O,U]
       ·linarith only[B,D,E,C,A,J,M,N,j,ya,d,S,F,G,O,U,V]
      ·linarith only[B,D,E,C,A,P,J,M,h.pay.floor,j,S,az,F,G,O,K]
     ·linarith only[B,D,E,A,I,J,M,N,j,d,S,F,G,O,U,YD]
     ·linarith only[B,D,E,C,I,J,M,j,d,S,hz.hw,F,G,O,YE,U]
     ·linarith only[B,D,E,A,I,J,M,N,j,d,S,hz.hw,F,G,O,U]
     ·linarith only[B,D,E,A,I,J,M,N,j,d,S,hz.hw,F,G,O,U]
    ·rcases h.zero67 with U|U|U|⟨U,YD⟩|U|U|U
     ·linarith only[O,U]
     ·linarith only[n,U]
     ·rcases h.ucM with K|K|K|K|⟨K,o⟩|K|K|K
      ·linarith only[O,K]
      ·linarith only[n,K]
      ·linarith only[B,D,E,C,R,A,I,J,M,j,S,F,G,O,U,K]
      ·linarith only[B,D,E,C,A,P,I,J,M,N,j,S,F,G,O,K]
      ·linarith only[B,D,E,A,I,J,M,N,j,d,S,F,G,O,K,o]
      ·linarith only[B,D,E,C,A,I,J,M,j,S,F,G,O,YE,x,K]
      ·linarith only[B,D,E,C,A,I,J,M,N,j,d,S,F,G,O,K]
      ·linarith only[B,D,E,C,A,I,J,M,N,j,d,S,F,G,O,K]
     ·rcases h.ucM with K|K|K|K|⟨K,o⟩|K|K|K
      ·linarith only[O,K]
      ·linarith only[n,K]
      ·linarith only[B,D,E,R,A,I,J,M,j,S,hz.hw,F,G,O,YD,K]
      ·linarith only[B,D,E,C,A,I,J,M,N,j,d,S,F,G,O,K]
      ·linarith only[B,D,E,A,I,J,M,N,j,g,S,F,G,O,K,o]
      ·linarith only[B,D,E,C,A,I,J,M,j,S,F,G,O,YE,U,K]
      ·linarith only[B,D,E,C,A,P,I,J,M,N,j,S,F,G,O,K]
      ·linarith only[B,D,E,C,A,P,I,J,M,N,j,S,F,G,O,K]
     ·linarith only[B,D,E,C,R,A,I,J,M,j,S,F,G,O,x,U]
     ·rcases h.ucM with K|K|K|K|⟨K,o⟩|K|K|K
      ·linarith only[O,K]
      ·linarith only[n,K]
      ·linarith only[B,D,E,C,A,I,J,M,j,S,F,G,O,x,U,K]
      ·linarith only[B,D,E,C,A,I,J,M,N,j,d,S,F,G,O,K]
      ·linarith only[B,D,E,A,I,J,M,N,j,g,S,F,G,O,K,o]
      ·linarith only[B,D,E,C,A,I,J,M,j,S,F,G,O,YE,x,K]
      ·linarith only[B,D,E,C,A,P,I,J,M,N,j,S,F,G,O,K]
      ·linarith only[B,D,E,C,A,I,J,M,N,j,d,S,F,G,O,K]
     ·rcases h.ucM with K|K|K|K|⟨K,o⟩|K|K|K
      ·linarith only[O,K]
      ·linarith only[n,K]
      ·linarith only[B,D,E,C,A,I,J,M,j,S,F,G,O,x,U,K]
      ·linarith only[B,D,E,C,A,I,J,M,N,j,d,S,F,G,O,K]
      ·rcases ubS (show (a-a%2)%2=0 by omega) (by decide) (0) with V|V
       ·linarith only[B,D,E,C,R,A,I,J,M,j,ay,S,F,G,O,o,V]
       ·linarith only[B,D,E,A,J,M,N,un,j,ya,g,S,F,G,K,o,V]
      ·linarith only[B,D,E,C,A,I,J,M,j,S,F,G,O,YE,x,K]
      ·linarith only[B,D,E,C,A,I,J,M,N,j,d,S,F,G,O,K]
      ·linarith only[B,D,E,C,A,I,J,M,N,j,d,S,F,G,O,K]
    ·rcases h.zero67 with U|U|U|⟨U,YD⟩|U|U|U
     ·linarith only[O,U]
     ·linarith only[n,U]
     ·linarith only[B,D,E,C,A,I,J,M,j,d,S,F,G,O,YE,x]
     ·linarith only[B,D,E,R,A,I,J,M,j,g,S,F,G,O,x,U]
     ·linarith only[B,D,E,C,A,I,J,M,j,d,S,F,G,O,YE,x]
     ·linarith only[B,D,E,C,A,I,J,M,j,d,S,F,G,O,x,U]
     ·linarith only[B,D,E,C,A,P,I,J,M,j,S,F,G,O,x,U]
    ·rcases h.neg hz with U|⟨U,YD⟩
     ·rcases h.zero67 with K|K|K|⟨K,o⟩|K|K|K
      ·linarith only[O,K]
      ·linarith only[n,K]
      ·rcases h.ucM with V|V|V|V|⟨V,l⟩|V|V|V
       ·linarith only[O,V]
       ·linarith only[n,V]
       ·linarith only[B,D,E,C,R,A,I,J,M,j,S,F,G,O,K,V]
       ·linarith only[B,D,E,C,A,P,I,J,M,N,j,S,F,G,O,V]
       ·linarith only[B,D,E,C,A,P,I,J,M,N,j,S,F,G,O,l]
       ·linarith only[B,D,E,C,A,P,I,J,M,j,S,F,G,O,x,V]
       ·linarith only[B,D,E,C,A,I,J,M,N,j,d,S,F,G,O,V]
       ·linarith only[B,D,E,C,A,I,J,M,N,j,d,S,F,G,O,V]
      ·rcases h.ucM with V|V|V|V|⟨V,l⟩|V|V|V
       ·linarith only[O,V]
       ·linarith only[n,V]
       ·linarith only[B,D,E,C,R,A,I,J,M,j,S,F,G,O,o,V]
       ·linarith only[B,D,E,C,A,P,I,J,M,N,j,S,F,G,O,V]
       ·linarith only[B,D,E,C,A,P,I,J,M,N,j,S,F,G,O,l]
       ·linarith only[B,D,E,C,A,I,J,M,j,d,S,F,G,O,x,V]
       ·linarith only[B,D,E,C,A,P,I,J,M,N,j,S,F,G,O,V]
       ·linarith only[B,D,E,C,A,P,J,M,N,un,j,g,S,F,G,V]
      ·linarith only[B,D,E,C,A,P,I,J,M,j,S,F,G,O,x,K]
      ·rcases h.ucM with V|V|V|V|⟨V,l⟩|V|V|V
       ·linarith only[O,V]
       ·linarith only[n,V]
       ·linarith only[B,D,E,C,A,I,J,M,j,S,F,G,O,x,K,V]
       ·linarith only[B,D,E,C,A,I,J,M,N,j,d,S,F,G,O,V]
       ·linarith only[B,D,E,C,A,P,I,J,M,N,j,S,F,G,O,l]
       ·linarith only[B,D,E,C,A,P,I,J,M,j,S,F,G,O,x,V]
       ·linarith only[B,D,E,C,A,I,J,M,N,j,d,S,F,G,O,V]
       ·linarith only[B,D,E,C,A,P,J,M,N,un,j,g,S,F,G,V]
      ·rcases h.ucM with V|V|V|V|⟨V,l⟩|V|V|V
       ·linarith only[O,V]
       ·linarith only[n,V]
       ·linarith only[B,D,E,A,I,J,M,j,S,hz.hw,F,G,O,x,K,V]
       ·linarith only[B,D,E,C,A,I,J,M,N,j,d,S,F,G,O,V]
       ·linarith only[B,D,E,C,A,P,J,M,N,un,j,g,S,F,G,l]
       ·linarith only[B,D,E,C,A,P,J,M,un,j,g,S,F,G,x,V]
       ·linarith only[B,D,E,C,A,P,J,M,N,un,j,g,S,F,G,V]
       ·linarith only[B,D,E,C,A,P,J,M,N,un,j,g,S,F,G,V]
     ·rcases h.zero67 with K|K|K|⟨K,o⟩|K|K|K
      ·linarith only[O,K]
      ·linarith only[n,K]
      ·linarith only[B,D,E,C,R,I,J,M,N,un,j,g,F,G,U,K]
      ·linarith only[B,D,E,C,R,J,M,N,un,j,ue,g,F,G,U,o]
      ·linarith only[B,D,E,C,R,I,J,M,un,j,yn,ya,g,F,G,U,K]
      ·linarith only[B,D,E,R,I,J,M,N,un,j,ue,g,F,G,U,K]
      ·linarith only[B,D,E,R,A,I,J,M,N,un,j,g,F,G,U,K]
    ·rcases h.zero67 with U|U|U|⟨U,YD⟩|U|U|U
     ·linarith only[O,U]
     ·linarith only[n,U]
     ·rcases h.ucM with K|K|K|K|⟨K,o⟩|K|K|K
      ·linarith only[O,K]
      ·linarith only[n,K]
      ·linarith only[B,D,E,C,R,A,I,J,M,j,S,F,G,O,U,K]
      ·linarith only[B,D,E,C,A,P,I,J,M,N,j,S,F,G,O,K]
      ·linarith only[B,D,E,C,A,P,I,J,M,N,j,S,F,G,O,o]
      ·linarith only[B,D,E,C,A,I,J,M,j,d,S,F,G,O,x,K]
      ·linarith only[B,D,E,C,A,P,I,J,M,N,j,S,F,G,O,K]
      ·linarith only[B,D,E,C,A,P,I,J,M,N,j,S,F,G,O,K]
     ·rcases h.ucM with K|K|K|K|⟨K,o⟩|K|K|K
      ·linarith only[O,K]
      ·linarith only[n,K]
      ·linarith only[B,D,E,C,R,A,I,J,M,j,S,F,G,O,YD,K]
      ·linarith only[B,D,E,C,A,P,I,J,M,N,j,S,F,G,O,K]
      ·linarith only[B,D,E,C,A,P,I,J,M,N,j,S,F,G,O,o]
      ·linarith only[B,D,E,C,A,P,I,J,M,j,S,F,G,O,x,K]
      ·linarith only[B,D,E,C,A,P,I,J,M,N,j,S,F,G,O,K]
      ·linarith only[B,D,E,C,A,I,J,M,N,j,d,S,F,G,O,K]
     ·linarith only[B,D,E,C,A,P,I,J,M,j,S,F,G,O,x,U]
     ·rcases h.ucM with K|K|K|K|⟨K,o⟩|K|K|K
      ·linarith only[O,K]
      ·linarith only[n,K]
      ·linarith only[B,D,E,C,A,I,J,M,j,S,F,G,O,x,U,K]
      ·linarith only[B,D,E,C,A,P,I,J,M,N,j,S,F,G,O,K]
      ·linarith only[B,D,E,C,A,P,I,J,M,N,j,S,F,G,O,o]
      ·linarith only[B,D,E,C,A,P,I,J,M,j,S,F,G,O,x,K]
      ·linarith only[B,D,E,C,A,P,I,J,M,N,j,S,F,G,O,K]
      ·linarith only[B,D,E,C,A,I,J,M,N,j,d,S,F,G,O,K]
     ·rcases h.ucM with K|K|K|K|⟨K,o⟩|K|K|K
      ·linarith only[O,K]
      ·linarith only[n,K]
      ·linarith only[B,D,E,C,A,I,J,M,j,S,F,G,O,x,U,K]
      ·linarith only[B,D,E,C,A,P,I,J,M,N,j,S,F,G,O,K]
      ·linarith only[B,D,E,C,A,I,J,M,N,j,d,S,F,G,O,o]
      ·linarith only[B,D,E,C,A,P,I,J,M,j,S,F,G,O,x,K]
      ·linarith only[B,D,E,C,A,P,I,J,M,N,j,S,F,G,O,K]
      ·linarith only[B,D,E,C,A,P,I,J,M,N,j,S,F,G,O,K]
  ·rcases h.noGPay with m|⟨m,YB⟩|m
   ·linarith only[B,D,E,C,A,J,Q,um,j,d,S,az,F,G,W,m]
   ·linarith only[B,D,E,C,A,I,J,h.pay.floor,av,d,g,S,F,G,W,YB]
   ·linarith only[B,D,E,C,A,J,YM,j,av,d,g,S,F,G,W,m]
  ·rcases h.noGPay with m|⟨m,YB⟩|m
   ·linarith only[C,A,P,YN,YA,az,hz.hw,F,m]
   ·linarith only[B,D,E,C,A,I,J,M,h.pay.floor,av,d,g,S,F,G,YB]
   ·linarith only[B,D,E,A,J,M,YM,j,av,d,g,S,hz.hw,F,G,m]
  ·rcases ubS h.q.hp (by decide) (7) with m|m
   ·linarith only[A,d,YO,F,m]
   ·rcases h.cash67 with O|⟨O,n⟩
    ·rcases ubS (show (a-a%2)%2=0 by omega) (by decide) (16) with U|U
     ·rcases h.ucJ with ⟨K,o⟩|⟨K,o⟩|⟨K,o,YH,YJ⟩|⟨K,o,YH,YJ⟩|⟨K,o,YH,YJ⟩|⟨K,o,YH,YJ⟩|⟨K,o,YH,YJ⟩
      ·linarith only[O,K]
      ·rcases h.neg hz with V|⟨V,l⟩
       ·rcases step53 k (0) with YF|YF
        ·linarith only[B,D,R,A,YN,YA,M,Q,j,F,G,W,m,O,YF]
        ·linarith only[B,D,f,R,J,M,Q,j,d,F,G,W,O,V,YF]
       ·linarith only[B,D,R,J,M,Q,j,d,F,G,W,m,O,V,l]
      ·linarith only[B,D,f,R,J,YA,M,Q,j,d,F,G,W,O,o,YH]
      ·linarith only[B,D,f,R,J,YA,M,j,d,F,G,W,O,o,YH,YJ]
      ·linarith only[B,D,f,R,J,YA,M,Q,j,d,F,G,W,O,o,YH]
      ·linarith only[B,D,f,R,A,J,YA,M,j,F,G,W,O,o,YH,YJ]
      ·linarith only[B,D,f,R,A,J,YA,M,j,F,G,W,O,o,YH,YJ]
     ·rcases step53 i (0) with K|K
      ·rcases step53 k (0) with V|V
       ·linarith only[A,YN,YA,N,ya,F,U,K,V]
       ·linarith only[B,D,YN,J,M,h.pay.floor,j,ya,d,kz,F,G,W,m,O,U,V]
      ·linarith only[B,D,A,J,YA,M,Q,j,d,F,G,W,m,O,K]
    ·rcases h.uCases with U|⟨U,YD,YQ,YS,YR⟩
     ·rcases ubS h.modT (by decide) (0) with K|K
      ·linarith only[O,U,K]
      ·rcases ubS (show (a-a%2)%2=0 by omega) (by decide) (3) with V|V
       ·rcases ubS (show (a-a%2)%2=0 by omega) (by decide) (0) with YF|YF
        ·linarith only[B,D,R,J,YA,M,Q,ay,d,az,F,G,W,m,U,K,YF]
        ·rcases step53 k (0) with YP|YP
         ·linarith only[B,D,R,A,YN,YA,M,Q,F,G,W,m,U,K,YP]
         ·linarith only[B,D,R,J,M,Q,ya,d,kz,F,G,W,m,n,U,YF,YP]
       ·linarith only[B,D,f,R,A,YN,YA,M,Q,ya,F,G,W,m,n,U,V]
     ·rcases ubS h.modT (by decide) (2) with K|K
      ·linarith only[B,D,f,R,J,M,uv,uk,F,G,W,m,n,U,YQ,K]
      ·linarith only[B,D,f,R,J,M,Q,uv,uk,F,G,W,m,U,K]
  ·rcases ubS h.q.hp (by decide) (7) with m|m
   ·linarith only[A,d,YO,F,m]
   ·rcases h.cash67 with O|⟨O,n⟩
    ·rcases step53 k (0) with U|U
     ·linarith only[B,D,E,R,A,YN,YA,Q,j,F,G,W,m,O,U]
     ·linarith only[B,D,E,R,J,Q,j,d,kz,F,G,W,m,O,U]
    ·rcases h.uCases with U|⟨U,YD,YQ,YS,YR⟩
     ·rcases ubS h.modT (by decide) (0) with K|K
      ·linarith only[O,U,K]
      ·linarith only[B,D,E,f,R,J,YA,Q,d,F,G,W,m,U,K]
     ·linarith only[B,D,E,f,R,J,Q,uv,uk,F,G,W,m,n,U,YQ]
  ·linarith only[B,D,E,f,R,J,M,Q,j,uk,d,kz,YO,F,G]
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
  rcases ucN cost hp with ⟨I,D⟩|⟨I,D,M⟩|⟨I,D,M⟩|⟨I,D⟩
  ·rcases hf with J|J
   ·rcases ubV hb0 (by decide) (-55) with K|K
    ·linarith only[R,F,A,E,h.q.hv.2,h.q.hK,P,O,h.pay.floor,W,s,V,U,lf,D,J,K]
    ·linarith only[R,F,A,E,P,Q,O,C,B,x,n,s,V,U,D,J]
   ·linarith only[R,F,A,E,N,P,Q,O,C,B,W,j,m,V,U,I,D,J]
  ·rcases hf with J|J
   ·linarith only[R,F,A,E,P,Q,O,C,o,f,n,V,U,I,M,J]
   ·rcases ubS h.q.hp (by decide) (34) with K|K
    ·linarith only[A,N,h.q.hv.2,h.q.ha,h.b0,Q,U,D,J,K]
    ·linarith only[R,F,A,E,N,P,Q,O,C,B,f,W,V,D,M,J,K]
  ·rcases hf with J|J
   ·linarith only[F,A,E,P,Q,O,C,o,f,n,V,U,I,D,M,J]
   ·rcases h.bucket U with K|⟨K,S⟩|⟨K,S⟩|⟨K,S⟩
    ·linarith only[h.q.hc,F,A,E,P,Q,O,C,B,f,W,her,I,D,M,J,K]
    ·linarith only[F,A,E,N,P,Q,O,C,B,W,j,m,I,D,M,J,K,S]
    ·linarith only[F,A,E,N,P,Q,O,C,B,W,j,m,V,I,D,M,J,K]
    ·linarith only[F,A,E,N,P,Q,O,C,B,W,j,m,I,D,M,J,K,S]
  ·linarith only[R,F,A,E,P,O,h.pay.floor,f,n,W,V,d,hw,gr,her,I,D]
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
  have rv:2*v≤r:=by have :=h.q.hv;have :=h.q.hr;by_cases t:v=1<;>[have :=hv t;skip]<;>omega
  obtain ⟨M,nu,lmu,xmu,nuq,rest,eqn⟩:=cost
  rcases h.step l with F|F
  ·specialize eqn F
   simp only[Mode53.spec,ubL,ubM] at eqn
   rcases eqn with ⟨N,P⟩|⟨N,P,R,o⟩|⟨N,P,R,o⟩|⟨N,P,R⟩
   ·rcases nu with K|K
    ·linarith only[D,B,C,Q,J,O,I,A,E,av,yn,s,l,hk,hL,hX,N,P,K]
    ·linarith only[D,B,C,J,O,I,A,um,m,d,l,hk,hL,hX,N,P,K]
   ·rcases nu with K|K
    ·linarith only[D,B,C,Q,J,O,I,A,E,av,yn,s,l,hk,N,P,R,o,K]
    ·rcases ubS h.q.hp (by decide) (31) with U|U
     ·linarith only[D,B,J,O,I,A,um,m,l,ie,hk,N,P,R,o,K,U]
     ·linarith only[D,B,C,J,O,I,A,um,m,d,hk,F,P,R,o,U]
   ·rcases nu with K|K
    ·linarith only[D,B,C,Q,J,O,I,A,E,av,yn,s,l,hk,N,P,R,o,K]
    ·linarith only[D,B,C,J,O,I,A,um,m,d,l,hk,N,P,R,o,K]
   ·rcases nu with K|K
    ·linarith only[D,B,C,Q,J,O,I,A,E,av,g,yn,s,l,hk,lmu,xmu,R,K]
    ·rcases uca nuq with U|⟨U,YM⟩
     ·linarith only[D,B,C,J,O,I,A,um,m,d,hk,F,N,P,R,K,U]
     ·rcases step53 e (0) with V|V
      ·rcases ubS (show (a-a%2)%2=0 by omega) (by decide) (0) with W|W
       ·linarith only[D,C,h.q.hr,h.q.hK,J,I,A,E,ur,ie,hs,F,N,P,R,V]
       ·linarith only[D,C,J,O,I,A,YA,m,uk,s,ie,hs,F,N,P,R,V,W]
      ·rcases step53 k (4) with W|W
       ·rcases ubS (show (a-a%2)%2=0 by omega) (by decide) (1) with j|j
        ·rcases step53 k (0) with f|f
         ·rcases h.cash67 with S|⟨S,x⟩
          ·linarith only[D,Q,h.b0,O,I,A,re,m,hk,F,N,P,R,V,f,S]
          ·linarith only[D,B,Q,J,O,I,A,re,uk,hk,F,N,P,R,f,S]
         ·rcases h.vCases with S|⟨S,x,YE,YD,YC,YB⟩
          ·linarith only[D,B,C,J,I,A,E,g,hk,F,N,P,R,f,S]
          ·linarith only[D,B,C,J,O,I,A,E,hk,rv,F,N,P,R,S,YB]
        ·rcases h.cash67 with f|⟨f,YF⟩
         ·rcases h.vCases with S|⟨S,x,YE,YD,YC,YB⟩
          ·linarith only[D,B,C,J,O,I,A,YA,m,s,hk,F,N,P,R,j,f,S]
          ·linarith only[s,j,x]
         ·rcases h.uCases with S|⟨S,x,YE,YD,YC⟩
          ·linarith only[D,B,C,J,O,I,A,YA,s,hk,F,N,P,R,j,f,YF,S]
          ·linarith only[D,B,C,J,I,A,d,uk,ur,s,hk,F,N,P,R,j,YF,S]
       ·linarith only[D,B,h.b0,J,I,h.pay.floor,m,d,av,g,hk,rv,F,N,P,R,W]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,ubL,ubM] at y
   rcases nu with N|N
   ·linarith only[B,C,Q,J,O,I,A,E,av,yn,s,cm,hk,hX,lmu,xmu,F,y,N]
   ·rcases uca nuq with K|⟨K,n⟩
    ·linarith only[B,C,J,O,I,A,um,m,d,cm,hk,lmu,xmu,F,y,N,K]
    ·rcases step53 k (0) with U|U
     ·rcases h.cash67 with V|⟨V,YL⟩
      ·linarith only[Q,h.b0,O,I,A,re,m,g,cm,hk,xmu,F,y,K,n,U,V]
      ·linarith only[B,Q,J,O,I,A,re,g,cm,hk,xmu,F,y,K,n,U,V]
     ·rcases step53 k (3) with V|V
      ·rcases h.vCases with W|⟨W,YK,YJ,YI,YH,YG⟩
       ·rcases ubS (show (a-a%2)%2=0 by omega) (by decide) (1) with j|j
        ·linarith only[B,C,J,I,A,un,m,g,cm,hk,xmu,F,y,K,n,U,W]
        ·linarith only[B,C,J,I,A,YA,m,g,s,cm,hk,xmu,F,y,K,n,U,W,j]
       ·linarith only[B,C,J,O,I,A,E,cm,hk,rv,xmu,F,y,K,n,W,YG]
      ·linarith only[B,C,J,I,h.pay.floor,m,d,av,g,cm,hk,rv,xmu,F,y,K,n,V]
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
  have hw:r+1≤w:=high.hw
  obtain ⟨lm,la,lb⟩:=h.peak high
  obtain ⟨rest,hb2,hb3,one,se⟩:=cost
  rcases h.bucket hg with I|⟨I,YH⟩|⟨I,YH⟩|⟨I,YH⟩
  ·specialize one I
   simp only[Main,Mode53.spec,ubL,ubM] at one
   rcases one with ⟨F,K,R,YA⟩|⟨F,K,R⟩|⟨F,K,R⟩|⟨F,K⟩|⟨F,K,R,YA⟩|⟨F,K,R⟩|⟨F,K,R,_⟩|⟨F,K⟩
   ·linarith only[C,M,YD,j,n,hg,hw,A,F]
   ·linarith only[C,M,YD,j,n,hg,hw,A,F]
   ·linarith only[E,J,B,C,j,n,N,D,s,av,hg,hw,A,la,F,K,R]
   ·rcases ubS h.q.hp (by decide) (28) with Q|Q
    ·linarith only[E,S,J,B,C,j,N,D,m,av,yn,ya,hg,A,la,F,K,Q]
    ·rcases h.cash67 with O|⟨O,d⟩
     ·rcases ubS (show (a-a%2)%2=0 by omega) (by decide) (0) with V|V
      ·linarith only[E,S,J,B,P,U,n,N,D,s,uv,I,F,K,Q,O]
      ·linarith only[E,S,J,B,P,U,n,N,D,s,ya,A,I,F,K,Q,O,V]
     ·rcases h.uCases with V|⟨V,YF,YL,YI,YU⟩
      ·linarith only[E,S,J,B,P,U,n,N,D,A,I,F,K,Q,O,d,V]
      ·rcases ubS h.q.hp (by decide) (29) with f|f
       ·linarith only[E,S,J,B,C,j,n,N,D,uv,hg,A,F,K,O,YL,f]
       ·linarith only[E,S,J,B,P,C,j,n,N,D,uv,A,I,F,K,d,f]
   ·rcases ubS h.q.hp (by decide) (25) with Q|Q
    ·linarith only[E,B,C,j,N,D,m,av,yn,ya,hg,A,la,F,K,R,YA,Q]
    ·rcases h.ueM high with ⟨O,d⟩|O|⟨O,d,YG,YB⟩|⟨O,d,YG,YB⟩
     ·linarith only[E,B,P,C,U,n,N,D,av,A,I,F,K,R,YA,Q,O]
     ·linarith only[E,P,U,N,D,m,uv,av,ie,A,I,F,K,R,YA,Q,O]
     ·linarith only[E,B,P,U,n,N,D,s,A,I,F,K,R,YA,Q,O,d]
     ·linarith only[E,B,P,C,j,n,N,h.pay.floor,s,hg,A,F,K,R,YA,O,YG]
   ·rcases ubS h.q.hp (by decide) (22) with Q|Q
    ·rcases h.cash67 with O|⟨O,d⟩
     ·rcases ubS h.q.hp (by decide) (21) with V|V
      ·linarith only[B,C,M,YD,j,n,hg,A,F,V]
      ·rcases step53 i (0) with f|f
       ·linarith only[E,S,B,C,j,U,N,D,s,A,la,I,F,K,R,O,V]
       ·linarith only[E,S,B,M,U,n,N,D,s,I,F,K,R,O,V,f]
     ·rcases ubS h.q.hp (by decide) (21) with V|V
      ·linarith only[B,C,M,YD,j,n,hg,A,F,V]
      ·linarith only[E,S,B,P,C,j,N,D,av,hg,A,la,F,K,R,Q,O]
    ·rcases ubS (show (a-a%2)%2=0 by omega) (by decide) (0) with O|O
     ·linarith only[E,S,P,U,N,D,m,uv,av,ay,ie,A,I,F,K,R,Q,O]
     ·linarith only[E,S,B,P,U,n,N,D,um,s,uv,I,F,K,R,Q]
   ·rcases h.ubv high with ⟨Q,W⟩|⟨Q,W,l,g⟩|⟨Q,W,l,g⟩|⟨Q,W,l,g,YM⟩|⟨Q,W,l,g,YM⟩
    ·rcases ubS h.q.hp (by decide) (21) with O|O
     ·rcases h.cash67 with V|⟨V,YF⟩
      ·linarith only[Q,V]
      ·linarith only[E,J,B,P,U,N,h.pay.floor,av,A,o,lm,I,F,K,R,O,YF]
     ·rcases h.cash67 with V|⟨V,YF⟩
      ·linarith only[Q,V]
      ·linarith only[E,J,P,U,N,h.pay.floor,uv,ie,A,o,high.w5,I,F,K,R,O,YF]
    ·rcases ubS h.q.hp (by decide) (20) with O|O
     ·linarith only[B,C,M,YD,hg,lm,O]
     ·rcases step53 i (0) with V|V
      ·rcases step53 p (194) with f|f
       ·rcases ubS h.q.hp (by decide) (21) with x|x
        ·linarith only[C,YD,F,l,g,V,f,x]
        ·linarith only[E,J,j,U,N,s,ie,A,I,F,K,R,Q,W,l,g,x]
       ·linarith only[E,J,B,j,U,N,un,s,av,yn,ya,A,I,F,K,R,l,f]
      ·rcases step53 p (158) with f|f
       ·linarith only[E,J,B,C,M,U,N,s,A,I,F,K,R,Q,W,g,f]
       ·rcases ubS (show (a-a%2)%2=0 by omega) (by decide) (0) with x|x
        ·linarith only[E,J,M,U,N,s,ay,ie,A,I,F,K,R,Q,O,V,f,x]
        ·linarith only[E,J,B,M,U,N,s,ya,A,I,F,K,R,Q,W,V,f,x]
    ·rcases ubS h.q.hp (by decide) (21) with O|O
     ·rcases ubS h.q.hp (by decide) (20) with V|V
      ·linarith only[B,M,YD,hg,lm,W,V]
      ·rcases ubS (show (a-a%2)%2=0 by omega) (by decide) (0) with f|f
       ·rcases step53 i (0) with x|x
        ·rcases step53 k (53) with YE|YE
         ·linarith only[A,o,lm,I,F,W,O,x,YE]
         ·linarith only[E,J,B,j,U,N,un,s,av,hg,A,F,K,R,g,O,YE]
        ·linarith only[B,M,W,x]
       ·linarith only[B,M,ya,hg,lm,W,O,f]
     ·rcases h.ueM high with ⟨V,YF⟩|V|⟨V,YF,YL,YI⟩|⟨V,YF,YL,YI⟩
      ·linarith only[Q,V]
      ·linarith only[P,A,o,I,W,l,O,V]
      ·linarith only[E,J,P,U,N,s,ie,A,I,F,K,R,Q,W,O,YL,YI]
      ·rcases ubS (show (a-a%2)%2=0 by omega) (by decide) (1) with f|f
       ·linarith only[E,J,P,U,N,s,ay,ie,A,I,F,K,R,Q,W,O,YI,f]
       ·rcases step53 i (0) with x|x
        ·rcases step53 k (53) with YE|YE
         ·linarith only[ya,o,high.w5,lm,I,F,W,f,x,YE]
         ·rcases h.vCases with YN|⟨YN,YO,YT,YS,YR,YQ⟩
          ·linarith only[E,J,B,j,U,N,s,ya,A,I,F,K,R,Q,YI,f,YE,YN]
          ·linarith only[ya,f,YO]
        ·linarith only[B,M,W,x]
    ·linarith only[E,J,C,M,U,N,s,ie,A,lm,I,F,K,R,Q,W,g]
    ·linarith only[E,J,C,M,U,N,s,ie,A,lm,I,F,K,R,Q,W,g]
   ·rcases se I F with ⟨Q,W⟩|Q
    ·simp only at W
     rcases h.ubv high with ⟨O,d⟩|⟨O,d,YG,YB⟩|⟨O,d,YG,YB⟩|⟨O,d,YG,YB,YP⟩|⟨O,d,YG,YB,YP⟩
     ·linarith only[E,S,J,B,M,U,N,h.pay.floor,av,yn,ya,A,o,lm,I,F,K,d]
     ·linarith only[E,S,J,B,C,M,U,N,s,A,o,I,F,K,O,YG,YB]
     ·linarith only[E,S,J,B,M,U,N,s,uv,A,o,high.w5,I,F,K,O,YB]
     ·linarith only[E,S,J,C,M,U,N,s,ie,A,lm,I,F,K,O,d,YB]
     ·linarith only[E,S,J,C,M,U,N,s,ie,A,lm,I,F,K,O,d,YB]
    ·linarith only[E,S,J,B,C,U,N,h.pay.floor,s,av,ie,A,o,lm,I,K,Q]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,ubL,ubM] at y
   linarith only[S,J,B,P,C,j,N,D,m,s,av,A,lm,la,I,YH,y]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,ubL,ubM] at y
   rcases hb3 I with YC|⟨YC,YK,YJ⟩|YC
   ·linarith only[S,J,B,P,C,j,n,N,D,s,av,cm,A,la,I,y,YC]
   ·rcases h.ubv high with ⟨Q,W⟩|⟨Q,W,l,g⟩|⟨Q,W,l,g⟩|⟨Q,W,l,g,YM⟩|⟨Q,W,l,g,YM⟩
    ·linarith only[B,P,U,n,N,D,av,cm,A,lm,la,I,y,YC,YK,YJ,Q]
    ·linarith only[B,P,U,N,D,un,s,av,yn,ya,cm,A,I,y,YC,YK,YJ,l]
    ·linarith only[B,P,C,j,N,D,s,yn,ya,cm,A,la,I,y,YC,YK,YJ,Q]
    ·linarith only[C,M,n,N,D,s,cm,ie,A,lm,I,y,YC,YK,YJ,Q,W]
    ·linarith only[B,C,n,N,D,s,cm,ie,A,lm,I,y,YC,YK,YJ,Q,W]
   ·linarith only[S,J,B,C,U,N,h.pay.floor,s,av,cm,ie,A,o,lm,I,y,YC]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,ubL,ubM] at y
   linarith only[S,J,B,P,C,j,N,D,m,s,av,A,lm,la,I,YH,y]
end ProximityPrize.SubmissionBinaryLower.ube.ubf
end
namespace ProximityPrize.SubmissionBinaryLower.uga.Frame
open Lean (RArray)
open FQ RationalRows ube.ubf
set_option maxRecDepth 25000
set_option maxHeartbeats 240000000
theorem LF6035 (z:Site74) (pay:∀ (d:Line53),ub6 .a 64 d → 0≤T0 64 z d):F6035 z:=by
 have h:=pay ⟨26533635,20274335,-15252106,6701819,9724155,-16425834,-1075039,0,3553362,10,403131,1289857,-8537338,1442438,652170,989219,197407⟩ ⟨by decide,by decide,by decide,cast76xb33k15⟩
 dsimp only [F6035,holds,coords,R6035,qval,coord]
 norm_num [Line53.total,Line53.offset] at h
 linear_combination (2:ℚ)/1*h
end ProximityPrize.SubmissionBinaryLower.uga.Frame

section
set_option maxHeartbeats 95000000
set_option maxRecDepth 7600
namespace ProximityPrize.SubmissionBinaryLower.ube.ubf
theorem jet76zb269k1:JRulesB72 .z .psi 2048 ⟨3312928692,4000000500,-3999999980,1065478609,4000000070,-3999999975,609410138,0,2621768966,4000000010,143733666,2304705073,-3749039123,116656096,535755007,118020124,20049870⟩ 0 0:=by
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
  rcases cost with ⟨C,E,Q,P⟩|⟨C,E⟩|⟨C,E⟩|⟨C,E⟩|⟨C,E⟩
  ·rcases uqn (mix) C (by omega) with ⟨s,f,YD,YF⟩|⟨s,f,YD,YF,YH⟩
   ·rcases ubS h.q.hp (by omega) (1) with W|W
    ·rcases ubS (show (a-a%2)%2=0 by omega) (by omega) (2) with o|o
     ·rcases h.ucJ with ⟨U,V⟩|⟨U,V⟩|⟨U,V,m,YA⟩|⟨U,V,m,YA⟩|⟨U,V,m,YA⟩|⟨U,V,m,YA⟩|⟨U,V,m,YA⟩
      ·linarith only[lev,A,B,N,h.q.hr,h.q.hs,I,K,F,re,ur,R,C,E,Q,P,U]
      ·linarith only[lev,A,B,N,D,h.q.hs,I,K,F,un,j,R,YB,C,E,Q,P]
      ·linarith only[lev,A,B,O,N,I,K,F,j,x,d,C,E,Q,P,U,V,m]
      ·linarith only[lev,A,B,O,N,I,K,F,j,x,d,C,E,Q,P,U,V,m]
      ·linarith only[lev,A,B,O,N,I,K,F,j,x,d,C,E,Q,P,U,V,m]
      ·linarith only[lev,A,B,O,D,I,K,j,x,d,C,E,Q,P,U,V,m,YA]
      ·linarith only[lev,A,B,D,I,K,F,j,x,d,C,E,Q,P,U,V,m,YA]
     ·linarith only[lev,A,B,O,N,I,K,F,l,j,ya,x,R,d,C,E,Q,P,o]
    ·linarith only[lev,A,B,YE,N,I,h.so,K,F,S,j,uv,C,E,Q,P,W]
   ·linarith only[lev,A,B,N,D,I,F,S,re,uk,ur,R,YB,E,Q,P,YF,lev]
  ·rcases uhz (mix) C (by omega) with ⟨s,f⟩|⟨s,f,YD⟩
   ·rcases h.noGPay with W|⟨W,YG⟩|W
    ·linarith only[lev,A,YE,D,G,I,h.so,az,hz.hw,C,lev,W]
    ·linarith only[lev,A,B,J,M,YE,D,G,h.q.hr,I,K,h.pay.floor,av,R,d,C,E,lev,YG]
    ·rcases h.ucJ with ⟨o,g⟩|⟨o,g⟩|⟨o,g,YC,n⟩|⟨o,g,YC,n⟩|⟨o,g,YC,n⟩|⟨o,g,YC,n⟩|⟨o,g,YC,n⟩
     ·linarith only[lev,A,B,J,M,YE,D,G,h.q.hr,I,K,av,R,d,C,E,lev,W,g]
     ·linarith only[lev,A,B,J,M,D,G,I,K,l,un,j,x,R,C,E,lev,W,g]
     ·linarith only[lev,A,B,J,M,D,G,I,K,l,un,j,x,R,hz.hw,C,E,lev,n]
     ·linarith only[lev,A,B,J,M,D,G,h.q.hr,I,K,l,un,j,R,C,E,lev,W,n]
     ·linarith only[lev,A,B,J,M,D,G,I,K,un,j,x,R,hz.hw,C,E,lev,YC,n]
     ·linarith only[lev,A,B,J,M,D,G,I,K,l,un,j,x,R,C,E,lev,W,n]
     ·linarith only[lev,A,B,J,M,D,G,I,K,l,un,j,x,R,C,E,lev,W,n]
   ·linarith only[lev,A,B,J,M,D,G,I,S,j,rb,x,R,hz.hw,C,E,f,lev]
  ·obtain ⟨s,f⟩:=ugc (mix) C (by omega)
   linarith only[lev,A,B,J,M,D,G,I,K,S,j,rb,x,R,hz.hw,C,E,lev]
  ·obtain ⟨s,f⟩:=ugT (mix) C (by omega)
   linarith only[lev,A,B,J,M,D,G,I,K,S,j,rb,x,R,hz.hw,C,E,lev]
  ·rcases uqo (mix) C (by omega) with ⟨s,f,YD⟩|⟨s,f,YD⟩|⟨s,f⟩
   ·linarith only[lev,A,B,J,O,N,I,K,F,j,uk,x,kz,YB,C,E,f,lev]
   ·linarith only[lev,A,B,J,M,O,N,I,F,j,uk,x,kz,YB,C,E,f,lev]
   ·linarith only[lev,A,B,J,M,O,N,I,K,F,j,uk,x,kz,YB,E,s,lev]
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
  rcases cost with ⟨B,C⟩|⟨B,C⟩|⟨B,C,M⟩|⟨B,C,M⟩|⟨B,C⟩
  ·rcases ulh (ucN mix hp) B (by omega) with ⟨F,K⟩|⟨F,K,f⟩
   ·rcases hf with U|U
    ·linarith only[lev,A,S,J,D,h.q.he.2,h.q.hv.1,Q,P,E,h.pay.floor,O,W,x,m,R,lf,C,lev,U]
    ·linarith only[lev,A,S,J,D,h.q.he.1,I,h.q.hv.1,Q,h.so,P,N,O,W,n,o,m,B,C,lev,U]
   ·linarith only[lev,A,S,J,D,I,Q,h.so,P,N,j,O,V,R,gr,her,C,F,lev]
  ·obtain ⟨F,K,f⟩:=uet (ucN mix hp) B (by omega)
   linarith only[lev,A,S,J,D,I,Q,h.so,P,N,j,O,V,R,gr,her,B,C,lev]
  ·rcases umh (ucN mix hp) B (by omega) with ⟨F,K,f⟩|⟨F,K⟩
   ·linarith only[lev,A,S,D,I,Q,P,N,j,O,V,R,ef,gr,her,B,M,K,lev]
   ·linarith only[lev,A,J,D,I,h.q.hv.2,Q,P,E,h.pay.floor,O,W,V,R,hw,gr,her,M,F,lev]
  ·obtain ⟨F,K⟩:=uqh (ucN mix hp) B (by omega)
   linarith only[lev,A,J,D,I,h.q.hv.2,Q,P,E,h.pay.floor,O,W,V,R,hw,gr,her,B,M,lev]
  ·obtain ⟨F,K⟩:=uqi (ucN mix hp) B (by omega)
   linarith only[lev,A,J,D,I,Q,P,E,h.pay.floor,O,s,W,V,R,hw,gr,her,B,C,lev]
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
  have rv:2*v≤r:=by have :=h.q.hv;have :=h.q.hr;by_cases t:v=1<;>[have :=hv t;skip]<;>omega
  obtain ⟨M,nu,lmu,xmu,nuq,rest,eqn⟩:=cost
  obtain ⟨R,nu2,lmu2,xmu2,nuq2,rest2,eqn2⟩:=mix
  obtain ⟨U67,nu,lmu,xmu,nuq,um67,ur67⟩:=uq7 nu lmu xmu nuq nu2 lmu2 xmu2 nuq2
  rcases h.step Q with D|D
  ·specialize eqn D
   simp only[Mode53.spec,ubL,ubM] at eqn
   specialize eqn2 D
   simp only[ubq,psiSpec] at eqn2
   rcases uz3 eqn eqn2 um67 ur67 (by omega) with ⟨⟨wx0,wx1⟩,⟨wx2,wx3⟩⟩|⟨⟨wx0,wx1,wx2,wx3⟩,⟨wx4,wx5,wx6,wx7⟩⟩|⟨⟨wx0,wx1,wx2,wx3⟩,⟨wx4,wx5,wx6,wx7⟩⟩|⟨⟨wx0,wx1,wx2⟩,⟨wx3,wx4,wx5⟩⟩
   ·have lh:=(logs rfl D).1 hL
    rcases nu with E|E
    ·linarith only[lev,A,J,F,I,P,N,K,B,C,W,U,V,Q,hk,hs,hX,wx0,wx1,lev,lh,E]
    ·linarith only[lev,A,J,h.q.he.2,N,h.so,K,B,C,O,f,Q,j,hk,hX,wx0,wx1,lev,lh,E]
   ·rcases nu with E|E
    ·linarith only[lev,A,J,F,I,P,N,K,B,O,W,U,V,Q,hk,hs,xmu,wx0,wx1,wx3,lev,E]
    ·linarith only[lev,A,J,h.q.he.2,N,h.so,K,B,C,O,f,Q,j,hk,xmu,wx0,wx1,wx3,lev,E]
   ·rcases nu with E|E
    ·linarith only[lev,A,J,F,I,P,N,K,B,O,W,U,V,Q,hk,hs,lmu,xmu,wx0,wx3,lev,E]
    ·linarith only[lev,A,J,I,h.q.hv.2,N,h.so,K,B,O,f,Q,j,hk,lmu,xmu,wx0,wx3,lev,E]
   ·have lz:=(logs rfl D).2 wx0
    linarith only[lev,A,J,F,I,h.q.hr,N,K,B,C,O,o,hk,rv,D,wx1,wx2,lev,lz]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,ubL,ubM] at y
   have y2:=rest2 (by omega)
   simp only[ubq,psiSpec] at y2
   have y71:(-3*H)+3*U67≤yT:=by linarith only[lev,y,um67]
   have w71:(-2*H)+2*U67≤yW:=by linarith only[lev,y2,ur67]
   rcases nu with S|S
   ·linarith only[lev,A,F,I,P,h.q.hK,N,K,B,O,W,U,V,m,hk,hs,lmu,xmu,D,y71,lev,S]
   ·linarith only[lev,A,F,I,h.q.hK,N,K,B,C,O,n,m,hk,rv,lmu,xmu,D,y71,lev,S]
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
  have hw:r+1≤w:=high.hw
  obtain ⟨lm,la,lb⟩:=h.peak high
  obtain ⟨rest,hb2,hb3,one,se⟩:=cost
  rcases h.bucket hg with E|⟨E,n⟩|⟨E,n⟩|⟨E,n⟩
  ·specialize one E
   simp only[Main,Mode53.spec,ubL,ubM] at one
   have extra:=mainY E
   simp only[Main,ubq,psiSpec] at extra
   rcases one with ⟨B,F,P,YB⟩|⟨B,F,P⟩|⟨B,F,P⟩|⟨B,F⟩|⟨B,F,P,YB⟩|⟨B,F,P⟩|⟨B,F,P,_⟩|⟨B,F⟩
   ·have lz:=(logs rfl E).1 F
    obtain ⟨j,f,d,YE⟩:=compatibleMain67x0 (extra) B (by omega)
    linarith only[lev,A,D,h.q.hv.2,h.q.ha,N,h.so,hg,hw,C,B,lev]
   ·obtain ⟨j,f,d⟩:=compatibleMain67x1 (extra) B (by omega)
    linarith only[lev,A,D,h.q.hv.2,h.q.ha,N,h.so,hg,hw,C,B,lev]
   ·have lz:=(logs rfl E).1 F
    obtain ⟨j,f,d⟩:=uqj (extra) B (by omega)
    linarith only[lev,A,J,I,D,N,Q,M,ut,x,g,l,hg,s,hw,C,la,B,P,lev,lz]
   ·obtain ⟨j,f⟩:=uqk (extra) B (by omega)
    linarith only[lev,A,J,K,I,R,D,N,Q,M,ut,x,g,l,hg,s,C,la,B,F,lev]
   ·have lz:=(logs rfl E).1 F
    obtain ⟨j,f,d,YE⟩:=uql (extra) B (by omega)
    linarith only[lev,A,J,R,h.q.hi,D,N,h.so,Q,M,ut,x,g,l,hg,C,B,P,YB,lev,lz]
   ·obtain ⟨j,f,d⟩:=uqm (extra) B (by omega)
    linarith only[lev,A,J,K,R,D,N,Q,M,O,x,g,l,hg,s,C,la,B,F,P,lev]
   ·have lz:=(logs rfl E).1 F
    obtain ⟨j,f,d,_⟩:=uiO (extra) B (by omega)
    linarith only[lev,A,J,I,m,D,N,Q,h.pay.floor,ut,x,g,l,s,C,U,E,B,P,lev,lz]
   ·obtain ⟨j,f⟩:=ued (extra) B (by omega)
    rcases se E B with ⟨YC,o⟩|YC
    ·simp only at o
     rcases h.ubv high with ⟨W,S⟩|⟨W,S,YA,V⟩|⟨W,S,YA,V⟩|⟨W,S,YA,V,YD⟩|⟨W,S,YA,V,YD⟩
     ·linarith only[lev,A,J,K,I,m,D,N,Q,h.pay.floor,x,s,C,U,lm,E,B,o,lev,S]
     ·linarith only[lev,A,J,K,I,D,N,Q,ut,g,l,s,C,E,B,o,lev,W,S,YA,V]
     ·linarith only[lev,A,J,K,I,m,N,Q,un,ut,x,C,U,lm,E,B,o,lev,S,V]
     ·linarith only[lev,A,J,K,I,m,D,N,Q,ut,s,C,lm,E,B,o,lev,W,S,V]
     ·linarith only[lev,A,J,K,I,D,h.q.hv.2,N,Q,ut,s,C,lm,E,B,o,lev,W,S,V]
    ·linarith only[lev,A,J,K,I,m,D,N,Q,O,h.pay.floor,ut,x,s,C,U,E,F,YC,lev]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,ubL,ubM] at y
   have y2:=restY (by omega)
   simp only[ubq,psiSpec] at y2
   linarith only[lev,A,K,I,R,N,Q,M,O,x,g,l,s,C,U,lm,la,E,n,y,lev]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,ubL,ubM] at y
   have y2:=restY (by omega)
   simp only[ubq,psiSpec] at y2
   linarith only[lev,A,K,I,R,N,Q,M,O,x,g,l,cm,s,C,U,lm,la,E,y,lev]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,ubL,ubM] at y
   have y2:=restY (by omega)
   simp only[ubq,psiSpec] at y2
   linarith only[lev,A,K,I,R,h.q.hi,N,h.so,Q,M,O,x,g,l,s,C,lm,E,n,y,lev]
end ProximityPrize.SubmissionBinaryLower.ube.ubf
end
namespace ProximityPrize.SubmissionBinaryLower.uga.Frame
open Lean (RArray)
open FQ RationalRows ube.ubf
set_option maxRecDepth 25000
set_option maxHeartbeats 240000000
theorem LF6059 (z:Site74) (J:ℚ) (b:J≤0) (pay:∀ (d:Line53) (C E:ℤ),ule .z .psi 2048 d C E → 0≤d.total 2048 z.db (2*z.dt+z.du) (z.back+z.boost) z.dt z.x14 ((z.x18-z.x19)/2) z.x10 (z.x17+z.x15-z.x19) (z.x15-2*z.x19) (z.x4+z.x5) z.x5 z.x6 (z.x8-z.x27) z.joint z.cr z.xr z.sr+C*z.mix+E*J):F6059 z:=by
 have h:=pay ⟨3312928692,4000000500,-3999999980,1065478609,4000000070,-3999999975,609410138,0,2621768966,4000000010,143733666,2304705073,-3749039123,116656096,535755007,118020124,20049870⟩ (0) (0) ⟨by decide,by decide,by decide,jet76zb269k1⟩
 dsimp only [F6059,holds,coords,R6059,qval,coord]
 norm_num [Line53.total,Line53.offset] at h
 linear_combination (4:ℚ)/2*h + (0:ℚ)/2*b
end ProximityPrize.SubmissionBinaryLower.uga.Frame

section
set_option maxHeartbeats 95000000
set_option maxRecDepth 7600
namespace ProximityPrize.SubmissionBinaryLower.ube.ubf
theorem cast76xa584k0:EvenRules53 1024 ⟨500,500,20,45,70,25,-2,0,10,-153750971,0,0,150267,0,0,0,0⟩:=by
 constructor
 ·intro k r e w a H c b v i p T u h lev hb0 hz cost
  norm_num[ubJ] at lev
  subst H
  obtain ⟨Q,O,G,N,M,j,I,D,P,K,L,f,V,R⟩:=h.basics
  have E:=h.q.hv.1
  have F:=h.q.he.1
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨U,J,C,S,A,W,m⟩:=h.noG hz
  rcases cost with B|B|B
  ·linarith only[h.q.hc,F,h.q.hi,E,h.q.hr,h.q.hs,D,A]
  ·linarith only[h.q.hc,F,h.q.hi,E,h.q.hr,D,C,B]
  ·linarith only[h.q.hc,F,h.q.hi,E,G,I,A,B]
 ·intro k r e w a H G c b v i p T u h lev hb0 D O hw
  norm_num[ubJ] at lev
  subst H
  obtain ⟨M,A,L,J,I,R,B,K,C,E,F,Q,P,N⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  linarith only[h.q.hc,h.q.he.2,h.q.hi,h.q.hv.1,h.b0,h.so,A,B,C,D]
 ·intro k r e w a H G c b v i p T u h lev hb0 high
  norm_num[ubJ] at lev
  subst H
  obtain ⟨P,L,M,J,I,F,N,K,O,A,B,S,E,Q⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have D:=high.hi
  have R:=high.src
  have hw:r+1≤w:=high.hw
  obtain ⟨C,la,lb⟩:=h.peak high.toHigh53
  linarith only[h.q.he.2,h.q.hi,h.q.hv.1,h.b0,F,A,B,E,D,high.eq,C,la]
end ProximityPrize.SubmissionBinaryLower.ube.ubf
end
namespace ProximityPrize.SubmissionBinaryLower.uga.Frame
open Lean (RArray)
open FQ RationalRows ube.ubf
set_option maxRecDepth 25000
set_option maxHeartbeats 240000000
theorem LF6068 (z:Site74) (pay:∀ (d:Line53),ub6 .even 1024 d → 0≤T0 1024 z d):F6068 z:=by
 have h:=pay ⟨500,500,20,45,70,25,-2,0,10,-153750971,0,0,150267,0,0,0,0⟩ ⟨by decide,by decide,by decide,⟨by decide,by decide,cast76xa584k0⟩⟩
 dsimp only [F6068,holds,coords,R6068,qval,coord]
 norm_num [Line53.total,Line53.offset] at h
 linear_combination (2:ℚ)/1*h
end ProximityPrize.SubmissionBinaryLower.uga.Frame

section
set_option maxHeartbeats 95000000
set_option maxRecDepth 7600
namespace ProximityPrize.SubmissionBinaryLower.ube.ubf
theorem jet76db1231k0:JRulesB72 .d .psi 64 ⟨38943477,6250500,-99999980,24801541,25198574,-49999975,-14141483,0,1502313,93750010,0,10897662,-14460651,308002,1365943,0,435847⟩ 831384 43027:=by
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
  rcases cost with ⟨C,D,YI,K⟩|⟨C,D⟩|⟨C,D⟩|⟨C,D⟩|⟨C,D⟩
  ·have S:0≤yJ:=by clear * - jet C h;have:=h.cz;omega
   rcases uqn (mix) C (by decide) with ⟨s,Q,YC,R⟩|⟨s,Q,YC,R,l⟩
   ·rcases h.vCases with N|⟨N,m,g,YD,YL,YK⟩
    ·rcases h.ucJ with ⟨P,U⟩|⟨P,U⟩|⟨P,U,W,d⟩|⟨P,U,W,d⟩|⟨P,U,W,d⟩|⟨P,U,W,d⟩|⟨P,U,W,d⟩
     ·linarith only[A,B,J,G,V,I,j,f,o,O,C,D,K,R,S,P]
     ·rcases ubS (show (a-a%2)%2=0 by omega) (by decide) (0) with YG|YG
      ·rcases step53 i (0) with YB|YB
       ·linarith only[A,B,h.q.hK,G,I,re,j,n,O,C,D,K,R,S,N,YB]
       ·rcases step53 k (-1) with YA|YA
        ·linarith only[A,B,J,E,x,V,I,F,uk,f,D,K,s,R,S,YA]
        ·linarith only[A,B,E,x,G,I,j,n,f,C,D,K,R,S,YB,YA]
      ·rcases step53 i (0) with YB|YB
       ·linarith only[A,B,G,I,h.limit,re,j,n,ya,O,C,D,K,R,S,N,YG,YB]
       ·rcases step53 k (-1) with YA|YA
        ·linarith only[A,B,J,E,x,V,I,F,uk,f,D,K,s,R,S,YA]
        ·linarith only[A,B,E,x,G,I,j,n,f,C,D,K,R,S,YB,YA]
     ·linarith only[A,B,G,V,I,j,n,f,O,C,D,K,R,S,N,U,W]
     ·linarith only[A,B,G,V,I,j,n,f,O,C,D,K,R,S,N,U,W]
     ·linarith only[A,B,G,V,I,j,n,f,O,C,D,K,R,S,N,U,W]
     ·linarith only[A,B,G,V,I,j,n,f,O,C,D,K,R,S,N,U,W]
     ·linarith only[A,B,G,V,I,j,n,f,O,C,D,K,R,S,N,U,W]
    ·rcases ubS (show (a-a%2)%2=0 by omega) (by decide) (0) with P|P
     ·linarith only[A,B,YF,G,I,F,j,f,o,kz,C,D,K,R,S,N]
     ·linarith only[A,ya,m,P]
   ·rcases h.ucJ with ⟨N,m⟩|⟨N,m⟩|⟨N,m,g,YD⟩|⟨N,m,g,YD⟩|⟨N,m,g,YD⟩|⟨N,m,g,YD⟩|⟨N,m,g,YD⟩
    ·linarith only[A,B,J,G,V,j,f,o,O,C,D,K,R,l,S,N]
    ·rcases step53 i (0) with P|P
     ·linarith only[A,B,J,G,V,j,n,o,O,C,D,K,R,l,S,P]
     ·linarith only[A,B,J,x,G,V,j,n,f,C,D,K,R,l,S,P]
    ·linarith only[A,B,G,V,j,n,f,O,kz,C,D,K,R,l,S,m,g]
    ·linarith only[A,B,E,G,V,j,n,f,O,C,D,K,R,l,S,m,g]
    ·linarith only[A,B,E,G,V,j,n,f,O,C,D,K,R,l,S,m,g]
    ·linarith only[A,B,G,V,j,n,f,O,kz,C,D,K,R,l,S,m,g]
    ·linarith only[A,B,G,V,j,n,f,O,kz,C,D,K,R,l,S,m,g]
  ·have S:-128≤yJ:=by clear * - jet C h;have:=h.cz;omega
   rcases uhz (mix) C (by decide) with ⟨s,Q⟩|⟨s,Q,YC⟩
   ·rcases h.noGPay with N|⟨N,m⟩|N
    ·linarith only[A,B,M,J,E,G,I,F,n,O,az,hz.hw,C,D,Q,S,N]
    ·linarith only[A,B,M,E,G,I,j,f,o,O,hz.hw,C,D,Q,S,N]
    ·rcases h.ucJ with ⟨P,U⟩|⟨P,U⟩|⟨P,U,W,d⟩|⟨P,U,W,d⟩|⟨P,U,W,d⟩|⟨P,U,W,d⟩|⟨P,U,W,d⟩
     ·linarith only[A,B,M,E,G,I,j,f,o,O,hz.hw,C,D,Q,S,P]
     ·linarith only[A,B,M,YF,G,I,h.limit,j,n,uv,f,o,C,D,Q,S,U]
     ·linarith only[A,B,M,J,E,G,I,j,n,o,O,hz.hw,C,D,Q,S]
     ·linarith only[A,B,M,J,E,x,G,I,j,n,f,O,C,D,Q,S]
     ·linarith only[A,B,M,J,E,x,G,I,j,n,f,O,C,D,Q,S]
     ·linarith only[A,B,M,J,E,G,I,j,n,o,O,hz.hw,C,D,Q,S]
     ·linarith only[A,B,M,J,E,G,I,j,n,o,O,hz.hw,C,D,Q,S]
   ·linarith only[A,B,M,E,G,F,j,f,o,O,hz.hw,C,D,Q,YC,S]
  ·have S:-128≤yJ:=by clear * - jet C h;have:=h.cz;omega
   obtain ⟨s,Q⟩:=ugc (mix) C (by decide)
   linarith only[A,B,M,E,G,I,F,re,n,f,O,hz.hw,C,D,Q,S]
  ·have S:-128≤yJ:=by clear * - jet C h;have:=h.cz;omega
   obtain ⟨s,Q⟩:=ugT (mix) C (by decide)
   linarith only[A,B,M,J,E,x,G,I,F,j,o,O,C,D,Q,S]
  ·have S:-128≤yJ:=by clear * - jet C h;have:=h.cz;omega
   rcases uqo (mix) C (by decide) with ⟨s,Q,YC⟩|⟨s,Q,YC⟩|⟨s,Q⟩
   ·linarith only[A,B,M,YF,G,V,I,F,n,uk,f,YE,C,D,YC,S]
   ·linarith only[A,B,M,YF,G,V,F,n,uk,f,YE,C,D,Q,YC,S]
   ·rcases ubS h.q.hp (by decide) (15) with N|N
    ·linarith only[A,J,f,YE,s,N]
    ·rcases h.vCases with P|⟨P,U,W,d,YJ,YH⟩
     ·linarith only[A,B,M,h.q.he.2,G,V,I,F,uk,f,YE,D,Q,S,N,P]
     ·linarith only[A,B,M,YF,G,I,F,f,kz,D,s,Q,S,N,P,YH]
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
  have R:-128≤yJ:=by norm_num[urn,dSpec] at jet;exact jet
  rcases cost with ⟨C,D⟩|⟨C,D⟩|⟨C,D,Q⟩|⟨C,D,Q⟩|⟨C,D⟩
  ·rcases ulh (ucN mix hp) C (by decide) with ⟨K,F⟩|⟨K,F,N⟩
   ·rcases hf with I|I
    ·linarith only[A,E,M,J,h.q.hK,P,n,O,B,x,U,V,S,D,F,R,I]
    ·linarith only[A,E,s,o,P,n,O,B,m,f,j,U,V,S,C,D,F,R,I]
   ·rcases hf with I|I
    ·linarith only[A,E,M,J,P,n,O,B,W,U,V,S,D,K,N,R,I]
    ·linarith only[A,E,s,o,P,n,O,B,m,f,j,U,V,S,C,D,N,R,I]
  ·obtain ⟨K,F,N⟩:=uet (ucN mix hp) C (by decide)
   rcases hf with I|I
   ·linarith only[A,E,M,J,P,n,O,B,W,U,V,S,C,D,N,R,I]
   ·linarith only[A,E,s,o,P,n,O,B,m,f,j,U,V,S,C,D,N,R,I]
  ·rcases umh (ucN mix hp) C (by decide) with ⟨K,F,N⟩|⟨K,F⟩
   ·linarith only[A,M,P,O,B,W,U,V,S,ef,gr,her,C,Q,F,N,R]
   ·linarith only[A,E,M,J,P,O,B,W,U,S,hw,ef,gr,Q,K,F,R]
  ·obtain ⟨K,F⟩:=uqh (ucN mix hp) C (by decide)
   linarith only[A,E,M,J,P,O,B,W,U,S,hw,ef,gr,C,Q,F,R]
  ·obtain ⟨K,F⟩:=uqi (ucN mix hp) C (by decide)
   linarith only[A,E,M,J,P,O,B,W,U,S,hw,ef,gr,C,D,F,R]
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
  have rv:2*v≤r:=by have :=h.q.hv;have :=h.q.hr;by_cases t:v=1<;>[have :=hv t;skip]<;>omega
  obtain ⟨M,nu,lmu,xmu,nuq,rest,eqn⟩:=cost
  obtain ⟨R,nu2,lmu2,xmu2,nuq2,rest2,eqn2⟩:=mix
  obtain ⟨U67,nu,lmu,xmu,nuq,um67,ur67⟩:=uq7 nu lmu xmu nuq nu2 lmu2 xmu2 nuq2
  obtain ⟨D,nu3,lmu3,xmu3,nuq3,rest3,eqn3⟩:=jet
  rcases h.step V with C|C
  ·specialize eqn C
   simp only[Mode53.spec,ubL,ubM] at eqn
   specialize eqn2 C
   simp only[ubq,psiSpec] at eqn2
   specialize eqn3 C
   simp only[urn,dSpec] at eqn3
   obtain ⟨U75,nu,lmu,xmu,nuq,lo,ud⟩:=uq7 nu lmu xmu nuq nu3 lmu3 xmu3 nuq3
   rcases align75d1 eqn (lo.trans um67) eqn2 (lo.trans ur67) eqn3 ud (by decide) with ⟨⟨wx0,wx1⟩,⟨wx2,wx3⟩,N⟩|⟨⟨wx0,wx1,wx2,wx3⟩,⟨wx4,wx5,wx6,wx7⟩,N⟩|⟨⟨wx0,wx1,wx2,wx3⟩,⟨wx4,wx5,wx6,wx7⟩,N⟩|⟨⟨wx0,wx1,wx2⟩,⟨wx3,wx4,wx5⟩,N⟩
   ·rcases nu with F|F
    ·rcases ubS h.q.hp (by decide) (33) with U|U
     ·linarith only[A,E,P,O,J,K,B,S,m,n,V,Q,hk,hL,wx0,wx1,wx3,N,F,U]
     ·rcases step53 k (22) with f|f
      ·linarith only[A,E,P,h.b0,J,K,s,S,Q,hk,hL,C,wx1,wx3,N,U,f]
      ·linarith only[A,E,W,O,J,K,B,S,Q,hk,hL,C,wx1,wx3,N,U,f]
    ·linarith only[A,E,W,d,O,J,K,B,S,V,Q,hk,hL,wx0,wx1,wx3,N,F]
   ·rcases nu with F|F
    ·linarith only[A,E,I,P,O,J,K,B,S,m,n,V,Q,hk,wx0,wx1,wx3,wx7,N,F]
    ·linarith only[A,E,W,d,O,J,K,B,S,V,Q,hk,wx0,wx1,wx3,wx7,N,F]
   ·rcases nu with F|F
    ·linarith only[A,E,I,P,O,J,K,B,S,m,n,V,Q,hk,wx0,wx1,wx3,wx7,N,F]
    ·linarith only[A,E,W,d,O,J,K,B,S,V,Q,hk,wx0,wx1,wx3,wx7,N,F]
   ·rcases nu with F|F
    ·linarith only[A,E,I,W,O,J,K,B,s,o,m,n,Q,hk,lmu,C,wx2,wx5,N,F]
    ·linarith only[A,E,I,h.q.hs,O,J,K,B,S,Q,hk,rv,C,wx0,wx2,wx5,N]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,ubL,ubM] at y
   have y2:=rest2 (by omega)
   simp only[ubq,psiSpec] at y2
   have y71:-192+3*U67≤yT:=by linarith only[y,um67]
   have w71:-128+2*U67≤yW:=by linarith only[y2,ur67]
   have N:=rest3 (by omega)
   norm_num[urn,dSpec] at N
   rcases nu with j|j
   ·linarith only[A,I,P,O,J,K,B,g,m,n,x,Q,hk,hL,lmu,C,y71,w71,N,j]
   ·linarith only[A,I,h.q.hs,O,J,K,B,o,x,Q,hs,rv,lmu,C,y71,w71,N,j]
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
  have hw:r+1≤w:=high.hw
  obtain ⟨lm,la,lb⟩:=h.peak high
  obtain ⟨rest,hb2,hb3,one,se⟩:=cost
  rcases h.bucket hg with E|⟨E,f⟩|⟨E,f⟩|⟨E,f⟩
  ·specialize one E
   simp only[Main,Mode53.spec,ubL,ubM] at one
   have extra:=mainY E
   simp only[Main,ubq,psiSpec] at extra
   specialize jm E
   simp only[Main,urn,dSpec] at jm
   rcases one with ⟨D,N,P,YC⟩|⟨D,N,P⟩|⟨D,N,P⟩|⟨D,N⟩|⟨D,N,P,YC⟩|⟨D,N,P⟩|⟨D,N,P,_⟩|⟨D,N⟩
   ·have S:128≤yJ:=by clear * - jm D;omega
    obtain ⟨n,V,Q,l⟩:=compatibleMain67x0 (extra) D (by decide)
    linarith only[A,F,YA,h.q.ha,h.b0,o,hg,hw,B,D]
   ·have S:0≤yJ:=by clear * - jm D;omega
    obtain ⟨n,V,Q⟩:=compatibleMain67x1 (extra) D (by decide)
    linarith only[A,F,YA,h.q.ha,h.b0,o,hg,hw,B,D]
   ·have S:-128≤yJ:=by clear * - jm D;omega
    obtain ⟨n,V,Q⟩:=uqj (extra) D (by decide)
    linarith only[A,J,F,o,K,C,av,yn,ya,hg,s,hw,B,la,D,N,P,Q,S]
   ·have S:256≤yJ:=by clear * - jm D;omega
    have ineq:=ex rfl rfl E D
    obtain ⟨n,V⟩:=uqk (extra) D (by decide)
    linarith only[A,J,O,I,F,M,o,K,C,av,hg,s,B,la,D,N,S,ineq]
   ·have S:128≤yJ:=by clear * - jm D;omega
    obtain ⟨n,V,Q,l⟩:=uql (extra) D (by decide)
    rcases ubS h.q.hp (by decide) (25) with U|U
    ·linarith only[A,J,F,o,K,C,un,av,hg,s,B,la,D,N,YC,l,S,U]
    ·linarith only[A,J,I,R,M,o,K,C,g,s,E,D,N,YC,l,S,U]
   ·have S:0≤yJ:=by clear * - jm D;omega
    obtain ⟨n,V,Q⟩:=uqm (extra) D (by decide)
    rcases ubS h.q.hp (by decide) (22) with U|U
    ·rcases step53 i (0) with m|m
     ·linarith only[A,J,O,F,h.b0,K,C,g,yn,ya,hg,B,la,D,P,Q,S,U,m]
     ·rcases ubS h.q.hp (by decide) (21) with x|x
      ·linarith only[A,h.q.he.2,F,YA,h.q.ha,h.b0,o,hg,B,D,x]
      ·linarith only[A,J,O,F,M,o,K,un,g,s,E,D,P,Q,S,m,x]
    ·rcases ubS (show (a-a%2)%2=0 by omega) (by decide) (0) with m|m
     ·linarith only[A,J,O,I,R,M,K,C,g,ay,s,B,E,D,P,Q,S,U,m]
     ·linarith only[A,J,O,I,F,M,o,K,C,g,ya,hg,s,B,D,P,Q,S,m]
   ·have S:-128≤yJ:=by clear * - jm D;omega
    obtain ⟨n,V,Q,_⟩:=uiO (extra) D (by decide)
    rcases h.vCases with U|⟨U,YE,YO,YN,YM,YK⟩
    ·rcases h.ubv high with ⟨m,d⟩|⟨m,d,YD,YH⟩|⟨m,d,YD,YH⟩|⟨m,d,YD,YH,YJ⟩|⟨m,d,YD,YH,YJ⟩
     ·linarith only[A,J,I,M,K,av,s,B,W,lm,E,D,N,P,Q,S,U,m]
     ·rcases ubS h.q.hp (by decide) (20) with x|x
      ·linarith only[A,h.q.he.2,F,YA,h.q.ha,hg,lm,x]
      ·rcases ubS h.q.hp (by decide) (21) with YG|YG
       ·rcases step53 i (0) with YF|YF
        ·linarith only[A,J,F,M,K,un,g,yn,ya,hg,B,D,N,P,Q,S,YD,YG,YF]
        ·linarith only[A,J,YA,M,K,un,g,s,B,E,D,N,P,Q,S,d,x,YF]
       ·linarith only[A,J,I,R,M,K,un,g,B,E,D,N,P,Q,S,U,d,YG]
     ·rcases ubS h.q.hp (by decide) (21) with x|x
      ·linarith only[A,J,M,K,un,g,yn,ya,B,lm,E,D,N,P,Q,S,U,d,x]
      ·linarith only[A,J,R,M,K,un,g,YB,E,D,N,P,Q,S,U,d,x]
     ·linarith only[A,J,I,M,K,un,g,s,B,lm,E,D,N,P,Q,S,U,d]
     ·linarith only[A,J,I,M,K,un,g,s,B,lm,E,D,N,P,Q,S,U,d]
    ·linarith only[A,J,R,M,K,C,s,B,W,E,D,N,P,Q,S,U,YE,YK]
   ·have S:-128≤yJ:=by clear * - jm D;omega
    obtain ⟨n,V⟩:=ued (extra) D (by decide)
    rcases se E D with ⟨U,YE⟩|U
    ·simp only at YE
     linarith only[A,J,O,R,M,K,C,g,s,B,W,YB,lm,E,D,V,YE,S]
    ·linarith only[A,J,O,R,M,K,C,g,s,B,W,YB,lm,E,N,V,U,S]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,ubL,ubM] at y
   have y2:=restY (by omega)
   simp only[ubq,psiSpec] at y2
   have S:=jr (by omega)
   norm_num[urn,dSpec] at S
   rcases hb2 E with j|⟨j,YI⟩|j
   ·linarith only[A,O,I,F,M,o,K,C,av,s,B,la,E,f,y,y2,S,j]
   ·linarith only[A,I,F,M,o,K,C,av,s,B,la,E,f,y,y2,S,j,YI]
   ·rcases h.ubv high with ⟨n,V⟩|⟨n,V,Q,l⟩|⟨n,V,Q,l⟩|⟨n,V,Q,l,YL⟩|⟨n,V,Q,l,YL⟩
    ·linarith only[A,O,R,M,K,uv,av,s,B,W,lm,E,f,y,y2,S,j,n]
    ·linarith only[A,O,I,R,M,K,un,g,s,B,W,E,f,y,y2,S,j,V]
    ·linarith only[A,O,R,M,K,un,g,s,W,YB,E,f,y,y2,S,j,V]
    ·linarith only[A,O,R,M,K,un,g,s,B,lm,E,f,y,y2,S,j,V,Q]
    ·linarith only[A,O,R,M,K,un,g,s,B,lm,E,f,y,y2,S,j,V,Q]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,ubL,ubM] at y
   have y2:=restY (by omega)
   simp only[ubq,psiSpec] at y2
   have S:=jr (by omega)
   norm_num[urn,dSpec] at S
   rcases hb3 E with j|⟨j,YI,YP⟩|j
   ·linarith only[A,O,I,F,M,o,K,C,av,cm,s,B,la,E,y,y2,S,j]
   ·linarith only[A,I,F,M,o,K,C,av,cm,s,B,la,E,y,y2,S,j,YI]
   ·linarith only[A,O,R,M,K,C,g,cm,s,B,W,YB,lm,E,y,y2,S,j]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,ubL,ubM] at y
   have y2:=restY (by omega)
   simp only[ubq,psiSpec] at y2
   have S:=jr (by omega)
   norm_num[urn,dSpec] at S
   linarith only[A,O,I,F,M,o,K,C,av,yn,ya,s,B,W,E,f,y,y2,S]
end ProximityPrize.SubmissionBinaryLower.ube.ubf
end
namespace ProximityPrize.SubmissionBinaryLower.uga.Frame
open Lean (RArray)
open FQ RationalRows ube.ubf
set_option maxRecDepth 25000
set_option maxHeartbeats 240000000
theorem LF6072 (z:Site74) (J:ℚ) (b:J+128≤(2*(z.x18-z.x19)+(z.x15-2*z.x19))) (pay:∀ (d:Line53) (C E:ℤ),ule .d .psi 64 d C E → 0≤d.total 64 z.db (2*z.dt+z.du) (z.back+z.boost) z.dt z.x14 ((z.x18-z.x19)/2) z.x10 (z.x17+z.x15-z.x19) (z.x15-2*z.x19) (z.x4+z.x5) z.x5 z.x6 (z.x8-z.x27) z.joint z.cr z.xr z.sr+C*z.mix+E*J):F6072 z:=by
 have h:=pay ⟨38943477,6250500,-99999980,24801541,25198574,-49999975,-14141483,0,1502313,93750010,0,10897662,-14460651,308002,1365943,0,435847⟩ (831384) (43027) ⟨by decide,by decide,by decide,jet76db1231k0⟩
 dsimp only [F6072,holds,coords,R6072,qval,coord]
 norm_num [Line53.total,Line53.offset] at h
 linear_combination (4:ℚ)/2*h + (172108:ℚ)/2*b
theorem LF6189i (z:Site74) (pay:∀ (d:Line53) (C E:ℤ),ule .d .psi 64 d C E → 0≤d.total 64 z.db (2*z.dt+z.du) (z.back+z.boost) z.dt z.x14 ((z.x18-z.x19)/2) z.x10 (z.x17+z.x15-z.x19) (z.x15-2*z.x19) (z.x4+z.x5) z.x5 z.x6 (z.x8-z.x27) z.joint z.cr z.xr z.sr+C*z.mix+E*z.JB):F6189 z:=by
 have h:=pay ⟨38943477,6250500,-99999980,24801541,25198574,-49999975,-14141483,0,1502313,93750010,0,10897662,-14460651,308002,1365943,0,435847⟩ (831384) (43027) ⟨by decide,by decide,by decide,jet76db1231k0⟩
 dsimp only [F6189,holds,coords,R6189,qval,coord]
 norm_num [Line53.total,Line53.offset] at h
 linear_combination (2:ℚ)/1*h
end ProximityPrize.SubmissionBinaryLower.uga.Frame

section
set_option maxHeartbeats 95000000
set_option maxRecDepth 7600
namespace ProximityPrize.SubmissionBinaryLower.ube.ubf
theorem jet76eb297k13:JRulesB72 .e .psi 256 ⟨26671914,24827299,-30931941,4904365,20128027,-25032252,-3928021,0,1687530,10,617761,6437179,-11072678,0,1070897,0,557562⟩ 64156 346551:=by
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
  rcases cost with ⟨E,G,YK,d⟩|⟨E,G⟩|⟨E,G⟩|⟨E,G⟩|⟨E,G⟩
  ·have j:0≤yJ:=by clear * - jet E h;have:=h.cz;omega
   rcases uqn (mix) E (by decide) with ⟨YB,Q,g,YA⟩|⟨YB,Q,g,YA,YJ⟩
   ·rcases h.cash67 with f|⟨f,YC⟩
    ·rcases h.ucJ with ⟨N,S⟩|⟨N,S⟩|⟨N,S,o,V⟩|⟨N,S,o,V⟩|⟨N,S,o,V⟩|⟨N,S,o,V⟩|⟨N,S,o,V⟩
     ·linarith only[A,f,N]
     ·rcases ubS h.q.hp (by decide) (0) with U|U
      ·rcases step53 i (0) with O|O
       ·rcases ubS (show (a-a%2)%2=0 by omega) (by decide) (0) with YD|YD
        ·linarith only[A,C,F,h.b0,K,R,re,un,m,n,P,E,G,d,YA,j]
        ·linarith only[A,C,h.b0,K,R,M,re,un,m,ya,n,P,E,G,d,YA,j,YD]
       ·rcases step53 b (0) with YD|YD
        ·rcases ubS (show (a-a%2)%2=0 by omega) (by decide) (0) with YH|YH
         ·linarith only[A,C,B,F,R,l,x,n,hz.hw,E,G,d,YA,j,O,YD]
         ·linarith only[A,C,B,F,R,l,x,n,hz.hw,E,G,d,YA,j,O,YD]
        ·rcases step53 k (-1) with YH|YH
         ·linarith only[A,B,I,F,YF,E,YD,YH]
         ·linarith only[A,C,B,F,K,R,l,x,n,E,G,d,YA,j,O,YH]
      ·linarith only[A,C,s,K,R,un,m,uv,x,P,kz,G,d,YA,j,U]
     ·linarith only[A,C,W,s,K,R,m,x,P,E,G,d,YA,j,f,S,o]
     ·linarith only[A,C,W,s,K,R,m,x,P,E,G,d,YA,j,f,S,o]
     ·linarith only[A,C,W,s,K,R,m,x,P,E,G,d,YA,j,f,S,o]
     ·linarith only[A,C,W,B,K,m,x,P,E,G,d,YA,j,f,S,o,V]
     ·linarith only[A,C,B,K,YF,m,x,P,E,G,d,YA,j,f,S,o,V]
    ·rcases ubS h.modT (by decide) (0) with N|N
     ·linarith only[A,C,W,s,B,K,R,uk,n,P,G,d,YA,j,f,N]
     ·linarith only[A,C,s,K,YF,R,un,ue,n,P,E,G,d,YA,j,N]
   ·linarith only[A,C,s,K,YF,R,l,un,ue,n,P,E,G,d,YJ,j]
  ·have j:-512≤yJ:=by clear * - jet E h;have:=h.cz;omega
   rcases uhz (mix) E (by decide) with ⟨YB,Q⟩|⟨YB,Q,g⟩
   ·rcases h.noGPay with f|⟨f,YC⟩|f
    ·linarith only[A,J,B,I,h.b0,YF,az,hz.hw,E,f]
    ·rcases h.cash67 with N|⟨N,S⟩
     ·linarith only[A,f,N]
     ·linarith only[A,C,D,F,K,ur,ue,P,az,hz.hw,E,G,Q,j,f,YC,S]
    ·rcases h.ucJ with ⟨N,S⟩|⟨N,S⟩|⟨N,S,o,V⟩|⟨N,S,o,V⟩|⟨N,S,o,V⟩|⟨N,S,o,V⟩|⟨N,S,o,V⟩
     ·linarith only[A,C,D,I,F,K,av,x,n,P,hz.hw,E,G,Q,j,f,S]
     ·linarith only[A,C,D,W,B,K,M,un,m,x,n,E,G,Q,j,f,S]
     ·linarith only[A,C,D,J,B,I,F,K,M,m,P,E,G,Q,j,N,V]
     ·rcases h.zero67 with U|U|U|⟨U,YE⟩|U|U|U
      ·linarith only[A,N,U]
      ·linarith only[A,S,U]
      ·rcases h.ucM with O|O|O|O|⟨O,YG⟩|O|O|O
       ·linarith only[A,N,O]
       ·linarith only[A,S,O]
       ·linarith only[A,C,D,J,B,F,K,m,P,E,G,Q,j,N,V,U,O]
       ·linarith only[A,C,D,J,K,M,un,m,x,n,P,hz.hw,E,G,Q,j,O]
       ·linarith only[A,C,D,B,I,F,K,M,m,n,P,E,G,Q,j,N,YG]
       ·linarith only[A,C,D,J,B,F,K,m,x,P,E,G,Q,j,N,V,O]
       ·linarith only[A,C,D,J,B,I,F,K,M,m,P,E,G,Q,j,N,O]
       ·linarith only[A,C,D,J,B,F,K,M,m,x,P,E,G,Q,j,N,O]
      ·linarith only[A,C,D,B,I,F,K,M,m,x,P,E,G,Q,j,N,YE]
      ·linarith only[A,C,D,B,I,F,K,m,x,P,E,G,Q,j,N,V,U]
      ·linarith only[A,C,D,J,B,I,F,K,M,m,P,E,G,Q,j,N,U]
      ·linarith only[A,C,D,J,B,I,F,K,M,m,P,E,G,Q,j,N,U]
     ·linarith only[A,C,D,B,I,F,K,m,x,P,E,G,Q,j,N,o,V]
     ·rcases h.zero67 with U|U|U|⟨U,YE⟩|U|U|U
      ·linarith only[A,N,U]
      ·linarith only[A,S,U]
      ·linarith only[A,C,D,J,B,I,F,K,M,m,P,E,G,Q,j,N,U]
      ·linarith only[A,C,D,B,I,F,K,M,m,x,P,E,G,Q,j,N,YE]
      ·linarith only[A,C,D,J,B,I,F,K,m,P,E,G,Q,j,N,V,U]
      ·linarith only[A,C,D,J,B,I,F,K,M,m,P,E,G,Q,j,N,U]
      ·linarith only[A,C,D,J,B,I,F,K,M,m,P,E,G,Q,j,N,U]
     ·rcases h.zero67 with U|U|U|⟨U,YE⟩|U|U|U
      ·linarith only[A,N,U]
      ·linarith only[A,S,U]
      ·rcases h.ucM with O|O|O|O|⟨O,YG⟩|O|O|O
       ·linarith only[A,N,O]
       ·linarith only[A,S,O]
       ·linarith only[A,C,D,J,B,F,K,m,P,E,G,Q,j,N,V,U,O]
       ·linarith only[A,C,D,J,B,I,F,K,M,m,P,E,G,Q,j,N,O]
       ·linarith only[A,C,D,B,F,K,M,un,m,x,n,P,E,G,Q,j,O]
       ·linarith only[A,C,D,J,B,F,K,m,x,P,E,G,Q,j,N,V,O]
       ·linarith only[A,C,D,J,B,F,K,M,m,x,P,E,G,Q,j,N,O]
       ·linarith only[A,C,D,J,B,F,K,M,m,x,P,E,G,Q,j,N,O]
      ·linarith only[A,C,D,B,I,F,K,M,m,x,P,E,G,Q,j,N,YE]
      ·linarith only[A,C,D,J,B,I,F,K,m,P,E,G,Q,j,N,V,U]
      ·rcases h.ucM with O|O|O|O|⟨O,YG⟩|O|O|O
       ·linarith only[A,N,O]
       ·linarith only[A,S,O]
       ·linarith only[A,C,D,F,K,re,un,m,n,P,E,G,Q,j,V,U,O]
       ·linarith only[A,C,D,J,B,F,K,M,m,x,P,E,G,Q,j,N,O]
       ·linarith only[A,C,D,B,I,F,K,M,m,x,P,E,G,Q,j,N,YG]
       ·linarith only[A,C,D,J,B,I,F,K,m,P,E,G,Q,j,N,V,O]
       ·linarith only[A,C,D,J,B,I,F,K,M,m,P,E,G,Q,j,N,O]
       ·linarith only[A,C,D,J,B,I,F,K,M,m,P,E,G,Q,j,N,O]
      ·linarith only[A,C,D,J,B,I,F,K,M,m,P,E,G,Q,j,N,U]
   ·rcases h.noGPay with f|⟨f,YC⟩|f
    ·linarith only[A,J,B,I,h.b0,YF,az,hz.hw,E,f]
    ·linarith only[A,C,D,B,F,K,h.pay.floor,av,x,n,P,hz.hw,E,G,g,j,YC]
    ·rcases h.ucJ with ⟨N,S⟩|⟨N,S⟩|⟨N,S,o,V⟩|⟨N,S,o,V⟩|⟨N,S,o,V⟩|⟨N,S,o,V⟩|⟨N,S,o,V⟩
     ·linarith only[A,C,D,I,F,K,av,x,n,P,hz.hw,E,G,g,j,f,S]
     ·linarith only[A,C,D,W,B,K,M,un,m,x,n,E,G,g,j,f,S]
     ·linarith only[A,C,D,J,B,I,F,K,M,m,P,E,G,g,j,N,V]
     ·linarith only[A,C,D,W,B,K,M,un,m,x,n,P,E,G,g,j,V]
     ·linarith only[A,C,D,B,I,F,K,m,x,P,E,G,g,j,N,o,V]
     ·rcases h.vCases with U|⟨U,YE,YO,YN,YM,YL⟩
      ·rcases h.zero67 with O|O|O|⟨O,YG⟩|O|O|O
       ·linarith only[A,N,O]
       ·linarith only[A,S,O]
       ·linarith only[A,C,D,J,B,I,F,K,M,m,P,E,G,g,j,N,O]
       ·linarith only[A,C,D,F,K,M,m,x,P,E,G,g,j,N,U,O,YG]
       ·linarith only[A,C,D,J,B,I,F,K,m,P,E,G,g,j,N,V,O]
       ·linarith only[A,C,D,J,B,I,F,K,M,m,P,E,G,g,j,N,O]
       ·linarith only[A,C,D,J,B,I,F,K,M,m,P,E,G,g,j,N,O]
      ·linarith only[A,C,D,J,s,K,l,un,n,E,G,g,j,f,V,U,YE]
     ·linarith only[A,C,D,W,s,K,M,un,m,x,n,E,G,g,j,f,V]
  ·have j:-1024≤yJ:=by clear * - jet E h;have:=h.cz;omega
   obtain ⟨YB,Q⟩:=ugc (mix) E (by decide)
   rcases h.noGPay with f|⟨f,YC⟩|f
   ·linarith only[A,J,B,I,h.b0,YF,az,hz.hw,E,f]
   ·linarith only[A,C,D,B,F,K,h.pay.floor,av,x,n,P,hz.hw,E,G,Q,j,YC]
   ·rcases h.ucJ with ⟨N,S⟩|⟨N,S⟩|⟨N,S,o,V⟩|⟨N,S,o,V⟩|⟨N,S,o,V⟩|⟨N,S,o,V⟩|⟨N,S,o,V⟩
    ·linarith only[A,C,D,I,F,K,av,x,n,P,hz.hw,E,G,Q,j,f,S]
    ·linarith only[A,C,D,W,B,K,M,un,m,x,n,E,G,Q,j,f,S]
    ·linarith only[A,C,D,J,B,I,F,K,M,m,P,E,G,Q,j,N,V]
    ·linarith only[A,C,D,W,B,K,M,un,m,x,n,P,E,G,Q,j,V]
    ·linarith only[A,C,D,B,I,F,K,m,x,P,E,G,Q,j,N,o,V]
    ·linarith only[A,C,D,W,s,K,M,un,m,x,n,E,G,Q,j,f,V]
    ·linarith only[A,C,D,W,s,K,M,un,m,x,n,E,G,Q,j,f,V]
  ·have j:-1024≤yJ:=by clear * - jet E h;have:=h.cz;omega
   obtain ⟨YB,Q⟩:=ugT (mix) E (by decide)
   rcases h.noGPay with f|⟨f,YC⟩|f
   ·linarith only[A,J,B,I,h.b0,YF,az,hz.hw,E,f]
   ·linarith only[A,C,D,B,F,K,h.pay.floor,av,x,n,P,hz.hw,E,G,Q,j,YC]
   ·linarith only[A,C,D,B,F,K,m,av,x,P,az,hz.hw,E,G,Q,j,f]
  ·have j:-1024≤yJ:=by clear * - jet E h;have:=h.cz;omega
   rcases uqo (mix) E (by decide) with ⟨YB,Q,g⟩|⟨YB,Q,g⟩|⟨YB,Q⟩
   ·linarith only[A,C,D,W,s,K,YF,R,m,uk,x,YI,E,G,g,j]
   ·linarith only[A,C,D,W,s,K,YF,R,m,uk,x,YI,E,G,g,j]
   ·rcases ubS h.q.hp (by decide) (63) with f|f
    ·linarith only[A,B,x,YI,YB,f]
    ·linarith only[A,C,D,s,K,R,m,uv,uk,x,kz,YI,G,Q,j,f]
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
  have P:-1024≤yJ:=by norm_num[urn,eSpec] at jet;exact jet
  rcases cost with ⟨D,E⟩|⟨D,E⟩|⟨D,E,j⟩|⟨D,E,j⟩|⟨D,E⟩
  ·rcases ulh (ucN mix hp) D (by decide) with ⟨Q,K⟩|⟨Q,K,O⟩
   ·rcases hf with J|J
    ·rcases ubV hb0 (by decide) (-49) with M|M
     ·linarith only[A,C,B,g,m,n,h.pay.floor,V,f,uk,W,ie,lf,E,K,P,J,M]
     ·rcases ubS h.q.hp (by decide) (255) with S|S
      ·linarith only[A,C,B,m,n,h.pay.floor,V,f,uk,W,o,ie,E,K,P,J,M,S]
      ·rcases h.bucket o with R|⟨R,s⟩|⟨R,s⟩|⟨R,s⟩
       ·linarith only[A,h.q.hc,C,B,F,U,m,n,h.pay.floor,V,f,uk,E,K,P,M,S,R]
       ·linarith only[A,C,B,F,U,m,n,h.pay.floor,V,f,uk,E,K,P,J,M,R,s]
       ·linarith only[A,C,B,F,U,m,n,h.pay.floor,V,f,uk,W,E,K,P,J,M,R]
       ·linarith only[A,C,B,F,m,n,h.pay.floor,V,f,uk,ie,E,K,P,J,M,R,s]
    ·linarith only[A,C,B,F,g,d,x,I,N,f,yn,ya,W,o,D,E,K,P,J]
   ·rcases hf with J|J
    ·linarith only[A,C,B,F,U,d,x,I,V,l,W,o,E,Q,O,P,J]
    ·linarith only[A,C,B,F,d,x,I,N,V,f,yn,ya,W,o,D,E,O,P,J]
  ·obtain ⟨Q,K,O⟩:=uet (ucN mix hp) D (by decide)
   rcases hf with J|J
   ·linarith only[A,C,B,F,U,d,x,I,V,l,W,o,D,E,O,P,J]
   ·rcases h.far1 o more D with M|M
    ·rcases ubS h.q.hp (by decide) (140) with S|S
     ·linarith only[A,C,B,g,d,x,I,V,f,yn,ya,W,o,D,E,O,P,J,S]
     ·linarith only[A,C,B,F,d,x,I,N,un,f,W,o,D,E,O,P,J,S]
    ·linarith only[A,C,B,F,g,d,x,I,N,f,yn,ya,W,D,E,O,P,J,M]
  ·rcases umh (ucN mix hp) D (by decide) with ⟨Q,K,O⟩|⟨Q,K⟩
   ·linarith only[A,B,F,d,x,I,un,V,l,W,gr,her,D,j,K,O,P]
   ·linarith only[A,C,B,F,n,h.pay.floor,V,l,f,W,ie,hw,gr,her,j,Q,K,P]
  ·obtain ⟨Q,K⟩:=uqh (ucN mix hp) D (by decide)
   linarith only[A,C,B,F,n,h.pay.floor,V,l,f,W,ie,hw,gr,her,D,j,K,P]
  ·obtain ⟨Q,K⟩:=uqi (ucN mix hp) D (by decide)
   linarith only[A,C,B,F,n,h.pay.floor,V,l,f,W,ie,hw,gr,her,D,E,K,P]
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
  have rv:2*v≤r:=by have :=h.q.hv;have :=h.q.hr;by_cases t:v=1<;>[have :=hv t;skip]<;>omega
  obtain ⟨M,nu,lmu,xmu,nuq,rest,eqn⟩:=cost
  obtain ⟨R,nu2,lmu2,xmu2,nuq2,rest2,eqn2⟩:=mix
  obtain ⟨U67,nu,lmu,xmu,nuq,um67,ur67⟩:=uq7 nu lmu xmu nuq nu2 lmu2 xmu2 nuq2
  obtain ⟨D,nu3,lmu3,xmu3,nuq3,rest3,eqn3⟩:=jet
  rcases h.step j with F|F
  ·specialize eqn F
   simp only[Mode53.spec,ubL,ubM] at eqn
   specialize eqn2 F
   simp only[ubq,psiSpec] at eqn2
   specialize eqn3 F
   simp only[urn,eSpec] at eqn3
   obtain ⟨U75,nu,lmu,xmu,nuq,lo,ud⟩:=uq7 nu lmu xmu nuq nu3 lmu3 xmu3 nuq3
   rcases align75e1 eqn (lo.trans um67) eqn2 (lo.trans ur67) eqn3 ud (by decide) with ⟨⟨wx0,wx1⟩,⟨wx2,wx3⟩,Q⟩|⟨⟨wx0,wx1,wx2,wx3⟩,⟨wx4,wx5,wx6,wx7⟩,Q⟩|⟨⟨wx0,wx1,wx2,wx3⟩,⟨wx4,wx5,wx6,wx7⟩,Q⟩|⟨⟨wx0,wx1,wx2⟩,⟨wx3,wx4,wx5⟩,Q⟩
   ·rcases nu with I|I
    ·rcases ubS h.q.hp (by decide) (133) with U|U
     ·linarith only[A,C,S,J,h.q.ha,j,hs,wx0,I,U]
     ·linarith only[A,N,C,K,P,O,B,E,m,n,j,hs,hL,wx0,wx1,wx3,Q,I,U]
    ·linarith only[A,N,C,K,J,P,O,B,E,d,j,hs,hL,wx0,wx1,wx3,Q,I]
   ·rcases nu with I|I
    ·linarith only[A,N,C,K,S,P,O,B,E,n,yn,ya,j,hs,wx0,wx1,wx3,wx7,Q,I]
    ·linarith only[A,N,C,K,J,P,O,B,E,d,j,hs,wx0,wx1,wx3,wx7,Q,I]
   ·rcases nu with I|I
    ·linarith only[A,N,C,K,S,P,O,B,E,n,yn,ya,j,hs,wx0,wx1,wx3,wx7,Q,I]
    ·linarith only[A,N,C,K,J,P,O,B,E,d,j,hs,wx0,wx1,wx3,wx7,Q,I]
   ·rcases nu with I|I
    ·linarith only[A,N,C,K,P,O,B,E,m,n,g,hs,rv,lmu,F,wx2,wx5,Q,I]
    ·rcases uca nuq with U|⟨U,YA⟩
     ·linarith only[A,N,C,K,J,P,O,B,E,d,hs,F,wx0,wx2,wx5,Q,I,U]
     ·rcases step53 k (-1) with f|f
      ·linarith only[A,S,J,P,O,l,ie,hk,f]
      ·rcases h.cash67 with W|⟨W,YC⟩
       ·rcases h.vCases with o|⟨o,YH,YG,YF,YE,YB⟩
        ·rcases step53 k (0) with V|V
         ·linarith only[A,N,S,h.bi,O,B,l,ut,hk,hs,F,wx0,wx2,wx5,Q,W,V]
         ·linarith only[A,N,C,K,h.bi,B,m,ut,g,hk,F,wx0,wx2,wx5,Q,o,V]
        ·rcases ubS h.q.hp (by decide) (0) with V|V
         ·linarith only[A,C,rv,o,V]
         ·linarith only[A,N,C,K,J,P,O,B,E,hs,F,wx0,wx2,wx5,Q,YB,V]
       ·linarith only[A,N,C,P,O,B,l,m,n,g,hk,F,wx0,wx2,wx5,Q,W,YC]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,ubL,ubM] at y
   have y2:=rest2 (by omega)
   simp only[ubq,psiSpec] at y2
   have y71:-768+3*U67≤yT:=by linarith only[y,um67]
   have w71:-512+2*U67≤yW:=by linarith only[y2,ur67]
   have Q:=rest3 (by omega)
   norm_num[urn,eSpec] at Q
   rcases nu with x|x
   ·linarith only[A,C,K,S,P,O,B,E,n,yn,ya,cm,hs,hL,lmu,F,y71,w71,Q,x]
   ·rcases uca nuq with I|⟨I,s⟩
    ·linarith only[A,C,J,P,O,B,m,ut,d,cm,hs,lmu,F,y71,w71,Q,x,I]
    ·rcases h.cash67 with U|⟨U,YA⟩
     ·rcases h.vCases with f|⟨f,YL,YK,YJ,YI,YD⟩
      ·linarith only[A,C,P,O,B,l,m,ut,g,cm,hs,F,y71,w71,Q,I,s,f]
      ·rcases ubS h.q.hp (by decide) (0) with W|W
       ·linarith only[A,C,rv,f,W]
       ·linarith only[A,C,K,J,P,O,B,E,cm,hs,F,y71,w71,Q,I,s,YD,W]
     ·linarith only[A,C,P,O,B,l,m,n,g,cm,hs,F,y71,w71,Q,I,s,U,YA]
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
  have hw:r+1≤w:=high.hw
  obtain ⟨lm,la,lb⟩:=h.peak high
  obtain ⟨rest,hb2,hb3,one,se⟩:=cost
  rcases h.bucket hg with J|⟨J,YE⟩|⟨J,YE⟩|⟨J,YE⟩
  ·specialize one J
   simp only[Main,Mode53.spec,ubL,ubM] at one
   have extra:=mainY J
   simp only[Main,ubq,psiSpec] at extra
   specialize jm J
   simp only[Main,urn,eSpec] at jm
   rcases one with ⟨E,P,R,YJ⟩|⟨E,P,R⟩|⟨E,P,R⟩|⟨E,P⟩|⟨E,P,R,YJ⟩|⟨E,P,R⟩|⟨E,P,R,_⟩|⟨E,P⟩
   ·have V:-1024≤yJ:=by clear * - jm E;omega
    obtain ⟨YG,x,n,YM⟩:=compatibleMain67x0 (extra) E (by decide)
    linarith only[A,F,D,YD,m,d,hg,hw,C,E]
   ·have V:0≤yJ:=by clear * - jm E;omega
    obtain ⟨YG,x,n⟩:=compatibleMain67x1 (extra) E (by decide)
    linarith only[A,F,D,YD,m,d,hg,hw,C,E]
   ·have V:-512≤yJ:=by clear * - jm E;omega
    obtain ⟨YG,x,n⟩:=uqj (extra) E (by decide)
    linarith only[A,I,B,F,m,d,M,K,l,av,hg,C,la,E,P,R,n,V]
   ·have V:-512≤yJ:=by clear * - jm E;omega
    obtain ⟨YG,x⟩:=uqk (extra) E (by decide)
    rcases ubS h.q.hp (by decide) (114) with Q|Q
    ·linarith only[A,B,F,D,YD,m,d,hg,C,E,Q]
    ·rcases h.vCases with O|⟨O,U,g,j,YI,YL⟩
     ·rcases h.cash67 with W|⟨W,Yf⟩
      ·linarith only[A,I,N,B,YC,m,d,M,l,J,E,P,x,V,Q,O,W]
      ·linarith only[A,I,N,B,YC,m,d,M,av,C,J,E,P,x,V,Q,O,W]
     ·rcases ubS h.q.hp (by decide) (115) with W|W
      ·linarith only[A,B,hg,C,E,U,j,W]
      ·linarith only[A,I,N,YC,D,f,K,h.pay.floor,ie,C,J,E,P,x,V,U,YL,W]
   ·have V:-1024≤yJ:=by clear * - jm E;omega
    obtain ⟨YG,x,n,YM⟩:=uql (extra) E (by decide)
    rcases ubS h.q.hp (by decide) (101) with Q|Q
    ·linarith only[A,B,F,D,YD,m,d,hg,C,E,Q]
    ·rcases h.vCases with O|⟨O,U,g,j,YI,YL⟩
     ·linarith only[A,I,B,F,m,M,K,l,av,hg,C,la,E,P,YJ,YM,V,Q]
     ·linarith only[A,I,B,YC,D,m,d,M,K,hg,C,E,P,YJ,YM,V,U,YL]
   ·have V:0≤yJ:=by clear * - jm E;omega
    obtain ⟨YG,x,n⟩:=uqm (extra) E (by decide)
    rcases ubS h.q.hp (by decide) (88) with Q|Q
    ·linarith only[A,B,F,D,YD,m,d,hg,C,E,Q]
    ·rcases step53 b (0) with O|O
     ·rcases step53 i (0) with W|W
      ·rcases ubS h.q.hp (by decide) (89) with o|o
       ·linarith only[A,B,F,YD,m,hg,C,la,E,W,o]
       ·rcases h.vCases with YA|⟨YA,YP,YO,YT,YS,YR⟩
        ·linarith only[A,I,N,B,YC,m,d,M,um,l,J,E,R,n,V,o,YA]
        ·linarith only[A,I,N,B,YC,M,K,ie,C,J,E,R,n,V,O,o,YP,YR]
      ·rcases h.cash67 with o|⟨o,YK⟩
       ·rcases step53 k (165) with YA|YA
        ·linarith only[A,F,D,m,d,ie,E,Q,YA]
        ·linarith only[A,I,N,B,D,M,l,J,E,R,n,V,Q,O,W,o,YA]
       ·rcases h.uCases with YA|⟨YA,YP,YO,YT,YS⟩
        ·linarith only[A,I,N,B,D,m,d,M,J,E,R,n,V,Q,W,o,YA]
        ·linarith only[A,I,N,B,D,m,d,M,um,hg,C,E,R,n,V,W,o,YO]
     ·linarith only[A,I,N,B,F,D,M,K,l,av,hg,C,la,E,R,n,V,O]
   ·have V:-512≤yJ:=by clear * - jm E;omega
    obtain ⟨YG,x,n,_⟩:=uiO (extra) E (by decide)
    rcases h.ubv high with ⟨Q,s⟩|⟨Q,s,YH,YF⟩|⟨Q,s,YH,YF⟩|⟨Q,s,YH,YF,Yj⟩|⟨Q,s,YH,YF,Yj⟩
    ·rcases h.cash67 with O|⟨O,U⟩
     ·linarith only[A,Q,O]
     ·linarith only[A,I,B,f,uv,av,C,S,lm,J,E,P,R,n,V,Q,s,U]
    ·rcases ubS h.q.hp (by decide) (84) with O|O
     ·linarith only[A,B,F,D,YD,hg,lm,O]
     ·rcases step53 p (798) with W|W
      ·linarith only[A,I,F,D,f,l,ie,C,J,E,P,R,n,V,Q,YH,YF,W]
      ·rcases h.vCases with o|⟨o,YK,YW,YV,YU,YQ⟩
       ·linarith only[A,I,f,l,C,lm,J,E,P,R,n,V,Q,s,YH,YF,O,o]
       ·linarith only[A,I,B,D,f,K,C,S,J,E,P,R,n,V,YF,o,YK,YQ]
    ·rcases h.ueM high with ⟨O,U⟩|O|⟨O,U,g,j⟩|⟨O,U,g,j⟩
     ·linarith only[A,Q,O]
     ·rcases h.vCases with W|⟨W,Yf,Ys,Yo,Yn,Ym⟩
      ·rcases ubS h.q.hp (by decide) (84) with o|o
       ·linarith only[A,B,D,YD,hg,lm,s,o]
       ·rcases step53 i (0) with YA|YA
        ·linarith only[A,I,B,f,l,C,lm,J,E,P,R,n,V,Q,YF,W,o,YA]
        ·linarith only[A,B,s,W,YA]
      ·linarith only[A,B,YC,S,YH,O,W]
     ·linarith only[A,I,D,f,l,ie,C,J,E,P,R,n,V,Q,s,U,g,j]
     ·rcases ubS h.q.hp (by decide) (85) with W|W
      ·linarith only[A,B,D,hg,lm,s,U,W]
      ·rcases h.vCases with o|⟨o,YK,YW,YV,YU,YQ⟩
       ·linarith only[A,I,B,f,l,C,high.w5,J,E,P,R,n,V,Q,s,j,W,o]
       ·linarith only[A,U,YK]
    ·linarith only[A,I,F,D,f,l,ie,C,lm,J,E,P,R,n,V,Q,s,YF]
    ·linarith only[A,I,F,D,f,l,ie,C,lm,J,E,P,R,n,V,Q,s,YF]
   ·have V:-1024≤yJ:=by clear * - jm E;omega
    obtain ⟨YG,x⟩:=ued (extra) E (by decide)
    rcases se J E with ⟨Q,s⟩|Q
    ·simp only at s
     rcases h.ubv high with ⟨O,U⟩|⟨O,U,g,j⟩|⟨O,U,g,j⟩|⟨O,U,g,j,YI⟩|⟨O,U,g,j,YI⟩
     ·linarith only[A,I,N,B,F,D,f,h.pay.floor,av,C,S,lm,J,E,x,s,V,U]
     ·linarith only[A,I,N,B,F,D,f,l,C,S,J,E,x,s,V,O,g,j]
     ·linarith only[A,I,N,B,f,l,ie,C,S,high.w5,lm,J,E,x,s,V,O,j]
     ·linarith only[A,I,N,F,D,f,l,ie,C,lm,J,E,x,s,V,O,U,j]
     ·linarith only[A,I,N,F,D,f,l,ie,C,lm,J,E,x,s,V,O,U,j]
    ·rcases h.ubv high with ⟨O,U⟩|⟨O,U,g,j⟩|⟨O,U,g,j⟩|⟨O,U,g,j,YI⟩|⟨O,U,g,j,YI⟩
     ·linarith only[A,I,N,B,F,D,f,h.pay.floor,av,C,S,lm,J,P,x,Q,V,U]
     ·linarith only[A,I,N,B,F,D,f,l,C,S,J,P,x,Q,V,O,g,j]
     ·linarith only[A,I,N,B,f,l,ie,C,S,high.w5,lm,J,P,x,Q,V,O,j]
     ·linarith only[A,I,N,F,D,f,l,ie,C,lm,J,P,x,Q,V,O,U,j]
     ·linarith only[A,I,N,F,D,f,l,ie,C,lm,J,P,x,Q,V,O,U,j]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,ubL,ubM] at y
   have y2:=restY (by omega)
   simp only[ubq,psiSpec] at y2
   have V:=jr (by omega)
   norm_num[urn,eSpec] at V
   rcases hb2 J with YB|⟨YB,YN⟩|YB
   ·linarith only[A,N,B,F,m,d,M,K,l,av,C,la,J,YE,y,y2,V,YB]
   ·linarith only[A,B,F,m,d,M,K,l,av,C,la,J,YE,y,y2,V,YB,YN]
   ·linarith only[A,N,B,F,D,f,h.pay.floor,l,av,C,S,lm,J,YE,y,y2,V,YB]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,ubL,ubM] at y
   have y2:=restY (by omega)
   simp only[ubq,psiSpec] at y2
   have V:=jr (by omega)
   norm_num[urn,eSpec] at V
   rcases hb3 J with YB|⟨YB,YN,Yx⟩|YB
   ·linarith only[A,N,B,F,m,d,M,K,l,av,cm,C,la,J,y,y2,V,YB]
   ·linarith only[A,B,m,M,K,l,av,cm,C,S,lm,la,J,y,y2,V,YB,YN]
   ·linarith only[A,N,B,F,D,f,h.pay.floor,l,av,cm,C,S,lm,J,y,y2,V,YB]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,ubL,ubM] at y
   have y2:=restY (by omega)
   simp only[ubq,psiSpec] at y2
   have V:=jr (by omega)
   norm_num[urn,eSpec] at V
   linarith only[A,N,B,YC,m,M,K,l,av,C,S,lm,la,J,YE,y,y2,V]
end ProximityPrize.SubmissionBinaryLower.ube.ubf
end
namespace ProximityPrize.SubmissionBinaryLower.uga.Frame
open Lean (RArray)
open FQ RationalRows ube.ubf
set_option maxRecDepth 25000
set_option maxHeartbeats 240000000
theorem LF6092 (z:Site74) (J:ℚ) (b:J+1024≤2*(2*(z.x18-z.x19)+(z.x15-2*z.x19))) (pay:∀ (d:Line53) (C E:ℤ),ule .e .psi 256 d C E → 0≤d.total 256 z.db (2*z.dt+z.du) (z.back+z.boost) z.dt z.x14 ((z.x18-z.x19)/2) z.x10 (z.x17+z.x15-z.x19) (z.x15-2*z.x19) (z.x4+z.x5) z.x5 z.x6 (z.x8-z.x27) z.joint z.cr z.xr z.sr+C*z.mix+E*J):F6092 z:=by
 have h:=pay ⟨26671914,24827299,-30931941,4904365,20128027,-25032252,-3928021,0,1687530,10,617761,6437179,-11072678,0,1070897,0,557562⟩ (64156) (346551) ⟨by decide,by decide,by decide,jet76eb297k13⟩
 dsimp only [F6092,holds,coords,R6092,qval,coord]
 norm_num [Line53.total,Line53.offset] at h
 linear_combination (4:ℚ)/2*h + (1386204:ℚ)/2*b
end ProximityPrize.SubmissionBinaryLower.uga.Frame

section
set_option maxHeartbeats 95000000
set_option maxRecDepth 7600
namespace ProximityPrize.SubmissionBinaryLower.ube.ubf
theorem jet76d357k0:JRulesB72 .d .psi 512 ⟨32739949,23294456,-31261003,5427302,18478084,-23905246,-3486397,0,4000000010,53967992,599157,7495812,-10949942,4000000002,1047692,4116,295205⟩ 681683 0:=by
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
  rcases cost with ⟨E,F,x,s⟩|⟨E,F⟩|⟨E,F⟩|⟨E,F⟩|⟨E,F⟩
  ·rcases uqn (mix) E (by decide) with ⟨YD,Q,YE,YA⟩|⟨YD,Q,YE,YA,YI⟩
   ·rcases h.ucJ with ⟨M,g⟩|⟨M,g⟩|⟨M,g,YC,YF⟩|⟨M,g,YC,YF⟩|⟨M,g,YC,YF⟩|⟨M,g,YC,YF⟩|⟨M,g,YC,YF⟩
    ·linarith only[A,B,V,J,K,P,un,ue,o,S,YG,E,F,x,s,YA,M]
    ·rcases h.noGPay with m|⟨m,j⟩|m
     ·rcases ubS h.q.hp (by decide) (0) with R|R
      ·rcases ubS (show (a-a%2)%2=0 by omega) (by decide) (0) with d|d
       ·linarith only[A,B,V,h.q.hs,J,K,P,re,un,n,o,S,E,F,x,s,YA]
       ·linarith only[A,B,V,J,K,P,O,re,un,n,ya,o,S,E,F,x,s,YA,d]
      ·linarith only[A,B,V,J,K,P,un,n,uv,l,S,kz,F,x,s,YA,R]
     ·linarith only[A,M,m]
     ·rcases h.neg hz with R|⟨R,YH⟩
      ·linarith only[A,B,C,N,J,K,P,un,n,o,S,E,F,x,s,YA,R]
      ·linarith only[A,B,D,V,C,J,K,P,un,n,o,E,F,x,s,YA,R]
    ·linarith only[A,B,U,V,J,K,P,n,l,S,E,F,x,s,YA,M,g,YC]
    ·linarith only[A,B,U,V,J,K,P,n,l,S,E,F,x,s,YA,M,g,YC]
    ·linarith only[A,B,U,V,J,K,P,n,l,S,E,F,x,s,YA,M,g,YC]
    ·linarith only[A,B,U,C,J,K,n,l,S,E,F,x,s,YA,M,g,YC,YF]
    ·linarith only[A,B,C,J,h.so,K,n,l,S,E,F,x,s,YA,M,g,YC,YF]
   ·linarith only[A,B,V,J,P,h.pay.pole.1,un,ue,o,S,YG,E,F,x,s,YA,YI]
  ·rcases uhz (mix) E (by decide) with ⟨YD,Q⟩|⟨YD,Q,YE⟩
   ·rcases h.cash67 with M|⟨M,g⟩
    ·rcases h.ucJ with ⟨m,j⟩|⟨m,j⟩|⟨m,j,YB,f⟩|⟨m,j,YB,f⟩|⟨m,j,YB,f⟩|⟨m,j,YB,f⟩|⟨m,j,YB,f⟩
     ·linarith only[A,M,m]
     ·linarith only[A,B,G,I,D,N,J,K,O,n,rb,l,o,E,F,Q,M,j]
     ·linarith only[A,B,G,I,D,C,W,N,J,K,O,n,S,E,F,Q,M,f]
     ·linarith only[A,B,G,I,U,C,J,K,O,un,n,l,o,S,E,F,Q,f]
     ·rcases h.zero67 with R|R|R|⟨R,YH⟩|R|R|R
      ·linarith only[A,M,R]
      ·linarith only[A,j,R]
      ·linarith only[A,B,G,I,D,C,W,N,J,K,n,S,E,F,Q,M,f,R]
      ·linarith only[A,B,G,I,D,C,N,J,K,n,l,S,E,F,Q,M,f,R]
      ·linarith only[A,B,G,I,D,C,N,J,K,n,l,S,E,F,Q,M,YB,f]
      ·linarith only[A,B,G,I,D,C,N,J,K,n,l,S,E,F,Q,M,f,R]
      ·linarith only[A,B,G,I,D,C,N,J,K,n,l,S,E,F,Q,M,f,R]
     ·rcases h.noGPay with R|⟨R,YH⟩|R
      ·linarith only[A,D,C,W,h.b0,h.so,az,hz.hw,E,R]
      ·linarith only[A,M,R]
      ·rcases h.zero67 with d|d|d|⟨d,YJ⟩|d|d|d
       ·linarith only[A,M,d]
       ·linarith only[A,j,d]
       ·linarith only[A,B,G,I,D,C,N,J,K,O,n,l,S,E,F,Q,M,d]
       ·linarith only[A,B,G,I,D,W,N,J,K,O,un,n,o,S,E,F,Q,d]
       ·linarith only[A,B,G,I,D,C,W,N,J,K,n,S,E,F,Q,M,f,d]
       ·linarith only[A,B,G,I,D,C,N,J,K,O,n,l,S,E,F,Q,M,d]
       ·linarith only[A,B,G,I,D,C,N,J,K,O,n,l,S,E,F,Q,M,d]
     ·rcases h.zero67 with R|R|R|⟨R,YH⟩|R|R|R
      ·linarith only[A,M,R]
      ·linarith only[A,j,R]
      ·linarith only[A,B,G,I,D,C,J,K,O,un,n,l,o,S,E,F,Q,R]
      ·linarith only[A,B,G,I,D,W,N,J,K,O,un,n,o,S,E,F,Q,R]
      ·linarith only[A,B,G,I,D,C,W,N,J,K,n,S,E,F,Q,M,f,R]
      ·linarith only[A,B,G,I,D,C,N,J,K,O,n,l,S,E,F,Q,M,R]
      ·linarith only[A,B,G,I,D,C,N,J,K,O,n,l,S,E,F,Q,M,R]
    ·linarith only[A,B,G,I,D,V,C,J,K,av,ue,yn,ya,S,E,F,Q,M,g]
   ·linarith only[A,B,G,I,D,C,J,um,n,rb,l,o,S,E,F,Q,YE]
  ·obtain ⟨YD,Q⟩:=ugc (mix) E (by decide)
   rcases h.noGPay with M|⟨M,g⟩|M
   ·linarith only[A,D,C,W,h.b0,h.so,az,hz.hw,E,M]
   ·linarith only[A,B,G,I,D,C,W,N,J,K,h.pay.floor,av,o,S,E,F,Q,g]
   ·rcases h.ucJ with ⟨m,j⟩|⟨m,j⟩|⟨m,j,YB,f⟩|⟨m,j,YB,f⟩|⟨m,j,YB,f⟩|⟨m,j,YB,f⟩|⟨m,j,YB,f⟩
    ·linarith only[A,B,G,I,D,C,W,N,J,K,av,o,S,E,F,Q,M,j]
    ·linarith only[A,B,G,I,U,V,J,K,O,un,n,l,o,E,F,Q,M,j]
    ·linarith only[A,B,G,I,D,C,W,N,J,K,O,n,S,E,F,Q,m,f]
    ·linarith only[A,B,G,I,U,C,J,K,O,un,n,l,o,S,E,F,Q,f]
    ·linarith only[A,B,G,I,D,C,N,J,K,n,l,S,E,F,Q,m,YB,f]
    ·linarith only[A,B,G,I,U,V,J,K,O,un,n,l,o,E,F,Q,M,f]
    ·linarith only[A,B,G,I,U,V,J,K,O,un,n,l,o,E,F,Q,M,f]
  ·obtain ⟨YD,Q⟩:=ugT (mix) E (by decide)
   linarith only[A,B,G,I,D,C,J,K,um,n,rb,l,o,S,E,F,Q]
  ·rcases uqo (mix) E (by decide) with ⟨YD,Q,YE⟩|⟨YD,Q,YE⟩|⟨YD,Q⟩
   ·linarith only[A,B,G,U,V,J,K,P,n,uk,l,kz,YG,E,F,Q,YE]
   ·linarith only[A,B,G,I,U,V,J,P,n,uk,l,kz,YG,E,F,Q,YE]
   ·linarith only[A,B,G,I,U,V,J,K,P,n,uk,l,kz,YG,F,YD,Q]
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
  rcases cost with ⟨C,I⟩|⟨C,I⟩|⟨C,I,S⟩|⟨C,I,S⟩|⟨C,I⟩
  ·rcases ulh (ucN mix hp) C (by decide) with ⟨R,N⟩|⟨R,N,Q⟩
   ·rcases hf with K|K
    ·linarith only[A,M,J,F,h.q.hv.2,P,O,B,h.pay.floor,o,f,l,V,U,W,lf,I,N,K]
    ·linarith only[A,M,J,D,F,P,j,O,E,B,o,f,s,x,V,U,C,I,N,K]
   ·rcases hf with K|K
    ·linarith only[A,M,J,D,F,P,j,O,E,n,d,V,U,W,I,R,Q,K]
    ·linarith only[A,M,J,D,F,P,j,O,E,B,o,f,s,x,V,U,C,I,Q,K]
  ·obtain ⟨R,N,Q⟩:=uet (ucN mix hp) C (by decide)
   rcases hf with K|K
   ·linarith only[A,M,J,D,F,P,j,O,E,g,n,V,U,W,C,I,Q,K]
   ·rcases h.far1 U more C with m|m
    ·linarith only[A,M,D,F,P,j,O,E,B,o,f,s,x,V,U,C,I,Q,K,m]
    ·linarith only[A,M,J,D,F,P,j,O,E,B,o,f,s,x,V,C,I,Q,K,m]
  ·rcases umh (ucN mix hp) C (by decide) with ⟨R,N,Q⟩|⟨R,N⟩
   ·rcases h.cash67 with K|⟨K,YA⟩
    ·linarith only[A,J,D,F,P,j,O,E,n,V,U,W,gr,C,S,N,Q,K]
    ·linarith only[A,J,D,F,P,j,O,E,d,V,U,W,gr,C,S,N,Q,K]
   ·linarith only[A,M,J,D,F,P,O,B,h.pay.floor,n,f,V,U,W,hw,gr,S,R,N]
  ·obtain ⟨R,N⟩:=uqh (ucN mix hp) C (by decide)
   linarith only[A,M,J,D,F,P,O,B,h.pay.floor,n,f,V,U,W,hw,gr,C,S,N]
  ·obtain ⟨R,N⟩:=uqi (ucN mix hp) C (by decide)
   linarith only[A,M,J,D,F,P,O,B,h.pay.floor,n,f,V,U,W,hw,gr,C,I,N]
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
  have rv:2*v≤r:=by have :=h.q.hv;have :=h.q.hr;by_cases t:v=1<;>[have :=hv t;skip]<;>omega
  obtain ⟨M,nu,lmu,xmu,nuq,rest,eqn⟩:=cost
  obtain ⟨R,nu2,lmu2,xmu2,nuq2,rest2,eqn2⟩:=mix
  obtain ⟨U67,nu,lmu,xmu,nuq,um67,ur67⟩:=uq7 nu lmu xmu nuq nu2 lmu2 xmu2 nuq2
  rcases h.step Q with J|J
  ·specialize eqn J
   simp only[Mode53.spec,ubL,ubM] at eqn
   specialize eqn2 J
   simp only[ubq,psiSpec] at eqn2
   rcases uz3 eqn eqn2 um67 ur67 (by decide) with ⟨⟨wx0,wx1⟩,⟨wx2,wx3⟩⟩|⟨⟨wx0,wx1,wx2,wx3⟩,⟨wx4,wx5,wx6,wx7⟩⟩|⟨⟨wx0,wx1,wx2,wx3⟩,⟨wx4,wx5,wx6,wx7⟩⟩|⟨⟨wx0,wx1,wx2⟩,⟨wx3,wx4,wx5⟩⟩
   ·rcases nu with F|F
    ·linarith only[A,I,D,E,O,N,K,B,C,j,V,W,Q,P,hs,hL,hX,wx0,wx1,wx3,F]
    ·linarith only[A,I,D,E,O,N,K,B,n,f,Q,P,hs,hL,hX,wx0,wx1,wx3,F]
   ·rcases nu with F|F
    ·linarith only[A,I,D,E,O,N,K,B,C,j,V,W,Q,P,hs,wx0,wx1,wx2,wx3,wx7,F]
    ·linarith only[A,I,D,E,O,N,K,B,n,f,Q,P,hs,wx0,wx1,wx2,wx3,wx7,F]
   ·rcases nu with F|F
    ·linarith only[A,I,D,E,O,N,K,B,C,j,V,W,Q,P,hs,wx0,wx1,wx2,wx3,wx7,F]
    ·rcases step53 k (85) with S|S
     ·linarith only[A,I,h.q.hv.1,h.b0,N,K,B,n,f,Q,P,hk,wx0,wx1,wx2,wx3,wx7,F,S]
     ·linarith only[A,I,E,O,K,B,f,s,Q,P,hk,hs,wx0,wx1,wx2,wx3,wx7,F,S]
   ·rcases nu with F|F
    ·linarith only[A,I,D,E,h.q.hr,O,N,K,B,C,m,V,W,P,hs,lmu,xmu,J,wx2,wx5,F]
    ·linarith only[A,I,D,E,h.q.hr,O,N,K,B,C,m,P,hs,J,wx0,wx1,wx2,wx5]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,ubL,ubM] at y
   have y2:=rest2 (by omega)
   simp only[ubq,psiSpec] at y2
   have y71:-1536+3*U67≤yT:=by linarith only[y,um67]
   have w71:-1024+2*U67≤yW:=by linarith only[y2,ur67]
   rcases nu with U|U
   ·linarith only[A,D,E,O,N,K,B,C,j,V,W,o,P,hs,hL,hX,lmu,J,y71,w71,U]
   ·linarith only[A,D,E,O,N,K,B,C,f,m,o,hs,rv,lmu,xmu,J,y71,w71,U]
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
  have hw:r+1≤w:=high.hw
  obtain ⟨lm,la,lb⟩:=h.peak high
  obtain ⟨rest,hb2,hb3,one,se⟩:=cost
  rcases h.bucket hg with J|⟨J,YG⟩|⟨J,YG⟩|⟨J,YG⟩
  ·specialize one J
   simp only[Main,Mode53.spec,ubL,ubM] at one
   have extra:=mainY J
   simp only[Main,ubq,psiSpec] at extra
   rcases one with ⟨D,K,R,YF⟩|⟨D,K,R⟩|⟨D,K,R⟩|⟨D,K⟩|⟨D,K,R,YF⟩|⟨D,K,R⟩|⟨D,K,R,_⟩|⟨D,K⟩
   ·obtain ⟨YD,s,W,YK⟩:=compatibleMain67x0 (extra) D (by decide)
    linarith only[A,F,h.q.hv.2,h.q.ha,YE,x,hg,hw,B,D]
   ·obtain ⟨YD,s,W⟩:=compatibleMain67x1 (extra) D (by decide)
    linarith only[A,F,h.q.hv.2,h.q.ha,YE,x,hg,hw,B,D]
   ·obtain ⟨YD,s,W⟩:=uqj (extra) D (by decide)
    linarith only[A,C,I,F,YE,x,N,P,j,av,yn,ya,hg,n,hw,B,D,K,R,W]
   ·have ineq:=ex rfl rfl J D
    obtain ⟨YD,s⟩:=uqk (extra) D (by decide)
    rcases ubS h.q.hp (by decide) (230) with U|U
    ·linarith only[A,C,Q,I,F,YE,x,N,P,j,av,yn,ya,hg,n,B,D,K,ineq,U]
    ·linarith only[A,C,Q,I,E,O,S,x,N,P,l,av,n,B,J,D,K,ineq,U]
   ·obtain ⟨YD,s,W,YK⟩:=uql (extra) D (by decide)
    rcases h.cash67 with U|⟨U,f⟩
    ·linarith only[A,C,E,O,S,x,N,P,l,yn,ya,hg,n,B,D,K,R,YF,YK,U]
    ·rcases ubS h.q.hp (by decide) (204) with M|M
     ·linarith only[A,C,F,YE,x,N,P,av,yn,ya,hg,n,B,D,K,R,YF,YK,U,M]
     ·linarith only[A,C,E,O,S,x,N,P,av,n,B,J,D,K,R,YF,YK,U,M]
   ·obtain ⟨YD,s,W⟩:=uqm (extra) D (by decide)
    rcases ubS h.q.hp (by decide) (179) with U|U
    ·rcases step53 e (0) with M|M
     ·linarith only[A,F,h.q.ha,YE,x,hg,n,B,D,U,M]
     ·linarith only[A,C,Q,O,YE,N,P,j,l,av,hg,B,la,D,K,R,W,U,M]
    ·rcases ubS (show (a-a%2)%2=0 by omega) (by decide) (1) with M|M
     ·rcases ubS (show (a-a%2)%2=0 by omega) (by decide) (0) with o|o
      ·linarith only[A,C,Q,E,O,S,N,P,l,av,ay,n,B,J,D,K,R,W,U,o]
      ·rcases step53 k (333) with g|g
       ·linarith only[A,F,YE,x,ay,n,B,J,D,U,M,g]
       ·linarith only[A,C,Q,E,O,S,N,P,l,av,n,B,J,D,K,R,W,U,g]
     ·rcases h.cash67 with o|⟨o,YH⟩
      ·linarith only[A,C,Q,E,O,S,x,N,P,l,ya,hg,n,B,D,K,R,W,M,o]
      ·rcases ubS h.q.hp (by decide) (180) with g|g
       ·linarith only[A,C,Q,F,YE,x,N,P,um,ya,hg,n,B,D,K,R,W,M,o,g]
       ·linarith only[A,C,Q,E,O,F,YE,x,N,um,B,J,D,K,R,W,o,YH,g]
   ·obtain ⟨YD,s,W,_⟩:=uiO (extra) D (by decide)
    rcases h.ubv high with ⟨U,f⟩|⟨U,f,YI,YA⟩|⟨U,f,YI,YA⟩|⟨U,f,YI,YA,YO⟩|⟨U,f,YI,YA,YO⟩
    ·rcases ubS h.q.hp (by decide) (171) with M|M
     ·linarith only[A,C,I,E,F,S,N,h.pay.floor,av,n,B,V,lm,J,D,K,R,W,f]
     ·linarith only[A,C,I,E,O,S,N,h.pay.floor,uv,n,B,YB,J,D,K,R,W,f,M]
    ·rcases ubS h.q.hp (by decide) (170) with M|M
     ·linarith only[A,C,I,F,S,N,l,yn,ya,hg,n,B,D,K,R,W,U,YI,YA,M]
     ·rcases ubS (show (a-a%2)%2=0 by omega) (by decide) (0) with o|o
      ·rcases step53 p (1679) with g|g
       ·linarith only[A,C,I,F,S,N,l,ay,n,B,J,D,K,R,W,U,YA,M,o,g]
       ·linarith only[A,C,I,E,O,S,N,l,ay,n,B,J,D,K,R,W,U,M,o,g]
      ·linarith only[A,C,I,O,S,N,l,ya,n,B,J,D,K,R,W,U,f,YI,YA,o]
    ·rcases ubS h.q.hp (by decide) (170) with M|M
     ·linarith only[A,h.q.he.2,h.q.ha,hg,B,V,lm,f,M]
     ·rcases h.ueM high with ⟨o,YH⟩|o|⟨o,YH,YN,YJ⟩|⟨o,YH,YN,YJ⟩
      ·linarith only[A,U,o]
      ·linarith only[A,O,B,V,J,f,YI,M,o]
      ·linarith only[A,C,I,O,S,N,l,n,B,J,D,K,R,W,U,f,YH,YN,YJ]
      ·rcases ubS (show (a-a%2)%2=0 by omega) (by decide) (0) with g|g
       ·linarith only[A,ay,YH,g]
       ·rcases ubS h.q.hp (by decide) (171) with YL|YL
        ·linarith only[A,C,I,O,S,N,l,B,V,lm,J,D,K,R,W,U,f,YJ,YL]
        ·linarith only[A,C,I,O,S,N,l,n,B,YB,J,D,K,R,W,U,f,YJ,YL]
    ·rcases ubS h.q.hp (by decide) (171) with M|M
     ·linarith only[A,C,I,F,S,N,l,n,B,lm,J,D,K,R,W,U,f,YA,M]
     ·linarith only[A,C,I,E,O,S,N,l,n,B,YB,J,D,K,R,W,U,YA,M]
    ·rcases ubS h.q.hp (by decide) (171) with M|M
     ·linarith only[A,C,I,F,S,N,l,n,B,lm,J,D,K,R,W,U,f,YA,M]
     ·linarith only[A,C,I,E,O,S,N,l,n,B,YB,J,D,K,R,W,U,YA,M]
   ·obtain ⟨YD,s⟩:=ued (extra) D (by decide)
    rcases se J D with ⟨U,f⟩|U
    ·simp only at f
     rcases h.ubv high with ⟨M,m⟩|⟨M,m,YC,d⟩|⟨M,m,YC,d⟩|⟨M,m,YC,d,YM⟩|⟨M,m,YC,d,YM⟩
     ·linarith only[A,C,Q,I,E,F,S,N,h.pay.floor,av,n,B,V,lm,J,D,s,f,m]
     ·linarith only[A,C,Q,I,E,F,S,N,l,n,B,V,J,D,s,f,M,m,d]
     ·linarith only[A,C,Q,I,O,S,N,l,n,V,YB,lm,J,D,s,f,M,m,d]
     ·linarith only[A,C,Q,I,E,F,S,N,l,n,B,lm,J,D,s,f,M,m,d]
     ·linarith only[A,C,Q,I,E,F,S,N,l,n,B,lm,J,D,s,f,M,m,d]
    ·rcases h.ubv high with ⟨M,m⟩|⟨M,m,YC,d⟩|⟨M,m,YC,d⟩|⟨M,m,YC,d,YM⟩|⟨M,m,YC,d,YM⟩
     ·linarith only[A,C,Q,I,E,F,S,N,h.pay.floor,av,n,B,V,lm,J,K,s,U,m]
     ·linarith only[A,C,Q,I,E,F,S,N,l,n,B,V,J,K,s,U,M,m,d]
     ·linarith only[A,C,Q,I,O,S,N,l,n,V,YB,lm,J,K,s,U,M,m,d]
     ·linarith only[A,C,Q,I,E,F,S,N,l,n,B,lm,J,K,s,U,M,m,d]
     ·linarith only[A,C,Q,I,E,F,S,N,l,n,B,lm,J,K,s,U,M,m,d]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,ubL,ubM] at y
   have y2:=restY (by omega)
   simp only[ubq,psiSpec] at y2
   linarith only[A,Q,I,E,O,S,x,N,P,j,un,av,n,V,lm,J,YG,y,y2]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,ubL,ubM] at y
   have y2:=restY (by omega)
   simp only[ubq,psiSpec] at y2
   linarith only[A,Q,I,E,O,S,x,N,P,j,un,av,cm,n,V,lm,J,y,y2]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,ubL,ubM] at y
   have y2:=restY (by omega)
   simp only[ubq,psiSpec] at y2
   linarith only[A,Q,I,E,O,S,x,N,P,j,un,av,n,V,lm,J,YG,y,y2]
end ProximityPrize.SubmissionBinaryLower.ube.ubf
end
namespace ProximityPrize.SubmissionBinaryLower.uga.Frame
open Lean (RArray)
open FQ RationalRows ube.ubf
set_option maxRecDepth 25000
set_option maxHeartbeats 240000000
theorem LF6114 (z:Site74) (J:ℚ) (b:J+1024≤(2*(z.x18-z.x19)+(z.x15-2*z.x19))) (pay:∀ (d:Line53) (C E:ℤ),ule .d .psi 512 d C E → 0≤d.total 512 z.db (2*z.dt+z.du) (z.back+z.boost) z.dt z.x14 ((z.x18-z.x19)/2) z.x10 (z.x17+z.x15-z.x19) (z.x15-2*z.x19) (z.x4+z.x5) z.x5 z.x6 (z.x8-z.x27) z.joint z.cr z.xr z.sr+C*z.mix+E*J):F6114 z:=by
 have h:=pay ⟨32739949,23294456,-31261003,5427302,18478084,-23905246,-3486397,0,4000000010,53967992,599157,7495812,-10949942,4000000002,1047692,4116,295205⟩ (681683) (0) ⟨by decide,by decide,by decide,jet76d357k0⟩
 dsimp only [F6114,holds,coords,R6114,qval,coord]
 norm_num [Line53.total,Line53.offset] at h
 linear_combination (4:ℚ)/2*h + (0:ℚ)/2*b
end ProximityPrize.SubmissionBinaryLower.uga.Frame

section
set_option maxHeartbeats 95000000
set_option maxRecDepth 7600
namespace ProximityPrize.SubmissionBinaryLower.ube.ubf
theorem cast76xa722k0:Rules53 .f 256 ⟨78873383,59375500,-249999980,57016313,67983802,-124999975,-21856617,0,34471556,225836872,0,23395954,-49549032,4000000002,3434211,0,1193743⟩:=by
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
  rcases cost with ⟨C,B,YA,N⟩|⟨C,B⟩|⟨tn71,B⟩
  ·rcases h.vCases with P|⟨P,x,YI,YH,YG,YF⟩
   ·rcases h.ucJ with ⟨O,J⟩|⟨O,J⟩|⟨O,J,R,W⟩|⟨O,J,R,W⟩|⟨O,J,R,W⟩|⟨O,J,R,W⟩|⟨O,J,R,W⟩
    ·linarith only[A,K,I,l,D,V,j,S,Q,C,B,N,O]
    ·rcases ubS h.q.hp (by decide) (0) with n|n
     ·rcases ubS (show (a-a%2)%2=0 by omega) (by decide) (0) with o|o
      ·rcases step53 i (0) with m|m
       ·linarith only[A,U,I,D,re,V,f,Q,C,B,N,P,m]
       ·rcases step53 b (0) with s|s
        ·linarith only[A,F,U,D,E,j,S,hz.hw,C,B,N,m,s]
        ·linarith only[A,K,U,l,D,E,j,S,C,B,N,m,s]
      ·rcases step53 i (0) with m|m
       ·linarith only[A,I,D,h.limit,re,V,f,ya,Q,C,B,N,P,o,m]
       ·linarith only[A,F,U,l,D,E,j,S,hz.hw,C,B,N,m]
     ·linarith only[A,G,h.q.hi,h.b0,l,D,V,f,C,B,N,P,n]
    ·linarith only[A,G,I,D,V,f,j,Q,C,B,N,P,J,R]
    ·linarith only[A,G,I,D,V,f,j,Q,C,B,N,P,J,R]
    ·linarith only[A,G,I,D,V,f,j,Q,C,B,N,P,J,R]
    ·linarith only[A,G,I,D,V,f,j,Q,C,B,N,P,J,R]
    ·linarith only[A,G,I,D,V,f,j,Q,C,B,N,P,J,R]
   ·linarith only[A,h.q.hi,I,D,E,V,j,S,kz,C,B,N,P]
  ·rcases h.noGPay with P|⟨P,x⟩|P
   ·linarith only[h.q.he.1,K,F,h.b0,l,az,hz.hw,C,P]
   ·linarith only[A,M,F,U,I,D,V,j,S,Q,C,B,P]
   ·rcases h.ucJ with ⟨O,J⟩|⟨O,J⟩|⟨O,J,R,W⟩|⟨O,J,R,W⟩|⟨O,J,R,W⟩|⟨O,J,R,W⟩|⟨O,J,R,W⟩
    ·linarith only[A,M,F,U,I,D,V,j,S,Q,C,B,O]
    ·rcases h.vCases with n|⟨n,g,YE,YD,YC,YB⟩
     ·rcases ubS (show (a-a%2)%2=0 by omega) (by decide) (316) with o|o
      ·linarith only[A,M,G,I,D,h.limit,V,f,ue,j,C,B,J,n]
      ·linarith only[A,M,G,I,D,h.limit,V,f,ya,j,C,B,J,n,o]
     ·linarith only[A,M,h.q.he.1,h.q.hi,I,D,E,V,S,C,B,J,n,g]
    ·linarith only[A,M,K,F,U,I,D,V,f,S,Q,C,B]
    ·linarith only[A,M,K,F,U,I,D,V,f,S,Q,C,B]
    ·linarith only[A,M,K,F,U,I,D,V,f,S,Q,C,B]
    ·linarith only[A,M,K,F,I,D,V,f,S,Q,hz.hw,C,B]
    ·linarith only[A,M,K,F,I,D,V,f,S,Q,hz.hw,C,B]
  ·have tf:4*(k-r+w)≤ -256:=by omega
   rcases h.neg hz with P|⟨P,x⟩
   ·rcases ubS h.q.hp (by decide) (31) with O|O
    ·linarith only[K,j,d,tf,O]
    ·linarith only[A,M,G,h.b0,l,D,E,f,uk,j,B,P,O]
   ·linarith only[A,M,G,h.q.hi,I,D,E,f,j,B,tf,P,x]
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
  rcases cost with ⟨C,B⟩|⟨C,B⟩
  ·rcases hf with M|M
   ·rcases more (by omega) with D|D
    ·linarith only[F,h.q.he.1,E,h.b0,h.so,h.cz,A,O,P,K,I,J,B,M,D]
    ·linarith only[F,E,h.q.hv.2,h.b0,h.so,h.cz,A,N,K,I,J,C,B,D]
   ·rcases more (by omega) with D|D
    ·linarith only[F,h.q.he.1,E,h.b0,h.so,h.cz,A,O,P,K,I,J,C,B,D]
    ·linarith only[F,E,h.q.hv.2,h.b0,h.so,h.cz,A,N,K,I,J,C,B,D]
  ·linarith only[F,E,h.b0,h.so,h.cz,A,N,K,I,J,gr,her,C,B]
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
  have rv:2*v≤r:=by have :=h.q.hv;have :=h.q.hr;by_cases t:v=1<;>[have :=hv t;skip]<;>omega
  obtain ⟨M,nu,lmu,xmu,nuq,rest,eqn⟩:=cost
  rcases h.step S with I|I
  ·specialize eqn I
   simp only[Mode53.spec,ubL,ubM] at eqn
   rcases eqn with ⟨D,J⟩|⟨D,J,R,P⟩|⟨D,J,R,P⟩|⟨D,J,R⟩
   ·rcases nu with C|C
    ·linarith only[F,E,B,O,K,N,A,V,U,S,Q,hs,hL,D,J,C]
    ·linarith only[F,B,m,O,K,N,A,W,S,Q,hk,hL,D,J,C]
   ·rcases nu with C|C
    ·linarith only[F,E,B,O,K,N,A,V,U,S,Q,hs,D,J,P,C]
    ·linarith only[F,B,m,O,K,N,A,W,S,Q,hk,D,J,P,C]
   ·rcases nu with C|C
    ·linarith only[F,E,B,O,K,N,A,V,U,S,Q,hs,D,J,P,C]
    ·linarith only[F,B,m,O,K,N,A,W,S,Q,hk,D,J,P,C]
   ·rcases nu with C|C
    ·linarith only[F,E,B,O,K,N,A,U,f,Q,hk,rv,lmu,I,R,C]
    ·linarith only[F,E,B,O,K,N,A,f,Q,hk,rv,I,D,R]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,ubL,ubM] at y
   rcases nu with D|D
   ·linarith only[E,B,O,K,N,A,V,U,j,Q,hs,rv,lmu,I,y,D]
   ·linarith only[E,B,O,K,N,A,f,j,Q,hk,rv,lmu,I,y,D]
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
  have hw:r+1≤w:=high.hw
  obtain ⟨lm,la,lb⟩:=h.peak high
  obtain ⟨rest,hb2,hb3,one,se⟩:=cost
  rcases h.bucket g with F|⟨F,o⟩|⟨F,o⟩|⟨F,o⟩
  ·specialize one F
   simp only[Main,Mode53.spec,ubL,ubM] at one
   rcases one with ⟨B,M,I,YB⟩|⟨B,M,I⟩|⟨B,M,I⟩|⟨B,M⟩|⟨B,M,I,YB⟩|⟨B,M,I⟩|⟨B,M,I,_⟩|⟨B,M⟩
   ·linarith only[K,j,h.q.ha,S,V,g,hw,A,B]
   ·linarith only[K,j,h.q.ha,S,V,g,hw,A,B]
   ·linarith only[E,K,S,V,N,C,n,av,g,f,hw,A,B,M,I]
   ·linarith only[E,O,D,J,S,V,N,C,n,av,g,f,A,B,M]
   ·linarith only[E,D,J,S,V,N,C,n,av,g,f,A,B,M,YB]
   ·rcases ubS h.q.hp (by decide) (89) with R|R
    ·rcases step53 i (0) with Q|Q
     ·linarith only[h.q.he.2,K,h.q.ha,S,g,A,la,B,R,Q]
     ·rcases ubS h.q.hp (by decide) (88) with P|P
      ·linarith only[h.q.he.2,K,j,h.q.ha,S,V,g,A,B,P]
      ·rcases step53 b (0) with x|x
       ·rcases step53 k (165) with YC|YC
        ·linarith only[K,j,S,V,f,B,P,YC]
        ·linarith only[E,O,j,N,C,av,f,A,F,B,I,Q,P,x,YC]
       ·linarith only[E,O,K,N,n,s,g,f,A,la,B,I,Q,P,x]
    ·rcases h.ueM high with ⟨Q,W⟩|Q|⟨Q,W,d,l⟩|⟨Q,W,d,l⟩
     ·linarith only[E,O,D,J,S,V,N,av,f,A,F,B,I,R,Q]
     ·linarith only[E,O,D,J,m,N,C,s,f,A,F,B,I,R,Q]
     ·rcases ubS h.q.hp (by decide) (90) with P|P
      ·linarith only[E,O,K,S,V,N,n,s,g,f,A,B,I,W,P]
      ·rcases ubS (show (a-a%2)%2=0 by omega) (by decide) (1) with x|x
       ·linarith only[E,O,D,J,m,N,n,s,ay,f,A,F,B,I,P,x]
       ·linarith only[E,O,D,J,S,V,N,n,s,f,F,B,I,P]
     ·linarith only[E,O,h.q.he.2,J,K,S,V,N,n,s,g,A,B,I,d]
   ·rcases h.vCases with R|⟨R,YA,YH,YG,YF,YE⟩
    ·rcases h.ubv high with ⟨Q,W⟩|⟨Q,W,d,l⟩|⟨Q,W,d,l⟩|⟨Q,W,d,l,YD⟩|⟨Q,W,d,l,YD⟩
     ·linarith only[E,D,m,N,av,f,A,U,lm,F,B,M,I,R,Q]
     ·rcases ubS h.q.hp (by decide) (85) with P|P
      ·linarith only[E,K,m,N,n,s,yn,ya,f,U,lm,F,B,M,I,P]
      ·linarith only[E,D,J,m,N,n,s,A,F,B,M,I,R,W,P]
     ·linarith only[E,J,m,N,n,s,yn,ya,A,lm,F,B,M,I,R,W]
     ·rcases ubS h.q.hp (by decide) (85) with P|P
      ·linarith only[K,j,g,f,A,lm,W,P]
      ·linarith only[E,D,m,N,n,s,f,A,lm,F,B,M,I,R,P]
     ·linarith only[E,D,m,N,n,s,f,A,lm,F,B,M,I,R,W]
    ·linarith only[E,J,m,N,C,f,A,U,F,B,M,I,R,YA,YE]
   ·rcases se F B with ⟨R,YA⟩|R
    ·simp only at YA
     linarith only[E,O,D,J,m,N,C,s,f,A,U,lm,F,B,YA]
    ·linarith only[E,O,D,J,m,N,C,s,f,A,U,lm,F,M,R]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,ubL,ubM] at y
   linarith only[O,D,J,S,V,N,C,n,av,f,A,U,F,o,y]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,ubL,ubM] at y
   linarith only[O,D,J,S,V,N,C,n,av,cm,f,A,U,F,y]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,ubL,ubM] at y
   linarith only[O,D,J,S,V,N,C,n,av,f,A,U,F,o,y]
end ProximityPrize.SubmissionBinaryLower.ube.ubf
end
namespace ProximityPrize.SubmissionBinaryLower.uga.Frame
open Lean (RArray)
open FQ RationalRows ube.ubf
set_option maxRecDepth 25000
set_option maxHeartbeats 240000000
theorem LF6127 (z:Site74) (pay:∀ (d:Line53),ub6 .f 256 d → 0≤T0 256 z d):F6127 z:=by
 have h:=pay ⟨78873383,59375500,-249999980,57016313,67983802,-124999975,-21856617,0,34471556,225836872,0,23395954,-49549032,4000000002,3434211,0,1193743⟩ ⟨by decide,by decide,by decide,cast76xa722k0⟩
 dsimp only [F6127,holds,coords,R6127,qval,coord]
 norm_num [Line53.total,Line53.offset] at h
 linear_combination (2:ℚ)/1*h
end ProximityPrize.SubmissionBinaryLower.uga.Frame

section
set_option maxHeartbeats 95000000
set_option maxRecDepth 7600
namespace ProximityPrize.SubmissionBinaryLower.ube.ubf
theorem cast76xb85k9:Rules53 .f 128 ⟨17223539,17223539,-18664493,2416580,14354775,-16771215,182479,0,6503999,18664523,516168,2803615,-10432959,0,732120,0,250152⟩:=by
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
  rcases cost with ⟨E,C,YK,j⟩|⟨E,C⟩|⟨tn71,C⟩
  ·rcases h.vCases with U|⟨U,d,YO,YN,YH,YJ⟩
   ·rcases h.ucJ with ⟨D,R⟩|⟨D,R⟩|⟨D,R,W,V⟩|⟨D,R,W,V⟩|⟨D,R,W,V⟩|⟨D,R,W,V⟩|⟨D,R,W,V⟩
    ·rcases ubS h.modT (by decide) (0) with I|I
     ·linarith only[A,O,J,S,P,uk,o,E,C,j,D,I]
     ·linarith only[A,J,h.q.hs,P,re,o,f,E,C,j,U,I]
    ·rcases ubS h.q.hp (by decide) (0) with I|I
     ·rcases step53 i (0) with G|G
      ·linarith only[A,M,YE,h.bi,P,re,m,f,E,C,j,U,D]
      ·linarith only[A,S,M,P,N,g,o,hz.hw,E,C,j,G]
     ·linarith only[A,O,J,YE,h.so,P,m,E,C,j,U,D,I]
    ·linarith only[A,O,J,P,m,f,E,C,j,U,D,R,W]
    ·linarith only[A,O,J,P,m,f,E,C,j,U,D,R,W]
    ·linarith only[A,O,J,P,m,f,E,C,j,U,D,R,W]
    ·linarith only[A,O,m,g,f,E,C,j,U,D,R,W,V]
    ·linarith only[A,O,S,m,g,f,E,C,j,D,R,W,V]
   ·rcases step53 k (3) with D|D
    ·rcases h.neg hz with I|⟨I,s⟩
     ·linarith only[A,J,P,N,un,g,o,kz,C,j,U,I]
     ·linarith only[A,K,J,P,N,un,o,E,C,j,U,I]
    ·rcases h.noGPay with I|⟨I,s⟩|I
     ·rcases h.ucJ with ⟨G,x⟩|⟨G,x⟩|⟨G,x,l,YB⟩|⟨G,x,l,YB⟩|⟨G,x,l,YB⟩|⟨G,x,l,YB⟩|⟨G,x,l,YB⟩
      ·linarith only[YH,G]
      ·linarith only[K,F,U,d,D,I,x]
      ·linarith only[K,F,E,U,d,D,I,l]
      ·linarith only[K,F,E,U,d,D,I,l]
      ·linarith only[K,F,E,U,d,D,I,l]
      ·linarith only[K,F,E,U,d,D,I,l]
      ·linarith only[K,F,E,U,d,D,I,l]
     ·linarith only[YH,I]
     ·linarith only[A,J,N,g,o,E,C,j,U,d,YJ,D,I]
  ·rcases h.noGPay with U|⟨U,d⟩|U
   ·linarith only[K,S,F,YE,h.so,az,hz.hw,E,U]
   ·rcases h.cash67 with D|⟨D,R⟩
    ·linarith only[U,D]
    ·linarith only[A,B,K,J,S,M,av,ur,f,E,C,U,R]
   ·rcases h.ucJ with ⟨D,R⟩|⟨D,R⟩|⟨D,R,W,V⟩|⟨D,R,W,V⟩|⟨D,R,W,V⟩|⟨D,R,W,V⟩|⟨D,R,W,V⟩
    ·linarith only[A,B,K,S,F,M,av,o,f,E,C,U,R]
    ·linarith only[A,B,S,F,Q,un,m,g,o,E,C,U,R]
    ·linarith only[A,B,S,F,Q,m,o,f,hz.hw,E,C,D,V]
    ·rcases h.vCases with I|⟨I,s,YD,YC,YG,YF⟩
     ·rcases h.zero67 with G|G|G|⟨G,x⟩|G|G|G
      ·linarith only[D,G]
      ·linarith only[R,G]
      ·linarith only[A,B,F,M,Q,m,f,E,C,D,V,I,G]
      ·linarith only[A,B,F,M,Q,re,m,f,E,C,D,I,x]
      ·linarith only[A,B,F,M,re,m,hz.hw,E,C,D,V,I,G]
      ·linarith only[A,B,F,M,Q,m,g,f,E,C,D,I,G]
      ·linarith only[A,B,K,S,F,M,Q,m,f,E,C,D,G]
     ·linarith only[A,B,K,J,N,un,o,E,C,U,V,I,s]
    ·linarith only[A,B,S,M,m,g,o,f,E,C,D,W,V]
    ·rcases h.vCases with I|⟨I,s,YD,YC,YG,YF⟩
     ·rcases h.zero67 with G|G|G|⟨G,x⟩|G|G|G
      ·linarith only[D,G]
      ·linarith only[R,G]
      ·linarith only[A,B,K,S,F,M,Q,m,f,E,C,D,G]
      ·linarith only[A,B,F,M,Q,re,m,hz.hw,E,C,D,I,x]
      ·linarith only[A,B,F,M,re,m,hz.hw,E,C,D,V,I,G]
      ·linarith only[A,B,F,M,Q,re,m,f,E,C,D,I,G]
      ·rcases h.ucM with n|n|n|n|⟨n,YI⟩|n|n|n
       ·linarith only[D,n]
       ·linarith only[R,n]
       ·linarith only[A,B,M,re,m,f,E,C,D,V,I,G,n]
       ·linarith only[A,B,M,Q,re,m,g,hz.hw,E,C,D,I,n]
       ·linarith only[A,B,F,M,Q,m,g,f,E,C,D,I,YI]
       ·linarith only[A,B,F,M,re,m,hz.hw,E,C,D,V,I,n]
       ·linarith only[A,B,F,M,Q,re,m,hz.hw,E,C,D,I,n]
       ·linarith only[A,B,M,Q,re,m,g,hz.hw,E,C,D,I,n]
     ·rcases h.zero67 with G|G|G|⟨G,x⟩|G|G|G
      ·linarith only[D,G]
      ·linarith only[R,G]
      ·linarith only[A,B,K,J,N,un,o,E,C,V,I,s,G]
      ·linarith only[A,B,K,J,N,un,o,E,C,V,I,s,x]
      ·linarith only[A,B,K,J,N,un,o,E,C,V,I,s,G]
      ·linarith only[A,B,K,J,N,un,o,E,C,V,I,s,G]
      ·linarith only[A,B,K,J,N,un,o,E,C,V,I,s,G]
    ·rcases h.vCases with I|⟨I,s,YD,YC,YG,YF⟩
     ·rcases h.zero67 with G|G|G|⟨G,x⟩|G|G|G
      ·linarith only[D,G]
      ·linarith only[R,G]
      ·linarith only[A,B,K,S,F,M,Q,m,f,E,C,D,G]
      ·linarith only[A,B,F,M,Q,re,m,f,E,C,D,I,x]
      ·linarith only[A,B,F,M,re,m,hz.hw,E,C,D,V,I,G]
      ·linarith only[A,B,M,Q,re,m,g,hz.hw,E,C,D,I,G]
      ·linarith only[A,B,M,Q,re,m,g,hz.hw,E,C,D,I,G]
     ·linarith only[A,B,K,J,N,un,o,E,C,U,V,I,s]
  ·have tf:4*(k-r+w)≤ -128:=by omega
   rcases h.neg hz with U|⟨U,d⟩
   ·rcases h.ucJ with ⟨D,R⟩|⟨D,R⟩|⟨D,R,W,V⟩|⟨D,R,W,V⟩|⟨D,R,W,V⟩|⟨D,R,W,V⟩|⟨D,R,W,V⟩
    ·rcases h.fix with I|⟨I,s,YD⟩
     ·linarith only[D,I]
     ·linarith only[A,B,O,J,P,uk,YA,C,tf,U,D,s]
    ·rcases h.vCases with I|⟨I,s,YD,YC,YG,YF⟩
     ·rcases ubS h.q.hp (by decide) (15) with G|G
      ·linarith only[S,g,YA,tf,G]
      ·linarith only[A,B,O,J,h.q.hK,P,m,C,U,D,I,G]
     ·linarith only[U,R,s,YC]
    ·linarith only[A,B,O,J,YE,h.so,h.pay.floor,m,g,C,tf,D,R,W]
    ·linarith only[A,B,O,J,YE,h.so,m,g,C,tf,D,R,W,V]
    ·linarith only[A,B,O,J,YE,h.so,h.pay.floor,m,g,C,tf,D,R,W]
    ·linarith only[A,B,O,J,YE,h.so,m,g,C,tf,D,R,W,V]
    ·linarith only[A,B,O,J,YE,h.so,m,g,C,tf,D,R,W,V]
   ·rcases ubS h.q.hp (by decide) (16) with D|D
    ·rcases h.cash67 with I|⟨I,s⟩
     ·rcases h.vCases with G|⟨G,x,l,YB,YM,YL⟩
      ·rcases ubS h.q.hp (by decide) (15) with n|n
       ·linarith only[S,g,YA,tf,n]
       ·linarith only[A,B,O,J,P,m,YA,C,U,I,G,n]
      ·linarith only[J,g,tf,d,D,G]
     ·linarith only[A,B,J,uv,av,g,YA,C,tf,U,d,I,s]
    ·linarith only[A,B,O,J,P,um,m,g,C,U,d,D]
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
  rcases cost with ⟨C,A⟩|⟨C,A⟩
  ·rcases hf with K|K
   ·rcases more (by omega) with D|D
    ·linarith only[F,h.q.he.1,E,h.b0,h.so,B,h.pay.pole.1,R,P,Q,J,I,M,A,K,D]
    ·linarith only[F,E,h.q.hv.2,h.b0,h.so,B,O,N,J,I,M,C,A,D]
   ·rcases more (by omega) with D|D
    ·linarith only[F,h.q.he.1,E,h.q.hv.1,h.b0,h.so,B,h.pay.pole.1,R,P,Q,J,I,C,A,D]
    ·linarith only[F,E,h.q.hv.2,h.b0,h.so,B,O,N,J,I,M,C,A,D]
  ·linarith only[F,E,h.b0,h.so,B,O,N,J,I,M,gr,her,C,A]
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
  have rv:2*v≤r:=by have :=h.q.hv;have :=h.q.hr;by_cases t:v=1<;>[have :=hv t;skip]<;>omega
  obtain ⟨M,nu,lmu,xmu,nuq,rest,eqn⟩:=cost
  rcases h.step W with I|I
  ·specialize eqn I
   simp only[Mode53.spec,ubL,ubM] at eqn
   rcases eqn with ⟨J,Q⟩|⟨J,Q,S,R⟩|⟨J,Q,S,R⟩|⟨J,Q,S⟩
   ·rcases nu with D|D
    ·linarith only[E,F,C,h.q.hv.1,O,N,A,B,s,d,g,W,hk,hL,J,Q,D]
    ·linarith only[E,C,U,O,N,A,f,n,W,V,hk,hL,J,Q,D]
   ·rcases nu with D|D
    ·linarith only[E,F,C,h.q.hv.1,O,N,A,B,s,d,g,W,hk,J,Q,R,D]
    ·linarith only[E,C,U,O,N,A,f,n,W,V,hk,J,Q,R,D]
   ·rcases nu with D|D
    ·linarith only[E,F,C,h.q.hv.1,O,N,A,B,s,d,g,W,hk,J,Q,R,D]
    ·rcases h.cash67 with K|⟨K,j⟩
     ·rcases ubS h.q.hp (by decide) (31) with P|P
      ·linarith only[E,h.q.he.2,U,O,N,A,f,W,hk,J,Q,R,D,K,P]
      ·linarith only[E,F,C,O,N,A,f,V,hk,I,Q,R,K,P]
     ·linarith only[E,F,C,O,N,A,n,W,V,hk,J,Q,R,D,K]
   ·rcases nu with D|D
    ·rcases h.vCases with K|⟨K,j,YH,YG,YF,YB⟩
     ·linarith only[E,F,C,h.q.hr,h.q.hs,A,B,l,d,g,hk,lmu,I,S,D,K]
     ·linarith only[E,C,O,N,A,B,V,hk,rv,lmu,I,S,D,K,j,YB]
    ·rcases uca nuq with K|⟨K,j⟩
     ·linarith only[E,C,U,O,N,A,f,n,V,hk,I,J,S,D,K]
     ·rcases h.vCases with P|⟨P,x,YE,YD,YC,YA⟩
      ·linarith only[E,F,C,h.q.hr,h.q.hs,A,B,l,hk,I,J,S,P]
      ·linarith only[E,C,O,N,A,B,V,hk,rv,I,J,S,P,YA]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,ubL,ubM] at y
   rcases nu with J|J
   ·linarith only[F,C,h.q.hr,h.q.hs,O,N,A,B,un,s,o,hs,lmu,I,y,J]
   ·rcases uca nuq with D|⟨D,m⟩
    ·linarith only[C,U,O,N,A,f,n,o,V,hk,lmu,I,y,J,D]
    ·rcases ubS h.q.hp (by decide) (0) with K|K
     ·linarith only[C,h.q.hs,A,B,l,o,hk,rv,I,y,J,D,m,K]
     ·rcases h.cash67 with P|⟨P,x⟩
      ·linarith only[F,C,O,N,A,f,o,V,hk,I,y,D,m,K,P]
      ·linarith only[C,A,n,s,uk,o,V,hk,I,y,D,m,K,P,x]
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
  have hw:r+1≤w:=high.hw
  obtain ⟨lm,la,lb⟩:=h.peak high
  obtain ⟨rest,hb2,hb3,one,se⟩:=cost
  rcases h.bucket hg with E|⟨E,g⟩|⟨E,g⟩|⟨E,g⟩
  ·specialize one E
   simp only[Main,Mode53.spec,ubL,ubM] at one
   rcases one with ⟨D,K,M,YE⟩|⟨D,K,M⟩|⟨D,K,M⟩|⟨D,K⟩|⟨D,K,M,YE⟩|⟨D,K,M⟩|⟨D,K,M,_⟩|⟨D,K⟩
   ·linarith only[B,Q,h.q.ha,j,h.so,hg,hw,A,D]
   ·linarith only[B,Q,h.q.ha,j,h.so,hg,hw,A,D]
   ·linarith only[C,B,j,h.so,F,J,av,yn,ya,hg,l,hw,A,D,K,M]
   ·linarith only[C,O,I,N,B,j,F,J,av,yn,ya,hg,A,la,D,K]
   ·rcases ubS h.q.hp (by decide) (51) with R|R
    ·linarith only[C,B,j,F,J,av,yn,ya,hg,l,A,la,D,K,YE,R]
    ·linarith only[C,I,N,j,h.so,F,x,av,l,A,E,D,K,YE,R]
   ·rcases h.vCases with R|⟨R,d,YS,YR,YQ,YO⟩
    ·rcases ubS h.q.hp (by decide) (44) with P|P
     ·linarith only[C,O,B,Q,j,F,x,av,yn,ya,hg,A,la,D,M,P]
     ·rcases h.cash67 with W|⟨W,U⟩
      ·rcases step53 k (83) with f|f
       ·linarith only[C,O,B,j,h.so,F,x,l,E,D,M,P,W,f]
       ·linarith only[C,O,I,N,F,x,yn,ya,hg,A,D,M,R,W,f]
      ·linarith only[C,O,I,N,j,h.so,F,av,A,E,D,M,R,P,W]
    ·linarith only[C,O,N,Q,j,h.so,F,J,hg,l,A,D,M,d,YO]
   ·rcases h.cash67 with R|⟨R,d⟩
    ·rcases h.vCases with P|⟨P,o,YC,YA,YL,YN⟩
     ·rcases h.ubv high with ⟨W,U⟩|⟨W,U,s,n⟩|⟨W,U,s,n⟩|⟨W,U,s,n,YI⟩|⟨W,U,s,n,YI⟩
      ·linarith only[R,W]
      ·rcases ubS h.q.hp (by decide) (42) with f|f
       ·rcases step53 p (373) with V|V
        ·linarith only[YB,B,Q,A,E,D,U,n,f,V]
        ·linarith only[C,YB,x,yn,ya,hg,A,lm,D,K,M,R,P,f,V]
       ·rcases ubS (show (a-a%2)%2=0 by omega) (by decide) (0) with V|V
        ·rcases step53 p (399) with m|m
         ·linarith only[C,B,x,ay,l,A,E,D,K,M,R,n,f,V,m]
         ·linarith only[C,I,N,x,ay,A,E,D,K,M,R,P,f,V,m]
        ·rcases h.ueM high with ⟨m,YJ⟩|m|⟨m,YJ,YM,YF⟩|⟨m,YJ,YM,YF⟩
         ·linarith only[R,m]
         ·linarith only[ya,V,m]
         ·linarith only[C,N,x,ya,A,E,D,K,M,R,P,U,s,V,YF]
         ·linarith only[C,N,x,ya,A,E,D,K,M,R,P,U,s,V,YF]
      ·rcases ubS h.q.hp (by decide) (42) with f|f
       ·linarith only[YB,h.q.ha,hg,lm,P,U,f]
       ·rcases h.ueM high with ⟨V,YH⟩|V|⟨V,YH,YK,YG⟩|⟨V,YH,YK,YG⟩
        ·linarith only[R,V]
        ·linarith only[N,A,E,P,U,s,f,V]
        ·linarith only[C,N,x,A,E,D,K,M,R,P,U,YH,YK,YG]
        ·rcases ubS h.q.hp (by decide) (52) with m|m
         ·linarith only[C,x,A,high.w5,lm,E,D,K,M,R,P,U,f,YG]
         ·linarith only[C,N,h.pay.floor,x,A,high.w5,E,D,K,M,R,P,U,m]
      ·linarith only[C,I,B,x,l,A,lm,E,D,K,M,R,U,n]
      ·linarith only[C,I,B,x,l,A,lm,E,D,K,M,R,U,n]
     ·rcases h.ubv high with ⟨W,U⟩|⟨W,U,s,n⟩|⟨W,U,s,n⟩|⟨W,U,s,n,YI⟩|⟨W,U,s,n,YI⟩
      ·linarith only[R,W]
      ·linarith only[C,Q,J,l,A,S,E,D,K,M,P,o,YN,n]
      ·linarith only[YB,N,S,P,o,s]
      ·linarith only[l,S,P,o,U]
      ·linarith only[l,S,P,o,U]
    ·linarith only[C,I,N,av,l,A,S,lm,E,D,K,M,R,d]
   ·rcases se E D with ⟨R,d⟩|R
    ·simp only at d
     rcases h.ubv high with ⟨P,o⟩|⟨P,o,YC,YA⟩|⟨P,o,YC,YA⟩|⟨P,o,YC,YA,YL⟩|⟨P,o,YC,YA,YL⟩
     ·linarith only[C,O,B,Q,h.pay.floor,av,l,A,S,lm,E,D,d,o]
     ·linarith only[C,O,B,Q,x,l,A,S,E,D,d,P,YC,YA]
     ·linarith only[C,O,YB,Q,x,A,S,high.w5,lm,E,D,d,P,YA]
     ·linarith only[C,O,I,B,x,l,A,lm,E,D,d,P,o,YA]
     ·linarith only[C,O,I,B,x,l,A,lm,E,D,d,P,o,YA]
    ·linarith only[C,O,B,Q,h.pay.floor,x,av,l,A,S,lm,E,K,R]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,ubL,ubM] at y
   rcases hb2 E with YD|⟨YD,YP⟩|YD
   ·linarith only[O,I,N,B,j,F,J,av,yn,ya,A,la,E,g,y,YD]
   ·linarith only[I,N,B,j,F,J,av,yn,ya,A,la,E,g,y,YD,YP]
   ·linarith only[O,B,Q,h.pay.floor,x,av,l,A,S,lm,E,g,y,YD]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,ubL,ubM] at y
   linarith only[O,I,N,j,F,J,un,av,cm,A,S,lm,la,E,y]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,ubL,ubM] at y
   linarith only[O,I,N,B,j,F,J,x,av,A,S,la,E,g,y]
end ProximityPrize.SubmissionBinaryLower.ube.ubf
end
namespace ProximityPrize.SubmissionBinaryLower.uga.Frame
open Lean (RArray)
open FQ RationalRows ube.ubf
set_option maxRecDepth 25000
set_option maxHeartbeats 240000000
theorem LF6147 (z:Site74) (pay:∀ (d:Line53),ub6 .f 128 d → 0≤T0 128 z d):F6147 z:=by
 have h:=pay ⟨17223539,17223539,-18664493,2416580,14354775,-16771215,182479,0,6503999,18664523,516168,2803615,-10432959,0,732120,0,250152⟩ ⟨by decide,by decide,by decide,cast76xb85k9⟩
 dsimp only [F6147,holds,coords,R6147,qval,coord]
 norm_num [Line53.total,Line53.offset] at h
 linear_combination (2:ℚ)/2*h
end ProximityPrize.SubmissionBinaryLower.uga.Frame

section
set_option maxHeartbeats 95000000
set_option maxRecDepth 7600
namespace ProximityPrize.SubmissionBinaryLower.ube.ubf
theorem cast76xa83k4:Rules53 .f 128 ⟨97895237,97895237,-95070155,20774868,56418230,-77192957,-4953427,0,25929713,117201704,1409826,16789654,-41092965,0,2793550,0,997295⟩:=by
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
  rcases cost with ⟨E,D,YA,R⟩|⟨E,D⟩|⟨tn71,D⟩
  ·rcases h.ucJ with ⟨O,U⟩|⟨O,U⟩|⟨O,U,j,n⟩|⟨O,U,j,n⟩|⟨O,U,j,n⟩|⟨O,U,j,n⟩|⟨O,U,j,n⟩
   ·linarith only[A,B,h.b0,h.so,K,m,l,P,J,E,D,R,O]
   ·rcases ubS h.q.hp (by decide) (0) with N|N
    ·rcases ubS (show (a-a%2)%2=0 by omega) (by decide) (0) with G|G
     ·linarith only[A,B,h.b0,h.so,K,re,m,S,P,J,E,D,R]
     ·linarith only[A,B,K,I,re,m,S,g,P,J,E,D,R,G]
    ·linarith only[A,Q,B,K,m,S,P,J,E,D,R,N]
   ·rcases ubS (show (a-a%2)%2=0 by omega) (by decide) (1) with N|N
    ·linarith only[A,V,B,K,S,x,J,E,D,R,O,U,j]
    ·linarith only[A,V,B,C,K,S,g,J,E,D,R,O,U,N]
   ·linarith only[A,V,B,K,S,x,J,E,D,R,O,U,j]
   ·linarith only[A,V,B,K,S,x,J,E,D,R,O,U,j]
   ·linarith only[A,V,B,S,x,J,E,D,R,O,U,j,n]
   ·linarith only[A,V,B,S,x,J,E,D,R,O,U,j,n]
  ·rcases h.noGPay with O|⟨O,U⟩|O
   ·linarith only[Q,C,h.q.hv.2,h.b0,h.so,az,hz.hw,E,O]
   ·linarith only[A,F,Q,C,h.q.hv.2,M,h.pay.floor,av,P,J,E,D,U]
   ·rcases h.ucJ with ⟨N,W⟩|⟨N,W⟩|⟨N,W,s,f⟩|⟨N,W,s,f⟩|⟨N,W,s,f⟩|⟨N,W,s,f⟩|⟨N,W,s,f⟩
    ·linarith only[A,F,Q,C,h.q.hv.2,M,av,P,J,E,D,O,W]
    ·linarith only[A,F,V,B,I,m,S,x,P,E,D,O,W]
    ·linarith only[A,F,B,C,I,m,S,P,J,hz.hw,E,D,f]
    ·rcases h.zero67 with G|G|G|⟨G,o⟩|G|G|G
     ·linarith only[N,G]
     ·linarith only[W,G]
     ·linarith only[A,F,Q,B,C,M,I,S,J,E,D,N,G]
     ·linarith only[A,F,Q,B,C,I,m,S,P,J,E,D,o]
     ·linarith only[A,F,B,C,m,S,P,J,hz.hw,E,D,f,G]
     ·linarith only[A,F,Q,B,C,I,m,S,P,J,E,D,G]
     ·linarith only[A,F,B,C,M,I,m,S,P,J,E,D,G]
    ·linarith only[A,F,B,re,S,yn,g,P,J,E,D,N,s,f]
    ·rcases h.zero67 with G|G|G|⟨G,o⟩|G|G|G
     ·linarith only[N,G]
     ·linarith only[W,G]
     ·linarith only[A,F,Q,B,C,M,I,S,J,E,D,N,G]
     ·linarith only[A,F,B,C,M,I,m,S,P,J,E,D,o]
     ·linarith only[A,F,B,M,S,l,P,J,E,D,N,f,G]
     ·linarith only[A,F,B,C,M,I,m,S,P,J,E,D,G]
     ·linarith only[A,F,B,C,M,I,m,S,P,J,E,D,G]
    ·rcases h.zero67 with G|G|G|⟨G,o⟩|G|G|G
     ·linarith only[N,G]
     ·linarith only[W,G]
     ·linarith only[A,F,Q,B,C,M,I,S,J,E,D,N,G]
     ·linarith only[A,F,B,C,M,I,m,S,P,J,E,D,o]
     ·linarith only[A,F,B,M,S,l,P,J,E,D,N,f,G]
     ·linarith only[A,F,B,C,M,I,m,S,P,J,E,D,G]
     ·linarith only[A,F,B,C,M,I,m,S,P,J,E,D,G]
  ·have tf:4*(k-r+w)≤ -128:=by omega
   rcases ubS h.q.hp (by decide) (15) with O|O
   ·linarith only[C,x,d,tf,O]
   ·rcases ubV hb0 (by decide) (-2) with N|N
    ·linarith only[A,F,B,K,S,uv,uk,x,kz,d,D,N]
    ·linarith only[A,F,B,h.b0,h.so,K,S,uv,x,kz,D,O,N]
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
  rcases cost with ⟨C,A⟩|⟨C,A⟩
  ·rcases hf with M|M
   ·rcases more (by omega) with D|D
    ·linarith only[F,h.q.he.1,E,h.b0,h.so,B,J,R,P,Q,K,I,N,A,M,D]
    ·linarith only[F,h.q.he.2,E,h.b0,h.so,B,J,O,K,I,N,C,A,D]
   ·rcases more (by omega) with D|D
    ·linarith only[F,h.q.he.1,E,h.b0,h.so,B,S,J,R,P,Q,K,I,C,A,D]
    ·linarith only[F,h.q.he.2,E,h.b0,h.so,B,J,O,K,I,N,C,A,D]
  ·linarith only[F,E,h.b0,h.so,B,J,O,K,I,N,gr,her,C,A]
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
  have rv:2*v≤r:=by have :=h.q.hv;have :=h.q.hr;by_cases t:v=1<;>[have :=hv t;skip]<;>omega
  obtain ⟨M,nu,lmu,xmu,nuq,rest,eqn⟩:=cost
  rcases h.step U with I|I
  ·specialize eqn I
   simp only[Mode53.spec,ubL,ubM] at eqn
   rcases eqn with ⟨E,J⟩|⟨E,J,P,O⟩|⟨E,J,P,O⟩|⟨E,J,P⟩
   ·rcases nu with D|D
    ·linarith only[F,S,C,N,K,A,R,n,j,V,U,Q,hk,hL,E,J,D]
    ·linarith only[F,C,N,K,A,B,R,m,U,Q,hk,hL,E,J,D]
   ·rcases nu with D|D
    ·linarith only[F,S,C,N,K,A,W,R,n,j,V,U,hk,E,J,O,D]
    ·linarith only[F,C,N,K,A,B,R,m,U,Q,hk,E,J,O,D]
   ·rcases nu with D|D
    ·linarith only[F,S,C,N,K,A,W,R,n,j,V,U,hk,E,J,O,D]
    ·linarith only[F,C,N,K,A,B,R,m,U,Q,hk,E,J,O,D]
   ·rcases nu with D|D
    ·linarith only[F,C,N,K,A,B,W,o,j,V,Q,hk,rv,lmu,I,P,D]
    ·rcases ubS (show (a-a%2)%2=0 by omega) (by decide) (0) with f|f
     ·linarith only[F,C,h.q.hr,h.q.hs,A,B,o,Q,hk,rv,I,E,P]
     ·linarith only[F,C,N,K,A,h.limit,R,x,V,Q,hk,rv,I,E,P,f]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,ubL,ubM] at y
   rcases nu with E|E
   ·linarith only[S,C,h.q.hr,h.q.hK,N,K,A,B,W,n,s,hs,lmu,I,y,E]
   ·rcases uca nuq with D|⟨D,d⟩
    ·linarith only[C,N,K,A,W,R,m,s,Q,hk,lmu,I,y,E,D]
    ·linarith only[C,h.q.hs,N,K,A,B,o,s,Q,hk,rv,I,y,E,D]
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
  have hw:r+1≤w:=high.hw
  obtain ⟨lm,la,lb⟩:=h.peak high
  obtain ⟨rest,hb2,hb3,one,se⟩:=cost
  rcases h.bucket hg with D|⟨D,YB⟩|⟨D,YB⟩|⟨D,YB⟩
  ·specialize one D
   simp only[Main,Mode53.spec,ubL,ubM] at one
   rcases one with ⟨E,I,O,o⟩|⟨E,I,O⟩|⟨E,I,O⟩|⟨E,I⟩|⟨E,I,O,o⟩|⟨E,I,O⟩|⟨E,I,O,_⟩|⟨E,I⟩
   ·linarith only[C,h.q.hv.2,h.q.ha,W,YA,hg,hw,A,E]
   ·linarith only[C,h.q.hv.2,h.q.ha,W,YA,hg,hw,A,E]
   ·linarith only[B,C,W,YA,F,V,s,hg,f,hw,A,la,E,I,O]
   ·rcases ubS h.q.hp (by decide) (57) with M|M
    ·linarith only[B,P,C,W,F,N,un,s,hg,f,A,la,E,I,M]
    ·linarith only[B,P,K,J,W,YA,F,V,s,f,A,D,E,I,M]
   ·rcases ubS h.q.hp (by decide) (51) with M|M
    ·rcases step53 e (0) with Q|Q
     ·linarith only[C,h.q.ha,W,YA,hg,f,A,E,M,Q]
     ·rcases ubS (show (a-a%2)%2=0 by omega) (by decide) (0) with S|S
      ·linarith only[B,J,C,W,F,N,V,s,hg,A,la,E,I,o,Q]
      ·linarith only[B,h.q.he.2,C,W,YA,F,V,s,ya,hg,A,E,I,o,M,S]
    ·rcases ubS (show (a-a%2)%2=0 by omega) (by decide) (0) with Q|Q
     ·linarith only[B,K,J,F,V,s,ay,f,A,D,E,I,o,M,Q]
     ·rcases step53 k (77) with S|S
      ·linarith only[B,C,W,YA,F,um,V,f,D,E,I,o,M,S]
      ·linarith only[B,J,F,V,uv,s,f,A,D,E,I,o,M,S]
   ·rcases ubS h.q.hp (by decide) (44) with M|M
    ·linarith only[B,P,C,W,F,N,un,s,hg,f,A,la,E,O,M]
    ·rcases step53 k (83) with Q|Q
     ·linarith only[B,P,C,W,YA,F,V,s,f,A,D,E,O,M,Q]
     ·rcases step53 e (0) with S|S
      ·linarith only[B,P,J,F,V,s,f,A,D,E,O,M,Q,S]
      ·linarith only[B,P,J,h.q.hv.2,W,YA,F,V,s,A,D,E,O,M,S]
   ·rcases h.ubv high with ⟨M,U⟩|⟨M,U,g,d⟩|⟨M,U,g,d⟩|⟨M,U,g,d,YI⟩|⟨M,U,g,d,YI⟩
    ·linarith only[B,K,J,h.pay.floor,s,f,A,R,lm,D,E,I,O,U]
    ·rcases ubS h.q.hp (by decide) (42) with Q|Q
     ·linarith only[B,C,V,yn,ya,A,R,D,E,I,O,M,g,d,Q]
     ·rcases step53 p (399) with S|S
      ·rcases h.ueM high with ⟨j,n⟩|j|⟨j,n,YE,l⟩|⟨j,n,YE,l⟩
       ·linarith only[h.q.he.2,un,A,D,E,M,U,Q,S,n]
       ·linarith only[B,C,V,f,A,D,E,I,O,M,d,Q,S,j]
       ·linarith only[B,V,f,A,D,E,I,O,M,U,g,S,n,l]
       ·linarith only[B,V,f,A,D,E,I,O,M,U,g,S,n,l]
      ·rcases h.ueM high with ⟨j,n⟩|j|⟨j,n,YE,l⟩|⟨j,n,YE,l⟩
       ·linarith only[M,j]
       ·rcases step53 e (0) with YG|YG
        ·rcases ubS (show (a-a%2)%2=0 by omega) (by decide) (0) with YF|YF
         ·linarith only[B,J,C,V,f,A,D,E,I,O,M,Q,S,j]
         ·linarith only[ya,j,YF]
        ·linarith only[B,J,un,V,uv,A,D,E,I,O,d,Q,j,YG]
       ·linarith only[B,J,V,f,A,D,E,I,O,M,U,g,n,l]
       ·linarith only[B,J,V,f,A,D,E,I,O,M,U,g,n,l]
    ·rcases h.vCases with Q|⟨Q,m,YD,x,YH,YK⟩
     ·linarith only[B,J,V,yn,ya,A,lm,D,E,I,O,M,U,d,Q]
     ·linarith only[h.q.he.2,J,R,g,Q,m]
    ·linarith only[B,K,C,V,f,A,lm,D,E,I,O,M,U,d]
    ·linarith only[B,K,C,V,f,A,lm,D,E,I,O,M,U,d]
   ·rcases se D E with ⟨M,U⟩|M
    ·simp only at U
     linarith only[B,P,K,N,h.pay.floor,V,s,f,A,R,lm,D,E,U]
    ·rcases h.ubv high with ⟨Q,m⟩|⟨Q,m,YD,x⟩|⟨Q,m,YD,x⟩|⟨Q,m,YD,x,YH⟩|⟨Q,m,YD,x,YH⟩
     ·linarith only[B,P,K,J,h.pay.floor,s,f,A,R,lm,D,I,M,m]
     ·linarith only[B,P,K,J,C,V,A,R,D,I,M,Q,m,x]
     ·linarith only[B,P,J,V,A,R,high.w5,lm,D,I,M,Q,m,x]
     ·rcases ubS h.q.hp (by decide) (43) with S|S
      ·linarith only[B,P,C,V,f,A,lm,D,I,M,Q,m,x,S]
      ·linarith only[B,P,K,J,V,f,A,high.w5,D,I,M,Q,x,S]
     ·linarith only[B,P,K,C,V,f,A,lm,D,I,M,Q,m,x]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,ubL,ubM] at y
   linarith only[P,K,J,C,W,F,N,V,s,A,R,la,D,YB,y]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,ubL,ubM] at y
   rcases hb3 D with YC|⟨YC,YJ,YL⟩|YC
   ·linarith only[P,K,J,C,W,F,N,V,s,cm,A,la,D,y,YC]
   ·linarith only[K,J,F,N,V,s,cm,A,R,lm,D,y,YC,YJ]
   ·linarith only[P,K,N,h.pay.floor,V,s,cm,f,A,R,lm,D,y,YC]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,ubL,ubM] at y
   linarith only[P,K,J,W,YA,F,N,s,A,R,lm,la,D,YB,y]
end ProximityPrize.SubmissionBinaryLower.ube.ubf
end
namespace ProximityPrize.SubmissionBinaryLower.uga.Frame
open Lean (RArray)
open FQ RationalRows ube.ubf
set_option maxRecDepth 25000
set_option maxHeartbeats 240000000
theorem LF6174 (z:Site74) (pay:∀ (d:Line53),ub6 .f 128 d → 0≤T0 128 z d):F6174 z:=by
 have h:=pay ⟨97895237,97895237,-95070155,20774868,56418230,-77192957,-4953427,0,25929713,117201704,1409826,16789654,-41092965,0,2793550,0,997295⟩ ⟨by decide,by decide,by decide,cast76xa83k4⟩
 dsimp only [F6174,holds,coords,R6174,qval,coord]
 norm_num [Line53.total,Line53.offset] at h
 linear_combination (2:ℚ)/2*h
end ProximityPrize.SubmissionBinaryLower.uga.Frame

section
set_option maxHeartbeats 95000000
set_option maxRecDepth 7600
namespace ProximityPrize.SubmissionBinaryLower.ube.ubf
theorem cast76xa488k0:Rules53 .p 512 ⟨35563611,24194248,-30864034,5972409,18959802,-24932071,-6081609,0,4000000010,83738032,627115,4256357,-8962075,14891,354062,643842,935737⟩:=by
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
  rcases cost with ⟨C,D,O,f⟩|⟨C,D,O,f,YF⟩|⟨C,D⟩|⟨C,D,O⟩|⟨C,D⟩|⟨C,D,O⟩|⟨C,D,O⟩|⟨C,D⟩
  ·rcases h.cash67 with M|⟨M,l⟩
   ·rcases h.vCases with W|⟨W,YE,YM,YL,YK,YJ⟩
    ·rcases h.ucJ with ⟨V,S⟩|⟨V,S⟩|⟨V,S,o,j⟩|⟨V,S,o,j⟩|⟨V,S,o,j⟩|⟨V,S,o,j⟩|⟨V,S,o,j⟩
     ·linarith only[M,V]
     ·rcases step53 i (0) with n|n
      ·linarith only[A,h.q.hs,h.b0,G,J,K,re,x,R,C,D,O,f,M,W]
      ·rcases step53 k (-1) with YD|YD
       ·linarith only[A,B,U,h.so,J,K,YA,uk,d,C,D,O,f,n,YD]
       ·linarith only[A,Q,U,G,J,K,x,d,C,D,O,f,M,n,YD]
     ·linarith only[A,s,P,G,J,K,x,R,C,D,O,f,M,W,S,o]
     ·linarith only[A,P,B,G,J,K,x,d,R,C,D,O,f,M,S,o]
     ·linarith only[A,s,P,G,J,K,x,R,C,D,O,f,M,W,S,o]
     ·linarith only[A,B,G,J,K,x,d,R,C,D,O,f,M,S,o,j]
     ·linarith only[A,B,G,h.so,J,x,d,R,C,D,O,f,M,S,o,j]
    ·linarith only[A,P,G,J,K,YA,un,d,m,kz,C,D,O,f,W]
   ·linarith only[A,P,G,J,K,un,ue,m,R,kz,C,D,O,f,M]
  ·linarith only[A,P,G,K,YA,un,ue,m,R,kz,C,D,O,f,YF]
  ·rcases h.ucJ with ⟨M,l⟩|⟨M,l⟩|⟨M,l,YB,g⟩|⟨M,l,YB,g⟩|⟨M,l,YB,g⟩|⟨M,l,YB,g⟩|⟨M,l,YB,g⟩
   ·linarith only[A,E,F,I,B,U,G,J,h.pay.floor,yn,ya,d,m,R,C,D,l]
   ·linarith only[A,E,F,I,B,U,G,J,N,x,rb,d,C,D,M,l]
   ·linarith only[A,E,F,B,Q,G,J,N,x,m,R,hz.hw,C,D,M,g]
   ·linarith only[A,E,F,s,B,G,J,N,un,x,d,m,R,C,D,g]
   ·linarith only[A,E,F,I,B,U,G,J,x,d,R,C,D,M,YB,g]
   ·rcases h.noGPay with W|⟨W,YE⟩|W
    ·linarith only[I,B,Q,h.b0,h.so,az,hz.hw,C,W]
    ·linarith only[M,W]
    ·rcases h.vCases with V|⟨V,S,o,j,YI,YH⟩
     ·rcases h.zero67 with n|n|n|⟨n,YG⟩|n|n|n
      ·linarith only[M,n]
      ·linarith only[l,n]
      ·linarith only[A,E,F,I,B,U,G,J,N,x,d,R,C,D,M,n]
      ·linarith only[A,E,F,I,B,Q,U,G,J,N,x,R,C,D,M,YG]
      ·linarith only[A,E,F,I,B,Q,U,G,J,x,R,C,D,M,g,n]
      ·linarith only[A,E,F,I,B,Q,U,G,J,N,x,R,C,D,M,n]
      ·linarith only[A,E,F,I,B,Q,U,G,J,N,x,R,C,D,M,n]
     ·linarith only[A,E,F,I,P,G,J,YA,un,m,C,D,g,W,V,S]
   ·linarith only[A,E,F,P,G,J,N,un,x,uv,rb,d,m,C,D,g]
  ·linarith only[A,E,F,I,B,G,h.pay.floor,um,rb,d,m,R,az,C,D,O]
  ·rcases ubS (show (a-a%2)%2=0 by omega) (by decide) (515) with M|M
   ·rcases h.noGPay with W|⟨W,YE⟩|W
    ·linarith only[I,B,Q,ay,az,hz.hw,C,M,W]
    ·linarith only[A,E,F,I,B,U,G,J,h.pay.floor,av,d,m,R,C,D,YE]
    ·rcases h.ucJ with ⟨V,S⟩|⟨V,S⟩|⟨V,S,o,j⟩|⟨V,S,o,j⟩|⟨V,S,o,j⟩|⟨V,S,o,j⟩|⟨V,S,o,j⟩
     ·linarith only[A,E,F,I,B,Q,G,J,av,m,R,az,C,D,W,S]
     ·linarith only[A,E,F,P,G,J,N,un,x,uv,d,m,C,D,W,S]
     ·linarith only[A,E,F,B,Q,G,J,N,x,m,R,hz.hw,C,D,V,j]
     ·linarith only[A,E,F,s,B,G,J,N,un,x,d,m,R,C,D,j]
     ·linarith only[A,E,F,I,B,U,G,J,x,d,R,C,D,V,o,j]
     ·linarith only[A,E,F,P,G,J,N,un,x,uv,d,m,C,D,W,j]
     ·linarith only[A,E,F,P,G,J,N,un,x,uv,d,m,C,D,W,j]
   ·linarith only[A,E,F,s,B,G,h.so,J,h.pay.floor,N,um,x,ya,d,R,D,M]
  ·linarith only[A,E,s,P,G,J,K,x,uk,d,kz,YC,C,D,O]
  ·linarith only[A,E,F,s,P,G,K,x,uk,d,kz,YC,C,D,O]
  ·rcases ubS h.q.hp (by decide) (127) with M|M
   ·linarith only[B,d,YC,C,M]
   ·linarith only[A,E,F,P,G,J,K,x,uv,uk,d,kz,C,D,M]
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
  rcases ucN cost hp with ⟨B,A⟩|⟨B,A,F⟩|⟨B,A,F⟩|⟨B,A⟩
  ·rcases hf with E|E
   ·linarith only[V,J,C,I,U,h.so,S,D,K,P,j,N,M,O,A,E]
   ·linarith only[V,J,C,I,h.q.hv.1,U,h.so,S,D,K,R,W,f,N,M,B,A,E]
  ·linarith only[V,J,C,I,U,h.so,S,D,Q,P,N,M,O,gr,A,F]
  ·rcases hf with E|E
   ·linarith only[J,C,I,U,h.so,S,D,Q,P,N,M,O,B,A,F,E]
   ·linarith only[J,C,I,U,S,D,K,R,N,M,O,ef,gr,B,A,F,E]
  ·linarith only[V,J,C,I,U,S,h.pay.floor,Q,P,R,N,M,O,hw,gr,B,A]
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
  have rv:2*v≤r:=by have :=h.q.hv;have :=h.q.hr;by_cases t:v=1<;>[have :=hv t;skip]<;>omega
  obtain ⟨M,nu,lmu,xmu,nuq,rest,eqn⟩:=cost
  rcases h.step U with K|K
  ·specialize eqn K
   simp only[Mode53.spec,ubL,ubM] at eqn
   rcases eqn with ⟨F,J⟩|⟨F,J,N,Q⟩|⟨F,J,N,Q⟩|⟨F,J,N⟩
   ·rcases nu with E|E
    ·linarith only[I,C,D,S,P,R,O,A,B,V,W,f,U,hs,hL,hX,F,J,E]
    ·linarith only[I,C,D,P,R,O,A,o,j,U,m,hs,hL,hX,F,J,E]
   ·rcases nu with E|E
    ·linarith only[I,C,D,S,P,R,O,A,B,V,W,f,U,hs,F,J,N,Q,E]
    ·linarith only[I,C,D,P,R,O,A,o,j,U,m,hs,F,J,N,Q,E]
   ·rcases nu with E|E
    ·linarith only[I,C,D,S,P,R,O,A,B,V,W,f,U,hs,F,J,N,Q,E]
    ·linarith only[I,C,D,P,R,O,A,o,j,U,m,hs,F,J,N,Q,E]
   ·rcases nu with E|E
    ·linarith only[I,C,D,h.q.hs,P,O,A,B,V,x,n,hs,rv,lmu,xmu,K,N,E]
    ·linarith only[I,C,D,h.q.hr,h.q.hs,P,O,A,B,n,m,hs,K,F,J,N]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,ubL,ubM] at y
   rcases nu with F|F
   ·linarith only[C,D,S,P,R,O,A,B,V,W,f,s,hs,hX,lmu,xmu,K,y,F]
   ·linarith only[C,D,P,R,O,A,B,j,n,s,hs,rv,lmu,xmu,K,y,F]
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
  have hw:r+1≤w:=high.hw
  obtain ⟨l,la,lb⟩:=h.peak high
  obtain ⟨rest,hb2,hb3,one,se⟩:=cost
  rcases h.bucket hg with K|⟨K,YB⟩|⟨K,YB⟩|⟨K,YB⟩
  ·specialize one K
   simp only[Main,Mode53.spec,ubL,ubM] at one
   rcases one with ⟨E,F,P,g⟩|⟨E,F,P⟩|⟨E,F,P⟩|⟨E,F⟩|⟨E,F,P,g⟩|⟨E,F,P⟩|⟨E,F,P,_⟩|⟨E,F⟩
   ·linarith only[B,YA,YD,s,m,hg,hw,A,E]
   ·linarith only[B,YA,YD,s,m,hg,hw,A,E]
   ·rcases ubS h.q.hp (by decide) (255) with U|U
    ·linarith only[h.q.he.2,B,YA,YD,s,m,hg,A,E,U]
    ·linarith only[B,YA,s,m,n,hw,E,U]
   ·rcases ubS h.q.hp (by decide) (230) with U|U
    ·linarith only[C,J,M,B,s,m,O,I,f,av,yn,ya,hg,n,A,E,F,U]
    ·linarith only[C,J,M,D,S,Q,m,O,I,d,av,n,A,K,E,F,U]
   ·rcases ubS h.q.hp (by decide) (204) with U|U
    ·linarith only[C,B,s,m,O,I,f,av,yn,ya,hg,n,A,E,F,P,g,U]
    ·rcases h.cash67 with N|⟨N,R⟩
     ·rcases step53 k (307) with V|V
      ·linarith only[C,B,s,m,O,I,d,n,K,E,F,P,g,U,N,V]
      ·linarith only[C,D,S,Q,O,I,d,yn,ya,hg,n,A,E,F,P,g,N,V]
     ·linarith only[C,D,S,Q,m,O,I,av,n,A,K,E,F,P,g,U,N]
   ·rcases ubS h.q.hp (by decide) (179) with U|U
    ·rcases step53 i (0) with N|N
     ·rcases step53 e (0) with V|V
      ·linarith only[B,YD,s,m,hg,A,E,U,N,V]
      ·linarith only[C,J,B,s,Q,O,I,f,d,av,hg,A,la,E,F,P,V]
     ·rcases ubS h.q.hp (by decide) (178) with V|V
      ·linarith only[h.q.he.2,B,YA,YD,s,m,hg,A,E,V]
      ·linarith only[C,J,B,Q,m,O,I,d,av,n,A,K,E,F,P,N,V]
    ·rcases h.cash67 with N|⟨N,R⟩
     ·rcases ubS (show (a-a%2)%2=0 by omega) (by decide) (0) with V|V
      ·linarith only[C,J,D,S,Q,O,I,d,ay,n,A,K,E,F,P,U,N,V]
      ·rcases step53 k (333) with x|x
       ·linarith only[C,J,B,s,m,O,I,d,n,K,E,F,P,U,N,x]
       ·linarith only[C,J,D,S,Q,O,I,d,ya,hg,n,A,E,F,P,N,V,x]
     ·rcases h.uCases with V|⟨V,YG,YF,YI,YH⟩
      ·rcases ubS h.modT (by decide) (0) with x|x
       ·linarith only[N,V,x]
       ·linarith only[C,J,D,S,Q,m,O,I,n,K,E,F,P,U,V,x]
      ·rcases ubS h.q.hp (by decide) (180) with x|x
       ·linarith only[C,J,B,s,m,O,I,uv,hg,n,A,E,F,P,N,YF,x]
       ·linarith only[C,J,D,S,B,s,m,O,uv,A,K,E,F,P,N,R,x]
   ·rcases h.vCases with U|⟨U,YE,YN,YM,YL,YJ⟩
    ·rcases h.ubv high with ⟨N,R⟩|⟨N,R,o,j⟩|⟨N,R,o,j⟩|⟨N,R,o,j,YC⟩|⟨N,R,o,j,YC⟩
     ·linarith only[C,M,D,B,Q,O,h.pay.floor,av,n,A,W,l,K,E,F,P,R]
     ·linarith only[C,M,D,B,Q,O,d,n,A,W,K,E,F,P,N,R,j]
     ·linarith only[C,M,S,Q,O,d,yn,ya,A,l,K,E,F,P,U,N,R,j]
     ·linarith only[C,M,D,B,Q,O,d,n,A,l,K,E,F,P,N,R,j]
     ·linarith only[C,M,D,B,Q,O,d,n,A,l,K,E,F,P,N,R,j]
    ·linarith only[C,M,S,Q,O,f,h.pay.floor,n,A,W,K,E,F,P,U,YE,YJ]
   ·rcases se K E with ⟨U,YE⟩|U
    ·simp only at YE
     rcases h.ubv high with ⟨N,R⟩|⟨N,R,o,j⟩|⟨N,R,o,j⟩|⟨N,R,o,j,YC⟩|⟨N,R,o,j,YC⟩
     ·linarith only[C,J,M,D,Q,O,h.pay.floor,av,yn,ya,n,A,W,l,K,E,F,R]
     ·rcases ubS h.q.hp (by decide) (170) with V|V
      ·linarith only[C,J,M,B,Q,O,d,yn,ya,hg,n,W,l,E,F,N,j,V]
      ·linarith only[C,J,M,D,S,Q,O,d,n,A,K,E,F,N,R,j,V]
     ·rcases h.vCases with V|⟨V,YG,YF,YI,YH,YK⟩
      ·linarith only[C,J,M,S,Q,O,d,yn,ya,A,l,K,E,F,N,R,j,V]
      ·linarith only[h.q.he.2,S,W,o,V,YG]
     ·linarith only[C,J,M,D,B,Q,O,d,n,A,l,K,E,F,N,R,j]
     ·linarith only[C,J,M,D,B,Q,O,d,n,A,l,K,E,F,N,R,j]
    ·rcases h.ubv high with ⟨N,R⟩|⟨N,R,o,j⟩|⟨N,R,o,j⟩|⟨N,R,o,j,YC⟩|⟨N,R,o,j,YC⟩
     ·linarith only[C,J,M,D,Q,O,h.pay.floor,av,yn,ya,n,A,W,l,K,F,U,R]
     ·linarith only[C,J,M,D,B,Q,O,d,n,A,W,K,F,U,N,R,j]
     ·linarith only[C,J,M,S,Q,O,d,n,W,high.w5,l,K,F,U,N,R,j]
     ·linarith only[C,J,M,D,B,Q,O,d,n,A,l,K,F,U,N,R,j]
     ·linarith only[C,J,M,D,B,Q,O,d,n,A,l,K,F,U,N,R,j]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,ubL,ubM] at y
   linarith only[J,M,D,S,Q,m,O,I,f,un,av,A,W,l,K,YB,y]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,ubL,ubM] at y
   linarith only[J,M,D,S,Q,m,O,I,f,un,av,cm,A,W,l,K,y]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,ubL,ubM] at y
   linarith only[J,M,D,S,Q,m,O,I,f,un,av,cm,A,W,l,YB,y]
end ProximityPrize.SubmissionBinaryLower.ube.ubf
end
namespace ProximityPrize.SubmissionBinaryLower.uga.Frame
open Lean (RArray)
open FQ RationalRows ube.ubf
set_option maxRecDepth 25000
set_option maxHeartbeats 240000000
theorem LF6191 (z:Site74) (pay:∀ (d:Line53),ub6 .p 512 d → 0≤T0 512 z d):F6191 z:=by
 have h:=pay ⟨35563611,24194248,-30864034,5972409,18959802,-24932071,-6081609,0,4000000010,83738032,627115,4256357,-8962075,14891,354062,643842,935737⟩ ⟨by decide,by decide,by decide,cast76xa488k0⟩
 dsimp only [F6191,holds,coords,R6191,qval,coord]
 norm_num [Line53.total,Line53.offset] at h
 linear_combination (2:ℚ)/1*h
end ProximityPrize.SubmissionBinaryLower.uga.Frame

section
set_option maxHeartbeats 95000000
set_option maxRecDepth 7600
namespace ProximityPrize.SubmissionBinaryLower.ube.ubf
theorem cast76xu620k5:EvenRules53 256 ⟨91179914,74523483,-114344306,32576208,24596070,-57172138,-32771126,5000571,8370095,65834332,0,20063341,120,0,0,0,0⟩:=by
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
  rcases cost with J|J|J
  ·rcases h.vCases with I|⟨I,YB,YA,l,g,n⟩
   ·rcases h.ucJ with ⟨M,F⟩|⟨M,F⟩|⟨M,F,L,S⟩|⟨M,F,L,S⟩|⟨M,F,L,S⟩|⟨M,F,L,S⟩|⟨M,F,L,S⟩
    ·linarith only[A,C,K,x,V,R,W,Q,U,J,I,M]
    ·rcases ubS h.q.hp (by decide) (0) with D|D
     ·rcases step53 i (0) with E|E
      ·linarith only[A,h.q.hv.1,h.q.hr,o,K,O,N,V,Q,J,D]
      ·rcases step53 k (-1) with f|f
       ·linarith only[A,h.q.hv.1,h.q.hr,h.q.hK,P,G,x,R,j,J,F,E]
       ·linarith only[A,h.q.hv.2,K,G,V,j,W,J,D,E,f]
     ·linarith only[A,B,C,o,P,O,N,R,J,I,F,D]
    ·rcases ubS h.q.hp (by decide) (0) with D|D
     ·linarith only[B,J,F,L,D]
     ·rcases ubS (show (a-a%2)%2=0 by omega) (by decide) (1) with E|E
      ·linarith only[A,C,K,O,N,R,U,J,I,F,D,E]
      ·linarith only[A,B,C,o,P,O,N,s,J,I,F,E]
    ·rcases ubS h.q.hp (by decide) (0) with D|D
     ·linarith only[B,J,F,L,D]
     ·rcases ubS (show (a-a%2)%2=0 by omega) (by decide) (1) with E|E
      ·linarith only[A,C,K,O,N,R,U,J,I,F,D,E]
      ·linarith only[A,B,C,K,P,O,N,Q,I,D,E]
    ·rcases ubS h.q.hp (by decide) (0) with D|D
     ·linarith only[B,J,F,L,D]
     ·rcases ubS (show (a-a%2)%2=0 by omega) (by decide) (1) with E|E
      ·linarith only[A,C,K,O,N,R,U,J,I,F,D,E]
      ·linarith only[A,B,C,o,P,O,N,J,I,D,E]
    ·rcases ubS h.q.hp (by decide) (0) with D|D
     ·linarith only[B,J,F,L,D]
     ·rcases ubS (show (a-a%2)%2=0 by omega) (by decide) (1) with E|E
      ·linarith only[A,C,K,O,N,R,U,J,I,F,D,E]
      ·linarith only[A,B,C,o,P,O,N,J,I,D,E]
    ·rcases ubS h.q.hp (by decide) (0) with D|D
     ·linarith only[B,J,F,L,D]
     ·rcases ubS (show (a-a%2)%2=0 by omega) (by decide) (1) with E|E
      ·linarith only[A,C,K,O,N,R,U,J,I,F,D,E]
      ·linarith only[A,B,C,K,P,O,N,s,Q,I,F,E]
   ·linarith only[A,C,K,P,G,V,j,d,J,I,n]
  ·linarith only[A,h.q.he.1,C,K,G,N,V,R,Q,U,hz.hw,J]
  ·linarith only[A,B,C,o,P,G,N,V,j,m,J]
 ·intro k r e w a H G c b v i p T u h lev hb0 I J hw
  norm_num[ubJ] at lev
  subst H
  obtain ⟨j,U,V,N,S,s,W,O,f,F,R,o,n,m⟩:=h.basics
  have A:=h.pay.pole.1
  have C:=h.q.hi
  have D:=h.q.hc
  have M:=h.q.hv.2
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  rcases h.vCases with L|⟨L,d,Q,P,x,K⟩
  ·rcases ubV hb0 (by decide) (0) with B|B
   ·linarith only[D,h.q.he.1,C,h.q.hr,h.q.hs,h.bi,A,O,F,I,L,B]
   ·linarith only[D,h.q.he.1,C,h.bi,h.so,A,N,F,I,hw,L,B]
  ·rcases ubV hb0 (by decide) (0) with B|B
   ·rcases step53 k (1) with E|E
    ·linarith only[D,C,M,h.bi,A,F,I,J,Q,P,K,E]
    ·linarith only[D,C,M,h.bi,h.so,A,F,I,J,K,B,E]
   ·linarith only[D,C,M,h.bi,h.so,A,F,I,J,hw,K,B]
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
  have hw:r+1≤w:=high.hw
  obtain ⟨lm,la,lb⟩:=h.peak high.toHigh53
  rcases h.vCases with V|⟨V,x,Z2,Z3,Z4,Z5⟩
  ·rcases ubV hb0 (by decide) (2) with M|M
   ·rcases ubS h.q.hp (by decide) (102) with D|D
    ·rcases step53 i (0) with F|F
     ·linarith only[L,R,W,A,U,m,cm,o,B,la,M,D,F]
     ·linarith only[L,W,S,A,U,m,cm,o,j,B,la,M,F]
    ·rcases h.bucket o with F|⟨F,g⟩|⟨F,g⟩|⟨F,g⟩
     ·rcases ubV hb0 (by decide) (1) with K|K
      ·linarith only[C,L,R,W,S,A,U,m,o,j,hw,B,K]
      ·rcases ubS (show (a-a%2)%2=0 by omega) (by decide) (0) with N|N
       ·linarith only[C,I,E,J,A,U,ay,B,V,D,F,K,N]
       ·linarith only[C,I,E,W,S,A,U,o,V,M,D,N]
     ·linarith only[L,R,W,S,A,U,m,j,hw,B,M,F,g]
     ·linarith only[L,P,R,W,S,hw,B,M,F]
     ·linarith only[L,P,R,W,S,hw,B,M,F]
   ·rcases h.bucket o with D|⟨D,n⟩|⟨D,n⟩|⟨D,n⟩
    ·rcases high.step66 (0) E I A with F|F|F
     ·rcases ubS h.q.hp (by decide) (85) with K|K
      ·rcases step53 i (0) with N|N
       ·rcases step53 e (0) with Q|Q
        ·linarith only[R,o,lm,K,N,Q]
        ·rcases step53 k (213) with O|O
         ·linarith only[B,lm,M,D,N,Q,O]
         ·linarith only[C,W,J,A,U,m,B,lm,V,D,K,Q,O]
       ·rcases ubS h.q.hp (by decide) (84) with Q|Q
        ·linarith only[l,L,P,R,o,lm,Q]
        ·rcases ubS (show (a-a%2)%2=0 by omega) (by decide) (0) with O|O
         ·linarith only[C,L,J,un,U,ay,j,B,M,D,N,Q,O]
         ·linarith only[l,L,P,ya,o,lm,K,O]
      ·rcases ubS (show (a-a%2)%2=0 by omega) (by decide) (0) with N|N
       ·linarith only[C,E,L,J,A,U,ay,j,B,M,D,K,N]
       ·rcases ubS (show (a-a%2)%2=0 by omega) (by decide) (1) with Q|Q
        ·rcases step53 i (0) with O|O
         ·rcases step53 k (213) with d|d
          ·linarith only[L,j,B,lm,M,D,O,d]
          ·rcases ubV hb0 (by decide) (3) with YA|YA
           ·linarith only[C,I,W,J,A,U,ay,B,V,D,N,d,YA]
           ·linarith only[C,I,J,A,U,V,D,F,K,N,O,YA]
         ·linarith only[C,L,J,A,U,ay,j,B,M,D,K,Q,O]
        ·rcases step53 i (0) with O|O
         ·rcases ubS h.q.hp (by decide) (86) with d|d
          ·linarith only[C,J,U,ya,B,s,V,M,D,F,Q,O,d]
          ·linarith only[C,I,J,A,U,ay,B,V,M,D,F,O,d]
         ·linarith only[C,P,J,A,U,ay,j,B,s,M,D,K,O]
     ·rcases ubS h.q.hp (by decide) (85) with K|K
      ·rcases step53 i (0) with N|N
       ·rcases step53 e (0) with Q|Q
        ·linarith only[R,o,lm,K,N,Q]
        ·rcases ubS h.q.hp (by decide) (84) with O|O
         ·linarith only[l,R,o,lm,N,O]
         ·linarith only[C,W,J,A,un,av,m,B,M,D,F,Q,O]
       ·linarith only[C,P,J,A,av,m,j,B,lm,M,D,F,N]
      ·linarith only[C,I,E,J,A,un,av,m,B,M,D,F,K]
     ·rcases ubS h.q.hp (by decide) (86) with K|K
      ·rcases ubS (show (a-a%2)%2=0 by omega) (by decide) (1) with N|N
       ·linarith only[ay,F,N]
       ·rcases step53 i (0) with Q|Q
        ·rcases step53 e (0) with O|O
         ·linarith only[o,lm,F,K,Q,O]
         ·linarith only[C,W,J,A,U,B,s,V,M,D,F,N,O]
        ·linarith only[C,P,J,A,U,j,B,s,M,D,F,N,Q]
      ·rcases high.step66 (1) E I A with N|N|N
       ·linarith only[C,E,J,A,U,ay,j,B,V,M,D,K,N]
       ·linarith only[C,I,E,J,A,U,ay,B,V,M,D,K,N]
       ·rcases ubS h.q.hp (by decide) (87) with Q|Q
        ·linarith only[C,J,A,U,ay,j,B,s,V,M,D,N,Q]
        ·linarith only[C,I,E,J,A,U,ay,B,s,V,M,D,Q]
    ·linarith only[I,E,J,S,A,U,m,B,f,lm,V,D,n]
    ·linarith only[I,E,J,S,A,U,m,cm,B,f,lm,V,D]
    ·linarith only[I,E,R,J,S,A,av,m,cm,B,lm,V,n]
  ·rcases ubV hb0 (by decide) (3) with M|M
   ·rcases ubV hb0 (by decide) (2) with D|D
    ·rcases ubS h.q.hp (by decide) (102) with F|F
     ·linarith only[l,o,B,x,Z3,D,F]
     ·rcases h.bucket o with K|⟨K,YB⟩|⟨K,YB⟩|⟨K,YB⟩
      ·linarith only[C,E,J,S,A,m,j,B,V,x,Z5,F,K]
      ·linarith only[hw,B,x,Z3,D,K]
      ·linarith only[hw,B,x,Z3,D,K]
      ·linarith only[hw,B,x,Z3,D,K]
    ·rcases h.bucket o with F|⟨F,g⟩|⟨F,g⟩|⟨F,g⟩
     ·rcases ubS h.q.hp (by decide) (85) with K|K
      ·linarith only[l,P,o,B,f,V,x,K]
      ·linarith only[C,E,J,A,m,j,B,V,x,Z5,D,F,K]
     ·linarith only[E,P,W,S,A,m,j,B,x,Z5,M,F,g]
     ·linarith only[hw,B,x,Z3,M,F]
     ·linarith only[hw,B,x,Z3,M,F]
   ·rcases h.bucket o with D|⟨D,n⟩|⟨D,n⟩|⟨D,n⟩
    ·linarith only[C,E,J,A,m,j,B,f,V,x,Z5,M,D]
    ·linarith only[E,J,S,A,m,j,B,f,V,x,Z5,D,n]
    ·rcases ubV hb0 (by decide) (7) with F|F
     ·linarith only[E,P,W,S,A,m,cm,j,B,x,Z5,D,F]
     ·linarith only[E,J,A,m,cm,j,B,f,V,x,Z5,D,F]
    ·linarith only[E,J,S,A,m,cm,j,B,f,V,x,Z5,n]
end ProximityPrize.SubmissionBinaryLower.ube.ubf
end
namespace ProximityPrize.SubmissionBinaryLower.uga.Frame
open Lean (RArray)
open FQ RationalRows ube.ubf
set_option maxRecDepth 25000
set_option maxHeartbeats 240000000
theorem LF6211 (z:Site74) (pay:∀ (d:Line53),ub6 .even 256 d → 0≤T0 256 z d):F6211 z:=by
 have h:=pay ⟨91179914,74523483,-114344306,32576208,24596070,-57172138,-32771126,5000571,8370095,65834332,0,20063341,120,0,0,0,0⟩ ⟨by decide,by decide,by decide,⟨by decide,by decide,cast76xu620k5⟩⟩
 dsimp only [F6211,holds,coords,R6211,qval,coord]
 norm_num [Line53.total,Line53.offset] at h
 linear_combination (2:ℚ)/2*h
end ProximityPrize.SubmissionBinaryLower.uga.Frame

section
set_option maxHeartbeats 95000000
set_option maxRecDepth 7600
namespace ProximityPrize.SubmissionBinaryLower.ube.ubf
theorem cast76xb488k4:Rules53 .p 512 ⟨31758742,25115104,-31204214,6376554,18879889,-25256303,-6073312,0,2169792,10,621835,3978689,-9069639,0,366086,733209,903666⟩:=by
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
  rcases cost with ⟨B,C,K,f⟩|⟨B,C,K,f,l⟩|⟨B,C⟩|⟨B,C,K⟩|⟨B,C⟩|⟨B,C,K⟩|⟨B,C,K⟩|⟨B,C⟩
  ·rcases h.vCases with O|⟨O,o,YB,YD,YK,YJ⟩
   ·rcases h.ucJ with ⟨R,j⟩|⟨R,j⟩|⟨R,j,YA,YC⟩|⟨R,j,YA,YC⟩|⟨R,j,YA,YC⟩|⟨R,j,YA,YC⟩|⟨R,j,YA,YC⟩
    ·rcases ubS h.modT (by decide) (0) with Q|Q
     ·linarith only[A,P,N,E,D,uk,s,B,C,K,f,O,R,Q]
     ·linarith only[A,V,E,D,re,un,ue,S,B,C,K,f,O,Q]
    ·rcases step53 i (0) with Q|Q
     ·linarith only[A,h.q.hK,h.b0,E,D,re,g,S,B,C,K,f,O,R]
     ·rcases step53 k (-1) with m|m
      ·linarith only[A,G,V,YE,D,M,uk,ez,B,C,K,f,Q,m]
      ·linarith only[A,U,V,E,D,g,ez,B,C,K,f,R,Q,m]
    ·linarith only[A,P,N,E,D,g,S,B,C,K,f,O,R,j,YA]
    ·linarith only[A,P,N,E,D,g,S,B,C,K,f,O,R,j,YA]
    ·linarith only[A,P,N,E,D,g,S,B,C,K,f,O,R,j,YA]
    ·linarith only[A,G,E,D,g,ez,S,B,C,K,f,R,j,YA,YC]
    ·linarith only[A,G,E,YE,g,ez,S,B,C,K,f,R,j,YA,YC]
   ·linarith only[A,N,E,D,M,un,ez,s,kz,B,C,K,f,O]
  ·rcases h.ucJ with ⟨O,o⟩|⟨O,o⟩|⟨O,o,YB,YD⟩|⟨O,o,YB,YD⟩|⟨O,o,YB,YD⟩|⟨O,o,YB,YD⟩|⟨O,o,YB,YD⟩
   ·linarith only[A,J,N,E,D,un,ue,s,S,B,C,K,l,O]
   ·rcases step53 i (0) with R|R
    ·linarith only[A,G,h.b0,E,YE,D,un,g,s,S,B,C,K,l]
    ·linarith only[A,G,V,E,YE,D,g,ez,B,C,K,l,O,R]
   ·linarith only[A,P,N,E,D,g,ez,S,B,C,K,l,O,o,YB]
   ·linarith only[A,P,N,E,D,g,ez,S,B,C,K,l,O,o,YB]
   ·linarith only[A,P,N,E,D,g,ez,S,B,C,K,l,O,o,YB]
   ·linarith only[A,G,E,D,g,ez,S,B,C,K,l,O,o,YB,YD]
   ·linarith only[A,G,E,YE,g,ez,S,B,C,K,l,O,o,YB,YD]
  ·rcases h.noGPay with O|⟨O,o⟩|O
   ·linarith only[J,G,U,h.b0,YE,az,hz.hw,B,O]
   ·linarith only[A,F,I,J,G,U,V,E,h.pay.floor,av,s,S,B,C,o]
   ·rcases h.vCases with R|⟨R,j,YA,YC,YH,YI⟩
    ·rcases h.ucJ with ⟨Q,n⟩|⟨Q,n⟩|⟨Q,n,x,W⟩|⟨Q,n,x,W⟩|⟨Q,n,x,W⟩|⟨Q,n,x,W⟩|⟨Q,n,x,W⟩
     ·linarith only[A,F,I,J,G,U,E,av,s,S,az,B,C,O,n]
     ·linarith only[A,F,I,P,E,d,re,g,ez,B,C,O,R,Q,n]
     ·linarith only[A,F,I,J,G,U,V,E,d,g,S,B,C,Q,W]
     ·linarith only[A,F,I,P,E,d,re,g,ez,S,B,C,R,Q,W]
     ·linarith only[A,F,I,G,U,V,E,g,ez,S,B,C,Q,x,W]
     ·rcases h.zero67 with m|m|m|⟨m,YG⟩|m|m|m
      ·linarith only[Q,m]
      ·linarith only[n,m]
      ·linarith only[A,F,I,J,G,U,V,E,d,g,S,B,C,Q,m]
      ·linarith only[A,F,I,V,E,d,g,ez,S,B,C,R,Q,m,YG]
      ·linarith only[A,F,I,V,E,g,ez,S,hz.hw,B,C,R,Q,W,m]
      ·linarith only[A,F,I,V,E,d,g,ez,S,hz.hw,B,C,R,Q,m]
      ·linarith only[A,F,I,V,E,d,g,ez,S,hz.hw,B,C,R,Q,m]
     ·linarith only[A,F,I,P,E,d,un,g,ue,ez,S,B,C,R,W]
    ·rcases h.ucJ with ⟨Q,n⟩|⟨Q,n⟩|⟨Q,n,x,W⟩|⟨Q,n,x,W⟩|⟨Q,n,x,W⟩|⟨Q,n,x,W⟩|⟨Q,n,x,W⟩
     ·linarith only[YH,Q]
     ·linarith only[A,F,I,J,N,E,M,un,s,B,C,O,R,j,n]
     ·linarith only[A,F,I,J,N,E,M,un,s,B,C,R,j,x,W]
     ·linarith only[A,F,I,J,N,E,M,un,s,B,C,R,j,x,W]
     ·linarith only[A,F,I,J,N,E,M,un,s,B,C,R,j,x,W]
     ·linarith only[A,F,I,J,N,E,M,un,s,B,C,O,R,j,W]
     ·linarith only[A,F,I,J,N,E,M,un,s,B,C,R,j,x,W]
  ·linarith only[A,F,I,J,G,U,E,h.pay.floor,um,rb,s,S,az,B,K]
  ·rcases h.noGPay with O|⟨O,o⟩|O
   ·linarith only[J,G,U,h.b0,YE,az,hz.hw,B,O]
   ·linarith only[A,F,I,J,G,U,V,E,h.pay.floor,av,s,S,B,C,o]
   ·linarith only[A,F,I,J,G,U,V,E,M,g,av,S,B,C,O]
  ·linarith only[A,F,P,N,E,YE,D,g,uk,ez,YF,B,C,K]
  ·linarith only[A,F,I,P,N,E,YE,D,g,uk,ez,YF,B,K]
  ·linarith only[A,F,I,P,N,E,YE,D,g,uk,ez,YF,B,C]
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
  rcases ucN cost hp with ⟨E,B⟩|⟨E,B,I⟩|⟨E,B,I⟩|⟨E,B⟩
  ·rcases hf with D|D
   ·linarith only[K,F,A,J,n,h.q.hK,W,Q,C,M,R,N,O,B,D]
   ·linarith only[K,F,A,J,h.q.hv.1,h.b0,Q,C,U,S,f,j,N,O,E,B,D]
  ·rcases h.cash67 with D|⟨D,V⟩
   ·linarith only[K,F,A,J,W,Q,C,m,U,R,N,gr,her,B,I]
   ·rcases hf with P|P
    ·linarith only[K,F,A,J,W,Q,C,R,S,N,O,B,I,D,V,P]
    ·linarith only[K,F,A,J,h.q.hv.1,h.b0,Q,C,S,f,j,N,O,B,I,D,P]
  ·rcases hf with D|D
   ·linarith only[F,A,J,n,W,Q,C,M,R,N,O,E,B,I,D]
   ·linarith only[F,A,J,W,Q,C,M,m,S,N,O,her,E,B,I,D]
  ·linarith only[K,F,A,n,h.b0,W,h.pay.floor,U,R,S,N,hw,gr,her,E,B]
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
  have rv:2*v≤r:=by have :=h.q.hv;have :=h.q.hr;by_cases t:v=1<;>[have :=hv t;skip]<;>omega
  obtain ⟨M,nu,lmu,xmu,nuq,rest,eqn⟩:=cost
  rcases h.step U with J|J
  ·specialize eqn J
   simp only[Mode53.spec,ubL,ubM] at eqn
   rcases eqn with ⟨E,K⟩|⟨E,K,N,Q⟩|⟨E,K,N,Q⟩|⟨E,K,N⟩
   ·rcases nu with I|I
    ·linarith only[F,C,D,S,P,O,B,A,f,m,n,U,hs,hL,hX,E,K,I]
    ·linarith only[F,C,D,R,P,O,B,A,W,U,hs,hL,hX,E,K,I]
   ·rcases nu with I|I
    ·linarith only[F,C,D,S,P,O,B,A,f,m,n,U,hs,E,K,N,Q,I]
    ·linarith only[F,C,D,R,P,O,B,A,W,U,hs,E,K,N,Q,I]
   ·rcases nu with I|I
    ·linarith only[F,C,D,S,P,O,B,A,f,m,n,U,hs,E,K,N,Q,I]
    ·linarith only[F,C,D,R,P,O,B,A,W,U,hs,E,K,N,Q,I]
   ·rcases nu with I|I
    ·linarith only[F,C,D,P,O,B,A,g,f,o,hs,rv,lmu,xmu,J,N,I]
    ·rcases uca nuq with j|⟨j,YE⟩
     ·linarith only[F,C,D,R,P,O,B,A,W,hs,J,E,K,N,I,j]
     ·rcases h.vCases with V|⟨V,YD,YC,YB,YA,s⟩
      ·linarith only[F,C,D,P,O,B,A,l,o,hs,J,E,K,N,V]
      ·linarith only[F,C,D,P,O,B,A,hs,rv,J,E,K,N,V,s]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,ubL,ubM] at y
   rcases nu with E|E
   ·linarith only[C,D,S,P,O,B,A,f,m,n,x,hs,hX,lmu,xmu,J,y,E]
   ·linarith only[C,D,P,O,B,d,W,o,x,hs,rv,lmu,xmu,J,y,E]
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
  have hw:r+1≤w:=high.hw
  obtain ⟨g,la,lb⟩:=h.peak high
  obtain ⟨rest,hb2,hb3,one,se⟩:=cost
  rcases h.bucket hg with K|⟨K,YA⟩|⟨K,YA⟩|⟨K,YA⟩
  ·specialize one K
   simp only[Main,Mode53.spec,ubL,ubM] at one
   rcases one with ⟨I,F,Q,YE⟩|⟨I,F,Q⟩|⟨I,F,Q⟩|⟨I,F⟩|⟨I,F,Q,YE⟩|⟨I,F,Q⟩|⟨I,F,Q,_⟩|⟨I,F⟩
   ·linarith only[C,E,h.q.ha,l,YI,hg,hw,B,I]
   ·linarith only[C,E,h.q.ha,l,YI,hg,hw,B,I]
   ·linarith only[D,J,A,C,l,N,O,n,av,hg,hw,B,la,I,F,Q]
   ·linarith only[D,M,J,A,f,C,l,N,O,n,av,hg,B,la,I,F]
   ·rcases ubS h.q.hp (by decide) (204) with U|U
    ·linarith only[D,A,C,l,N,O,n,av,hg,B,la,I,F,Q,YE,U]
    ·linarith only[D,A,f,l,YI,N,O,av,hg,B,la,I,F,Q,YE,U]
   ·rcases ubS h.q.hp (by decide) (178) with U|U
    ·linarith only[A,C,E,h.q.ha,l,YI,hg,B,I,U]
    ·rcases ubS h.q.hp (by decide) (179) with S|S
     ·rcases h.vCases with W|⟨W,V,o,j,YG,YP⟩
      ·rcases h.cash67 with YF|⟨YF,YO⟩
       ·rcases ubS (show (a-a%2)%2=0 by omega) (by decide) (0) with YJ|YJ
        ·linarith only[D,M,A,f,R,YI,N,n,K,I,F,Q,U,W,YF]
        ·linarith only[D,M,A,C,l,YI,N,n,ya,hg,B,I,F,Q,S,YF,YJ]
       ·linarith only[D,M,A,f,R,YI,N,av,B,K,I,F,Q,U,W,YF]
      ·linarith only[A,hg,B,I,S,V,j]
     ·linarith only[D,M,A,f,E,R,YI,N,O,uv,K,I,F,Q,S]
   ·rcases h.ubv high with ⟨U,s⟩|⟨U,s,YC,d⟩|⟨U,s,YC,d⟩|⟨U,s,YC,d,YL⟩|⟨U,s,YC,d,YL⟩
    ·linarith only[D,J,A,C,E,R,h.pay.floor,av,B,P,g,K,I,F,Q,s]
    ·linarith only[D,J,A,C,E,R,n,B,P,K,I,F,Q,U,YC,d]
    ·rcases h.vCases with S|⟨S,m,YB,x,YH,YK⟩
     ·linarith only[D,J,A,R,n,yn,ya,B,g,K,I,F,Q,U,s,d,S]
     ·linarith only[A,f,P,YC,S,m]
    ·linarith only[D,J,C,E,R,n,ie,B,g,K,I,F,Q,U,s,d]
    ·linarith only[D,J,A,C,R,n,ie,B,g,K,I,F,Q,U,s,d]
   ·rcases se K I with ⟨U,s⟩|U
    ·simp only at s
     rcases h.vCases with S|⟨S,m,YB,x,YH,YK⟩
     ·rcases h.ubv high with ⟨W,V⟩|⟨W,V,o,j⟩|⟨W,V,o,j⟩|⟨W,V,o,j,YG⟩|⟨W,V,o,j,YG⟩
      ·linarith only[D,M,J,A,C,E,R,h.pay.floor,av,B,P,g,K,I,F,V]
      ·linarith only[D,M,J,A,C,R,n,B,P,K,I,F,W,V,o,j]
      ·linarith only[D,M,J,A,R,n,yn,ya,B,g,K,I,F,S,W,V,j]
      ·linarith only[D,M,J,C,E,R,n,ie,B,g,K,I,F,W,V,j]
      ·linarith only[D,M,J,C,E,R,n,ie,B,g,K,I,F,W,V,j]
     ·rcases h.ubv high with ⟨W,V⟩|⟨W,V,o,j⟩|⟨W,V,o,j⟩|⟨W,V,o,j,YG⟩|⟨W,V,o,j,YG⟩
      ·linarith only[YH,W]
      ·linarith only[D,M,J,A,E,R,O,B,P,K,I,F,S,m,YK,j]
      ·linarith only[A,f,P,S,m,o]
      ·linarith only[ie,P,S,m,V]
      ·linarith only[ie,P,S,m,V]
    ·rcases h.ubv high with ⟨S,m⟩|⟨S,m,YB,x⟩|⟨S,m,YB,x⟩|⟨S,m,YB,x,YH⟩|⟨S,m,YB,x,YH⟩
     ·linarith only[D,M,J,A,C,E,R,h.pay.floor,av,B,P,g,K,F,U,m]
     ·linarith only[D,M,J,A,C,E,R,n,B,P,K,F,U,S,YB,x]
     ·linarith only[D,M,J,A,E,R,n,uv,B,P,high.w5,K,F,U,S,x]
     ·linarith only[D,M,J,C,E,R,n,ie,B,g,K,F,U,S,m,x]
     ·linarith only[D,M,J,C,E,R,n,ie,B,g,K,F,U,S,m,x]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,ubL,ubM] at y
   linarith only[M,J,A,f,R,N,O,n,av,B,P,g,la,K,YA,y]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,ubL,ubM] at y
   rcases hb3 K with YD|⟨YD,YN,YM⟩|YD
   ·linarith only[M,J,A,f,C,l,N,O,n,av,cm,B,la,K,y,YD]
   ·linarith only[A,f,C,l,N,O,n,av,cm,B,la,K,y,YD,YN,YM]
   ·linarith only[M,J,A,C,E,R,h.pay.floor,n,av,cm,B,P,g,K,y,YD]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,ubL,ubM] at y
   linarith only[M,J,A,f,R,N,un,n,av,cm,B,P,g,la,YA,y]
end ProximityPrize.SubmissionBinaryLower.ube.ubf
end
namespace ProximityPrize.SubmissionBinaryLower.uga.Frame
open Lean (RArray)
open FQ RationalRows ube.ubf
set_option maxRecDepth 25000
set_option maxHeartbeats 240000000
theorem LF6230 (z:Site74) (pay:∀ (d:Line53),ub6 .p 512 d → 0≤T0 512 z d):F6230 z:=by
 have h:=pay ⟨31758742,25115104,-31204214,6376554,18879889,-25256303,-6073312,0,2169792,10,621835,3978689,-9069639,0,366086,733209,903666⟩ ⟨by decide,by decide,by decide,cast76xb488k4⟩
 dsimp only [F6230,holds,coords,R6230,qval,coord]
 norm_num [Line53.total,Line53.offset] at h
 linear_combination (2:ℚ)/1*h
end ProximityPrize.SubmissionBinaryLower.uga.Frame

section
set_option maxHeartbeats 95000000
set_option maxRecDepth 7600
namespace ProximityPrize.SubmissionBinaryLower.ube.ubf
theorem cast76xb165k0:Rules53 .f 64 ⟨30941550,23941187,-28879511,5220770,18197343,-23417973,-1292982,0,8334011,40322300,562162,1986871,-13000502,0,846118,0,320538⟩:=by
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
  rcases cost with ⟨F,D,YI,o⟩|⟨F,D⟩|⟨tn71,D⟩
  ·rcases h.ucJ with ⟨W,x⟩|⟨W,x⟩|⟨W,x,YB,YC⟩|⟨W,x,YB,YC⟩|⟨W,x,YB,YC⟩|⟨W,x,YB,YC⟩|⟨W,x,YB,YC⟩
   ·linarith only[A,S,E,h.so,Q,un,ue,V,O,F,D,o,W]
   ·rcases ubS (show (a-a%2)%2=0 by omega) (by decide) (0) with N|N
    ·rcases step53 i (0) with P|P
     ·linarith only[A,C,h.q.hK,h.b0,E,Q,un,U,V,O,F,D,o]
     ·rcases step53 k (-1) with I|I
      ·linarith only[A,C,J,h.so,Q,l,uk,n,F,D,o,P,I]
      ·linarith only[A,K,J,E,Q,U,n,F,D,o,W,P,I]
    ·rcases step53 e (0) with P|P
     ·linarith only[A,S,E,Q,G,un,U,ya,V,O,kz,D,o,N,P]
     ·linarith only[A,S,E,Q,re,U,n,O,F,D,o,W,P]
   ·linarith only[A,f,S,E,Q,U,n,O,F,D,o,W,x,YB]
   ·linarith only[A,f,S,E,Q,U,n,O,F,D,o,W,x,YB]
   ·linarith only[A,f,S,E,Q,U,n,O,F,D,o,W,x,YB]
   ·linarith only[A,f,S,E,U,n,O,F,D,o,W,x,YB,YC]
   ·linarith only[A,f,C,E,U,n,O,F,D,o,W,x,YB,YC]
  ·rcases h.noGPay with W|⟨W,x⟩|W
   ·linarith only[A,B,M,C,K,E,Q,um,U,O,az,F,D,W]
   ·rcases h.cash67 with N|⟨N,j⟩
    ·linarith only[W,N]
    ·linarith only[A,B,M,S,C,J,E,h.pay.floor,ur,O,az,F,D,j]
   ·rcases h.ucJ with ⟨N,j⟩|⟨N,j⟩|⟨N,j,g,m⟩|⟨N,j,g,m⟩|⟨N,j,g,m⟩|⟨N,j,g,m⟩|⟨N,j,g,m⟩
    ·rcases h.cash67 with P|⟨P,d⟩
     ·linarith only[N,P]
     ·linarith only[A,B,C,J,E,ur,ue,O,az,hz.hw,F,D,W,d]
    ·linarith only[A,B,f,C,E,G,un,U,n,V,F,D,W,j]
    ·rcases h.ucM with P|P|P|P|⟨P,d⟩|P|P|P
     ·linarith only[N,P]
     ·linarith only[j,P]
     ·linarith only[A,B,S,C,E,un,U,V,O,hz.hw,F,D,m,P]
     ·linarith only[A,B,M,E,G,U,n,V,O,hz.hw,F,D,N,P]
     ·linarith only[A,B,C,K,E,G,un,U,V,O,hz.hw,F,D,d]
     ·linarith only[A,B,M,K,E,un,U,V,O,hz.hw,F,D,g,P]
     ·linarith only[A,B,C,K,E,G,un,U,V,O,hz.hw,F,D,P]
     ·linarith only[A,B,C,K,E,G,un,U,V,O,hz.hw,F,D,P]
    ·rcases h.vCases with P|⟨P,d,YM,YL,YK,YJ⟩
     ·rcases h.zero67 with I|I|I|⟨I,s⟩|I|I|I
      ·linarith only[N,I]
      ·linarith only[j,I]
      ·rcases h.ucM with R|R|R|R|⟨R,YA⟩|R|R|R
       ·linarith only[N,R]
       ·linarith only[j,R]
       ·linarith only[A,B,M,S,C,J,E,U,O,F,D,N,I,R]
       ·linarith only[A,B,M,C,K,J,E,G,U,O,F,D,N,R]
       ·linarith only[A,B,K,J,E,G,re,U,O,F,D,N,P,YA]
       ·linarith only[A,B,E,re,U,O,hz.hw,F,D,N,g,m,P,R]
       ·linarith only[A,B,K,J,E,G,re,U,O,F,D,N,P,R]
       ·linarith only[A,B,C,K,J,E,G,re,U,O,F,D,N,R]
      ·rcases h.ucM with R|R|R|R|⟨R,YA⟩|R|R|R
       ·linarith only[N,R]
       ·linarith only[j,R]
       ·linarith only[A,B,S,J,E,re,U,O,F,D,N,P,s,R]
       ·linarith only[A,B,M,C,K,J,E,G,U,O,F,D,N,R]
       ·linarith only[A,B,M,K,E,G,re,U,O,F,D,N,P,YA]
       ·linarith only[A,B,M,E,re,U,hz.hw,F,D,N,g,P,I,R]
       ·linarith only[A,B,K,E,G,re,U,n,hz.hw,F,D,N,P,R]
       ·linarith only[A,B,C,K,J,E,G,U,n,O,F,D,N,R]
      ·linarith only[A,B,S,E,re,U,O,hz.hw,F,D,N,m,P,I]
      ·rcases h.ucM with R|R|R|R|⟨R,YA⟩|R|R|R
       ·linarith only[N,R]
       ·linarith only[j,R]
       ·linarith only[A,B,J,E,re,U,O,F,D,N,m,P,I,R]
       ·linarith only[A,B,M,C,K,J,E,G,U,O,F,D,N,R]
       ·linarith only[A,B,E,G,re,U,n,O,hz.hw,F,D,N,P,YA]
       ·linarith only[A,B,E,re,U,O,hz.hw,F,D,N,g,m,P,R]
       ·linarith only[A,B,K,E,G,re,U,n,hz.hw,F,D,N,P,R]
       ·linarith only[A,B,C,K,J,E,G,U,n,O,F,D,N,R]
      ·linarith only[A,B,C,K,J,E,G,U,n,O,F,D,N,I]
     ·linarith only[A,B,M,S,E,l,un,V,F,D,g,m,P,d]
    ·linarith only[A,B,C,J,E,re,U,n,O,F,D,N,g,m]
    ·rcases h.zero67 with P|P|P|⟨P,d⟩|P|P|P
     ·linarith only[N,P]
     ·linarith only[j,P]
     ·rcases h.ucM with I|I|I|I|⟨I,s⟩|I|I|I
      ·linarith only[N,I]
      ·linarith only[j,I]
      ·linarith only[A,B,M,S,C,J,E,U,O,F,D,N,P,I]
      ·linarith only[A,B,M,E,G,U,n,V,O,hz.hw,F,D,N,I]
      ·linarith only[A,B,M,C,E,G,un,U,n,V,O,F,D,s]
      ·linarith only[A,B,M,C,J,E,U,n,O,F,D,N,m,I]
      ·linarith only[A,B,M,C,E,G,un,U,n,V,O,F,D,I]
      ·linarith only[A,B,M,C,J,E,G,U,n,O,F,D,N,I]
     ·rcases h.ucM with I|I|I|I|⟨I,s⟩|I|I|I
      ·linarith only[N,I]
      ·linarith only[j,I]
      ·linarith only[A,B,S,C,J,E,U,V,O,F,D,N,d,I]
      ·linarith only[A,B,M,C,E,G,U,n,V,O,F,D,N,I]
      ·linarith only[A,B,M,J,E,G,U,n,V,O,F,D,N,s]
      ·linarith only[A,B,M,J,E,U,n,O,hz.hw,F,D,N,m,I]
      ·linarith only[A,B,C,K,J,E,G,U,V,O,F,D,N,I]
      ·linarith only[A,B,M,C,J,E,G,U,n,O,F,D,N,I]
     ·linarith only[A,B,M,K,J,E,U,O,hz.hw,F,D,N,m,P]
     ·rcases h.ucM with I|I|I|I|⟨I,s⟩|I|I|I
      ·linarith only[N,I]
      ·linarith only[j,I]
      ·linarith only[A,B,M,J,E,U,V,O,F,D,N,m,P,I]
      ·linarith only[A,B,M,C,E,G,U,n,V,O,F,D,N,I]
      ·linarith only[A,B,C,K,J,E,G,U,V,O,F,D,N,s]
      ·linarith only[A,B,M,C,K,J,E,U,O,F,D,N,m,I]
      ·linarith only[A,B,C,K,J,E,G,U,V,O,F,D,N,I]
      ·linarith only[A,B,C,K,J,E,G,U,n,O,F,D,N,I]
     ·linarith only[A,B,C,K,J,E,G,U,n,O,F,D,N,P]
    ·rcases h.zero67 with P|P|P|⟨P,d⟩|P|P|P
     ·linarith only[N,P]
     ·linarith only[j,P]
     ·rcases h.ucM with I|I|I|I|⟨I,s⟩|I|I|I
      ·linarith only[N,I]
      ·linarith only[j,I]
      ·linarith only[A,B,M,S,C,J,E,U,O,F,D,N,P,I]
      ·linarith only[A,B,M,E,G,U,n,V,O,hz.hw,F,D,N,I]
      ·linarith only[A,B,C,J,E,G,un,U,V,O,F,D,I,s]
      ·linarith only[A,B,M,E,un,U,n,V,O,hz.hw,F,D,m,I]
      ·linarith only[A,B,K,J,E,G,re,U,V,O,F,D,N,I]
      ·linarith only[A,B,M,C,J,E,G,U,n,O,F,D,N,I]
     ·rcases h.ucM with I|I|I|I|⟨I,s⟩|I|I|I
      ·linarith only[N,I]
      ·linarith only[j,I]
      ·linarith only[A,B,S,C,J,E,U,V,O,F,D,N,d,I]
      ·linarith only[A,B,M,K,J,E,G,U,O,hz.hw,F,D,N,I]
      ·linarith only[A,B,C,K,J,E,G,U,V,O,F,D,N,s]
      ·linarith only[A,B,M,J,E,U,n,O,hz.hw,F,D,N,m,I]
      ·linarith only[A,B,C,K,J,E,G,U,V,O,F,D,N,I]
      ·linarith only[A,B,M,C,J,E,G,U,n,O,F,D,N,I]
     ·linarith only[A,B,C,K,J,E,U,O,hz.hw,F,D,N,m,P]
     ·rcases h.ucM with I|I|I|I|⟨I,s⟩|I|I|I
      ·linarith only[N,I]
      ·linarith only[j,I]
      ·linarith only[A,B,C,J,E,U,V,O,F,D,N,m,P,I]
      ·linarith only[A,B,M,C,K,J,E,G,U,O,F,D,N,I]
      ·linarith only[A,B,C,K,J,E,G,U,V,O,F,D,N,s]
      ·linarith only[A,B,C,K,J,E,U,O,hz.hw,F,D,N,m,I]
      ·linarith only[A,B,C,K,J,E,G,U,V,O,F,D,N,I]
      ·linarith only[A,B,C,K,J,E,G,U,n,O,F,D,N,I]
     ·linarith only[A,B,C,K,J,E,G,U,n,O,F,D,N,P]
  ·have tf:4*(k-r+w)≤ -64:=by omega
   rcases ubS h.q.hp (by decide) (7) with W|W
   ·linarith only[C,n,YD,tf,W]
   ·rcases h.cash67 with N|⟨N,j⟩
    ·rcases ubV hb0 (by decide) (-2) with P|P
     ·linarith only[A,B,f,h.b0,E,h.so,Q,U,n,YD,D,N,P]
     ·rcases h.neg hz with I|⟨I,s⟩
      ·rcases h.vCases with R|⟨R,YA,YF,YH,YG,YE⟩
       ·linarith only[A,B,f,S,E,h.so,Q,U,D,W,N,P,R]
       ·linarith only[A,B,S,E,Q,l,n,kz,D,tf,I,R,YE]
      ·rcases h.vCases with R|⟨R,YA,YF,YH,YG,YE⟩
       ·linarith only[A,B,S,E,Q,U,YD,D,W,N,P,I,R]
       ·linarith only[A,B,S,E,Q,l,n,D,tf,I,s,R,YE]
    ·rcases h.neg hz with P|⟨P,d⟩
     ·rcases ubV hb0 (by decide) (-2) with I|I
      ·linarith only[A,B,f,S,E,h.so,Q,uk,n,D,N,P,I]
      ·rcases h.fix with R|⟨R,YA,YF⟩
       ·linarith only[N,R]
       ·linarith only[A,B,f,S,E,Q,av,uk,D,W,N,j,I,YA]
     ·linarith only[A,B,f,S,C,E,Q,um,av,D,W,j,P,d]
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
    ·linarith only[F,U,E,h.bi,h.so,B,h.pay.pole.1,S,P,Q,J,I,M,A,K,D]
    ·linarith only[F,E,h.bi,h.so,B,R,O,N,J,I,M,C,A,D]
   ·rcases more (by omega) with D|D
    ·linarith only[F,U,E,h.q.hv.1,h.bi,h.so,B,h.pay.pole.1,S,P,Q,J,I,C,A,D]
    ·linarith only[F,E,h.bi,h.so,B,R,O,N,J,I,M,C,A,D]
  ·linarith only[F,U,E,h.bi,h.so,B,O,N,J,I,M,gr,C,A]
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
  have rv:2*v≤r:=by have :=h.q.hv;have :=h.q.hr;by_cases t:v=1<;>[have :=hv t;skip]<;>omega
  obtain ⟨M,nu,lmu,xmu,nuq,rest,eqn⟩:=cost
  rcases h.step V with K|K
  ·specialize eqn K
   simp only[Mode53.spec,ubL,ubM] at eqn
   rcases eqn with ⟨F,O⟩|⟨F,O,U,R⟩|⟨F,O,U,R⟩|⟨F,O,U⟩
   ·rcases nu with D|D
    ·linarith only[E,I,C,W,N,J,A,B,s,o,f,V,hk,hL,F,O,D]
    ·linarith only[E,I,C,N,J,A,m,x,V,S,hk,hL,F,O,D]
   ·rcases nu with D|D
    ·linarith only[E,I,C,W,N,J,A,B,s,o,f,V,hk,F,O,R,D]
    ·linarith only[E,I,C,N,J,A,m,x,V,S,hk,F,O,R,D]
   ·rcases nu with D|D
    ·linarith only[E,I,C,W,N,J,A,B,s,o,f,V,hk,F,O,R,D]
    ·rcases h.cash67 with P|⟨P,YB⟩
     ·rcases h.vCases with Q|⟨Q,YG,YF,YE,YD,YA⟩
      ·linarith only[E,I,C,N,J,A,m,V,hk,F,O,R,D,P,Q]
      ·rcases ubS h.q.hp (by decide) (15) with j|j
       ·linarith only[h.q.he.2,h.q.hv.2,V,F,D,Q,j]
       ·linarith only[E,C,N,J,A,B,S,hk,K,O,R,Q,YA,j]
     ·rcases step53 k (10) with Q|Q
      ·linarith only[E,W,h.b0,J,A,um,V,S,hk,F,O,R,D,P,Q]
      ·linarith only[E,C,N,J,A,x,s,V,S,hk,F,O,R,D,YB,Q]
   ·rcases nu with D|D
    ·linarith only[E,I,C,N,J,A,B,g,n,o,f,S,hk,lmu,K,U,D]
    ·rcases ubS (show (a-a%2)%2=0 by omega) (by decide) (0) with P|P
     ·linarith only[E,C,h.q.hr,N,J,A,B,n,l,S,hk,K,F,U]
     ·linarith only[E,C,N,J,A,h.limit,m,n,l,f,S,hk,K,F,U,P]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,ubL,ubM] at y
   rcases nu with F|F
   ·linarith only[I,C,N,J,A,B,g,s,n,o,f,d,hs,lmu,K,y,F]
   ·rcases uca nuq with D|⟨D,YC⟩
    ·linarith only[C,N,J,A,um,m,x,d,S,hk,lmu,K,y,F,D]
    ·rcases ubS (show (a-a%2)%2=0 by omega) (by decide) (0) with P|P
     ·linarith only[C,N,J,A,B,g,n,d,S,hk,rv,K,y,F,D]
     ·linarith only[C,N,J,A,h.limit,m,n,l,f,d,S,hk,K,y,D,YC,P]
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
  have hw:r+1≤w:=high.hw
  obtain ⟨lm,la,lb⟩:=h.peak high
  obtain ⟨rest,hb2,hb3,one,se⟩:=cost
  rcases h.bucket hg with I|⟨I,YB⟩|⟨I,YB⟩|⟨I,YB⟩
  ·specialize one I
   simp only[Main,Mode53.spec,ubL,ubM] at one
   rcases one with ⟨F,O,R,YK⟩|⟨F,O,R⟩|⟨F,O,R⟩|⟨F,O⟩|⟨F,O,R,YK⟩|⟨F,O,R⟩|⟨F,O,R,_⟩|⟨F,O⟩
   ·linarith only[B,o,YO,g,V,hg,hw,A,F]
   ·linarith only[B,o,YO,g,V,hg,hw,A,F]
   ·linarith only[E,B,g,V,C,U,av,yn,ya,hg,x,hw,A,F,O,R]
   ·rcases ubS h.q.hp (by decide) (28) with S|S
    ·linarith only[E,K,m,B,g,V,C,U,av,yn,ya,hg,A,F,O,S]
    ·rcases h.cash67 with Q|⟨Q,d⟩
     ·rcases h.vCases with P|⟨P,l,YI,YS,YR,YV⟩
      ·rcases ubS (show (a-a%2)%2=0 by omega) (by decide) (0) with M|M
       ·rcases step53 k (35) with j|j
        ·linarith only[B,g,V,ay,x,A,I,F,S,M,j]
        ·linarith only[E,K,D,J,N,C,s,I,F,O,S,Q,P,j]
       ·linarith only[E,K,D,J,N,V,C,s,ya,hg,A,F,O,Q,P,M]
      ·rcases ubS (show (a-a%2)%2=0 by omega) (by decide) (0) with M|M
       ·linarith only[E,K,J,N,C,U,x,A,I,F,O,S,P,l,YV]
       ·linarith only[ya,l,M]
     ·rcases h.uCases with P|⟨P,l,YI,YS,YR⟩
      ·rcases ubS h.modT (by decide) (0) with M|M
       ·linarith only[Q,P,M]
       ·linarith only[E,K,D,J,N,V,C,x,I,F,O,S,P,M]
      ·linarith only[E,K,D,J,B,N,V,C,uv,hg,A,F,O,Q,YI]
   ·rcases ubS h.q.hp (by decide) (25) with S|S
    ·linarith only[E,B,g,V,C,U,av,yn,ya,hg,A,la,F,O,YK,S]
    ·linarith only[E,D,J,N,V,C,s,av,x,A,I,F,O,YK,S]
   ·rcases h.cash67 with S|⟨S,W⟩
    ·rcases ubS h.q.hp (by decide) (21) with Q|Q
     ·linarith only[m,B,o,YO,g,V,hg,A,F,Q]
     ·rcases ubS h.q.hp (by decide) (22) with P|P
      ·rcases step53 i (0) with M|M
       ·linarith only[E,K,B,g,C,un,s,av,hg,A,la,F,R,P,M]
       ·linarith only[E,K,B,N,V,C,s,x,I,F,R,S,Q,M]
      ·rcases ubS (show (a-a%2)%2=0 by omega) (by decide) (0) with M|M
       ·linarith only[E,K,D,J,N,C,s,ay,x,A,I,F,R,S,P,M]
       ·rcases h.vCases with j|⟨j,YJ,YP,YL,Yo,Yn⟩
        ·linarith only[E,K,D,J,N,V,C,s,ya,hg,A,F,R,S,M,j]
        ·linarith only[ya,M,YJ]
    ·rcases ubS h.q.hp (by decide) (22) with Q|Q
     ·rcases ubS h.modT (by decide) (0) with P|P
      ·linarith only[m,B,o,g,V,av,hg,A,F,S,Q,P]
      ·linarith only[E,K,B,g,V,C,av,yn,ya,hg,A,la,F,R,Q,P]
     ·rcases h.uCases with P|⟨P,l,YI,YS,YR⟩
      ·rcases ubS h.modT (by decide) (0) with M|M
       ·linarith only[S,P,M]
       ·linarith only[E,K,D,J,N,V,C,x,I,F,R,Q,P,M]
      ·rcases ubS h.q.hp (by decide) (23) with M|M
       ·linarith only[E,K,J,B,g,V,C,uv,hg,A,F,R,S,YI,M]
       ·linarith only[E,K,D,J,B,g,V,C,uv,A,I,F,R,W,M]
   ·rcases h.ubv high with ⟨S,W⟩|⟨S,W,YG,YA⟩|⟨S,W,YG,YA⟩|⟨S,W,YG,YA,Yj⟩|⟨S,W,YG,YA,Yj⟩
    ·rcases ubS h.q.hp (by decide) (21) with Q|Q
     ·rcases h.cash67 with P|⟨P,l⟩
      ·linarith only[S,P]
      ·linarith only[E,B,N,h.pay.floor,av,yn,ya,A,f,lm,I,F,O,R,Q,l]
     ·rcases h.fix with P|⟨P,l,YI⟩
      ·linarith only[S,P]
      ·rcases h.cash67 with M|⟨M,YH⟩
       ·linarith only[P,M]
       ·linarith only[E,D,J,N,h.pay.floor,av,A,lm,I,F,O,R,Q,l,YH]
    ·rcases ubS h.q.hp (by decide) (20) with Q|Q
     ·linarith only[m,B,o,YO,hg,lm,Q]
     ·rcases ubS h.q.hp (by decide) (21) with P|P
      ·rcases step53 i (0) with M|M
       ·linarith only[E,B,N,s,yn,ya,hg,A,F,O,R,S,YG,YA,P,M]
       ·rcases step53 p (158) with j|j
        ·linarith only[m,B,o,A,I,F,W,YA,P,j]
        ·linarith only[E,B,N,s,x,A,I,F,O,R,S,W,Q,M,j]
      ·rcases h.vCases with M|⟨M,YH,YQ,YM,Ys,Yf⟩
       ·rcases h.ueM high with ⟨j,YJ⟩|j|⟨j,YJ,YP,YL⟩|⟨j,YJ,YP,YL⟩
        ·linarith only[S,j]
        ·linarith only[E,D,J,N,s,A,I,F,O,R,S,YA,P,M,j]
        ·rcases ubS (show (a-a%2)%2=0 by omega) (by decide) (0) with YF|YF
         ·linarith only[ay,YJ,YF]
         ·rcases step53 p (189) with YE|YE
          ·linarith only[E,N,s,x,A,I,F,O,R,S,W,P,M,YL,YE]
          ·linarith only[E,D,J,N,s,ya,A,I,F,O,R,S,W,M,YF,YE]
        ·linarith only[E,J,N,s,A,I,F,O,R,S,W,P,M,YP,YL]
       ·linarith only[E,J,N,U,x,A,I,F,O,R,YA,P,M,YH,Yf]
    ·rcases h.vCases with Q|⟨Q,d,YN,YD,YW,Yx⟩
     ·rcases ubS h.q.hp (by decide) (21) with P|P
      ·rcases step53 i (0) with M|M
       ·rcases step53 e (0) with j|j
        ·linarith only[J,hg,f,lm,W,YG,P,j]
        ·rcases ubS h.q.hp (by decide) (20) with YF|YF
         ·linarith only[m,YO,hg,lm,M,YF]
         ·rcases step53 k (53) with YE|YE
          ·linarith only[A,lm,I,F,M,j,YE]
          ·linarith only[E,g,N,s,A,I,F,O,R,S,YA,Q,j,YF,YE]
       ·linarith only[m,W,Q,M]
      ·rcases h.ueM high with ⟨M,YH⟩|M|⟨M,YH,YQ,YM⟩|⟨M,YH,YQ,YM⟩
       ·linarith only[S,M]
       ·linarith only[J,A,I,W,YG,Q,P,M]
       ·linarith only[E,J,N,s,A,I,F,O,R,S,W,Q,P,YQ,YM]
       ·linarith only[E,J,N,s,A,high.w5,I,F,O,R,S,W,Q,P,YM]
     ·linarith only[m,J,f,YG,Q,d]
    ·rcases ubS h.q.hp (by decide) (21) with Q|Q
     ·linarith only[B,o,hg,x,A,lm,W,Q]
     ·rcases h.vCases with P|⟨P,l,YI,YS,YR,YV⟩
      ·rcases ubS (show (a-a%2)%2=0 by omega) (by decide) (0) with M|M
       ·linarith only[D,ay,A,I,W,Q,M]
       ·linarith only[E,D,N,s,x,A,lm,I,F,O,R,S,YA,Q,P]
      ·linarith only[x,f,W,P,l]
    ·linarith only[E,D,B,N,s,x,A,lm,I,F,O,R,S,W,YA]
   ·rcases se I F with ⟨S,W⟩|S
    ·simp only at W
     rcases h.ubv high with ⟨Q,d⟩|⟨Q,d,YN,YD⟩|⟨Q,d,YN,YD⟩|⟨Q,d,YN,YD,YW⟩|⟨Q,d,YN,YD,YW⟩
     ·linarith only[E,K,D,B,N,h.pay.floor,av,x,A,f,lm,I,F,W,d]
     ·linarith only[E,K,D,B,N,s,x,A,f,I,F,W,Q,d,YD]
     ·linarith only[E,K,J,N,s,x,f,high.w5,lm,I,F,W,Q,d,YD]
     ·linarith only[E,K,D,B,N,s,x,A,lm,I,F,W,Q,d,YD]
     ·linarith only[E,K,D,B,N,s,x,A,lm,I,F,W,Q,d,YD]
    ·linarith only[E,K,D,B,N,U,h.pay.floor,av,x,A,f,lm,I,O,S]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,ubL,ubM] at y
   rcases hb2 I with n|⟨n,YC⟩|n
   ·linarith only[K,D,J,B,N,V,C,U,av,yn,ya,A,I,YB,y,n]
   ·linarith only[D,J,B,N,V,C,U,av,yn,ya,A,I,YB,y,n,YC]
   ·linarith only[K,D,B,N,h.pay.floor,s,av,x,A,f,lm,I,YB,y,n]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,ubL,ubM] at y
   rcases h.ubv high with ⟨n,YC⟩|⟨n,YC,YU,YT⟩|⟨n,YC,YU,YT⟩|⟨n,YC,YU,YT,Ym⟩|⟨n,YC,YU,YT,Ym⟩
   ·linarith only[K,D,J,N,V,C,un,av,cm,x,A,lm,I,y,n]
   ·linarith only[K,D,J,N,V,C,s,yn,ya,cm,x,A,lm,I,y,n]
   ·linarith only[K,J,N,C,un,s,av,cm,A,f,lm,la,I,y,YC]
   ·linarith only[K,D,B,N,V,C,s,cm,x,A,lm,I,y,n,YC]
   ·linarith only[K,D,B,N,V,C,s,cm,x,A,lm,I,y,n,YC]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,ubL,ubM] at y
   linarith only[K,D,J,B,N,V,C,U,av,yn,ya,A,f,I,YB,y]
end ProximityPrize.SubmissionBinaryLower.ube.ubf
end
namespace ProximityPrize.SubmissionBinaryLower.uga.Frame
open Lean (RArray)
open FQ RationalRows ube.ubf
set_option maxRecDepth 25000
set_option maxHeartbeats 240000000
theorem LF6251 (z:Site74) (pay:∀ (d:Line53),ub6 .f 64 d → 0≤T0 64 z d):F6251 z:=by
 have h:=pay ⟨30941550,23941187,-28879511,5220770,18197343,-23417973,-1292982,0,8334011,40322300,562162,1986871,-13000502,0,846118,0,320538⟩ ⟨by decide,by decide,by decide,cast76xb165k0⟩
 dsimp only [F6251,holds,coords,R6251,qval,coord]
 norm_num [Line53.total,Line53.offset] at h
 linear_combination (2:ℚ)/2*h
end ProximityPrize.SubmissionBinaryLower.uga.Frame
