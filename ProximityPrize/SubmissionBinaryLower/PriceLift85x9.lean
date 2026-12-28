import ProximityPrize.SubmissionBinaryLower.AffineZero68
import ProximityPrize.SubmissionBinaryLower.BinPack46
import ProximityPrize.SubmissionBinaryLower.PriceRows85
import ProximityPrize.SubmissionBinaryLower.Rates85CaseGPay32x72p0
import ProximityPrize.SubmissionBinaryLower.Rates85CaseGPay32x72p3
import ProximityPrize.SubmissionBinaryLower.BinPack45
import ProximityPrize.SubmissionBinaryLower.BinPack42
import ProximityPrize.SubmissionBinaryLower.BinPack43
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
import ProximityPrize.SubmissionBinaryLower.Rates85PriceLiveA64x89q3N70
import ProximityPrize.SubmissionBinaryLower.Rates85PriceSiteA64y60
import ProximityPrize.SubmissionBinaryLower.Rates85PriceSiteG128y60
import ProximityPrize.SubmissionBinaryLower.Rates85PriceSiteG32y60
import ProximityPrize.SubmissionBinaryLower.Rates85PriceSiteP64y60
import ProximityPrize.SubmissionBinaryLower.BinPack44
import ProximityPrize.SubmissionBinaryLower.Rates85ScoreEarly60Part0N71
import ProximityPrize.SubmissionBinaryLower.Rates85ScoreGRange70
import ProximityPrize.SubmissionBinaryLower.SpRateF73
set_option Elab.async false
set_option linter.all false
namespace ProximityPrize.SubmissionBinaryLower.uga.Frame
open Lean (RArray)
open FQ RationalRows
set_option maxRecDepth 25000
set_option maxHeartbeats 240000000
open ube.ubf
private theorem _l0 {z:Site74} {r:R} {P:ℤ} (mR:ℕ) (d:Line53) (hc:Lift85.chk r mR d.n d.b d.v d.k d.r d.e d.w d.a d.c d.j d.p d.t d.g d.z d.l d.x d.s P 0 0 0 0 0 false false=true) (h:0≤d.total P z.db (2*z.dt+z.du) z.back z.dt z.x14 ((z.x18-z.x19)/2) z.x10 (z.x17+z.x15-z.x19) (z.x15-2*z.x19) (z.x4+z.x5) z.x5 z.x6 (z.x8-z.x27) z.joint z.cr z.xr z.sr):holds (coords z) r:=Lift85.lf0 hc h
private theorem _lC {z:Site74} {r:R} {P:ℤ} (mR:ℕ) (d:Line53) (C:ℤ) (hc:Lift85.chk r mR d.n d.b d.v d.k d.r d.e d.w d.a d.c d.j d.p d.t d.g d.z d.l d.x d.s P C 0 0 0 0 false false=true) (h:0≤d.total P z.db (2*z.dt+z.du) z.back z.dt z.x14 ((z.x18-z.x19)/2) z.x10 (z.x17+z.x15-z.x19) (z.x15-2*z.x19) (z.x4+z.x5) z.x5 z.x6 (z.x8-z.x27) z.joint z.cr z.xr z.sr+C*z.mix):holds (coords z) r:=Lift85.lfC hc h
theorem uAgK (z:Site74) (pay:∀ (d:Line53),ub6 .f 256 d → 0≤d.total 256 z.db (2*z.dt+z.du) z.back z.dt z.x14 ((z.x18-z.x19)/2) z.x10 (z.x17+z.x15-z.x19) (z.x15-2*z.x19) (z.x4+z.x5) z.x5 z.x6 (z.x8-z.x27) z.joint z.cr z.xr z.sr):F836 z:=
 let d:Line53:=⟨5377524355,4688302098,-4494790355,1685645624,2000109753,-1225241017,-628599599,0,642997997,120,0,200,-1471312558,10,99912358,0,35722111⟩
 _l0 1 d (by decide +kernel) (pay d ⟨by decide,by decide,by decide,(uAjm (P:=256) (by decide))⟩)
theorem uAyY (z:Site74) (pay:∀ (d:Line53),ub6 .f 512 d → 0≤d.total 512 z.db (2*z.dt+z.du) z.back z.dt z.x14 ((z.x18-z.x19)/2) z.x10 (z.x17+z.x15-z.x19) (z.x15-2*z.x19) (z.x4+z.x5) z.x5 z.x6 (z.x8-z.x27) z.joint z.cr z.xr z.sr):F837 z:=
 let d:Line53:=⟨5377524355,4688302098,-4494790355,1685645624,2000109753,-1225241017,-628599599,0,642997997,120,0,200,-1471312558,10,99912358,0,35722111⟩
 _l0 1 d (by decide +kernel) (pay d ⟨by decide,by decide,by decide,(uAjm (P:=512) (by decide))⟩)
theorem uCLr (z:Site74) (pay:∀ (d:Line53),ub6 .a 32 d → 0≤d.total 32 z.db (2*z.dt+z.du) z.back z.dt z.x14 ((z.x18-z.x19)/2) z.x10 (z.x17+z.x15-z.x19) (z.x15-2*z.x19) (z.x4+z.x5) z.x5 z.x6 (z.x8-z.x27) z.joint z.cr z.xr z.sr):F838 z:=
 let d:Line53:=⟨5548128364,4773474819,-4592918645,1879380069,1879380069,-1586109066,-361883794,161005149,1206736997,5000,0,6000,-1782827109,579233858,83687178,0,96538960⟩
 _l0 1 d (by decide +kernel) (pay d ⟨by decide,by decide,by decide,uCgW⟩)
theorem uCLs (z:Site74) (pay:∀ (d:Line53),ub6 .even 128 d → 0≤d.total 128 z.db (2*z.dt+z.du) z.back z.dt z.x14 ((z.x18-z.x19)/2) z.x10 (z.x17+z.x15-z.x19) (z.x15-2*z.x19) (z.x4+z.x5) z.x5 z.x6 (z.x8-z.x27) z.joint z.cr z.xr z.sr):F839 z:=
 let d:Line53:=⟨9170945234,4130241303,-6155168893,2475753207,1788544950,-584855471,-2430304100,-181801621,596326042,5000,0,1800000006000,6000,0,0,0,0⟩
 _l0 1 d (by decide +kernel) (pay d ⟨by decide,by decide,by decide,⟨by decide,by decide,uCRF⟩⟩)
theorem uCLt (z:Site74) (pay:∀ (d:Line53),ub6 .even 256 d → 0≤d.total 256 z.db (2*z.dt+z.du) z.back z.dt z.x14 ((z.x18-z.x19)/2) z.x10 (z.x17+z.x15-z.x19) (z.x15-2*z.x19) (z.x4+z.x5) z.x5 z.x6 (z.x8-z.x27) z.joint z.cr z.xr z.sr):F839 z:=
 let d:Line53:=⟨9170945234,4130241303,-6155168893,2475753207,1788544950,-584855471,-2430304100,-181801621,596326042,5000,0,1800000006000,6000,0,0,0,0⟩
 _l0 1 d (by decide +kernel) (pay d ⟨by decide,by decide,by decide,⟨by decide,by decide,uCRG⟩⟩)
theorem uCLu (z:Site74) (pay:∀ (d:Line53),ub6 .even 512 d → 0≤d.total 512 z.db (2*z.dt+z.du) z.back z.dt z.x14 ((z.x18-z.x19)/2) z.x10 (z.x17+z.x15-z.x19) (z.x15-2*z.x19) (z.x4+z.x5) z.x5 z.x6 (z.x8-z.x27) z.joint z.cr z.xr z.sr):F839 z:=
 let d:Line53:=⟨9170945234,4130241303,-6155168893,2475753207,1788544950,-584855471,-2430304100,-181801621,596326042,5000,0,1800000006000,6000,0,0,0,0⟩
 _l0 1 d (by decide +kernel) (pay d ⟨by decide,by decide,by decide,⟨by decide,by decide,uCRH⟩⟩)
theorem uAyZ (z:Site74) (pay:∀ (d:Line53),ub6 .even 1024 d → 0≤d.total 1024 z.db (2*z.dt+z.du) z.back z.dt z.x14 ((z.x18-z.x19)/2) z.x10 (z.x17+z.x15-z.x19) (z.x15-2*z.x19) (z.x4+z.x5) z.x5 z.x6 (z.x8-z.x27) z.joint z.cr z.xr z.sr):F840 z:=
 let d:Line53:=⟨7114500519,5556563966,-5346388494,2499867070,1875515905,-3127882890,-2499249947,0,623132920,5000,0,6000,6000,0,0,0,0⟩
 _l0 1 d (by decide +kernel) (pay d ⟨by decide,by decide,by decide,⟨by decide,by decide,uCgd⟩⟩)
theorem uAya (z:Site74) (pay:∀ (d:Line53),ub6 .even 256 d → 0≤d.total 256 z.db (2*z.dt+z.du) z.back z.dt z.x14 ((z.x18-z.x19)/2) z.x10 (z.x17+z.x15-z.x19) (z.x15-2*z.x19) (z.x4+z.x5) z.x5 z.x6 (z.x8-z.x27) z.joint z.cr z.xr z.sr):F841 z:=
 let d:Line53:=⟨7133957697,5566291351,-5355747953,2519177770,1863849177,-642340097,-2506189075,0,629351603,120,0,200,200,0,0,0,0⟩
 _l0 1 d (by decide +kernel) (pay d ⟨by decide,by decide,by decide,⟨by decide,by decide,uCgc⟩⟩)
theorem uAyb (z:Site74) (pay:∀ (d:Line53),ub6 .p 16 d → 0≤d.total 16 z.db (2*z.dt+z.du) z.back z.dt z.x14 ((z.x18-z.x19)/2) z.x10 (z.x17+z.x15-z.x19) (z.x15-2*z.x19) (z.x4+z.x5) z.x5 z.x6 (z.x8-z.x27) z.joint z.cr z.xr z.sr):F842 z:=
 let d:Line53:=⟨5944339829,5944339829,-5395520094,1905129942,2625802761,-1413420126,-1290702487,227329968,333246026,5000,36952774,252056128,-1431196006,100,153868385,0,135954744⟩
 _l0 1 d (by decide +kernel) (pay d ⟨by decide,by decide,by decide,uCgO⟩)
theorem uAgL (z:Site74) (pay:∀ (d:Line53),ub6 .p 64 d → 0≤d.total 64 z.db (2*z.dt+z.du) z.back z.dt z.x14 ((z.x18-z.x19)/2) z.x10 (z.x17+z.x15-z.x19) (z.x15-2*z.x19) (z.x4+z.x5) z.x5 z.x6 (z.x8-z.x27) z.joint z.cr z.xr z.sr):F843 z:=
 let d:Line53:=⟨11569623253,784813127,-10210967464,2498004044,2607481588,-5105485232,-1797455892,0,316535647,7402002839,0,50000000200,-1103804826,101663167,18848923,73186942,134808085⟩
 _l0 1 d (by decide +kernel) (pay d ⟨by decide,by decide,by decide,uCRf⟩)
theorem uCLv (z:Site74) (pay:∀ (d:Line53),ub6 .f 64 d → 0≤d.total 64 z.db (2*z.dt+z.du) z.back z.dt z.x14 ((z.x18-z.x19)/2) z.x10 (z.x17+z.x15-z.x19) (z.x15-2*z.x19) (z.x4+z.x5) z.x5 z.x6 (z.x8-z.x27) z.joint z.cr z.xr z.sr):F844 z:=
 let d:Line53:=⟨11569623253,784813127,-10210967464,2379629865,2725855767,-5105485232,-986428309,0,884747110,6667260352,0,50000000200,-1923385771,10,112201864,0,49152617⟩
 _l0 1 d (by decide +kernel) (pay d ⟨by decide,by decide,by decide,uCRe⟩)
theorem uAgM (z:Site74) (pay:∀ (d:Line53),ub6 .p 32 d → 0≤d.total 32 z.db (2*z.dt+z.du) z.back z.dt z.x14 ((z.x18-z.x19)/2) z.x10 (z.x17+z.x15-z.x19) (z.x15-2*z.x19) (z.x4+z.x5) z.x5 z.x6 (z.x8-z.x27) z.joint z.cr z.xr z.sr):F845 z:=
 let d:Line53:=⟨11603378527,801690764,-10210967464,2589478744,2516006888,-5105485232,-1718838845,0,318592034,6996732661,0,20000000200,-1225842646,316709592,85007750,19747575,137761520⟩
 _l0 1 d (by decide +kernel) (pay d ⟨by decide,by decide,by decide,uCgp⟩)
theorem uAyc (z:Site74) (pay:∀ (d:Line53),ub6 .even 512 d → 0≤d.total 512 z.db (2*z.dt+z.du) z.back z.dt z.x14 ((z.x18-z.x19)/2) z.x10 (z.x17+z.x15-z.x19) (z.x15-2*z.x19) (z.x4+z.x5) z.x5 z.x6 (z.x8-z.x27) z.joint z.cr z.xr z.sr):F846 z:=
 let d:Line53:=⟨5366206415,3000,-6332539600,1392582201,3482726670,-4875308471,-3024158158,0,1173007845,40000000120,205723773,213138988,200,0,0,0,0⟩
 _l0 1 d (by decide +kernel) (pay d ⟨by decide,by decide,by decide,⟨by decide,by decide,uCgz⟩⟩)
theorem uAT1 (z:Site74) (pay:∀ (d:Line53),ub6 .f 32 d → 0≤d.total 32 z.db (2*z.dt+z.du) z.back z.dt z.x14 ((z.x18-z.x19)/2) z.x10 (z.x17+z.x15-z.x19) (z.x15-2*z.x19) (z.x4+z.x5) z.x5 z.x6 (z.x8-z.x27) z.joint z.cr z.xr z.sr):F847 z:=
 let d:Line53:=⟨11601606892,799835369,-10142051567,2499618374,2571409309,6642918915,-1117701023,785945816,682660580,120,0,200,-1919878594,10,195527790,0,37925588⟩
 _l0 1 d (by decide +kernel) (pay d ⟨by decide,by decide,by decide,uCgn⟩)
theorem uAT2 (z:Site74) (pay:∀ (d:Line53) (C:ℤ),udV .aux 16 d C → 0≤d.total 16 z.db (2*z.dt+z.du) z.back z.dt z.x14 ((z.x18-z.x19)/2) z.x10 (z.x17+z.x15-z.x19) (z.x15-2*z.x19) (z.x4+z.x5) z.x5 z.x6 (z.x8-z.x27) z.joint z.cr z.xr z.sr+C*z.mix):F848 z:=
 let d:Line53:=⟨3592193596,3592193596,-9999999700,2576237525,2886862715,-5025968972,-1015955791,0,1238394327,6896875887,0,0,-2279354613,633772968,112256041,0,27322006⟩
 _lC 1 d 105628828 (by decide +kernel) (pay d 105628828 ⟨by decide,by decide,by decide,uB7s⟩)
theorem uAyd (z:Site74) (pay:∀ (d:Line53),ub6 .even 256 d → 0≤d.total 256 z.db (2*z.dt+z.du) z.back z.dt z.x14 ((z.x18-z.x19)/2) z.x10 (z.x17+z.x15-z.x19) (z.x15-2*z.x19) (z.x4+z.x5) z.x5 z.x6 (z.x8-z.x27) z.joint z.cr z.xr z.sr):F849 z:=
 let d:Line53:=⟨13178993633,9279409746,-23098862985,6264242074,5285194778,-1845690659,-6709631641,193488184,1701811832,0,38243561,960,118381417,0,0,0,0⟩
 _l0 2 d (by decide +kernel) (pay d ⟨by decide,by decide,by decide,⟨by decide,by decide,(uDCA (P:=256) (by decide))⟩⟩)
theorem uAgN (z:Site74) (pay:∀ (d:Line53),ub6 .f 16 d → 0≤d.total 16 z.db (2*z.dt+z.du) z.back z.dt z.x14 ((z.x18-z.x19)/2) z.x10 (z.x17+z.x15-z.x19) (z.x15-2*z.x19) (z.x4+z.x5) z.x5 z.x6 (z.x8-z.x27) z.joint z.cr z.xr z.sr):F850 z:=
 let d:Line53:=⟨8665986809,7729226918,-7259613170,2234746599,3763566188,-5998296786,-1233505709,0,988963578,3848003699,109129969,865469566,-2368878315,100,180152921,0,54942421⟩
 _l0 1 d (by decide +kernel) (pay d ⟨by decide,by decide,by decide,uChV⟩)
theorem uCLw (z:Site74) (pay:∀ (d:Line53),ub6 .p 64 d → 0≤d.total 64 z.db (2*z.dt+z.du) z.back z.dt z.x14 ((z.x18-z.x19)/2) z.x10 (z.x17+z.x15-z.x19) (z.x15-2*z.x19) (z.x4+z.x5) z.x5 z.x6 (z.x8-z.x27) z.joint z.cr z.xr z.sr):F851 z:=
 let d:Line53:=⟨7284744809,3000,-13145795054,2862786722,3876555665,-6739341987,-2124628569,169855725,230870481,120,52013241,200,-1620938111,19207723139,44860150,66241922,220116717⟩
 _l0 1 d (by decide +kernel) (pay d ⟨by decide,by decide,by decide,uD1j⟩)
theorem uAye (z:Site74) (pay:∀ (d:Line53),ub6 .g 128 d → 0≤d.total 128 z.db (2*z.dt+z.du) z.back z.dt z.x14 ((z.x18-z.x19)/2) z.x10 (z.x17+z.x15-z.x19) (z.x15-2*z.x19) (z.x4+z.x5) z.x5 z.x6 (z.x8-z.x27) z.joint z.cr z.xr z.sr):F852 z:=
 let d:Line53:=⟨27444720445,8722361722,-13484026484,2997079796,3744950946,-6742014742,-1794504737,0,77465158,5000,0,100000006000,-1987180700,100,180212364,9358548,137584622⟩
 _l0 1 d (by decide +kernel) (pay d ⟨by decide,by decide,by decide,uDBJ⟩)
theorem uCLx (z:Site74) (pay:∀ (d:Line53),ub6 .g 128 d → 0≤d.total 128 z.db (2*z.dt+z.du) z.back z.dt z.x14 ((z.x18-z.x19)/2) z.x10 (z.x17+z.x15-z.x19) (z.x15-2*z.x19) (z.x4+z.x5) z.x5 z.x6 (z.x8-z.x27) z.joint z.cr z.xr z.sr):F853 z:=
 let d:Line53:=⟨27444720445,8722361722,-13484026484,3006147007,3735883735,-6742014742,-1820156420,0,99685925,5143361072,0,100000006000,-1993128635,100,180754846,9426358,137981797⟩
 _l0 1 d (by decide +kernel) (pay d ⟨by decide,by decide,by decide,uDBI⟩)
theorem uAgO (z:Site74) (pay:∀ (d:Line53),ub6 .f 128 d → 0≤d.total 128 z.db (2*z.dt+z.du) z.back z.dt z.x14 ((z.x18-z.x19)/2) z.x10 (z.x17+z.x15-z.x19) (z.x15-2*z.x19) (z.x4+z.x5) z.x5 z.x6 (z.x8-z.x27) z.joint z.cr z.xr z.sr):F854 z:=
 let d:Line53:=⟨4233361094,8692877693,-13484026484,3083557330,3658457812,-6742014742,-1149800964,0,1175932804,9093880470,0,418109641,-2691579329,10,182922881,0,65329600⟩
 _l0 1 d (by decide +kernel) (pay d ⟨by decide,by decide,by decide,(uAjo (P:=128) (by decide))⟩)
theorem uAgP (z:Site74) (pay:∀ (d:Line53),ub6 .f 256 d → 0≤d.total 256 z.db (2*z.dt+z.du) z.back z.dt z.x14 ((z.x18-z.x19)/2) z.x10 (z.x17+z.x15-z.x19) (z.x15-2*z.x19) (z.x4+z.x5) z.x5 z.x6 (z.x8-z.x27) z.joint z.cr z.xr z.sr):F855 z:=
 let d:Line53:=⟨4233361094,8692877693,-13484026484,3083557330,3658457812,-6742014742,-1149800964,0,1175932804,9093880470,0,418109641,-2691579329,10,182922881,0,65329600⟩
 _l0 1 d (by decide +kernel) (pay d ⟨by decide,by decide,by decide,(uAjo (P:=256) (by decide))⟩)
theorem uAgQ (z:Site74) (pay:∀ (d:Line53),ub6 .f 1024 d → 0≤d.total 1024 z.db (2*z.dt+z.du) z.back z.dt z.x14 ((z.x18-z.x19)/2) z.x10 (z.x17+z.x15-z.x19) (z.x15-2*z.x19) (z.x4+z.x5) z.x5 z.x6 (z.x8-z.x27) z.joint z.cr z.xr z.sr):F856 z:=
 let d:Line53:=⟨4233361094,8692877693,-13484026484,3083557330,3658457812,-6742014742,-1149800964,0,1175932804,9093880470,0,418109641,-2691579329,10,182922881,0,65329600⟩
 _l0 1 d (by decide +kernel) (pay d ⟨by decide,by decide,by decide,(uAjo (P:=1024) (by decide))⟩)
theorem uCLy (z:Site74) (pay:∀ (d:Line53),ub6 .even 64 d → 0≤d.total 64 z.db (2*z.dt+z.du) z.back z.dt z.x14 ((z.x18-z.x19)/2) z.x10 (z.x17+z.x15-z.x19) (z.x15-2*z.x19) (z.x4+z.x5) z.x5 z.x6 (z.x8-z.x27) z.joint z.cr z.xr z.sr):F857 z:=
 let d:Line53:=⟨43166142909,15793429186,-21165737236,7905994172,5950377656,-9982261912,-7887432214,0,1918493000,1498204654,0,50000000200,200,0,0,0,0⟩
 _l0 2 d (by decide +kernel) (pay d ⟨by decide,by decide,by decide,⟨by decide,by decide,uCRd⟩⟩)
theorem uCLz (z:Site74) (pay:∀ (d:Line53),ub6 .even 32 d → 0≤d.total 32 z.db (2*z.dt+z.du) z.back z.dt z.x14 ((z.x18-z.x19)/2) z.x10 (z.x17+z.x15-z.x19) (z.x15-2*z.x19) (z.x4+z.x5) z.x5 z.x6 (z.x8-z.x27) z.joint z.cr z.xr z.sr):F858 z:=
 let d:Line53:=⟨10442324946,844254363,-13936585837,4285009282,3111238354,-985119457,-4195692889,662329053,937701534,120,47853748,200,38291538,0,0,0,0⟩
 _l0 1 d (by decide +kernel) (pay d ⟨by decide,by decide,by decide,⟨by decide,by decide,uD1i⟩⟩)
theorem uAgR (z:Site74) (pay:∀ (d:Line53),ub6 .f 128 d → 0≤d.total 128 z.db (2*z.dt+z.du) z.back z.dt z.x14 ((z.x18-z.x19)/2) z.x10 (z.x17+z.x15-z.x19) (z.x15-2*z.x19) (z.x4+z.x5) z.x5 z.x6 (z.x8-z.x27) z.joint z.cr z.xr z.sr):F859 z:=
 let d:Line53:=⟨6303629368,4733421882,-15039093880,3383300220,4147641493,-5840605311,-1327324355,0,1289531002,3312955932,0,2960,-2927359912,2120,191274374,0,72727795⟩
 _l0 1 d (by decide +kernel) (pay d ⟨by decide,by decide,by decide,(uAHW (P:=128) (by decide))⟩)
theorem uAyf (z:Site74) (pay:∀ (d:Line53),ub6 .f 256 d → 0≤d.total 256 z.db (2*z.dt+z.du) z.back z.dt z.x14 ((z.x18-z.x19)/2) z.x10 (z.x17+z.x15-z.x19) (z.x15-2*z.x19) (z.x4+z.x5) z.x5 z.x6 (z.x8-z.x27) z.joint z.cr z.xr z.sr):F860 z:=
 let d:Line53:=⟨6303629368,4733421882,-15039093880,3383300220,4147641493,-5840605311,-1327324355,0,1289531002,3312955932,0,2960,-2927359912,2120,191274374,0,72727795⟩
 _l0 1 d (by decide +kernel) (pay d ⟨by decide,by decide,by decide,(uAHW (P:=256) (by decide))⟩)
theorem uAgS (z:Site74) (pay:∀ (d:Line53),ub6 .f 512 d → 0≤d.total 512 z.db (2*z.dt+z.du) z.back z.dt z.x14 ((z.x18-z.x19)/2) z.x10 (z.x17+z.x15-z.x19) (z.x15-2*z.x19) (z.x4+z.x5) z.x5 z.x6 (z.x8-z.x27) z.joint z.cr z.xr z.sr):F861 z:=
 let d:Line53:=⟨6303629368,4733421882,-15039093880,3383300220,4147641493,-5840605311,-1327324355,0,1289531002,3312955932,0,2960,-2927359912,2120,191274374,0,72727795⟩
 _l0 1 d (by decide +kernel) (pay d ⟨by decide,by decide,by decide,(uAHW (P:=512) (by decide))⟩)
theorem uAgT (z:Site74) (pay:∀ (d:Line53),ub6 .f 1024 d → 0≤d.total 1024 z.db (2*z.dt+z.du) z.back z.dt z.x14 ((z.x18-z.x19)/2) z.x10 (z.x17+z.x15-z.x19) (z.x15-2*z.x19) (z.x4+z.x5) z.x5 z.x6 (z.x8-z.x27) z.joint z.cr z.xr z.sr):F862 z:=
 let d:Line53:=⟨6303629368,4733421882,-15039093880,3383300220,4147641493,-5840605311,-1327324355,0,1289531002,3312955932,0,2960,-2927359912,2120,191274374,0,72727795⟩
 _l0 1 d (by decide +kernel) (pay d ⟨by decide,by decide,by decide,(uAHW (P:=1024) (by decide))⟩)
theorem uAT3 (z:Site74) (pay:∀ (d:Line53),ub6 .f 2048 d → 0≤d.total 2048 z.db (2*z.dt+z.du) z.back z.dt z.x14 ((z.x18-z.x19)/2) z.x10 (z.x17+z.x15-z.x19) (z.x15-2*z.x19) (z.x4+z.x5) z.x5 z.x6 (z.x8-z.x27) z.joint z.cr z.xr z.sr):F863 z:=
 let d:Line53:=⟨6303629368,4733421882,-15039093880,3383300220,4147641493,-5840605311,-1327324355,0,1289531002,3312955932,0,2960,-2927359912,2120,191274374,0,72727795⟩
 _l0 1 d (by decide +kernel) (pay d ⟨by decide,by decide,by decide,(uAHW (P:=2048) (by decide))⟩)
theorem uCL0 (z:Site74) (pay:∀ (d:Line53),ub6 .a 2048 d → 0≤d.total 2048 z.db (2*z.dt+z.du) z.back z.dt z.x14 ((z.x18-z.x19)/2) z.x10 (z.x17+z.x15-z.x19) (z.x15-2*z.x19) (z.x4+z.x5) z.x5 z.x6 (z.x8-z.x27) z.joint z.cr z.xr z.sr):F864 z:=
 let d:Line53:=⟨9274189124,8877626426,-9208833394,3741669314,3925624404,-3127236532,-797185610,0,2299136591,0,0,312698181,-3557734147,1103587684,199693090,0,183930928⟩
 _l0 1 d (by decide +kernel) (pay d ⟨by decide,by decide,by decide,(uDB8 (P:=2048) (by decide))⟩)
theorem uAyg (z:Site74) (pay:∀ (d:Line53),ub6 .f 64 d → 0≤d.total 64 z.db (2*z.dt+z.du) z.back z.dt z.x14 ((z.x18-z.x19)/2) z.x10 (z.x17+z.x15-z.x19) (z.x15-2*z.x19) (z.x4+z.x5) z.x5 z.x6 (z.x8-z.x27) z.joint z.cr z.xr z.sr):F865 z:=
 let d:Line53:=⟨8186985563,5639395749,-15499543981,3424335887,4325441463,-5608355842,-1454629231,0,1277209468,3028553444,0,279847852,-2944849275,2120,197324002,0,73195494⟩
 _l0 1 d (by decide +kernel) (pay d ⟨by decide,by decide,by decide,uDCC⟩)
theorem uAyh (z:Site74) (pay:∀ (d:Line53),ub6 .f 128 d → 0≤d.total 128 z.db (2*z.dt+z.du) z.back z.dt z.x14 ((z.x18-z.x19)/2) z.x10 (z.x17+z.x15-z.x19) (z.x15-2*z.x19) (z.x4+z.x5) z.x5 z.x6 (z.x8-z.x27) z.joint z.cr z.xr z.sr):F866 z:=
 let d:Line53:=⟨5811179299,3000,-9467915623,3613606071,4211120463,-7824726135,-1401172256,0,1320990659,5282444377,0,50000000200,-3016563635,10,203728184,0,73388370⟩
 _l0 1 d (by decide +kernel) (pay d ⟨by decide,by decide,by decide,(uBFd (P:=128) (by decide))⟩)
theorem uAyi (z:Site74) (pay:∀ (d:Line53),ub6 .f 256 d → 0≤d.total 256 z.db (2*z.dt+z.du) z.back z.dt z.x14 ((z.x18-z.x19)/2) z.x10 (z.x17+z.x15-z.x19) (z.x15-2*z.x19) (z.x4+z.x5) z.x5 z.x6 (z.x8-z.x27) z.joint z.cr z.xr z.sr):F867 z:=
 let d:Line53:=⟨5811179299,3000,-9467915623,3613606071,4211120463,-7824726135,-1401172256,0,1320990659,5282444377,0,50000000200,-3016563635,10,203728184,0,73388370⟩
 _l0 1 d (by decide +kernel) (pay d ⟨by decide,by decide,by decide,(uBFd (P:=256) (by decide))⟩)
theorem uAAu (z:Site74) (pay:∀ (d:Line53),ub6 .g 128 d → 0≤d.total 128 z.db (2*z.dt+z.du) z.back z.dt z.x14 ((z.x18-z.x19)/2) z.x10 (z.x17+z.x15-z.x19) (z.x15-2*z.x19) (z.x4+z.x5) z.x5 z.x6 (z.x8-z.x27) z.joint z.cr z.xr z.sr):F868 z:=
 let d:Line53:=⟨10427575525,10087392561,-9405006453,3485367945,4345259858,-4117635542,-2119341383,0,144008652,1322255451,0,51463855,-2329001262,2120,219669277,10624086,157606003⟩
 _l0 1 d (by decide +kernel) (pay d ⟨by decide,by decide,by decide,uDCD⟩)
theorem uAyj (z:Site74) (pay:∀ (d:Line53),ub6 .even 512 d → 0≤d.total 512 z.db (2*z.dt+z.du) z.back z.dt z.x14 ((z.x18-z.x19)/2) z.x10 (z.x17+z.x15-z.x19) (z.x15-2*z.x19) (z.x4+z.x5) z.x5 z.x6 (z.x8-z.x27) z.joint z.cr z.xr z.sr):F869 z:=
 let d:Line53:=⟨10000003000,9790651988,-9398112841,3384421588,4291782581,-7171101552,-4544333489,0,1409638232,120,139567346,158883565,1883518,0,0,0,0⟩
 _l0 1 d (by decide +kernel) (pay d ⟨by decide,by decide,by decide,⟨by decide,by decide,uCgw⟩⟩)
theorem uAyk (z:Site74) (pay:∀ (d:Line53),ub6 .even 64 d → 0≤d.total 64 z.db (2*z.dt+z.du) z.back z.dt z.x14 ((z.x18-z.x19)/2) z.x10 (z.x17+z.x15-z.x19) (z.x15-2*z.x19) (z.x4+z.x5) z.x5 z.x6 (z.x8-z.x27) z.joint z.cr z.xr z.sr):F870 z:=
 let d:Line53:=⟨8298956808,9790651988,-15352404537,3747763439,3928440730,-6430703689,-4551190569,0,1426177371,8893077176,139567346,470900256,200,0,0,0,0⟩
 _l0 1 d (by decide +kernel) (pay d ⟨by decide,by decide,by decide,⟨by decide,by decide,uCgZ⟩⟩)
theorem uCL1 (z:Site74) (pay:∀ (d:Line53) (C:ℤ),udV .psi 256 d C → 0≤d.total 256 z.db (2*z.dt+z.du) z.back z.dt z.x14 ((z.x18-z.x19)/2) z.x10 (z.x17+z.x15-z.x19) (z.x15-2*z.x19) (z.x4+z.x5) z.x5 z.x6 (z.x8-z.x27) z.joint z.cr z.xr z.sr+C*z.mix):F871 z:=
 let d:Line53:=⟨8658779960,9789476684,-12777894290,2058638848,5660659798,-7719298246,-1524769892,0,197588616,9194488871,140982461,40000000200,-3040205477,10,299493573,0,49435939⟩
 _lC 1 d 232884655 (by decide +kernel) (pay d 232884655 ⟨by decide,by decide,by decide,uChR⟩)
theorem uAgU (z:Site74) (pay:∀ (d:Line53),ub6 .p 64 d → 0≤d.total 64 z.db (2*z.dt+z.du) z.back z.dt z.x14 ((z.x18-z.x19)/2) z.x10 (z.x17+z.x15-z.x19) (z.x15-2*z.x19) (z.x4+z.x5) z.x5 z.x6 (z.x8-z.x27) z.joint z.cr z.xr z.sr):F872 z:=
 let d:Line53:=⟨10895346435,9051134202,-9721303252,3979864386,4114112771,-4730348332,-2603886901,0,383192151,2694401046,0,2960,-1994534161,500994875,82253805,159902462,197635614⟩
 _l0 1 d (by decide +kernel) (pay d ⟨by decide,by decide,by decide,(uAWd (P:=64) (by decide))⟩)
theorem uAyl (z:Site74) (pay:∀ (d:Line53),ub6 .p 128 d → 0≤d.total 128 z.db (2*z.dt+z.du) z.back z.dt z.x14 ((z.x18-z.x19)/2) z.x10 (z.x17+z.x15-z.x19) (z.x15-2*z.x19) (z.x4+z.x5) z.x5 z.x6 (z.x8-z.x27) z.joint z.cr z.xr z.sr):F873 z:=
 let d:Line53:=⟨10895346435,9051134202,-9721303252,3979864386,4114112771,-4730348332,-2603886901,0,383192151,2694401046,0,2960,-1994534161,500994875,82253805,159902462,197635614⟩
 _l0 1 d (by decide +kernel) (pay d ⟨by decide,by decide,by decide,(uAWd (P:=128) (by decide))⟩)
theorem uAym (z:Site74) (pay:∀ (d:Line53),ub6 .p 512 d → 0≤d.total 512 z.db (2*z.dt+z.du) z.back z.dt z.x14 ((z.x18-z.x19)/2) z.x10 (z.x17+z.x15-z.x19) (z.x15-2*z.x19) (z.x4+z.x5) z.x5 z.x6 (z.x8-z.x27) z.joint z.cr z.xr z.sr):F874 z:=
 let d:Line53:=⟨10895346435,9051134202,-9721303252,3979864386,4114112771,-4730348332,-2603886901,0,383192151,2694401046,0,2960,-1994534161,500994875,82253805,159902462,197635614⟩
 _l0 1 d (by decide +kernel) (pay d ⟨by decide,by decide,by decide,(uAWd (P:=512) (by decide))⟩)
theorem uAyn (z:Site74) (pay:∀ (d:Line53),ub6 .p 1024 d → 0≤d.total 1024 z.db (2*z.dt+z.du) z.back z.dt z.x14 ((z.x18-z.x19)/2) z.x10 (z.x17+z.x15-z.x19) (z.x15-2*z.x19) (z.x4+z.x5) z.x5 z.x6 (z.x8-z.x27) z.joint z.cr z.xr z.sr):F875 z:=
 let d:Line53:=⟨10895346435,9051134202,-9721303252,3979864386,4114112771,-4730348332,-2603886901,0,383192151,2694401046,0,2960,-1994534161,500994875,82253805,159902462,197635614⟩
 _l0 1 d (by decide +kernel) (pay d ⟨by decide,by decide,by decide,(uAWd (P:=1024) (by decide))⟩)
theorem uAAv (z:Site74) (pay:∀ (d:Line53),ub6 .g 32 d → 0≤d.total 32 z.db (2*z.dt+z.du) z.back z.dt z.x14 ((z.x18-z.x19)/2) z.x10 (z.x17+z.x15-z.x19) (z.x15-2*z.x19) (z.x4+z.x5) z.x5 z.x6 (z.x8-z.x27) z.joint z.cr z.xr z.sr):F876 z:=
 let d:Line53:=⟨10000003000,8267581509,-9398112841,2296733890,5379470278,-7676203768,-1644257240,0,432558877,12326803876,139567346,200628253,-3026097363,10,334871661,0,187401213⟩
 _l0 1 d (by decide +kernel) (pay d ⟨by decide,by decide,by decide,uChL⟩)
theorem uAgV (z:Site74) (pay:∀ (d:Line53),ub6 .even 512 d → 0≤d.total 512 z.db (2*z.dt+z.du) z.back z.dt z.x14 ((z.x18-z.x19)/2) z.x10 (z.x17+z.x15-z.x19) (z.x15-2*z.x19) (z.x4+z.x5) z.x5 z.x6 (z.x8-z.x27) z.joint z.cr z.xr z.sr):F877 z:=
 let d:Line53:=⟨20000003000,3000,-19999997000,4598155032,10551917396,-15150072028,-9341250206,444348993,20000000000,20000000120,632476585,200,200,0,0,0,0⟩
 _l0 2 d (by decide +kernel) (pay d ⟨by decide,by decide,by decide,⟨by decide,by decide,uCgb⟩⟩)
theorem uAyo (z:Site74) (pay:∀ (d:Line53),ub6 .even 2048 d → 0≤d.total 2048 z.db (2*z.dt+z.du) z.back z.dt z.x14 ((z.x18-z.x19)/2) z.x10 (z.x17+z.x15-z.x19) (z.x15-2*z.x19) (z.x4+z.x5) z.x5 z.x6 (z.x8-z.x27) z.joint z.cr z.xr z.sr):F878 z:=
 let d:Line53:=⟨10897593541,10688242529,-9743450159,3496721552,4697488593,-8194209745,-4877720829,172668659,1562201826,120,139567346,200,668662,0,0,0,0⟩
 _l0 1 d (by decide +kernel) (pay d ⟨by decide,by decide,by decide,⟨by decide,by decide,(uCga (P:=2048) (by decide))⟩⟩)
theorem uAyp (z:Site74) (pay:∀ (d:Line53) (C:ℤ),udV .skip 128 d C → 0≤d.total 128 z.db (2*z.dt+z.du) z.back z.dt z.x14 ((z.x18-z.x19)/2) z.x10 (z.x17+z.x15-z.x19) (z.x15-2*z.x19) (z.x4+z.x5) z.x5 z.x6 (z.x8-z.x27) z.joint z.cr z.xr z.sr+C*z.mix):F879 z:=
 let d:Line53:=⟨10000003000,3000,-9999997000,1196261098,7112256204,-8308501302,-2186744297,0,731049730,3280605709,246275695,599480154,-2827338280,100,70067017,238762956,203509702⟩
 _lC 1 d 0 (by decide +kernel) (pay d 0 ⟨by decide,by decide,by decide,uCBM⟩)
theorem uCL2 (z:Site74) (pay:∀ (d:Line53),ub6 .even 32 d → 0≤d.total 32 z.db (2*z.dt+z.du) z.back z.dt z.x14 ((z.x18-z.x19)/2) z.x10 (z.x17+z.x15-z.x19) (z.x15-2*z.x19) (z.x4+z.x5) z.x5 z.x6 (z.x8-z.x27) z.joint z.cr z.xr z.sr):F880 z:=
 let d:Line53:=⟨33329659264,10980515155,-21632463749,6114180757,4702073118,-6131975375,-6149775033,-298143942,1483303212,6102309341,0,676682936,8000,0,0,0,0⟩
 _l0 1 d (by decide +kernel) (pay d ⟨by decide,by decide,by decide,⟨by decide,by decide,uCRE⟩⟩)
theorem u2E (z:Site74) (pay:∀ (d:Line53),ub6 .g 32 d → 0≤d.total 32 z.db (2*z.dt+z.du) z.back z.dt z.x14 ((z.x18-z.x19)/2) z.x10 (z.x17+z.x15-z.x19) (z.x15-2*z.x19) (z.x4+z.x5) z.x5 z.x6 (z.x8-z.x27) z.joint z.cr z.xr z.sr):F881 z:=
 let d:Line53:=⟨12274767480,8158260031,-23060216746,5091863207,6438250526,-5137679725,-3066378344,94070585,195221372,1152035274,0,960,-3459533873,2120,360315922,23459155,216432761⟩
 _l0 1 d (by decide +kernel) (pay d ⟨by decide,by decide,by decide,uDCE⟩)
theorem uAgW (z:Site74) (pay:∀ (d:Line53),ub6 .f 32 d → 0≤d.total 32 z.db (2*z.dt+z.du) z.back z.dt z.x14 ((z.x18-z.x19)/2) z.x10 (z.x17+z.x15-z.x19) (z.x15-2*z.x19) (z.x4+z.x5) z.x5 z.x6 (z.x8-z.x27) z.joint z.cr z.xr z.sr):F882 z:=
 let d:Line53:=⟨12044541781,7950727979,-23277198969,5035204393,6675265067,-7004502759,-2195712229,0,1790188599,3171521661,0,746595080,-4438470620,2120,363706269,0,99454923⟩
 _l0 1 d (by decide +kernel) (pay d ⟨by decide,by decide,by decide,uDCB⟩)
theorem uAgX (z:Site74) (pay:∀ (d:Line53),ub6 .p 128 d → 0≤d.total 128 z.db (2*z.dt+z.du) z.back z.dt z.x14 ((z.x18-z.x19)/2) z.x10 (z.x17+z.x15-z.x19) (z.x15-2*z.x19) (z.x4+z.x5) z.x5 z.x6 (z.x8-z.x27) z.joint z.cr z.xr z.sr):F883 z:=
 let d:Line53:=⟨30000003000,17654439558,-27686573758,6678901266,15995940347,-22674825613,-5658032266,0,1346192221,5000,476659045,706405376,-7752431604,100,323664057,532872265,809860763⟩
 _l0 2 d (by decide +kernel) (pay d ⟨by decide,by decide,by decide,uCgP⟩)
theorem uAyq (z:Site74) (pay:∀ (d:Line53),ub6 .p 32 d → 0≤d.total 32 z.db (2*z.dt+z.du) z.back z.dt z.x14 ((z.x18-z.x19)/2) z.x10 (z.x17+z.x15-z.x19) (z.x15-2*z.x19) (z.x4+z.x5) z.x5 z.x6 (z.x8-z.x27) z.joint z.cr z.xr z.sr):F884 z:=
 let d:Line53:=⟨14072809312,9990687148,-23887214711,5840446282,6378281561,-3434276745,-3599992132,0,364867523,213579947,0,463051179,-3330401495,2120,261139767,112097999,324925093⟩
 _l0 1 d (by decide +kernel) (pay d ⟨by decide,by decide,by decide,uDCI⟩)
theorem uAgY (z:Site74) (pay:∀ (d:Line53),ub6 .p 32 d → 0≤d.total 32 z.db (2*z.dt+z.du) z.back z.dt z.x14 ((z.x18-z.x19)/2) z.x10 (z.x17+z.x15-z.x19) (z.x15-2*z.x19) (z.x4+z.x5) z.x5 z.x6 (z.x8-z.x27) z.joint z.cr z.xr z.sr):F885 z:=
 let d:Line53:=⟨21154794155,5577398577,-24570021570,6091435566,6193592719,-3125109000,-3668396288,0,321572142,5000,0,6000,-3268964386,1482053253,267738187,50818005,340927270⟩
 _l0 1 d (by decide +kernel) (pay d ⟨by decide,by decide,by decide,uCgo⟩)
theorem uAT4 (z:Site74) (pay:∀ (d:Line53),ub6 .g 256 d → 0≤d.total 256 z.db (2*z.dt+z.du) z.back z.dt z.x14 ((z.x18-z.x19)/2) z.x10 (z.x17+z.x15-z.x19) (z.x15-2*z.x19) (z.x4+z.x5) z.x5 z.x6 (z.x8-z.x27) z.joint z.cr z.xr z.sr):F886 z:=
 let d:Line53:=⟨31203934204,15601968602,-24570021570,5381490481,6903537804,-12285012285,-3338924790,0,230528927,8084015582,0,100000006000,-3639736110,16012,350090408,0,248820053⟩
 _l0 1 d (by decide +kernel) (pay d ⟨by decide,by decide,by decide,uDBH⟩)
theorem uCL3 (z:Site74) (pay:∀ (d:Line53),ub6 .g 128 d → 0≤d.total 128 z.db (2*z.dt+z.du) z.back z.dt z.x14 ((z.x18-z.x19)/2) z.x10 (z.x17+z.x15-z.x19) (z.x15-2*z.x19) (z.x4+z.x5) z.x5 z.x6 (z.x8-z.x27) z.joint z.cr z.xr z.sr):F887 z:=
 let d:Line53:=⟨31203934204,15601968602,-24570021570,5432177391,6852850894,-4430800756,-3337834626,0,300611302,16715818041,0,100000006000,-3691263584,100,363242458,0,248699972⟩
 _l0 1 d (by decide +kernel) (pay d ⟨by decide,by decide,by decide,uDBG⟩)
theorem uAgZ (z:Site74) (pay:∀ (d:Line53),ub6 .g 128 d → 0≤d.total 128 z.db (2*z.dt+z.du) z.back z.dt z.x14 ((z.x18-z.x19)/2) z.x10 (z.x17+z.x15-z.x19) (z.x15-2*z.x19) (z.x4+z.x5) z.x5 z.x6 (z.x8-z.x27) z.joint z.cr z.xr z.sr):F888 z:=
 let d:Line53:=⟨21875003000,5937503000,-24999997000,5541254825,6958745575,-12500000000,-3429088624,0,242732653,16411862820,0,200,-3669129847,10,345992010,0,253906890⟩
 _l0 1 d (by decide +kernel) (pay d ⟨by decide,by decide,by decide,(uA2k (P:=128) (by decide))⟩)
end ProximityPrize.SubmissionBinaryLower.uga.Frame
