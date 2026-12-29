import ProximityPrize.SubmissionBinaryLower.PriceBlock85x10
import ProximityPrize.SubmissionBinaryLower.SpRateF73
import ProximityPrize.SubmissionBinaryLower.BranchP64Cert0x66
import ProximityPrize.SubmissionBinaryLower.PriceMix74
import ProximityPrize.SubmissionBinaryLower.PriceRate74x10
import ProximityPrize.SubmissionBinaryLower.PriceRate74x22
import ProximityPrize.SubmissionBinaryLower.PriceRate74x40
import ProximityPrize.SubmissionBinaryLower.PriceRate74x46
import ProximityPrize.SubmissionBinaryLower.PriceRate74x8
import ProximityPrize.SubmissionBinaryLower.PriceRate74x39
import ProximityPrize.SubmissionBinaryLower.PriceRate74x56
import ProximityPrize.SubmissionBinaryLower.PriceRate74x47
import ProximityPrize.SubmissionBinaryLower.PriceRate74x7
import ProximityPrize.SubmissionBinaryLower.PriceRate74x54
import ProximityPrize.SubmissionBinaryLower.PriceRate74x57
import ProximityPrize.SubmissionBinaryLower.PriceRate74x9
import ProximityPrize.SubmissionBinaryLower.PriceRows85
import ProximityPrize.SubmissionBinaryLower.Rates85BranchA32Cert0x66
import ProximityPrize.SubmissionBinaryLower.Rates85BranchE128Cert0x66
import ProximityPrize.SubmissionBinaryLower.Rates85Join70E64
import ProximityPrize.SubmissionBinaryLower.Rates85Join70F32
import ProximityPrize.SubmissionBinaryLower.Rates85Ledger65_s6_5_01
import ProximityPrize.SubmissionBinaryLower.Rates85PointA3263
import ProximityPrize.SubmissionBinaryLower.Rates85PointG32Psi63
import ProximityPrize.SubmissionBinaryLower.Rates85PointG32Skip63
import ProximityPrize.SubmissionBinaryLower.Rates85PointP3263
import ProximityPrize.SubmissionBinaryLower.Rates85ScoreBands69
import ProximityPrize.SubmissionBinaryLower.Rates85StableE12863
import ProximityPrize.SubmissionBinaryLower.Rates85StableF6463
import ProximityPrize.SubmissionBinaryLower.Rates85StationaryG64Bound64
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
private theorem xcJ {z:wb9} {r:R} {P:ℤ} (mR:ℕ) (d:Line53) (C cz:ℤ) (hc:Lift85.chk r mR d.n d.b d.v d.k d.r d.e d.w d.a d.c d.j d.p d.t d.g d.z d.l d.x d.s P C 0 0 0 cz false true=true) (ha:z.x20=z.x8-z.x27) (hz:2*z.dt+z.du=0) (h:0<=d.total P z.db (2*z.dt+z.du) z.back z.dt z.x14 ((z.x18-z.x19)/2) z.x10 (z.x17+z.x15-z.x19) (z.x15-2*z.x19) (z.x4+z.x5) z.x5 z.x6 (z.x8-z.x27) z.joint z.cr z.xr z.sr+C*z.mix):holds (coords z) r:=Lift85.jI5 hc ha hz h
private theorem qMO {z:wb9} {r:R} {P:ℤ} (mR:ℕ) (d:Line53) (hc:Lift85.chk r mR d.n d.b d.v d.k d.r d.e d.w d.a d.c d.j d.p d.t d.g d.z d.l d.x d.s P 0 0 0 0 0 false true=true) (ha:z.x20=z.x8-z.x27) (h:0<=d.total P z.db (2*z.dt+z.du) z.back z.dt z.x14 ((z.x18-z.x19)/2) z.x10 (z.x17+z.x15-z.x19) (z.x15-2*z.x19) (z.x4+z.x5) z.x5 z.x6 (z.x8-z.x27) z.joint z.cr z.xr z.sr):holds (coords z) r:=Lift85.FMm hc ha h
private theorem jHT {z:wb9} {r:R} {P:ℤ} (mR:ℕ) (d:Line53) (cz:ℤ) (hc:Lift85.chk r mR d.n d.b d.v d.k d.r d.e d.w d.a d.c d.j d.p d.t d.g d.z d.l d.x d.s P 0 0 0 0 cz false true=true) (ha:z.x20=z.x8-z.x27) (hz:2*z.dt+z.du=0) (h:0<=d.total P z.db (2*z.dt+z.du) z.back z.dt z.x14 ((z.x18-z.x19)/2) z.x10 (z.x17+z.x15-z.x19) (z.x15-2*z.x19) (z.x4+z.x5) z.x5 z.x6 (z.x8-z.x27) z.joint z.cr z.xr z.sr):holds (coords z) r:=Lift85.FP3 hc ha hz h
private abbrev T0 (g:ℤ) (z:wb9) (d:Line53):=d.total g z.db (2*z.dt+z.du) z.back z.dt z.x14 ((z.x18-z.x19)/2) z.x10 (z.x17+z.x15-z.x19) (z.x15-2*z.x19) (z.x4+z.x5) z.x5 z.x6 (z.x8-z.x27) z.joint z.cr z.xr z.sr
theorem FDQ (z:wb9) (pay:∀ (d:Line53),ub6 .p 64 d -> 0<=T0 64 z d):F401 z:=
 let d:Line53:=⟨31351801,15676026,-24569925,5890677,6394885,-12284962,-4225125,0,749309,9190608,0,5000000000,-2774238,20,59686,290323,277429⟩
 _l0 1 d (by decide +kernel) (pay d ⟨by decide,by decide,by decide,uD0W⟩)
theorem xOO (z:wb9) (pay:∀ (d:Line53),ub6 .a 512 d -> 0<=T0 512 z d):F402 z:=
 let d:Line53:=⟨31351801,15676026,-24569925,6142706,6142856,-12284962,-1161566,0,3806295,14467114,0,5000000000,-5837957,1827018,317628,0,304500⟩
 _l0 1 d (by decide +kernel) (pay d ⟨by decide,by decide,by decide,(uAnI (P:=512) (by decide))⟩)
theorem xNz (z:wb9) (pay:∀ (d:Line53),ub6 .a 1024 d -> 0<=T0 1024 z d):F403 z:=
 let d:Line53:=⟨31351801,15676026,-24569925,6142706,6142856,-12284962,-1161566,0,3806295,14467114,0,5000000000,-5837957,1827018,317628,0,304500⟩
 _l0 1 d (by decide +kernel) (pay d ⟨by decide,by decide,by decide,(uAnI (P:=1024) (by decide))⟩)
theorem VBZ (z:wb9) (pay:∀ (d:Line53),ub6 .a 2048 d -> 0<=T0 2048 z d):F404 z:=
 let d:Line53:=⟨31351801,15676026,-24569925,6142706,6142856,-12284962,-1161566,0,3806295,14467114,0,5000000000,-5837957,1827018,317628,0,304500⟩
 _l0 1 d (by decide +kernel) (pay d ⟨by decide,by decide,by decide,(uAnI (P:=2048) (by decide))⟩)
theorem zvz (z:wb9) (pay:∀ (d:Line53),ub6 .g 64 d -> 0<=T0 64 z d):xub z:=
 let d:Line53:=⟨8757433,15626886,-24569925,5229199,7056364,-12284962,-3527985,0,412951,14078670,0,5000000000,-3516629,20,328781,0,244617⟩
 _l0 1 d (by decide +kernel) (pay d ⟨by decide,by decide,by decide,uBYY⟩)
theorem FIW (z:wb9) (pay:∀ (d:Line53),ub6 .even 1024 d -> 0<=T0 1024 z d):F406 z:=
 let d:Line53:=⟨32402856,16200099,-25212982,7168036,5439055,-1815003,-7198772,1178919,1790730,50,0,5000000000,265,0,0,0,0⟩
 _l0 1 d (by decide +kernel) (pay d ⟨by decide,by decide,by decide,⟨by decide,by decide,(uDdr (P:=1024) (by decide))⟩⟩)
theorem FrI (z:wb9) (pay:∀ (d:Line53),ub6 .even 64 d -> 0<=T0 64 z d):F407 z:=
 let d:Line53:=⟨22415780,6206914,-25238053,7206393,5413234,-12619027,-7198870,892993,1778479,10823149,0,5000000000,206,0,0,0,0⟩
 _l0 1 d (by decide +kernel) (pay d ⟨by decide,by decide,by decide,⟨by decide,by decide,uBYc⟩⟩)
theorem ViQ (z:wb9) (pay:∀ (d:Line53),ub6 .even 64 d -> 0<=T0 64 z d):F408 z:=
 let d:Line53:=⟨32402856,16200099,-25212982,7176745,5430346,-1874773,-7284340,1178919,1961709,50,0,5000000000,370,0,0,0,0⟩
 _l0 1 d (by decide +kernel) (pay d ⟨by decide,by decide,by decide,⟨by decide,by decide,uDdt⟩⟩)
theorem xTR (z:wb9) (pay:∀ (d:Line53),ub6 .f 32 d -> 0<=T0 32 z d):Ftz z:=
 let d:Line53:=⟨32402856,16200099,-25212982,5805843,6801247,-12606491,-2361413,1178919,1786060,27570969,0,5000000000,-5210257,20,558406,0,99223⟩
 _l0 1 d (by decide +kernel) (pay d ⟨by decide,by decide,by decide,uD0T⟩)
theorem xhR (z:wb9) (pay:∀ (d:Line53),ub6 .p 32 d -> 0<=T0 32 z d):F410 z:=
 let d:Line53:=⟨19181473,17303765,-16250221,4554853,8873374,-13427627,-4021337,0,625702,50,244304,2232034,-3624190,701408,44617,101233,523679⟩
 _l0 1 d (by decide +kernel) (pay d ⟨by decide,by decide,by decide,uC7W⟩)
theorem xWU (z:wb9) (pay:∀ (d:Line53),ub6 .f 32 d -> 0<=T0 32 z d):F411 z:=
 let d:Line53:=⟨18540540,17517523,-16452444,4584629,9010005,-13594034,-1700649,0,2473057,50,247329,2894909,-6022633,0,384569,94624,140018⟩
 _l0 1 d (by decide +kernel) (pay d ⟨by decide,by decide,by decide,uC7S⟩)
theorem xiC (z:wb9) (pay:∀ (d:Line53) (C:ℤ),udV .psi 32 d C -> 0<=T0 32 z d+C*z.mix):jTS z:=
 let d:Line53:=⟨17773454,17773354,-16694470,4527347,9266448,-13793195,-3155729,0,143519,50,250950,1618444,-4647349,20,410616,0,166709⟩
 _lC 1 d 250758 (by decide +kernel) (pay d 250758 ⟨by decide,by decide,by decide,uCXd⟩)
theorem xT1 (z:wb9) (pay:∀ (d:Line53),ub6 .a 32 d -> 0<=T0 32 z d):F413 z:=
 let d:Line53:=⟨17773454,17773354,-16694470,6571981,7221814,-13793195,-1339487,0,2406226,50,250950,1504247,-6471978,1283510,414185,535521,213915⟩
 _l0 1 d (by decide +kernel) (pay d ⟨by decide,by decide,by decide,uC7O⟩)
theorem qn6 (z:wb9) (pay:∀ (d:Line53) (C:ℤ),udV .skip 32 d C -> 0<=T0 32 z d+C*z.mix):Fab z:=
 let d:Line53:=⟨18094073,17666424,-16593310,3967370,9743182,-13709952,-4263857,0,786705,50,249437,1585774,-3581316,0,0,140710,351026⟩
 _lC 1 d 0 (by decide +kernel) (pay d 0 ⟨by decide,by decide,by decide,uCXe⟩)
theorem xUB (z:wb9) (pay:∀ (d:Line53) (C:ℤ),udV .aux 32 d C -> 0<=T0 32 z d+C*z.mix):F415 z:=
 let d:Line53:=⟨17141283,17984189,-16893928,6359680,7598247,-13957328,-1322748,0,2002446,50,253935,1142783,-6636298,1195607,427245,315446,110229⟩
 _lC 1 d 199265 (by decide +kernel) (pay d 199265 ⟨by decide,by decide,by decide,uCXc⟩)
theorem xO1 (z:wb9) (pay:∀ (d:Line53),ub6 .a 256 d -> 0<=T0 256 z d):F416 z:=
 let d:Line53:=⟨18615896,15706420,-16428668,4985999,8589070,-13574469,0,0,4640071,50,246974,3601286,-8033214,2269730,456859,177168,378288⟩
 _l0 1 d (by decide +kernel) (pay d ⟨by decide,by decide,by decide,uBWm⟩)
theorem VvP (z:wb9) (pay:∀ (d:Line53),ub6 .a 2048 d -> 0<=T0 2048 z d):F417 z:=
 let d:Line53:=⟨32703153,1351701,-29139949,7402007,7168567,-5893670,-1424432,0,4457824,50,0,5000000000,-6811545,2139752,365567,0,356622⟩
 _l0 1 d (by decide +kernel) (pay d ⟨by decide,by decide,by decide,(uDdq (P:=2048) (by decide))⟩)
theorem xVG (z:wb9) (pay:∀ (d:Line53),ub6 .f 32 d -> 0<=T0 32 z d):F418 z:=
 let d:Line53:=⟨17662273,17810434,-16729549,4841073,8981588,-13822061,-1702505,0,2884682,21100895,251475,2104480,-6676885,0,467304,0,160257⟩
 _l0 1 d (by decide +kernel) (pay d ⟨by decide,by decide,by decide,uC7T⟩)
theorem xWD (z:wb9) (pay:∀ (d:Line53) (C:ℤ),udV .aux 32 d C -> 0<=T0 32 z d+C*z.mix):F419 z:=
 let d:Line53:=⟨17666459,17809038,-16728228,5583983,8237592,-13820975,-952758,0,3672310,27642099,251455,2111051,-7575330,1864541,569401,0,70719⟩
 _lC 1 d 310753 (by decide +kernel) (pay d 310753 ⟨by decide,by decide,by decide,uCXb⟩)
theorem zS9 (z:wb9) (pay:∀ (d:Line53),ub6 .g 32 d -> 0<=T0 32 z d):qM5 z:=
 let d:Line53:=⟨35266273,2633261,-30632811,7130991,8186014,-15316406,-4349901,0,216028,10562446,0,5000000000,-4226529,20,478639,0,256891⟩
 _l0 1 d (by decide +kernel) (pay d ⟨by decide,by decide,by decide,uDdw⟩)
theorem Vni (z:wb9) (pay:∀ (d:Line53),ub6 .even 128 d -> 0<=T0 128 z d):XfS z:=
 let d:Line53:=⟨17638632,2515766,-30528739,8939157,6325813,-2047446,-8699225,1186881,2111747,50,0,5000000000,14939,0,0,0,0⟩
 _l0 1 d (by decide +kernel) (pay d ⟨by decide,by decide,by decide,⟨by decide,by decide,uCrM⟩⟩)
theorem xRp (z:wb9) (pay:∀ (d:Line53),ub6 .even 1024 d -> 0<=T0 1024 z d):F422 z:=
 let d:Line53:=⟨35057084,2527347,-30538998,8709879,6560220,-2169476,-8699656,1069893,2125578,50,0,5000000000,7012,0,0,0,0⟩
 _l0 1 d (by decide +kernel) (pay d ⟨by decide,by decide,by decide,⟨by decide,by decide,(uDds (P:=1024) (by decide))⟩⟩)
theorem Fmp (z:wb9) (pay:∀ (d:Line53),ub6 .even 32 d -> 0<=T0 32 z d):F423 z:=
 let d:Line53:=⟨34845242,2420213,-30452804,9584708,5642294,-15226402,-8904755,2052879,2583109,30452954,0,5000000000,50,0,0,0,0⟩
 _l0 1 d (by decide +kernel) (pay d ⟨by decide,by decide,by decide,⟨by decide,by decide,uC9B⟩⟩)
theorem FC1 (z:wb9) (pay:∀ (d:Line53),ub6 .p 64 d -> 0<=T0 64 z d):F424 z:=
 let d:Line53:=⟨80652459,30323473,-47251074,19304718,19813251,-39117368,-12163137,2335810,1257436,50,0,5000000000,-9775631,20,420693,664315,1019641⟩
 _l0 2 d (by decide +kernel) (pay d ⟨by decide,by decide,by decide,uBXB⟩)
theorem VuH (z:wb9) (pay:∀ (d:Line53),ub6 .even 64 d -> 0<=T0 64 z d):F425 z:=
 let d:Line53:=⟨146106668,48041644,-94501058,28304688,18946441,-21592948,-26906982,-1622633,6563435,15565055,0,5000000000,50,0,0,0,0⟩
 _l0 2 d (by decide +kernel) (pay d ⟨by decide,by decide,by decide,⟨by decide,by decide,uBYd⟩⟩)
theorem Fvr (z:wb9) (pay:∀ (d:Line53) (C:ℤ),udV .psi 32 d C -> 0<=d.total 32 z.db (2*z.dt+z.du) z.back z.dt z.x14 ((z.x18-z.x19)/2) z.x10 (z.x17+z.x15-z.x19) (z.x15-2*z.x19) (z.x4+z.x5) z.x5 z.x6 (z.x8-z.x27) z.joint z.cr z.xr z.sr+C*z.mix) (ha:z.x20=z.x8-z.x27) (hz:2*z.dt+z.du=0):F426 z:=le_refl (0:ℚ)
theorem Fpu (z:wb9) (pay:∀ (d:Line53) (C:ℤ),udV .psi 128 d C -> 0<=d.total 128 z.db (2*z.dt+z.du) z.back z.dt z.x14 ((z.x18-z.x19)/2) z.x10 (z.x17+z.x15-z.x19) (z.x15-2*z.x19) (z.x4+z.x5) z.x5 z.x6 (z.x8-z.x27) z.joint z.cr z.xr z.sr+C*z.mix) (ha:z.x20=z.x8-z.x27) (hz:2*z.dt+z.du=0):F427 z:=
 let d:Line53:=⟨50744401,16934062,-100000000,18795834,31261785,83067248,-16977271,-7428029,773739,-100000000,0,100000000,-10489671,55284,1211453,29044,342736⟩
 xcJ 2 d 498445 14856058 (by decide +kernel) ha hz (pay d 498445 ⟨by decide,by decide,by decide,uDDF⟩)
theorem Vr9 (z:wb9) (pay:∀ (d:Line53) (C:ℤ),udV .skip 256 d C -> 0<=d.total 256 z.db (2*z.dt+z.du) z.back z.dt z.x14 ((z.x18-z.x19)/2) z.x10 (z.x17+z.x15-z.x19) (z.x15-2*z.x19) (z.x4+z.x5) z.x5 z.x6 (z.x8-z.x27) z.joint z.cr z.xr z.sr+C*z.mix) (ha:z.x20=z.x8-z.x27):F428 z:=le_refl (0:ℚ)
theorem zq1 (z:wb9) (pay:∀ (d:Line53) (C:ℤ),udV .skip 256 d C -> 0<=T0 256 z d+C*z.mix):xrX z:=le_refl (0:ℚ)
theorem xO2 (z:wb9) (pay:∀ (d:Line53),ub6 .p 256 d -> 0<=T0 256 z d):VY2 z:=
 let d:Line53:=⟨100000000,4547970,-100000000,24703256,25336088,-10620589,-16149184,0,2242107,-3114286,0,100000000,-12188005,3292805,501711,847497,1274517⟩
 _l0 2 d (by decide +kernel) (pay d ⟨by decide,by decide,by decide,uDDj⟩)
theorem FY2 (z:wb9) (pay:∀ (d:Line53),ub6 .even 2048 d -> 0<=d.total 2048 z.db (2*z.dt+z.du) z.back z.dt z.x14 ((z.x18-z.x19)/2) z.x10 (z.x17+z.x15-z.x19) (z.x15-2*z.x19) (z.x4+z.x5) z.x5 z.x6 (z.x8-z.x27) z.joint z.cr z.xr z.sr) (ha:z.x20=z.x8-z.x27):F431 z:=
 let d:Line53:=⟨100000000,65275436,-100000000,29191104,20973882,-50000000,-28554940,5768749,6917188,0,0,100000000,164986,0,0,0,0⟩
 qMO 2 d (by decide +kernel) ha (pay d ⟨by decide,by decide,by decide,⟨by decide,by decide,uDE5⟩⟩)
theorem zCO (z:wb9) (pay:∀ (d:Line53),ub6 .even 512 d -> 0<=T0 512 z d):xRj z:=
 let d:Line53:=⟨57895058,63722333,-100000000,28493256,21519003,-33412290,-28567431,-404926,7051567,-17,0,100000000,63703,0,0,0,0⟩
 _l0 2 d (by decide +kernel) (pay d ⟨by decide,by decide,by decide,⟨by decide,by decide,uBDD⟩⟩)
theorem xTq (z:wb9) (pay:∀ (d:Line53),ub6 .even 512 d -> 0<=d.total 512 z.db (2*z.dt+z.du) z.back z.dt z.x14 ((z.x18-z.x19)/2) z.x10 (z.x17+z.x15-z.x19) (z.x15-2*z.x19) (z.x4+z.x5) z.x5 z.x6 (z.x8-z.x27) z.joint z.cr z.xr z.sr) (ha:z.x20=z.x8-z.x27) (hz:2*z.dt+z.du=0):F433 z:=
 let d:Line53:=⟨57895058,63722333,-100000000,28493256,21519003,-33412290,-28567431,-404926,7051567,-17,0,100000000,63703,0,0,0,0⟩
 jHT 2 d 809852 (by decide +kernel) ha hz (pay d ⟨by decide,by decide,by decide,⟨by decide,by decide,uBDD⟩⟩)
theorem xSw (z:wb9) (pay:∀ (d:Line53),ub6 .f 32 d -> 0<=T0 32 z d):F434 z:=le_refl (0:ℚ)
theorem xm7 (z:wb9) (pay:∀ (d:Line53) (C:ℤ),udV .aux 1024 d C -> 0<=T0 1024 z d+C*z.mix):F435 z:=le_refl (0:ℚ)
theorem VkU (z:wb9) (pay:∀ (d:Line53) (C E:ℤ),uiA .psi 32 d C E -> 0<=T0 32 z d+C*z.mix+E*z.x23):F436 z:=le_refl (0:ℚ)
theorem Flg (z:wb9) (pay:∀ (d:Line53),ub6 .even 64 d -> 0<=d.total 64 z.db (2*z.dt+z.du) z.back z.dt z.x14 ((z.x18-z.x19)/2) z.x10 (z.x17+z.x15-z.x19) (z.x15-2*z.x19) (z.x4+z.x5) z.x5 z.x6 (z.x8-z.x27) z.joint z.cr z.xr z.sr) (ha:z.x20=z.x8-z.x27):F437 z:=
 let d:Line53:=⟨100000000,206362,-100000000,28590342,21616020,6057440,-29043814,14393139,7984447,69014319,0,100000000,206362,0,0,0,0⟩
 qMO 2 d (by decide +kernel) ha (pay d ⟨by decide,by decide,by decide,⟨by decide,by decide,uBCz⟩⟩)
theorem qEg (z:wb9) (pay:∀ (d:Line53),ub6 .even 64 d -> 0<=T0 64 z d):VKy z:=
 let d:Line53:=⟨100000000,206362,-100000000,28590342,21616020,6057440,-29043814,14393139,7984447,69014319,0,100000000,206362,0,0,0,0⟩
 _l0 2 d (by decide +kernel) (pay d ⟨by decide,by decide,by decide,⟨by decide,by decide,uBCz⟩⟩)
theorem xWT (z:wb9) (pay:∀ (d:Line53) (C:ℤ),udV .aux 64 d C -> 0<=T0 64 z d+C*z.mix):F439 z:=le_refl (0:ℚ)
theorem Fmz (z:wb9) (pay:∀ (d:Line53) (C:ℤ),udV .psi 64 d C -> 0<=d.total 64 z.db (2*z.dt+z.du) z.back z.dt z.x14 ((z.x18-z.x19)/2) z.x10 (z.x17+z.x15-z.x19) (z.x15-2*z.x19) (z.x4+z.x5) z.x5 z.x6 (z.x8-z.x27) z.joint z.cr z.xr z.sr+C*z.mix) (ha:z.x20=z.x8-z.x27):F440 z:=le_refl (0:ℚ)
theorem zeJ (z:wb9) (pay:∀ (d:Line53) (C:ℤ),udV .psi 64 d C -> 0<=T0 64 z d+C*z.mix):qAp z:=
 let d:Line53:=⟨100000000,7812228,-100000000,23507302,27175860,-50618864,-15521817,3255101,2227281,100000000,0,100000000,-13538107,0,1129448,14576,860433⟩
 _lC 2 d 229560 (by decide +kernel) (pay d 229560 ⟨by decide,by decide,by decide,uBDW⟩)
theorem FBk (z:wb9) (pay:∀ (d:Line53) (C E:ℤ),uiA .psi 256 d C E -> 0<=T0 256 z d+C*z.mix+E*z.x23):F442 z:=le_refl (0:ℚ)
theorem xRb (z:wb9) (pay:∀ (d:Line53),ub6 .f 512 d -> 0<=T0 512 z d):F443 z:=le_refl (0:ℚ)
theorem xPX (z:wb9) (pay:∀ (d:Line53) (C:ℤ),udV .skip 2048 d C -> 0<=T0 2048 z d+C*z.mix):F444 z:=
 let d:Line53:=⟨100000000,152350,-100000000,25474260,28791544,-54113454,-20212707,0,3327377,-83084900,0,100000000,-10122303,100000000,146457,0,1178834⟩
 _lC 2 d 0 (by decide +kernel) (pay d 0 ⟨by decide,by decide,by decide,uDE2⟩)
theorem FNQ (z:wb9) (pay:∀ (d:Line53),ub6 .p 32 d -> 0<=d.total 32 z.db (2*z.dt+z.du) z.back z.dt z.x14 ((z.x18-z.x19)/2) z.x10 (z.x17+z.x15-z.x19) (z.x15-2*z.x19) (z.x4+z.x5) z.x5 z.x6 (z.x8-z.x27) z.joint z.cr z.xr z.sr) (ha:z.x20=z.x8-z.x27):F445 z:=le_refl (0:ℚ)
theorem uCIe (z:wb9) (pay:∀ (d:Line53),ub6 .p 32 d -> 0<=T0 32 z d):F446 z:=le_refl (0:ℚ)
theorem uCIf (z:wb9) (pay:∀ (d:Line53),ub6 .a 128 d -> 0<=T0 128 z d):F447 z:=le_refl (0:ℚ)
theorem uAwQ (z:wb9) (pay:∀ (d:Line53),ub6 .even 128 d -> 0<=T0 128 z d):Xed z:=
 let d:Line53:=⟨83707998,72780253,-135474716,39326998,28410960,-9290281,-38604974,-2887888,9472589,50,0,5000000000,50,0,0,0,0⟩
 _l0 2 d (by decide +kernel) (pay d ⟨by decide,by decide,by decide,⟨by decide,by decide,uC9A⟩⟩)
theorem uAfd (z:wb9) (pay:∀ (d:Line53) (C:ℤ),udV .aux 128 d C -> 0<=T0 128 z d+C*z.mix):F449 z:=le_refl (0:ℚ)
theorem uCIg (z:wb9) (pay:∀ (d:Line53),ub6 .even 64 d -> 0<=T0 64 z d):F450 z:=
 let d:Line53:=⟨162612507,76298920,-84725426,39501868,28960655,-9697482,-39264488,-1566833,10067052,50,0,5000000000,50,0,0,0,0⟩
 _l0 2 d (by decide +kernel) (pay d ⟨by decide,by decide,by decide,⟨by decide,by decide,uCnv⟩⟩)
theorem uCIh (z:wb9) (pay:∀ (d:Line53) (C E:ℤ),u9u .skip 32 d C E -> 0<=T0 32 z d+C*z.mix+E*z.trial):F451 z:=le_refl (0:ℚ)
theorem uAwR (z:wb9) (pay:∀ (d:Line53),ub6 .even 32 d -> 0<=T0 32 z d):F452 z:=le_refl (0:ℚ)
theorem uCIi (z:wb9) (pay:∀ (d:Line53),ub6 .a 64 d -> 0<=T0 64 z d):F453 z:=
 let d:Line53:=⟨51536180,94734527,-143797368,39756202,32143083,-71898684,-11779729,0,11495864,70042072,0,5000000000,-29243568,5974807,2149175,1903317,995798⟩
 _l0 2 d (by decide +kernel) (pay d ⟨by decide,by decide,by decide,uBYb⟩)
theorem uAwS (z:wb9) (pay:∀ (d:Line53),ub6 .f 64 d -> 0<=T0 64 z d):F454 z:=
 let d:Line53:=⟨100000360,350,-93793538,35526298,42053771,-25297564,-15340958,0,12954346,50,0,150000500,-28028758,0,1609579,0,719683⟩
 _l0 2 d (by decide +kernel) (pay d ⟨by decide,by decide,by decide,uDd3⟩)
theorem uCIj (z:wb9) (pay:∀ (d:Line53),ub6 .even 64 d -> 0<=T0 64 z d):F455 z:=
 let d:Line53:=⟨167421866,83703824,-82177633,44207726,32196067,-10743134,-43795930,-1820428,11188665,50,0,5000000000,50,0,0,0,0⟩
 _l0 2 d (by decide +kernel) (pay d ⟨by decide,by decide,by decide,⟨by decide,by decide,uCnu⟩⟩)
end uga.Frame
section
namespace ube.ubf
theorem zEk:JRulesB72 .e .psi 128 ⟨30339569,26683295,-32687780,5591757,20885500,-26477117,-4403145,0,4000000010,43598271,644031,1665812,-11552465,4252893,1091719,0,616899⟩ 16225 384062:=by
 constructor
 ·intro k r e w a H c b v i p T u z L xT yT yW yJ h lev hb0 hz cost mix jet _ _ _
  norm_num[ubJ] at lev
  subst H
  obtain ⟨re,un,um,V,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have A:=le_max_right (T-2) 0
  have B:=h.q.hv.1
  have C:=h.q.hc
  have D:=h.q.hL
  have F:=h.q.he.1
  have G:=h.q.hr
  have J:=h.cz
  have K:=h.bi
  have P:=h.limit
  have U:=h.pay.pos
  have m:=h.q.hv.2
  have n:=h.q.he.2
  have x:=h.q.hi
  have YG:=h.pay.pole.1
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨o,W,R,kz,YH,az,ar⟩:=h.noG hz
  simp only[Zero,ubq,psiSpec] at mix
  change Zero45 _ _ _ _ _ at cost
  simp only[Zero,urn,eSpec] at jet
  obtain ⟨E,I,YK,g⟩|⟨E,I⟩|⟨E,I⟩|⟨E,I⟩|⟨E,I⟩:=cost
  ·have S:0<=yJ:=by clear*-jet E h;have:=h.cz;omega
   obtain ⟨YD,Q,YE,YA⟩|⟨YD,Q,YE,YA,YJ⟩:=uqn (mix) E (by decide)
   ·obtain ⟨O,f⟩|⟨O,f⟩|⟨O,f,s,j⟩|⟨O,f,s,j⟩|⟨O,f,s,j⟩|⟨O,f,s,j⟩|⟨O,f,s,j⟩:=h.ucJ
    ·exact ZlI 9 h.so E R W YA S U g I O K J A x un B C
    ·obtain M|M:=step53 i (0)
     ·exact ZlI 16 h.q.hK E R W YA S U g V I J A K h.b0 B un C
     ·obtain N|N:=step53 k (-1)
      ·exact ZlI 11 YA S h.so h.b0 U g YG I J A o B uk G M N C
      ·exact ZlI 12 YA S U g I K o m J V E O A G N M C
    ·obtain M|M:=ubS (show (a-a%2)%2=0 by omega) (by decide) (1)
     ·exact ZlS 24 s f E R YA S U g I o n K J V O A x C
     ·exact Zqq 6 h.so E f YA S U g I h.b0 J o V O x M ya A n C
    ·obtain M|M:=ubS h.q.hp (by decide) (0)
     ·exact Zab 21 n s M E f
     ·exact ZlI 10 F E R W M YA V O S U g I K J A x C
    ·exact ZlS 24 s f E R YA S U g I o n K J V O A x C
    ·exact ZlS 25 s j f E R YA S g I K o B n J V O A C
    ·obtain M|M:=ubS h.q.hp (by decide) (0)
     ·exact Zab 21 n s M E f
     ·exact ZlS 23 h.so j f E R o M YA h.b0 S g B I J V O A C
   ·exact ZlI 8 h.so E R W ue YJ S U g YG I K x un YA A C
  ·have S:-256<=yJ:=by clear*-jet E h;have:=h.cz;omega
   obtain ⟨YD,Q⟩|⟨YD,Q,YE⟩:=uhz (mix) E (by decide)
   ·obtain ⟨O,f⟩|⟨O,f⟩|⟨O,f,s,j⟩|⟨O,f,s,j⟩|⟨O,f,s,j⟩|⟨O,f,s,j⟩|⟨O,f,s,j⟩:=h.ucJ
    ·obtain M|⟨M,YB⟩:=h.cash67
     ·exact yk 6 O M
     ·exact ZbB 1 R YB h.pay.floor K az E hz.hw ur W re Q S I D B J A C
    ·exact ZlS 21 E rb f Q S I D K P o W G F J V A O C
    ·obtain M|M|M|M|⟨M,YB⟩|M|M|M:=h.ucM
     ·exact yk 8 O M
     ·exact gk 0 f M
     ·exact ZbB 21 Q S j I D K R F E s J V O M A B G C
     ·exact ZbB 18 Q S M I D P E R G K m J V O A F B C
     ·exact ZbB 22 Q M K E R P m S W B I D V G J A un C
     ·exact ZbB 15 Q S M I D K E s R m G J V O A F B C
     ·exact ZbB 24 Q M S I D K P E R o F B J V O A G C
     ·exact ZbB 25 Q M S I D P K J V E R o O A F B G C
    ·obtain M|M|M|M|⟨M,YB⟩|M|M|M:=h.ucM
     ·exact yk 8 O M
     ·exact gk 0 f M
     ·obtain N|N|N|⟨N,d⟩|N|N|N:=h.zero67
      ·exact yk 8 O N
      ·exact gk 0 f N
      ·exact Zgv 11 j N K E R Q S I D J V O M F B A G C
      ·exact ZbB 5 N d K E R Q S I D W B V O J M A G C
      ·exact Zgv 10 j N K E R Q S I D W re M J V O G A C
      ·exact ZbB 8 N j K E R Q S I D W re V O J M A G C
      ·exact ZbB 11 N j K E R Q S I D W re V O J M G A C
     ·exact ZbB 19 Q S M I D P E R G K J V o O A F B C
     ·exact ZbB 16 Q S YB I D V K P J E R W un o A F B C
     ·exact Zgv 9 j M Q S I D E R re K m B J V O A G C
     ·exact ZbB 23 Q M S E R F I D K P m B J V O A G C
     ·exact ZbB 25 Q M S I D P K J V E R o O A F B G C
    ·exact ZbB 20 Q S j I D K E s R o F G J V O A B C
    ·obtain M|M|M|M|⟨M,YB⟩|M|M|M:=h.ucM
     ·exact yk 8 O M
     ·exact gk 0 f M
     ·obtain N|⟨N,d⟩|N:=h.noGPay
      ·exact ZaC 4 F s N E hz.hw M m B
      ·exact yk 8 O N
      ·obtain l|l|l|⟨l,YI⟩|l|l|l:=h.zero67
       ·exact yk 8 O l
       ·exact gk 0 f l
       ·exact Zgv 3 j l K E R Q S I D J V O M F B A G C
       ·exact ZbB 6 l YI K E hz.hw Q S I D W B V G J M A un C
       ·exact Zgv 2 j l K E R Q W re S D I J V O M A G C
       ·exact Zgv 4 j l K E R Q S W re I D J V O M A G C
       ·exact ZbB 9 l j K E R Q S I D W re V O J M A G C
     ·exact ZbB 19 Q S M I D P E R G K J V o O A F B C
     ·obtain N|N:=ubS (show (a-a%2)%2=0 by omega) (by decide) (0)
      ·exact Zqq 7 M YB K E hz.hw Q S I D W B V G J N ay A un C
      ·exact ZlS 27 R M K E hz.hw P o W Q S B I D V J A un C
     ·exact Zgv 1 j M Q I S D E R F K m J B G V O A C
     ·obtain N|N:=ubS (show (a-a%2)%2=0 by omega) (by decide) (0)
      ·exact Zqq 8 j M K E R Q S W re I D J V O N ay A G C
      ·exact ZbB 24 Q M S I D K P E R o F B J V O A G C
     ·exact ZbB 25 Q M S I D P K J V E R o O A F B G C
    ·obtain M|M|M|⟨M,YB⟩|M|M|M:=h.zero67
     ·exact yk 8 O M
     ·exact gk 0 f M
     ·obtain N|N|N|N|⟨N,d⟩|N|N|N:=h.ucM
      ·exact yk 8 O N
      ·exact gk 0 f N
      ·exact Zgv 8 j M K E R Q S D I J V O N A F B G C
      ·exact ZbB 0 R N K P E hz.hw W o Q S I D V O J A F C
      ·exact ZlS 26 R d K P E hz.hw o W Q S I D V F J un A C
      ·exact Zgv 5 j N Q S I D K J E R o V O F B G A C
      ·exact ZbB 24 Q N S I D K P E R o F B J V O A G C
      ·exact ZbB 25 Q N S I D P K J V E R o O A F B G C
     ·obtain N|N|N|N|⟨N,d⟩|N|N|N:=h.ucM
      ·exact yk 8 O N
      ·exact gk 0 f N
      ·exact Zgv 7 j YB K E hz.hw Q S D I V W B J G N A un C
      ·exact ZbB 0 R N K P E hz.hw W o Q S I D V O J A F C
      ·exact ZlS 27 R N K E hz.hw P o W Q S B I D V J A un C
      ·exact Zgv 5 j N Q S I D K J E R o V O F B G A C
      ·exact ZbB 24 Q N S I D K P E R o F B J V O A G C
      ·exact ZbB 25 Q N S I D P K J V E R o O A F B G C
     ·exact Zgv 6 j M Q S I D K J E R o V O F B G A C
     ·obtain N|N|N|N|⟨N,d⟩|N|N|N:=h.ucM
      ·exact yk 8 O N
      ·exact gk 0 f N
      ·exact ZbB 7 M j K E R Q I S D W re V O J N A G C
      ·exact ZbB 19 Q S N I D P E R G K J V o O A F B C
      ·exact ZbB 17 Q S d I D K P E R o F B J V O A G C
      ·exact Zgv 5 j N Q S I D K J E R o V O F B G A C
      ·exact ZbB 24 Q N S I D K P E R o F B J V O A G C
      ·exact ZbB 25 Q N S I D P K J V E R o O A F B G C
     ·obtain N|N|N|N|⟨N,d⟩|N|N|N:=h.ucM
      ·exact yk 8 O N
      ·exact gk 0 f N
      ·exact ZbB 10 M j K E R Q I S D W re J V O N A G C
      ·exact ZbB 19 Q S N I D P E R G K J V o O A F B C
      ·exact ZbB 17 Q S d I D K P E R o F B J V O A G C
      ·exact Zgv 5 j N Q S I D K J E R o V O F B G A C
      ·exact ZbB 24 Q N S I D K P E R o F B J V O A G C
      ·exact ZbB 25 Q N S I D P K J V E R o O A F B G C
   ·exact ZbB 26 YE rb h.pay.floor az I S D K E hz.hw o W un B G Q A C
  ·have S:-512<=yJ:=by clear*-jet E h;have:=h.cz;omega
   obtain ⟨YD,Q⟩:=ugc (mix) E (by decide)
   obtain O|⟨O,f⟩:=h.cash67
   ·obtain M|⟨M,YB⟩|M:=h.noGPay
    ·exact Zae 13 F E M az h.so hz.hw h.b0 m B
    ·exact yk 8 O M
    ·obtain ⟨N,d⟩|⟨N,d⟩|⟨N,d,YF,YC⟩|⟨N,d,YF,YC⟩|⟨N,d,YF,YC⟩|⟨N,d,YF,YC⟩|⟨N,d,YF,YC⟩:=h.ucJ
     ·exact yk 8 O N
     ·exact ZlS 22 E M d Q K P o W B S I D V n J un A C
     ·exact ZbB 13 Q S YC I D P E R G K F m J V O A B C
     ·exact ZbB 14 Q YC K E R P o S I D V W n B J A un C
     ·exact ZbB 12 Q S YC I D K E YF R o F G J V O A B C
     ·exact ZbB 27 M YC E Q I S D P W o n V K J x un A C
     ·exact Zgv 0 M YC E Q S I D V P W o n K x J un A C
   ·exact ZbB 2 R f h.pay.floor K az E hz.hw ue W re Q S I D B J A C
  ·have S:-512<=yJ:=by clear*-jet E h;have:=h.cz;omega
   obtain ⟨YD,Q⟩:=ugT (mix) E (by decide)
   obtain O|⟨O,f⟩|O:=h.noGPay
   ·exact Zaq 14 F E O az h.so hz.hw h.b0 m B
   ·obtain M|⟨M,YB⟩:=h.cash67
    ·exact yk 6 O M
    ·exact ZbB 3 R YB h.pay.floor K az E hz.hw ur W re Q S I D B J A C
   ·exact ZbB 4 R O K az E W o hz.hw Q S re G I D YG J A C
  ·have S:-512<=yJ:=by clear*-jet E h;have:=h.cz;omega
   obtain ⟨YD,Q,YE⟩|⟨YD,Q,YE⟩|⟨YD,Q⟩:=uqo (mix) E (by decide)
   ·exact ZlI 14 kz I V E YH uk uv o YE S U D K J A x C
   ·exact ZlI 15 kz I V E YH uk uv o YE S U D K Q A x C
   ·exact ZlI 13 kz Q I V YD YH uk uv o S U D K J A x C
 ·intro k r e w a H G c b v i p T u z L xT yT yW yJ h lev hb0 R s hw hf hp cost mix jet
  norm_num[ubJ] at lev
  subst H
  obtain ⟨re,un,um,g,l,x,uk,ur,ue,yn,ya,ay,f,rb⟩:=h.basics
  have A:=le_max_right (T-2) 0
  have C:=h.pay.pos
  have D:=h.q.hL
  have E:=h.q.hi
  have I:=h.pay.pole.1
  have J:=h.q.he.1
  have M:=h.cz
  have O:=h.q.hv.1
  have Q:=h.so
  have S:=h.bi
  have d:=h.b0
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ef,gr,her,lf⟩:=h.outside R hw hf
  obtain ⟨cost,more⟩:=cost
  simp only[ubq,psiSpec] at mix
  have W:-512<=yJ:=by norm_num[urn,eSpec] at jet;exact jet
  obtain ⟨B,F⟩|⟨B,F⟩|⟨B,F,m⟩|⟨B,F,m⟩|⟨B,F⟩:=cost
  obtain ⟨j,N⟩|⟨j,N,P⟩:=ulh (ucN mix hp) B (by decide);obtain K|K:=hf;obtain n|n:=ubV hb0 (by decide) (-49);exact Zjm 26 N lf h.pay.floor F n x W D S K s h.q.hv.2 uk E M un A f R;obtain V|V:=ubS h.q.hp (by decide) (127);exact ZsY 26 V N h.pay.floor F n S s h.q.hv.2 uk K W yn ya D I un M A f R;exact Zjm 25 N h.pay.floor F n x V s h.q.hv.2 W D I uk h.q.hK S M A E f R;exact ZsY 24 B N F Q K W D C x O I d M E yn ya A J f R;obtain K|K:=hf;exact Zta 10 j F Q P S W C D g l s K E M A J f R
  exact ZsY 23 B F Q K P W D C x O I d M E yn ya A J f R
  obtain ⟨j,N,P⟩:=uet (ucN mix hp) B (by decide);obtain K|K:=hf;exact Zta 6 B Q P S W C F D g l s K E M A J f R;obtain n|n:=h.far1 R more B;obtain V|V:=ubS h.q.hp (by decide) (70);obtain U|U:=step53 i (0);obtain o|o:=step53 e (0);exact Zan 1 O Q B d K h.q.ha U R V o;obtain YA|YA:=ubS h.q.hp (by decide) (69);exact Zah 3 h.q.he.2 B Q d K YA h.q.ha U O R;obtain YB|⟨YB,YD,YH,YC,YG,YF⟩:=h.vCases;exact Zjm 12 B g Q x K P C F W D M YB A S d YA o f R;exact Zai 17 h.q.he.2 B YC K V YD R
  exact ZsY 18 B Q K P W D C F I d M x yn ya A s O U f R;obtain U|⟨U,YL⟩:=h.cash67;exact Zta 4 B Q P S W C F D M g U A s V J E f R;obtain o|⟨o,YK,YE,YJ,YI⟩:=h.uCases;exact Zta 5 B Q P S W C F D U M A o s V J E f R;exact Zjm 11 B Q K P W C F D U d M E l O YE A J f R;exact ZsY 17 B Q K P W D C F x O I d M E yn ya A J f n;obtain ⟨j,N,P⟩|⟨j,N⟩:=umh (ucN mix hp) B (by decide);obtain K|K:=hf;exact Zta 11 B m Q P S W C g N l s K E M A J f R;exact ZsY 21 P W C m I N Q d x un K yn ya gr M A E J f R
  exact ZjB 9 N W h.pay.floor x m D g S l s her M j A hw gr E f R
  obtain ⟨j,N⟩:=uqh (ucN mix hp) B (by decide);exact ZjB 8 N W h.pay.floor x m D g S l s her B M A hw gr E f R
  obtain ⟨j,N⟩:=uqi (ucN mix hp) B (by decide);exact ZjB 7 N W h.pay.floor x F D g S l s her B M A hw gr E f R
 ·intro k r e w a H G c b v i p T u z L xT yT yW yJ h lev U W hk hs hv hL hX cost mix jet logs
  norm_num[ubJ] at lev
  subst H
  obtain ⟨re,un,l,x,j,m,uk,d,ue,o,s,ay,cm,rb⟩:=h.basics
  have A:=le_max_right (T-2) 0
  have B:=h.pay.pos
  have C:=h.pay.pole.1
  have E:=h.q.hi
  have I:=h.q.hc
  have J:=h.q.he.1
  have N:=h.cz
  have P:=h.q.hv.1
  have Q:=h.so
  have V:=h.bi
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have rv:2*v<=r:=by have :=h.q.hv;have :=h.q.hr;by_cases t:v=1<;>[have :=hv t;skip]<;>omega
  obtain ⟨M,nu,lmu,xmu,nuq,rest,eqn⟩:=cost
  obtain ⟨R,nu2,lmu2,xmu2,nuq2,rest2,eqn2⟩:=mix
  obtain ⟨U67,nu,lmu,xmu,nuq,um67,ur67⟩:=uq7 nu lmu xmu nuq nu2 lmu2 xmu2 nuq2
  obtain ⟨D,nu3,lmu3,xmu3,nuq3,rest3,eqn3⟩:=jet
  obtain K|K:=h.step U
  specialize eqn K;simp only[Mode53.spec,ubL,ubM] at eqn;specialize eqn2 K;simp only[ubq,psiSpec] at eqn2;specialize eqn3 K;simp only[urn,eSpec] at eqn3
  obtain ⟨U75,nu,lmu,xmu,nuq,lo,ud⟩:=uq7 nu lmu xmu nuq nu3 lmu3 xmu3 nuq3;obtain ⟨⟨wx0,wx1⟩,⟨wx2,wx3⟩,S⟩|⟨⟨wx0,wx1,wx2,wx3⟩,⟨wx4,wx5,wx6,wx7⟩,S⟩|⟨⟨wx0,wx1,wx2,wx3⟩,⟨wx4,wx5,wx6,wx7⟩,S⟩|⟨⟨wx0,wx1,wx2⟩,⟨wx3,wx4,wx5⟩,S⟩:=wfv eqn (lo.trans um67) eqn2 (lo.trans ur67) eqn3 ud (by decide);obtain F|F:=nu;obtain O|O:=ubS h.q.hp (by decide) (66);exact Zud 2 h.q.he.2 wx0 F hs O h.q.hv.2 h.q.ha P U;exact Zqt 15 hs Q hk F wx3 S B hL wx1 m P C N wx0 E o s A J U I;obtain O|⟨O,g⟩:=h.cash67
  exact ZjB 11 wx3 S Q V B hs wx1 hL W j N x O A F wx0 E U I;exact ZjB 12 wx3 S Q V B hs wx1 hL O W j N A l F wx0 E U I;obtain F|F:=nu;exact Zqt 16 hs Q hk F wx7 S B wx1 wx3 m P C N wx0 E o s A J U I;exact ZjB 18 wx7 S Q V B hs wx3 x wx1 j W F E N A J wx0 U I;obtain F|F:=nu;exact Zqt 17 hs Q hk F wx7 S B wx1 wx3 m P C N wx0 E o s A J U I;obtain O|⟨O,g⟩:=h.cash67;obtain n|n:=step53 k (21);exact Zjm 20 hk Q F W wx7 S B wx3 wx1 h.b0 N x O A P wx0 n U I
  exact ZjB 19 wx7 S Q V B hs wx3 wx1 W j N x O A F wx0 E U I;exact ZjB 20 wx7 S Q V B hs wx3 wx1 O W j N A l F wx0 E U I;obtain F|F:=nu;exact ZsY 25 h.q.hs uk lmu F m d hs rv wx5 S B wx2 C V K N E A J I;exact Zta 12 wx5 S Q V B hs wx2 C wx0 rv d un N A E K J I
  have y:=rest (by omega);simp only[Mode53.spec,ubL,ubM] at y
  have y2:=rest2 (by omega);simp only[ubq,psiSpec] at y2
  have y71:-384+3*U67<=yT:=Zaf 10 y um67
  have w71:-256+2*U67<=yW:=Zaf 12 y2 ur67
  have S:=rest3 (by omega);norm_num[urn,eSpec] at S;obtain f|f:=nu;exact Zqt 14 hs Q hk f w71 y71 lmu hL S B m P C N E o s A J cm K;exact Zjm 19 hk Q w71 V S B y71 C lmu f N d rv W A J E cm K
 ·intro k r e w a H G c b v i p T u z L xT yT yW yJ h lev hb0 high cost restY mainY jr jm logs ex
  norm_num[ubJ] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have A:=le_max_right (T-2) 0
  have B:=high.eq
  have D:=h.q.hc
  have E:=h.q.hv.1
  have F:=h.pay.pos
  have I:=h.q.he.1
  have K:=h.cz
  have O:=h.q.hi
  have P:=h.q.hL
  have R:=h.bi
  have S:=h.pay.pole.1
  have f:=high.w2
  have s:=h.so
  have d:=h.b0
  have YE:=h.q.he.2
  have YI:=h.q.hv.2
  have YM:=h.q.ha
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have hg:=high.hi
  have g:=high.src
  have hw:r+1<=w:=high.hw
  obtain ⟨lm,la,lb⟩:=h.peak high
  obtain ⟨rest,hb2,hb3,one,se⟩:=cost
  obtain J|⟨J,YJ⟩|⟨J,YJ⟩|⟨J,YJ⟩:=h.bucket hg
  ·specialize one J
   simp only[Main,Mode53.spec,ubL,ubM] at one
   have extra:=mainY J
   simp only[Main,ubq,psiSpec] at extra
   specialize jm J
   simp only[Main,urn,eSpec] at jm
   obtain ⟨C,N,U,YA⟩|⟨C,N,U⟩|⟨C,N,U⟩|⟨C,N⟩|⟨C,N,U,YA⟩|⟨C,N,U⟩|⟨C,N,U,_⟩|⟨C,N⟩:=one
   ·have j:-512<=yJ:=by clear*-jm C;omega
    obtain ⟨YH,o,x,YG⟩:=wcn (extra) C (by decide)
    exact Zaa 8 E YM C B s YI hw d hg
   ·have j:0<=yJ:=by clear*-jm C;omega
    obtain ⟨YH,o,x⟩:=wco (extra) C (by decide)
    exact Zaa 15 E YM C B s YI hw d hg
   ·have j:-256<=yJ:=by clear*-jm C;omega
    obtain ⟨YH,o,x⟩:=uqj (extra) C (by decide)
    exact Zjm 27 s la av C B hw g x F U j N S K A hg d E D
   ·have j:-256<=yJ:=by clear*-jm C;omega
    obtain ⟨YH,o⟩:=uqk (extra) C (by decide)
    obtain W|W:=ubS h.q.hp (by decide) (57)
    ·exact ZjB 1 g s C W B o j F N P S d K A av E hg un D
    ·obtain M|⟨M,V⟩:=h.cash67
     ·obtain ⟨Q,YB⟩|Q|⟨Q,YB,YF,YK⟩|⟨Q,YB,YF,YK⟩:=h.ueM high
      ·exact yk 8 M Q
      ·exact ZjB 10 o j F N P C R K ut M A B Q g W I J O D
      ·exact Zjm 13 C s B o j F N P d K g ut M O hg YB A I D
      ·exact Zay 6 YE C s YF B hw YI d hg E
     ·obtain Q|⟨Q,YB,YF,YK,YO⟩:=h.uCases
      ·exact Zta 7 C s o R j F N P M K A J Q g W I O D
      ·exact Zjm 14 C s B o j F N P M d K O uv E hg YF A I D
   ·have j:-512<=yJ:=by clear*-jm C;omega
    obtain ⟨YH,o,x,YG⟩:=uql (extra) C (by decide)
    obtain W|W:=ubS h.q.hp (by decide) (51)
    ·obtain M|M:=step53 i (0)
     ·obtain Q|Q:=step53 e (0)
      ·exact Zan 10 E la C B YM d hg W M Q
      ·obtain m|m:=ubS h.q.hp (by decide) (50)
       ·exact Zar 3 YE C la B m YM d E hg M
       ·exact ZjB 0 s ut av la C B YG j F YA N m R K A d hg Q D
     ·exact Zjm 15 C B la YG av ut S j F YA N K d hg A g E M D
    ·obtain M|⟨M,V⟩:=h.cash67
     ·exact Zta 8 C s YG R j F YA N K ut M A J g W I O D
     ·obtain Q|⟨Q,YB,YF,YK,YO⟩:=h.uCases
      ·exact Zta 9 C s YG R j F YA N M K A J Q g W I O D
      ·obtain m|m:=ubS h.q.hp (by decide) (52)
       ·obtain YD|YD:=step53 i (0)
        ·exact Zjm 16 C s B m YG j F YA N M YD K d A uv E YF hg D
        ·exact ZjB 26 V B s C YG F YA j N M K J A W g E um YD D
       ·exact Zjm 17 C V B s YG F YA j N K d A O uv J m I E D
   ·have j:0<=yJ:=by clear*-jm C;omega
    obtain ⟨YH,o,x⟩:=uqm (extra) C (by decide)
    obtain W|W:=ubS h.q.hp (by decide) (44)
    ·exact Zjm 18 C la g W B x j F U P S K A av un E d hg D
    ·obtain M|M:=step53 e (0)
     ·obtain Q|Q:=step53 k (83)
      ·exact Zak 12 E C s g d W M Q
      ·exact ZjB 17 x F av B J U j P S C R K W g M A Q O D
     ·obtain Q|Q:=ubS (show (a-a%2)%2=0 by omega) (by decide) (1)
      ·obtain m|⟨m,YT⟩:=h.cash67
       ·exact Zjm 22 B la s C x j F U P ut K uv un A J O W M D
       ·exact ZjB 27 YT av s C B x j F U P m d J K O W A M D
      ·exact ZsY 19 C s B x j F U P ut d K uv O um Q ya hg A M D
   ·have j:-256<=yJ:=by clear*-jm C;omega
    obtain ⟨YH,o,x,_⟩:=uiO (extra) C (by decide)
    obtain W|⟨W,YC⟩:=h.cash67
    ·obtain ⟨M,V⟩|⟨M,V,l,n⟩|⟨M,V,l,n⟩|⟨M,V,l,n,YL⟩|⟨M,V,l,n,YL⟩:=h.ubv high
     ·exact yk 8 W M
     ·obtain Q|Q:=ubS h.q.hp (by decide) (42)
      ·obtain m|m:=step53 p (373)
       ·exact ZbP 8 YE n Q C V B m YI E J
       ·exact ZsY 22 x U j m C N R f lm Q YE K E ut hg W A yn ya D
      ·obtain m|m:=step53 p (399)
       ·obtain YD|⟨YD,YN,YS,YR,YQ,YP⟩:=h.vCases
        ·exact Zjm 24 B n C V R g Q x j U N m K ut W A YD J D
        ·exact Zam 2 YI n m C f B YN J YD
       ·obtain YD|⟨YD,YN,YS,YR,YQ,YP⟩:=h.vCases
        ·exact Zjm 21 B C V x j U m N R K ut W A O J Q YD I D
        ·exact ZjB 13 x j n U S N R K C A YP B YN Q g J YD O D
     ·obtain Q|⟨Q,YB,YF,YK,YO,YU⟩:=h.vCases
      ·obtain m|m:=ubS h.q.hp (by decide) (42)
       ·exact Zal 13 YE lm V Q m YM hg
       ·exact ZjB 16 x n U j N R K C B lm m V O ut W A J Q D
      ·exact Zag 9 YE l f O YB Q
     ·exact ZjB 23 V n C B lm x U j N R K ut W A g E I J D
     ·exact ZjB 23 V n C B lm x U j N R K ut W A g E I J D
    ·obtain M|M:=ubS h.q.hp (by decide) (43)
     ·obtain Q|⟨Q,YB,YF,YK,YO⟩:=h.uCases
      ·obtain m|m:=ubS h.q.hp (by decide) (42)
       ·exact ZsY 27 f YC h.pay.floor R C g lm B m x j U N K A yn ya J Q D
       ·exact ZjB 15 x YC h.pay.floor U j N R K C B lm m g I A Q O J D
      ·exact ZjB 2 g YC h.pay.floor R C lm M B x j U N K uv Q A J YF D
     ·exact ZjB 14 x YC h.pay.floor j U N R B K C high.w5 A uv g M I O J D
   ·have j:-512<=yJ:=by clear*-jm C;omega
    obtain ⟨YH,o⟩:=ued (extra) C (by decide)
    obtain ⟨W,YC⟩|W:=se J C
    ·simp only at YC
     obtain ⟨M,V⟩|⟨M,V,l,n⟩|⟨M,V,l,n⟩|⟨M,V,l,n,YL⟩|⟨M,V,l,n,YL⟩:=h.ubv high
     ·obtain Q|⟨Q,YB⟩:=h.cash67
      ·exact yk 6 M Q
      ·exact Zqu 0 f YB h.pay.floor av C B lm o YC j P R K A g I O J D
     ·obtain Q|Q:=ubS h.q.hp (by decide) (42)
      ·exact ZsY 20 B n R C f g Q o yn ya j YC P K ut M A J E D
      ·exact Zjm 23 B l n C V g Q o j YC P R K ut M A O J D
     ·exact ZjB 21 high.w5 V n lm C f g o YC j P R K O ut M A J D
     ·exact ZjB 24 V n C B lm o YC j P R K ut M A g E I J D
     ·exact ZjB 24 V n C B lm o YC j P R K ut M A g E I J D
    ·obtain ⟨M,V⟩|⟨M,V,l,n⟩|⟨M,V,l,n⟩|⟨M,V,l,n,YL⟩|⟨M,V,l,n,YL⟩:=h.ubv high
     ·obtain Q|⟨Q,YB⟩:=h.cash67
      ·exact yk 6 M Q
      ·exact Zqu 1 f YB h.pay.floor av W B lm o N j P R K A g I O J D
     ·exact ZjB 6 V n W B f o R g N j P K ut M A I E J D
     ·exact ZjB 22 high.w5 V n lm W f g o N j P R K O ut M A J D
     ·exact ZjB 25 V n W B lm o N j P R K ut M A g E I J D
     ·exact ZjB 25 V n W B lm o N j P R K ut M A g E I J D
  ·have y:=rest (by omega)
   simp only[Mode53.spec,ubL,ubM] at y
   have y2:=restY (by omega)
   simp only[ubq,psiSpec] at y2
   have j:=jr (by omega)
   norm_num[urn,eSpec] at j
   exact ZjB 4 la s av B f y2 R F y j P S K A I O E YJ J
  ·have y:=rest (by omega)
   simp only[Mode53.spec,ubL,ubM] at y
   have y2:=restY (by omega)
   simp only[ubq,psiSpec] at y2
   have j:=jr (by omega)
   norm_num[urn,eSpec] at j
   exact ZjB 5 la s av B f y2 R F y j P S K A I O E cm J
  ·have y:=rest (by omega)
   simp only[Mode53.spec,ubL,ubM] at y
   have y2:=restY (by omega)
   simp only[ubq,psiSpec] at y2
   have j:=jr (by omega)
   norm_num[urn,eSpec] at j
   exact ZjB 3 la s av B f y2 J R F y j P S K A I O E YJ
end ube.ubf
end
namespace uga.Frame
open FQ RationalRows ube.ubf
theorem xd4 (z:wb9) (J:ℚ) (b:J+512<=2*(2*(z.x18-z.x19)+(z.x15-2*z.x19))) (pay:∀ (d:Line53) (C E:ℤ),ule .e .psi 128 d C E -> 0<=d.total 128 z.db (2*z.dt+z.du) (z.back+z.boost) z.dt z.x14 ((z.x18-z.x19)/2) z.x10 (z.x17+z.x15-z.x19) (z.x15-2*z.x19) (z.x4+z.x5) z.x5 z.x6 (z.x8-z.x27) z.joint z.cr z.xr z.sr+C*z.mix+E*J):jjq z:=by
 have h:=pay ⟨30339569,26683295,-32687780,5591757,20885500,-26477117,-4403145,0,4000000010,43598271,644031,1665812,-11552465,4252893,1091719,0,616899⟩ (16225) (384062) ⟨by decide,by decide,by decide,zEk⟩
 dsimp only [jjq,holds,coords,xFG,qval,coord]
 norm_num [Line53.total,Line53.offset] at h
 linear_combination (4:ℚ)/2*h + (1536248:ℚ)/2*b
theorem xOz (z:wb9) (pay:∀ (d:Line53) (C E:ℤ),ule .e .psi 128 d C E -> 0<=d.total 128 z.db (2*z.dt+z.du) (z.back+z.boost) z.dt z.x14 ((z.x18-z.x19)/2) z.x10 (z.x17+z.x15-z.x19) (z.x15-2*z.x19) (z.x4+z.x5) z.x5 z.x6 (z.x8-z.x27) z.joint z.cr z.xr z.sr+C*z.mix+E*z.JB):xvc z:=by
 have h:=pay ⟨30339569,26683295,-32687780,5591757,20885500,-26477117,-4403145,0,4000000010,43598271,644031,1665812,-11552465,4252893,1091719,0,616899⟩ (16225) (384062) ⟨by decide,by decide,by decide,zEk⟩
 dsimp only [xvc,holds,coords,xxd,qval,coord]
 norm_num [Line53.total,Line53.offset] at h
 linear_combination (2:ℚ)/1*h
end uga.Frame
section
namespace ube.ubf
theorem qkb:Rules53 .a 64 ⟨1040305,773689,239975,74765,445253,-519878,74718,0,298039,1039815,26663,49949,-408642,99345,25205,19864,16556⟩:=by
 constructor
 ·intro k r e w a H c b v i p T u z L xT yT h lev hb0 hz cost
  norm_num[ubJ] at lev
  subst H
  obtain ⟨re,un,um,f,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have A:=h.q.hv.1
  have B:=h.q.hc
  have C:=h.q.he.1
  have D:=h.q.hL
  have E:=h.q.hX
  have I:=h.bi
  have J:=h.q.hr
  have K:=h.cz
  have M:=h.q.hv.2
  have N:=h.limit
  have Q:=h.pay.pos
  have U:=h.q.hi
  have d:=h.q.he.2
  have YH:=h.pay.pole.1
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨l,YD,S,kz,g,az,ar⟩:=h.noG hz
  simp only[Mode53.zero,Zero,Mode53.spec] at cost
  obtain ⟨F,G,V,n⟩|⟨F,G,V,n,YF⟩|⟨F,G⟩|⟨F,G,V⟩|⟨F,G⟩|⟨F,G,V⟩|⟨F,G,V⟩|⟨F,G⟩:=cost
  obtain ⟨W,x⟩|⟨W,x⟩|⟨W,x,YC,YG⟩|⟨W,x,YC,YG⟩|⟨W,x,YC,YG⟩|⟨W,x,YC,YG⟩|⟨W,x,YC,YG⟩:=h.ucJ;exact Zkk 21 h.q.hs ur g F ue V n Q G W K B I U A;obtain m|m:=ubS h.q.hp (by decide) (0);obtain O|⟨O,j⟩:=h.neg hz;exact Zkk 14 J hz.hw F re Q G V n K A f W B I h.b0;exact Zkk 13 g O F re Q G V n K A f W B I U;exact Zkk 15 C h.so F m V n Q G K B A I f W U;exact ZfF 17 S YC F x Q G V n K A f W B d I U;exact ZfF 17 S YC F x Q G V n K A f W B d I U;exact ZfF 17 S YC F x Q G V n K A f W B d I U
  exact ZfF 16 YC YG x F S G V n K l I U f W B A;exact ZfF 13 h.so YC YG x F S I l G V n K f W B A;obtain W|⟨W,x⟩|W:=h.noGPay;obtain m|m:=step53 k (2);exact Zkk 20 h.q.hs g F ue V YF Q G f un n B I U A;exact Zcr 15 f av W ue F m Q G V YF YH n I U A B;exact Zkk 23 h.q.hs ur g F ue V YF Q G W n B I U A;exact Zkk 22 h.q.hs ur g F ue V YF Q G YH n B I U A;obtain W|W:=step53 p (372);obtain m|⟨m,YI⟩|m:=h.noGPay;exact Zcr 20 az m F S D E Q G f K B I um C M A;obtain O|⟨O,j⟩:=h.cash67;exact yk 6 m O
  exact Zcr 16 j h.pay.floor F I S ur D E G av YD J K B C A;obtain ⟨O,j⟩|⟨O,j⟩|⟨O,j,YE,o⟩|⟨O,j,YE,o⟩|⟨O,j,YE,o⟩|⟨O,j,YE,o⟩|⟨O,j,YE,o⟩:=h.ucJ;obtain R|⟨R,YB⟩:=h.cash67;exact yk 6 O R;exact ZfF 12 YD YB m av az F S D E G I M K B C A;exact ZfF 11 F m j N G D E W K I f O B l C A;obtain R|R|R|R|⟨R,YB⟩|R|R|R:=h.ucM;exact yk 8 O R;exact gk 0 j R;exact Zek 4 o D E G F I S YE K f O R B C J A;obtain P|P:=ubS h.q.hp (by decide) (5);obtain s|s:=ubS (show (a-a%2)%2=0 by omega) (by decide) (10)
  exact Zng 27 R F hz.hw N s ay D E G K I l A f O B C;exact ZfF 24 R N F S P D E G K f I l O B C A;exact ZfF 18 D E h.pay.floor az G K F f O B I hz.hw l P C A;exact ZfF 22 R YB F S l N I D E G K f O B A J;exact ZfF 19 R D E G F YE hz.hw J K f I l O B C A;exact Zcr 6 R E G D N F I hz.hw l C K B J f O A;exact Zcr 9 R E G D N F I hz.hw l C K B J f O A;obtain R|R|R|⟨R,YB⟩|R|R|R:=h.zero67;exact yk 8 O R;exact gk 0 j R;obtain P|P|P|P|⟨P,YA⟩|P|P|P:=h.ucM;exact yk 8 O P;exact gk 0 j P
  exact Zek 8 o R F I S D E G K P B J f O C A;exact Zek 6 o P N F S D E G K I l B f O C A;exact ZfF 21 YA D E G K N F S J f I l O B C A;exact Zek 5 o P D E G F I S l K C f O B J A;exact Zcr 5 P E G D K N F B S C I M J f O A;exact Zcr 11 P E G D N K F B S C I M J f O A;obtain P|P|P|P|⟨P,YA⟩|P|P|P:=h.ucM;exact yk 8 O P;exact gk 0 j P;exact Zcr 2 R YB S F hz.hw I D E G K P B f O A J;exact Zcr 1 R P N F S D E G K I l B f O C A;exact ZfF 20 YA D E G K F S C N I M J f O B A;exact Zcr 0 R P D E G F I S M K f O B C J A
  exact Zcr 5 P E G D K N F B S C I M J f O A;exact Zcr 11 P E G D N K F B S C I M J f O A;exact Zek 7 o R D E G F I S M C K f O B J A;exact Zcr 8 R E G D K N F B S C I M J f O A;exact Zcr 13 R E G D N K F B S C I M J f O A;exact Zcr 25 o D E G F YE S J l K I M f O B A;obtain R|⟨R,YB⟩:=h.neg hz;obtain P|P|P|⟨P,YA⟩|P|P|P:=h.zero67;exact yk 8 O P;exact gk 0 j P;obtain s|s|s|s|⟨s,YJ⟩|s|s|s:=h.ucM;exact yk 8 O s;exact gk 0 j s;exact Zcr 24 o P F I S D E G K s B J f O C A
  exact Zcr 22 o s N F S D E G K I M B f O C A;exact ZfF 23 s YJ F D E G K I N l re B A J f O;exact Zcr 21 o s E G D F I S M K B C J f O A;exact Zcr 4 s E G D K N F B S J I f l O C A;exact Zcr 10 s E G D N K F B S J I f l O C A;exact ZfF 26 YA D E G K F S C N I M J f O B A;exact Zcr 23 o P E G D F I S M K B C J f O A;exact Zcr 8 P E G D K N F B S C I M J f O A;exact Zcr 13 P E G D N K F B S C I M J f O A;obtain P|P|P|⟨P,YA⟩|P|P|P:=h.zero67;exact yk 8 O P;exact gk 0 j P;exact Zcr 3 P YD D E G K C N f F O B I U J R
  exact ZfF 27 YA D E G N I ue re K A f F O B J R;exact ZfF 25 P D E G K C I U A F J f O B h.q.ha R;exact Zcr 7 P ue N I U E G D K F f O B A R J;exact Zcr 12 P E G D N ue I U K F f O B A J R;obtain R|R|R|⟨R,YB⟩|R|R|R:=h.zero67;exact yk 8 O R;exact gk 0 j R;obtain P|P|P|P|⟨P,YA⟩|P|P|P:=h.ucM;exact yk 8 O P;exact gk 0 j P;exact Zek 3 o R F I S D E G K P B J f O C A;exact Zek 0 o P N F S D E G K I M B f O C A;exact ZfF 23 P YA F D E G K I N l re B A J f O;exact Zcr 26 o P D E G K F I S l B J f O C A
  exact Zcr 5 P E G D K N F B S C I M J f O A;exact Zcr 11 P E G D N K F B S C I M J f O A;obtain P|P|P|P|⟨P,YA⟩|P|P|P:=h.ucM;exact yk 8 O P;exact gk 0 j P;exact Zek 2 o YB F I S D E G C K P B f O A J;exact Zcr 1 R P N F S D E G K I l B f O C A;exact ZfF 20 YA D E G K F S C N I M J f O B A;exact Zcr 27 o P D E G K F I S M B C J f O A;exact Zcr 5 P E G D K N F B S C I M J f O A;exact Zcr 11 P E G D N K F B S C I M J f O A;exact Zek 1 o R D E G K F I S M B C J f O A;exact Zcr 8 R E G D K N F B S C I M J f O A
  exact Zcr 13 R E G D N K F B S C I M J f O A;exact Zkk 17 ur S F ue J D E G W YH K I U A B;obtain W|⟨W,x⟩|W:=h.noGPay;exact Zcr 19 az W F S D E Q V f G B I um C M A;exact Zng 25 x D E h.pay.floor V yn ya F G YD S C J B I M A;exact ZfF 14 av W f YD az F S E V D C G B I M A;obtain W|⟨W,x⟩|W:=h.noGPay;exact Zaq 8 C F W az h.so hz.hw h.b0 M A;exact Zng 26 x D E h.pay.floor G yn ya K F YD S C J B I M A;exact ZfF 15 av W f YD az F S E G D C K B I M A;obtain W|⟨W,x⟩:=h.neg hz
  obtain m|m:=ubS h.q.hp (by decide) (7);exact Zad 8 A F g l m;obtain O|⟨O,j⟩:=h.cash67;obtain R|R:=step53 k (0);exact Zkk 18 h.q.hK g F m D Q G V K A f O B I U;exact Zkk 12 D Q G V K F A f O B d I W R U;obtain R|⟨R,YB,YK,YM,YL⟩:=h.uCases;exact Zkk 19 h.q.hK g F m D Q G V O K A B I R U;exact Zcr 17 j Q D G V F YK K m d A B I uk R U;obtain m|⟨m,YI⟩:=h.cash67;obtain O|O:=ubS h.q.hp (by decide) (7);exact Zad 8 A F g l O;obtain R|R:=step53 k (2);exact Zkk 16 C W F O D Q G V K A f m B I U
  exact Zcr 14 h.q.ha h.pay.floor F O R D Q G V K A f m B I U;obtain O|O:=ubS h.q.hp (by decide) (7);exact Zad 8 A F g l O;exact Zcr 18 YI O F Q D G V av K um B A I g U W;exact Zkk 24 uk F g D E Q V f G I U A B d um;exact Zkk 25 uk F g D E Q G f K I U A B d um
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hb0 K f hw hf hp cost
  norm_num[ubJ] at lev
  subst H
  obtain ⟨x,o,U,M,m,S,j,n,s,V,W,g,N,d⟩:=h.basics
  have B:=h.q.hv.1
  have C:=h.q.he.1
  have D:=h.pay.pos
  have I:=h.q.hX
  have O:=h.q.hi
  have P:=h.q.hL
  have Q:=h.cz
  have R:=h.bi
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ef,gr,her,lf⟩:=h.outside K hw hf
  simp only[Mode53.far,Mode53.spec] at cost
  obtain ⟨E,A⟩|⟨E,A,J⟩|⟨E,A,J⟩|⟨E,A⟩:=ucN cost hp
  obtain F|F:=hf;exact ZlO 20 h.pay.floor D P I S A j R F f C M Q U N B K;exact Zsa 0 E h.so F I A P D M R Q S V W N C O K B;obtain F|F:=hf;exact ZrZ 11 h.so E I J P D M Q R F O B N C U K;exact Zsa 1 A h.so F I J P D M R Q S V W N C O K B;obtain F|F:=hf;exact ZrZ 7 h.so E I J D A M Q R F O B N C U K;exact ZlO 8 E ef M S F I J D A Q R N gr C O B K;exact ZlO 26 P I h.pay.floor S A M R f Q E C B U N hw gr K
 ·intro k r e w a H G c b v i p T u z L xT yT h lev W l hk hs hv hL hX cost
  norm_num[ubJ] at lev
  subst H
  obtain ⟨re,un,x,V,uv,s,g,m,ue,o,j,ay,d,rb⟩:=h.basics
  have A:=h.q.hv.1
  have B:=h.pay.pos
  have C:=h.q.he.1
  have D:=h.q.hi
  have E:=h.q.hc
  have K:=h.cz
  have N:=h.bi
  have O:=h.pay.pole.1
  have f:=h.so
  have n:=h.q.hr
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have rv:2*v<=r:=by have :=h.q.hv;have :=n;by_cases t:v=1<;>[have :=hv t;skip]<;>omega
  obtain ⟨M,nu,lmu,xmu,nuq,rest,eqn⟩:=cost
  obtain J|J:=h.step W
  specialize eqn J;simp only[Mode53.spec,ubL,ubM] at eqn;obtain ⟨I,P⟩|⟨I,P,Q,S⟩|⟨I,P,Q,S⟩|⟨I,P,Q⟩:=eqn;obtain F|F:=nu;exact Zsb 4 F hk f hX P B hL O I N K s o j E W C D A;exact ZlO 22 f hk hX P B hL V K E N F D A I C x W;obtain F|F:=nu;exact Zsb 5 F hk f Q S B P O I N K s o j E W C D A;exact ZlO 23 f hk Q S B P V K E N F D A I C x W;obtain F|F:=nu;exact Zsb 6 F hk f Q S B P O I N K s o j E W C D A;obtain R|R:=step53 k (10);exact ZkZ 7 N f l hk F B P Q S V K E x I R A W
  exact ZlO 21 R hk B P Q S V K F N D A I E C x W;obtain F|F:=nu;exact Zsb 7 h.q.hs lmu xmu hk F B Q O m s J K o j E N D A C;obtain R|R:=step53 k (1);obtain U|U:=ubS (show (a-a%2)%2=0 by omega) (by decide) (0);exact ZrZ 12 g hk B I P Q V K A m E C n N J D;exact Zsa 6 g hk B I P Q V K A m h.limit U j E C N D J;obtain U|U:=step53 k (2);exact ZrZ 6 R hk B I P Q V K A m E C n N J D;exact Zsa 5 rb h.pay.floor o j P Q hk m n I N l C K E A J U
  have y:=rest (by omega);simp only[Mode53.spec,ubL,ubM] at y;obtain I|I:=nu;exact Zsb 3 hs f I y lmu xmu hX B O K s o j N d C D J A;obtain F|⟨F,YA⟩:=uca nuq;exact ZlO 24 f hk xmu y B lmu V K N I D A d F J C x;obtain R|R:=step53 k (2);exact ZkZ 8 g hk B xmu y F V I K A m n d J C N D;exact Zsa 4 rb h.pay.floor s xmu y hk m I YA F N l C K d J R A
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hb0 high cost
  norm_num[ubJ] at lev
  subst H
  obtain ⟨re,un,um,s,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have A:=h.q.hv.1
  have B:=high.eq
  have C:=h.q.hc
  have E:=h.q.hX
  have J:=h.q.he.1
  have K:=h.pay.pos
  have M:=h.q.hi
  have N:=h.cz
  have P:=h.bi
  have R:=h.q.hL
  have U:=high.w2
  have o:=h.q.he.2
  have d:=h.q.hv.2
  have g:=h.so
  have YE:=h.q.ha
  have YJ:=h.b0
  have YL:=high.w5
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have hg:=high.hi
  have ie:=high.src
  have hw:r+1<=w:=high.hw
  obtain ⟨lm,la,lb⟩:=h.peak high
  obtain ⟨rest,hb2,hb3,one,se⟩:=cost
  obtain I|⟨I,YA⟩|⟨I,YA⟩|⟨I,YA⟩:=h.bucket hg
  specialize one I;simp only[Main,Mode53.spec,ubL,ubM] at one;obtain ⟨D,F,O,YG⟩|⟨D,F,O⟩|⟨D,F,O⟩|⟨D,F⟩|⟨D,F,O,YG⟩|⟨D,F,O⟩|⟨D,F,O,_⟩|⟨D,F⟩:=one;exact Zaa 7 A YE D B g d hw YJ hg;exact Zaa 14 A YE D B g d hw YJ hg;exact ZrT 22 B ie g D hw E O K F h.pay.pole.1 N av C YJ yn ya hg A;obtain Q|Q:=ubS h.q.hp (by decide) (28);exact ZrT 25 la D B Q o E F R K s N av C YJ yn ya hg A;exact ZlO 9 D g s av B R E K F N P I C Q J M A;obtain Q|Q:=ubS h.q.hp (by decide) (25)
  exact ZrT 26 la D B Q o O YG K F s N av C YJ yn ya hg A;exact ZlO 10 D g s av B K F O YG N P I C Q J M A;obtain Q|Q:=ubS h.q.hp (by decide) (22);exact ZrT 27 M la D B Q F O R K s N av C YJ yn ya hg A;obtain W|W:=ubS (show (a-a%2)%2=0 by omega) (by decide) (0);obtain f|⟨f,YD⟩:=h.cash67;exact Zsa 10 ay W B D R K F O N A s f C P I Q J M;exact Zsa 3 YD K R F O N av D C A P B W ay M I Q J;obtain f|f:=step53 e (0);obtain V|⟨V,YF⟩:=h.cash67;exact ZrZ 8 g D F O R K N C P s V I Q ie A M
  obtain n|⟨n,YS,YO,YR,YQ⟩:=h.uCases;exact ZrZ 9 g D F O R K V N C P I Q n ie A M;obtain j|j:=ubS h.q.hp (by decide) (23);exact Zam 8 A D g ie YJ B YO hg j f;exact ZlO 11 D YF B g K F O R P N C uv I j ie M A;exact ZrZ 10 g D F O R K s N C A P um I Q M f;obtain Q|⟨Q,YI⟩:=h.cash67;obtain ⟨W,S⟩|⟨W,S,x,m⟩|⟨W,S,x,m⟩|⟨W,S,x,m,YH⟩|⟨W,S,x,m,YH⟩:=h.ubv high;exact yk 8 Q W;obtain f|f:=ubS h.q.hp (by decide) (21);obtain V|V:=step53 p (194);obtain n|n:=step53 i (0);exact Zaq 22 A m V D x f YE n
  obtain j|j:=ubS h.q.hp (by decide) (20);exact Zaj 6 o lm j d A YE hg;obtain l|l:=step53 p (158);exact ZbP 7 o m f D S B l d A I;obtain YB|YB:=step53 k (53);exact ZlO 14 B x D E F O l N s Q C P I j ie A n;exact ZkZ 4 m E F O N B YE s I Q f C P ie A n YB;exact ZlO 12 B D x P lm f O E F V N C s Q A hg YE;obtain ⟨V,YF⟩|V|⟨V,YF,YP,YK⟩|⟨V,YF,YP,YK⟩:=h.ueM high;exact yk 8 Q V;exact ZkZ 5 m E F O N P M A s D Q C B V f J I;exact ZlO 16 B YK D S E O F J N C P M A s Q YF I
  exact ZlO 15 B x YK D S ie f E F O N s Q C P M I;obtain ⟨f,YD⟩|f|⟨f,YD,YM,YC⟩|⟨f,YD,YM,YC⟩:=h.ueM high;exact yk 8 Q f;obtain V|V:=ubS h.q.hp (by decide) (21);obtain n|n:=step53 i (0);obtain j|j:=step53 e (0);exact Zap 0 M lm x U S hg V j;obtain l|l:=step53 k (53);exact Zak 1 B D lm j I n l;exact ZkZ 6 m E av F O B D V o N I s Q C P YJ l;exact gk 9 o S d n;exact ZaC 24 M U S x B V I f;exact ZlO 17 B YC D YM E F O N S A s Q C P M YD I;obtain V|V:=ubS h.q.hp (by decide) (25)
  obtain n|n:=ubS h.q.hp (by decide) (21);exact Zaj 18 o d S lm n YD hg;obtain j|j:=ubS (show (a-a%2)%2=0 by omega) (by decide) (1);exact ZrT 23 ie YC D S B n E F O N s Q C P j ay I M;obtain l|l:=ubS h.q.hp (by decide) (22);obtain YB|YB:=step53 i (0);exact Zsa 2 YL YC U D B l O E F N C P s Q j ya I YB;exact gk 9 o S d YB;exact ZlO 25 ie YC B D YL S l E F O N C P M s Q I;obtain n|n:=ubS (show (a-a%2)%2=0 by omega) (by decide) (8);exact ZrT 24 ie YC D S B V E F O N s Q C P n ay I M
  obtain j|j:=step53 e (0);exact gk 2 M ie S j;exact ZkZ 0 E h.pay.floor B F O D YL P S A N s Q C I V j;exact ZkZ 2 S m D B lm E O F N C P s Q ie J A I;exact ZkZ 2 S m D B lm E O F N C P s Q ie J A I;obtain W|⟨W,S,x,m,YH⟩:=h.uCases;exact ZlO 19 lm YI h.pay.floor D B U E O F P M N C W J I A;exact ZkZ 1 E YI h.pay.floor O F N D P B lm ie C x uv J A I;obtain ⟨Q,YI⟩|Q:=se I D;simp only at YI;obtain ⟨W,S⟩|⟨W,S,x,m⟩|⟨W,S,x,m⟩|⟨W,S,x,m,YH⟩|⟨W,S,x,m,YH⟩:=h.ubv high
  exact ZkZ 9 U S h.pay.floor D B lm av F R E N C P ie J I A;exact ZlO 27 S m D B U E F R N P ie C s W J I A;exact ZkZ 10 U YL m D B lm S R E P M F N s W C I;exact ZkZ 3 S m D B lm E F R N C P s W ie J A I;exact ZkZ 3 S m D B lm E F R N C P s W ie J A I;exact ZlO 18 lm h.pay.floor s Q av B U E F R P ie J N C I A
  have y:=rest (by omega);simp only[Mode53.spec,ubL,ubM] at y;exact Zsa 7 U g B E y R K s av yn ya N P YA I J M A
  have y:=rest (by omega);simp only[Mode53.spec,ubL,ubM] at y;exact Zsa 8 U g B E y R K s av yn ya N P cm I J M A
  have y:=rest (by omega);simp only[Mode53.spec,ubL,ubM] at y;obtain YN|YN:=ubV hb0 (by decide) (26);exact Zsa 9 U g B E y R K I s av yn ya N P YA J M A;exact ZlO 13 B s cm lm av h.pay.floor YN U K E y R N P ie J A
end ube.ubf
end
namespace uga.Frame
open FQ RationalRows ube.ubf
theorem FU2 (z:wb9) (pay:∀ (d:Line53),ub6 .a 64 d -> 0<=T0 64 z d):jzF z:=by
 have h:=pay ⟨1040305,773689,239975,74765,445253,-519878,74718,0,298039,1039815,26663,49949,-408642,99345,25205,19864,16556⟩ ⟨by decide,by decide,by decide,qkb⟩
 dsimp only [jzF,holds,coords,jqg,qval,coord]
 norm_num [Line53.total,Line53.offset] at h
 linear_combination (2:ℚ)/1*h
end uga.Frame
section
namespace ube.ubf
theorem zWL:Rules53 .p 256 ⟨36220081,23975308,-30656909,6322966,18438805,-24761630,-5743249,0,1741468,10,624016,4163377,-9094903,84080,414212,808647,840610⟩:=by
 constructor
 ·intro k r e w a H c b v i p T u z L xT yT h lev hb0 hz cost
  norm_num[ubJ] at lev
  subst H
  obtain ⟨re,un,um,d,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have A:=h.q.hc
  have D:=h.q.hv.1
  have E:=h.q.he.1
  have F:=h.pay.pos
  have G:=h.bi
  have I:=h.q.hL
  have J:=h.q.hX
  have K:=h.cz
  have O:=h.pay.pole.1
  have Q:=h.q.hv.2
  have S:=h.q.hi
  have V:=h.q.hr
  have j:=h.limit
  have s:=h.q.he.2
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ez,g,R,kz,YF,az,ar⟩:=h.noG hz
  simp only[Mode53.zero,Zero,Mode53.spec] at cost
  obtain ⟨B,C,M,U⟩|⟨B,C,M,U,YA⟩|⟨B,C⟩|⟨B,C,M⟩|⟨B,C⟩|⟨B,C,M⟩|⟨B,C,M⟩|⟨B,C⟩:=cost
  obtain P|⟨P,x,YC,YE,YN,YM⟩:=h.vCases;obtain ⟨f,o⟩|⟨f,o⟩|⟨f,o,YB,YD⟩|⟨f,o,YB,YD⟩|⟨f,o,YB,YD⟩|⟨f,o,YB,YD⟩|⟨f,o,YB,YD⟩:=h.ucJ;exact ZlY 10 g YF B ue R re G K C F M U A f P;obtain N|⟨N,m⟩:=h.neg hz;obtain W|W:=step53 i (0);obtain YH|YH:=ubS (show (a-a%2)%2=0 by omega) (by decide) (0);exact ZlY 16 h.q.hK B R K C F M U G W A d f N D;exact ZpS 4 j YH ya B R re K C F M U A d f P G h.b0;exact ZlY 8 B h.so K F C M U A d f ez D G V W;exact ZlY 18 re YF B ue G K C F M U A d N un P
  exact ZiY 24 YB o B R K C F M U A d f P s G S;exact ZiY 24 YB o B R K C F M U A d f P s G S;exact ZiY 23 YB o B R K C F M U A d f ez D G S;exact ZiY 27 YB YD o B R ez G K F C M U A d f D;exact ZiY 21 h.so YB YD o B R ez G K C M U A d f D;exact ZlY 14 K C F M U A O B G g un ez kz S P;obtain ⟨P,x⟩|⟨P,x⟩|⟨P,x,YC,YE⟩|⟨P,x,YC,YE⟩|⟨P,x,YC,YE⟩|⟨P,x,YC,YE⟩|⟨P,x,YC,YE⟩:=h.ucJ;exact ZlY 11 E B R g ue U C F M YA A G S un P;obtain f|f:=step53 i (0);obtain N|⟨N,m,l,n,YK,YJ⟩:=h.vCases
  exact ZlY 17 h.q.hK B R re U C F M YA A d P N G h.b0;exact Zcy 22 x B U C F M YA A O g E m G h.b0 un N;exact ZlY 9 B h.so U F C M YA A d P ez D G V f;exact ZiY 25 YC x B R U C F M YA A d P ez s G S;exact ZiY 25 YC x B R U C F M YA A d P ez s G S;exact ZiY 25 YC x B R U C F M YA A d P ez s G S;exact ZiY 26 YC YE x B R ez G F U C M YA A d P D;exact ZiY 22 h.so YC YE x B R ez G U C M YA A d P D;obtain P|⟨P,x⟩|P:=h.noGPay;exact Zae 9 E B P az h.so hz.hw h.b0 Q D;exact Zcy 6 K x I h.pay.floor J C A av g B R V G ez E D
  obtain f|⟨f,o,YB,YD,YI,YL⟩:=h.vCases;obtain ⟨N,m⟩|⟨N,m⟩|⟨N,m,l,n⟩|⟨N,m,l,n⟩|⟨N,m,l,n⟩|⟨N,m,l,n⟩|⟨N,m,l,n⟩:=h.ucJ;exact Zcy 19 az m P av g B R K I J C A E G Q D;exact Zcy 1 ue B P m j re G ez K I J C A d N f;exact Zcy 15 K n j B R V I J C A d N E G Q D;exact Zcy 2 ue n B R G j ez re K I J C A d N f;exact Zcy 8 K I n J C A B l R V ez d N G Q D;obtain W|W|W|⟨W,YG⟩|W|W|W:=h.zero67;exact yk 8 N W;exact gk 0 m W;exact Zcy 12 K W j B R V I J C A d N G Q E D;exact Zcy 3 YG W j B R ez G K I J C A d N f V
  exact Zcy 20 n W K I J C A d N B R E G Q V D;exact Zcy 0 R W j B ez G hz.hw K I J C A d N V f;exact Zcy 4 W K I J j C A d N B R E G Q V D;obtain W|W|W|⟨W,YG⟩|W|W|W:=h.zero67;exact yk 8 N W;exact gk 0 m W;exact Zcy 12 K W j B R V I J C A d N G Q E D;exact Zcy 7 K I YG J C A B R E j d N V G Q D;exact Zcy 21 n W K I J C A d N B R V E G Q D;exact Zcy 13 K W I J C A j d N B R E G Q V D;exact Zcy 4 W K I J j C A d N B R E G Q V D;obtain ⟨N,m⟩|⟨N,m⟩|⟨N,m,l,n⟩|⟨N,m,l,n⟩|⟨N,m,l,n⟩|⟨N,m,l,n⟩|⟨N,m,l,n⟩:=h.ucJ
  exact yk 8 YI N;exact ZiY 20 B P m K I J C A G S O o g E un f;exact Zcy 10 K I n J C A O B G l g E S o un f;exact Zcy 11 K I n J C A O B l G S o g E f un;exact Zcy 9 K I n J C A O B l g E G S o un f;exact Zcy 17 P n B K I J C A O G S g E o f un;exact Zcy 18 P n B K I J C A O G S g E o un f;exact Zcy 16 C rb h.pay.floor az I J M A B R g um G ez E D;obtain P|⟨P,x⟩|P:=h.noGPay;exact Zaq 10 E B P az h.so hz.hw h.b0 Q D;exact Zcy 5 K x I h.pay.floor J C A av g B R V G ez E D
  exact Zcy 14 K P B R g I J C A av d O G ez E D;exact ZlY 12 K I F C M A d uk B YF kz ez s G S;exact ZlY 15 C I J F M A d uk B YF kz ez s G S;exact ZlY 13 K I J F C A d B uk YF kz ez s G S
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hb0 O ie hw hf hp cost
  norm_num[ubJ] at lev
  subst H
  obtain ⟨re,n,um,d,S,W,g,ur,ue,s,x,ay,P,rb⟩:=h.basics
  have A:=h.q.he.2
  have B:=h.pay.pole.1
  have E:=h.pay.pos
  have I:=h.q.hi
  have J:=h.q.hX
  have Q:=h.cz
  have R:=h.bi
  have m:=h.q.hL
  have o:=h.q.hv.2
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ef,gr,her,lf⟩:=h.outside O hw hf
  simp only[Mode53.far,Mode53.spec] at cost
  obtain ⟨D,C⟩|⟨D,C,K⟩|⟨D,C,K⟩|⟨D,C⟩:=ucN cost hp
  obtain F|F:=hf;exact Zsx 8 Q m J E C P h.so B g S o R F I A O;exact ZrM 18 D C h.so F Q m J E W h.q.hv.1 P R B s x I O A;exact Zsx 11 C h.so Q m E J K S n P B R gr her A I;obtain F|F:=hf;exact Zsx 5 D h.so Q E C J S o R F I K P B A O;obtain N|N:=ubS h.q.hp (by decide) (128);obtain V|⟨V,j,YB,f,YA,l⟩:=h.vCases;obtain M|⟨M,U⟩|⟨M,U⟩|⟨M,U⟩:=h.bucket O;exact ZiZ 12 D d W F ef Q E C J K h.q.hc her A R M I V;exact gk 22 A N gr M;exact gk 23 A N gr M;exact gk 24 A N gr M;exact Zai 20 A D f F N j O
  exact ZiZ 13 D P h.so F Q E C J K B W S n R N A I;exact ZlZ 1 Q m J h.pay.floor W C P B D gr hw her R S A o I
 ·intro k r e w a H G c b v i p T u z L xT yT h lev S x hk hs hv hL hX cost
  norm_num[ubJ] at lev
  subst H
  obtain ⟨re,d,um,R,j,m,uk,ur,g,o,s,ay,cm,rb⟩:=h.basics
  have A:=h.pay.pos
  have B:=h.q.he.2
  have C:=h.q.hi
  have D:=h.q.hc
  have K:=h.so
  have N:=h.cz
  have O:=h.bi
  have U:=h.q.hv.1
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have rv:2*v<=r:=by have :=h.q.hv;have :=h.q.hr;by_cases t:v=1<;>[have :=hv t;skip]<;>omega
  obtain ⟨M,nu,lmu,xmu,nuq,rest,eqn⟩:=cost
  obtain J|J:=h.step S
  specialize eqn J;simp only[Mode53.spec,ubL,ubM] at eqn;obtain ⟨E,I⟩|⟨E,I,P,Q⟩|⟨E,I,P,Q⟩|⟨E,I,P⟩:=eqn;obtain F|F:=nu;exact ZpF 7 hs K F N R m U hL A hX I D E O C o s S B;exact ZlZ 3 N A hL K hs hX I D R j O x F C E B S;obtain F|F:=nu;exact ZpF 8 hs K F N R m U I A P Q D E O C o s S B;exact ZlZ 4 N A I K hs P Q D R j O x F C E B S;obtain F|F:=nu;exact ZpF 9 hs K F N R m U I A P Q D E O C o s S B;exact ZlZ 5 N A I K hs P Q D R j O x F C E B S;obtain F|F:=nu
  exact ZrM 16 N A lmu xmu F S P D K hs m rv O g C h.pay.pole.1 d B;obtain n|⟨n,YF⟩:=uca nuq;exact ZlZ 6 N A E K hs I P D R j O x F C n J B;obtain f|⟨f,l⟩:=h.cash67;obtain W|W:=ubS h.q.hp (by decide) (0);obtain V|⟨V,YE,YD,YC,YB,YA⟩:=h.vCases;exact Zsx 10 N A E K hs I P D R f re B O J C V;exact gk 12 B W rv V;exact Zsx 9 N A E K hs I P D R W B O j d J C;exact ZiZ 19 hk l m K hs O g N A E I P D f B d J
  have y:=rest (by omega);simp only[Mode53.spec,ubL,ubM] at y;obtain E|E:=nu;exact ZpF 10 E K hs N lmu y xmu hX A m U cm O C h.pay.pole.1 o s J B;exact ZiZ 25 j lmu K hs xmu y R g E rv N A cm O C J B
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hb0 high cost
  norm_num[ubJ] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have A:=h.q.he.2
  have B:=high.eq
  have C:=h.q.hv.2
  have D:=h.q.hv.1
  have E:=h.pay.pole.1
  have I:=high.w2
  have J:=h.pay.pos
  have M:=h.q.hc
  have O:=h.q.hX
  have Q:=h.cz
  have R:=h.q.hi
  have S:=h.q.hL
  have f:=h.bi
  have YD:=h.q.ha
  have YE:=h.b0
  have YG:=h.so
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have hg:=high.hi
  have ie:=high.src
  have hw:r+1<=w:=high.hw
  obtain ⟨lm,la,lb⟩:=h.peak high
  obtain ⟨rest,hb2,hb3,one,se⟩:=cost
  obtain K|⟨K,l⟩|⟨K,l⟩|⟨K,l⟩:=h.bucket hg
  specialize one K;simp only[Main,Mode53.spec,ubL,ubM] at one;obtain ⟨F,N,V,YB⟩|⟨F,N,V⟩|⟨F,N,V⟩|⟨F,N⟩|⟨F,N,V,YB⟩|⟨F,N,V⟩|⟨F,N,V,_⟩|⟨F,N⟩:=one;exact Zaa 9 D YD F B YG C hw YE hg;exact Zaa 16 D YD F B YG C hw YE hg;exact ZiZ 26 hw la F B Q N O J av ut E V M D YE A hg;exact ZiZ 14 F B la Q S O J av D N M YE ut E R hg A;obtain W|W:=ubS h.q.hp (by decide) (101);exact Zah 20 A F YG YE B W C YD D hg;obtain P|⟨P,U⟩:=h.cash67;obtain j|j:=ubS h.q.hp (by decide) (102);obtain m|⟨m,YF,YI,YH,YP,YO⟩:=h.vCases
  exact ZiZ 16 F la B Q f N J V YB M hg ut P W m A R;exact Zai 26 A F YH B j YF hg;obtain m|⟨m,YF,YI,YH,YP,YO⟩:=h.vCases;exact Zsx 6 F YG Q J N V YB M ut P j A f K R m;exact ZlZ 7 Q N J V YB M F E f B j ie YF YO C K R;obtain j|⟨j,n,YA⟩:=h.fix;exact yk 6 P j;obtain m|⟨m,YF,YI,YH,YP⟩:=h.uCases;exact ZrM 14 F B la Q N J V YB n M YE yn ya P R hg m A;exact ZiZ 15 F YG B Q N J V YB n M f P R um hg YI A;obtain W|W:=ubS h.q.hp (by decide) (89);obtain P|P:=step53 i (0);exact Zar 7 A F la B W YD YE D hg P
  exact ZrM 15 YG la F B Q ut av D S J N V M yn ya hg P A;obtain P|⟨P,U,s,o,YC,YK⟩:=h.vCases;exact Zsx 7 F YG Q S J N V M ut um W A f K R P;exact ZlZ 0 Q S J N V M F E f B W ie U YK C K R;obtain W|⟨W,g,YR,YQ,YM,YL⟩:=h.vCases;obtain ⟨P,U⟩|⟨P,U,s,o⟩|⟨P,U,s,o⟩|⟨P,U,s,o,YC⟩|⟨P,U,s,o,YC⟩:=h.ubv high;exact ZlZ 15 I U h.pay.floor av F B lm Q N O V M f C D A K;exact ZiZ 21 B o F U I Q N O f C V M ut P D A K;exact ZrM 17 Q o F B lm yn ya N O V M ut P f U K A W;exact ZlZ 11 U o F B lm Q N O V M ut P f ie C D K
  exact ZlZ 11 U o F B lm Q N O V M ut P f ie C D K;obtain ⟨P,U⟩|⟨P,U,s,o⟩|⟨P,U,s,o⟩|⟨P,U,s,o,YC⟩|⟨P,U,s,o,YC⟩:=h.ubv high;exact yk 8 YM P;exact ZiZ 22 B o F I Q N O V M E f C g YL A K W;exact Zag 9 A s I R g W;exact Zad 0 ie I U g W;exact Zad 0 ie I U g W;obtain ⟨W,g⟩|W:=se K F;simp only at g;obtain P|⟨P,U,s,o,YC,YK⟩:=h.vCases;obtain ⟨j,n⟩|⟨j,n,YA,x⟩|⟨j,n,YA,x⟩|⟨j,n,YA,x,YJ⟩|⟨j,n,YA,x,YJ⟩:=h.ubv high;exact ZlZ 16 I n h.pay.floor av F B lm Q S O N M f C D A K;obtain m|m:=ubS h.q.hp (by decide) (84)
  exact Zaj 7 A lm m C D YD hg;exact ZiZ 27 n x F f YA B Q S O N M m A ut j P K;obtain m|m:=ubS h.q.hp (by decide) (84);exact Zaj 26 A C n lm m YD hg;exact ZlZ 8 Q x F B lm m S O N M ut j f n A K P;exact ZlZ 12 n x F B lm Q S O N M ut j f ie C D K;exact ZlZ 12 n x F B lm Q S O N M ut j f ie C D K;obtain ⟨j,n⟩|⟨j,n,YA,x⟩|⟨j,n,YA,x⟩|⟨j,n,YA,x,YJ⟩|⟨j,n,YA,x,YJ⟩:=h.ubv high;exact yk 8 YC j;obtain m|m:=ubS h.q.hp (by decide) (85);exact Zch 10 A C I B U m hg P;exact ZlZ 2 Q S x O N M E F B m ie C f YK U R K
  exact Zag 9 A YA I R U P;exact Zad 0 ie I n U P;exact Zad 0 ie I n U P;exact ZlZ 13 I h.pay.floor W av B lm Q S O N M f C D E K A
  have y:=rest (by omega);simp only[Mode53.spec,ubL,ubM] at y;obtain d|⟨d,YN⟩|d:=hb2 K;exact ZlZ 9 d B la Q S O J av D y YE ut E l R K A;exact ZiZ 17 d B la Q YN O J av D y YE ut E l R K A;obtain W|⟨W,g,YR,YQ,YM,YL⟩:=h.vCases;exact ZiZ 24 lm h.pay.floor ut av d B I Q S O y l A f C D K;obtain ⟨P,U⟩|⟨P,U,s,o⟩|⟨P,U,s,o⟩|⟨P,U,s,o,YC⟩|⟨P,U,s,o,YC⟩:=h.ubv high;exact yk 8 YM P;exact ZiZ 23 B o d I Q S O y l E f C g YL A K W;exact Zag 9 A s I R g W;exact Zad 0 ie I U g W;exact Zad 0 ie I U g W
  have y:=rest (by omega);simp only[Mode53.spec,ubL,ubM] at y;obtain d|⟨d,YN,YS⟩|d:=hb3 K;exact ZlZ 10 d B la Q S O J av D y YE ut E cm R K A;obtain W|W:=ubS h.q.hp (by decide) (255);exact Zaj 3 A lm W C D YD K;exact ZiZ 18 d ut av B YG I Q J YN y YS cm K f W A R;exact ZlZ 14 I h.pay.floor d av B lm Q S O y cm f C D E K A
  have y:=rest (by omega);simp only[Mode53.spec,ubL,ubM] at y;exact ZiZ 20 B la I lm av Q cm S O J y ut l E f R A
end ube.ubf
end
namespace uga.Frame
open FQ RationalRows ube.ubf
theorem zVj (z:wb9) (pay:∀ (d:Line53),ub6 .p 256 d -> 0<=T0 256 z d):qgZ z:=by
 have h:=pay ⟨36220081,23975308,-30656909,6322966,18438805,-24761630,-5743249,0,1741468,10,624016,4163377,-9094903,84080,414212,808647,840610⟩ ⟨by decide,by decide,by decide,zWL⟩
 dsimp only [qgZ,holds,coords,ql5,qval,coord]
 norm_num [Line53.total,Line53.offset] at h
 linear_combination (2:ℚ)/2*h
end uga.Frame
section
namespace ube.ubf
theorem qgD:Rules53 .a 256 ⟨36005612,24046836,-30724577,6436504,18380949,-24817313,2063467,0,15937363,31632131,625029,8429645,-17085020,5312453,951004,0,885408⟩:=by
 constructor
 ·intro k r e w a H c b v i p T u z L xT yT h lev hb0 hz cost
  norm_num[ubJ] at lev
  subst H
  obtain ⟨re,un,um,V,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have A:=h.q.hc
  have B:=h.q.hv.1
  have E:=h.q.hL
  have F:=h.bi
  have G:=h.q.hv.2
  have I:=h.q.hr
  have J:=h.limit
  have N:=h.cz
  have O:=h.pay.pos
  have P:=h.q.hi
  have Q:=h.q.he.1
  have j:=h.q.he.2
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨s,S,R,kz,YE,az,ar⟩:=h.noG hz
  simp only[Mode53.zero,Zero,Mode53.spec] at cost
  obtain ⟨C,D,U,W⟩|⟨C,D,U,W,YF⟩|⟨C,D⟩|⟨C,D,U⟩|⟨C,D⟩|⟨C,D,U⟩|⟨C,D,U⟩|⟨C,D⟩:=cost
  obtain ⟨M,m⟩|⟨M,m⟩|⟨M,m,l,YB⟩|⟨M,m,l,YB⟩|⟨M,m,l,YB⟩|⟨M,m,l,YB⟩|⟨M,m,l,YB⟩:=h.ucJ;exact ZpK 17 Q C R S ue O D W N A F P un M;obtain f|f:=ubS h.q.hp (by decide) (0);obtain o|⟨o,n⟩|o:=h.noGPay;exact ZpK 13 h.so C R S re O D W N A F V P un;exact yk 8 M o;obtain K|K:=step53 e (0);exact ZpK 18 O D W C S I h.q.hK N A F V K P un;exact ZpK 20 O D W V M N C R A F re s K P;exact ZpK 19 O D W C N f s kz A F V uv un P;exact Zeq 5 C m l R S s V M O D W N A F P;exact Zeq 5 C m l R S s V M O D W N A F P
  exact Zeq 5 C m l R S s V M O D W N A F P;exact Zeq 10 l YB m C R D W V M s j N A F P;exact Zeq 11 l YB m C R s F P D W V M j N A;exact ZpK 12 h.so C R S ue O D YF W A F P h.pay.pole.1 un;obtain M|⟨M,m⟩:=h.cash67;obtain f|⟨f,g⟩|f:=h.noGPay;exact Zae 9 Q C f az h.so hz.hw h.b0 G B;exact yk 8 M f;obtain ⟨o,n⟩|⟨o,n⟩|⟨o,n,YA,x⟩|⟨o,n,YA,x⟩|⟨o,n,YA,x⟩|⟨o,n,YA,x⟩|⟨o,n,YA,x⟩:=h.ucJ;exact yk 8 M o;exact Zeq 7 C f n F J s S j E D B N A V un;obtain K|K|K|K|⟨K,YC⟩|K|K|K:=h.ucM;exact yk 8 M K;exact gk 0 n K
  exact ZdP 2 x C R re F P E D V M K N A B I;exact Zeq 14 K E D V M J C F R G I N A Q B;exact Zeq 13 K YC J C hz.hw F S B E D I N A V un;exact Zeq 12 K C YA F R G S E D V M Q N A I;exact Zeq 17 K E J C F R G S B D V un N A I;exact Zeq 19 K C R S V M E J F G B D N A I;exact Zeq 24 f x C E D J F P S j B N V A un;exact Zeq 27 x C YA F R s S E D V M re I N A;obtain K|K|K|⟨K,YC⟩|K|K|K:=h.zero67;exact yk 8 M K;exact gk 0 n K;exact Zeq 16 K E D V M J C F R G I N A Q B;exact Zeq 15 YC E D J C F R G S B N V un A I
  exact Zeq 25 x K C F R G S V M E Q D N A I;exact Zeq 18 K E J C F R G S B D V un N A I;exact Zeq 20 K C R S V M E J F G B D N A I;obtain K|K|K|⟨K,YC⟩|K|K|K:=h.zero67;exact yk 8 M K;exact gk 0 n K;exact Zeq 16 K E D V M J C F R G I N A Q B;exact Zeq 15 YC E D J C F R G S B N V un A I;exact ZdP 0 x K C F R G S Q E D V M N A I;exact Zeq 18 K E J C F R G S B D V un N A I;exact Zeq 20 K C R S V M E J F G B D N A I;exact Zgi 9 E m ur C R I D yn ya F P N M A Q B;obtain M|⟨M,m⟩|M:=h.noGPay
  exact Zae 9 Q C M az h.so hz.hw h.b0 G B;exact Zeq 8 m h.pay.floor U E av S C R I D F A s Q B;obtain ⟨f,g⟩|⟨f,g⟩|⟨f,g,YD,d⟩|⟨f,g,YD,d⟩|⟨f,g,YD,d⟩|⟨f,g,YD,d⟩|⟨f,g,YD,d⟩:=h.ucJ;exact Zeq 9 g M E U av S C R I D A F s Q B;exact Zeq 6 C M g F J s S j E U B D A V un;exact ZdP 1 d C R re E U V f J F G I D A B;exact Zeq 23 M d C E U J F P S j B V D A un;exact Zeq 26 d C YD F R s S E U V f re I D A;exact Zeq 21 M d C E U F J s S B j D V A un;exact Zeq 22 M d C E U F J s S B j D V A un
  exact ZpK 21 rb V C R S um E D N A F s Q B;exact ZpK 15 uv V uk s kz C YE E O U N A F P;exact ZpK 14 uv V uk s kz C YE E O U D A F P;exact ZpK 16 uv V uk s kz C YE E O D N A F P
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hb0 K O hw hf hp cost
  norm_num[ubJ] at lev
  subst H
  obtain ⟨o,W,m,N,Q,P,f,j,n,U,V,x,M,s⟩:=h.basics
  have C:=h.pay.pos
  have F:=h.q.hi
  have I:=h.pay.pole.1
  have J:=h.q.hL
  have R:=h.cz
  have S:=h.bi
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ef,gr,her,lf⟩:=h.outside K hw hf
  simp only[Mode53.far,Mode53.spec] at cost
  obtain ⟨B,A⟩|⟨B,A,E⟩|⟨B,A,E⟩|⟨B,A⟩:=ucN cost hp
  obtain D|D:=hf;exact ZeW 19 h.pay.floor C P J A N f R O h.q.hK S h.q.hv.2 D F M K;exact ZqP 23 B h.so D J C A P W h.q.he.1 S R U V F I M K;obtain D|D:=hf;exact ZpM 6 B h.so J C E O Q N S D F R I M K;exact ZqP 24 A h.so D J C E P W h.q.he.1 S R U V F I M K;exact ZpM 8 ef B C A E N Q R O her gr M K S F;exact ZeW 25 J h.pay.floor P A N Q M gr B hw her O h.q.hv.2 R S F
 ·intro k r e w a H G c b v i p T u z L xT yT h lev V U hk hs hv hL hX cost
  norm_num[ubJ] at lev
  subst H
  obtain ⟨re,s,g,R,m,W,x,n,l,f,j,ay,o,rb⟩:=h.basics
  have A:=h.pay.pos
  have B:=h.pay.pole.1
  have D:=h.q.hi
  have I:=h.q.hc
  have J:=h.q.he.1
  have N:=h.cz
  have O:=h.bi
  have P:=h.so
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have rv:2*v<=r:=by have :=h.q.hv;have :=h.q.hr;by_cases t:v=1<;>[have :=hv t;skip]<;>omega
  obtain ⟨M,nu,lmu,xmu,nuq,rest,eqn⟩:=cost
  obtain F|F:=h.step V
  specialize eqn F;simp only[Mode53.spec,ubL,ubM] at eqn;obtain ⟨E,K⟩|⟨E,K,S,Q⟩|⟨E,K,S,Q⟩|⟨E,K,S⟩:=eqn;obtain C|C:=nu;exact ZpN 9 C hk P R W U J A hL K E O N I f j V D;exact ZeW 21 P hk A hL K U m R O C D N B I E V;obtain C|C:=nu;exact ZpN 10 C hk P R W U J A K Q E O N I f j V D;exact ZeW 22 P hk A K Q U m R O C D N B I E V;obtain C|C:=nu;exact ZpN 11 C hk P R W U J A K Q E O N I f j V D;exact ZeW 23 P hk A K Q U m R O C D N B I E V;obtain C|C:=nu
  exact ZqP 22 A lmu C hs S W x n U rv h.q.hr N I O B F D;exact ZpM 7 h.q.hs hk A E S R n rv h.q.hr J N I O D F
  have y:=rest (by omega);simp only[Mode53.spec,ubL,ubM] at y;obtain E|E:=nu;exact ZpN 8 A lmu y E P hs W f j N n J O D B s o F;obtain C|⟨C,d⟩:=uca nuq;exact ZeW 24 P hk A lmu y U m R O E D N B C o F;exact ZeW 20 P hk A y C E rv n R B J N O D o F
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hb0 high cost
  norm_num[ubJ] at lev
  subst H
  obtain ⟨re,un,um,o,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have A:=high.eq
  have B:=h.pay.pos
  have C:=h.q.hv.1
  have D:=h.q.he.1
  have E:=h.q.hc
  have J:=h.q.hL
  have K:=h.cz
  have N:=h.bi
  have O:=high.w2
  have Q:=h.q.hi
  have U:=h.pay.pole.1
  have V:=h.so
  have l:=h.q.hv.2
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have hg:=high.hi
  have s:=high.src
  have hw:r+1<=w:=high.hw
  obtain ⟨lm,la,lb⟩:=h.peak high
  obtain ⟨rest,hb2,hb3,one,se⟩:=cost
  obtain I|⟨I,f⟩|⟨I,f⟩|⟨I,f⟩:=h.bucket hg
  specialize one I;simp only[Main,Mode53.spec,ubL,ubM] at one;obtain ⟨F,M,P,YC⟩|⟨F,M,P⟩|⟨F,M,P⟩|⟨F,M⟩|⟨F,M,P,YC⟩|⟨F,M,P⟩|⟨F,M,P,_⟩|⟨F,M⟩:=one;exact Zaa 9 C h.q.ha F A V l hw h.b0 hg;exact Zaa 16 C h.q.ha F A V l hw h.b0 hg;exact ZqP 20 hw s V F A B M P h.b0 K U av yn ya E hg C;exact ZqP 16 F V A B av s J M K D N U yn ya hg E Q;obtain S|S:=ubS h.q.hp (by decide) (102);exact ZqP 21 Q la F S A B M YC K h.b0 U av yn ya E C hg;exact ZeW 12 F V A av o B M YC s S D K N E I Q;obtain S|S:=ubS h.q.hp (by decide) (89)
  exact ZqP 25 h.q.he.2 la F S A B J P K h.b0 U av yn ya E C hg;obtain R|⟨R,W⟩:=h.cash67;obtain ⟨j,YE⟩|j|⟨j,YE,YD,YI⟩|⟨j,YE,YD,YI⟩:=h.ueM high;exact yk 8 R j;exact ZeW 26 J B P F o R A s S D K j E N I Q;exact ZeW 13 F V A J B s uv P o R N K E hg YE Q;exact ZeW 15 A h.pay.floor YD F V J P o R Q K E h.b0 h.q.he.2 C hg;obtain j|⟨j,YE,YD,YI,YM⟩:=h.uCases;obtain YG|YG:=ubS h.modT (by decide) (0);exact Zac 2 R YG j;exact ZpM 5 F V J B P s S D YG j K E N I Q;exact ZeW 14 F V A J B P D N K E Q uv C hg R YD
  obtain ⟨S,m⟩|⟨S,m,YB,d⟩|⟨S,m,YB,d⟩|⟨S,m,YB,d,YK⟩|⟨S,m,YB,d,YK⟩:=h.ubv high;obtain R|⟨R,W⟩:=h.cash67;exact yk 6 S R;exact Zkh 7 O W m av F A lm s N M P S K E D I;obtain R|R:=ubS h.q.hp (by decide) (85);obtain j|j:=step53 p (834);exact ZqP 17 A d F O R s N M P yn ya o S K E C I;exact ZeW 18 A O F YB N lm av R M P j K hg E o un;exact ZeW 27 m YB d F A s R M P o S K E N Q I;obtain ⟨R,W⟩|R|⟨R,W,YA,n⟩|⟨R,W,YA,n⟩:=h.ueM high;exact yk 8 S R;exact Zkh 0 m d F O N lm A M P R o S h.q.he.2 K E I
  exact ZeW 17 A m n F YA s M P o S K E N Q W I;exact Zkh 1 high.w5 lm n F A O s l N M P o S K E I;exact Zkh 3 m d F A lm M P o S K E N s D C I;exact Zkh 3 m d F A lm M P o S K E N s D C I;obtain ⟨S,m⟩|S:=se I F;simp only at m;obtain ⟨R,W⟩|⟨R,W,YA,n⟩|⟨R,W,YA,n⟩|⟨R,W,YA,n,YJ⟩|⟨R,W,YA,n,YJ⟩:=h.ubv high;exact Zld 2 O W h.pay.floor av F N s lm A J M D yn ya K E I;exact ZqP 18 A n F O yn ya J M o R N s D K E C I;exact Zkh 2 high.w5 lm n F A O s l N J M o R K E I;exact Zkh 4 W n F A lm J M o R K E N s D C I
  exact Zkh 4 W n F A lm J M o R K E N s D C I;exact Zkh 5 O h.pay.floor S A lm av s l N J M K U un E I
  have y:=rest (by omega);simp only[Mode53.spec,ubL,ubM] at y;exact ZqP 27 O V A B J y K av yn ya D C N U Q f I
  have y:=rest (by omega);simp only[Mode53.spec,ubL,ubM] at y;exact Zld 0 O V A B J y K av yn ya D C N U Q cm I
  have y:=rest (by omega);simp only[Mode53.spec,ubL,ubM] at y;obtain ⟨x,g⟩|⟨x,g,YH,YF⟩|⟨x,g,YH,YF⟩|⟨x,g,YH,YF,YL⟩|⟨x,g,YH,YF,YL⟩:=h.ubv high;exact Zld 1 O V A B J y I K av yn ya D C N x Q f;obtain S|S:=ubV hb0 (by decide) (26);exact ZqP 26 O V A av J B y o x I D K N Q yn ya f;exact ZqP 19 A YF S O cm B J y yn ya o x N Q K D C;exact Zkh 6 O la A lm g av B J y I N K o Q un f;exact ZeW 16 A V g lm J B y o x I N s C K f D;exact ZeW 16 A V g lm J B y o x I N s C K f D
end ube.ubf
end
namespace uga.Frame
open FQ RationalRows ube.ubf
theorem xNf (z:wb9) (pay:∀ (d:Line53),ub6 .a 256 d -> 0<=T0 256 z d):xHN z:=by
 have h:=pay ⟨36005612,24046836,-30724577,6436504,18380949,-24817313,2063467,0,15937363,31632131,625029,8429645,-17085020,5312453,951004,0,885408⟩ ⟨by decide,by decide,by decide,qgD⟩
 dsimp only [xHN,holds,coords,xyJ,qval,coord]
 norm_num [Line53.total,Line53.offset] at h
 linear_combination (2:ℚ)/2*h
end uga.Frame
section
namespace ube.ubf
end ube.ubf
end
namespace uga.Frame
open FQ RationalRows ube.ubf
theorem xaD (z:wb9) (pay:∀ (d:Line53),ub6 .f 1024 d -> 0<=T0 1024 z d):xAR z:=le_refl (0:ℚ)
end uga.Frame
section
namespace ube.ubf
theorem zNW:weh .g 32 ⟨98892137,88929853,-138072741,33702566,35333930,-69036355,-16537385,14698300,5183254,142409999,0,-300057,-25461014,0,3889968,202652,1032590⟩ 10000010:=by
 constructor
 ·intro k r e w a H c b v i p T u z L xT yT h lev hb0 hz cost
  norm_num[ubJ] at lev
  subst H
  obtain ⟨re,f,um,S,uv,av,uk,o,ue,W,ya,j,cm,rb⟩:=h.basics
  have A:=h.pay.pole.1
  have D:=h.q.hi
  have E:=h.q.hc
  have G:=h.q.he.2
  have N:=h.bi
  have Q:=h.q.hX
  have R:=h.q.hL
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨s,U,O,kz,x,az,ar⟩:=h.noG hz
  change Zero45 _ _ _ _ _ at cost
  obtain ⟨C,B,K,J⟩|⟨C,B⟩|⟨C,B⟩|⟨C,B⟩|⟨C,B⟩:=cost
  obtain F|⟨F,YB,YA,l,g,m⟩:=h.vCases;obtain ⟨I,M⟩|⟨I,M⟩|⟨I,M,P,V⟩|⟨I,M,P,V⟩|⟨I,M,P,V⟩|⟨I,M,P,V⟩|⟨I,M,P,V⟩:=h.ucJ;exact Zez 12 h.q.hv.1 h.so U O C K J az W j B E N I D;obtain n|n:=ubS h.q.hp (by decide) (0);exact Zez 7 h.so W C O re K J B E N S f D F;exact Zez 8 h.so M C K J h.b0 B E n G S f j D F;exact Zez 5 C M P O K J B E N S f j G D F;exact Zez 5 C M P O K J B E N S f j G D F;exact Zez 5 C M P O K J B E N S f j G D F;exact Zez 5 C M P O K J B E N S f j G D F;exact Zez 5 C M P O K J B E N S f j G D F
  exact Zez 9 W K J B E N C U m A s kz F D;obtain F|⟨F,YB,YA,l,g,m⟩:=h.vCases;obtain I|I:=ubS (show (a-a%2)%2=0 by omega) (by decide) (19);exact Zez 16 o W C O ue Q B R E N S A D F;exact Zez 6 C h.so Q B E R S A h.b0 h.limit I ya D G F;exact Zez 13 h.q.he.1 C O U F W Q B R E N m A D;exact Zez 14 h.q.he.1 o C O U W Q B R E S N A D;exact Zez 15 h.q.he.1 o C O U W Q B R E S N A D;obtain F|F:=ubS h.q.hp (by decide) (3);exact Zai 3 h.q.hv.1 C x s F;obtain I|⟨I,M,P,V,YC,d⟩:=h.vCases
  exact Zez 10 W Q B R h.so E N uk S A F G D I;exact Zez 11 W Q B C R E N F s kz I A d D
 ·intro k r e w a H G c b v i p T u z L xT yT sp sn sB h lev hb0 N J hw hf hp cost
  norm_num[ubJ] at lev
  subst H
  obtain ⟨j,V,W,M,Q,P,R,U,f,I,S,O,K,m⟩:=h.basics
  have D:=h.q.hi
  have E:=h.q.hX
  have F:=h.q.hL
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ef,gr,her,lf⟩:=h.outside N hw hf
  obtain ⟨cost,more⟩:=cost
  obtain ⟨A,B⟩|⟨A,B⟩|⟨A,B,C⟩|⟨A,B,C⟩|⟨A,B⟩:=cost
  exact ZoL 18 E B sB h.so R P I F h.b0 K gr her J h.q.hv.2 O h.pay.pole.1 D;exact ZoL 13 P O A I sB h.so M E B F K J her gr N h.b0 D;exact ZoL 14 P O A I C sB h.so M E F K J her gr N h.b0 D;exact ZoL 16 Q I sB M E C F K h.bi A gr hw her J h.q.he.2 D;exact ZoL 15 Q I sB M E B F K h.bi A gr hw her J h.q.he.2 D
 ·intro k r e w a H G c b v i p T u z L xT yT sp sn sB h lev S R hk hs hv hL hX cost
  norm_num[ubJ] at lev
  subst H
  obtain ⟨g,V,s,U,f,W,x,n,d,Q,o,ay,j,l⟩:=h.basics
  have A:=h.pay.pole.1
  have C:=h.q.hi
  have E:=h.q.he.1
  have I:=h.q.hc
  have N:=h.so
  have O:=h.b0
  have m:=h.q.hv.2
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have rv:2*v<=r:=by have :=h.q.hv;have :=h.q.hr;by_cases t:v=1<;>[have :=hv t;skip]<;>omega
  obtain ⟨M,nu,lmu,xmu,nuq,rest,eqn⟩:=cost
  obtain J|J:=h.step S
  specialize eqn J;simp only[Mode53.spec,ubL,ubM] at eqn;obtain ⟨B,F⟩|⟨B,F,K,P⟩|⟨B,F,K,P⟩|⟨B,F,K⟩:=eqn;obtain D|D:=nu;exact Zhp 25 D sB hk N hX F I hL B O Q W R E A V S C;exact Zhp 21 f hk Q sB N U hX F hL I O R m D B C S;obtain D|D:=nu;exact Zhp 26 D sB hk N K P I F B O Q W R E A V S C;exact Zhp 22 f hk Q sB N U K P F I O R m D B C S;obtain D|D:=nu;exact Zhp 27 D sB hk N K P I F B O Q W R E A V S C;exact Zhp 23 f hk Q sB N U K P F I O R m D B C S;exact ZoL 1 hk N Q F K R E I B O sn n h.q.hr A J C
  have y:=rest (by omega);simp only[Mode53.spec,ubL,ubM] at y;obtain B|B:=nu;exact Zhp 24 hs xmu y lmu B sB N sn O j Q A W V R E C J;exact Zhp 20 hk N Q xmu y U A j lmu O B J sn rv R E C
 ·intro k r e w a H G c b v i p T u z L xT yT sp sn sB h lev hb0 high cost
  norm_num[ubJ] at lev
  subst H
  obtain ⟨re,un,um,d,uv,av,uk,ur,ue,m,ya,ay,cm,rb⟩:=h.basics
  have A:=high.eq
  have B:=h.pay.pole.1
  have D:=h.q.he.1
  have E:=h.q.hi
  have J:=h.q.hc
  have K:=h.q.hX
  have O:=high.w2
  have P:=h.q.ha
  have S:=h.q.hL
  have U:=h.so
  have V:=h.b0
  have o:=h.bi
  have x:=h.q.hv.1
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have hg:=high.hi
  have n:=high.src
  have hw:r+1<=w:=high.hw
  obtain ⟨lm,la,lb⟩:=h.peak high
  obtain ⟨rest,hb2,hb3,one,se⟩:=cost
  obtain I|⟨I,g⟩|⟨I,g⟩|⟨I,g⟩:=h.bucket hg
  specialize one I;simp only[Main,Mode53.spec,ubL,ubM] at one;obtain ⟨C,F,N,YB⟩|⟨C,F,N⟩|⟨C,F,N⟩|⟨C,F⟩|⟨C,F,N,YB⟩|⟨C,F,N⟩|⟨C,F,N,_⟩|⟨C,F⟩:=one;exact Zaa 6 x P C A U h.q.hv.2 hw V hg;exact Zaa 13 x P C A U h.q.hv.2 hw V hg;exact ZoL 12 av hw sB d n U C A K N J F m P V hg x;exact ZhW 26 C sB U A K F S J m av P n D V B hg E;obtain M|⟨M,W,YF,YE,YD,YA⟩:=h.vCases;exact ZoL 10 av C sB d U A N YB J F V m E P hg D M;exact ZhW 27 C sB U A N YB J F V m n M B hg W E YA;obtain M|M:=ubS h.q.hp (by decide) (11)
  obtain Q|⟨Q,R,f,j,YC,YI⟩:=h.vCases;obtain s|s:=step53 e (0);exact Zam 17 x C U n V A P hg M s;exact ZoL 17 E U av sB la C A m d F N J S V hg Q s;exact Zal 1 h.q.he.2 C j A M R hg;exact ZoL 11 av C sB U A d F N J S V ay M n D I E;obtain M|⟨M,W,YF,YE,YD,YA⟩:=h.vCases;obtain ⟨Q,R⟩|⟨Q,R,f,j⟩|⟨Q,R,f,j⟩|⟨Q,R,f,j,YC⟩|⟨Q,R,f,j,YC⟩:=h.ubv high;exact ZoL 19 K N J C sB av A lm m ay F o E Q I D M;obtain s|s:=ubS h.q.hp (by decide) (10);exact ZoL 22 Q f sB d o C O A s K N J F m P hg x
  exact ZoL 6 A Q sB d m C R K N F J o s D E I M;exact ZoL 23 Q sB d K N J F m C A lm P o I R E M;exact ZoL 21 Q R sB d C A lm K N J F o ay n I D M;exact ZoL 21 Q R sB d C A lm K N J F o ay n I D M;obtain ⟨Q,R⟩|⟨Q,R,f,j⟩|⟨Q,R,f,j⟩|⟨Q,R,f,j,YC⟩|⟨Q,R,f,j,YC⟩:=h.ubv high;exact yk 8 YD Q;exact ZoL 2 A C O K N J F o sn m W B n I YA E M;exact Zag 9 h.q.he.2 f O E W M;exact Zad 0 n O R W M;exact Zad 0 n O R W M;obtain ⟨M,W⟩|M:=se I C;simp only at W;exact ZoL 7 lm C m A O K W J S d B o sn n D I E
  exact ZoL 8 lm M m A O K F J S d B o sn n D I E
  have y:=rest (by omega);simp only[Mode53.spec,ubL,ubM] at y;exact ZoL 4 A O U K y S g I V d B m P sn n D E
  have y:=rest (by omega);simp only[Mode53.spec,ubL,ubM] at y;obtain l|⟨l,YH,YG⟩|l:=hb3 I;exact ZoL 20 l sB U A K y S cm m av P n D V B E I;obtain M|⟨M,W,YF,YE,YD,YA⟩:=h.vCases;exact ZoL 0 l U YG lm m av P y cm I V YH sn B E M D;exact ZoL 3 A l O YG y cm YH o sn m W B I n YA E M;exact ZoL 9 lm l m A O K y S d B cm o sn n D I E
  have y:=rest (by omega);simp only[Mode53.spec,ubL,ubM] at y;exact ZoL 5 A O U K y cm S g V d B m P sn n D E
end ube.ubf
end
namespace uga.Frame
open FQ RationalRows ube.ubf
theorem zSm (z:wb9) {sel:FifthJet.Trial} (pay:∀ (d:Line53) (C E:ℤ),uiA sel 32 d C E -> 0<=T0 32 z d+C*z.mix+E*z.x23):qmS z:=by
 have h:=pay ⟨98892137,88929853,-138072741,33702566,35333930,-69036355,-16537385,14698300,5183254,142409999,0,-300057,-25461014,0,3889968,202652,1032590⟩ (0) (10000010) ⟨by decide,by decide,by decide,qgY zNW⟩
 dsimp only [qmS,holds,coords,qjW,qval,coord]
 norm_num [Line53.total,Line53.offset] at h
 linear_combination (2:ℚ)/1*h
end uga.Frame
section
namespace ube.ubf
theorem zOf:weh .g 64 ⟨4000000500,2453522089,-3999999980,975789030,1024211085,-1999999975,-414062502,185643566,288237025,2000000010,0,908296842,-947942330,0,236985614,0,0⟩ 3511519431:=by
 constructor
 ·intro k r e w a H c b v i p T u z L xT yT h lev hb0 hz cost
  norm_num[ubJ] at lev
  subst H
  obtain ⟨re,O,um,S,uv,av,uk,ur,ue,R,ya,V,cm,rb⟩:=h.basics
  have B:=h.q.hi
  have C:=h.q.hc
  have D:=h.pay.pole.1
  have G:=h.q.he.2
  have I:=h.bi
  have U:=h.q.hL
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨m,P,M,d,W,az,ar⟩:=h.noG hz
  change Zero45 _ _ _ _ _ at cost
  obtain ⟨A,E,l,g⟩|⟨A,E⟩|⟨A,E⟩|⟨A,E⟩|⟨A,E⟩:=cost
  obtain F|⟨F,x,s,o,n,j⟩:=h.vCases;obtain ⟨K,J⟩|⟨K,J⟩|⟨K,J,N,Q⟩|⟨K,J,N,Q⟩|⟨K,J,N,Q⟩|⟨K,J,N,Q⟩|⟨K,J,N,Q⟩:=h.ucJ;exact Zau 4 h.q.hs ue P A M R E C F I B K;obtain f|f:=ubS h.q.hp (by decide) (0);exact Zau 3 h.q.hK R A M re E C I B S O F;exact Zbe 24 h.so J A C V E f G I S B O F;exact Zbe 23 A J N M V E C G I B S O F;exact Zbe 23 A J N M V E C G I B S O F;exact Zbe 23 A J N M V E C G I B S O F;exact Zbe 23 A J N M V E C G I B S O F;exact Zbe 23 A J N M V E C G I B S O F;exact Zbe 25 R A P O E C I D m d F B
  exact Zau 0 h.q.he.1 h.q.hr A M P R U O C I B D;exact Zau 1 h.q.he.1 h.q.hr A M P R U O C I B D;exact Zau 2 h.q.he.1 h.q.hr A M P R U O C I B D;obtain F|⟨F,x,s,o,n,j⟩:=h.vCases;obtain K|K:=ubS h.q.hp (by decide) (7);exact Zai 2 h.q.hv.1 A W m K;exact Zbe 26 R U h.so uk C S K G D I B F;exact Zbe 27 R U A C W m d F j I D B
 ·intro k r e w a H G c b v i p T u z L xT yT sp sn sB h lev hb0 O K hw hf hp cost
  norm_num[ubJ] at lev
  subst H
  obtain ⟨W,J,S,Q,I,m,U,R,V,F,P,j,M,f⟩:=h.basics
  have A:=h.pay.pole.1
  have D:=h.q.hi
  have E:=h.q.hL
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ef,gr,her,lf⟩:=h.outside O hw hf
  obtain ⟨cost,more⟩:=cost
  obtain ⟨B,C⟩|⟨B,C⟩|⟨B,C,N⟩|⟨B,C,N⟩|⟨B,C⟩:=cost
  exact Zob 12 B F h.so sB h.b0 E M gr A her K I J D;exact ZtH 17 B F h.so sB h.b0 E M gr A her K I J D;exact Zob 9 F E M ef h.bi gr A sB hw her K I J D;exact Zob 7 F E B M gr h.bi A sB hw her K D I J;exact Zob 8 F E B M gr h.bi A sB hw her K D I J
 ·intro k r e w a H G c b v i p T u z L xT yT sp sn sB h lev Q O hk hs hv hL hX cost
  norm_num[ubJ] at lev
  subst H
  obtain ⟨x,P,o,W,R,U,s,n,j,N,m,g,f,d⟩:=h.basics
  have A:=h.pay.pole.1
  have D:=h.q.hc
  have I:=h.q.he.2
  have J:=h.q.hi
  have K:=h.bi
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have rv:2*v<=r:=by have :=h.q.hv;have :=h.q.hr;by_cases t:v=1<;>[have :=hv t;skip]<;>omega
  obtain ⟨M,nu,lmu,xmu,nuq,rest,eqn⟩:=cost
  obtain E|E:=h.step Q
  specialize eqn E;simp only[Mode53.spec,ubL,ubM] at eqn;obtain ⟨B,F⟩|⟨B,F,S,V⟩|⟨B,F,S,V⟩|⟨B,F,S⟩:=eqn;obtain C|C:=nu;exact ZnD 21 C O hk sB hs N hL D B K J A U R Q P;exact ZnD 17 N hL D h.so K sB hs C O I A B R P Q;obtain C|C:=nu;exact ZnD 22 C O hk sB hs N F D B K J A U R Q P;exact ZnD 18 N F D h.so K sB hs C O I A B R P Q;obtain C|C:=nu;exact ZnD 23 C O hk sB hs N F D B K J A U R Q P;exact ZnD 19 N F D h.so K sB hs C O I A B R P Q;exact Zob 2 j O N hk hs rv B D W K J A E sn
  have y:=rest (by omega);simp only[Mode53.spec,ubL,ubM] at y;obtain B|B:=nu;exact ZnD 24 sB lmu B hk hs N f U O I K J A P E sn;exact ZnD 20 N lmu B W f hk hs E rv O I A K J sn
 ·intro k r e w a H G c b v i p T u z L xT yT sp sn sB h lev hb0 high cost
  norm_num[ubJ] at lev
  subst H
  obtain ⟨re,un,um,s,uv,l,uk,ur,ue,R,ya,ay,cm,rb⟩:=h.basics
  have A:=h.pay.pole.1
  have B:=high.eq
  have D:=h.q.hi
  have F:=h.q.hc
  have K:=h.q.hL
  have M:=h.q.he.1
  have O:=h.bi
  have Q:=high.w2
  have S:=h.so
  have V:=h.q.ha
  have YB:=h.b0
  have YC:=h.q.hv.2
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have g:=high.hi
  have m:=high.src
  have hw:r+1<=w:=high.hw
  obtain ⟨d,la,lb⟩:=h.peak high
  obtain ⟨rest,hb2,hb3,one,se⟩:=cost
  obtain E|⟨E,f⟩|⟨E,f⟩|⟨E,f⟩:=h.bucket g
  specialize one E;simp only[Main,Mode53.spec,ubL,ubM] at one;obtain ⟨C,I,W,YG⟩|⟨C,I,W⟩|⟨C,I,W⟩|⟨C,I⟩|⟨C,I,W,YG⟩|⟨C,I,W⟩|⟨C,I,W,_⟩|⟨C,I⟩:=one;exact Zaa 7 h.q.hv.1 V C B S YC hw YB g;exact Zaa 14 h.q.hv.1 V C B S YC hw YB g;exact Zob 1 hw m sB S C B F R I l h.q.hv.1 A YB un g;exact ZtH 18 C m S sB B K R F YB A D l uv g un;exact ZtH 19 C m S sB B R I F YB A D l uv g un;obtain J|J:=ubS h.q.hp (by decide) (22);obtain N|⟨N,P,o,n,YD,YF⟩:=h.vCases;exact Zob 0 S sB la C J B F K R l V A YB N g
  exact Zal 2 h.q.he.2 C n B J P g;obtain N|⟨N,P,o,n,YD,YF⟩:=h.vCases;obtain j|j:=ubS (show (a-a%2)%2=0 by omega) (by decide) (0);exact Zob 10 F K C s sB l O B j ay D E J M N;exact ZtH 20 C j S sB B l s K F YB g J M D N;exact Zob 3 K R C F O A sB B J m YC P YF E D;obtain J|⟨J,x,YJ,YI,YH,YE⟩:=h.vCases;obtain ⟨N,P⟩|⟨N,P,o,n⟩|⟨N,P,o,n⟩|⟨N,P,o,n,YD⟩|⟨N,P,o,n,YD⟩:=h.ubv high;exact Zob 16 sB R C l B d I F M O D E N sn J;obtain j|j:=ubS h.q.hp (by decide) (21);exact Zob 15 o C O sB B d j F R I s N g V J
  exact ZtH 21 B C sB P ay I F s N O j M E D J;exact Zob 11 F R C I sB s N B d P V O E D J;exact Zob 14 P C sB B d ay I F s N O E m M J;exact Zob 14 P C sB B d ay I F s N O E m M J;exact ZtH 22 B m C Q R I x F J YE O D A E sn;obtain ⟨J,x⟩|J:=se E C;simp only at x;exact Zob 4 R d C B Q m F K ay s A O D E sn;exact Zob 5 R d J B Q m F K ay s A O D E sn
  have y:=rest (by omega);simp only[Mode53.spec,ubL,ubM] at y;exact ZtH 25 B Q la R ay f E K m uv s O A D sn
  have y:=rest (by omega);simp only[Mode53.spec,ubL,ubM] at y;obtain U|⟨U,YA,YL⟩|U:=hb3 E;exact Zob 13 U m S sB B K R cm YB A D l uv E un;obtain J|⟨J,x,YJ,YI,YH,YE⟩:=h.vCases;exact ZtH 26 S B d M cm E l R V YA O D A J sn;exact ZtH 23 B m U Q R YA x cm J YE O D A E sn;exact Zob 6 R d U B Q m K ay cm s A E O D sn
  have y:=rest (by omega);simp only[Mode53.spec,ubL,ubM] at y;obtain U|⟨U,YA,YL,YN,YM,YK⟩:=h.vCases;exact ZtH 27 S B d cm f K M R s O D V A U sn;exact ZtH 24 B m S Q cm f K R YA YC O YK D A sn
end ube.ubf
end
namespace uga.Frame
open FQ RationalRows ube.ubf
theorem zU3 (z:wb9) {sel:FifthJet.Trial} (pay:∀ (d:Line53) (C E:ℤ),uiA sel 64 d C E -> 0<=T0 64 z d+C*z.mix+E*z.x23):qip z:=by
 have h:=pay ⟨4000000500,2453522089,-3999999980,975789030,1024211085,-1999999975,-414062502,185643566,288237025,2000000010,0,908296842,-947942330,0,236985614,0,0⟩ (0) (3511519431) ⟨by decide,by decide,by decide,qgY zOf⟩
 dsimp only [qip,holds,coords,qoa,qval,coord]
 norm_num [Line53.total,Line53.offset] at h
 linear_combination (2:ℚ)/2*h
end uga.Frame
section
namespace ube.ubf
theorem qde:EvenRules53 1024 ⟨65160155,65160155,-113925183,32605695,24357022,-56962577,-32554007,8197055,48904482,97570744,0,-12295577,120,0,0,0,0⟩:=by
 constructor
 ·intro k r e w a H c b v i p T u h lev hb0 hz cost
  norm_num[ubJ] at lev
  subst H
  obtain ⟨re,s,l,M,n,av,f,o,ue,R,g,N,cm,rb⟩:=h.basics
  have A:=h.q.hi
  have B:=h.q.hc
  have G:=h.q.hv.1
  have I:=h.q.he.1
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨m,U,E,j,x,O,ar⟩:=h.noG hz
  obtain J|J|J:=cost
  obtain C|⟨C,L,Q,P,d,W⟩:=h.vCases;obtain ⟨D,F⟩|⟨D,F⟩|⟨D,F,K,S⟩|⟨D,F,K,S⟩|⟨D,F,K,S⟩|⟨D,F,K,S⟩|⟨D,F,K,S⟩:=h.ucJ;exact Zcf 1 A f C U E J O R D N B;obtain V|V:=ubS h.q.hp (by decide) (0);exact Zcf 0 A h.q.hs D M R J E V G B;exact ZbZ 26 J D M F h.so A N V h.q.he.2 h.b0 B C;exact Zcf 6 O C D F E K J M A N B;exact Zcf 6 O C D F E K J M A N B;exact Zcf 6 O C D F E K J M A N B;exact Zcf 6 O C D F E K J M A N B;exact Zcf 6 O C D F E K J M A N B;exact ZbZ 27 R h.pay.pole.1 J h.so h.b0 W B m j A C
  obtain ⟨C,L⟩|⟨C,L⟩|⟨C,L,Q,P⟩|⟨C,L,Q,P⟩|⟨C,L,Q,P⟩|⟨C,L,Q,P⟩|⟨C,L,Q,P⟩:=h.ucJ;exact Zcf 3 I A o U E J O R C N B;exact Zcf 5 J L M N h.limit U B m A n s;exact Zcf 2 I A G C M E J O R N B;exact Zcf 2 I A G C M E J O R N B;exact Zcf 2 I A G C M E J O R N B;exact Zcf 2 I A G C M E J O R N B;exact Zcf 2 I A G C M E J O R N B;exact Zcf 4 h.pay.pole.1 f J h.so j A M R h.b0 B h.q.he.2
 ·intro k r e w a H G c b v i p T u h lev hb0 B E hw
  norm_num[ubJ] at lev
  subst H
  obtain ⟨Q,N,O,L,K,V,D,M,P,A,J,U,S,R⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain C|⟨C,j,I,f,W,F⟩:=h.vCases
  exact ZtB 6 h.q.hs B D h.so hw h.q.hi A h.b0 h.pay.pole.1 h.q.hc h.q.he.1 C;exact ZtB 4 B A h.pay.pole.1 h.so E h.q.hv.2 hw I F h.b0 h.q.hc h.q.hi
 ·intro k r e w a H G c b v i p T u h lev hb0 high
  norm_num[ubJ] at lev
  subst H
  obtain ⟨x,m,n,M,f,K,o,j,s,L,S,O,F,d⟩:=h.basics
  have B:=high.eq
  have D:=h.q.he.1
  have E:=h.q.hi
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have J:=high.hi
  have N:=high.src
  have hw:r+1<=w:=high.hw
  obtain ⟨R,la,lb⟩:=h.peak high.toHigh53
  obtain I|I:=ubV hb0 (by decide) (2)
  obtain A|A:=ubS h.q.hp (by decide) (409);exact Zml 27 h.so I K L la B A N h.pay.pole.1 h.q.hv.1 h.b0 F J;obtain C|C:=ubS (show (a-a%2)%2=0 by omega) (by decide) (0);exact ZtB 3 K M h.so B C h.b0 O F J A N D E;exact ZtB 0 K B M I h.so N E C S D h.b0 F J;obtain A|⟨A,Q,W,V,U,P⟩:=h.vCases;obtain C|C:=ubS h.q.hp (by decide) (342);exact ZtB 1 K J M I B R F E L O D A;exact ZtB 2 K C M I B R F E L O D A;exact ZtB 5 J I F B high.w2 h.pay.pole.1 L P Q N E A
end ube.ubf
end
namespace uga.Frame
open FQ RationalRows ube.ubf
theorem qyg (z:wb9) (pay:∀ (d:Line53),ub6 .even 1024 d -> 0<=T0 1024 z d):qGu z:=by
 have h:=pay ⟨65160155,65160155,-113925183,32605695,24357022,-56962577,-32554007,8197055,48904482,97570744,0,-12295577,120,0,0,0,0⟩ ⟨by decide,by decide,by decide,⟨by decide,by decide,qde⟩⟩
 dsimp only [qGu,holds,coords,qIU,qval,coord]
 norm_num [Line53.total,Line53.offset] at h
 linear_combination (2:ℚ)/1*h
end uga.Frame
section
namespace ube.ubf
theorem zYj:EvenRules53 512 ⟨110847179,96375516,-193777204,55505170,41383557,-67945261,-55341556,0,83203174,220120938,0,0,120,0,0,0,0⟩:=by
 constructor
 ·intro k r e w a H c b v i p T u h lev hb0 hz cost
  norm_num[ubJ] at lev
  subst H
  obtain ⟨j,D,V,S,R,x,W,U,f,P,Q,s,n,m⟩:=h.basics
  have F:=h.q.hc
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨I,E,C,G,J,o,d⟩:=h.noG hz
  obtain B|B|B:=cost
  obtain A|⟨A,O,N,M,L,K⟩:=h.vCases;exact Zuc 10 h.bi h.so B C E h.q.hr A D F;exact Zuc 9 B h.so h.bi D F I G h.q.hi A;linarith only[F,h.q.he.1,h.q.hv.2,h.bi,h.so,D,C,hz.hw,B];linarith only[F,h.q.he.2,h.q.hv.1,h.bi,h.so,D,I,G,B]
 ·intro k r e w a H G c b v i p T u h lev hb0 D C hw
  norm_num[ubJ] at lev
  subst H
  obtain ⟨O,B,M,K,J,S,N,L,E,F,I,R,Q,P⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain A|A:=ubV hb0 (by decide) (0)
  ·linarith only[h.q.hc,h.q.hi,h.q.hs,h.bi,h.so,B,E,D,C,A]
  ·linarith only[h.q.hc,h.q.he.1,h.q.hi,h.bi,h.so,B,D,C,hw,A]
 ·intro k r e w a H G c b v i p T u h lev hb0 high
  norm_num[ubJ] at lev
  subst H
  obtain ⟨Q,B,N,L,K,U,O,M,P,F,I,S,E,R⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have D:=high.hi
  have C:=high.src
  have hw:r+1<=w:=high.hw
  obtain ⟨J,la,lb⟩:=h.peak high.toHigh53
  obtain A|A:=ubV hb0 (by decide) (2)
  exact Zbr 8 high.eq A h.so C h.q.hi B F I h.b0 E h.q.he.1 D;exact Zel 24 h.q.he.1 D high.w5 A high.eq J E C h.bi B h.q.hi
end ube.ubf
end
namespace uga.Frame
open FQ RationalRows ube.ubf
theorem zH8 (z:wb9) (pay:∀ (d:Line53),ub6 .even 512 d -> 0<=T0 512 z d):zWz z:=by
 have h:=pay ⟨110847179,96375516,-193777204,55505170,41383557,-67945261,-55341556,0,83203174,220120938,0,0,120,0,0,0,0⟩ ⟨by decide,by decide,by decide,⟨by decide,by decide,zYj⟩⟩
 dsimp only [zWz,holds,coords,zVV,qval,coord]
 norm_num [Line53.total,Line53.offset] at h
 linear_combination (2:ℚ)/2*h
end uga.Frame
section
namespace ube.ubf
theorem zN8:Rules53 .f 512 ⟨122850623,122850623,-245700226,56211459,66638779,-122850098,-21034248,0,34171363,280757653,0,22802235,-49110647,4000000002,3401884,0,1183440⟩:=by
 constructor
 ·intro k r e w a H c b v i p T u z L xT yT h lev hb0 hz cost
  norm_num[ubJ] at lev
  subst H
  obtain ⟨re,U,um,S,g,av,l,ur,f,yn,o,ay,cm,rb⟩:=h.basics
  have A:=h.q.hi
  have B:=h.q.hc
  have F:=h.cz
  have I:=h.q.he.1
  have O:=h.q.he.2
  have P:=h.q.hL
  have d:=h.q.hv.1
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨j,Q,J,s,m,az,ar⟩:=h.noG hz
  change udL _ _ _ _ _ at cost
  obtain ⟨D,C,x,M⟩|⟨D,C⟩|⟨tn71,C⟩:=cost
  obtain K|⟨K,n,YD,YC,YB,YA⟩:=h.vCases;obtain ⟨E,G⟩|⟨E,G⟩|⟨E,G,N,R⟩|⟨E,G,N,R⟩|⟨E,G,N,R⟩|⟨E,G,N,R⟩|⟨E,G,N,R⟩:=h.ucJ;exact ZtQ 25 h.b0 U h.so f D J A M C E B K F;obtain W|W:=ubS (show (a-a%2)%2=0 by omega) (by decide) (1);obtain V|V:=ubS (show (a-a%2)%2=0 by omega) (by decide) (0);exact Zgo 3 h.q.hs D J f A M C S B U K F;exact Zcz 17 h.limit V o D J f A M C S B U K F;exact Zcz 16 E S M C D J h.limit A W o B O K F;exact ZaQ 25 D E S G N J M C B O A K F;exact ZaQ 25 D E S G N J M C B O A K F
  exact ZaQ 25 D E S G N J M C B O A K F;exact ZaQ 25 D E S G N J M C B O A K F;exact ZaQ 25 D E S G N J M C B O A K F;exact Zgo 2 M C h.pay.pole.1 D B Q U j s A K F;obtain K|⟨K,n⟩|K:=h.noGPay;exact Zaq 6 I D K az h.so hz.hw h.b0 h.q.hv.2 d;exact ZtQ 26 I C D J Q d P K B A U F;obtain ⟨E,G⟩|⟨E,G⟩|⟨E,G,N,R⟩|⟨E,G,N,R⟩|⟨E,G,N,R⟩|⟨E,G,N,R⟩|⟨E,G,N,R⟩:=h.ucJ;exact Zgo 0 I hz.hw C D J Q P E B A U F;exact ZaQ 26 D C G P S B h.limit Q j A g U F;exact ZtQ 27 I C D J Q d P S B A U F;exact Zgo 1 I hz.hw C D J Q P S B A U F
  exact Zgo 1 I hz.hw C D J Q P S B A U F;exact Zgo 1 I hz.hw C D J Q P S B A U F;exact Zgo 1 I hz.hw C D J Q P S B A U F
  have tf:4*(k-r+w)<= -512:=(by omega);exact Zgo 4 l S C P tf m s j O B A F
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hb0 D E hw hf hp cost
  norm_num[ubJ] at lev
  subst H
  obtain ⟨V,M,J,I,Q,N,S,R,U,O,P,f,F,W⟩:=h.basics
  have K:=h.q.he.1
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ef,gr,her,lf⟩:=h.outside D hw hf
  obtain ⟨cost,more⟩:=cost
  obtain ⟨B,A⟩|⟨B,A⟩:=cost
  obtain C|C:=more (by omega);exact Zfs 26 h.so A B C h.q.hL h.pay.pole.1 N E h.q.hi h.b0 F K M D h.cz;exact Zkd 2 J B A C h.so I h.q.hL E K h.b0 F h.q.hi D h.cz;exact Zkd 1 J B h.so I A h.q.hL E K h.b0 F gr D h.q.hi h.cz
 ·intro k r e w a H G c b v i p T u z L xT yT h lev S Q hk hs hv hL hX cost
  norm_num[ubJ] at lev
  subst H
  obtain ⟨g,o,j,f,x,U,d,m,s,V,W,ay,n,l⟩:=h.basics
  have A:=h.pay.pole.1
  have B:=h.q.he.1
  have C:=h.q.hi
  have F:=h.q.hc
  have K:=h.so
  have N:=h.cz
  have O:=h.b0
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have rv:2*v<=r:=by have :=h.q.hv;have :=h.q.hr;by_cases t:v=1<;>[have :=hv t;skip]<;>omega
  obtain ⟨M,nu,lmu,xmu,nuq,rest,eqn⟩:=cost
  obtain I|I:=h.step S
  specialize eqn I;simp only[Mode53.spec,ubL,ubM] at eqn;obtain ⟨E,J⟩|⟨E,J,R,P⟩|⟨E,J,R,P⟩|⟨E,J,R⟩:=eqn;obtain D|D:=nu;exact ZmF 18 D hk K J hL E U F O A V W S Q B C N;exact ZgQ 4 j hk K f J hL Q B O F D E C S N;obtain D|D:=nu;exact ZmF 19 D hk K P J E U F O A V W S Q B C N;exact ZgQ 5 j hk K f P J Q B O F D E C S N;obtain D|D:=nu;exact ZmF 20 D hk K P J E U F O A V W S Q B C N;exact ZgQ 6 j hk K f P J Q B O F D E C S N;obtain D|D:=nu;exact ZcS 8 hk lmu D K R U m rv Q I F O A C B N
  exact Zkd 0 K hk h.q.hs s Q R E O A o F I C N
  have y:=rest (by omega);simp only[Mode53.spec,ubL,ubM] at y;obtain E|E:=nu;exact ZmF 17 y lmu E K hs rv U V W O A n Q C I B N;exact Zfs 22 hk K y lmu E O A m rv n I Q B C N
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hb0 high cost
  norm_num[ubJ] at lev
  subst H
  obtain ⟨re,un,um,U,uv,m,uk,ur,ue,yn,l,ay,cm,rb⟩:=h.basics
  have A:=high.eq
  have C:=h.q.he.1
  have D:=h.q.hi
  have E:=h.q.hc
  have M:=h.cz
  have N:=h.q.hL
  have Q:=h.b0
  have R:=high.w2
  have S:=h.q.hv.1
  have o:=h.so
  have s:=h.pay.pole.1
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have n:=high.hi
  have V:=high.src
  have hw:r+1<=w:=high.hw
  obtain ⟨d,la,lb⟩:=h.peak high
  obtain ⟨rest,hb2,hb3,one,se⟩:=cost
  obtain I|⟨I,j⟩|⟨I,j⟩|⟨I,j⟩:=h.bucket n
  specialize one I;simp only[Main,Mode53.spec,ubL,ubM] at one;obtain ⟨B,F,J,x⟩|⟨B,F,J⟩|⟨B,F,J⟩|⟨B,F⟩|⟨B,F,J,x⟩|⟨B,F,J⟩|⟨B,F,J,_⟩|⟨B,F⟩:=one;exact Zaa 10 S h.q.ha B A o h.q.hv.2 hw Q n;exact Zaa 17 S h.q.ha B A o h.q.hv.2 hw Q n;exact Zfs 23 o m B U la A hw V J F E Q n S M;obtain K|K:=ubS h.q.hp (by decide) (230);exact Zfs 20 B la V A K F N s E m Q un S n M;exact Zfs 27 m B A o U F N Q E I K V C D M;exact Zfs 21 B A la x m U s F E V D n C Q M;obtain K|K:=ubS h.q.hp (by decide) (179)
  obtain O|O:=step53 e (0);exact Zam 18 S B o V Q A h.q.ha n K O;obtain W|⟨W,YB,YG,YA,YF,YE⟩:=h.vCases;exact ZcS 9 m B U A la J yn l N E h.q.hv.2 n Q W O M;exact Zal 3 h.q.he.2 B YA A K YB n;obtain O|O:=ubS (show (a-a%2)%2=0 by omega) (by decide) (1);obtain W|W:=ubS (show (a-a%2)%2=0 by omega) (by decide) (0);exact ZcS 10 m U J N B E A W ay V K C I D M;exact ZgQ 0 m B A o U J N Q E I K V C D M;exact ZcS 11 um B U o A J N E Q O l n V C D M
  obtain ⟨K,P⟩|⟨K,P,f,g⟩|⟨K,P,f,g⟩|⟨K,P,f,g,YD⟩|⟨K,P,f,g,YD⟩:=h.ubv high;exact ZgQ 7 R m B A d J F V C E K I D M;obtain O|O:=ubS h.q.hp (by decide) (170);exact ZcS 13 K f U B R A O J F E yn l n S M;obtain W|W:=step53 p (1679);exact ZgQ 8 K P f U B A O V J F E I D M;exact ZgQ 8 K P f U B A O V J F E I D M;obtain O|⟨O,YC,YK,YJ,YI,YH⟩:=h.vCases;exact ZcS 12 K U J F B A d yn l E I P D O M;exact Zag 9 h.q.he.2 f R D YC O;exact ZgQ 9 K P U B A d J F V C E I D M;exact ZgQ 9 K P U B A d J F V C E I D M
  obtain ⟨K,P⟩|K:=se I B;simp only at P;exact ZgQ 1 m d U B A R P N E V I C D M;exact ZgQ 2 m d U K A R F N E V I C D M
  have y:=rest (by omega);simp only[Mode53.spec,ubL,ubM] at y;exact Zfs 24 o m la A R U y N j I V D Q C M
  have y:=rest (by omega);simp only[Mode53.spec,ubL,ubM] at y;exact Zfs 25 o m la A R U y N cm I V D Q C M
  have y:=rest (by omega);simp only[Mode53.spec,ubL,ubM] at y;exact ZgQ 3 y N la A d I m U s j V C Q D M
end ube.ubf
end
namespace uga.Frame
open FQ RationalRows ube.ubf
theorem qjx (z:wb9) (pay:∀ (d:Line53),ub6 .f 512 d -> 0<=T0 512 z d):qwi z:=by
 have h:=pay ⟨122850623,122850623,-245700226,56211459,66638779,-122850098,-21034248,0,34171363,280757653,0,22802235,-49110647,4000000002,3401884,0,1183440⟩ ⟨by decide,by decide,by decide,zN8⟩
 dsimp only [qwi,holds,coords,qtq,qval,coord]
 norm_num [Line53.total,Line53.offset] at h
 linear_combination (2:ℚ)/1*h
end uga.Frame
section
namespace ube.ubf
theorem zYT:Rules53 .f 512 ⟨24499275,500,-70930331,16807435,18657855,-35465150,-7691387,8166260,6762904,98151222,0,-2683055,-12425998,4000000002,1022155,573268,220589⟩:=by
 constructor
 ·intro k r e w a H c b v i p T u z L xT yT h lev hb0 hz cost
  norm_num[ubJ] at lev
  subst H
  obtain ⟨re,g,um,V,uv,av,uk,ur,ue,m,ya,s,cm,rb⟩:=h.basics
  have A:=h.q.hc
  have D:=h.q.hv.2
  have F:=h.cz
  have G:=h.bi
  have I:=h.q.hv.1
  have O:=h.q.hX
  have P:=h.q.hL
  have S:=h.q.he.1
  have o:=h.q.hr
  have x:=h.q.he.2
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨W,f,N,kz,YA,l,ar⟩:=h.noG hz
  change udL _ _ _ _ _ at cost
  obtain ⟨C,B,M,K⟩|⟨C,B⟩|⟨tn71,B⟩:=cost
  obtain R|⟨R,YC,YF,YE,YD,YB⟩:=h.vCases;obtain ⟨E,J⟩|⟨E,J⟩|⟨E,J,Q,U⟩|⟨E,J,Q,U⟩|⟨E,J,Q,U⟩|⟨E,J,Q,U⟩|⟨E,J,Q,U⟩:=h.ucJ;exact ZgF 19 N C h.so m G W f K B M A I g E F;obtain n|n:=ubS (show (a-a%2)%2=0 by omega) (by decide) (0);obtain j|j:=step53 i (0);exact ZgF 26 h.q.hK E m C N re V K B M A G R j F;obtain d|d:=step53 k (-1);exact ZgF 22 m K B M A h.pay.pole.1 h.so uk C W D o I d F;exact ZcT 1 E m V K B M A C o G d W D j F;obtain j|j:=step53 i (0);exact ZcT 0 h.limit ya E n C N re V K B M A G R j F
  exact ZgF 14 C E h.so n V K B M W D A G o j F;exact ZgF 16 C E V J Q N K B M G W x A s R F;exact ZgF 15 C E V J Q N K B M G W h.q.hi A s R F;exact ZgF 16 C E V J Q N K B M G W x A s R F;exact ZgF 16 C E V J Q N K B M G W x A s R F;exact ZgF 15 C E V J Q N K B M G W h.q.hi A s R F;exact ZgF 23 h.q.hi m C f G W kz K B M A YB h.pay.pole.1 R F;obtain R|⟨R,YC⟩|R:=h.noGPay;exact Zaq 6 S C R l h.so hz.hw h.b0 D I;exact ZgF 21 N B C f hz.hw l G W P O m s A S R F
  obtain ⟨E,J⟩|⟨E,J⟩|⟨E,J,Q,U⟩|⟨E,J,Q,U⟩|⟨E,J,Q,U⟩|⟨E,J,Q,U⟩|⟨E,J,Q,U⟩:=h.ucJ;exact ZgF 20 N B C f hz.hw l W D G P O m s A E F;exact ZgF 18 uv C B J h.limit f W D G P O A s V g F;exact ZcT 2 E m V B P O C N W G D I A o F;exact ZcT 2 E m V B P O C N W G D I A o F;exact ZgF 24 S m B C N f P O A V G D I g F;exact ZgF 24 S m B C N f P O A V G D I g F;obtain n|n:=ubS (show (a-a%2)%2=0 by omega) (by decide) (0);exact ZgF 17 W E V G N B O C Q P m s A S o F;exact ZgF 25 S n B C N f P O A V G D I g F
  have tf:4*(k-r+w)<= -512:=(by omega);exact ZgF 27 x uk m V B tf YA G kz W P O A I F
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hb0 F J hw hf hp cost
  norm_num[ubJ] at lev
  subst H
  obtain ⟨m,R,f,N,V,M,S,W,j,I,U,Q,K,n⟩:=h.basics
  have C:=h.q.he.1
  have O:=h.q.hX
  have P:=h.q.hL
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ef,gr,her,lf⟩:=h.outside F hw hf
  obtain ⟨cost,more⟩:=cost
  obtain ⟨B,A⟩|⟨B,A⟩:=cost
  obtain E|E:=hf;obtain D|D:=more (by omega);exact ZoW 5 D A h.so O E h.bi J M P N h.pay.pole.1 I h.q.ha K F C h.cz;exact ZoW 4 M Q B A D h.so I N O P h.bi J h.q.hi K C F h.cz;exact ZoW 12 A P O E h.so I M S h.bi J h.q.hi K h.pay.pole.1 R F C h.cz;exact ZoW 3 M Q B h.so I N A O P K h.bi J h.q.hi gr F C h.cz
 ·intro k r e w a H G c b v i p T u z L xT yT h lev U S hk hs hv hL hX cost
  norm_num[ubJ] at lev
  subst H
  obtain ⟨re,x,l,m,g,V,uk,n,ue,R,d,o,s,rb⟩:=h.basics
  have A:=h.pay.pole.1
  have B:=h.q.he.1
  have E:=h.q.hc
  have I:=h.q.hv.1
  have K:=h.cz
  have N:=h.bi
  have P:=h.so
  have W:=h.q.hi
  have f:=h.q.ha
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have rv:2*v<=r:=by have :=h.q.hv;have :=h.q.hr;by_cases t:v=1<;>[have :=hv t;skip]<;>omega
  obtain ⟨M,nu,lmu,xmu,nuq,rest,eqn⟩:=cost
  obtain O|O:=h.step U
  specialize eqn O;simp only[Mode53.spec,ubL,ubM] at eqn;obtain ⟨D,F⟩|⟨D,F,J,Q⟩|⟨D,F,J,Q⟩|⟨D,F,J⟩:=eqn;obtain C|C:=nu;exact Znt 10 C hk P F hL hX R V f D E N S I A U B K;exact Znt 7 V o hk P R m F hX hL C N S W E D B U K;obtain C|C:=nu;exact Znt 11 C hk P Q F J R V f D E N S I A U B K;exact Znt 8 V o hk P R m Q J F C N S W E D B U K;obtain C|C:=nu;exact Znt 12 C hk P Q F J R V f D E N S I A U B K;obtain j|j:=step53 k (85);exact Znt 13 N V o R m P hk C S Q J F E D U j I K
  exact Znt 9 V o R m Q J F S hs hk E C D U j N W K;obtain C|C:=nu;exact Znt 5 hk xmu lmu C P J U n V N S I R f E A B K;exact Znu 20 hk P R J D F E N n S W h.q.hr A O B K
  have y:=rest (by omega);simp only[Mode53.spec,ubL,ubM] at y;obtain D|D:=nu;exact Znt 6 y lmu xmu D P hs n m A N S I R s f O B K;exact Znt 4 hk P R y lmu xmu D n x N S W s O A B K
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hb0 high cost
  norm_num[ubJ] at lev
  subst H
  obtain ⟨re,un,um,j,uv,o,uk,ur,ue,x,ya,ay,cm,rb⟩:=h.basics
  have A:=high.eq
  have C:=h.q.hc
  have E:=h.q.he.1
  have I:=h.q.hX
  have K:=h.cz
  have N:=h.q.hv.1
  have O:=h.q.hL
  have Q:=h.bi
  have R:=h.q.hi
  have U:=h.pay.pole.1
  have f:=h.so
  have m:=h.b0
  have n:=h.q.ha
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have hg:=high.hi
  have W:=high.src
  have hw:r+1<=w:=high.hw
  obtain ⟨l,la,lb⟩:=h.peak high
  obtain ⟨rest,hb2,hb3,one,se⟩:=cost
  obtain F|⟨F,s⟩|⟨F,s⟩|⟨F,s⟩:=h.bucket hg
  specialize one F;simp only[Main,Mode53.spec,ubL,ubM] at one;obtain ⟨B,D,J,YB⟩|⟨B,D,J⟩|⟨B,D,J⟩|⟨B,D⟩|⟨B,D,J,YB⟩|⟨B,D,J⟩|⟨B,D,J,_⟩|⟨B,D⟩:=one;exact Zaa 10 N n B A f h.q.hv.2 hw m hg;exact Zaa 17 N n B A f h.q.hv.2 hw m hg;exact Znu 24 f o B j x la A hw W J I D C m hg N K;obtain M|M:=ubS h.q.hp (by decide) (230);exact ZoW 0 o la j f B W A M D I O C x N n hg K;obtain P|P:=ubS (show (a-a%2)%2=0 by omega) (by decide) (0);exact ZoW 1 o j D I O B C A P Q ay W M E R F K
  exact ZoW 13 Q o j f W D I B A M O C P ya hg E K;exact Znu 25 f o B A la x j YB Q W N D J C hg E K;obtain M|M:=ubS h.q.hp (by decide) (179);obtain P|P:=step53 i (0);obtain S|S:=step53 e (0);exact Zan 5 N f B m A n P hg M S;exact Znu 19 B la o x A J D O C m j un M hg P S K;obtain S|S:=ubS h.q.hp (by decide) (178);exact Zah 25 h.q.he.2 B f m A S h.q.hv.2 n N hg;exact Znu 26 o B j f A J D O C ay Q F S W N P K;obtain P|P:=ubS (show (a-a%2)%2=0 by omega) (by decide) (0)
  exact ZoW 2 o j J D O B C A P Q ay W M E R F K;obtain S|S:=step53 k (333);exact ZoW 14 um B j A f M W J O D C ay m F S N K;obtain d|d:=ubS h.q.hp (by decide) (180);exact Znu 27 o A P j J D O B M W E C F Q S R K;exact ZoW 15 um j A B J O D C ay S d W E F Q m K;obtain ⟨M,V⟩|⟨M,V,g,YA⟩|⟨M,V,g,YA⟩|⟨M,V,g,YA,YD⟩|⟨M,V,g,YA,YD⟩:=h.ubv high;exact ZoW 8 J I D B o A l x ay C W E F M Q R K;obtain P|P:=ubS h.q.hp (by decide) (170);exact Znu 23 l M j B Q high.w2 P W F J I D C x n N K
  obtain S|S:=step53 p (1679);exact Znt 14 M V YA j B A P W J I D S C ay Q R F K;obtain d|d:=ubS (show (a-a%2)%2=0 by omega) (by decide) (0);exact Znu 21 A M j x B V J I D P W E C Q F R K;exact Znu 22 A M g j B V W J I D C d ya F Q R K;obtain P|⟨P,YC,YH,YG,YF,YE⟩:=h.vCases;exact ZoW 18 M j J I D C B x A l n Q V R F P K;exact Zag 9 h.q.he.2 g high.w2 R YC P;exact ZoW 6 R M V j B A l Q W J I D C ay F E K;obtain P|P:=ubS h.q.hp (by decide) (171);exact ZoW 19 M V j B Q A l P W F J I D C ay N K
  exact ZoW 17 M j J I D B A high.w5 C ay Q P W E F R K;obtain ⟨M,V⟩|M:=se F B;simp only at V;exact ZoW 9 V I O B x A l o j C W E U F Q m K;exact ZoW 7 D I O M x A l o j C W E U F Q m K
  have y:=rest (by omega);simp only[Mode53.spec,ubL,ubM] at y;exact ZoW 10 y O I f A l x o W Q m un s F U E K
  have y:=rest (by omega);simp only[Mode53.spec,ubL,ubM] at y;exact ZoW 11 y O I f A l x o W Q m un cm F U E K
  have y:=rest (by omega);simp only[Mode53.spec,ubL,ubM] at y;exact ZoW 16 high.w2 f A l x o Q W y I O un F s U E K
end ube.ubf
end
namespace uga.Frame
open FQ RationalRows ube.ubf
theorem qDQ (z:wb9) (pay:∀ (d:Line53),ub6 .f 512 d -> 0<=T0 512 z d):qJu z:=by
 have h:=pay ⟨24499275,500,-70930331,16807435,18657855,-35465150,-7691387,8166260,6762904,98151222,0,-2683055,-12425998,4000000002,1022155,573268,220589⟩ ⟨by decide,by decide,by decide,zYT⟩
 dsimp only [qJu,holds,coords,qIj,qval,coord]
 norm_num [Line53.total,Line53.offset] at h
 linear_combination (2:ℚ)/1*h
end uga.Frame
section
namespace ube.ubf
theorem qsO:Rules53 .a 128 ⟨25921629,25921629,-32346170,7054790,19146147,-26200797,2528728,0,16884205,-46245,651565,4082577,-18207565,5628187,1034397,0,938030⟩:=by
 constructor
 ·intro k r e w a H c b v i p T u z L xT yT h lev hb0 hz cost
  norm_num[ubJ] at lev
  subst H
  obtain ⟨re,un,um,m,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have A:=h.q.hc
  have B:=h.q.hL
  have E:=h.cz
  have F:=h.q.he.1
  have G:=h.q.hi
  have I:=h.q.hr
  have N:=h.pay.pos
  have O:=h.pay.pole.1
  have P:=h.q.hv.1
  have Q:=h.limit
  have R:=h.q.hv.2
  have V:=h.q.he.2
  have YJ:=h.so
  have YK:=h.b0
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨l,f,S,kz,YG,az,ar⟩:=h.noG hz
  simp only[Mode53.zero,Zero,Mode53.spec] at cost
  obtain ⟨C,D,n,x⟩|⟨C,D,n,x,YD⟩|⟨C,D⟩|⟨C,D,n⟩|⟨C,D⟩|⟨C,D,n⟩|⟨C,D,n⟩|⟨C,D⟩:=cost
  obtain U|⟨U,s,g,YB,Yj,Yf⟩:=h.vCases;obtain M|⟨M,d⟩:=h.cash67;obtain ⟨K,j⟩|⟨K,j⟩|⟨K,j,YC,YE⟩|⟨K,j,YC,YE⟩|⟨K,j,YC,YE⟩|⟨K,j,YC,YE⟩|⟨K,j,YC,YE⟩:=h.ucJ;exact yk 8 M K;obtain J|J:=ubS (show (a-a%2)%2=0 by omega) (by decide) (0);exact Zoi 20 I C S ue re N D x m E un A U;exact Zby 27 Q J ya C S ue re N D x m E un A U;exact Zfw 17 YC j C S N D x E m M A V G U;exact Zfw 17 YC j C S N D x E m M A V G U;exact Zfw 17 YC j C S N D x E m M A V G U;exact Zfw 18 YC YE j C S D x G E m M V U A
  exact Zfw 20 YC YE j C S D x l U V E m M A;exact Zoi 19 I C S ue f re N D x M E A U;obtain M|⟨M,d⟩:=h.neg hz;exact Zoi 24 N D x O M E f l kz un A G U;exact Zoi 22 F C f N D x O E M A G un U;obtain ⟨U,s⟩|⟨U,s⟩|⟨U,s,g,YB⟩|⟨U,s,g,YB⟩|⟨U,s,g,YB⟩|⟨U,s,g,YB⟩|⟨U,s,g,YB⟩:=h.ucJ;exact Zoi 18 YK YJ C S f ue N D YD U x G un A;obtain M|⟨M,d,YF,o,YW,YV⟩:=h.vCases;exact Zoi 21 I C S ue re N D YD m un x A M;exact Zjs 16 s C N D YD O f F x d A G M un;exact Zfw 9 C s g S f l N D YD x m U A G
  exact Zfw 9 C s g S f l N D YD x m U A G;exact Zfw 9 C s g S f l N D YD x m U A G;exact Zfw 19 g YB s C S D YD l V x m U G A;exact Zfw 21 g YB s C S D YD l G V x m U A;obtain U|⟨U,s⟩|U:=h.noGPay;exact Zae 8 F C U az YJ hz.hw YK R P;obtain M|⟨M,d⟩:=h.cash67;exact yk 6 U M;exact Zfw 15 s d B D av ur C S G I E A F P;obtain ⟨M,d⟩|⟨M,d⟩|⟨M,d,YF,o⟩|⟨M,d,YF,o⟩|⟨M,d,YF,o⟩|⟨M,d,YF,o⟩|⟨M,d,YF,o⟩:=h.ucJ;exact Zfw 16 d U B D av f C S F I E R A P;exact Zfw 14 C U d B Q l f V D m P E A un
  obtain K|K|K|K|⟨K,j⟩|K|K|K:=h.ucM;exact yk 8 M K;exact gk 0 d K;exact Zjs 14 o C S re B D G K E m M P I A;exact ZeD 2 K B D Q C S l E m M F P I A;exact ZeD 1 K j Q C hz.hw f P I B D E m A un;exact Zfw 25 K B C YF S R f D F E m M I A;exact ZeD 18 K Q C S R f P B D m M I E A;exact ZeD 26 K Q C S R f P B D m M E A I;obtain K|⟨K,j,YC,YE,YQ,YO⟩:=h.vCases;obtain J|J|J|⟨J,YA⟩|J|J|J:=h.zero67;exact yk 8 M J;exact gk 0 d J;obtain W|W|W|W|⟨W,YI⟩|W|W|W:=h.ucM;exact yk 8 M W;exact gk 0 d W
  exact ZeD 11 J B D C S G W E m M F P I A;exact ZeD 3 W B D Q C S R E m M F P I A;exact ZeD 0 W YI Q C S B D E re I m M A K;exact Zjs 15 o W YF C S B D re E I m M K A;exact ZeD 16 W B D Q C S l re E m M K A I;exact ZeD 25 W Q C S l re B D K E m M A I;exact ZeD 8 YA B D Q C S l re E m M K I A;exact Zby 26 o J C S B yn ya D E re I m M K A;exact ZeD 19 J B D Q C S l re E m M K A I;exact Zjs 1 J Q C S l re B D K E m M A I;obtain J|J|J|⟨J,YA⟩|J|J|J:=h.zero67;exact yk 8 M J;exact gk 0 d J
  exact ZeD 15 J o C B D E O G j A f F K un;exact ZeD 9 YA o C B D E O G j A f F K un;exact ZeD 6 J o C B D E O G j A f F K un;exact ZeD 22 J o C B D E O G j A f F K un;exact Zjs 0 J o C D B E O f F G j A un K;obtain K|K|K|⟨K,j⟩|K|K|K:=h.zero67;exact yk 8 M K;exact gk 0 d K;exact Zjs 10 o K B D C S R E m M F P I A;exact ZeD 10 K j o C S B m f un D E P I A;obtain J|⟨J,YA,YM,YL,YN,YP⟩:=h.vCases;exact ZeD 4 K B D C YF S R J F E m M I A;exact Zjs 9 o B D O C YF f F E G YA A J un
  exact ZeD 20 K o B D C S R f P E m M I A;exact Zjs 11 o K B D C S R f P E m M I A;obtain K|K|K|⟨K,j⟩|K|K|K:=h.zero67;exact yk 8 M K;exact gk 0 d K;obtain J|J|J|J|⟨J,YA⟩|J|J|J:=h.ucM;exact yk 8 M J;exact gk 0 d J;exact ZeD 11 K B D C S G J E m M F P I A;exact ZeD 3 J B D Q C S R E m M F P I A;exact Zfw 27 YA B Q C S l f F D m M E I A;exact Zjs 6 o J B C S l D f F E m M A I;obtain W|⟨W,YI,YU,YT,YS,YR⟩:=h.vCases;exact ZeD 17 J B D Q C S R re I E m M W A;exact ZeD 13 K o C B D O E A G YI f F W un
  exact ZeD 24 J B Q D C S l f F m M E A I;obtain J|⟨J,YA,YM,YL,YN,YP⟩:=h.vCases;obtain W|W|W|W|⟨W,YI⟩|W|W|W:=h.ucM;exact yk 8 M W;exact gk 0 d W;exact ZeD 7 j B D C S ue re W E m M I J A;exact Zfw 22 S W Q C re hz.hw B D R E m M A J;exact Zfw 26 YI B D Q C S l re E m M J I A;exact Zjs 5 o W C S l R B D E J m M A I;exact ZeD 16 W B D Q C S l re E m M J A I;exact ZeD 25 W Q C S l re B D J E m M A I;exact Zjs 8 o j C B D E O G YA A f F J un;exact Zjs 7 o K B C S R D f F E m M A I
  exact ZeD 23 K Q C S R f P B D m M I E A;exact Zjs 2 K Q C S R f P B D m M E A I;obtain K|⟨K,j,YC,YE,YQ,YO⟩:=h.vCases;obtain J|J|J|⟨J,YA⟩|J|J|J:=h.zero67;exact yk 8 M J;exact gk 0 d J;exact ZeD 12 J B D Q C S R E m M F P I A;exact ZeD 8 YA B D Q C S l re E m M K I A;exact Zjs 12 o J C S l B D R K E m M I A;exact ZeD 19 J B D Q C S l re E m M K A I;exact Zjs 1 J Q C S l re B D K E m M A I;obtain J|J|J|⟨J,YA⟩|J|J|J:=h.zero67;exact yk 8 M J;exact gk 0 d J;exact ZeD 14 J o C B D O E A G j f F un K
  exact Zjs 13 o YA C B D O E A G j f F un K;exact ZeD 5 J o C B D O E A G j f F un K;exact ZeD 21 J o C B D E O G A f F j un K;exact ZeD 27 J o C B D O E A G j f F un K;exact Zjs 3 rb h.pay.floor az B n C S f F um D A R P;exact Zjs 4 rb h.pay.floor az B D C S f F um E A R P;obtain ⟨U,s⟩|⟨U,s⟩|⟨U,s,g,YB⟩|⟨U,s,g,YB⟩|⟨U,s,g,YB⟩|⟨U,s,g,YB⟩|⟨U,s,g,YB⟩:=h.ucJ;obtain M|⟨M,d⟩:=h.neg hz;obtain K|⟨K,j,YC⟩:=h.fix;exact yk 6 U K;obtain J|⟨J,YA,YM,YL,YN⟩:=h.uCases;obtain W|W:=ubS h.q.hp (by decide) (15)
  exact Zad 7 P C YG l W;exact Zoi 11 C YJ N B n YK W V U E A G J j;obtain W|⟨W,YI⟩:=h.cash67;exact yk 6 YA W;exact Zfw 24 B n YI U YM C uk G E M A V j J;obtain K|⟨K,j⟩:=h.cash67;exact yk 6 U K;exact Zfw 23 B n j av uv l d U E C A YG G M;obtain M|⟨M,d⟩:=h.neg hz;obtain K|K:=ubS h.q.hp (by decide) (15);exact Zad 7 P C YG l K;obtain J|⟨J,YA,YM,YL,YN,YP⟩:=h.vCases;obtain W|W:=ubS (show (a-a%2)%2=0 by omega) (by decide) (0);obtain YH|YH:=step53 e (0);exact Zoi 14 B N n M h.q.hK E m U K YH A G J
  exact Zby 25 C s B N n E W ay m U A l K G YH;obtain YH|YH:=step53 k (0);exact Zoi 16 B N n K C YJ YK E m U G J YH A;exact Zoi 15 B N n E C m U A V G M J YH;exact gk 25 s YL YA M;obtain K|⟨K,j,YC,YE,YQ,YO⟩:=h.vCases;obtain J|J:=ubS h.q.hp (by decide) (15);exact Zad 7 P C YG l J;exact Zoi 17 YG C J B N n E m U M A G K;obtain J|J:=ubS h.q.hp (by decide) (16);exact Zad 1 G C d l J K;exact Zoi 23 F C J B N n O E M A R YO G;exact Zfw 10 C h.pay.floor g s YJ B n YK E m U l V G A
  exact Zfw 13 C YB g s YJ B n l V YK E m U A G;exact Zfw 10 C h.pay.floor g s YJ B n YK E m U l V G A;exact Zfw 11 C YB g s YJ B n YK l V E m U A G;exact Zfw 12 C YB g s YJ B n YK E m U A l V G;obtain U|U:=ubS h.q.hp (by decide) (15);exact Zad 7 P C YG l U;exact Zoi 13 B N n m YG U l kz uv R D A G;exact Zoi 12 B N D m C YG uk uv l V E A G
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hb0 J S hw hf hp cost
  norm_num[ubJ] at lev
  subst H
  obtain ⟨o,O,m,R,Q,P,f,j,n,V,W,x,K,s⟩:=h.basics
  have A:=h.pay.pole.1
  have C:=h.q.he.2
  have D:=h.pay.pos
  have M:=h.q.hL
  have N:=h.cz
  have U:=h.q.hi
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ef,gr,her,lf⟩:=h.outside J hw hf
  simp only[Mode53.far,Mode53.spec] at cost
  obtain ⟨E,B⟩|⟨E,B,I⟩|⟨E,B,I⟩|⟨E,B⟩:=ucN cost hp
  obtain F|F:=hf;exact Zjl 19 h.pay.floor D P f F S Q R M B A N K C J;exact Ztn 0 E h.so F D M P O B h.b0 N A V W U C K J;obtain F|F:=hf;exact ZsU 25 E h.so D M I h.b0 F S A Q O N K C J;exact Ztn 1 B h.so F D M P O I h.b0 N A V W U C K J;obtain F|F:=hf;exact ZsU 19 E h.so D B I h.b0 F S A Q O N K C J;exact Zjl 14 E h.so P F D B I R her h.b0 N U K C O J;exact Zfy 0 M h.pay.floor P B K gr R E hw her C N Q h.q.hv.2 U
 ·intro k r e w a H G c b v i p T u z L xT yT h lev x ie hk hs hv hL hX cost
  norm_num[ubJ] at lev
  subst H
  obtain ⟨re,un,um,s,n,av,uk,ur,o,yn,l,ay,m,rb⟩:=h.basics
  have A:=h.pay.pos
  have B:=h.q.he.2
  have C:=h.pay.pole.1
  have D:=h.q.hi
  have F:=h.cz
  have I:=h.q.hc
  have P:=h.so
  have Q:=h.b0
  have S:=h.q.hv.2
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have rv:2*v<=r:=by have :=h.q.hv;have :=h.q.hr;by_cases t:v=1<;>[have :=hv t;skip]<;>omega
  obtain ⟨M,nu,lmu,xmu,nuq,rest,eqn⟩:=cost
  obtain E|E:=h.step x
  specialize eqn E;simp only[Mode53.spec,ubL,ubM] at eqn;obtain ⟨K,W⟩|⟨K,W,U,j⟩|⟨K,W,U,j⟩|⟨K,W,U⟩:=eqn;obtain J|J:=nu;exact ZsV 23 P hk J A av un hL W Q F C yn l K D x I B;exact Zjl 20 P hk A hL W Q n S J D C F I K B x;obtain J|J:=nu;exact ZsV 24 P hk J A av un W j Q F C yn l K D x I B;exact Zjl 21 P hk A W j Q n S J D C F I K B x;obtain J|J:=nu;exact ZsV 25 P hk J A av un W j Q F C yn l K D x I B;exact Zjl 22 P hk A W j Q n S J D C F I K B x;obtain J|J:=nu
  exact ZsT 17 hk lmu J P A s av o U Q F rv re E I B D;obtain V|⟨V,YF⟩:=uca nuq;exact Zjl 23 P hk A K U Q n S J D C F I V E B;obtain N|⟨N,YE,YD,YC,YB,YA⟩:=h.vCases;obtain O|O:=step53 k (0);obtain R|⟨R,g⟩:=h.cash67;obtain d|d:=step53 i (0);exact ZsU 26 A K U C o hk P Q F un N O d I E;exact ZsU 23 P hk A K U Q re B F s R I E S d;exact ZsU 24 P hk uk o A K U Q re B R F I E N;obtain R|R:=ubS (show (a-a%2)%2=0 by omega) (by decide) (1);exact ZsU 21 hk o A K U C B D F O I E N
  exact ZsT 27 A K U s hk o h.limit R l D F O B I E N;obtain O|O:=ubS h.q.hp (by decide) (0);exact gk 12 B O rv N;exact ZsU 22 P hk A K U Q O B C F I E YA S D
  have y:=rest (by omega);simp only[Mode53.spec,ubL,ubM] at y;obtain K|K:=nu;exact ZsV 26 A lmu y P K hs av yn l Q C o D F un m E B;obtain J|⟨J,f⟩:=uca nuq;exact Zjl 24 P hk A lmu y Q n S K D C F J m E B;obtain V|V:=ubS h.q.hp (by decide) (0);obtain N|⟨N,YE,YD,YC,YB,YA⟩:=h.vCases;obtain O|O:=step53 k (0);obtain R|⟨R,g⟩:=h.cash67;exact Zjl 26 P h.q.hs hk re Q A y J f F s R m E N O;exact Zjl 25 P hk uk o A y J Q re f B R F m E N;obtain R|⟨R,g⟩:=h.cash67
  exact Zfy 2 A y J f hk re B F O s R m E D N;exact ZsV 22 y J g f R yn l F o hk V B m E N D O;exact gk 12 B V rv N;obtain N|N:=step53 k (2);exact Zjl 27 ie s n hs hk V A y J f F D m E N;obtain O|O:=step53 k (3);exact Zfy 3 A y J f s hk V B F N m E D n un;exact ZsT 19 h.pay.floor hk av y J f C F n ie m E O V B D
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hb0 high cost
  norm_num[ubJ] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have A:=h.q.he.2
  have B:=high.eq
  have D:=h.q.hc
  have I:=h.q.hv.2
  have J:=h.pay.pole.1
  have K:=h.q.hv.1
  have M:=h.cz
  have O:=h.pay.pos
  have R:=high.w2
  have U:=h.q.hi
  have V:=h.q.hL
  have s:=h.b0
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have hg:=high.hi
  have ie:=high.src
  have hw:r+1<=w:=high.hw
  obtain ⟨x,la,lb⟩:=h.peak high
  obtain ⟨rest,hb2,hb3,one,se⟩:=cost
  obtain F|⟨F,l⟩|⟨F,l⟩|⟨F,l⟩:=h.bucket hg
  specialize one F;simp only[Main,Mode53.spec,ubL,ubM] at one;obtain ⟨C,E,Q,g⟩|⟨C,E,Q⟩|⟨C,E,Q⟩|⟨C,E⟩|⟨C,E,Q,g⟩|⟨C,E,Q⟩|⟨C,E,Q,_⟩|⟨C,E⟩:=one;exact Zaa 8 K h.q.ha C B h.so I hw s hg;exact Zaa 15 K h.q.ha C B h.so I hw s hg;exact ZsT 22 hw la C B O av yn ya K E Q J M hg D A s;exact ZsT 23 yn C ya la B av O V U un E M J s hg D A;obtain W|⟨W,d⟩:=h.cash67;obtain N|N:=ubS h.q.hp (by decide) (51);exact ZsT 25 yn C ya la B av O U E g M ut s un hg D A;exact ZsU 20 C h.so O E g s N A ut M D U uv un F
  exact ZsT 24 yn C ya la B av O U un E g M W s hg D A;exact ZsT 26 yn C ya la B av O V U un Q M J s hg D A;obtain W|⟨W,d,YH,YG,YF,YE⟩:=h.vCases;obtain ⟨N,P⟩|⟨N,P,m,j⟩|⟨N,P,m,j⟩|⟨N,P,m,j,YB⟩|⟨N,P,m,j,YB⟩:=h.ubv high;obtain S|⟨S,f⟩:=h.cash67;exact yk 6 N S;exact ZsT 21 P f E Q av C B x yn ya U M A D F W;obtain S|S:=ubS h.q.hp (by decide) (42);obtain n|n:=step53 p (373);exact ZbP 8 A j S C P B n I K F;exact ZsT 20 n E Q C m x hg M ut N D yn ya S A W;exact Zfy 1 P m j C B S E Q U M ut N D W F
  obtain ⟨S,f⟩|S|⟨S,f,YA,o⟩|⟨S,f,YA,o⟩:=h.ueM high;exact yk 8 N S;obtain n|n:=ubS h.q.hp (by decide) (42);exact Zal 13 A x P W n h.q.ha hg;exact ZaC 14 U P m B n F W S;exact Zjl 17 B o C YA E Q M ut N P D f A F W;obtain n|n:=ubS h.q.hp (by decide) (42);exact Zaj 19 A I P x n f hg;exact Zfy 6 o x E Q C high.w5 P M ut N D n A F W;exact Zfy 4 P j C B x E Q M ut N D ie I K F;exact Zfy 4 P j C B x E Q M ut N D ie I K F;obtain ⟨N,P⟩|⟨N,P,m,j⟩|⟨N,P,m,j⟩|⟨N,P,m,j,YB⟩|⟨N,P,m,j,YB⟩:=h.ubv high;exact yk 8 YF N
  exact Zjl 18 B j C R d E Q I J M D YE A F W;exact Zag 9 A m R U d W;exact Zad 0 ie R P d W;exact Zad 0 ie R P d W;obtain ⟨W,d⟩|W:=se F C;simp only at d;obtain N|⟨N,P,m,j,YB,YD⟩:=h.vCases;obtain ⟨S,f⟩|⟨S,f,YA,o⟩|⟨S,f,YA,o⟩|⟨S,f,YA,o,YC⟩|⟨S,f,YA,o,YC⟩:=h.ubv high;exact Zfy 7 R f h.pay.floor av C B x V E M I K D A F;exact ZsT 18 B o C R yn ya V E I M ut S D A K F;exact Ztn 2 o V E C B x yn ya f M ut S D A F N;exact Zfy 5 f o C B x V E M ut S D ie I K F;exact Zfy 5 f o C B x V E M ut S D ie I K F
  exact Zjl 16 B h.pay.floor C R V E J P I M D F YD A N;exact Zjl 15 B h.pay.floor ut av x W R V E I M D F A K
  have y:=rest (by omega);simp only[Mode53.spec,ubL,ubM] at y;exact Zfy 8 R la B x av O V y un M J U s A l F
  have y:=rest (by omega);simp only[Mode53.spec,ubL,ubM] at y;exact Zfy 9 R la B x av O V y un M J U s A cm F
  have y:=rest (by omega);simp only[Mode53.spec,ubL,ubM] at y;exact Zfy 10 R la B x av O V y un F M J U s A l
end ube.ubf
end
namespace uga.Frame
open FQ RationalRows ube.ubf
theorem xN5 (z:wb9) (pay:∀ (d:Line53),ub6 .a 128 d -> 0<=T0 128 z d):xHm z:=by
 have h:=pay ⟨25921629,25921629,-32346170,7054790,19146147,-26200797,2528728,0,16884205,-46245,651565,4082577,-18207565,5628187,1034397,0,938030⟩ ⟨by decide,by decide,by decide,qsO⟩
 dsimp only [xHm,holds,coords,xEY,qval,coord]
 norm_num [Line53.total,Line53.offset] at h
 linear_combination (2:ℚ)/2*h
end uga.Frame
section
namespace ube.ubf
theorem ql4:JRulesB72 .d .psi 2048 ⟨17718089,16899910,-23415220,5842051,12237413,-18079324,-3230235,0,1910591,18939418,314782,2518250,-7453405,4000000002,710618,138407,181992⟩ 417089 27680:=by
 constructor
 ·intro k r e w a H c b v i p T u z L xT yT yW yJ h lev hb0 hz cost mix jet _ _ _
  norm_num[ubJ] at lev
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have A:=le_max_right (T-2) 0
  have B:=h.q.hc
  have E:=h.q.hv.1
  have F:=h.q.hL
  have G:=h.cz
  have I:=h.q.hX
  have J:=h.q.he.1
  have K:=h.bi
  have M:=h.pay.pos
  have N:=h.q.hi
  have S:=h.pay.pole.1
  have n:=h.limit
  have o:=h.q.hv.2
  have s:=h.q.he.2
  have YA:=h.q.hr
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ez,m,Q,kz,YH,az,ar⟩:=h.noG hz
  simp only[Zero,ubq,psiSpec] at mix
  change Zero45 _ _ _ _ _ at cost
  simp only[Zero,urn,dSpec] at jet
  obtain ⟨C,D,f,W⟩|⟨C,D⟩|⟨C,D⟩|⟨C,D⟩|⟨C,D⟩:=cost
  ·have V:0<=yJ:=by clear*-lev jet C h;have:=h.cz;omega
   obtain ⟨YC,O,YE,l⟩|⟨YC,O,YE,l,YN⟩:=uqn (mix) C (by omega)
   ·obtain R|⟨R,YM⟩:=h.cash67
    ·obtain P|⟨P,g⟩:=h.neg hz
     ·obtain j|⟨j,YG,YL,YK,YJ,YI⟩:=h.vCases
      ·obtain ⟨U,x⟩|⟨U,x⟩|⟨U,x,YB,YF⟩|⟨U,x,YB,YF⟩|⟨U,x,YB,YF⟩|⟨U,x,YB,YF⟩|⟨U,x,YB,YF⟩:=h.ucJ
       ·exact yk 8 R U
       ·exact Zqp 8 YA K C Q ue re V f W M l D B ut un A j G
       ·exact Zpy 27 C x YB Q V f W M l K D B ut R ez E A N G
       ·exact Zmf 0 C x YB Q V f W M l K D B ut R A N j s G
       ·exact Zmf 0 C x YB Q V f W M l K D B ut R A N j s G
       ·exact Zmf 2 YB YF x C Q V f W l K D B ez ut R s E A G
       ·exact Zmf 1 h.so YB YF x C Q K ez V f W l D B ut R A E G
      ·exact Zqp 11 V f W M l K D B S Q A m ez kz N un j G
     ·exact Zqp 9 J C m V f W M l K D B ut A E P N un G
    ·obtain P|P:=ubS h.modT (by omega) (0)
     ·exact Zqp 10 V f W M l K D B C A uk N m uv s P R G
     ·exact Zqp 12 kz C Q m ue V f W M l K D B N P A un G
   ·exact Zmf 3 kz C Q m ue V f W M YN K D B N S un A l lev
  ·have V:-(2*H)<=yJ:=by clear*-lev jet C h;have:=h.cz;omega
   obtain ⟨YC,O⟩|⟨YC,O,YE⟩:=uhz (mix) C (by omega)
   ·obtain R|⟨R,YM⟩|R:=h.noGPay
    ·exact Zan 27 lev J R az C h.so hz.hw h.b0 o E
    ·obtain P|⟨P,g⟩:=h.cash67
     ·exact yk 6 R P
     ·exact ZtX 6 V I g C Q ur av D O F K N R B yn ya lev A J E G
    ·obtain ⟨P,g⟩|⟨P,g⟩|⟨P,g,YD,d⟩|⟨P,g,YD,d⟩|⟨P,g,YD,d⟩|⟨P,g,YD,d⟩|⟨P,g,YD,d⟩:=h.ucJ
     ·exact ZoT 3 V g R I D O F C lev K B av m Q YA A ez J E G
     ·exact ZoT 0 uv C R g n m ez V I D O F K B ut N lev A un G
     ·obtain j|⟨j,YG,YL,YK,YJ,YI⟩:=h.vCases
      ·exact ZoT 8 V I D d O F C lev K B Q J n ut P o YA A E G
      ·exact ZoT 9 V I D d O F C lev K B S A YD m J N YG un j G
     ·exact ZoT 10 V I D d O F C lev K n Q ez B m s ut A E un G
     ·exact ZoT 12 d K C YD Q ez o V I D O F lev B ut P YA A E G
     ·obtain j|⟨j,YG,YL,YK,YJ,YI⟩:=h.vCases
      ·obtain U|U|U|⟨U,x⟩|U|U|U:=h.zero67
       ·exact yk 8 P U
       ·exact gk 0 g U
       ·exact ZoT 6 V I D U O F C lev K B n ut P Q re ez A J E G
       ·exact ZoT 5 V I D x O F C lev K B n Q ez ut P o A E YA G
       ·exact ZoT 11 d U V I D F O C lev Q J K B ut P o YA A E G
       ·exact ZoT 4 V U I D O F C lev Q ez K n B ut P o E A YA G
       ·exact ZoT 1 U V I D O F C lev Q J n K B ut P o A E YA G
      ·exact ZoT 2 lev R d C V I D O F K B S A m J N YG un j G
     ·obtain j|⟨j,YG,YL,YK,YJ,YI⟩:=h.vCases
      ·exact ZoT 13 re d K C Q n ue ez V I D O F lev B ut un A j G
      ·exact ZoT 7 V I D d O F C lev K B YD S A m J N YG un j G
   ·exact ZpA 25 h.pay.floor Q az rb K C hz.hw m ez V I D YE F J B um A O lev
  ·have V:-(2*H)<=yJ:=by clear*-lev jet C h;have:=h.cz;omega
   obtain ⟨YC,O⟩:=ugc (mix) C (by omega)
   exact ZpA 27 h.pay.floor az rb V I D O F C lev K B Q m um A ez J E G
  ·have V:-(2*H)<=yJ:=by clear*-lev jet C h;have:=h.cz;omega
   obtain ⟨YC,O⟩:=ugT (mix) C (by omega)
   exact ZpA 26 h.pay.floor az rb V I D O F K C lev B Q m um A ez J E G
  ·have V:-(2*H)<=yJ:=by clear*-lev jet C h;have:=h.cz;omega
   obtain ⟨YC,O,YE⟩|⟨YC,O,YE⟩|⟨YC,O⟩:=uqo (mix) C (by omega)
   ·obtain R|R:=ubS h.q.hp (by omega) (255)
    ·exact ZaB 6 lev C YH ez R E
    ·exact Zmf 6 V D O M YE F K B C ut uk R YH kz ez s A N G
   ·exact Zmf 5 V I D M YE F h.so ez kz C YH uk ut S B A N O lev
   ·exact Zmf 4 V I D M O F K YC lev B ut uk A YH kz ez s N G
 ·intro k r e w a H G c b v i p T u z L xT yT yW yJ h lev hb0 W V hw hf hp cost mix jet
  norm_num[ubJ] at lev
  obtain ⟨re,un,um,s,j,f,uk,ur,ue,n,o,ay,m,rb⟩:=h.basics
  have A:=le_max_right (T-2) 0
  have B:=h.pay.pole.1
  have E:=h.pay.pos
  have F:=h.q.hX
  have I:=h.q.hL
  have M:=h.q.hv.2
  have O:=h.q.hi
  have Q:=h.cz
  have S:=h.q.hc
  have x:=h.so
  have d:=h.b0
  have g:=h.q.hv.1
  have l:=h.q.he.1
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ef,gr,her,lf⟩:=h.outside W hw hf
  obtain ⟨cost,more⟩:=cost
  simp only[ubq,psiSpec] at mix
  have U:-(2*H)<=yJ:=by norm_num[urn,dSpec] at jet;exact jet
  obtain ⟨C,D⟩|⟨C,D⟩|⟨C,D,R⟩|⟨C,D,R⟩|⟨C,D⟩:=cost
  obtain ⟨N,J⟩|⟨N,J,P⟩:=ulh (ucN mix hp) C (by omega);obtain K|K:=hf;exact ZlV 9 U F D J h.pay.floor E f I h.bi V S K W lev B uk un A M O Q;linarith only[lev,A,S,I,F,l,O,g,d,x,Q,E,B,f,n,o,W,C,D,J,lev,U,K];obtain K|K:=hf;exact Zsm 1 N D x U F E V K M j s P I S d B A W lev Q;linarith only[lev,A,S,I,F,l,O,g,d,x,Q,E,B,f,n,o,W,C,D,P,lev,U,K]
  obtain ⟨N,J,P⟩:=uet (ucN mix hp) C (by omega);obtain K|K:=hf;exact Zsm 0 C x U F E D V K M j s P I S d B A W lev Q;linarith only[lev,A,S,I,F,l,O,g,d,x,Q,E,B,f,n,o,W,C,D,P,lev,U,K];obtain ⟨N,J,P⟩|⟨N,J⟩:=umh (ucN mix hp) C (by omega);exact Zsm 3 ef C R x m s j V gr her U F P lev E J A h.bi d Q;exact ZlV 14 U F R h.pay.floor f J I h.bi m N gr hw her lev B V A j M O Q
  obtain ⟨N,J⟩:=uqh (ucN mix hp) C (by omega);exact ZlV 11 U F R h.pay.floor f J I h.bi m C B gr hw her V lev A j M O Q
  obtain ⟨N,J⟩:=uqi (ucN mix hp) C (by omega);exact ZlV 10 U F D h.pay.floor f J I h.bi m C B gr hw her V A j lev M O Q
 ·intro k r e w a H G c b v i p T u z L xT yT yW yJ h lev U n hk hs hv hL hX cost mix jet logs
  norm_num[ubJ] at lev
  obtain ⟨re,l,um,j,o,m,g,x,ue,W,f,ay,s,rb⟩:=h.basics
  have A:=le_max_right (T-2) 0
  have B:=h.pay.pole.1
  have C:=h.pay.pos
  have F:=h.q.he.1
  have J:=h.q.hi
  have K:=h.q.hc
  have O:=h.cz
  have P:=h.so
  have Q:=h.b0
  have S:=h.q.hv.1
  have d:=h.q.hv.2
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have rv:2*v<=r:=by have :=h.q.hv;have :=h.q.hr;by_cases t:v=1<;>[have :=hv t;skip]<;>omega
  obtain ⟨M,nu,lmu,xmu,nuq,rest,eqn⟩:=cost
  obtain ⟨R,nu2,lmu2,xmu2,nuq2,rest2,eqn2⟩:=mix
  obtain ⟨U67,nu,lmu,xmu,nuq,um67,ur67⟩:=uq7 nu lmu xmu nuq nu2 lmu2 xmu2 nuq2
  obtain ⟨D,nu3,lmu3,xmu3,nuq3,rest3,eqn3⟩:=jet
  obtain I|I:=h.step U
  specialize eqn I;simp only[Mode53.spec,ubL,ubM] at eqn;specialize eqn2 I;simp only[ubq,psiSpec] at eqn2;specialize eqn3 I;simp only[urn,dSpec] at eqn3
  obtain ⟨U75,nu,lmu,xmu,nuq,lo,ud⟩:=uq7 nu lmu xmu nuq nu3 lmu3 xmu3 nuq3;obtain ⟨⟨wx0,wx1⟩,⟨wx2,wx3⟩,N⟩|⟨⟨wx0,wx1,wx2,wx3⟩,⟨wx4,wx5,wx6,wx7⟩,N⟩|⟨⟨wx0,wx1,wx2,wx3⟩,⟨wx4,wx5,wx6,wx7⟩,N⟩|⟨⟨wx0,wx1,wx2⟩,⟨wx3,wx4,wx5⟩,N⟩:=wxF eqn (lo.trans um67) eqn2 (lo.trans ur67) eqn3 ud (by omega);obtain E|E:=nu;linarith only[lev,A,K,F,J,S,Q,P,O,C,B,m,W,f,U,hs,hX,lmu,wx0,wx1,wx3,lev,N,E];exact ZlV 6 N P hs xmu C wx1 n E d o j wx3 hL K Q B wx0 U lev A O;obtain E|E:=nu
  linarith only[lev,A,K,F,J,S,Q,P,O,C,B,m,W,f,U,hs,wx0,wx1,wx2,wx3,wx7,lev,N,E];exact ZlV 1 hk P N wx2 C wx3 n E d o j wx7 wx1 K Q B wx0 U lev A O;obtain E|E:=nu;linarith only[lev,A,K,F,J,S,Q,P,O,C,B,m,W,f,U,hs,lmu,wx0,wx2,wx3,wx7,lev,N,E];exact ZlV 7 N P hs wx2 C wx3 n E d o j wx7 lmu s wx0 U lev Q B A O;obtain E|E:=nu;linarith only[lev,A,K,F,J,h.q.hs,Q,P,O,C,B,m,W,f,hs,rv,lmu,xmu,I,wx2,wx5,lev,N,E];exact Zsm 2 lev N wx1 wx2 wx5 wx0 I C F h.bi hs rv x K g j B A J O
  have y:=rest (by omega);simp only[Mode53.spec,ubL,ubM] at y
  have y2:=rest2 (by omega);simp only[ubq,psiSpec] at y2
  have y71:(-3*H)+3*U67<=yT:=ZtV 1 y um67
  have w71:(-2*H)+2*U67<=yW:=ZtV 2 y2 ur67
  have N:=rest3 (by omega);norm_num[urn,dSpec] at N;obtain V|V:=nu;linarith only[lev,A,F,J,S,Q,P,O,C,B,m,W,f,s,hs,hL,hX,lmu,I,y71,w71,lev,N,V];exact ZlV 8 N P hs xmu y71 w71 lmu j x V rv n C F s I lev J Q A O
 ·intro k r e w a H G c b v i p T u z L xT yT yW yJ h lev hb0 high cost restY mainY jr jm logs ex
  norm_num[ubJ] at lev
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have A:=le_max_right (T-2) 0
  have B:=high.eq
  have D:=h.pay.pole.1
  have E:=h.q.hv.1
  have F:=h.q.hc
  have I:=h.q.he.1
  have J:=h.q.hX
  have N:=h.pay.pos
  have P:=h.cz
  have Q:=h.q.hL
  have R:=h.q.hi
  have U:=high.w2
  have s:=h.bi
  have g:=h.b0
  have YA:=h.so
  have YE:=h.q.he.2
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have hg:=high.hi
  have ie:=high.src
  have hw:r+1<=w:=high.hw
  obtain ⟨lm,la,lb⟩:=h.peak high
  obtain ⟨rest,hb2,hb3,one,se⟩:=cost
  obtain K|⟨K,YF⟩|⟨K,YF⟩|⟨K,YF⟩:=h.bucket hg
  ·specialize one K
   simp only[Main,Mode53.spec,ubL,ubM] at one
   have extra:=mainY K
   simp only[Main,ubq,psiSpec] at extra
   specialize jm K
   simp only[Main,urn,dSpec] at jm
   obtain ⟨C,M,S,YH⟩|⟨C,M,S⟩|⟨C,M,S⟩|⟨C,M⟩|⟨C,M,S,YH⟩|⟨C,M,S⟩|⟨C,M,S,_⟩|⟨C,M⟩:=one
   ·have m:(2*H)<=yJ:=by clear*-lev jm C;omega
    obtain ⟨YD,x,o,YJ⟩:=wcn (extra) C (by omega)
    exact Zan 15 E h.q.ha C B YA h.q.hv.2 hw g hg lev
   ·have m:0<=yJ:=by clear*-lev jm C;omega
    obtain ⟨YD,x,o⟩:=wco (extra) C (by omega)
    exact Zan 16 E h.q.ha C B hg lev YA h.q.hv.2 hw g
   ·have m:-(2*H)<=yJ:=by clear*-lev jm C;omega
    obtain ⟨YD,x,o⟩:=uqj (extra) C (by omega)
    linarith only[lev,A,F,J,E,g,YA,P,N,D,av,yn,ya,hg,ie,hw,B,C,M,S,o,lev,m]
   ·have m:(4*H)<=yJ:=by clear*-lev jm C;omega
    have ineq:=ex rfl rfl K C
    obtain ⟨YD,x⟩:=uqk (extra) C (by omega)
    obtain W|W:=ubS h.q.hp (by omega) (922)
    ·obtain O|⟨O,f⟩:=h.cash67
     ·linarith only[lev,A,F,Q,J,I,R,g,YA,P,N,un,ut,av,yn,ya,hg,B,C,M,lev,m,ineq]
     ·linarith only[lev,A,F,Q,J,I,R,E,g,YA,P,N,av,yn,ya,hg,B,C,M,lev,m,ineq,O]
    ·obtain O|O:=ubS h.q.hp (by omega) (27340)
     ·linarith only[lev,A,F,Q,J,I,R,E,g,YA,P,N,D,av,yn,ya,hg,B,C,M,m,ineq,W]
     ·linarith only[lev,A,F,Q,J,I,R,E,g,YA,P,N,D,av,yn,ya,hg,B,C,M,m,ineq,O]
   ·have m:(2*H)<=yJ:=by clear*-lev jm C;omega
    obtain ⟨YD,x,o,YJ⟩:=uql (extra) C (by omega)
    obtain W|W:=ubS h.q.hp (by omega) (819)
    ·linarith only[lev,A,F,E,g,YA,P,N,D,av,yn,ya,hg,B,la,C,M,S,YH,YJ,lev,m,W]
    ·exact ZlV 0 C m S YH YJ hg B la N av ut D M W F ie I E A g P
   ·have m:0<=yJ:=by clear*-lev jm C;omega
    obtain ⟨YD,x,o⟩:=uqm (extra) C (by omega)
    obtain W|W:=ubS h.q.hp (by omega) (716)
    ·linarith only[lev,A,F,Q,E,g,YA,P,N,D,av,yn,ya,hg,B,la,C,M,S,o,lev,m,W]
    ·linarith only[lev,A,F,Q,I,R,E,g,YA,P,N,D,av,yn,ya,hg,B,C,M,S,o,m,W]
   ·have m:-(2*H)<=yJ:=by clear*-lev jm C;omega
    obtain ⟨YD,x,o,_⟩:=uiO (extra) C (by omega)
    obtain W|⟨W,l,YQ,YP,YO,YN⟩:=h.vCases
    ·obtain ⟨O,f⟩|⟨O,f,YC,d⟩|⟨O,f,YC,d⟩|⟨O,f,YC,d,YG⟩|⟨O,f,YC,d,YG⟩:=h.ubv high
     ·obtain V|⟨V,j⟩:=h.cash67
      ·exact yk 6 O V
      ·linarith only[lev,A,F,J,I,R,s,P,av,yn,ya,B,lm,K,C,M,S,o,lev,m,W,O,j]
     ·linarith only[lev,A,F,J,I,s,P,ut,yn,ya,ie,B,lm,K,C,M,S,o,lev,m,W,O,d]
     ·obtain ⟨V,j⟩|V|⟨V,j,YB,n⟩|⟨V,j,YB,n⟩:=h.ueM high
      ·exact yk 8 O V
      ·exact ZlV 13 m J S d o C B lm K lev s M F h.q.ha ut O f A YE W P
      ·exact ZlV 2 B n C YB m J S o K lev s M F ut O f R A j W P
      ·exact ZlV 12 m J S n o C B lm K lev s M F ut O j f A YE W P
     ·exact ZlV 15 f d C B lm m J S o K lev s M F ut O ie I E A P
     ·exact ZlV 15 f d C B lm m J S o K lev s M F ut O ie I E A P
    ·obtain ⟨O,f⟩|⟨O,f,YC,d⟩|⟨O,f,YC,d⟩|⟨O,f,YC,d,YG⟩|⟨O,f,YC,d,YG⟩:=h.ubv high
     ·exact yk 8 YO O
     ·exact ZlV 4 R d s ie C U B m J S o K lev M F D l A YN W P
     ·exact Zag 9 YE YC U R l W
     ·exact Zad 0 ie U f l W
     ·exact Zad 0 ie U f l W
   ·have m:-(2*H)<=yJ:=by clear*-lev jm C;omega
    obtain ⟨YD,x⟩:=ued (extra) C (by omega)
    obtain ⟨W,l⟩|W:=se K C
    ·simp only at l
     obtain O|⟨O,f,YC,d,YG,YM⟩:=h.vCases
     ·obtain ⟨V,j⟩|⟨V,j,YB,n⟩|⟨V,j,YB,n⟩|⟨V,j,YB,n,YI⟩|⟨V,j,YB,n,YI⟩:=h.ubv high
      ·obtain YK|⟨YK,YL⟩:=h.cash67
       ·exact yk 6 V YK
       ·linarith only[lev,A,F,Q,J,I,R,s,P,av,yn,ya,B,lm,K,C,x,l,lev,m,O,V,YL]
      ·linarith only[lev,A,F,Q,J,I,s,P,ut,yn,ya,ie,B,lm,K,C,x,l,lev,m,O,V,n]
      ·linarith only[lev,A,F,Q,J,YE,s,P,ut,yn,ya,B,lm,K,C,x,l,lev,m,O,V,j,n]
      ·exact ZlV 16 j n C B lm m J l x Q s F ut V K lev ie I E A P
      ·exact ZlV 16 j n C B lm m J l x Q s F ut V K lev ie I E A P
     ·obtain ⟨V,j⟩|⟨V,j,YB,n⟩|⟨V,j,YB,n⟩|⟨V,j,YB,n,YI⟩|⟨V,j,YB,n,YI⟩:=h.ubv high
      ·exact yk 8 YG V
      ·exact ZlV 5 R n s ie C U B m J l x Q K lev F D f A YM O P
      ·exact Zag 9 YE YB U R f O
      ·exact Zad 0 ie U j f O
      ·exact Zad 0 ie U j f O
    ·exact ZlV 3 lm h.pay.floor ut av W B U m J M x Q K lev s F ie h.q.hv.2 A E P
  ·have y:=rest (by omega)
   simp only[Mode53.spec,ubL,ubM] at y
   have y2:=restY (by omega)
   simp only[ubq,psiSpec] at y2
   have m:=jr (by omega)
   norm_num[urn,dSpec] at m
   linarith only[lev,A,Q,J,I,R,E,g,YA,P,N,D,av,yn,ya,B,U,K,YF,y,y2,lev,m]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,ubL,ubM] at y
   have y2:=restY (by omega)
   simp only[ubq,psiSpec] at y2
   have m:=jr (by omega)
   norm_num[urn,dSpec] at m
   linarith only[lev,A,Q,J,I,R,E,g,YA,P,N,D,av,yn,ya,cm,B,U,K,y,y2,lev,m]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,ubL,ubM] at y
   have y2:=restY (by omega)
   simp only[ubq,psiSpec] at y2
   have m:=jr (by omega)
   norm_num[urn,dSpec] at m
   linarith only[lev,A,Q,J,I,R,E,g,YA,P,N,D,av,yn,ya,B,U,K,YF,y,y2,lev,m]
end ube.ubf
end
namespace uga.Frame
open FQ RationalRows ube.ubf
theorem qmO (z:wb9) (J:ℚ) (b:J+4096<=(2*(z.x18-z.x19)+(z.x15-2*z.x19))) (pay:∀ (d:Line53) (C E:ℤ),ule .d .psi 2048 d C E -> 0<=d.total 2048 z.db (2*z.dt+z.du) (z.back+z.boost) z.dt z.x14 ((z.x18-z.x19)/2) z.x10 (z.x17+z.x15-z.x19) (z.x15-2*z.x19) (z.x4+z.x5) z.x5 z.x6 (z.x8-z.x27) z.joint z.cr z.xr z.sr+C*z.mix+E*J):jhI z:=by
 have h:=pay ⟨17718089,16899910,-23415220,5842051,12237413,-18079324,-3230235,0,1910591,18939418,314782,2518250,-7453405,4000000002,710618,138407,181992⟩ (417089) (27680) ⟨by decide,by decide,by decide,ql4⟩
 dsimp only [jhI,holds,coords,qsJ,qval,coord]
 norm_num [Line53.total,Line53.offset] at h
 linear_combination (4:ℚ)/2*h + (110720:ℚ)/2*b
end uga.Frame
section
namespace ube.ubf
theorem zPp:MixRules62 .psi 256 ⟨196070530,119339787,-149565214,37275829,137162663,-5271184,-66991329,-24913938,6802473,77870460,0,67029383,-28765356,17547082,4686080,0,1124275⟩ 0:=by
 constructor
 ·intro k r e w a H c b v i p T u z L xT yT yW h lev hb0 hz cost mix
  norm_num[ubJ] at lev
  subst H
  obtain ⟨re,un,um,U,d,av,o,g,ue,yn,R,ay,cm,rb⟩:=h.basics
  have A:=h.pay.pole.1
  have D:=h.q.he.1
  have E:=h.limit
  have F:=h.q.hv.2
  have G:=h.q.hc
  have I:=h.q.hL
  have K:=h.bi
  have O:=h.q.hr
  have S:=h.cz
  have f:=h.so
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨s,m,N,kz,V,l,ar⟩:=h.noG hz
  simp only[Zero,ubq,psiSpec] at mix
  change Zero45 _ _ _ _ _ at cost
  obtain ⟨B,C,x,Q⟩|⟨B,C⟩|⟨B,C⟩|⟨B,C⟩|⟨B,C⟩:=cost
  obtain ⟨M,J,W,n⟩|⟨M,J,W,n,YB⟩:=uqn (mix) B (by decide);obtain P|P:=ubS h.q.hp (by decide) (3);obtain j|j:=ubS (show (a-a%2)%2=0 by omega) (by decide) (0);exact ZcX 27 h.q.hs f j V N g K Q C G S A D O;exact ZcX 26 D N m f B K E Q G U C A S j R;exact ZcX 16 f B Q d U C G S A K E h.q.hi R P D;exact ZcX 17 f N B E o K U Q G C O A R n D;obtain ⟨M,J⟩|⟨M,J,W⟩:=uhz (mix) B (by decide);obtain P|⟨P,YA⟩|P:=h.noGPay;exact Zae 9 D B P l f hz.hw h.b0 F h.q.hv.1;exact ZcX 24 F m B E N hz.hw K C G I O S R P D
  exact ZcX 21 F B E N hz.hw K C G I U A O S R D;exact ZcX 22 F B E N hz.hw K C G I U A O R J D
  obtain ⟨M,J⟩:=ugc (mix) B (by decide);exact ZcX 23 F B E N hz.hw K C G I U A O S R D
  obtain ⟨M,J⟩:=ugT (mix) B (by decide);exact ZcX 25 F B E N hz.hw K C G I U A O S R D;obtain ⟨M,J,W⟩|⟨M,J,W⟩|⟨M,J⟩:=uqo (mix) B (by decide);exact ZcX 18 f C s E B V o F K U G I A S R;exact ZcX 19 f C s E B V o F K U G I A R J;exact ZcX 20 f C s E M V o F K U G I A S R
 ·intro k r e w a H G c b v i p T u z L xT yT yW h lev hb0 U P hw hf hp cost mix
  norm_num[ubJ] at lev
  subst H
  obtain ⟨d,n,o,O,j,av,s,m,x,f,N,l,Q,g⟩:=h.basics
  have A:=h.pay.pole.1
  have D:=h.limit
  have F:=h.q.hi
  have K:=h.q.hL
  have M:=h.q.he.1
  have R:=h.cz
  have S:=h.bi
  have W:=h.q.he.2
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ef,gr,her,lf⟩:=h.outside U hw hf
  obtain ⟨cost,more⟩:=cost
  simp only[ubq,psiSpec] at mix
  obtain ⟨B,C⟩|⟨B,C⟩|⟨B,C,J⟩|⟨B,C,J⟩|⟨B,C⟩:=cost
  obtain ⟨E,I⟩|⟨E,I,V⟩:=ulh (ucN mix hp) B (by decide);exact ZlA 6 B C h.so K O A Q P R S D F N gr U M;exact ZlA 6 B C h.so K O A Q P R S D F N gr U M
  obtain ⟨E,I,V⟩:=uet (ucN mix hp) B (by decide);exact Zok 16 B h.so C K O A Q P R S D F N gr U M;obtain ⟨E,I,V⟩|⟨E,I⟩:=umh (ucN mix hp) B (by decide);exact Zok 17 E J ef O A Q I R D N gr U P M S F;exact ZlA 8 ef J Q E D gr hw K O A R N P W S F
  obtain ⟨E,I⟩:=uqh (ucN mix hp) B (by decide);exact ZlA 9 ef Q B D gr hw J K O A R N P W S F
  obtain ⟨E,I⟩:=uqi (ucN mix hp) B (by decide);exact ZlA 10 ef Q B D gr hw C K O A R N P W S F
 ·intro k r e w a H G c b v i p T u z L xT yT yW h lev P O hk hs hv hL hX cost mix
  norm_num[ubJ] at lev
  subst H
  obtain ⟨l,j,d,U,x,V,m,o,g,s,N,ay,n,rb⟩:=h.basics
  have A:=h.pay.pole.1
  have B:=h.q.he.1
  have D:=h.q.hv.1
  have F:=h.q.hc
  have I:=h.cz
  have J:=h.bi
  have K:=h.limit
  have S:=h.so
  have W:=h.q.hr
  have f:=h.q.ha
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have rv:2*v<=r:=by have :=h.q.hv;have :=W;by_cases t:v=1<;>[have :=hv t;skip]<;>omega
  obtain ⟨M,nu,lmu,xmu,nuq,rest,eqn⟩:=cost
  obtain ⟨R,nu2,lmu2,xmu2,nuq2,rest2,eqn2⟩:=mix
  obtain ⟨U67,nu,lmu,xmu,nuq,um67,ur67⟩:=uq7 nu lmu xmu nuq nu2 lmu2 xmu2 nuq2
  obtain E|E:=h.step P
  specialize eqn E;simp only[Mode53.spec,ubL,ubM] at eqn;specialize eqn2 E;simp only[ubq,psiSpec] at eqn2;obtain ⟨⟨wx0,wx1⟩,⟨wx2,wx3⟩⟩|⟨⟨wx0,wx1,wx2,wx3⟩,⟨wx4,wx5,wx6,wx7⟩⟩|⟨⟨wx0,wx1,wx2,wx3⟩,⟨wx4,wx5,wx6,wx7⟩⟩|⟨⟨wx0,wx1,wx2⟩,⟨wx3,wx4,wx5⟩⟩:=uz3 eqn eqn2 um67 ur67 (by decide);obtain C|C:=nu;exact Zqf 4 C S hs wx1 hL F V I A wx0 J O B f N D P;exact Zqf 2 wx1 hL F U A S I hs K C J O B D N wx0 P;obtain C|C:=nu;exact Zqf 5 C S hs wx3 wx1 F V I A wx0 J O B f N D P
  exact Zqf 3 wx3 wx1 F U A S I hs K C J O B D N wx0 P;obtain C|C:=nu;exact Zqf 6 C S hs wx3 wx1 F V I A wx0 J O B f N D P;exact Zqf 7 wx3 wx1 F U A S I hs K C J O B D N wx0 P;exact ZlA 7 wx2 F wx0 K hs m J O rv W I A j N E B
  have y:=rest (by omega);simp only[Mode53.spec,ubL,ubM] at y
  have y2:=rest2 (by omega);simp only[ubq,psiSpec] at y2
  have y71:-768+3*U67<=yT:=Zaf 7 y um67
  have w71:-512+2*U67<=yW:=Zaf 9 y2 ur67;obtain Q|Q:=nu;exact Zqf 8 h.q.hs y71 lmu Q S hk f n o J h.q.hi I A N W E B;exact Zqf 1 y71 n lmu Q K hs m J O rv W E I A j N B
 ·intro k r e w a H G c b v i p T u z L xT yT yW h lev hb0 high cost restY mainY _
  norm_num[ubJ] at lev
  subst H
  obtain ⟨re,un,um,s,uv,l,uk,ur,ue,yn,W,ay,cm,rb⟩:=h.basics
  have B:=high.eq
  have C:=h.pay.pole.1
  have D:=h.q.he.1
  have E:=h.q.hc
  have F:=h.q.hv.1
  have M:=h.cz
  have N:=h.q.hL
  have P:=h.bi
  have Q:=high.w2
  have R:=h.q.hi
  have U:=h.so
  have V:=h.q.ha
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have x:=high.hi
  have j:=high.src
  have hw:r+1<=w:=high.hw
  obtain ⟨g,la,lb⟩:=h.peak high
  obtain ⟨rest,hb2,hb3,one,se⟩:=cost
  obtain K|⟨K,o⟩|⟨K,o⟩|⟨K,o⟩:=h.bucket x
  specialize one K;simp only[Main,Mode53.spec,ubL,ubM] at one
  have extra:=mainY K;simp only[Main,ubq,psiSpec] at extra;obtain ⟨A,I,J,YB⟩|⟨A,I,J⟩|⟨A,I,J⟩|⟨A,I⟩|⟨A,I,J,YB⟩|⟨A,I,J⟩|⟨A,I,J,_⟩|⟨A,I⟩:=one
  obtain ⟨n,m,d,YH⟩:=wcn (extra) A (by decide);exact Zaa 9 F V A B U h.q.hv.2 hw h.b0 x
  obtain ⟨n,m,d⟩:=wco (extra) A (by decide);exact Zaa 16 F V A B U h.q.hv.2 hw h.b0 x
  obtain ⟨n,m,d⟩:=uqj (extra) A (by decide);exact ZlA 0 hw j U A B J I E l h.b0 M C W V x F
  obtain ⟨n,m⟩:=uqk (extra) A (by decide);obtain O|O:=ubS h.q.hp (by decide) (115);exact ZlA 1 la U j A O B I N E l M C W V F x;exact Zok 18 A U B I N E s C M x P R F W O D
  obtain ⟨n,m,d,YH⟩:=uql (extra) A (by decide);exact Zok 19 A U B YB I E P h.b0 l M C V W D F x
  obtain ⟨n,m,d⟩:=uqm (extra) A (by decide);obtain O|O:=ubS h.q.hp (by decide) (89);exact ZlA 2 la U j A O B J N E l M C W V F x;obtain ⟨f,YC⟩|f|⟨f,YC,YE,YF⟩|⟨f,YC,YE,YF⟩:=h.ueM high;exact Zok 21 A l U B J E N P R M W f F x O D;exact ZlA 5 J E N s C A M W B f j O D K P h.b0;exact Zok 20 A U B J E N P h.b0 s un M W YC D F x;exact Zok 22 B YE A U J E N s un M W P h.b0 h.q.he.2 F x
  obtain ⟨n,m,d,_⟩:=uiO (extra) A (by decide);obtain ⟨O,S⟩|⟨O,S,YA,YD⟩|⟨O,S,YA,YD⟩|⟨O,S,YA,YD,YG⟩|⟨O,S,YA,YD,YG⟩:=h.ubv high;exact ZlA 4 D Q l A B g j J I E M O W P K R;obtain f|f:=ubS h.q.hp (by decide) (85);exact Zok 24 g S A P Q j f K J E I s un M W F;exact Zok 23 B YA A S f j J E I s un M W P K R;exact Zok 27 j high.w5 g A Q S J I E M s un W P R K;exact ZlA 3 D S A B g j J I E M s un W P K R;exact ZlA 3 D S A B g j J I E M s un W P K R
  obtain ⟨n,m⟩:=ued (extra) A (by decide);obtain ⟨O,S⟩|O:=se K A;simp only at S;exact ZlA 12 Q A B g S N E s C M j D W P R K;exact ZlA 13 Q O B g I N E s C M j D W P R K
  have y:=rest (by omega);simp only[Mode53.spec,ubL,ubM] at y
  have y2:=restY (by omega);simp only[ubq,psiSpec] at y2;exact Zok 25 j l U Q B g P y N V o K M C W D
  have y:=rest (by omega);simp only[Mode53.spec,ubL,ubM] at y
  have y2:=restY (by omega);simp only[ubq,psiSpec] at y2;exact Zok 26 j l U Q B g P y N V cm K M C W D
  have y:=rest (by omega);simp only[Mode53.spec,ubL,ubM] at y
  have y2:=restY (by omega);simp only[ubq,psiSpec] at y2;exact ZlA 11 Q U B g l j P y cm N o M C un W D
end ube.ubf
end
namespace uga.Frame
open FQ RationalRows ube.ubf
theorem xU9 (z:wb9) (pay:∀ (d:Line53) (C:ℤ),udV .psi 256 d C -> 0<=T0 256 z d+C*z.mix):xC8 z:=by
 have h:=pay ⟨196070530,119339787,-149565214,37275829,137162663,-5271184,-66991329,-24913938,6802473,77870460,0,67029383,-28765356,17547082,4686080,0,1124275⟩ (0) ⟨by decide,by decide,by decide,zPp⟩
 dsimp only [xC8,holds,coords,xxw,qval,coord]
 norm_num [Line53.total,Line53.offset] at h
 linear_combination (2:ℚ)/1*h
end uga.Frame
section
namespace ube.ubf
theorem qcT:MixRules62 .aux 2048 ⟨31500640,6250500,-99999980,25461358,24538757,-49999975,-6038829,0,18248028,107999823,0,9249933,-22558233,5935771,1352172,0,267238⟩ 982967:=by
 constructor
 ·intro k r e w a H c b v i p T u z L xT yT yW h lev hb0 hz cost mix
  norm_num[ubJ] at lev
  obtain ⟨re,s,um,m,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have A:=h.q.hc
  have D:=h.q.hv.1
  have E:=h.q.hL
  have F:=h.bi
  have G:=h.cz
  have I:=h.q.hr
  have J:=h.q.hv.2
  have K:=h.pay.pole.1
  have Q:=h.q.he.1
  have o:=h.so
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨j,S,P,kz,l,az,ar⟩:=h.noG hz
  simp only[Zero,ubq,auxSpec] at mix
  change Zero45 _ _ _ _ _ at cost
  obtain ⟨B,C,YE,R⟩|⟨B,C⟩|⟨B,C⟩|⟨B,C⟩|⟨B,C⟩:=cost
  obtain ⟨n,O,d,W⟩|⟨n,O,d,W,YD⟩:=uqn (mix) B (by omega);obtain U|⟨U,YC,YI,YH,YG,YF⟩:=h.vCases;obtain ⟨M,N⟩|⟨M,N⟩|⟨M,N,V,f⟩|⟨M,N,V,f⟩|⟨M,N,V,f⟩|⟨M,N,V,f⟩|⟨M,N,V,f⟩:=h.ucJ;exact Znk 2 o B P F j S R W C G M A D s;obtain YB|YB:=ubS (show (a-a%2)%2=0 by omega) (by omega) (0);obtain g|g:=ubS h.q.hp (by omega) (0);obtain x|x:=step53 i (0);exact Znk 3 I M m B P re R W C G A F x U;obtain YA|YA:=step53 k (-1);exact Znk 6 R W C G o uk j J K A n D I YA;exact Znk 5 R W C G B S I K A F YA j J x
  exact Zfg 13 M N m B R W C F h.q.hi G A g Q YB ay U;obtain g|g:=step53 k (-1);exact Znk 8 M m R W C G o j kz A n D I g;obtain x|x:=step53 i (0);exact Zfg 14 h.limit M YB ya m B P re R W C G A F x U;exact Znk 7 M m R W C G B A I F g j J x;exact ZbL 12 o B M m N V P F j R W C G A U;exact ZbL 12 o B M m N V P F j R W C G A U;exact ZbL 12 o B M m N V P F j R W C G A U;exact ZbL 12 o B M m N V P F j R W C G A U;exact ZbL 12 o B M m N V P F j R W C G A U
  obtain M|M:=ubS (show (a-a%2)%2=0 by omega) (by omega) (0);exact Znk 4 R W C B F S j kz h.q.hi G K A s U;exact Zac 3 ya M YC;exact ZbL 13 o re B P S j F YD W lev R C K A s;obtain ⟨n,O⟩|⟨n,O,d⟩:=uhz (mix) B (by omega);obtain U|⟨U,YC⟩|U:=h.noGPay;exact Zam 11 Q B U az lev o hz.hw h.b0 J D;exact ZbL 20 C O E B lev S P j F J D G I U A;obtain ⟨M,N⟩|⟨M,N⟩|⟨M,N,V,f⟩|⟨M,N,V,f⟩|⟨M,N,V,f⟩|⟨M,N,V,f⟩|⟨M,N,V,f⟩:=h.ucJ;exact ZbL 21 C O E B lev S F P j D G Q I M A
  exact Zfg 12 B N C O E lev F h.limit S j h.q.hi G m A uv s;exact ZbL 15 I B P S C O E lev G m A F J D s;exact ZbL 22 C O E B lev G F P j S Q I m s A;exact ZbL 22 C O E B lev G F P j S Q I m s A;exact ZbL 15 I B P S C O E lev G m A F J D s;exact ZbL 15 I B P S C O E lev G m A F J D s;exact ZbL 19 C d E B O lev S F P j D Q I K A
  obtain ⟨n,O⟩:=ugc (mix) B (by omega);obtain U|⟨U,YC⟩|U:=h.noGPay;exact Zan 26 lev Q U az B o hz.hw h.b0 J D;exact ZbL 16 C O E B lev S P j F J D G I U A;obtain ⟨M,N⟩|⟨M,N⟩|⟨M,N,V,f⟩|⟨M,N,V,f⟩|⟨M,N,V,f⟩|⟨M,N,V,f⟩|⟨M,N,V,f⟩:=h.ucJ;exact ZbL 17 C O E B lev S F P j D G Q I M A;exact Zfg 11 B N C O E F h.limit S j h.q.hi G m lev A uv s;exact ZbL 14 I B P S C O E lev G m A F J D s;exact ZbL 14 I B P S C O E lev G m A F J D s;exact ZbL 18 C O E B lev G F P j S Q I m s A;exact ZbL 14 I B P S C O E lev G m A F J D s
  exact ZbL 14 I B P S C O E lev G m A F J D s
  obtain ⟨n,O⟩:=ugT (mix) B (by omega);exact ZbL 26 hz.hw B F P j S C O E G lev Q K A s;obtain ⟨n,O,d⟩|⟨n,O,d⟩|⟨n,O⟩:=uqo (mix) B (by omega);exact ZbL 25 uk C B F l kz j d E lev m K h.q.he.2 G A;exact ZbL 24 uk C B F l kz j d E m K O lev h.q.he.2 A;exact ZbL 23 uk C n F l kz j O E m K lev h.q.he.2 G A
 ·intro k r e w a H G c b v i p T u z L xT yT yW h lev hb0 S R hw hf hp cost mix
  norm_num[ubJ] at lev
  obtain ⟨re,x,o,V,U,m,d,g,l,W,f,ay,j,rb⟩:=h.basics
  have B:=h.pay.pole.1
  have D:=h.q.hi
  have E:=h.q.hL
  have J:=h.q.he.1
  have M:=h.q.hc
  have O:=h.cz
  have P:=h.bi
  have n:=h.so
  have s:=h.q.hv.2
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ef,gr,her,lf⟩:=h.outside S hw hf
  obtain ⟨cost,more⟩:=cost
  simp only[ubq,auxSpec] at mix
  obtain ⟨A,C⟩|⟨A,C⟩|⟨A,C,Q⟩|⟨A,C,Q⟩|⟨A,C⟩:=cost
  obtain ⟨K,F⟩|⟨K,F,N⟩:=ulh (ucN mix hp) A (by omega);obtain I|I:=hf;exact Znl 15 C F E n O d x I S lev B M R s P D;exact Zkt 9 A C n I F E S lev m P R D O B W f M J;obtain I|I:=hf;exact Znl 18 J o K C n V R E N O M P I D S lev;exact Zkt 10 A C n I N E S lev m P R D O B W f M J
  obtain ⟨K,F,N⟩:=uet (ucN mix hp) A (by omega);obtain I|I:=hf;exact Znl 17 J U A n V R C E N O M P I D S lev;exact Zkt 4 lev A n I C N E S m P R D O B W f M J;obtain ⟨K,F,N⟩|⟨K,F⟩:=umh (ucN mix hp) A (by omega);exact Znl 22 o A Q ef V N gr her lev R J F O M P D;exact Znl 16 U V Q F E O j gr K hw her lev R s P D
  obtain ⟨K,F⟩:=uqh (ucN mix hp) A (by omega);exact Znl 21 Q F E O j gr A hw her U R s B P lev D
  obtain ⟨K,F⟩:=uqi (ucN mix hp) A (by omega);exact Znl 20 C F E O j gr A hw her U R h.q.he.2 B lev P D
 ·intro k r e w a H G c b v i p T u z L xT yT yW h lev P O hk hs hv hL hX cost mix
  norm_num[ubJ] at lev
  obtain ⟨re,g,j,V,d,W,l,n,o,S,U,ay,s,rb⟩:=h.basics
  have A:=h.pay.pole.1
  have B:=h.q.he.1
  have C:=h.q.hc
  have E:=h.q.hi
  have F:=h.so
  have I:=h.cz
  have J:=h.bi
  have m:=h.q.hr
  have x:=h.q.hv.1
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have rv:2*v<=r:=by have :=h.q.hv;have :=m;by_cases t:v=1<;>[have :=hv t;skip]<;>omega
  obtain ⟨M,nu,lmu,xmu,nuq,rest,eqn⟩:=cost
  obtain ⟨R,nu2,lmu2,xmu2,nuq2,rest2,eqn2⟩:=mix
  obtain ⟨U67,nu,lmu,xmu,nuq,um67,ur67⟩:=uq7 nu lmu xmu nuq nu2 lmu2 xmu2 nuq2
  obtain K|K:=h.step P
  specialize eqn K;simp only[Mode53.spec,ubL,ubM] at eqn;specialize eqn2 K;simp only[ubq,auxSpec] at eqn2;obtain ⟨⟨wx0,wx1⟩,⟨wx2,wx3⟩⟩|⟨⟨wx0,wx1,wx2,wx3⟩,⟨wx4,wx5,wx6,wx7⟩⟩|⟨⟨wx0,wx1,wx2,wx3⟩,⟨wx4,wx5,wx6,wx7⟩⟩|⟨⟨wx0,wx1,wx2⟩,⟨wx3,wx4,wx5⟩⟩:=u1e eqn eqn2 um67 ur67 (by omega);obtain D|D:=nu;obtain N|N:=ubS h.q.hp (by omega) (1075);exact Zqq 18 J F hk D N O wx1 lmu wx3 I W wx0 A C x S U P lev;exact Zqq 15 hs W F J O wx1 lmu wx3 D N wx0 P lev I A S U C B
  exact Ziw 7 B d hk F V O wx1 lmu wx3 I D wx0 P lev C J E;obtain D|D:=nu;exact Zqq 16 hs D F wx3 wx7 W J O x wx1 wx0 I P lev A S U C B;exact Ziw 8 B j hk F V O wx3 wx1 wx7 D wx0 P lev I C J E;obtain D|D:=nu;exact Zqq 17 hs D F wx3 wx7 W J O x lmu wx0 I P lev A S U C B;obtain N|N:=ubS h.q.hp (by omega) (511);exact Ziw 5 h.q.hv.2 j hk F V J O D N wx3 lmu wx7 wx0 P lev I C;obtain f|f:=ubS h.q.hp (by omega) (3218);exact Ziw 9 B j hk N F V wx3 lmu wx7 D wx0 P O I C J E
  exact Ziw 10 B j hk f F V wx3 lmu wx7 D wx0 P O I C J E;obtain D|D:=nu;exact Zqq 14 hk lmu D F wx2 wx5 S U K lev O B n m I A C J E;exact Znl 19 lev hk F wx2 wx0 wx5 K o m I A C O B J E
  have y:=rest (by omega);simp only[Mode53.spec,ubL,ubM] at y
  have y2:=rest2 (by omega);simp only[ubq,auxSpec] at y2
  have y71:(-3*H)+3*U67<=yT:=ZtV 1 y um67
  have w71:(-4*H)+2*U67<=yW:=ZtV 0 y2 ur67;obtain Q|Q:=nu;exact Zqq 13 hk y71 lmu w71 Q F n W J O E I A S U B s K lev;exact Ziw 2 hk F y71 lmu w71 Q s K lev o m I A O B J E
 ·intro k r e w a H G c b v i p T u z L xT yT yW h lev hb0 high cost restY mainY _
  norm_num[ubJ] at lev
  obtain ⟨re,un,um,ut,uv,o,uk,ur,ue,s,x,ay,cm,rb⟩:=h.basics
  have B:=high.eq
  have C:=h.pay.pole.1
  have D:=h.q.he.1
  have I:=h.q.hc
  have K:=h.cz
  have M:=h.q.hi
  have O:=h.bi
  have Q:=h.q.hL
  have R:=h.q.hv.1
  have W:=high.w2
  have m:=h.so
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have l:=high.hi
  have f:=high.src
  have hw:r+1<=w:=high.hw
  obtain ⟨d,la,lb⟩:=h.peak high
  obtain ⟨rest,hb2,hb3,one,se⟩:=cost
  obtain F|⟨F,n⟩|⟨F,n⟩|⟨F,n⟩:=h.bucket l
  specialize one F;simp only[Main,Mode53.spec,ubL,ubM] at one
  have extra:=mainY F;simp only[Main,ubq,auxSpec] at extra;obtain ⟨A,E,J,YA⟩|⟨A,E,J⟩|⟨A,E,J⟩|⟨A,E⟩|⟨A,E,J,YA⟩|⟨A,E,J⟩|⟨A,E,J,_⟩|⟨A,E⟩:=one
  obtain ⟨j,U,N,YE⟩:=wcn (extra) A (by omega);exact Zay 1 lev h.q.ha A B l m hw h.b0 h.q.hv.2 R
  obtain ⟨j,U,N⟩:=wco (extra) A (by omega);exact Zan 16 R h.q.ha A B l lev m h.q.hv.2 hw h.b0
  obtain ⟨j,U,N⟩:=uqj (extra) A (by omega);exact Zkt 2 hw A m B f J N l lev E h.b0 K C o I s x R
  obtain ⟨j,U⟩:=uqk (extra) A (by omega);exact Zgv 26 A m B E U Q o O f M l lev K C s x I D
  obtain ⟨j,U,N,YE⟩:=uql (extra) A (by omega);exact Zgv 27 A m B YA YE E o O f M K l lev C s x I D
  obtain ⟨j,U,N⟩:=uqm (extra) A (by omega);obtain P|P:=ubS h.q.hp (by omega) (716);exact Zkt 3 la m A f B P J Q N K C o l lev I R s x;exact Zkt 0 A P Q N l B m J o O f M K C s x I D
  obtain ⟨j,U,N,_⟩:=uiO (extra) A (by omega);obtain P|⟨P,g,YJ,YI,YH,YG⟩:=h.vCases;obtain ⟨S,V⟩|⟨S,V,YD,YC⟩|⟨S,V,YD,YC⟩|⟨S,V,YD,YC,YF⟩|⟨S,V,YD,YC,YF⟩:=h.ubv high;exact Ziw 11 lev W o A B d J N F E K S I O f D P;obtain YB|YB:=ubS h.q.hp (by omega) (682);exact Zkt 1 d S ut A O W f YB J N E K s x F lev I R;exact Ziw 4 B S YB ut A V W J N F E O f R K I D;exact Zkt 5 lev S ut J N A B d F E K O V M s x I P;exact Ziw 12 lev S V ut A B d J N F E K I O f D P;exact Ziw 12 lev S V ut A B d J N F E K I O f D P
  exact Ziw 3 B lev A W J N F E g K C I YG O f M P
  obtain ⟨j,U⟩:=ued (extra) A (by omega);obtain ⟨P,g⟩|P:=se F A;simp only at g;exact Ziw 6 o d ut A B W g Q O f M U F lev K I D;exact Ziw 13 W P B d o f ut E Q U K F lev C I O M
  have y:=rest (by omega);simp only[Mode53.spec,ubL,ubM] at y
  have y2:=restY (by omega);simp only[ubq,auxSpec] at y2;exact Zkt 6 y Q y2 m B d K C o s x f D O M n F lev
  have y:=rest (by omega);simp only[Mode53.spec,ubL,ubM] at y
  have y2:=restY (by omega);simp only[ubq,auxSpec] at y2;exact Zkt 7 y Q y2 m B d K C o s x f D O M cm F lev
  have y:=rest (by omega);simp only[Mode53.spec,ubL,ubM] at y
  have y2:=restY (by omega);simp only[ubq,auxSpec] at y2;exact Zkt 8 y Q y2 m B d F K C o s x f D O M n lev
end ube.ubf
end
namespace uga.Frame
open FQ RationalRows ube.ubf
theorem qgl (z:wb9) (pay:∀ (d:Line53) (C:ℤ),udV .aux 2048 d C -> 0<=T0 2048 z d+C*z.mix):qxv z:=by
 have h:=pay ⟨31500640,6250500,-99999980,25461358,24538757,-49999975,-6038829,0,18248028,107999823,0,9249933,-22558233,5935771,1352172,0,267238⟩ (982967) ⟨by decide,by decide,by decide,qcT⟩
 dsimp only [qxv,holds,coords,qxs,qval,coord]
 norm_num [Line53.total,Line53.offset] at h
 linear_combination (2:ℚ)/1*h
end uga.Frame
section
namespace ube.ubf
theorem qqu:JRulesB72 .z .psi 256 ⟨26690108,26690108,-33046262,4176039,22596209,-26772109,2597574,0,15118772,35545683,649395,5018554,-18938731,15313569,3023753,265446,0⟩ 0 0:=by
 constructor
 ·intro k r e w a H c b v i p T u z L xT yT yW yJ h lev hb0 hz cost mix jet _ _ _
  norm_num[ubJ] at lev
  subst H
  obtain ⟨re,g,um,n,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have A:=le_max_right (T-2) 0
  have B:=h.q.hc
  have D:=h.pay.pos
  have E:=h.q.hv.1
  have F:=h.q.he.2
  have G:=h.q.hi
  have I:=h.q.hL
  have K:=h.cz
  have M:=h.q.hX
  have f:=h.q.hv.2
  have j:=h.q.he.1
  have o:=h.limit
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨x,V,S,kz,d,az,ar⟩:=h.noG hz
  simp only[Zero,ubq,psiSpec] at mix
  change Zero45 _ _ _ _ _ at cost
  obtain ⟨C,N,R,YC⟩|⟨C,N⟩|⟨C,N⟩|⟨C,N⟩|⟨C,N⟩:=cost
  obtain ⟨m,W,s,YB⟩|⟨m,W,s,YB,YH⟩:=uqn (mix) C (by decide);obtain P|⟨P,YA,YG,YF,YE,YD⟩:=h.vCases;obtain ⟨J,O⟩|⟨J,O⟩|⟨J,O,U,Q⟩|⟨J,O,U,Q⟩|⟨J,O,U,Q⟩|⟨J,O,U,Q⟩|⟨J,O,U,Q⟩:=h.ucJ;exact Zfj 9 h.q.hr C S ue V re R D N J A B K P;obtain l|l:=ubS h.q.hp (by decide) (0);exact Zfj 13 h.q.hs C S re R D N n J A B G K P;exact Zfj 6 h.so C R h.b0 D l F N n J A B K G P;exact ZaP 22 U O C S R D N n J A B K F G P;exact ZaP 22 U O C S R D N n J A B K F G P;exact ZaP 22 U O C S R D N n J A B K F G P
  exact ZaP 23 U Q O C S R N G n J A B K F P;exact ZaP 24 U Q O C S R x E N n J A B G K;exact Zfj 10 R D C V x kz N h.pay.pole.1 A B K G g P;exact Zfj 8 h.b0 h.so C S V ue R D N h.pay.pole.1 A B G g YB;obtain ⟨m,W⟩|⟨m,W,s⟩:=uhz (mix) C (by decide);obtain P|⟨P,YA⟩|P:=h.noGPay;exact Zae 9 j C P az h.so hz.hw h.b0 f E;exact ZaP 25 M YA h.pay.floor av I C V S j f h.q.hr A B K E;obtain ⟨J,O⟩|⟨J,O⟩|⟨J,O,U,Q⟩|⟨J,O,U,Q⟩|⟨J,O,U,Q⟩|⟨J,O,U,Q⟩|⟨J,O,U,Q⟩:=h.ucJ;exact ZaP 21 O P M I av V C S j h.q.hr A B f K E
  exact ZaP 20 C P O M I o x V F n A B E K g;exact ZaP 26 M Q o C S ue I E re h.q.hr n J A B K;exact Zdc 1 P Q C M o V F I G n A B E K g;exact ZmQ 18 yn ya Q C U S V re M G I n J A B K;exact ZaP 27 P Q C M o x I V F E n A B K g;exact Zdc 0 P Q C M o x I V F E n A B K g;exact Zdc 2 rb h.pay.floor az M C S V j um I A B f W E
  obtain ⟨m,W⟩:=ugc (mix) C (by decide);exact Zdc 3 rb h.pay.floor az M C S V j um I A B f K E
  obtain ⟨m,W⟩:=ugT (mix) C (by decide);exact Zdc 4 rb h.pay.floor az M C S V j um I A B f K E;obtain ⟨m,W,s⟩|⟨m,W,s⟩|⟨m,W⟩:=uqo (mix) C (by decide);exact Zfj 7 W D C d uk I n uv x F A B K G;exact Zfj 11 M D C d uk I n uv x F A B W G;exact Zfj 12 M D m d uk I n uv x F A B K G
 ·intro k r e w a H G c b v i p T u z L xT yT yW yJ h lev hb0 P O hw hf hp cost mix jet
  norm_num[ubJ] at lev
  subst H
  obtain ⟨x,n,o,N,M,V,W,m,s,f,j,g,Q,d⟩:=h.basics
  have A:=le_max_right (T-2) 0
  have D:=h.q.hi
  have E:=h.q.hX
  have J:=h.q.hL
  have K:=h.pay.pos
  have R:=h.cz
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ef,gr,her,lf⟩:=h.outside P hw hf
  obtain ⟨cost,more⟩:=cost
  simp only[ubq,psiSpec] at mix
  obtain ⟨B,I⟩|⟨B,I⟩|⟨B,I,U⟩|⟨B,I,U⟩|⟨B,I⟩:=cost
  obtain ⟨C,F⟩|⟨C,F,S⟩:=ulh (ucN mix hp) B (by decide);exact ZmU 19 K h.pay.floor E V N W M Q gr her O h.q.hv.2 J A R D;exact ZmX 20 h.so C E h.b0 K J N M O her A R Q gr P D
  obtain ⟨C,F,S⟩:=uet (ucN mix hp) B (by decide);exact ZmX 17 h.so B E h.b0 K J N M O her A R Q gr P D;obtain ⟨C,F,S⟩|⟨C,F⟩:=umh (ucN mix hp) B (by decide);exact ZmX 21 h.so B E h.b0 K F N M O her A R Q gr P D;exact ZmU 21 E h.pay.floor V J C N A R M Q hw O her gr P D
  obtain ⟨C,F⟩:=uqh (ucN mix hp) B (by decide);exact ZmU 22 E h.pay.floor V J B N A R M Q hw O her gr P D
  obtain ⟨C,F⟩:=uqi (ucN mix hp) B (by decide);exact ZmU 23 E h.pay.floor V J B N A R M Q hw O her gr P D
 ·intro k r e w a H G c b v i p T u z L xT yT yW yJ h lev Q N hk hs hv hL hX cost mix jet logs
  norm_num[ubJ] at lev
  subst H
  obtain ⟨l,s,x,U,j,V,d,m,g,W,f,ay,n,rb⟩:=h.basics
  have A:=le_max_right (T-2) 0
  have B:=h.pay.pos
  have C:=h.pay.pole.1
  have D:=h.q.hi
  have I:=h.q.he.1
  have J:=h.q.hc
  have K:=h.cz
  have O:=h.so
  have P:=h.b0
  have o:=h.q.hv.2
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have rv:2*v<=r:=by have :=h.q.hv;have :=h.q.hr;by_cases t:v=1<;>[have :=hv t;skip]<;>omega
  obtain ⟨M,nu,lmu,xmu,nuq,rest,eqn⟩:=cost
  obtain ⟨R,nu2,lmu2,xmu2,nuq2,rest2,eqn2⟩:=mix
  obtain ⟨U67,nu,lmu,xmu,nuq,um67,ur67⟩:=uq7 nu lmu xmu nuq nu2 lmu2 xmu2 nuq2
  obtain E|E:=h.step Q
  specialize eqn E;simp only[Mode53.spec,ubL,ubM] at eqn;specialize eqn2 E;simp only[ubq,psiSpec] at eqn2;obtain ⟨⟨wx0,wx1⟩,⟨wx2,wx3⟩⟩|⟨⟨wx0,wx1,wx2,wx3⟩,⟨wx4,wx5,wx6,wx7⟩⟩|⟨⟨wx0,wx1,wx2,wx3⟩,⟨wx4,wx5,wx6,wx7⟩⟩|⟨⟨wx0,wx1,wx2⟩,⟨wx3,wx4,wx5⟩⟩:=uz3 eqn eqn2 um67 ur67 (by decide)
  have lh:=(logs rfl E).1 hL;obtain F|F:=nu;exact ZqH 8 F hk O hX B V N wx0 lh I P C W f A J D K Q;exact ZmU 14 O hk hX P B lh U j N o A J F D K wx0 Q;obtain F|F:=nu;exact ZqH 9 F hk O wx2 B V N wx0 wx1 I P C W f A J D K Q;exact ZmU 15 O hk wx2 P B wx1 U j N o A J F D K wx0 Q;obtain F|F:=nu;exact ZqH 10 F hk O wx2 B V N wx0 wx1 I P C W f A J D K Q;exact ZmU 16 O hk wx2 P B wx1 U j N o A J F D K wx0 Q
  have lz:=(logs rfl E).2 wx0;exact ZmX 19 O hk wx1 P B rv m U C lz A J I D K E
  have y:=rest (by omega);simp only[Mode53.spec,ubL,ubM] at y
  have y2:=rest2 (by omega);simp only[ubq,psiSpec] at y2
  have y71:-768+3*U67<=yT:=Zaf 7 y um67
  have w71:-512+2*U67<=yW:=Zaf 9 y2 ur67;obtain S|S:=nu;exact Zgr 17 xmu B lmu S hs h.q.hr V N I h.q.hK C A D K s n E;exact ZmU 17 O hk xmu lmu S U m rv N I P B A K n E D
 ·intro k r e w a H G c b v i p T u z L xT yT yW yJ h lev hb0 high cost restY mainY jr jm logs ex
  norm_num[ubJ] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,s,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have A:=le_max_right (T-2) 0
  have B:=h.pay.pole.1
  have C:=high.eq
  have E:=h.q.he.1
  have I:=h.pay.pos
  have J:=h.q.hc
  have K:=h.q.hX
  have N:=h.q.hv.1
  have O:=h.cz
  have P:=h.q.hL
  have Q:=h.q.hi
  have R:=high.w2
  have V:=h.b0
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have hg:=high.hi
  have o:=high.src
  have hw:r+1<=w:=high.hw
  obtain ⟨lm,la,lb⟩:=h.peak high
  obtain ⟨rest,hb2,hb3,one,se⟩:=cost
  obtain F|⟨F,x⟩|⟨F,x⟩|⟨F,x⟩:=h.bucket hg
  specialize one F;simp only[Main,Mode53.spec,ubL,ubM] at one
  have extra:=mainY F;simp only[Main,ubq,psiSpec] at extra;obtain ⟨D,M,W,YG⟩|⟨D,M,W⟩|⟨D,M,W⟩|⟨D,M⟩|⟨D,M,W,YG⟩|⟨D,M,W⟩|⟨D,M,W,_⟩|⟨D,M⟩:=one
  have lz:=(logs rfl F).1 M
  obtain ⟨n,m,l,YI⟩:=wcn (extra) D (by decide);exact Zaa 9 N h.q.ha D C h.so h.q.hv.2 hw V hg
  obtain ⟨n,m,l⟩:=wco (extra) D (by decide);exact Zaa 16 N h.q.ha D C h.so h.q.hv.2 hw V hg
  have lz:=(logs rfl F).1 M
  obtain ⟨n,m,l⟩:=uqj (extra) D (by decide);exact ZmU 18 o hw la D C K I s ut B lz A J O hg N V
  obtain ⟨n,m⟩:=uqk (extra) D (by decide);exact ZmU 7 D la C K I s o P Q B un V hg A J E O
  have lz:=(logs rfl F).1 M
  obtain ⟨n,m,l,YI⟩:=uql (extra) D (by decide);exact ZmU 8 D la C W I s o lz Q B un V hg A J E O
  obtain ⟨n,m,l⟩:=uqm (extra) D (by decide);obtain S|S:=ubS h.q.hp (by decide) (90);obtain f|⟨f,g,YF,YE,YD,d⟩:=h.vCases;obtain YB|YB:=ubS h.q.hp (by decide) (89);exact Zgr 15 la h.so D YB C M I P ut s N A J V O yn ya hg;exact ZmU 10 D h.so ut s C M I P V A J O F YB E Q f;exact ZmU 9 D h.so C M I o h.q.hv.2 P V B hg A J Q O g d;obtain f|⟨f,g,YF,YE,YD,d⟩:=h.vCases;exact ZmX 18 h.so D M V I P ut A J O um Q F S f E;exact ZmU 20 M h.pay.floor P D B A J O C g S o f d Q F
  have lz:=(logs rfl F).1 M
  obtain ⟨n,m,l,_⟩:=uiO (extra) D (by decide);obtain ⟨S,U⟩|⟨S,U,YC,j⟩|⟨S,U,YC,j⟩|⟨S,U,YC,j,YH⟩|⟨S,U,YC,j,YH⟩:=h.ubv high;exact Zgr 20 R U h.pay.floor D s o lm C K yn ya E lz A J O F;exact Zgr 14 C j D R K o yn ya lz E ut S A J O F N;exact ZmU 13 C j D R lm U s K Q lz ut S A J O F;exact ZmU 25 U j D C lm K lz ut S A J o E O N F;exact ZmU 25 U j D C lm K lz ut S A J o E O N F
  obtain ⟨n,m⟩:=ued (extra) D (by decide);obtain ⟨S,U⟩|S:=se F D;simp only at U;obtain f|⟨f,g,YF,YE,YD,d⟩:=h.vCases;exact Zgr 16 K h.pay.floor D R lm o E ut s yn ya P F A J N O;exact ZmU 12 C h.pay.floor D R K o Q P B g F A J O f d;exact Zgr 18 R h.pay.floor S C lm s o K P E yn ya B F A J O
  have y:=rest (by omega);simp only[Mode53.spec,ubL,ubM] at y
  have y2:=restY (by omega);simp only[ubq,psiSpec] at y2;exact Zgr 12 C la R s yn ya K I P V B E N A Q O x F
  have y:=rest (by omega);simp only[Mode53.spec,ubL,ubM] at y
  have y2:=restY (by omega);simp only[ubq,psiSpec] at y2;obtain YA|⟨YA,YK,YJ⟩|YA:=hb3 F;exact ZmU 24 YA la C K I s o P Q B un V A E O cm F;exact ZmU 11 C YA R lm s YJ I YK B un E cm F A Q O;exact Zgr 19 R h.pay.floor YA C lm s o K P E yn ya B cm F A O
  have y:=rest (by omega);simp only[Mode53.spec,ubL,ubM] at y
  have y2:=restY (by omega);simp only[ubq,psiSpec] at y2;exact Zgr 13 C la R s yn ya K I F P V B E N A Q O x
end ube.ubf
end
namespace uga.Frame
open FQ RationalRows ube.ubf
theorem qyS (z:wb9) (J:ℚ) (b:J<=0) (pay:∀ (d:Line53) (C E:ℤ),ule .z .psi 256 d C E -> 0<=d.total 256 z.db (2*z.dt+z.du) (z.back+z.boost) z.dt z.x14 ((z.x18-z.x19)/2) z.x10 (z.x17+z.x15-z.x19) (z.x15-2*z.x19) (z.x4+z.x5) z.x5 z.x6 (z.x8-z.x27) z.joint z.cr z.xr z.sr+C*z.mix+E*J):jcr z:=by
 have h:=pay ⟨26690108,26690108,-33046262,4176039,22596209,-26772109,2597574,0,15118772,35545683,649395,5018554,-18938731,15313569,3023753,265446,0⟩ (0) (0) ⟨by decide,by decide,by decide,qqu⟩
 dsimp only [jcr,holds,coords,qPc,qval,coord]
 norm_num [Line53.total,Line53.offset] at h
 linear_combination (4:ℚ)/2*h + (0:ℚ)/2*b
end uga.Frame
section
namespace ube.ubf
theorem qsW:JRulesB72 .z .skip 128 ⟨27056146,27056146,-33040511,4145924,22621592,-20050798,2597229,0,15283689,26323963,649309,5047164,-18939003,0,3055653,201737,0⟩ 0 0:=by
 constructor
 ·intro k r e w a H c b v i p T u z L xT yT yW yJ h lev hb0 hz cost mix jet _ _ _
  norm_num[ubJ] at lev
  subst H
  obtain ⟨re,s,um,W,l,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have A:=le_max_right (T-2) 0
  have B:=h.q.hc
  have E:=h.pay.pos
  have F:=h.q.hv.1
  have J:=h.q.hX
  have K:=h.q.hL
  have N:=h.q.he.1
  have P:=h.q.hi
  have U:=h.q.hr
  have j:=h.limit
  have m:=h.q.hv.2
  have n:=h.q.he.2
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨f,V,S,kz,o,g,ar⟩:=h.noG hz
  change Zero45 _ _ _ _ _ at cost
  obtain ⟨C,M,R,YA⟩|⟨C,M⟩|⟨C,M⟩|⟨C,M⟩|⟨C,M⟩:=cost
  obtain G|⟨G,d,YE,YD,YC,YB⟩:=h.vCases;obtain ⟨D,I⟩|⟨D,I⟩|⟨D,I,Q,O⟩|⟨D,I,Q,O⟩|⟨D,I,Q,O⟩|⟨D,I,Q,O⟩|⟨D,I,Q,O⟩:=h.ucJ;exact Zhq 25 h.q.hs ue ur C o P R E M D A B G;obtain x|x:=step53 i (0);exact Zhq 22 R E o h.q.hK re U M W D A B h.bi h.b0 G;exact Zhq 21 R E C h.q.hK M W D A B f m U x;exact ZdX 27 Q I C S R E M W D A B n P G;exact ZdX 27 Q I C S R E M W D A B n P G;exact ZdX 27 Q I C S R E M W D A B n P G;exact ZeT 0 Q O I C S R M f G W D A B P;exact ZeT 1 Q O I C S R M f G W D A B P
  exact Zhq 20 R E C kz M V N h.pay.pole.1 A B P s G;obtain G|⟨G,d⟩|G:=h.noGPay;exact Zae 8 N C G g h.so hz.hw h.b0 m F;exact ZeT 3 J d h.pay.floor g K C S f A B V U N F;obtain ⟨D,I⟩|⟨D,I⟩|⟨D,I,Q,O⟩|⟨D,I,Q,O⟩|⟨D,I,Q,O⟩|⟨D,I,Q,O⟩|⟨D,I,Q,O⟩:=h.ucJ;exact ZeT 2 S I G av C V f hz.hw J N K U A B;exact ZdX 26 C G I J j V f K m W F A B s;exact ZeT 4 J O K C S N j P F W D A B U;exact ZeT 6 G O C J j ue V U K N W A B s;exact ZtY 10 J O K S V F C Q yn ya W D U A B;exact ZeT 9 n f G O C j V J K F W A B s
  exact ZeT 5 G O C j V U J m K F W A B s;exact ZeT 7 rb h.pay.floor g J K C S V um A B f N F;exact ZeT 8 rb h.pay.floor g J K C S V um A B f N F;obtain G|G:=ubS h.q.hp (by decide) (15);exact Zai 1 F C o f G;obtain D|⟨D,I⟩:=h.neg hz;exact Zhq 23 C h.so W l f G J E K h.b0 A B P D;exact Zhq 24 C W G f l I J E D K A B P
 ·intro k r e w a H G c b v i p T u z L xT yT yW yJ h lev hb0 M K hw hf hp cost mix jet
  norm_num[ubJ] at lev
  subst H
  obtain ⟨m,W,f,J,I,P,R,V,j,S,U,o,N,n⟩:=h.basics
  have A:=le_max_right (T-2) 0
  have D:=h.q.hi
  have E:=h.q.hX
  have F:=h.q.hL
  have Q:=h.pay.pos
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ef,gr,her,lf⟩:=h.outside M hw hf
  obtain ⟨cost,more⟩:=cost
  obtain ⟨B,C⟩|⟨B,C⟩|⟨B,C,O⟩|⟨B,C,O⟩|⟨B,C⟩:=cost
  exact Ztu 23 Q h.pay.floor E P F J R I N gr her K h.q.hv.2 A D;exact ZoA 7 h.so B E h.b0 Q F J I K her A N gr M D;exact ZoA 9 h.so B E h.b0 Q F J I K her A N gr M D;exact Ztu 25 E h.pay.floor P F B J I N hw K her gr M A D;exact Ztu 26 E h.pay.floor P F B J I N hw K her gr M A D
 ·intro k r e w a H G c b v i p T u z L xT yT yW yJ h lev S P hk hs hv hL hX cost mix jet logs
  norm_num[ubJ] at lev
  subst H
  obtain ⟨re,x,d,U,V,W,g,n,l,f,j,ay,o,rb⟩:=h.basics
  have A:=le_max_right (T-2) 0
  have B:=h.pay.pos
  have C:=h.pay.pole.1
  have E:=h.q.hi
  have K:=h.q.hc
  have N:=h.q.he.1
  have Q:=h.so
  have R:=h.b0
  have s:=h.q.hv.2
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have rv:2*v<=r:=by have :=h.q.hv;have :=h.q.hr;by_cases t:v=1<;>[have :=hv t;skip]<;>omega
  obtain ⟨M,nu,lmu,xmu,nuq,rest,eqn⟩:=cost
  obtain I|I:=h.step S
  specialize eqn I;simp only[Mode53.spec,ubL,ubM] at eqn;obtain ⟨D,J⟩|⟨D,J,O,m⟩|⟨D,J,O,m⟩|⟨D,J,O⟩:=eqn
  have lh:=(logs rfl I).1 hL;obtain F|F:=nu;exact ZoP 24 F hk Q hX B W P N D lh R C f j A K E S;exact Ztu 12 Q hk hX R B U lh P V s A K F E D S;obtain F|F:=nu;exact ZoP 25 F hk Q O B W P N D J R C f j A K E S;exact Ztu 13 Q hk O R B U J P V s A K F E D S;obtain F|F:=nu;exact ZoP 26 F hk Q O B W P N D J R C f j A K E S;exact Ztu 14 Q hk O R B U J P V s A K F E D S
  have lz:=(logs rfl I).2 D;exact ZoA 8 Q hk J R B rv n U C lz N A K E I
  have y:=rest (by omega);simp only[Mode53.spec,ubL,ubM] at y;obtain D|D:=nu;exact ZjV 16 xmu lmu D hs W P N B h.q.hr h.q.hK C A E x o I;exact Ztu 15 Q V hk xmu U lmu D n P rv R B o I A E
 ·intro k r e w a H G c b v i p T u z L xT yT yW yJ h lev hb0 high cost restY mainY jr jm logs ex
  norm_num[ubJ] at lev
  subst H
  obtain ⟨re,un,um,o,uv,n,uk,ur,ue,l,ya,ay,cm,rb⟩:=h.basics
  have A:=le_max_right (T-2) 0
  have B:=high.eq
  have C:=h.pay.pole.1
  have E:=h.q.he.1
  have I:=h.q.hc
  have J:=h.q.hv.1
  have K:=h.pay.pos
  have M:=h.q.hX
  have N:=h.q.hL
  have R:=high.w2
  have S:=h.q.hi
  have W:=h.b0
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have hg:=high.hi
  have m:=high.src
  have hw:r+1<=w:=high.hw
  obtain ⟨g,la,lb⟩:=h.peak high
  obtain ⟨rest,hb2,hb3,one,se⟩:=cost
  obtain D|⟨D,x⟩|⟨D,x⟩|⟨D,x⟩:=h.bucket hg
  specialize one D;simp only[Main,Mode53.spec,ubL,ubM] at one;obtain ⟨F,Q,f,YD⟩|⟨F,Q,f⟩|⟨F,Q,f⟩|⟨F,Q⟩|⟨F,Q,f,YD⟩|⟨F,Q,f⟩|⟨F,Q,f,_⟩|⟨F,Q⟩:=one
  have lz:=(logs rfl D).1 Q;exact Zaa 8 J h.q.ha F B h.so h.q.hv.2 hw W hg;exact Zaa 15 J h.q.ha F B h.so h.q.hv.2 hw W hg
  have lz:=(logs rfl D).1 Q;exact Ztu 21 hw la m F B M K n o C lz A I W hg J;obtain O|O:=ubS h.q.hp (by decide) (57);exact Ztu 16 m la F O B M K N C A I n J W un hg;exact Ztu 7 F h.so o n B M K N W m O E D A I S
  have lz:=(logs rfl D).1 Q;obtain O|O:=ubS h.q.hp (by decide) (51);exact Ztu 17 m la F O B f K lz C A I n J W un hg;exact Ztu 8 F h.so o n B f K W lz m O E D A I S;obtain O|O:=ubS h.q.hp (by decide) (44);exact Ztu 18 m la F O B Q K N C A I n J W un hg;obtain P|P:=step53 k (83);exact Ztu 9 F o n B h.so O m Q K N D A I W P J;obtain j|⟨j,YA,YK,YJ,YI,YE⟩:=h.vCases;exact ZjV 10 F B Q K N o n E l ya hg A I P S j;exact Ztu 24 Q K F B O m j YA N C A I D YE S
  have lz:=(logs rfl D).1 Q;obtain O|⟨O,YC,YN,YM,YL,YF⟩:=h.vCases;obtain ⟨P,U⟩|⟨P,U,s,V⟩|⟨P,U,s,V⟩|⟨P,U,s,V,YB⟩|⟨P,U,s,V,YB⟩:=h.ubv high;obtain j|⟨j,YA⟩:=h.cash67;exact yk 6 P j;exact ZjU 2 R U YA n F B g M lz O S A I E D;obtain j|j:=ubS h.q.hp (by decide) (42);exact ZjV 14 g V F R m j M lz l ya o P A I J D;exact Ztu 22 U V F B M lz o P A I S j E O D;exact ZjV 15 M V F B g U h.q.he.2 lz l ya o P A I D O;exact ZjU 0 U V F B g M lz o P A I m E J D;exact ZjU 0 U V F B g M lz o P A I m E J D
  exact Ztu 11 B h.pay.floor F R m S M C lz YC D A I O YF;obtain ⟨O,YC⟩|O:=se D F;simp only at YC;obtain ⟨P,U⟩|⟨P,U,s,V⟩|⟨P,U,s,V⟩|⟨P,U,s,V,YB⟩|⟨P,U,s,V,YB⟩:=h.ubv high;exact ZjV 19 R U h.pay.floor F n m g B M N E l ya A I D;exact ZjV 13 B V F R M m l ya N E o P A I D J;exact Ztu 20 n V F R B g M S h.q.he.2 N o P A I D;exact ZjU 1 U V F B g M N o P A I m E J D;exact ZjU 1 U V F B g M N o P A I m E J D;exact ZjV 17 R h.pay.floor O B g n m E M N l ya C D A I
  have y:=rest (by omega);simp only[Mode53.spec,ubL,ubM] at y;exact ZjV 11 B la R n l ya M K N W C E J A S x D
  have y:=rest (by omega);simp only[Mode53.spec,ubL,ubM] at y;obtain d|⟨d,YH,YG⟩|d:=hb3 D;obtain O|O:=ubS h.q.hp (by decide) (134);exact Ztu 19 m la d O B M K N C A n J W un cm D;exact Ztu 27 d h.so o n B M K N W m O E cm D A S;exact Ztu 10 B d R g n YG K un YH E C A S cm D;exact ZjV 18 R h.pay.floor d B g n m E M N l ya C cm D A
  have y:=rest (by omega);simp only[Mode53.spec,ubL,ubM] at y;exact ZjV 12 B la R n l ya M K D N W C E J A S x
end ube.ubf
end
namespace uga.Frame
open FQ RationalRows ube.ubf
theorem zDs (z:wb9) (J:ℚ) (b:J<=0) (pay:∀ (d:Line53) (C E:ℤ),ule .z .skip 128 d C E -> 0<=d.total 128 z.db (2*z.dt+z.du) (z.back+z.boost) z.dt z.x14 ((z.x18-z.x19)/2) z.x10 (z.x17+z.x15-z.x19) (z.x15-2*z.x19) (z.x4+z.x5) z.x5 z.x6 (z.x8-z.x27) z.joint z.cr z.xr z.sr+C*z.mix+E*J):jii z:=by
 have h:=pay ⟨27056146,27056146,-33040511,4145924,22621592,-20050798,2597229,0,15283689,26323963,649309,5047164,-18939003,0,3055653,201737,0⟩ (0) (0) ⟨by decide,by decide,by decide,qsW⟩
 dsimp only [jii,holds,coords,zNK,qval,coord]
 norm_num [Line53.total,Line53.offset] at h
 linear_combination (4:ℚ)/4*h + (0:ℚ)/4*b
end uga.Frame
section
namespace ube.ubf
theorem zRJ:Rules53 .f 32 ⟨27914032,27751007,-31432090,7444423,18178763,-25623046,-2077501,0,7954695,45101974,580821,8050600,-13767944,0,1147396,0,305948⟩:=by
 constructor
 ·intro k r e w a H c b v i p T u z L xT yT h lev hb0 hz cost
  norm_num[ubJ] at lev
  subst H
  obtain ⟨re,un,um,V,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have A:=h.q.hc
  have B:=h.q.hv.1
  have C:=h.q.hL
  have D:=h.q.hv.2
  have G:=h.limit
  have I:=h.q.he.1
  have J:=h.bi
  have K:=h.q.hr
  have N:=h.pay.pos
  have U:=h.q.hi
  have f:=h.q.he.2
  have n:=h.pay.pole.1
  have YH:=h.so
  have YI:=h.b0
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨o,W,O,kz,YL,az,ar⟩:=h.noG hz
  change udL _ _ _ _ _ at cost
  obtain ⟨F,E,YS,m⟩|⟨F,E⟩|⟨tn71,E⟩:=cost
  obtain ⟨S,x⟩|⟨S,x⟩|⟨S,x,YB,YG⟩|⟨S,x,YB,YG⟩|⟨S,x,YB,YG⟩|⟨S,x,YB,YG⟩|⟨S,x,YB,YG⟩:=h.ucJ;exact Zoz 16 kz F O W J m N E A S un U B;obtain M|M:=ubS h.q.hp (by decide) (0);obtain R|R:=step53 i (0);exact Zoz 15 K F O W re m N E A V un J YI;obtain Q|Q:=step53 k (-1);exact Zoz 14 YH m N F E A o D n uk Q K R;exact Zoz 17 J m N F E W o B A K n Q R;exact Zoz 18 J m N O E A V M o kz uv un U;exact Zme 24 S YB V x F O J m N E o f A U;exact Zme 24 S YB V x F O J m N E o f A U
  exact Zme 24 S YB V x F O J m N E o f A U;exact Zme 25 S YB V YG x F O J m o U E A f;obtain M|M:=ubS (show (a-a%2)%2=0 by omega) (by decide) (1);exact Zme 26 S YB V YG x F O J m E o U A B;exact ZeT 11 o S V YG O YH F x m E YI A M ya B;obtain S|⟨S,x⟩|S:=h.noGPay;obtain M|⟨M,s⟩:=h.cash67;obtain R|⟨R,YD,YR,YQ,YP,YO⟩:=h.vCases;obtain ⟨Q,j⟩|⟨Q,j⟩|⟨Q,j,YC,l⟩|⟨Q,j,YC,l⟩|⟨Q,j,YC,l⟩|⟨Q,j,YC,l⟩|⟨Q,j,YC,l⟩:=h.ucJ;exact yk 8 M Q;exact Zme 14 F S M V YH E j G N C A o D B
  exact ZbW 9 M V J E l C F O I G D A K B;obtain P|P|P|P|⟨P,YF⟩|P|P|P:=h.ucM;exact yk 8 M P;exact gk 0 j P;exact Zhq 26 S M V J E l F O C A P re K R;exact ZbW 6 M V J E P C F G O D A K I B;exact ZbW 5 M V J E YF C F G O D B re A K;exact ZbW 12 M l V P S J E F O R C re A K;exact Zme 27 M V P J E F O re C G D B A K;exact ZbW 2 M V P J E G C F O I D A B K;exact Zme 13 I M E l F YC O re V J C D A B;obtain P|P|P|⟨P,YF⟩|P|P|P:=h.zero67;exact yk 8 M P;exact gk 0 j P;exact ZbW 8 M V J E P C F G O D A K I B
  exact Zme 10 O M V J E YF F G hz.hw o re C A R;exact Zme 11 O M l P J E F hz.hw o re V C A R;exact Zme 9 O M V P J E G F hz.hw o re C A R;exact ZbW 4 M V P J E G C F O I D A B K;obtain P|P|P|⟨P,YF⟩|P|P|P:=h.zero67;exact yk 8 M P;exact gk 0 j P;exact ZbW 8 M V J E P C F G O D A K I B;exact ZbW 7 M V J E YF C F G O D B re A K;exact ZbW 11 M l P V J E C F O I D A B K;exact ZbW 1 M V P J E F O re C G D B A K;exact ZbW 4 M V P J E G C F O I D A B K;exact Zap 11 I S YD az F O D R
  exact ZeT 10 S J E s F O C W av yn ya A M I B;exact Zme 19 J x N E C av W F O K A D I B;obtain ⟨M,s⟩|⟨M,s⟩|⟨M,s,YJ,d⟩|⟨M,s,YJ,d⟩|⟨M,s,YJ,d⟩|⟨M,s,YJ,d⟩|⟨M,s,YJ,d⟩:=h.ucJ;exact Zme 0 s S J E C av W F O K A I D B;exact Zme 15 F S E s J C G W o f U A V un;exact Zme 23 J E d C F G O D A W I V un B;obtain R|R|R|⟨R,YD⟩|R|R|R:=h.zero67;exact yk 8 M R;exact gk 0 s R;exact Zme 18 d J R E F G O C A W I V B un;obtain Q|Q:=step53 i (0);exact Zme 20 J E YD C F O W B G V un Q A K
  exact ZbW 10 M V J E d C F O o D A G K Q;exact Zme 17 d J R E F O av W V un C re A K;obtain Q|Q:=step53 i (0);exact Zme 12 R J E F O W B C G V un Q A K;exact ZbW 0 M V R J E F O o C G D B A K;exact ZbW 3 M V R J E G C F O o I A B K;exact Zme 22 J E d C F YJ O o W I A V un B;obtain R|R|R|⟨R,YD⟩|R|R|R:=h.zero67;exact yk 8 M R;exact gk 0 s R;exact Zme 8 O J E R F G hz.hw D W C A I V un;obtain Q|Q|Q|Q|⟨Q,j⟩|Q|Q|Q:=h.ucM;exact yk 8 M Q;exact gk 0 s Q;exact Zme 21 J E YD F O U C W B V un Q A K
  exact ZbW 6 M V J E Q C F G O D A K I B;exact Zme 7 O J E j F G hz.hw o W I C A V un;exact Zme 5 O d Q J E F hz.hw o W C I A V un;exact Zme 1 O Q J E G F hz.hw o W C I A V un;exact Zme 3 O Q E G F W hz.hw J C D B A V un;exact Zme 6 O d R J E F hz.hw o W C I A V un;exact Zme 2 O R J E G F hz.hw o W C I A V un;exact Zme 4 O R E G F W hz.hw J C D B A V un;obtain R|⟨R,YD,YR,YQ,YP,YO⟩:=h.vCases;obtain Q|Q|Q|⟨Q,j⟩|Q|Q|Q:=h.zero67;exact yk 8 M Q;exact gk 0 s Q;exact ZbW 8 M V J E Q C F G O D A K I B
  exact ZbW 7 M V J E j C F G O D B re A K;exact ZbW 11 M d Q V J E C F O I D A B K;exact ZbW 1 M V Q J E F O re C G D B A K;exact ZbW 4 M V Q J E G C F O I D A B K;exact Zme 16 S d E F J C A n U W I YD R un
  have tf:4*(k-r+w)<= -32:=(by omega);obtain S|S:=ubS h.q.hp (by decide) (3);exact Zai 3 B tf YL o S;obtain M|M:=ubV hb0 (by decide) (-2);exact Zoz 21 uk V J E N C M A YL kz o f U;obtain R|⟨R,YD⟩:=h.cash67;obtain Q|⟨Q,j,YC,l,YT,YM⟩:=h.vCases;obtain P|P:=step53 k (0);obtain ⟨YE,g⟩|⟨YE,g⟩|⟨YE,g,YA,YK⟩|⟨YE,g,YA,YK⟩|⟨YE,g,YA,YK⟩|⟨YE,g,YA,YK⟩|⟨YE,g,YA,YK⟩:=h.ucJ;exact yk 8 R YE;obtain YN|YN:=ubS (show (a-a%2)%2=0 by omega) (by decide) (8);exact Zoz 13 o R V E YH M S N C A B YI P
  exact Zoz 13 o R V E YH M S N C A B YI P;exact Zap 18 B YH tf D YA g YI P;exact Zap 18 B YH tf D YA g YI P;exact Zap 18 B YH tf D YA g YI P;exact Zap 18 B YH tf D YA g YI P;exact Zap 18 B YH tf D YA g YI P;exact Zoz 22 R V J E N C M A S f P U Q;obtain P|⟨P,YF⟩:=h.neg hz;exact Zoz 19 J E N C tf A n YM P o kz U Q;exact Zoz 20 J E N C tf A n YM YF P o Q U;obtain Q|⟨Q,j,YC⟩:=h.fix;exact yk 6 R Q;exact Zhq 27 YC av E M uk J N C A S f R U j
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hb0 M O hw hf hp cost
  norm_num[ubJ] at lev
  subst H
  obtain ⟨s,f,m,Q,P,R,n,j,o,V,W,d,N,x⟩:=h.basics
  have A:=h.pay.pos
  have C:=h.q.he.1
  have I:=h.q.hi
  have J:=h.q.hL
  have K:=h.pay.pole.1
  have S:=h.so
  have U:=h.b0
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ef,gr,her,lf⟩:=h.outside M hw hf
  obtain ⟨cost,more⟩:=cost
  obtain ⟨D,B⟩|⟨D,B⟩:=cost
  obtain F|F:=hf;obtain E|E:=more (by omega);exact ZjU 3 S B E A J R V W F I U f K N C M;exact Zja 5 P D B E S Q A J O C U N I M;obtain E|E:=more (by omega);exact ZjU 4 S B D E A J R h.q.hv.1 I U K V W N C M;exact Zja 5 P D B E S Q A J O C U N I M;obtain F|F:=hf;exact Zja 4 P D S Q B A J O C U N F I M;exact ZnV 11 hw S F B A J U K N R O C f M I
 ·intro k r e w a H G c b v i p T u z L xT yT h lev W V hk hs hv hL hX cost
  norm_num[ubJ] at lev
  subst H
  obtain ⟨re,un,um,f,s,n,uk,ur,ue,d,o,ay,x,rb⟩:=h.basics
  have A:=h.pay.pos
  have B:=h.q.he.1
  have C:=h.pay.pole.1
  have D:=h.q.hi
  have E:=h.q.hc
  have P:=h.bi
  have j:=h.q.hv.1
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have rv:2*v<=r:=by have :=h.q.hv;have :=h.q.hr;by_cases t:v=1<;>[have :=hv t;skip]<;>omega
  obtain ⟨M,nu,lmu,xmu,nuq,rest,eqn⟩:=cost
  obtain J|J:=h.step W
  specialize eqn J;simp only[Mode53.spec,ubL,ubM] at eqn;obtain ⟨I,O⟩|⟨I,O,S,R⟩|⟨I,O,S,R⟩|⟨I,O,S⟩:=eqn;obtain F|F:=nu;exact ZjV 20 F hk hs P O A hL n j I E D C d o W B;exact ZnV 0 s f P O A hk hs V B hL E F I D W;obtain F|F:=nu;exact ZjV 21 F hk hs P R A O n j I E D C d o W B;exact ZnV 1 s f P R A hk hs V B O E F I D W;obtain F|F:=nu;exact ZjV 22 F hk hs P R A O n j I E D C d o W B;obtain Q|Q:=step53 k (4);exact ZnV 7 um hs f h.so V F hk R A O E I Q j W;obtain N|⟨N,YB⟩:=h.cash67
  obtain K|⟨K,m,l,YG,YF,g⟩:=h.vCases;exact ZoA 16 hk N h.so f R A F V O h.b0 E I B K W;obtain U|U:=ubS h.q.hp (by decide) (7);exact Zag 12 h.q.he.2 I F U h.q.hv.2 K W;exact Zja 0 hk h.so R A O h.b0 E C J U V K g D;obtain K|⟨K,m,l⟩:=h.fix;exact yk 6 N K;exact ZoA 14 hk h.so R A F V O h.b0 E I N B um m W;obtain F|F:=nu;exact ZjU 12 h.q.hs hk lmu F hs n rv P S A f J E C B D;obtain Q|⟨Q,YD⟩:=uca nuq;exact ZnV 2 s f P S A hk hs V B I E F Q D J;obtain N|⟨N,YB,YJ,YI,YH,YA⟩:=h.vCases
  obtain K|⟨K,m⟩:=h.cash67;obtain U|U:=ubS (show (a-a%2)%2=0 by omega) (by decide) (0);exact Zja 3 hk K h.q.hs f P S A I E B D h.q.hr J N;exact ZjU 15 K f P S A I hk hs E h.limit D U o B J N;exact Zja 2 hk h.q.hs P S A I E ur D h.q.hr K B J N;obtain K|K:=ubS h.q.hp (by decide) (0);exact gk 12 h.q.he.2 K rv N;exact Zja 1 hk h.so S A I h.b0 E C J K V N YA D
  have y:=rest (by omega);simp only[Mode53.spec,ubL,ubM] at y;obtain I|I:=nu;exact ZjU 13 h.q.hs y lmu hk I hs rv n P A D C x un J B;obtain F|⟨F,YE⟩:=uca nuq;exact ZoA 27 s f P y A hk hs V B lmu x I F J D;obtain Q|⟨Q,YD,YM,YL,YK,YC⟩:=h.vCases;exact ZoA 15 hk h.q.hs P y A F I x J ur D h.q.hr C B Q;obtain N|N:=ubS h.q.hp (by decide) (0);exact gk 12 h.q.he.2 N rv Q;exact ZoA 13 hk h.so y A F YE h.b0 x J C N V Q YC D
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hb0 high cost
  norm_num[ubJ] at lev
  subst H
  obtain ⟨re,un,um,x,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have A:=high.eq
  have B:=h.pay.pos
  have C:=h.q.hv.1
  have D:=h.q.hc
  have I:=h.q.he.1
  have J:=h.q.hL
  have K:=h.q.hi
  have R:=h.pay.pole.1
  have S:=h.b0
  have U:=h.bi
  have W:=high.w2
  have j:=h.q.he.2
  have m:=h.so
  have l:=h.q.hv.2
  have YD:=h.q.ha
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have hg:=high.hi
  have g:=high.src
  have hw:r+1<=w:=high.hw
  obtain ⟨lm,la,lb⟩:=h.peak high
  obtain ⟨rest,hb2,hb3,one,se⟩:=cost
  obtain F|⟨F,YB⟩|⟨F,YB⟩|⟨F,YB⟩:=h.bucket hg
  specialize one F;simp only[Main,Mode53.spec,ubL,ubM] at one;obtain ⟨E,P,M,YH⟩|⟨E,P,M⟩|⟨E,P,M⟩|⟨E,P⟩|⟨E,P,M,YH⟩|⟨E,P,M⟩|⟨E,P,M,_⟩|⟨E,P⟩:=one;exact Zaa 6 C YD E A m l hw S hg;exact Zaa 13 C YD E A m l hw S hg;exact ZjU 11 hw g m E A M B P av D R yn ya S hg C;obtain O|⟨O,f,YF,d,YR,Yj⟩:=h.vCases;obtain N|N:=ubS h.q.hp (by decide) (14);obtain Q|Q:=step53 i (0);exact ZjU 6 av E x la A N P B J D yn ya C S Q hg;exact ZjU 5 av E x la A P B J yn ya D hg S g C Q
  obtain Q|Q:=ubS (show (a-a%2)%2=0 by omega) (by decide) (0);exact ZjU 9 av x U P B J E D A Q ay K F O N I;obtain V|⟨V,YC⟩:=h.cash67;exact Ziy 24 E V m x P B J S D K F O N I;exact ZoA 10 E m av A P B J F S O D K N V I;obtain N|N:=ubS h.q.hp (by decide) (14);exact Zai 22 j E d A N f hg;exact ZnV 4 U P B J E D R A f Yj F N g O K;obtain O|O:=ubS h.q.hp (by decide) (12);exact ZoA 21 g m E O A YH B P D R S av hg C un;exact ZoA 23 av E A m x YH B P S D F g O I K;obtain O|O:=ubS h.q.hp (by decide) (11)
  obtain N|⟨N,s⟩:=h.cash67;obtain Q|Q:=ubS h.q.hp (by decide) (10);exact Zah 22 j E m S A Q l YD C hg;obtain V|⟨V,YC,YW,YP,YV,YU⟩:=h.vCases;obtain n|n:=step53 i (0);obtain o|o:=step53 e (0);exact Zan 11 C la E A YD S hg O n o;exact ZoA 12 E N x la A M B J D F U Q V S o;obtain ⟨o,YO⟩|o|⟨o,YO,YN,YS⟩|⟨o,YO,YN,YS⟩:=h.ueM high;exact yk 8 N o;exact ZnV 16 N x U M B J E D A o Q g C F n;exact Ziy 26 E N m x M B J S D Q g C F n;exact Zay 17 j E O m YN A S C hg;exact Zal 1 j E YP A O YC hg
  obtain Q|⟨Q,YA,YJ⟩:=h.fix;exact yk 6 N Q;obtain V|V:=ubS h.modT (by decide) (0);exact Zue 0 j E m S A O l av hg V N C;obtain n|n:=step53 i (0);exact ZjU 8 av E V la A O M B J D yn ya C S n hg;exact ZjU 7 av E V la A M B J yn ya D hg S g C n;obtain N|⟨N,s,YK,YE,Yf,YQ⟩:=h.vCases;obtain Q|Q:=ubS (show (a-a%2)%2=0 by omega) (by decide) (0);exact ZjU 10 av x U M B J E D A Q ay K F O N I;obtain V|⟨V,YC⟩:=h.cash67;obtain n|n:=step53 k (21);exact Ziy 27 E V x m O g M B J D F S n C
  exact Zja 6 V x U E M B J D F O n K N I;obtain n|⟨n,Ys,YT,Yo,Yn⟩:=h.uCases;exact Ziy 25 E m M B J S D V K F O N n I;obtain o|o:=ubS h.q.hp (by decide) (12);exact ZoA 22 g m E o A M B J D V C S um hg YT;exact ZoA 11 E YC A m M J D um V K S F C o I;exact ZnV 6 U M h.pay.floor J E D R A s YQ O g F N K;obtain ⟨O,f⟩|⟨O,f,YF,d⟩|⟨O,f,YF,d⟩|⟨O,f,YF,d,YR⟩|⟨O,f,YF,d,YR⟩:=h.ubv high;obtain N|⟨N,s⟩:=h.cash67;exact yk 6 O N;exact ZnV 10 W s f av E A lm U M P g K D I F;obtain N|N:=ubS h.q.hp (by decide) (10)
  obtain Q|Q:=step53 p (53);exact ZbP 4 j d N E f A Q l C F;exact ZjU 14 O x U M Q E P D W lm N j C hg yn ya;obtain Q|⟨Q,YA,YJ,YM,YL,YI⟩:=h.vCases;obtain V|V:=step53 p (79);exact ZoA 20 A O d x E f U g N M P V D Q F;exact ZoA 18 A O x E f U M V P D K F N Q I;exact ZnV 5 U M d P D R E YI A YA N g F Q K;obtain ⟨N,s⟩|N|⟨N,s,YK,YE⟩|⟨N,s,YK,YE⟩:=h.ueM high;exact yk 8 O N;obtain Q|⟨Q,YA,YJ,YM,YL,YI⟩:=h.vCases;exact ZnV 15 O x U M d P E A lm YD f K D F Q;exact Zag 10 j YF W K N Q
  obtain Q|⟨Q,YA,YJ,YM,YL,YI⟩:=h.vCases;exact ZoA 19 A O x YE E YK U M P D s f K F Q;exact yk 5 s YA;obtain Q|Q:=ubS h.q.hp (by decide) (12);obtain V|⟨V,YC,YW,YP,YV,YU⟩:=h.vCases;exact ZnV 14 O x U M YE P E A lm s f K D F V;exact yk 5 s YC;exact ZnV 12 O f x h.pay.floor A E high.w5 Q g U M P D F K;obtain N|⟨N,s,YK,YE,Yf,YQ⟩:=h.vCases;exact ZnV 17 O f x d E A lm U M P D g C I F;exact Zad 0 g W f s N;obtain N|N:=ubS h.q.hp (by decide) (15);obtain Q|⟨Q,YA,YJ,YM,YL,YI⟩:=h.vCases
  exact ZnV 17 O f x d E A lm U M P D g C I F;exact Zad 0 g W f YA Q;exact ZnV 13 O x U M d P A E high.w5 g K D N I F;obtain ⟨O,f⟩|O:=se F E;simp only at f;exact ZoA 24 av lm x h.pay.floor A E W U f J D g I F C;exact ZoA 25 av lm x h.pay.floor A O W U P J D g I F C
  have y:=rest (by omega);simp only[Mode53.spec,ubL,ubM] at y;exact ZnV 8 W m A lm av y B J S K R un YB F I
  have y:=rest (by omega);simp only[Mode53.spec,ubL,ubM] at y;obtain YG|⟨YG,Ym,Yx⟩|YG:=hb3 F;exact ZnV 3 YG m A y B J K av C S R cm I un F;obtain O|O:=ubS h.q.hp (by decide) (31);exact Zal 25 j lm O l C YD F;exact ZoA 17 A YG W lm av U y B x cm F Ym R I K;exact ZoA 26 av lm x h.pay.floor A YG W U y J cm g F I C
  have y:=rest (by omega);simp only[Mode53.spec,ubL,ubM] at y;exact ZnV 9 W m A lm av y B F J S K R un YB I
end ube.ubf
end
namespace uga.Frame
open FQ RationalRows ube.ubf
theorem xWP (z:wb9) (pay:∀ (d:Line53),ub6 .f 32 d -> 0<=T0 32 z d):xGL z:=by
 have h:=pay ⟨27914032,27751007,-31432090,7444423,18178763,-25623046,-2077501,0,7954695,45101974,580821,8050600,-13767944,0,1147396,0,305948⟩ ⟨by decide,by decide,by decide,zRJ⟩
 dsimp only [xGL,holds,coords,xGe,qval,coord]
 norm_num [Line53.total,Line53.offset] at h
 linear_combination (2:ℚ)/1*h
end uga.Frame
section
namespace ube.ubf
theorem zZ0:EvenRules53 512 ⟨112017260,74678340,-114472911,32573815,24662766,-57236440,-32702201,4019754,8043243,10,0,-6029625,96208,0,0,0,0⟩:=by
 constructor
 ·intro k r e w a H c b v i p T u h lev hb0 hz cost
  norm_num[ubJ] at lev
  subst H
  obtain ⟨re,P,um,N,g,av,uk,l,ue,j,d,S,cm,rb⟩:=h.basics
  have A:=h.q.hi
  have B:=h.q.hc
  have C:=h.q.he.2
  have E:=h.bi
  have J:=h.q.hv.1
  have L:=h.q.he.1
  have V:=h.so
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨n,s,M,kz,o,U,ar⟩:=h.noG hz
  obtain K|K|K:=cost
  obtain F|⟨F,Q,f,W,YA,x⟩:=h.vCases;obtain ⟨R,I⟩|⟨R,I⟩|⟨R,I,O,m⟩|⟨R,I,O,m⟩|⟨R,I,O,m⟩|⟨R,I,O,m⟩|⟨R,I,O,m⟩:=h.ucJ;exact Zbr 23 J V j uk M K U R S B E A;obtain D|D:=ubS h.q.hp (by decide) (0);exact Zbr 27 h.q.hs j K M D N P B E A J;exact Zbr 18 K I V N P S B E F D C A;obtain D|D:=ubS h.q.hp (by decide) (0);exact Zab 21 C O D K I;obtain G|G:=ubS (show (a-a%2)%2=0 by omega) (by decide) (1);exact Zbr 20 I K D N P B U E A G S F;exact Zbr 17 K G V N P B E D A F C;obtain D|D:=ubS h.q.hp (by decide) (0)
  exact Zab 21 C O D K I;obtain G|G:=ubS (show (a-a%2)%2=0 by omega) (by decide) (1);exact Zbr 20 I K D N P B U E A G S F;exact Zbr 26 G N P B V M D F C E A;obtain D|D:=ubS h.q.hp (by decide) (0);exact Zab 21 C O D K I;obtain G|G:=ubS (show (a-a%2)%2=0 by omega) (by decide) (1);exact Zbr 20 I K D N P B U E A G S F;exact Zbr 17 K G V N P B E D A F C;obtain D|D:=ubS h.q.hp (by decide) (0);exact Zab 21 C O D K I;obtain G|G:=ubS (show (a-a%2)%2=0 by omega) (by decide) (1)
  exact Zbr 20 I K D N P B U E A G S F;exact Zbr 17 K G V N P B E D A F C;obtain D|D:=ubS h.q.hp (by decide) (0);exact Zab 21 C O D K I;obtain G|G:=ubS (show (a-a%2)%2=0 by omega) (by decide) (1);exact Zbr 20 I K D N P B U E A G S F;exact Zbr 21 I V M N P G d B F C E A;exact ZcD 0 x j h.pay.pole.1 B K V E n kz F A;obtain ⟨F,Q⟩|⟨F,Q⟩|⟨F,Q,f,W⟩|⟨F,Q,f,W⟩|⟨F,Q,f,W⟩|⟨F,Q,f,W⟩|⟨F,Q,f,W⟩:=h.ucJ;exact Zbr 24 L j hz.hw l M K U F S B E A;exact Zbr 19 s K Q h.limit N S B E n g P A;exact Zbr 25 L J j M K U N P S B E A
  exact Zbr 25 L J j M K U N P S B E A;exact Zbr 25 L J j M K U N P S B E A;exact Zbr 25 L J j M K U N P S B E A;exact Zbr 25 L J j M K U N P S B E A;exact Zbr 22 o N j K V h.pay.pole.1 B E n C A
 ·intro k r e w a H G c b v i p T u h lev hb0 K s hw
  norm_num[ubJ] at lev
  subst H
  obtain ⟨n,J,j,Q,N,g,m,f,R,I,W,d,x,o⟩:=h.basics
  have A:=h.pay.pole.1
  have C:=h.q.he.2
  have D:=h.q.hi
  have E:=h.q.hc
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain L|L:=ubV hb0 (by decide) (0)
  obtain F|F:=step53 k (1);obtain B|B:=ubV hb0 (by decide) (-1);exact ZtQ 15 I K A E B h.so h.bi h.q.hK D C N J;obtain M|⟨M,V,P,O,U,S⟩:=h.vCases;exact ZtQ 18 L I h.so K Q E h.bi R D J M C;exact gk 11 F B O P;obtain B|B:=ubS h.q.hp (by decide) (0);exact ZtQ 16 I K A E L B C h.bi F D N J;exact ZtQ 17 L I h.so K A E h.bi B D N J C;exact ZtQ 14 h.so I L hw K A E h.bi D C N J
 ·intro k r e w a H G c b v i p T u h lev hb0 high
  norm_num[ubJ] at lev
  subst H
  obtain ⟨re,un,um,P,uv,av,uk,ur,ue,S,x,n,Q,rb⟩:=h.basics
  have A:=h.pay.pole.1
  have B:=h.q.he.2
  have C:=high.eq
  have D:=h.q.hi
  have F:=h.bi
  have N:=h.so
  have V:=h.q.hv.2
  have m:=high.w2
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have s:=high.hi
  have o:=high.src
  have hw:r+1<=w:=high.hw
  obtain ⟨W,la,lb⟩:=h.peak high.toHigh53
  obtain j|j:=ubV hb0 (by decide) (2)
  exact ZtQ 4 C P la j N F A n Q s o D B;obtain I|⟨I,O,l,g,d,R⟩:=h.vCases;obtain E|⟨E,K⟩|⟨E,K⟩|⟨E,K⟩:=h.bucket s;obtain J|J:=ubS h.q.hp (by decide) (170);exact ZtQ 20 P A S h.q.hc j F W C h.q.ha E J B I;exact ZtQ 22 P A n C h.q.hc j high.w5 J B F D E I;exact ZtQ 11 W P S C la N A K E F D B I;obtain J|J:=ubV hb0 (by decide) (7);exact ZtQ 5 C P S la J N A F Q D I E B;obtain M|M:=ubS h.q.hp (by decide) (511);exact Zaj 4 B W M V h.q.hv.1 h.q.ha E
  obtain U|U:=ubS (show (a-a%2)%2=0 by omega) (by decide) (0);obtain L|L:=step53 e (0);exact ZtQ 12 W P S C la N A Q E F o D L;exact ZtQ 21 P A Q J F C U n M L D I E;obtain L|L:=ubV hb0 (by decide) (8);obtain f|f:=ubS h.q.hp (by decide) (512);exact ZtQ 10 W P N A Q L h.q.hv.1 C U x f B E;exact ZtQ 19 L P C N Q E A n F I f B D;exact ZtQ 23 high.w5 P U L C W A F D Q B E I;exact ZtQ 13 W P S C la N A Q K F D B I;obtain E|⟨E,K⟩|⟨E,K⟩|⟨E,K⟩:=h.bucket s;exact ZtQ 9 C R j m A S h.q.hc F D O B I E
  exact ZtQ 6 C R N m A S O K E I F D B;obtain J|J:=ubV hb0 (by decide) (7);exact ZtQ 8 C R J N A S F Q O V E D B;obtain M|M:=ubS h.q.hp (by decide) (512);exact Zch 7 B V m C O M E I;exact ZtQ 24 R A S Q J C M o V F O E D;exact ZtQ 7 C R N m A S O Q K I F D B
end ube.ubf
end
namespace uga.Frame
open FQ RationalRows ube.ubf
theorem FR4 (z:wb9) (pay:∀ (d:Line53),ub6 .even 512 d -> 0<=T0 512 z d):jjI z:=by
 have h:=pay ⟨112017260,74678340,-114472911,32573815,24662766,-57236440,-32702201,4019754,8043243,10,0,-6029625,96208,0,0,0,0⟩ ⟨by decide,by decide,by decide,⟨by decide,by decide,zZ0⟩⟩
 dsimp only [jjI,holds,coords,jvw,qval,coord]
 norm_num [Line53.total,Line53.offset] at h
 linear_combination (2:ℚ)/1*h
end uga.Frame
section
namespace ube.ubf
theorem zQ9:EvenRules53 128 ⟨129474489,82216842,-40509953,55847816,40270764,-16294890,-54771017,-4235240,13423575,10863287,0,8470488,120,0,0,0,0⟩:=by
 constructor
 ·intro k r e w a H c b v i p T u h lev hb0 hz cost
  norm_num[ubJ] at lev
  subst H
  obtain ⟨P,J,f,V,U,g,j,W,m,S,K,d,s,n⟩:=h.basics
  have A:=h.pay.pole.1
  have B:=h.q.hv.1
  have C:=h.q.hc
  have D:=h.limit
  have N:=h.so
  have O:=h.bi
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨M,R,F,o,Q,x,l⟩:=h.noG hz
  obtain E|E|E:=cost
  obtain L|L:=ubS h.q.hp (by decide) (9);obtain I|I:=ubS (show (a-a%2)%2=0 by omega) (by decide) (0);exact ZcD 4 F E A I P N hz.hw O C J B;obtain G|G:=step53 i (0);exact ZcD 3 E A F N D I O G K C J B;exact ZcD 2 E A N D K O C h.q.hr M G J B;exact ZcD 1 E A N D L h.q.he.2 O h.b0 K C J B;exact ZcD 5 F E A D N hz.hw M O K C J B;exact ZcD 6 A D E N O h.q.hK M h.q.he.2 K C J B
 ·intro k r e w a H G c b v i p T u h lev hb0 D J hw
  norm_num[ubJ] at lev
  subst H
  obtain ⟨I,C,P,N,M,W,Q,O,R,L,F,V,U,S⟩:=h.basics
  have A:=h.pay.pole.1
  have K:=h.q.hv.1
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain E|E:=ubV hb0 (by decide) (0)
  obtain B|B:=ubS (show (a-a%2)%2=0 by omega) (by decide) (0);exact Zgo 18 A D B h.so h.bi hw J I h.q.hr h.q.hc C K;exact Zgo 14 h.b0 E A D h.so I h.bi h.limit B F h.q.hc C K;exact Zgo 19 E A D h.limit h.so hw F h.q.hc h.bi J h.q.he.2 C K
 ·intro k r e w a H G c b v i p T u h lev hb0 high
  norm_num[ubJ] at lev
  subst H
  obtain ⟨re,M,l,V,d,av,uk,g,ue,x,O,ay,W,rb⟩:=h.basics
  have A:=high.eq
  have B:=h.q.hv.1
  have F:=h.bi
  have I:=h.q.he.1
  have J:=h.pay.pole.1
  have N:=h.so
  have R:=high.toHigh53
  have f:=h.q.he.2
  have j:=h.q.hi
  have m:=h.q.hc
  have o:=high.w5
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have s:=high.hi
  have Q:=high.src
  have hw:r+1<=w:=high.hw
  obtain ⟨P,la,lb⟩:=h.peak R
  obtain S|S:=ubV hb0 (by decide) (2)
  obtain C|C:=ubS h.q.hp (by decide) (50);exact Zar 22 f h.b0 N S A C h.q.hv.2 h.q.ha B s;obtain E|E:=ubS (show (a-a%2)%2=0 by omega) (by decide) (0);exact Zgo 15 I A J E la S N Q h.b0 M W s B;exact Zgo 5 A J S N F Q f E M O W s B;obtain C|⟨C,U⟩|⟨C,U⟩|⟨C,U⟩:=h.bucket s;obtain ⟨E,D⟩|⟨E,D,K,L⟩|⟨E,D,K,L⟩|⟨E,D,K,L,n⟩|⟨E,D,K,L,n⟩:=h.ubv R;exact Zgo 16 I P E A S o Q F j O m M C;exact Zgo 20 high.w2 P V K S D A O m F j M C;exact Zgo 7 P D V A S o Q F j O m M C;exact Zgo 17 I P V A S o Q F j O m M C
  exact Zgo 17 I P V A S o Q F j O m M C;exact Zgo 12 Q la J N F P A h.q.ha O U C M B;obtain ⟨E,D⟩|⟨E,D,K,L⟩|⟨E,D,K,L⟩|⟨E,D,K,L,n⟩|⟨E,D,K,L,n⟩:=h.ubv R;exact Zgo 8 P E A la N F Q I O W C M B;exact Zgo 13 la D V P A high.w2 N F O W C M B;exact Zgo 9 P V A la N F D f O W C M B;exact Zgo 11 P D V A N F Q f O W C M B;exact Zgo 10 P D V A N F Q h.q.hv.2 O W C M B;exact Zgo 6 P J A la N F Q I O W U M B
end ube.ubf
end
namespace uga.Frame
open FQ RationalRows ube.ubf
theorem xWJ (z:wb9) (pay:∀ (d:Line53),ub6 .even 128 d -> 0<=T0 128 z d):xCH z:=by
 have h:=pay ⟨129474489,82216842,-40509953,55847816,40270764,-16294890,-54771017,-4235240,13423575,10863287,0,8470488,120,0,0,0,0⟩ ⟨by decide,by decide,by decide,⟨by decide,by decide,zQ9⟩⟩
 dsimp only [xCH,holds,coords,xA3,qval,coord]
 norm_num [Line53.total,Line53.offset] at h
 linear_combination (2:ℚ)/1*h
end uga.Frame
section
namespace ube.ubf
theorem zPW:EvenRules53 32 ⟨23945338,12294182,-40779024,12256247,8133390,-13278865,-11688638,0,2987760,21246234,0,8963254,120,0,0,0,0⟩:=by
 constructor
 ·intro k r e w a H c b v i p T u h lev hb0 hz cost
  norm_num[ubJ] at lev
  subst H
  obtain ⟨g,O,um,W,uv,av,uk,ur,ue,yn,j,s,cm,rb⟩:=h.basics
  have A:=h.pay.pole.1
  have B:=h.q.hc
  have D:=h.q.he.2
  have E:=h.bi
  have K:=h.q.hv.1
  have M:=h.so
  have V:=h.q.hi
  have x:=h.q.hv.2
  have d:=h.q.he.1
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨S,m,f,n,YA,l,ar⟩:=h.noG hz
  obtain L|L|L:=cost
  obtain I|⟨I,P,YD,YC,o,YB⟩:=h.vCases;obtain ⟨J,F⟩|⟨J,F⟩|⟨J,F,G,R⟩|⟨J,F,G,R⟩|⟨J,F,G,R⟩|⟨J,F,G,R⟩|⟨J,F,G,R⟩:=h.ucJ;exact Zhv 9 L I M f g S E B O J;obtain C|C:=ubS h.q.hp (by decide) (0);obtain Q|Q:=ubS (show (a-a%2)%2=0 by omega) (by decide) (0);obtain N|N:=step53 i (0);exact Zhv 11 B L f K C h.q.hr E W N O;obtain U|U:=step53 k (-1);exact Zhv 10 M L B O S N h.q.hr A U K;exact Zhv 12 B O L C E A S x U N;obtain N|N:=step53 i (0);exact ZtZ 13 B L f C h.limit Q j K E W N O
  obtain U|U:=step53 k (-1);exact Zhv 10 M L B O S N h.q.hr A U K;exact Zhv 12 B O L C E A S x U N;obtain Q|Q:=ubS (show (a-a%2)%2=0 by omega) (by decide) (2);exact ZtZ 15 F M f C E S Q s I B W O;obtain N|N:=ubS (show (a-a%2)%2=0 by omega) (by decide) (3);exact Zhv 8 L M B E S C D I W O;exact ZtZ 11 L M h.limit N j B E S I D W O;obtain C|C:=ubS h.q.hp (by decide) (0);exact Zab 21 D G C L F;exact Zhv 8 L M B E S C D I W O;obtain C|C:=ubS h.q.hp (by decide) (0);exact Zab 21 D G C L F
  exact Zhv 8 L M B E S C D I W O;obtain C|C:=ubS h.q.hp (by decide) (0);exact Zab 21 D G C L F;exact Zhv 8 L M B E S C D I W O;obtain C|C:=ubS h.q.hp (by decide) (0);exact Zab 21 D G C L F;exact Zhv 8 L M B E S C D I W O;obtain C|C:=ubS (show (a-a%2)%2=0 by omega) (by decide) (1);obtain Q|Q:=ubS h.q.hp (by decide) (0);exact Zab 21 D G Q L F;exact ZtZ 14 E M l L G Q B W C s O I;exact ZtZ 12 F L M E S K B C j D W O;obtain ⟨J,F⟩|⟨J,F⟩|⟨J,F,G,R⟩|⟨J,F,G,R⟩|⟨J,F,G,R⟩|⟨J,F,G,R⟩|⟨J,F,G,R⟩:=h.ucJ;exact yk 8 o J
  exact ZtW 6 F L B E V A m d P I O;obtain C|C:=ubS (show (a-a%2)%2=0 by omega) (by decide) (0);exact ZtW 4 G L P B E S n V O A I;exact Zac 3 j C P;obtain C|C:=ubS (show (a-a%2)%2=0 by omega) (by decide) (0);exact ZtW 5 E n V G m d B A I P O;exact Zac 3 j C P;obtain C|C:=ubS (show (a-a%2)%2=0 by omega) (by decide) (0);exact ZtW 4 G L P B E S n V O A I;exact Zac 3 j C P;obtain C|C:=ubS (show (a-a%2)%2=0 by omega) (by decide) (0);exact ZtW 4 G L P B E S n V O A I;exact Zac 3 j C P
  obtain C|C:=ubS (show (a-a%2)%2=0 by omega) (by decide) (0);exact ZtW 5 E n V G m d B A I P O;exact Zac 3 j C P;exact Zhv 14 hz.hw f L M B O E x K A;exact Zhv 13 B L M O E n S D K A
 ·intro k r e w a H G c b v i p T u h lev hb0 I M hw
  norm_num[ubJ] at lev
  subst H
  obtain ⟨f,F,d,s,o,av,g,x,l,n,S,ay,cm,rb⟩:=h.basics
  have A:=h.pay.pole.1
  have B:=h.q.hc
  have J:=h.q.hi
  have Q:=h.so
  have R:=h.bi
  have U:=h.q.hv.2
  have V:=h.q.hv.1
  have W:=h.q.he.1
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain L|L:=ubV hb0 (by decide) (0)
  obtain K|⟨K,P,O,N,m,j⟩:=h.vCases;obtain D|D:=step53 k (0);obtain C|C:=step53 i (0);obtain E|E:=ubS (show (a-a%2)%2=0 by omega) (by decide) (0);exact Zrj 10 I Q h.b0 B F W V h.q.hr A D C;exact ZcQ 13 I Q h.b0 B h.limit F E S W V A D C;exact Zrj 15 L I Q B f M V R F A C;exact Zrj 13 I B L Q F W R J A D K;obtain D|D:=ubS (show (a-a%2)%2=0 by omega) (by decide) (0);obtain C|C:=step53 k (1);exact Zrj 11 I B F M O R A N C U J;obtain E|E:=ubS h.q.hp (by decide) (0);exact Zrj 12 I B F L E M R A C U J
  exact Zrj 14 L I Q B R F E M K J A;exact Zac 3 S D P;exact Zrj 9 Q I L hw B F R M A U J
 ·intro k r e w a H G c b v i p T u h lev hb0 high
  norm_num[ubJ] at lev
  subst H
  obtain ⟨re,P,um,ut,uv,av,uk,ur,ue,yn,s,g,o,rb⟩:=h.basics
  have A:=h.pay.pole.1
  have B:=high.eq
  have C:=h.q.he.1
  have D:=h.q.hc
  have E:=h.bi
  have J:=h.q.hi
  have K:=high.w5
  have R:=h.q.hv.1
  have V:=high.step66
  have f:=h.so
  have n:=high.w2
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have x:=high.hi
  have U:=high.src
  have hw:r+1<=w:=high.hw
  obtain ⟨d,la,lb⟩:=h.peak high.toHigh53
  obtain S|S:=ubV hb0 (by decide) (2)
  obtain I|I:=ubS (show (a-a%2)%2=0 by omega) (by decide) (0);obtain F|F:=ubS h.q.hp (by decide) (12);exact ZdS 10 la f S U F B R h.q.ha P o A x;obtain O|⟨O,YH,YG,YF,YE,YD⟩:=h.vCases;obtain Q|Q:=step53 k (19);exact Zrj 8 f h.b0 P o x F U C A Q R;exact ZcQ 16 o B S f I g P C E J A Q O;exact Zrj 16 S f E P o x F U O J A;obtain F|⟨F,j,YC,YB,YA,l⟩:=h.vCases;exact ZcQ 5 B S f E U R C I s o P A x;exact Zac 3 s I j;obtain I|⟨I,m⟩|⟨I,m⟩|⟨I,m⟩:=h.bucket x;obtain F|⟨F,j,YC,YB,YA,l⟩:=h.vCases
  obtain O|O:=ubS h.q.hp (by decide) (11);obtain Q|Q:=ubS (show (a-a%2)%2=0 by omega) (by decide) (1);obtain N|N:=step53 i (0);obtain L|L|L:=V (0) J C A;obtain M|M:=ubS h.q.hp (by decide) (10);exact Zab 18 h.q.he.2 d M h.q.ha N x;obtain W|W:=ubS (show (a-a%2)%2=0 by omega) (by decide) (0);exact ZcQ 12 D P S E h.b0 A B W g M C I F;exact ZcQ 9 d S L B O D P W s E I N F;obtain M|M:=ubS h.q.hp (by decide) (10);exact Zab 18 h.q.he.2 d M h.q.ha N x;exact ZdS 13 D S E h.b0 A B M C av I L P
  exact Zac 14 g Q L;exact ZcQ 15 S B d Q g D P E A U h.q.hv.2 I N;exact ZcQ 10 d S K O E U D P Q s A I F;obtain Q|Q|Q:=V (10) J C A;obtain N|N:=ubS (show (a-a%2)%2=0 by omega) (by decide) (3);obtain L|L:=step53 i (0);exact Zrj 18 S Q K O D P C E I L F;exact ZcQ 11 D P S B O U R E A N g I L;exact ZcQ 7 B Q S K E U N s D P A I F;obtain N|N|N:=V (1) J C A;obtain L|L:=ubS (show (a-a%2)%2=0 by omega) (by decide) (3);obtain M|M:=ubS (show (a-a%2)%2=0 by omega) (by decide) (2)
  exact ZcQ 8 B S N O E U A D P M g I F;obtain W|W:=step53 i (0);exact ZcQ 14 K S N B M s D P C E I W F;exact ZcQ 11 D P S B O U R E A L g I W;exact ZcQ 7 B N S K E U L s D P A I F;exact ZdS 11 D P S E J A B N O C I F;obtain L|L:=ubS h.q.hp (by decide) (12);exact Zch 20 h.q.he.2 K B L h.q.hv.2 R x N;obtain M|M|M:=V (2) J C A;exact Zrj 17 M S K L E U D P A I F;exact ZdS 12 D P S E J A B M L C I F;exact ZdS 5 B S K M D P E U C A I F;exact ZdS 14 K B f D E U C P I Q A F;exact ZdS 6 B S n D P U E J A j I F
  obtain F|F:=ubV hb0 (by decide) (5);exact ZcQ 6 B F f E U R C yn s m P A I;exact Zrj 19 n F K P m E A I U h.q.hv.2 J;obtain F|⟨F,j,YC,YB,YA,l⟩:=h.vCases;exact ZdS 9 d B n f E U F o I C P A;obtain O|O:=ubV hb0 (by decide) (7);exact ZdS 4 B O f E U J o F j P A I;exact ZdS 7 B O n P o U E J A I j F;exact ZdS 8 d B n f E U J o m C P A
end ube.ubf
end
namespace uga.Frame
open FQ RationalRows ube.ubf
theorem Fi4 (z:wb9) (pay:∀ (d:Line53),ub6 .even 32 d -> 0<=T0 32 z d):jBN z:=by
 have h:=pay ⟨23945338,12294182,-40779024,12256247,8133390,-13278865,-11688638,0,2987760,21246234,0,8963254,120,0,0,0,0⟩ ⟨by decide,by decide,by decide,⟨by decide,by decide,zPW⟩⟩
 dsimp only [jBN,holds,coords,jhE,qval,coord]
 norm_num [Line53.total,Line53.offset] at h
 linear_combination (2:ℚ)/1*h
end uga.Frame
section
namespace ube.ubf
theorem zQi:MixRules62 .aux 512 ⟨163554027,155528756,-245700226,57958453,64891785,-122850098,-16583869,0,47452006,368550379,0,28526331,-53486578,15156711,3396994,0,283092⟩ 2490058:=by
 constructor
 ·intro k r e w a H c b v i p T u z L xT yT yW h lev hb0 hz cost mix
  norm_num[ubJ] at lev
  subst H
  obtain ⟨re,f,um,s,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have B:=h.pay.pole.1
  have C:=h.q.hc
  have E:=h.q.hi
  have F:=h.q.he.1
  have I:=h.bi
  have J:=h.cz
  have M:=h.q.hL
  have N:=h.q.he.2
  have m:=h.q.hv.2
  have n:=h.q.hr
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ez,V,P,kz,x,az,ar⟩:=h.noG hz
  simp only[Zero,ubq,auxSpec] at mix
  change Zero45 _ _ _ _ _ at cost
  obtain ⟨A,D,YB,O⟩|⟨A,D⟩|⟨A,D⟩|⟨A,D⟩|⟨A,D⟩:=cost
  obtain ⟨W,K,j,R⟩|⟨W,K,j,R,YA⟩:=uqn (mix) A (by decide);obtain G|⟨G,l,YH,YG,YF,YE⟩:=h.vCases;obtain ⟨S,Q⟩|⟨S,Q⟩|⟨S,Q,U,o⟩|⟨S,Q,U,o⟩|⟨S,Q,U,o⟩|⟨S,Q,U,o⟩|⟨S,Q,U,o⟩:=h.ucJ;exact Zjr 23 h.q.hs f ue A P O D R I J E S C G;obtain g|g:=step53 i (0);exact Zjr 22 h.q.hs A P re O D R J s f C I h.b0 G;obtain d|d:=step53 k (-1);exact Zjr 16 O D R h.so h.b0 J B uk d C ez m n g;exact Zjr 18 O D R I J s f A C n ez m d g;exact ZaK 20 A Q U P O D R I J s f C N E G;exact ZaK 20 A Q U P O D R I J s f C N E G
  exact ZaK 20 A Q U P O D R I J s f C N E G;exact ZaK 20 A Q U P O D R I J s f C N E G;exact ZaK 20 A Q U P O D R I J s f C N E G;exact Zjr 17 O D R I J A B C V f ez kz G E;exact Zjr 9 ue V kz P A O D YA I R B C f E;obtain ⟨W,K⟩|⟨W,K,j⟩:=uhz (mix) A (by decide);obtain G|⟨G,l⟩|G:=h.noGPay;exact Zae 10 F A G az h.so hz.hw h.b0 m h.q.hv.1;exact Zjr 13 F n A P V D M K I J G C f E;obtain S|⟨S,Q,U,o,YD,YC⟩:=h.vCases;exact Zjr 7 A ue P F D M K I J E B C S;exact Zjr 11 F A P V S D M K I J B C f E
  exact Zjr 12 F n A P V D M j I K B C f E
  obtain ⟨W,K⟩:=ugc (mix) A (by decide);obtain G|⟨G,l⟩|G:=h.noGPay;exact Zae 15 F A G az h.so hz.hw h.b0 m h.q.hv.1;exact Zjr 14 F n A P V D M K I J G C f E;exact Zjr 8 ue A P V F D M K I J B C f E
  obtain ⟨W,K⟩:=ugT (mix) A (by decide);obtain G|⟨G,l⟩|G:=h.noGPay;exact Zaq 16 F A G az h.so hz.hw h.b0 m h.q.hv.1;exact Zjr 15 F n A P V D M K I J G C f E;exact Zjr 10 ue A P V F D M K I J B C f E;obtain ⟨W,K,j⟩|⟨W,K,j⟩|⟨W,K⟩:=uqo (mix) A (by decide);exact Zjr 21 D M j I s B J A x kz ez N C E;exact Zjr 20 D M j I s B A K x kz ez N C E;exact Zjr 19 D M K I s B J W x kz ez N C E
 ·intro k r e w a H G c b v i p T u z L xT yT yW h lev hb0 P Q hw hf hp cost mix
  norm_num[ubJ] at lev
  subst H
  obtain ⟨g,W,x,S,o,f,j,s,d,m,n,ay,R,l⟩:=h.basics
  have A:=h.pay.pole.1
  have C:=h.q.he.1
  have E:=h.q.hi
  have I:=h.q.hL
  have O:=h.cz
  have U:=h.so
  have V:=h.b0
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ef,gr,her,lf⟩:=h.outside P hw hf
  obtain ⟨cost,more⟩:=cost
  simp only[ubq,auxSpec] at mix
  obtain ⟨B,D⟩|⟨B,D⟩|⟨B,D,M⟩|⟨B,D,M⟩|⟨B,D⟩:=cost
  obtain ⟨J,F⟩|⟨J,F,N⟩:=ulh (ucN mix hp) B (by decide);obtain K|K:=hf;exact ZlK 16 D I F U V j S O A Q C R K P E;exact Zoy 15 B D U K I F O V A f R Q E W P C;obtain K|K:=hf;exact ZlK 17 J D U N I S A V O R K Q C E P;exact Zoy 16 B D U K I N O V A f R Q E W P C
  obtain ⟨J,F,N⟩:=uet (ucN mix hp) B (by decide);exact ZlK 10 B U D N I S A V O R gr P Q C E;obtain ⟨J,F,N⟩|⟨J,F⟩:=umh (ucN mix hp) B (by decide);exact ZlK 23 B M U N S A F V O R gr P Q C E;exact ZlK 20 C Q M I F h.bi S A O J R hw gr P E
  obtain ⟨J,F⟩:=uqh (ucN mix hp) B (by decide);exact ZlK 19 C Q M I F h.bi S A O B R hw gr P E
  obtain ⟨J,F⟩:=uqi (ucN mix hp) B (by decide);exact ZlK 18 C Q D I F h.bi S A O B R hw gr P E
 ·intro k r e w a H G c b v i p T u z L xT yT yW h lev Q O hk hs hv hL hX cost mix
  norm_num[ubJ] at lev
  subst H
  obtain ⟨g,n,s,P,o,m,x,f,d,V,W,ay,j,l⟩:=h.basics
  have A:=h.pay.pole.1
  have B:=h.q.he.1
  have C:=h.q.hi
  have D:=h.q.hc
  have I:=h.cz
  have J:=h.so
  have K:=h.b0
  have S:=h.q.hr
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have rv:2*v<=r:=by have :=h.q.hv;have :=S;by_cases t:v=1<;>[have :=hv t;skip]<;>omega
  obtain ⟨M,nu,lmu,xmu,nuq,rest,eqn⟩:=cost
  obtain ⟨R,nu2,lmu2,xmu2,nuq2,rest2,eqn2⟩:=mix
  obtain ⟨U67,nu,lmu,xmu,nuq,um67,ur67⟩:=uq7 nu lmu xmu nuq nu2 lmu2 xmu2 nuq2
  obtain F|F:=h.step Q
  specialize eqn F;simp only[Mode53.spec,ubL,ubM] at eqn;specialize eqn2 F;simp only[ubq,auxSpec] at eqn2;obtain ⟨⟨wx0,wx1⟩,⟨wx2,wx3⟩⟩|⟨⟨wx0,wx1,wx2,wx3⟩,⟨wx4,wx5,wx6,wx7⟩⟩|⟨⟨wx0,wx1,wx2,wx3⟩,⟨wx4,wx5,wx6,wx7⟩⟩|⟨⟨wx0,wx1,wx2⟩,⟨wx3,wx4,wx5⟩⟩:=u1e eqn eqn2 um67 ur67 (by decide);obtain E|E:=nu;obtain N|N:=ubS h.q.hp (by decide) (268);exact Zpl 2 O J hk E N wx1 hL wx3 P A I D wx0 h.q.hv.1 K V W Q;exact ZlK 14 hk J wx1 wx3 P A hL K I D F N O B C;exact Zoy 3 hk J wx1 wx3 P A hL K I E wx0 D O B C Q
  obtain E|E:=nu;exact Zpl 3 E hk J wx3 wx1 wx7 P A I wx0 K D V W Q O C B;exact Zoy 4 hk J wx3 wx7 P A wx1 K I E wx0 D O B C Q;obtain E|E:=nu;exact Zpl 4 E hk J wx3 wx1 wx7 P A I wx0 K D V W Q O C B;obtain N|N:=step53 k (85);exact Zoy 10 J hk E O wx3 wx1 wx7 P A I D K wx0 Q N h.q.hv.1;exact Zoy 14 B O wx3 wx1 wx7 h.bi P A I hk E wx0 D Q N C;obtain E|E:=nu;exact Zpm 20 hk lmu E J wx2 m f wx5 I K A F D S O B C;exact ZlK 15 hk J wx2 wx5 wx0 K I A f D S F O B C
  have y:=rest (by omega);simp only[Mode53.spec,ubL,ubM] at y
  have y2:=rest2 (by omega);simp only[ubq,auxSpec] at y2
  have y71:-1536+3*U67<=yT:=Zaf 4 y um67
  have w71:-2048+2*U67<=yW:=Zaf 2 y2 ur67;obtain U|U:=nu;exact Zpm 22 y71 w71 lmu U J hs S K I A m n j O F C B;exact Zoy 2 hk J y71 w71 lmu U K I f S A j F O B C
 ·intro k r e w a H G c b v i p T u z L xT yT yW h lev hb0 high cost restY mainY _
  norm_num[ubJ] at lev
  subst H
  obtain ⟨re,d,um,o,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have B:=h.pay.pole.1
  have C:=high.eq
  have D:=h.q.hc
  have E:=h.q.he.1
  have K:=h.q.hi
  have M:=h.q.hv.1
  have N:=h.cz
  have O:=h.q.hL
  have U:=high.w2
  have V:=h.b0
  have f:=h.bi
  have n:=h.so
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have g:=high.hi
  have m:=high.src
  have hw:r+1<=w:=high.hw
  obtain ⟨lm,la,lb⟩:=h.peak high
  obtain ⟨rest,hb2,hb3,one,se⟩:=cost
  obtain F|⟨F,x⟩|⟨F,x⟩|⟨F,x⟩:=h.bucket g
  specialize one F;simp only[Main,Mode53.spec,ubL,ubM] at one
  have extra:=mainY F;simp only[Main,ubq,auxSpec] at extra;obtain ⟨A,I,J,YA⟩|⟨A,I,J⟩|⟨A,I,J⟩|⟨A,I⟩|⟨A,I,J,YA⟩|⟨A,I,J⟩|⟨A,I,J,_⟩|⟨A,I⟩:=one
  obtain ⟨s,j,P,YC⟩:=wcn (extra) A (by decide);exact Zaa 10 M h.q.ha A C n h.q.hv.2 hw V g
  obtain ⟨s,j,P⟩:=wco (extra) A (by decide);exact Zaa 17 M h.q.ha A C n h.q.hv.2 hw V g
  obtain ⟨s,j,P⟩:=uqj (extra) A (by decide);exact Zoy 13 la av m n A C hw J P I N B D g V M
  obtain ⟨s,j⟩:=uqk (extra) A (by decide);obtain R|R:=ubS h.q.hp (by decide) (230);exact Zoy 0 A la m C R I O j N B D av V d g M;exact ZlK 11 A n I j O o B V N D F R m E K
  obtain ⟨s,j,P,YC⟩:=uql (extra) A (by decide);exact Zoy 9 n A C la av YA YC I N B g D m K V E
  obtain ⟨s,j,P⟩:=uqm (extra) A (by decide);obtain R|R:=ubS h.q.hp (by decide) (179);obtain Q|Q:=step53 i (0);obtain S|S:=step53 e (0);exact Zan 5 M n A V C h.q.ha Q g R S;exact Zoy 1 A la av C J O P N B D d Q V g R S;obtain S|S:=ubS h.q.hp (by decide) (178);exact Zah 25 h.q.he.2 A n V C S h.q.hv.2 h.q.ha M g;exact ZlK 13 A n J P O o d V N D F S m M Q;obtain Q|Q:=ubS (show (a-a%2)%2=0 by omega) (by decide) (0);exact Zpm 24 J O P f o B N A D C Q ay m R E F K;obtain S|S:=step53 k (333)
  exact ZlK 12 A n m R J O P N o d D F V S M;exact ZlK 22 J O A P f o B N D R m E F S K
  obtain ⟨s,j,P,_⟩:=uiO (extra) A (by decide);obtain ⟨R,W⟩|⟨R,W,l,YB⟩|⟨R,W,l,YB⟩|⟨R,W,l,YB,YD⟩|⟨R,W,l,YB,YD⟩:=h.ubv high;exact Zoy 17 U av A C lm J P I f N R D F m E K;obtain Q|Q:=ubS h.q.hp (by decide) (170);exact Zpm 23 m f A U lm Q J I P N o d D M yn ya g;obtain S|S:=ubS (show (a-a%2)%2=0 by omega) (by decide) (0);exact Zoy 5 C A W J I P f N o d D Q m E F K;exact Zpm 21 C l A W m J I P f N o d D S ya F K;exact ZlK 24 high.w5 W A U m J I P f N o d D F K;obtain Q|Q:=ubS h.q.hp (by decide) (171)
  exact Zoy 6 C f A W lm Q m J I P N o d D g M;exact ZlK 21 J P I f o d N A high.w5 D Q m E F K;obtain Q|Q:=ubS h.q.hp (by decide) (171);exact Zoy 6 C f A W lm Q m J I P N o d D g M;exact ZlK 21 J P I f o d N A high.w5 D Q m E F K
  obtain ⟨s,j⟩:=ued (extra) A (by decide);obtain ⟨R,W⟩|R:=se F A;simp only at W;exact Zoy 7 lm A C U W O j f o B N D m K F E;exact Zoy 8 lm R C U I O j f o B N D m K F E
  have y:=rest (by omega);simp only[Mode53.spec,ubL,ubM] at y
  have y2:=restY (by omega);simp only[ubq,auxSpec] at y2;exact Zoy 11 n av la C U y y2 O N V B m K x F E
  have y:=rest (by omega);simp only[Mode53.spec,ubL,ubM] at y
  have y2:=restY (by omega);simp only[ubq,auxSpec] at y2;exact Zoy 12 n av la C U y y2 O N V B m K cm F E
  have y:=rest (by omega);simp only[Mode53.spec,ubL,ubM] at y
  have y2:=restY (by omega);simp only[ubq,auxSpec] at y2;exact Zpm 25 U n C y y2 O F V N av yn ya B m x K E
end ube.ubf
end
namespace uga.Frame
open FQ RationalRows ube.ubf
theorem xQS (z:wb9) (pay:∀ (d:Line53) (C:ℤ),udV .aux 512 d C -> 0<=T0 512 z d+C*z.mix):xwt z:=by
 have h:=pay ⟨163554027,155528756,-245700226,57958453,64891785,-122850098,-16583869,0,47452006,368550379,0,28526331,-53486578,15156711,3396994,0,283092⟩ (2490058) ⟨by decide,by decide,by decide,zQi⟩
 dsimp only [xwt,holds,coords,xzD,qval,coord]
 norm_num [Line53.total,Line53.offset] at h
 linear_combination (2:ℚ)/1*h
end uga.Frame
section
namespace ube.ubf
theorem zXJ:Rules53 .p 32 ⟨500,500,20,45,70,25,-2,0,10,-54304744,0,0,1697144,0,0,0,0⟩:=by
 constructor
 ·intro k r e w a H c b v i p T u z L xT yT h lev hb0 hz cost
  norm_num[ubJ] at lev
  subst H
  obtain ⟨m,f,O,W,V,l,P,M,j,S,U,g,x,n⟩:=h.basics
  have B:=h.q.hv.1
  have C:=h.q.he.1
  have E:=h.q.hi
  have F:=h.q.hc
  have J:=h.q.hr
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨s,R,K,o,I,d,ar⟩:=h.noG hz
  simp only[Mode53.zero,Zero,Mode53.spec] at cost
  obtain ⟨A,D,G,N⟩|⟨A,D,G,N,Q⟩|⟨A,D⟩|⟨A,D,G⟩|⟨A,D⟩|⟨A,D,G⟩|⟨A,D,G⟩|⟨A,D⟩:=cost
  exact ZaL 13 h.q.hs I F B C M J E;exact ZaL 13 h.q.hs I F B C M J E;exact ZaL 0 F A M K J C B E;exact ZaL 0 F A M K J C B E;exact ZaL 10 F A M K J C B E;exact ZaL 4 F C B A I P O E;exact ZaL 4 F C B A I P O E;exact ZaL 7 F C B A I P O E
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
  exact ZbG 7 h.so h.b0 K C M I her J E D;linarith only[K,D,J,C,h.b0,h.so,I,E,her,A];exact ZbG 6 A ef K h.b0 C I her J E D;exact ZbG 9 K A C hw I her J E D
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
  specialize eqn C;simp only[Mode53.spec,ubL,ubM] at eqn;obtain ⟨F,E⟩|⟨F,E,N,O⟩|⟨F,E,N,O⟩|⟨F,E,N⟩:=eqn;exact ZbG 8 P hk hs J I A D K B;exact ZbG 8 P hk hs J I A D K B;exact ZbG 8 P hk hs J I A D K B;exact ZbG 8 P hk hs J I A D K B
  have y:=rest (by omega);simp only[Mode53.spec,ubL,ubM] at y;exact ZbG 10 Q hk hs J I A D C B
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
  specialize one F;simp only[Main,Mode53.spec,ubL,ubM] at one;obtain ⟨C,I,K,V⟩|⟨C,I,K⟩|⟨C,I,K⟩|⟨C,I⟩|⟨C,I,K,V⟩|⟨C,I,K⟩|⟨C,I,K,_⟩|⟨C,I⟩:=one;exact Zaa 6 A h.q.ha C B f h.q.hv.2 hw N O;exact Zaa 13 A h.q.ha C B f h.q.hv.2 hw N O;exact ZsP 3 f P la C B hw J N A O D;exact ZsP 0 f C la B P J N A E O D;exact ZsP 1 f C la B P J N A E O D;exact ZsP 2 f C la B P J N A E O D;exact Zrk 15 J C P B S Q R A E O D;obtain ⟨U,W⟩|U:=se F C;simp only at W;exact Zrk 16 J C P B S Q R A E O D;exact Zrk 17 J U P B S Q R A E O D
  have y:=rest (by omega);simp only[Mode53.spec,ubL,ubM] at y;exact Zrk 12 Q R la B S P M N A E F D
  have y:=rest (by omega);simp only[Mode53.spec,ubL,ubM] at y;exact Zrk 14 Q R la B S P j N A E F D
  have y:=rest (by omega);simp only[Mode53.spec,ubL,ubM] at y;exact Zrk 13 Q R la B S P M N A E F D
end ube.ubf
end
namespace uga.Frame
open FQ RationalRows ube.ubf
theorem FT0 (z:wb9) (pay:∀ (d:Line53),ub6 .p 32 d -> 0<=T0 32 z d):jjZ z:=by
 have h:=pay ⟨500,500,20,45,70,25,-2,0,10,-54304744,0,0,1697144,0,0,0,0⟩ ⟨by decide,by decide,by decide,zXJ⟩
 dsimp only [jjZ,holds,coords,jsX,qval,coord]
 norm_num [Line53.total,Line53.offset] at h
 linear_combination (2:ℚ)/1*h
end uga.Frame
section
namespace ube.ubf
theorem zRN:Rules53 .p 512 ⟨87685102,87685102,-95070155,23780063,53413035,-77192957,-20062285,0,4000000010,154385975,1409826,16675344,-25846346,22630,1125630,1949725,2582462⟩:=by
 constructor
 ·intro k r e w a H c b v i p T u z L xT yT h lev hb0 hz cost
  norm_num[ubJ] at lev
  subst H
  obtain ⟨re,un,um,x,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have B:=h.q.hc
  have D:=h.q.hv.1
  have E:=h.q.hL
  have F:=h.q.hX
  have G:=h.pay.pos
  have J:=h.q.hi
  have K:=h.cz
  have M:=h.q.he.1
  have N:=h.pay.pole.1
  have P:=h.q.he.2
  have R:=h.limit
  have n:=h.q.hr
  have o:=h.q.hv.2
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ez,V,Q,kz,g,az,ar⟩:=h.noG hz
  simp only[Mode53.zero,Zero,Mode53.spec] at cost
  obtain ⟨A,C,O,m⟩|⟨A,C,O,m,YB⟩|⟨A,C⟩|⟨A,C,O⟩|⟨A,C⟩|⟨A,C,O⟩|⟨A,C,O⟩|⟨A,C⟩:=cost
  obtain I|⟨I,j,l,f,YJ,YI⟩:=h.vCases;obtain U|U:=ubS h.q.hp (by decide) (0);obtain S|S:=ubS (show (a-a%2)%2=0 by omega) (by decide) (0);obtain ⟨d,W⟩|⟨d,W⟩|⟨d,W,s,YA⟩|⟨d,W,s,YA⟩|⟨d,W,s,YA⟩|⟨d,W,s,YA⟩|⟨d,W,s,YA⟩:=h.ucJ;exact ZjG 4 g V A Q re K G C O m d D J B;exact ZjG 5 g d x A Q re K G C O m I J B;exact Zab 21 P s U A W;exact Zab 21 P s U A W;exact Zab 21 P s U A W;exact Zab 21 P s U A W;exact Zab 21 P s U A W;exact ZjF 6 R S ya V A Q re K G C O m N D J B;exact ZjG 2 V x K G C O m h.so Q h.b0 U P I J B
  obtain U|U:=ubS (show (a-a%2)%2=0 by omega) (by decide) (0);exact ZjG 7 K G C O m N A V un ez kz J I B;exact Zac 3 ya U j;exact ZjG 3 g A Q V ue m G C O un YB J N B;obtain ⟨I,j⟩|⟨I,j⟩|⟨I,j,l,f⟩|⟨I,j,l,f⟩|⟨I,j,l,f⟩|⟨I,j,l,f⟩|⟨I,j,l,f⟩:=h.ucJ;exact Zpa 17 K j h.pay.floor E F C av V A Q n o M D B;exact Zpa 15 A rb j K E F C R V ez uv x I J B;exact Zpa 25 I x K f E F C R A Q o n M D B;exact Zpa 20 K f E F C A R Q J V P x D un B;exact Zpa 24 I x K f E F A l Q ez re C n D B;obtain U|⟨U,YD,YH,YG,YF,YE⟩:=h.vCases
  obtain S|S|S|⟨S,YC⟩|S|S|S:=h.zero67;exact yk 8 I S;exact gk 0 j S;exact Zpa 21 I x K S E F C R A Q o n M D B;exact Zpa 16 ez I S YC R Q A x K E F C D n B;exact Zpa 26 I f S x K E F C A Q o M n D B;exact Zpa 22 I x K S E F C A Q M R o D n B;exact Zpa 23 I x K S E F R C A Q o M n D B;exact Zpa 18 K f A l E F C N V M J YD un U B;exact Zpa 19 K f E F C A Q R V ez P x J un B;exact ZjG 10 C rb E F O x A Q V um ez M D B;exact ZjG 8 K rb E F C x A Q V um ez M D B;exact ZjG 6 K E G ez h.so A g uk x C O h.b0 N J B
  exact ZjG 9 C E F G ez h.so A g uk x O h.b0 N J B;obtain I|I:=ubS h.q.hp (by decide) (127);exact Zai 10 D A g ez I;exact ZjG 11 uk g x C h.so kz ez I K E F G h.b0 J B
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hb0 M P hw hf hp cost
  norm_num[ubJ] at lev
  subst H
  obtain ⟨o,j,m,O,R,S,W,f,n,U,V,x,N,s⟩:=h.basics
  have D:=h.pay.pos
  have E:=h.pay.pole.1
  have F:=h.q.he.1
  have I:=h.q.hi
  have J:=h.q.hX
  have Q:=h.q.hL
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ef,gr,her,lf⟩:=h.outside M hw hf
  simp only[Mode53.far,Mode53.spec] at cost
  obtain ⟨B,A⟩|⟨B,A,C⟩|⟨B,A,C⟩|⟨B,A⟩:=ucN cost hp
  obtain K|K:=hf;exact ZpC 27 h.cz Q J D A h.so W O E h.b0 P F K I N M;exact ZqE 20 B A h.so K h.cz Q J D I S h.q.hv.1 E U V h.b0 F N M;exact ZpC 26 R A h.so O h.cz Q J D C h.b0 P F gr I N M;exact ZpC 25 R B O ef h.cz J D A C h.b0 P F gr I N M;exact ZmP 4 h.cz Q J h.pay.floor S O E A P her B hw gr I N M
 ·intro k r e w a H G c b v i p T u z L xT yT h lev U f hk hs hv hL hX cost
  norm_num[ubJ] at lev
  subst H
  obtain ⟨re,s,g,j,n,m,d,o,l,V,W,ay,x,rb⟩:=h.basics
  have A:=h.pay.pos
  have B:=h.pay.pole.1
  have C:=h.q.he.1
  have D:=h.q.hi
  have I:=h.q.hc
  have O:=h.so
  have P:=h.cz
  have Q:=h.b0
  have S:=h.q.hv.1
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have rv:2*v<=r:=by have :=h.q.hv;have :=h.q.hr;by_cases t:v=1<;>[have :=hv t;skip]<;>omega
  obtain ⟨M,nu,lmu,xmu,nuq,rest,eqn⟩:=cost
  obtain K|K:=h.step U
  specialize eqn K;simp only[Mode53.spec,ubL,ubM] at eqn;obtain ⟨F,J⟩|⟨F,J,N,R⟩|⟨F,J,N,R⟩|⟨F,J,N⟩:=eqn;obtain E|E:=nu;exact ZqD 8 E O hs P A hL hX J F D m S Q B V W U C I;exact ZmP 1 n j P A hL hX O hs J Q E f D F C U I;obtain E|E:=nu;exact ZqD 9 E O hs P A J N R F D m S Q B V W U C I;exact ZmP 2 n j P A J N O hs R Q E f D F C U I;obtain E|E:=nu;exact ZqD 10 E O hs P A J N R F D m S Q B V W U C I;exact ZmP 3 n j P A J N O hs R Q E f D F C U I;obtain E|E:=nu
  exact ZqD 7 P lmu xmu E K A N O hs Q B o s V W f D C I;exact ZqB 0 P A F J O hs N Q B o f D K C s I
  have y:=rest (by omega);simp only[Mode53.spec,ubL,ubM] at y;obtain F|F:=nu;exact ZqD 11 F O hs P lmu y xmu hX A D m S Q B V W C x K;exact ZoM 25 O lmu xmu y hs F rv P A Q d j B D C x K
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hb0 high cost
  norm_num[ubJ] at lev
  subst H
  obtain ⟨re,un,um,o,uv,x,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have A:=high.eq
  have C:=h.q.hc
  have E:=h.q.he.1
  have F:=h.q.hv.1
  have J:=h.pay.pos
  have K:=h.q.hX
  have M:=h.cz
  have N:=h.pay.pole.1
  have P:=h.q.hi
  have Q:=h.q.hL
  have U:=high.w2
  have j:=h.so
  have m:=h.b0
  have YA:=h.q.hv.2
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have hg:=high.hi
  have n:=high.src
  have hw:r+1<=w:=high.hw
  obtain ⟨l,la,lb⟩:=h.peak high
  obtain ⟨rest,hb2,hb3,one,se⟩:=cost
  obtain I|⟨I,g⟩|⟨I,g⟩|⟨I,g⟩:=h.bucket hg
  specialize one I;simp only[Main,Mode53.spec,ubL,ubM] at one;obtain ⟨B,D,O,d⟩|⟨B,D,O⟩|⟨B,D,O⟩|⟨B,D⟩|⟨B,D,O,d⟩|⟨B,D,O⟩|⟨B,D,O,_⟩|⟨B,D⟩:=one;exact Zaa 10 F h.q.ha B A j YA hw m hg;exact Zaa 17 F h.q.ha B A j YA hw m hg;exact ZqE 11 A n j B hw M D K J O x N yn ya m hg F C;obtain S|S:=ubS h.q.hp (by decide) (230);exact ZqE 12 n j B A S M Q K J D x N m F yn ya hg C;exact ZoM 26 x B A j o M Q J K D m I n S E P C;obtain S|S:=ubS h.q.hp (by decide) (204);exact ZqE 13 n j B A S M D J O d x N m F yn ya hg C
  obtain R|R:=ubS (show (a-a%2)%2=0 by omega) (by decide) (0);exact ZoM 27 x B A j o M J D O d m I n S E P C;exact ZqE 14 x B o j A M F J D O d P m R ya hg E C;obtain S|S:=ubS h.q.hp (by decide) (179);obtain R|R:=step53 e (0);exact Zam 18 F B j n m A h.q.ha hg S R;obtain W|⟨W,YC,YI,YF,YH,YG⟩:=h.vCases;obtain YB|YB:=ubS h.q.hp (by decide) (178);exact Zah 25 h.q.he.2 B j m A YB YA h.q.ha F hg;exact ZmP 0 x B A j o M Q J D O m I P W YB R C;exact Zal 3 h.q.he.2 B YF A S YC hg
  obtain R|R:=ubS (show (a-a%2)%2=0 by omega) (by decide) (0);exact ZqE 16 x o M Q J D O B A R ay n S E I P C;obtain W|W:=step53 k (333);exact ZqB 1 um B o j S n M Q J D O I m W F C;exact ZqE 15 x A o B S n M Q J D O R ya I W P C;obtain S|⟨S,YE,YM,YL,YK,YJ⟩:=h.vCases;obtain ⟨R,V⟩|⟨R,V,s,f⟩|⟨R,V,s,f⟩|⟨R,V,s,f,YD⟩|⟨R,V,s,f,YD⟩:=h.ubv high;exact ZmP 6 U V h.pay.floor x B A l M K D O n S E I C;exact ZoM 24 A R o f B V U M D K O P F E I C;exact ZqE 23 R o M f D K B A l yn ya O V P I S C
  exact ZmP 10 R V o f B A l M D K O n F E I C;obtain W|W:=ubS h.q.hp (by decide) (171);exact ZmP 11 R V o f B A l W n M K D O I F C;exact ZmP 9 R o M D f K O A B high.w5 n S W E I C;exact ZoM 23 A h.pay.floor B U M D K O YE N YJ n P I S C;obtain ⟨S,YE⟩|S:=se I B;simp only at YE;obtain ⟨R,V⟩|⟨R,V,s,f⟩|⟨R,V,s,f⟩|⟨R,V,s,f,YD⟩|⟨R,V,s,f,YD⟩:=h.ubv high;exact ZmP 7 U V h.pay.floor x B A l M Q K D n P E I C;obtain W|W:=ubS h.q.hp (by decide) (170);exact ZqE 21 R o M f Q K B U W n YA D yn ya I F C
  exact ZmP 8 R V o f B A M Q K W n E D I P C;obtain W|⟨W,YC,YI,YF,YH,YG⟩:=h.vCases;exact ZqE 22 R o M f Q K B A l yn ya D V P I W C;exact Zag 9 h.q.he.2 s U P YC W;exact ZmP 12 R V o f B A l M Q K D n F E I C;exact ZmP 12 R V o f B A l M Q K D n F E I C;exact ZmP 5 U h.pay.floor S A l x n M Q K D o N E I C
  have y:=rest (by omega);simp only[Mode53.spec,ubL,ubM] at y;exact ZqE 17 M Q K J j U l x yn ya y m N un P E g I
  have y:=rest (by omega);simp only[Mode53.spec,ubL,ubM] at y;exact ZqE 18 M Q K J j U l x yn ya y m N un P E cm I
  have y:=rest (by omega);simp only[Mode53.spec,ubL,ubM] at y;exact ZqE 19 M Q K J j U l cm x yn ya y m N un P E g
end ube.ubf
end
namespace uga.Frame
open FQ RationalRows ube.ubf
theorem xSk (z:wb9) (pay:∀ (d:Line53),ub6 .p 512 d -> 0<=T0 512 z d):xuF z:=by
 have h:=pay ⟨87685102,87685102,-95070155,23780063,53413035,-77192957,-20062285,0,4000000010,154385975,1409826,16675344,-25846346,22630,1125630,1949725,2582462⟩ ⟨by decide,by decide,by decide,zRN⟩
 dsimp only [xuF,holds,coords,xJS,qval,coord]
 norm_num [Line53.total,Line53.offset] at h
 linear_combination (2:ℚ)/1*h
end uga.Frame
section
namespace ube.ubf
theorem qbC:Rules53 .p 256 ⟨92697859,90592596,-77184767,19757743,48492660,-68250263,-17365747,0,4520497,-10582738,1403510,15563426,-23134267,300666,994276,1693335,2378228⟩:=by
 constructor
 ·intro k r e w a H c b v i p T u z L xT yT h lev hb0 hz cost
  norm_num[ubJ] at lev
  subst H
  obtain ⟨re,un,um,W,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have A:=h.q.hc
  have B:=h.q.hv.1
  have E:=h.q.hi
  have F:=h.pay.pos
  have G:=h.bi
  have J:=h.q.hL
  have K:=h.q.he.2
  have M:=h.q.he.1
  have N:=h.q.hX
  have Q:=h.cz
  have U:=h.limit
  have x:=h.q.hr
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨s,j,P,kz,YA,az,ar⟩:=h.noG hz
  simp only[Mode53.zero,Zero,Mode53.spec] at cost
  obtain ⟨C,D,O,R⟩|⟨C,D,O,R,o⟩|⟨C,D⟩|⟨C,D,O⟩|⟨C,D⟩|⟨C,D,O⟩|⟨C,D,O⟩|⟨C,D⟩:=cost
  obtain ⟨I,S⟩|⟨I,S⟩|⟨I,S,V,m⟩|⟨I,S,V,m⟩|⟨I,S,V,m⟩|⟨I,S,V,m⟩|⟨I,S,V,m⟩:=h.ucJ;exact ZqA 8 YA C P j ue Q D F un O G R A I E;obtain l|l:=ubS h.q.hp (by decide) (0);obtain f|f:=ubS (show (a-a%2)%2=0 by omega) (by decide) (0);exact ZqA 10 YA C P j re Q D F O G W un R A E;exact Zjx 4 U f ya C P j re Q D F O G W un R A E;exact ZqA 13 kz I W C P s l Q D F O G R A E;exact ZdQ 19 I V W S C P Q D F O G s R A K E;exact ZdQ 19 I V W S C P Q D F O G s R A K E;exact ZdQ 19 I V W S C P Q D F O G s R A K E
  exact ZdQ 21 I V W m S C P Q D O G R A K E B;exact ZdQ 23 I V W m S C P Q D O G R A s E B;obtain ⟨I,S⟩|⟨I,S⟩|⟨I,S,V,m⟩|⟨I,S,V,m⟩|⟨I,S,V,m⟩|⟨I,S,V,m⟩|⟨I,S,V,m⟩:=h.ucJ;exact ZqA 9 YA C P j ue R D F un O G o A I E;exact ZqA 12 kz C P j R D F O G o A W E B un;exact ZdQ 20 I V W S C P R D F O G s o A K E;exact ZdQ 20 I V W S C P R D F O G s o A K E;exact ZdQ 20 I V W S C P R D F O G s o A K E;exact ZdQ 22 I V W m S C P R D O G o A K E B;exact ZdQ 24 I V W m S C P R D O G o A s E B
  obtain I|I:=ubS h.q.hp (by decide) (17);obtain l|⟨l,YD⟩|l:=h.noGPay;exact Zap 14 B s az l C I hz.hw h.q.hv.2;exact ZcK 27 YD h.pay.floor j C P x Q J N G D A yn ya s M B;obtain ⟨f,g⟩|⟨f,g⟩|⟨f,g,YB,d⟩|⟨f,g,YB,d⟩|⟨f,g,YB,d⟩|⟨f,g,YB,d⟩|⟨f,g,YB,d⟩:=h.ucJ;exact Zjx 2 Q g l J N G C P j av yn ya D A h.q.hv.2 M B;exact ZdQ 13 C l g Q J N G D A U j s K W E un;exact ZeC 0 f W Q J d N G U C P E x D A M B;exact ZdQ 16 Q J d N G D A C U P j K W E B un;exact Zjx 1 yn ya d G C YB P ue re Q J N W un D A B
  obtain n|n|n|⟨n,YC⟩|n|n|n:=h.zero67;exact yk 8 f n;exact gk 0 g n;exact ZdQ 27 f W Q J n N G U C P E x D A M B;exact ZdQ 14 Q J YC N G U C P ue W un D A M x B;exact ZeC 1 f d n W Q J N G D A C P E M x B;exact ZdQ 25 f W n Q J N G D A U C P E M x B;exact ZdQ 26 f W n Q J N G U D A C P E M x B;exact ZdQ 15 Q J d N G D A C P U j s K W E un;exact ZdQ 18 um W Q J N h.pay.floor az G D A C P s I M B;obtain I|I:=ubS (show (a-a%2)%2=0 by omega) (by decide) (127);exact ZqA 11 D rb J N G O A W C P j um s M B
  exact Zjx 3 um W D J N h.pay.floor G O A C P U s M I ya B;obtain I|⟨I,S⟩|I:=h.noGPay;exact Zaq 10 M C I az h.so hz.hw h.b0 h.q.hv.2 B;exact Zjx 0 S h.pay.floor j C P x Q J N G D A yn ya s M B;exact ZdQ 17 Q I J N G C P j av W D A s M h.pay.pole.1 B;exact ZqA 14 uk W Q J F D G C YA kz s O A E K;exact ZqA 16 uk W D J N F G C YA kz s O A E K;obtain I|I:=ubS h.q.hp (by decide) (63);exact Zai 9 B C YA s I;exact ZqA 15 uk W Q J N F D A h.so h.b0 kz s I K E
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hb0 M S hw hf hp cost
  norm_num[ubJ] at lev
  subst H
  obtain ⟨d,m,s,Q,j,R,n,o,x,W,f,l,N,g⟩:=h.basics
  have B:=h.pay.pole.1
  have C:=h.q.he.2
  have D:=h.pay.pos
  have I:=h.q.hi
  have J:=h.q.hX
  have O:=h.q.hL
  have P:=h.cz
  have U:=h.so
  have V:=h.b0
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ef,gr,her,lf⟩:=h.outside M hw hf
  simp only[Mode53.far,Mode53.spec] at cost
  obtain ⟨F,A⟩|⟨F,A,K⟩|⟨F,A,K⟩|⟨F,A⟩:=ucN cost hp
  obtain E|E:=hf;exact ZqB 11 P O J D A U V n Q B N S E I M C;exact ZrN 6 F A U E P O J D N R h.q.hv.1 B W f I V M C;obtain E|E:=hf;exact ZqB 9 j A U Q P O J D K N V S E I M C;exact ZrN 7 A U E P O J D K N R h.q.hv.1 B W f I V M C;obtain E|E:=hf;exact ZqB 8 j F U Q P A J D K N V S E I M C;exact Zkv 18 F U R E P A J D K m N M V B her C I;exact Zkv 26 P O J h.pay.floor R h.bi Q B A N F gr hw her C h.q.hv.2 I
 ·intro k r e w a H G c b v i p T u z L xT yT h lev V ie hk hs hv hL hX cost
  norm_num[ubJ] at lev
  subst H
  obtain ⟨g,x,um,U,o,f,uk,ur,s,m,n,ay,d,rb⟩:=h.basics
  have A:=h.pay.pos
  have B:=h.q.he.2
  have C:=h.pay.pole.1
  have D:=h.q.hi
  have F:=h.q.hc
  have O:=h.cz
  have P:=h.so
  have Q:=h.b0
  have R:=h.q.hv.1
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have rv:2*v<=r:=by have :=h.q.hv;have :=h.q.hr;by_cases t:v=1<;>[have :=hv t;skip]<;>omega
  obtain ⟨M,nu,lmu,xmu,nuq,rest,eqn⟩:=cost
  obtain J|J:=h.step V
  specialize eqn J;simp only[Mode53.spec,ubL,ubM] at eqn;obtain ⟨E,K⟩|⟨E,K,N,S⟩|⟨E,K,N,S⟩|⟨E,K,N⟩:=eqn;obtain I|I:=nu;exact ZnB 6 I P hs O hL A hX K F Q E f R C m n D V B;exact ZlQ 1 O hL A P hs o U hX K F Q I D C E B V;obtain I|I:=nu;exact ZnB 4 f I U P hs O K A N S F R Q E D m n V B;exact ZlQ 2 O K A P hs o U N S F Q I D C E B V;obtain I|I:=nu;exact ZnB 7 I P hs O K A N S F Q E f R C m n D V B;exact ZlQ 3 O K A P hs o U N S F Q I D C E B V;obtain I|I:=nu
  exact ZrN 5 O lmu A xmu I P hs f rv J N F Q U s D B x;obtain j|⟨j,l⟩:=uca nuq;exact ZlQ 4 O E A P hs o U K N F Q I D C j J B;obtain W|W:=step53 k (0);exact ZqB 10 s U O E A K N F P hk g B Q J R W;exact ZqB 12 O E h.bi A K N F hs rv s U C W J B D
  have y:=rest (by omega);simp only[Mode53.spec,ubL,ubM] at y;obtain E|E:=nu;exact ZnB 5 f E U P hs O lmu y xmu hX A R Q d D m n J B;exact ZlQ 5 O lmu A P hs xmu y d Q E J U rv s x D B
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hb0 high cost
  norm_num[ubJ] at lev
  subst H
  obtain ⟨re,un,um,n,uv,l,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have A:=h.q.he.2
  have B:=high.eq
  have C:=h.q.hv.1
  have D:=h.pay.pole.1
  have E:=h.q.hv.2
  have K:=h.q.hc
  have M:=h.q.hX
  have N:=h.pay.pos
  have O:=h.q.hL
  have P:=h.cz
  have R:=h.q.hi
  have U:=high.w2
  have W:=h.b0
  have f:=h.bi
  have YC:=h.so
  have YD:=h.q.ha
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have hg:=high.hi
  have ie:=high.src
  have hw:r+1<=w:=high.hw
  obtain ⟨lm,la,lb⟩:=h.peak high
  obtain ⟨rest,hb2,hb3,one,se⟩:=cost
  obtain I|⟨I,s⟩|⟨I,s⟩|⟨I,s⟩:=h.bucket hg
  specialize one I;simp only[Main,Mode53.spec,ubL,ubM] at one;obtain ⟨F,J,Q,YE⟩|⟨F,J,Q⟩|⟨F,J,Q⟩|⟨F,J⟩|⟨F,J,Q,YE⟩|⟨F,J,Q⟩|⟨F,J,Q,_⟩|⟨F,J⟩:=one;exact Zaa 9 C YD F B YC E hw W hg;exact Zaa 16 C YD F B YC E hw W hg;obtain S|S:=ubS h.q.hp (by decide) (127);exact Zah 9 A F YC W B S E YD C hg;exact Zap 27 C ie F YC E S hw W;exact Zkv 19 F B la P O N M J K l R C n D W hg A;obtain S|S:=ubS h.q.hp (by decide) (102);exact Zkv 20 F B la P N J Q YE K l R C n D W hg A;exact ZqB 7 F YC P J N uv n Q YE K W D S A I R
  obtain S|S:=ubS h.q.hp (by decide) (89);obtain V|V:=step53 i (0);exact Zar 7 A F la B S YD W C hg V;obtain d|d:=ubS h.q.hp (by decide) (88);exact Zah 24 A F YC W B d E YD C hg;obtain YA|YA:=step53 k (165);exact Zak 13 C F YC d ie E W YA;exact Zkv 27 P O f N l B I J Q K F d D A E YA V;obtain ⟨V,j⟩|V|⟨V,j,g,o⟩|⟨V,j,g,o⟩:=h.ueM high;exact Zkv 21 F YC B l uv P O N J Q K W I V S A R;exact ZlQ 0 P O f N J Q K F l D B S ie E V R I;exact ZlQ 15 V n P O N J Q K YC F B S W hg j R A
  exact Zkv 25 B V n h.pay.floor g F YC P O J E Q K W C hg A;obtain ⟨S,x⟩|⟨S,x,YF,YB⟩|⟨S,x,YF,YB⟩|⟨S,x,YF,YB,YK⟩|⟨S,x,YF,YB,YK⟩:=h.ubv high;exact ZlQ 8 U x h.pay.floor f F B lm l uv ie P J M Q K A I;exact ZrN 8 S YF n YB f F U B P J M Q K yn ya A C I;exact ZlQ 11 U YB B F high.w5 P J M f Q K R n uv un A I;exact ZlQ 17 S x n YB F B lm P J M f Q K ie E C I;exact ZlQ 17 S x n YB F B lm P J M f Q K ie E C I;obtain ⟨S,x⟩|S:=se I F;simp only at x
  obtain ⟨V,j⟩|⟨V,j,g,o⟩|⟨V,j,g,o⟩|⟨V,j,g,o,YJ⟩|⟨V,j,g,o,YJ⟩:=h.ubv high;exact ZlQ 9 U j h.pay.floor f F B lm l uv ie P O M J K A I;exact ZrN 9 V g n o f F U B P O M J K yn ya A C I;obtain d|d:=ubS h.q.hp (by decide) (84);exact Zaj 26 A E j lm d YD hg;obtain YA|YA:=step53 k (277);exact ZlQ 10 U F V n o B lm f E P O M J K A I YA;obtain YG|⟨YG,YI,YP,YO,YN,YM⟩:=h.vCases;exact ZlQ 16 V n P O o M f J B S d K I A R YA YG;exact Zag 9 A g U R YI YG;exact ZlQ 18 V j n o F B lm P O M f J K ie E C I
  exact ZlQ 18 V j n o F B lm P O M f J K ie E C I;exact ZlQ 12 U f h.pay.floor S B lm l E P O M J K n D I A
  have y:=rest (by omega);simp only[Mode53.spec,ubL,ubM] at y;obtain m|⟨m,YH⟩|m:=hb2 I;exact ZlQ 6 m B la P O N M y l s R C n D W I A;exact Zkv 22 m B la P N YH M y l s R C n D W I A;exact ZlQ 13 U f h.pay.floor m B lm l E P O M y n s D I A
  have y:=rest (by omega);simp only[Mode53.spec,ubL,ubM] at y;obtain m|⟨m,YH,YL⟩|m:=hb3 I;exact ZlQ 7 m B la P O N M y l cm R C n D W I A;exact Zkv 23 m B la P N YH y YL l cm R C n D W I A;exact ZlQ 14 U f h.pay.floor m B lm l E P O M y n cm D I A
  have y:=rest (by omega);simp only[Mode53.spec,ubL,ubM] at y;exact Zkv 24 B la U lm l P cm O N M y n s D W R A
end ube.ubf
end
namespace uga.Frame
open FQ RationalRows ube.ubf
theorem xVp (z:wb9) (pay:∀ (d:Line53),ub6 .p 256 d -> 0<=T0 256 z d):xFc z:=by
 have h:=pay ⟨92697859,90592596,-77184767,19757743,48492660,-68250263,-17365747,0,4520497,-10582738,1403510,15563426,-23134267,300666,994276,1693335,2378228⟩ ⟨by decide,by decide,by decide,qbC⟩
 dsimp only [xFc,holds,coords,xCY,qval,coord]
 norm_num [Line53.total,Line53.offset] at h
 linear_combination (2:ℚ)/1*h
end uga.Frame
section
namespace ube.ubf
theorem qdC:Rules53 .a 256 ⟨187500500,159375500,-249999980,61523482,63476632,-124999975,-12956505,0,57341134,187500010,0,25260033,-58526156,18403598,3392213,0,2997161⟩:=by
 constructor
 ·intro k r e w a H c b v i p T u z L xT yT h lev hb0 hz cost
  norm_num[ubJ] at lev
  subst H
  obtain ⟨re,j,um,f,uv,av,l,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have A:=h.q.hi
  have B:=h.q.hc
  have E:=h.q.he.1
  have F:=h.bi
  have G:=h.q.hL
  have J:=h.cz
  have R:=h.q.hr
  have U:=h.q.he.2
  have V:=h.pay.pole.1
  have o:=h.so
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨s,Q,N,g,m,az,ar⟩:=h.noG hz
  simp only[Mode53.zero,Zero,Mode53.spec] at cost
  obtain ⟨C,D,S,O⟩|⟨C,D,S,O,d⟩|⟨C,D⟩|⟨C,D,S⟩|⟨C,D⟩|⟨C,D,S⟩|⟨C,D,S⟩|⟨C,D⟩:=cost
  obtain K|⟨K,n,YD,YC,YB,YA⟩:=h.vCases;obtain ⟨I,M⟩|⟨I,M⟩|⟨I,M,P,W⟩|⟨I,M,P,W⟩|⟨I,M,P,W⟩|⟨I,M,P,W⟩|⟨I,M,P,W⟩:=h.ucJ;exact ZfM 9 h.q.hs j ue N C O D J I F A B K;obtain x|x:=ubS h.q.hp (by decide) (0);exact ZfM 10 h.q.hs I f C N re O D J F B A K;exact Zdv 25 C I o f F D O J B x U A K;exact Zbp 14 C I f M P N D O F J B U A K;exact Zbp 14 C I f M P N D O F J B U A K;exact Zbp 14 C I f M P N D O F J B U A K;exact Zbp 14 C I f M P N D O F J B U A K;exact Zbp 14 C I f M P N D O F J B U A K
  obtain I|I:=ubS (show (a-a%2)%2=0 by omega) (by decide) (0);exact ZfM 8 D O C F J V B Q j s g K A;exact Zac 3 ya I n;exact Zdv 26 o ue Q N C D d F V O B j A;obtain K|⟨K,n⟩|K:=h.noGPay;exact Zae 9 E C K az o hz.hw h.b0 h.q.hv.2 h.q.hv.1;exact ZfM 3 E R C N Q G D F J K B j A;obtain ⟨I,M⟩|⟨I,M⟩|⟨I,M,P,W⟩|⟨I,M,P,W⟩|⟨I,M,P,W⟩|⟨I,M,P,W⟩|⟨I,M,P,W⟩:=h.ucJ;exact ZfM 3 E R C N Q G D F J I B j A;exact Zbp 15 C M G D F J f B h.limit Q s uv A j;exact ZfM 4 E R C N Q G D F J f B A j;exact ZfM 4 E R C N Q G D F J f B A j
  exact ZfM 4 E R C N Q G D F J f B A j;exact ZfM 7 E hz.hw C N Q G D F J f B A j;exact ZfM 4 E R C N Q G D F J f B A j;exact ZfM 2 E R C N Q G S F V D B j A;obtain K|⟨K,n⟩|K:=h.noGPay;exact Zaq 10 E C K az o hz.hw h.b0 h.q.hv.2 h.q.hv.1;exact ZfM 6 E R C N Q G D F J K B j A;exact ZfM 5 E R C N Q G D F J V B j A;exact ZfM 0 o l f C m g s G S F J B A;exact Zdv 27 o l f C m g s G S F D B A;exact ZfM 1 o l f C m g s G D F J B A
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hb0 M J hw hf hp cost
  norm_num[ubJ] at lev
  subst H
  obtain ⟨m,Q,W,O,N,R,f,V,j,S,U,o,K,n⟩:=h.basics
  have C:=h.pay.pole.1
  have F:=h.q.hi
  have I:=h.q.hL
  have P:=h.cz
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ef,gr,her,lf⟩:=h.outside M hw hf
  simp only[Mode53.far,Mode53.spec] at cost
  obtain ⟨B,A⟩|⟨B,A,E⟩|⟨B,A,E⟩|⟨B,A⟩:=ucN cost hp
  obtain D|D:=hf;exact Zkd 27 N O I A h.so h.bi P h.q.hK K D M J h.q.he.2 F;exact Zke 20 B h.so D A I h.b0 R J h.q.he.1 P C Q K M F;obtain D|D:=hf;exact Zkd 26 N B h.so O I h.bi E P J h.q.he.2 K D M F;exact Zke 21 A h.so D E I h.b0 R J h.q.he.1 P C Q K M F;exact Zkd 23 B h.so K gr h.bi A E her J N O C P F;exact Zmj 1 K gr I A B h.bi P C N hw her J h.q.hv.2 F
 ·intro k r e w a H G c b v i p T u z L xT yT h lev R O hk hs hv hL hX cost
  norm_num[ubJ] at lev
  subst H
  obtain ⟨d,Q,s,f,W,S,o,j,x,U,V,l,m,g⟩:=h.basics
  have A:=h.pay.pole.1
  have B:=h.q.hi
  have E:=h.q.hc
  have J:=h.so
  have K:=h.cz
  have n:=h.q.he.1
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have rv:2*v<=r:=by have :=h.q.hv;have :=h.q.hr;by_cases t:v=1<;>[have :=hv t;skip]<;>omega
  obtain ⟨M,nu,lmu,xmu,nuq,rest,eqn⟩:=cost
  obtain F|F:=h.step R
  specialize eqn F;simp only[Mode53.spec,ubL,ubM] at eqn;obtain ⟨D,I⟩|⟨D,I,P,N⟩|⟨D,I,P,N⟩|⟨D,I,P⟩:=eqn;obtain C|C:=nu;exact Zpe 2 C hk J I hL h.b0 D K A O S U V Q R E B;exact Zke 7 hk J h.bi hL I K A O W Q C D E B R;obtain C|C:=nu;exact Zpe 3 C hk J N I h.b0 D K A O S U V Q R E B;exact Zke 8 hk J h.bi I N K A O W Q C D E B R;obtain C|C:=nu;exact Zpe 4 C hk J N I h.b0 D K A O S U V Q R E B;exact Zke 9 hk J h.bi I N K A O W Q C D E B R;obtain C|C:=nu
  exact ZsJ 6 hk lmu C J h.b0 P S j O rv h.q.hr K A F E B;exact Zmj 0 A o hk J f rv h.bi D P K E n F B
  have y:=rest (by omega);simp only[Mode53.spec,ubL,ubM] at y;obtain D|D:=nu;exact ZsJ 5 hk lmu y D J h.b0 K rv S O n A Q m F B;exact Zke 19 j hk J f h.bi lmu y D K rv O n m F B
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hb0 high cost
  norm_num[ubJ] at lev
  subst H
  obtain ⟨re,un,um,o,uv,d,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have A:=high.eq
  have B:=h.q.hc
  have D:=h.pay.pole.1
  have E:=h.q.hi
  have J:=h.q.he.1
  have K:=h.q.hL
  have M:=h.cz
  have R:=h.bi
  have S:=high.w2
  have V:=h.so
  have W:=h.q.hv.1
  have f:=h.b0
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have l:=high.hi
  have m:=high.src
  have hw:r+1<=w:=high.hw
  obtain ⟨g,la,lb⟩:=h.peak high
  obtain ⟨rest,hb2,hb3,one,se⟩:=cost
  obtain I|⟨I,x⟩|⟨I,x⟩|⟨I,x⟩:=h.bucket l
  specialize one I;simp only[Main,Mode53.spec,ubL,ubM] at one;obtain ⟨C,F,O,YA⟩|⟨C,F,O⟩|⟨C,F,O⟩|⟨C,F⟩|⟨C,F,O,YA⟩|⟨C,F,O⟩|⟨C,F,O,_⟩|⟨C,F⟩:=one;exact Zaa 9 W h.q.ha C A V h.q.hv.2 hw f l;exact Zaa 16 W h.q.ha C A V h.q.hv.2 hw f l;exact ZsJ 7 A m V C hw F O M d D B f yn ya l W;exact ZsJ 4 C V A F K f M D m d yn ya un l B E;obtain Q|Q:=ubS h.q.hp (by decide) (102);exact Zke 5 C la m A Q F YA M D B d W un f l;exact Zkd 24 C V R F YA Q m uv o D M B I E;obtain Q|Q:=ubS h.q.hp (by decide) (89)
  exact ZsJ 8 la V C A Q K O M D d un B f yn ya l;obtain ⟨N,U⟩|N|⟨N,U,j,s⟩|⟨N,U,j,s⟩:=h.ueM high;exact Zke 6 C V A d uv Q m f K O M I N B E;obtain P|P:=ubS (show (a-a%2)%2=0 by omega) (by decide) (0);exact Zke 17 d o K O C A m Q J M R B N I E;exact Zac 4 ya P N;obtain P|P:=ubS h.q.hp (by decide) (90);exact Zke 18 E N o V K O C M B A P h.q.he.2 f U l;exact Zkd 25 C V K R O M P m uv o un B I E;exact Zke 15 A N o j C V K O M B E W f h.q.he.2 l;obtain Q|⟨Q,YF,YK,YJ,YI,YH⟩:=h.vCases
  obtain ⟨N,U⟩|⟨N,U,j,s⟩|⟨N,U,j,s⟩|⟨N,U,j,s,YE⟩|⟨N,U,j,s,YE⟩:=h.ubv high;exact Zke 24 S d C A g F O M R N B J E I Q;obtain P|P:=ubS h.q.hp (by decide) (85);exact ZsJ 12 N j o C R A g P l F O M B yn ya Q;exact Zke 13 A N o C U F O R M B P J I E Q;exact ZsJ 11 N o F O M C R A g yn ya U B I E Q;obtain P|P:=ubS h.q.hp (by decide) (85);exact Zak 24 W A U g P m h.q.hv.2 l;exact Zke 26 N o F O M C R A g B E P J I Q;obtain P|P:=ubS h.q.hp (by decide) (86);exact Zke 27 N U o C A g F O R m M B I J Q
  exact Zmj 2 N o O F M C high.w5 R B E P J I Q;exact Zke 10 A C S F O YF R M D B m YH I Q E;obtain ⟨Q,YF⟩|Q:=se I C;simp only at YF;obtain N|⟨N,U,j,s,YE,YD⟩:=h.vCases;obtain ⟨P,n⟩|⟨P,n,YC,YB⟩|⟨P,n,YC,YB⟩|⟨P,n,YC,YB,YG⟩|⟨P,n,YC,YB,YG⟩:=h.ubv high;exact Zke 25 S d C A g K F M R P B J E I N;exact Zke 14 A P o n C S K F N R M B J E I;exact ZsJ 10 P o K F M C R A g yn ya n B I E N;exact Zjc 0 P n o C A g K F R m M B I J N;exact Zjc 0 P n o C A g K F R m M B I J N;exact Zke 11 A C S K F U R M D B m YD I N E
  obtain N|⟨N,U,j,s,YE,YD⟩:=h.vCases;exact Zke 16 d g o Q A S K F M R B J E I N;exact Zke 12 A Q S K F U R M D B m YD I N E
  have y:=rest (by omega);simp only[Mode53.spec,ubL,ubM] at y;exact Zke 22 S V A f K y M d m J D un x I E
  have y:=rest (by omega);simp only[Mode53.spec,ubL,ubM] at y;exact Zke 23 S V A f K y M d m J D un cm I E
  have y:=rest (by omega);simp only[Mode53.spec,ubL,ubM] at y;exact ZsJ 9 S V A f K y I d m J M yn ya D x E
end ube.ubf
end
namespace uga.Frame
open FQ RationalRows ube.ubf
theorem qAS (z:wb9) (pay:∀ (d:Line53),ub6 .a 256 d -> 0<=T0 256 z d):qJR z:=by
 have h:=pay ⟨187500500,159375500,-249999980,61523482,63476632,-124999975,-12956505,0,57341134,187500010,0,25260033,-58526156,18403598,3392213,0,2997161⟩ ⟨by decide,by decide,by decide,qdC⟩
 dsimp only [qJR,holds,coords,qKE,qval,coord]
 norm_num [Line53.total,Line53.offset] at h
 linear_combination (2:ℚ)/1*h
end uga.Frame
section
namespace ube.ubf
theorem qax:EvenRules53 128 ⟨5167722,1846410,-6766107,1944279,3396976,-5341116,-3222990,411639,1083459,-637610,151014,283834,31049,0,0,0,0⟩:=by
 constructor
 ·intro k r e w a H c b v i p T u h lev hb0 hz cost
  norm_num[ubJ] at lev
  subst H
  obtain ⟨re,d,um,o,uv,av,uk,ur,ue,j,ya,g,cm,rb⟩:=h.basics
  have A:=h.q.hv.1
  have B:=h.pay.pos
  have C:=h.q.hc
  have D:=h.pay.pole.1
  have E:=h.q.he.2
  have F:=h.q.hv.2
  have G:=h.bi
  have M:=h.so
  have x:=h.q.hr
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨S,Q,m,kz,YE,az,ar⟩:=h.noG hz
  obtain K|K|K:=cost
  obtain L|L:=ubS h.q.hp (by decide) (1);obtain YC|YC:=ubS (show (a-a%2)%2=0 by omega) (by decide) (1);obtain I|I:=ubS h.q.hp (by decide) (0);obtain YB|⟨YB,YG⟩|YB:=h.noGPay;obtain R|⟨R,N⟩:=h.neg hz;obtain ⟨J,P⟩|⟨J,P⟩|⟨J,P,V,l⟩|⟨J,P,V,l⟩|⟨J,P,V,l⟩|⟨J,P,V,l⟩|⟨J,P,V,l⟩:=h.ucJ;exact ZeM 17 K j Q M m re G S B C J A;obtain U|U:=step53 i (0);exact Zhj 1 x K m re j B C o d A G U;obtain s|s:=step53 k (-1);exact Zhj 3 B uk M S F g P K C D x s A;exact ZeM 25 j B Q K I S F C D G U s
  exact Zab 21 E V I K P;exact Zab 21 E V I K P;exact Zab 21 E V I K P;exact Zab 21 E V I K P;exact Zab 21 E V I K P;obtain J|J:=step53 i (0);exact Zhj 2 x j Q re K B C G h.b0 D d R;exact ZeM 27 j B Q S F C D K G x R J;exact ZeM 17 K j Q M m re G S B C YB A;obtain ⟨R,N⟩|⟨R,N⟩|⟨R,N,W,YA⟩|⟨R,N,W,YA⟩|⟨R,N,W,YA⟩|⟨R,N,W,YA⟩|⟨R,N,W,YA⟩:=h.ucJ;obtain J|J:=ubS h.modT (by decide) (0);exact Zab 7 A Q I J R;exact ZeM 18 K j M m re G S B C J d A;obtain J|J:=step53 i (0);obtain U|U:=step53 k (1)
  exact Zhj 7 h.q.hK K m re j B C o d A G J;exact Zhj 0 j B C G h.b0 o Q K I E d U;obtain U|U:=step53 k (3);obtain s|⟨s,YF⟩:=h.neg hz;obtain YD|YD:=step53 k (-1);exact Zhj 3 B uk M S F g N K C D x YD A;exact ZeM 25 j B Q K I S F C D G J YD;exact ZeM 26 j B Q S F C D K G x J s;exact Zhj 9 YB Q j ya C D K I S A G J U;exact Zab 21 E W I K N;exact Zab 21 E W I K N;exact Zab 21 E W I K N;exact Zab 21 E W I K N;exact Zab 21 E W I K N;exact ZeM 16 K M S I az G h.q.hi B o D YC C g
  obtain I|I:=ubS h.q.hp (by decide) (0);exact Zag 0 E A S h.limit YC ya I;exact ZeM 21 M YC K B o D C G S I E A;exact ZeM 19 K az M B o g G S L E A D C;obtain L|⟨L,O⟩|L:=h.noGPay;exact Zae 25 h.q.he.1 M L az K hz.hw h.b0 F A;exact ZeM 22 O h.pay.floor Q K m az j g C h.q.he.1 G F A;exact Zhj 8 L h.pay.floor az K m o D g C h.q.he.1 G F A;obtain ⟨L,O⟩|⟨L,O⟩|⟨L,O,f,n⟩|⟨L,O,f,n⟩|⟨L,O,f,n⟩|⟨L,O,f,n⟩|⟨L,O,f,n⟩:=h.ucJ;exact ZeM 20 M j uk K YE B C L G S E A;exact Zhj 6 kz j K YE h.q.hK G S B C E o d
  exact Zhj 4 K h.pay.floor f O M g C G S F o d A;exact Zhj 5 K n f O M G S F g C o d A;exact Zhj 4 K h.pay.floor f O M g C G S F o d A;exact ZeM 23 f n K O M g G S F C o d A;exact ZeM 24 f n K O M g G S F C o d A
 ·intro k r e w a H G c b v i p T u h lev hb0 N l hw
  norm_num[ubJ] at lev
  subst H
  obtain ⟨m,P,um,U,j,W,d,ur,g,O,ya,ay,cm,rb⟩:=h.basics
  have A:=h.pay.pos
  have B:=h.q.he.2
  have C:=h.q.hv.2
  have D:=h.q.hc
  have F:=h.bi
  have J:=h.q.hv.1
  have Q:=h.pay.pole.1
  have V:=h.so
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain n|n:=ubV hb0 (by decide) (-1)
  exact ZtS 20 N n h.pay.floor O W A F h.q.hK C j P D Q B;obtain E|E:=ubV hb0 (by decide) (0);obtain M|⟨M,S⟩:=h.cash67;obtain I|I:=step53 k (0);obtain L|L:=step53 i (0);exact ZtS 16 O N A D Q g n V h.b0 P J I L;obtain K|K:=step53 k (-1);exact ZaC 18 J n V m l C h.b0 K;exact ZtS 17 O N A E m D U P F B C K L;obtain L|L:=ubS h.q.hp (by decide) (19);obtain K|K:=step53 k (5);obtain f|f:=step53 k (3);obtain R|⟨R,YC,s,YB,YA,o⟩:=h.vCases;exact ZtS 18 O N A E m D F h.q.hi U P B I R
  exact ZtS 26 E O V N A o D F C Q R s B;exact ZtS 21 N E h.pay.floor O W A F h.q.hi D U B j P f;exact ZtS 22 N E h.pay.floor O W A F h.q.hi D U B j P K;exact ZtS 24 E O V N A D F C J U P L B;obtain I|⟨I,YF,x,YE,YD⟩:=h.uCases;exact ZtS 25 E O V N A I D F C J m M B;exact ZtS 23 N S E V F ay M D x d C B J I;obtain M|⟨M,S⟩:=h.cash67;exact ZtS 5 h.pay.floor E hw N O W A D U F C j P B;exact ZtS 8 V S E hw O W C F N A P D M B
 ·intro k r e w a H G c b v i p T u h lev hb0 high
  norm_num[ubJ] at lev
  subst H
  obtain ⟨re,P,um,R,uv,av,uk,ur,ue,g,ya,f,n,rb⟩:=h.basics
  have A:=h.q.he.2
  have B:=high.eq
  have C:=h.q.hv.2
  have D:=h.q.hv.1
  have E:=h.pay.pos
  have F:=h.bi
  have M:=h.so
  have N:=h.q.hc
  have Q:=high.w5
  have U:=high.w2
  have V:=high.toHigh53
  have YC:=h.q.ha
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have d:=high.hi
  have ie:=high.src
  have hw:r+1<=w:=high.hw
  obtain ⟨x,la,lb⟩:=h.peak V
  obtain ⟨l,W⟩|⟨l,W,Z2,Z3⟩|⟨l,W,Z2,Z3⟩|⟨l,W,Z2,Z3,Z4⟩|⟨l,W,Z2,Z3,Z4⟩:=h.ubv V
  obtain K|K:=ubV hb0 (by decide) (2);obtain I|⟨I,S,YM,YU,YT⟩:=h.uCases;obtain J|J:=ubS h.q.hp (by decide) (50);exact Zar 22 A h.b0 M K B J C YC D d;exact ZtS 27 K B M E f n d F C D I l J A;exact Zrc 24 B K M E f F uv n l YM C A D d;obtain I|⟨I,S⟩:=h.cash67;exact yk 6 l I;obtain J|⟨J,O⟩|⟨J,O⟩|⟨J,O⟩:=h.bucket d;obtain L|⟨L,j,YL,YS,YR⟩:=h.uCases;obtain m|m:=ubS h.modT (by decide) (46);exact Zey 13 U Q S K B x C F A P f l N J;exact ZtS 6 h.pay.floor K B x g f N m P A F C D J
  obtain m|m:=ubS h.q.hp (by decide) (42);exact Zal 18 A x m C D YL d;exact Zey 7 S f l N B F K Q m ie C uv L J;exact ZtS 11 la av g M B x E F C D O J l A;exact ZtS 12 la av g M B x E F C D n J l A;exact ZtS 13 la av g M B x E F C D n O l A;obtain K|K:=ubV hb0 (by decide) (2);obtain I|I:=ubS h.q.hp (by decide) (50);exact Zar 22 A h.b0 M K B I C YC D d;obtain ⟨J,O⟩|J|⟨J,O,YA,o⟩|⟨J,O,YA,o⟩:=h.ueM V;exact yk 8 l J;exact Zey 0 K n B la E F C D g R P I A J;exact Zrc 25 B K M E f F R P n O C A D d
  exact Zrc 15 B h.pay.floor YA K M f R P n h.b0 ie A D d;obtain I|I:=ubS h.q.hp (by decide) (42);obtain J|J:=step53 p (373);exact Zud 0 A Z3 J K W I C D YC;obtain L|L:=ubV hb0 (by decide) (3);exact ZtS 7 J g n B W K R P F U C I A D;exact Zey 12 Z3 g n B YC R P F L U I A C D;obtain ⟨J,O⟩|J|⟨J,O,YA,o⟩|⟨J,O,YA,o⟩:=h.ueM V;exact yk 8 l J;obtain L|⟨L,j⟩|⟨L,j⟩|⟨L,j⟩:=h.bucket d;exact Zey 11 Z3 g K ie B I h.q.he.1 N R P F h.q.hi J L;exact Zrc 26 B Z2 g la W U C F E j L R P A
  obtain m|m:=ubV hb0 (by decide) (8);obtain s|s:=ubS h.q.hp (by decide) (127);exact Zaj 2 A x s C D YC L;exact ZtS 9 C la U F E g B s A R P n J L;exact ZtS 1 B Z3 g m W U R P n F C D A L;exact Zrc 20 B la Z2 E g YC n j A F R P C D;obtain L|⟨L,j⟩|⟨L,j⟩|⟨L,j⟩:=h.bucket d;exact ZtS 14 W Z2 o K B I f N F C D R P L;exact Zrc 17 B M Z2 E f j L R P A F O C D;exact Zrc 18 B M Z2 E f n L R P A F O C D;exact Zrc 19 B M Z2 E f n j R P A F O C D;obtain L|⟨L,j⟩|⟨L,j⟩|⟨L,j⟩:=h.bucket d
  exact ZtS 15 W Z2 o F C K B f N I A R P L;exact Zrc 21 B W M Z2 F ie E f j L R P O A;exact Zrc 22 B W M Z2 F ie E f n L R P O A;exact Zrc 23 B W M Z2 F ie E f n j R P O A;obtain K|K:=ubV hb0 (by decide) (2);exact Zrc 16 B h.pay.floor Z2 K M f R P n W h.b0 D A d;obtain I|⟨I,S⟩|⟨I,S⟩|⟨I,S⟩:=h.bucket d;obtain ⟨J,O⟩|J|⟨J,O,YA,o⟩|⟨J,O,YA,o⟩:=h.ueM V;exact yk 8 l J;exact Zey 14 U Z3 F W x K B g N R P J I A;exact ZtS 10 C W o F YA K B f N R P O A I;obtain L|L:=ubS h.q.hp (by decide) (52)
  obtain m|m:=ubS (show (a-a%2)%2=0 by omega) (by decide) (17);obtain s|s:=ubS h.q.hp (by decide) (51);obtain YD|YD:=ubS (show (a-a%2)%2=0 by omega) (by decide) (15);obtain YB|⟨YB,YF,YJ,YI,YH,YG⟩:=h.vCases;obtain YE|YE:=ubS h.q.hp (by decide) (50);exact Zey 8 o B K Q YE f N R P F W I YB A;exact Zey 9 o N R P K F B YE W h.q.hi YD f I YB;exact yk 5 O YF;obtain YB|⟨YB,YF,YJ,YI,YH,YG⟩:=h.vCases;exact Zey 10 o YD B K Q s N R P F W I YB A;exact Zac 10 ya YD YF
  exact Zey 1 Q h.pay.floor K ie B s N R P F h.q.hi m f I;obtain s|⟨s,YK,YQ,YP,YO,YN⟩:=h.vCases;exact ZbE 16 A Q W B L s m ya d;exact Zac 11 ya m YK;exact ZtS 19 W h.pay.floor B K Q F ie f N R P L I A;exact ZtS 2 x la g M B U W F E S I R P A;obtain J|J:=ubV hb0 (by decide) (8);exact Zrc 14 B x g la J M F W E R P n I A;exact ZtS 4 h.pay.floor W Z3 B J Q F C f R P n A I;exact ZtS 3 x la g M B U W F E n S R P A;obtain K|K:=ubV hb0 (by decide) (2);exact Zrc 27 B Z3 W K M f R P n h.b0 ie C d D
  obtain I|⟨I,S⟩|⟨I,S⟩|⟨I,S⟩:=h.bucket d;exact Zey 2 Q Z3 K B x f N R P F ie C D I;exact Zey 3 W M B x E f S I R P A F C D;exact Zey 4 W M B x E f n I R P A F C D;exact Zey 6 W M B x E f n S R P A F C D;obtain K|K:=ubV hb0 (by decide) (2);exact ZtS 0 B Z3 W K M f R P n h.b0 ie A d D;obtain I|⟨I,S⟩|⟨I,S⟩|⟨I,S⟩:=h.bucket d;exact Zey 2 Q Z3 K B x f N R P F ie C D I;exact Zey 3 W M B x E f S I R P A F C D;exact Zey 4 W M B x E f n I R P A F C D;exact Zey 5 W M B x E f n S R P F ie D A
end ube.ubf
end
namespace uga.Frame
open FQ RationalRows ube.ubf
theorem FOu (z:wb9) (pay:∀ (d:Line53),ub6 .even 128 d -> 0<=T0 128 z d):jKJ z:=by
 have h:=pay ⟨5167722,1846410,-6766107,1944279,3396976,-5341116,-3222990,411639,1083459,-637610,151014,283834,31049,0,0,0,0⟩ ⟨by decide,by decide,by decide,⟨by decide,by decide,qax⟩⟩
 dsimp only [jKJ,holds,coords,jfD,qval,coord]
 norm_num [Line53.total,Line53.offset] at h
 linear_combination (2:ℚ)/1*h
end uga.Frame
