import ProximityPrize.SubmissionBinaryLower.PriceBlock85x10
import ProximityPrize.SubmissionBinaryLower.BranchE32Cert0x66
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
namespace ProximityPrize.SubmissionBinaryLower.uga.Frame
open Lean (RArray)
open FQ RationalRows
set_option maxRecDepth 25000
set_option maxHeartbeats 240000000
open ube.ubf

private abbrev T0 (g:ℤ) (z:Site74) (d:Line53):=d.total g z.db (2*z.dt+z.du) z.back z.dt z.x14 ((z.x18-z.x19)/2) z.x10 (z.x17+z.x15-z.x19) (z.x15-2*z.x19) (z.x4+z.x5) z.x5 z.x6 (z.x8-z.x27) z.joint z.cr z.xr z.sr
theorem give55 (z:Site74) (pay:∀ (d:Line53),ub6 .p 64 d → 0≤T0 64 z d):F401 z:=by
 have h:=pay ⟨31351801,15676026,-24569925,5890677,6394885,-12284962,-4225125,0,749309,9190608,0,5000000000,-2774238,20,59686,290323,277429⟩ ⟨by decide,by decide,by decide,uD0W⟩
 dsimp only [F401,holds,coords,R401,qval,coord]
 norm_num [Line53.total,Line53.offset] at h
 linear_combination (2:ℚ)*h
theorem give56 (z:Site74) (pay:∀ (d:Line53),ub6 .a 512 d → 0≤T0 512 z d):F402 z:=by
 have h:=pay ⟨31351801,15676026,-24569925,6142706,6142856,-12284962,-1161566,0,3806295,14467114,0,5000000000,-5837957,1827018,317628,0,304500⟩ ⟨by decide,by decide,by decide,(uAnI (P:=512) (by decide))⟩
 dsimp only [F402,holds,coords,R402,qval,coord]
 norm_num [Line53.total,Line53.offset] at h
 linear_combination (2:ℚ)*h
theorem give57 (z:Site74) (pay:∀ (d:Line53),ub6 .a 1024 d → 0≤T0 1024 z d):F403 z:=by
 have h:=pay ⟨31351801,15676026,-24569925,6142706,6142856,-12284962,-1161566,0,3806295,14467114,0,5000000000,-5837957,1827018,317628,0,304500⟩ ⟨by decide,by decide,by decide,(uAnI (P:=1024) (by decide))⟩
 dsimp only [F403,holds,coords,R403,qval,coord]
 norm_num [Line53.total,Line53.offset] at h
 linear_combination (2:ℚ)*h
theorem give58 (z:Site74) (pay:∀ (d:Line53),ub6 .a 2048 d → 0≤T0 2048 z d):F404 z:=by
 have h:=pay ⟨31351801,15676026,-24569925,6142706,6142856,-12284962,-1161566,0,3806295,14467114,0,5000000000,-5837957,1827018,317628,0,304500⟩ ⟨by decide,by decide,by decide,(uAnI (P:=2048) (by decide))⟩
 dsimp only [F404,holds,coords,R404,qval,coord]
 norm_num [Line53.total,Line53.offset] at h
 linear_combination (2:ℚ)*h
theorem give59 (z:Site74) (pay:∀ (d:Line53),ub6 .g 64 d → 0≤T0 64 z d):F405 z:=by
 have h:=pay ⟨8757433,15626886,-24569925,5229199,7056364,-12284962,-3527985,0,412951,14078670,0,5000000000,-3516629,20,328781,0,244617⟩ ⟨by decide,by decide,by decide,uBYY⟩
 dsimp only [F405,holds,coords,R405,qval,coord]
 norm_num [Line53.total,Line53.offset] at h
 linear_combination (2:ℚ)*h
theorem give60 (z:Site74) (pay:∀ (d:Line53),ub6 .even 1024 d → 0≤T0 1024 z d):F406 z:=by
 have h:=pay ⟨32402856,16200099,-25212982,7168036,5439055,-1815003,-7198772,1178919,1790730,50,0,5000000000,265,0,0,0,0⟩ ⟨by decide,by decide,by decide,⟨by decide,by decide,(uDdr (P:=1024) (by decide))⟩⟩
 dsimp only [F406,holds,coords,R406,qval,coord]
 norm_num [Line53.total,Line53.offset] at h
 linear_combination (2:ℚ)*h
theorem give61 (z:Site74) (pay:∀ (d:Line53),ub6 .even 64 d → 0≤T0 64 z d):F407 z:=by
 have h:=pay ⟨22415780,6206914,-25238053,7206393,5413234,-12619027,-7198870,892993,1778479,10823149,0,5000000000,206,0,0,0,0⟩ ⟨by decide,by decide,by decide,⟨by decide,by decide,uBYc⟩⟩
 dsimp only [F407,holds,coords,R407,qval,coord]
 norm_num [Line53.total,Line53.offset] at h
 linear_combination (2:ℚ)*h
theorem give62 (z:Site74) (pay:∀ (d:Line53),ub6 .even 64 d → 0≤T0 64 z d):F408 z:=by
 have h:=pay ⟨32402856,16200099,-25212982,7176745,5430346,-1874773,-7284340,1178919,1961709,50,0,5000000000,370,0,0,0,0⟩ ⟨by decide,by decide,by decide,⟨by decide,by decide,uDdt⟩⟩
 dsimp only [F408,holds,coords,R408,qval,coord]
 norm_num [Line53.total,Line53.offset] at h
 linear_combination (2:ℚ)*h
theorem give63 (z:Site74) (pay:∀ (d:Line53),ub6 .f 32 d → 0≤T0 32 z d):F409 z:=by
 have h:=pay ⟨32402856,16200099,-25212982,5805843,6801247,-12606491,-2361413,1178919,1786060,27570969,0,5000000000,-5210257,20,558406,0,99223⟩ ⟨by decide,by decide,by decide,uD0T⟩
 dsimp only [F409,holds,coords,R409,qval,coord]
 norm_num [Line53.total,Line53.offset] at h
 linear_combination (2:ℚ)*h
theorem give64 (z:Site74) (pay:∀ (d:Line53),ub6 .p 32 d → 0≤T0 32 z d):F410 z:=by
 have h:=pay ⟨19181473,17303765,-16250221,4554853,8873374,-13427627,-4021337,0,625702,50,244304,2232034,-3624190,701408,44617,101233,523679⟩ ⟨by decide,by decide,by decide,uC7W⟩
 dsimp only [F410,holds,coords,R410,qval,coord]
 norm_num [Line53.total,Line53.offset] at h
 linear_combination (2:ℚ)*h
theorem give65 (z:Site74) (pay:∀ (d:Line53),ub6 .f 32 d → 0≤T0 32 z d):F411 z:=by
 have h:=pay ⟨18540540,17517523,-16452444,4584629,9010005,-13594034,-1700649,0,2473057,50,247329,2894909,-6022633,0,384569,94624,140018⟩ ⟨by decide,by decide,by decide,uC7S⟩
 dsimp only [F411,holds,coords,R411,qval,coord]
 norm_num [Line53.total,Line53.offset] at h
 linear_combination (2:ℚ)*h
theorem give66 (z:Site74) (pay:∀ (d:Line53) (C:ℤ),udV .psi 32 d C → 0≤T0 32 z d+C*z.mix):F412 z:=by
 have h:=pay ⟨17773454,17773354,-16694470,4527347,9266448,-13793195,-3155729,0,143519,50,250950,1618444,-4647349,20,410616,0,166709⟩ (250758) ⟨by decide,by decide,by decide,uCXd⟩
 dsimp only [F412,holds,coords,R412,qval,coord]
 norm_num [Line53.total,Line53.offset] at h
 linear_combination (2:ℚ)*h
theorem give67 (z:Site74) (pay:∀ (d:Line53),ub6 .a 32 d → 0≤T0 32 z d):F413 z:=by
 have h:=pay ⟨17773454,17773354,-16694470,6571981,7221814,-13793195,-1339487,0,2406226,50,250950,1504247,-6471978,1283510,414185,535521,213915⟩ ⟨by decide,by decide,by decide,uC7O⟩
 dsimp only [F413,holds,coords,R413,qval,coord]
 norm_num [Line53.total,Line53.offset] at h
 linear_combination (2:ℚ)*h
theorem give68 (z:Site74) (pay:∀ (d:Line53) (C:ℤ),udV .skip 32 d C → 0≤T0 32 z d+C*z.mix):F414 z:=by
 have h:=pay ⟨18094073,17666424,-16593310,3967370,9743182,-13709952,-4263857,0,786705,50,249437,1585774,-3581316,0,0,140710,351026⟩ (0) ⟨by decide,by decide,by decide,uCXe⟩
 dsimp only [F414,holds,coords,R414,qval,coord]
 norm_num [Line53.total,Line53.offset] at h
 linear_combination (2:ℚ)*h
theorem give69 (z:Site74) (pay:∀ (d:Line53) (C:ℤ),udV .aux 32 d C → 0≤T0 32 z d+C*z.mix):F415 z:=by
 have h:=pay ⟨17141283,17984189,-16893928,6359680,7598247,-13957328,-1322748,0,2002446,50,253935,1142783,-6636298,1195607,427245,315446,110229⟩ (199265) ⟨by decide,by decide,by decide,uCXc⟩
 dsimp only [F415,holds,coords,R415,qval,coord]
 norm_num [Line53.total,Line53.offset] at h
 linear_combination (2:ℚ)*h
theorem give70 (z:Site74) (pay:∀ (d:Line53),ub6 .a 256 d → 0≤T0 256 z d):F416 z:=by
 have h:=pay ⟨18615896,15706420,-16428668,4985999,8589070,-13574469,0,0,4640071,50,246974,3601286,-8033214,2269730,456859,177168,378288⟩ ⟨by decide,by decide,by decide,uBWm⟩
 dsimp only [F416,holds,coords,R416,qval,coord]
 norm_num [Line53.total,Line53.offset] at h
 linear_combination (2:ℚ)*h
theorem give71 (z:Site74) (pay:∀ (d:Line53),ub6 .a 2048 d → 0≤T0 2048 z d):F417 z:=by
 have h:=pay ⟨32703153,1351701,-29139949,7402007,7168567,-5893670,-1424432,0,4457824,50,0,5000000000,-6811545,2139752,365567,0,356622⟩ ⟨by decide,by decide,by decide,(uDdq (P:=2048) (by decide))⟩
 dsimp only [F417,holds,coords,R417,qval,coord]
 norm_num [Line53.total,Line53.offset] at h
 linear_combination (2:ℚ)*h
theorem give72 (z:Site74) (pay:∀ (d:Line53),ub6 .f 32 d → 0≤T0 32 z d):F418 z:=by
 have h:=pay ⟨17662273,17810434,-16729549,4841073,8981588,-13822061,-1702505,0,2884682,21100895,251475,2104480,-6676885,0,467304,0,160257⟩ ⟨by decide,by decide,by decide,uC7T⟩
 dsimp only [F418,holds,coords,R418,qval,coord]
 norm_num [Line53.total,Line53.offset] at h
 linear_combination (2:ℚ)*h
theorem give73 (z:Site74) (pay:∀ (d:Line53) (C:ℤ),udV .aux 32 d C → 0≤T0 32 z d+C*z.mix):F419 z:=by
 have h:=pay ⟨17666459,17809038,-16728228,5583983,8237592,-13820975,-952758,0,3672310,27642099,251455,2111051,-7575330,1864541,569401,0,70719⟩ (310753) ⟨by decide,by decide,by decide,uCXb⟩
 dsimp only [F419,holds,coords,R419,qval,coord]
 norm_num [Line53.total,Line53.offset] at h
 linear_combination (2:ℚ)*h
theorem give74 (z:Site74) (pay:∀ (d:Line53),ub6 .g 32 d → 0≤T0 32 z d):F420 z:=by
 have h:=pay ⟨35266273,2633261,-30632811,7130991,8186014,-15316406,-4349901,0,216028,10562446,0,5000000000,-4226529,20,478639,0,256891⟩ ⟨by decide,by decide,by decide,uDdw⟩
 dsimp only [F420,holds,coords,R420,qval,coord]
 norm_num [Line53.total,Line53.offset] at h
 linear_combination (2:ℚ)*h
theorem give75 (z:Site74) (pay:∀ (d:Line53),ub6 .even 128 d → 0≤T0 128 z d):F421 z:=by
 have h:=pay ⟨17638632,2515766,-30528739,8939157,6325813,-2047446,-8699225,1186881,2111747,50,0,5000000000,14939,0,0,0,0⟩ ⟨by decide,by decide,by decide,⟨by decide,by decide,uCrM⟩⟩
 dsimp only [F421,holds,coords,R421,qval,coord]
 norm_num [Line53.total,Line53.offset] at h
 linear_combination (2:ℚ)*h
theorem give76 (z:Site74) (pay:∀ (d:Line53),ub6 .even 1024 d → 0≤T0 1024 z d):F422 z:=by
 have h:=pay ⟨35057084,2527347,-30538998,8709879,6560220,-2169476,-8699656,1069893,2125578,50,0,5000000000,7012,0,0,0,0⟩ ⟨by decide,by decide,by decide,⟨by decide,by decide,(uDds (P:=1024) (by decide))⟩⟩
 dsimp only [F422,holds,coords,R422,qval,coord]
 norm_num [Line53.total,Line53.offset] at h
 linear_combination (2:ℚ)*h
theorem give77 (z:Site74) (pay:∀ (d:Line53),ub6 .even 32 d → 0≤T0 32 z d):F423 z:=by
 have h:=pay ⟨34845242,2420213,-30452804,9584708,5642294,-15226402,-8904755,2052879,2583109,30452954,0,5000000000,50,0,0,0,0⟩ ⟨by decide,by decide,by decide,⟨by decide,by decide,uC9B⟩⟩
 dsimp only [F423,holds,coords,R423,qval,coord]
 norm_num [Line53.total,Line53.offset] at h
 linear_combination (2:ℚ)*h
theorem give78 (z:Site74) (pay:∀ (d:Line53),ub6 .p 64 d → 0≤T0 64 z d):F424 z:=by
 have h:=pay ⟨80652459,30323473,-47251074,19304718,19813251,-39117368,-12163137,2335810,1257436,50,0,5000000000,-9775631,20,420693,664315,1019641⟩ ⟨by decide,by decide,by decide,uBXB⟩
 dsimp only [F424,holds,coords,R424,qval,coord]
 norm_num [Line53.total,Line53.offset] at h
 linear_combination (1:ℚ)*h
theorem give79 (z:Site74) (pay:∀ (d:Line53),ub6 .even 64 d → 0≤T0 64 z d):F425 z:=by
 have h:=pay ⟨146106668,48041644,-94501058,28304688,18946441,-21592948,-26906982,-1622633,6563435,15565055,0,5000000000,50,0,0,0,0⟩ ⟨by decide,by decide,by decide,⟨by decide,by decide,uBYd⟩⟩
 dsimp only [F425,holds,coords,R425,qval,coord]
 norm_num [Line53.total,Line53.offset] at h
 linear_combination (1:ℚ)*h
theorem give80 (z:Site74) (pay:∀ (d:Line53) (C:ℤ),udV .psi 32 d C → 0≤d.total 32 z.db (2*z.dt+z.du) z.back z.dt z.x14 ((z.x18-z.x19)/2) z.x10 (z.x17+z.x15-z.x19) (z.x15-2*z.x19) (z.x4+z.x5) z.x5 z.x6 (z.x8-z.x27) z.joint z.cr z.xr z.sr+C*z.mix) (ha:z.x20=z.x8-z.x27) (hz:2*z.dt+z.du=0):F426 z:=by
 exact (le_refl (0:ℚ))
theorem give81 (z:Site74) (pay:∀ (d:Line53) (C:ℤ),udV .psi 128 d C → 0≤d.total 128 z.db (2*z.dt+z.du) z.back z.dt z.x14 ((z.x18-z.x19)/2) z.x10 (z.x17+z.x15-z.x19) (z.x15-2*z.x19) (z.x4+z.x5) z.x5 z.x6 (z.x8-z.x27) z.joint z.cr z.xr z.sr+C*z.mix) (ha:z.x20=z.x8-z.x27) (hz:2*z.dt+z.du=0):F427 z:=by
 have h:=pay ⟨50744401,16934062,-100000000,18795834,31261785,83067248,-16977271,-7428029,773739,-100000000,0,100000000,-10489671,55284,1211453,29044,342736⟩ (498445) ⟨by decide,by decide,by decide,uDDF⟩
 change 14400743153280+((-773739)*z.cr+(85830724*z.db+((-85600248)*z.dt+(50057619*z.du+(100000000*z.joint+((-498445)*z.mix+((-342736)*z.sr+((-9397917)*z.x10+((-16977271)*z.x14+((-114329033)*z.x15+((-31261785)*z.x17+(13705829*z.x18+(183690452*z.x19+(7428029*z.x20+((-50744401)*z.x4+((-16934062)*z.x5+(100000000*z.x6+((-29044)*z.xr))))))))))))))))))≤0
 rw[ha]
 rw[hz] at h
 norm_num [Line53.total,Line53.offset] at h
 linear_combination (1:ℚ)*h + (50057619:ℚ)*hz
theorem give82 (z:Site74) (pay:∀ (d:Line53) (C:ℤ),udV .skip 256 d C → 0≤d.total 256 z.db (2*z.dt+z.du) z.back z.dt z.x14 ((z.x18-z.x19)/2) z.x10 (z.x17+z.x15-z.x19) (z.x15-2*z.x19) (z.x4+z.x5) z.x5 z.x6 (z.x8-z.x27) z.joint z.cr z.xr z.sr+C*z.mix) (ha:z.x20=z.x8-z.x27):F428 z:=by
 exact (le_refl (0:ℚ))
theorem give83 (z:Site74) (pay:∀ (d:Line53) (C:ℤ),udV .skip 256 d C → 0≤T0 256 z d+C*z.mix):F429 z:=by change (0:ℚ)≤0;exact le_rfl
theorem give84 (z:Site74) (pay:∀ (d:Line53),ub6 .p 256 d → 0≤T0 256 z d):F430 z:=by
 have h:=pay ⟨100000000,4547970,-100000000,24703256,25336088,-10620589,-16149184,0,2242107,-3114286,0,100000000,-12188005,3292805,501711,847497,1274517⟩ ⟨by decide,by decide,by decide,uDDj⟩
 dsimp only [F430,holds,coords,R430,qval,coord]
 norm_num [Line53.total,Line53.offset] at h
 linear_combination (1:ℚ)*h
theorem give85 (z:Site74) (pay:∀ (d:Line53),ub6 .even 2048 d → 0≤d.total 2048 z.db (2*z.dt+z.du) z.back z.dt z.x14 ((z.x18-z.x19)/2) z.x10 (z.x17+z.x15-z.x19) (z.x15-2*z.x19) (z.x4+z.x5) z.x5 z.x6 (z.x8-z.x27) z.joint z.cr z.xr z.sr) (ha:z.x20=z.x8-z.x27):F431 z:=by
 have h:=pay ⟨100000000,65275436,-100000000,29191104,20973882,-50000000,-28554940,5768749,6917188,0,0,100000000,164986,0,0,0,0⟩ ⟨by decide,by decide,by decide,⟨by decide,by decide,uDE5⟩⟩
 change 14884512202752+((-6917188)*z.cr+(107911030*z.db+((-107251086)*z.dt+(50164986*z.du+((-14595552)*z.x10+((-28554940)*z.x14+(29026118*z.x15+((-20973882)*z.x17+(14194977*z.x18+((-93221095)*z.x19+((-5768749)*z.x20+((-100000000)*z.x4+((-65275436)*z.x5+(100000000*z.x6))))))))))))))≤0
 rw[ha]
 norm_num [Line53.total,Line53.offset] at h
 linear_combination (1:ℚ)*h
theorem give86 (z:Site74) (pay:∀ (d:Line53),ub6 .even 512 d → 0≤T0 512 z d):F432 z:=by
 have h:=pay ⟨57895058,63722333,-100000000,28493256,21519003,-33412290,-28567431,-404926,7051567,-17,0,100000000,63703,0,0,0,0⟩ ⟨by decide,by decide,by decide,⟨by decide,by decide,uBDD⟩⟩
 dsimp only [F432,holds,coords,R432,qval,coord]
 norm_num [Line53.total,Line53.offset] at h
 linear_combination (1:ℚ)*h
theorem give87 (z:Site74) (pay:∀ (d:Line53),ub6 .even 512 d → 0≤d.total 512 z.db (2*z.dt+z.du) z.back z.dt z.x14 ((z.x18-z.x19)/2) z.x10 (z.x17+z.x15-z.x19) (z.x15-2*z.x19) (z.x4+z.x5) z.x5 z.x6 (z.x8-z.x27) z.joint z.cr z.xr z.sr) (ha:z.x20=z.x8-z.x27) (hz:2*z.dt+z.du=0):F433 z:=by
 have h:=pay ⟨57895058,63722333,-100000000,28493256,21519003,-33412290,-28567431,-404926,7051567,-17,0,100000000,63703,0,0,0,0⟩ ⟨by decide,by decide,by decide,⟨by decide,by decide,uBDD⟩⟩
 change 14944162545664+((-7051567)*z.cr+(107072946*z.db+((-107023910)*z.dt+(50012259*z.du+(17*z.joint+((-14246628)*z.x10+((-28567431)*z.x14+(11893287*z.x15+((-21519003)*z.x17+(14251864*z.x18+((-59557441)*z.x19+(404926*z.x20+((-57895058)*z.x4+((-63722333)*z.x5+(100000000*z.x6)))))))))))))))≤0
 rw[ha]
 rw[hz] at h
 norm_num [Line53.total,Line53.offset] at h
 linear_combination (1:ℚ)*h + (50012259:ℚ)*hz
theorem give88 (z:Site74) (pay:∀ (d:Line53),ub6 .f 32 d → 0≤T0 32 z d):F434 z:=by
 exact (le_refl (0:ℚ))
theorem give89 (z:Site74) (pay:∀ (d:Line53) (C:ℤ),udV .aux 1024 d C → 0≤T0 1024 z d+C*z.mix):F435 z:=by
 exact (le_refl (0:ℚ))
theorem give90 (z:Site74) (pay:∀ (d:Line53) (C E:ℤ),uiA .psi 32 d C E → 0≤T0 32 z d+C*z.mix+E*z.x23):F436 z:=by
 exact (le_refl (0:ℚ))
theorem give91 (z:Site74) (pay:∀ (d:Line53),ub6 .even 64 d → 0≤d.total 64 z.db (2*z.dt+z.du) z.back z.dt z.x14 ((z.x18-z.x19)/2) z.x10 (z.x17+z.x15-z.x19) (z.x15-2*z.x19) (z.x4+z.x5) z.x5 z.x6 (z.x8-z.x27) z.joint z.cr z.xr z.sr) (ha:z.x20=z.x8-z.x27):F437 z:=by
 have h:=pay ⟨100000000,206362,-100000000,28590342,21616020,6057440,-29043814,14393139,7984447,69014319,0,100000000,206362,0,0,0,0⟩ ⟨by decide,by decide,by decide,⟨by decide,by decide,uBCz⟩⟩
 change 15119130034176+((-7984447)*z.cr+(107840518*z.db+((-107015070)*z.dt+(50206362*z.du+((-69014319)*z.joint+((-14295171)*z.x10+((-29043814)*z.x14+((-27673460)*z.x15+((-21616020)*z.x17+(14418726*z.x18+(19312174*z.x19+((-14393139)*z.x20+((-100000000)*z.x4+((-206362)*z.x5+(100000000*z.x6)))))))))))))))≤0
 rw[ha]
 norm_num [Line53.total,Line53.offset] at h
 linear_combination (1:ℚ)*h
theorem give92 (z:Site74) (pay:∀ (d:Line53),ub6 .even 64 d → 0≤T0 64 z d):F438 z:=by
 have h:=pay ⟨100000000,206362,-100000000,28590342,21616020,6057440,-29043814,14393139,7984447,69014319,0,100000000,206362,0,0,0,0⟩ ⟨by decide,by decide,by decide,⟨by decide,by decide,uBCz⟩⟩
 dsimp only [F438,holds,coords,R438,qval,coord]
 norm_num [Line53.total,Line53.offset] at h
 linear_combination (1:ℚ)*h
theorem give93 (z:Site74) (pay:∀ (d:Line53) (C:ℤ),udV .aux 64 d C → 0≤T0 64 z d+C*z.mix):F439 z:=by
 exact (le_refl (0:ℚ))
theorem give94 (z:Site74) (pay:∀ (d:Line53) (C:ℤ),udV .psi 64 d C → 0≤d.total 64 z.db (2*z.dt+z.du) z.back z.dt z.x14 ((z.x18-z.x19)/2) z.x10 (z.x17+z.x15-z.x19) (z.x15-2*z.x19) (z.x4+z.x5) z.x5 z.x6 (z.x8-z.x27) z.joint z.cr z.xr z.sr+C*z.mix) (ha:z.x20=z.x8-z.x27):F440 z:=by
 exact (le_refl (0:ℚ))
theorem give95 (z:Site74) (pay:∀ (d:Line53) (C:ℤ),udV .psi 64 d C → 0≤T0 64 z d+C*z.mix):F441 z:=by
 have h:=pay ⟨100000000,7812228,-100000000,23507302,27175860,-50618864,-15521817,3255101,2227281,100000000,0,100000000,-13538107,0,1129448,14576,860433⟩ (229560) ⟨by decide,by decide,by decide,uBDW⟩
 dsimp only [F441,holds,coords,R441,qval,coord]
 norm_num [Line53.total,Line53.offset] at h
 linear_combination (1:ℚ)*h
theorem give96 (z:Site74) (pay:∀ (d:Line53) (C E:ℤ),uiA .psi 256 d C E → 0≤T0 256 z d+C*z.mix+E*z.x23):F442 z:=by
 exact (le_refl (0:ℚ))
theorem give97 (z:Site74) (pay:∀ (d:Line53),ub6 .f 512 d → 0≤T0 512 z d):F443 z:=by
 exact (le_refl (0:ℚ))
theorem give98 (z:Site74) (pay:∀ (d:Line53) (C:ℤ),udV .skip 2048 d C → 0≤T0 2048 z d+C*z.mix):F444 z:=by
 have h:=pay ⟨100000000,152350,-100000000,25474260,28791544,-54113454,-20212707,0,3327377,-83084900,0,100000000,-10122303,100000000,146457,0,1178834⟩ (0) ⟨by decide,by decide,by decide,uDE2⟩
 dsimp only [F444,holds,coords,R444,qval,coord]
 norm_num [Line53.total,Line53.offset] at h
 linear_combination (1:ℚ)*h
theorem give99 (z:Site74) (pay:∀ (d:Line53),ub6 .p 32 d → 0≤d.total 32 z.db (2*z.dt+z.du) z.back z.dt z.x14 ((z.x18-z.x19)/2) z.x10 (z.x17+z.x15-z.x19) (z.x15-2*z.x19) (z.x4+z.x5) z.x5 z.x6 (z.x8-z.x27) z.joint z.cr z.xr z.sr) (ha:z.x20=z.x8-z.x27):F445 z:=by change (0:ℚ)≤0;exact le_rfl
theorem uCIe (z:Site74) (pay:∀ (d:Line53),ub6 .p 32 d → 0≤T0 32 z d):F446 z:=by change (0:ℚ)≤0;exact le_rfl
theorem uCIf (z:Site74) (pay:∀ (d:Line53),ub6 .a 128 d → 0≤T0 128 z d):F447 z:=by
 exact (le_refl (0:ℚ))
theorem uAwQ (z:Site74) (pay:∀ (d:Line53),ub6 .even 128 d → 0≤T0 128 z d):F448 z:=by
 have h:=pay ⟨83707998,72780253,-135474716,39326998,28410960,-9290281,-38604974,-2887888,9472589,50,0,5000000000,50,0,0,0,0⟩ ⟨by decide,by decide,by decide,⟨by decide,by decide,uC9A⟩⟩
 dsimp only [F448,holds,coords,R448,qval,coord]
 norm_num [Line53.total,Line53.offset] at h
 linear_combination (1:ℚ)*h
theorem uAfd (z:Site74) (pay:∀ (d:Line53) (C:ℤ),udV .aux 128 d C → 0≤T0 128 z d+C*z.mix):F449 z:=by
 exact (le_refl (0:ℚ))
theorem uCIg (z:Site74) (pay:∀ (d:Line53),ub6 .even 64 d → 0≤T0 64 z d):F450 z:=by
 have h:=pay ⟨162612507,76298920,-84725426,39501868,28960655,-9697482,-39264488,-1566833,10067052,50,0,5000000000,50,0,0,0,0⟩ ⟨by decide,by decide,by decide,⟨by decide,by decide,uCnv⟩⟩
 dsimp only [F450,holds,coords,R450,qval,coord]
 norm_num [Line53.total,Line53.offset] at h
 linear_combination (1:ℚ)*h
theorem uCIh (z:Site74) (pay:∀ (d:Line53) (C E:ℤ),u9u .skip 32 d C E → 0≤T0 32 z d+C*z.mix+E*z.trial):F451 z:=by
 exact (le_refl (0:ℚ))
theorem uAwR (z:Site74) (pay:∀ (d:Line53),ub6 .even 32 d → 0≤T0 32 z d):F452 z:=by
 exact (le_refl (0:ℚ))
theorem uCIi (z:Site74) (pay:∀ (d:Line53),ub6 .a 64 d → 0≤T0 64 z d):F453 z:=by
 have h:=pay ⟨51536180,94734527,-143797368,39756202,32143083,-71898684,-11779729,0,11495864,70042072,0,5000000000,-29243568,5974807,2149175,1903317,995798⟩ ⟨by decide,by decide,by decide,uBYb⟩
 dsimp only [F453,holds,coords,R453,qval,coord]
 norm_num [Line53.total,Line53.offset] at h
 linear_combination (1:ℚ)*h
theorem uAwS (z:Site74) (pay:∀ (d:Line53),ub6 .f 64 d → 0≤T0 64 z d):F454 z:=by
 have h:=pay ⟨100000360,350,-93793538,35526298,42053771,-25297564,-15340958,0,12954346,50,0,150000500,-28028758,0,1609579,0,719683⟩ ⟨by decide,by decide,by decide,uDd3⟩
 dsimp only [F454,holds,coords,R454,qval,coord]
 norm_num [Line53.total,Line53.offset] at h
 linear_combination (1:ℚ)*h
theorem uCIj (z:Site74) (pay:∀ (d:Line53),ub6 .even 64 d → 0≤T0 64 z d):F455 z:=by
 have h:=pay ⟨167421866,83703824,-82177633,44207726,32196067,-10743134,-43795930,-1820428,11188665,50,0,5000000000,50,0,0,0,0⟩ ⟨by decide,by decide,by decide,⟨by decide,by decide,uCnu⟩⟩
 dsimp only [F455,holds,coords,R455,qval,coord]
 norm_num [Line53.total,Line53.offset] at h
 linear_combination (1:ℚ)*h
end ProximityPrize.SubmissionBinaryLower.uga.Frame

section
set_option maxHeartbeats 95000000
set_option maxRecDepth 7600
namespace ProximityPrize.SubmissionBinaryLower.ube.ubf
theorem jet75ek215k6:JRulesB72 .e .psi 128 ⟨30339569,26683295,-32687780,5591757,20885500,-26477117,-4403145,0,4000000010,43598271,644031,1665812,-11552465,4252893,1091719,0,616899⟩ 16225 384062:=by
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
  rcases cost with ⟨E,I,YK,g⟩|⟨E,I⟩|⟨E,I⟩|⟨E,I⟩|⟨E,I⟩
  ·have S:0≤yJ:=by clear * - jet E h;have:=h.cz;omega
   rcases uqn (mix) E (by decide) with ⟨YD,Q,YE,YA⟩|⟨YD,Q,YE,YA,YJ⟩
   ·rcases h.ucJ with ⟨O,f⟩|⟨O,f⟩|⟨O,f,s,j⟩|⟨O,f,s,j⟩|⟨O,f,s,j⟩|⟨O,f,s,j⟩|⟨O,f,s,j⟩
    ·linarith only[A,C,x,B,K,h.so,J,U,un,W,R,E,I,g,YA,S,O]
    ·rcases step53 i (0) with M|M
     ·linarith only[A,C,B,h.q.hK,h.b0,K,J,U,un,V,W,R,E,I,g,YA,S]
     ·rcases step53 k (-1) with N|N
      ·linarith only[A,C,B,G,h.b0,h.so,J,U,YG,uk,o,I,g,YA,S,M,N]
      ·linarith only[A,C,m,G,K,J,U,V,o,E,I,g,YA,S,O,M,N]
    ·rcases ubS (show (a-a%2)%2=0 by omega) (by decide) (1) with M|M
     ·linarith only[A,C,n,x,K,J,U,V,o,R,E,I,g,YA,S,O,f,s]
     ·linarith only[A,C,n,x,h.b0,h.so,J,U,V,ya,o,E,I,g,YA,S,O,f,M]
    ·rcases ubS h.q.hp (by decide) (0) with M|M
     ·linarith only[A,n,E,f,s,M]
     ·linarith only[A,C,F,x,K,J,U,V,W,R,E,I,g,YA,S,O,M]
    ·linarith only[A,C,n,x,K,J,U,V,o,R,E,I,g,YA,S,O,f,s]
    ·linarith only[A,C,n,B,K,J,V,o,R,E,I,g,YA,S,O,f,s,j]
    ·rcases ubS h.q.hp (by decide) (0) with M|M
     ·linarith only[A,n,E,f,s,M]
     ·linarith only[A,C,B,h.b0,h.so,J,V,o,R,E,I,g,YA,S,O,f,j,M]
   ·linarith only[A,C,x,K,h.so,U,YG,un,ue,W,R,E,I,g,YA,YJ,S]
  ·have S:-256≤yJ:=by clear * - jet E h;have:=h.cz;omega
   rcases uhz (mix) E (by decide) with ⟨YD,Q⟩|⟨YD,Q,YE⟩
   ·rcases h.ucJ with ⟨O,f⟩|⟨O,f⟩|⟨O,f,s,j⟩|⟨O,f,s,j⟩|⟨O,f,s,j⟩|⟨O,f,s,j⟩|⟨O,f,s,j⟩
    ·rcases h.cash67 with M|⟨M,YB⟩
     ·linarith only[A,O,M]
     ·linarith only[A,C,D,B,K,J,h.pay.floor,re,ur,W,R,az,hz.hw,E,I,Q,S,YB]
    ·linarith only[A,C,D,F,G,K,J,P,V,rb,o,W,E,I,Q,S,O,f]
    ·rcases h.ucM with M|M|M|M|⟨M,YB⟩|M|M|M
     ·linarith only[A,O,M]
     ·linarith only[A,f,M]
     ·linarith only[A,C,D,F,B,G,K,J,V,R,E,I,Q,S,O,s,j,M]
     ·linarith only[A,C,D,F,B,m,G,K,J,P,V,R,E,I,Q,S,O,M]
     ·linarith only[A,C,D,B,m,G,K,J,P,un,V,W,R,E,I,Q,S,M]
     ·linarith only[A,C,D,F,B,m,G,K,J,V,R,E,I,Q,S,O,s,M]
     ·linarith only[A,C,D,F,B,G,K,J,P,V,o,R,E,I,Q,S,O,M]
     ·linarith only[A,C,D,F,B,G,K,J,P,V,o,R,E,I,Q,S,O,M]
    ·rcases h.ucM with M|M|M|M|⟨M,YB⟩|M|M|M
     ·linarith only[A,O,M]
     ·linarith only[A,f,M]
     ·rcases h.zero67 with N|N|N|⟨N,d⟩|N|N|N
      ·linarith only[A,O,N]
      ·linarith only[A,f,N]
      ·linarith only[A,C,D,F,B,G,K,J,V,R,E,I,Q,S,O,j,M,N]
      ·linarith only[A,C,D,B,G,K,J,V,W,R,E,I,Q,S,O,M,N,d]
      ·linarith only[A,C,D,G,K,J,re,V,W,R,E,I,Q,S,O,j,M,N]
      ·linarith only[A,C,D,G,K,J,re,V,W,R,E,I,Q,S,O,j,M,N]
      ·linarith only[A,C,D,G,K,J,re,V,W,R,E,I,Q,S,O,j,M,N]
     ·linarith only[A,C,D,F,B,G,K,J,P,V,o,R,E,I,Q,S,O,M]
     ·linarith only[A,C,D,F,B,K,J,P,un,V,o,W,R,E,I,Q,S,YB]
     ·linarith only[A,C,D,B,m,G,K,J,re,V,R,E,I,Q,S,O,j,M]
     ·linarith only[A,C,D,F,B,m,G,K,J,P,V,R,E,I,Q,S,O,M]
     ·linarith only[A,C,D,F,B,G,K,J,P,V,o,R,E,I,Q,S,O,M]
    ·linarith only[A,C,D,F,B,G,K,J,V,o,R,E,I,Q,S,O,s,j]
    ·rcases h.ucM with M|M|M|M|⟨M,YB⟩|M|M|M
     ·linarith only[A,O,M]
     ·linarith only[A,f,M]
     ·rcases h.noGPay with N|⟨N,d⟩|N
      ·linarith only[A,F,B,m,hz.hw,E,s,M,N]
      ·linarith only[A,O,N]
      ·rcases h.zero67 with l|l|l|⟨l,YI⟩|l|l|l
       ·linarith only[A,O,l]
       ·linarith only[A,f,l]
       ·linarith only[A,C,D,F,B,G,K,J,V,R,E,I,Q,S,O,j,M,l]
       ·linarith only[A,C,D,B,G,K,J,un,V,W,hz.hw,E,I,Q,S,M,l,YI]
       ·linarith only[A,C,D,G,K,J,re,V,W,R,E,I,Q,S,O,j,M,l]
       ·linarith only[A,C,D,G,K,J,re,V,W,R,E,I,Q,S,O,j,M,l]
       ·linarith only[A,C,D,G,K,J,re,V,W,R,E,I,Q,S,O,j,M,l]
     ·linarith only[A,C,D,F,B,G,K,J,P,V,o,R,E,I,Q,S,O,M]
     ·rcases ubS (show (a-a%2)%2=0 by omega) (by decide) (0) with N|N
      ·linarith only[A,C,D,B,G,K,J,un,V,ay,W,hz.hw,E,I,Q,S,M,YB,N]
      ·linarith only[A,C,D,B,K,J,P,un,V,o,W,R,hz.hw,E,I,Q,S,M]
     ·linarith only[A,C,D,F,B,m,G,K,J,V,R,E,I,Q,S,O,j,M]
     ·rcases ubS (show (a-a%2)%2=0 by omega) (by decide) (0) with N|N
      ·linarith only[A,C,D,G,K,J,re,V,ay,W,R,E,I,Q,S,O,j,M,N]
      ·linarith only[A,C,D,F,B,G,K,J,P,V,o,R,E,I,Q,S,O,M]
     ·linarith only[A,C,D,F,B,G,K,J,P,V,o,R,E,I,Q,S,O,M]
    ·rcases h.zero67 with M|M|M|⟨M,YB⟩|M|M|M
     ·linarith only[A,O,M]
     ·linarith only[A,f,M]
     ·rcases h.ucM with N|N|N|N|⟨N,d⟩|N|N|N
      ·linarith only[A,O,N]
      ·linarith only[A,f,N]
      ·linarith only[A,C,D,F,B,G,K,J,V,R,E,I,Q,S,O,j,M,N]
      ·linarith only[A,C,D,F,K,J,P,V,o,W,R,hz.hw,E,I,Q,S,O,N]
      ·linarith only[A,C,D,F,K,J,P,un,V,o,W,R,hz.hw,E,I,Q,S,d]
      ·linarith only[A,C,D,F,B,G,K,J,V,o,R,E,I,Q,S,O,j,N]
      ·linarith only[A,C,D,F,B,G,K,J,P,V,o,R,E,I,Q,S,O,N]
      ·linarith only[A,C,D,F,B,G,K,J,P,V,o,R,E,I,Q,S,O,N]
     ·rcases h.ucM with N|N|N|N|⟨N,d⟩|N|N|N
      ·linarith only[A,O,N]
      ·linarith only[A,f,N]
      ·linarith only[A,C,D,B,G,K,J,un,V,W,hz.hw,E,I,Q,S,j,YB,N]
      ·linarith only[A,C,D,F,K,J,P,V,o,W,R,hz.hw,E,I,Q,S,O,N]
      ·linarith only[A,C,D,B,K,J,P,un,V,o,W,R,hz.hw,E,I,Q,S,N]
      ·linarith only[A,C,D,F,B,G,K,J,V,o,R,E,I,Q,S,O,j,N]
      ·linarith only[A,C,D,F,B,G,K,J,P,V,o,R,E,I,Q,S,O,N]
      ·linarith only[A,C,D,F,B,G,K,J,P,V,o,R,E,I,Q,S,O,N]
     ·linarith only[A,C,D,F,B,G,K,J,V,o,R,E,I,Q,S,O,j,M]
     ·rcases h.ucM with N|N|N|N|⟨N,d⟩|N|N|N
      ·linarith only[A,O,N]
      ·linarith only[A,f,N]
      ·linarith only[A,C,D,G,K,J,re,V,W,R,E,I,Q,S,O,j,M,N]
      ·linarith only[A,C,D,F,B,G,K,J,P,V,o,R,E,I,Q,S,O,N]
      ·linarith only[A,C,D,F,B,G,K,J,P,V,o,R,E,I,Q,S,O,d]
      ·linarith only[A,C,D,F,B,G,K,J,V,o,R,E,I,Q,S,O,j,N]
      ·linarith only[A,C,D,F,B,G,K,J,P,V,o,R,E,I,Q,S,O,N]
      ·linarith only[A,C,D,F,B,G,K,J,P,V,o,R,E,I,Q,S,O,N]
     ·rcases h.ucM with N|N|N|N|⟨N,d⟩|N|N|N
      ·linarith only[A,O,N]
      ·linarith only[A,f,N]
      ·linarith only[A,C,D,G,K,J,re,V,W,R,E,I,Q,S,O,j,M,N]
      ·linarith only[A,C,D,F,B,G,K,J,P,V,o,R,E,I,Q,S,O,N]
      ·linarith only[A,C,D,F,B,G,K,J,P,V,o,R,E,I,Q,S,O,d]
      ·linarith only[A,C,D,F,B,G,K,J,V,o,R,E,I,Q,S,O,j,N]
      ·linarith only[A,C,D,F,B,G,K,J,P,V,o,R,E,I,Q,S,O,N]
      ·linarith only[A,C,D,F,B,G,K,J,P,V,o,R,E,I,Q,S,O,N]
   ·linarith only[A,C,D,B,G,K,h.pay.floor,un,rb,o,W,az,hz.hw,E,I,Q,YE,S]
  ·have S:-512≤yJ:=by clear * - jet E h;have:=h.cz;omega
   obtain ⟨YD,Q⟩:=ugc (mix) E (by decide)
   rcases h.cash67 with O|⟨O,f⟩
   ·rcases h.noGPay with M|⟨M,YB⟩|M
    ·linarith only[A,F,B,m,h.b0,h.so,az,hz.hw,E,M]
    ·linarith only[A,O,M]
    ·rcases h.ucJ with ⟨N,d⟩|⟨N,d⟩|⟨N,d,YF,YC⟩|⟨N,d,YF,YC⟩|⟨N,d,YF,YC⟩|⟨N,d,YF,YC⟩|⟨N,d,YF,YC⟩
     ·linarith only[A,O,N]
     ·linarith only[A,C,D,n,B,K,J,P,un,V,o,W,E,I,Q,S,M,d]
     ·linarith only[A,C,D,F,B,m,G,K,J,P,V,R,E,I,Q,S,O,YC]
     ·linarith only[A,C,D,n,B,K,J,P,un,V,o,W,R,E,I,Q,S,YC]
     ·linarith only[A,C,D,F,B,G,K,J,V,o,R,E,I,Q,S,O,YF,YC]
     ·linarith only[A,C,D,n,x,K,J,P,un,V,o,W,E,I,Q,S,M,YC]
     ·linarith only[A,C,D,n,x,K,J,P,un,V,o,W,E,I,Q,S,M,YC]
   ·linarith only[A,C,D,B,K,J,h.pay.floor,re,ue,W,R,az,hz.hw,E,I,Q,S,f]
  ·have S:-512≤yJ:=by clear * - jet E h;have:=h.cz;omega
   obtain ⟨YD,Q⟩:=ugT (mix) E (by decide)
   rcases h.noGPay with O|⟨O,f⟩|O
   ·linarith only[A,F,B,m,h.b0,h.so,az,hz.hw,E,O]
   ·rcases h.cash67 with M|⟨M,YB⟩
    ·linarith only[A,O,M]
    ·linarith only[A,C,D,B,K,J,h.pay.floor,re,ur,W,R,az,hz.hw,E,I,Q,S,YB]
   ·linarith only[A,C,D,G,K,J,YG,re,o,W,R,az,hz.hw,E,I,Q,S,O]
  ·have S:-512≤yJ:=by clear * - jet E h;have:=h.cz;omega
   rcases uqo (mix) E (by decide) with ⟨YD,Q,YE⟩|⟨YD,Q,YE⟩|⟨YD,Q⟩
   ·linarith only[A,C,D,x,K,J,U,V,uv,uk,o,kz,YH,E,I,YE,S]
   ·linarith only[A,C,D,x,K,U,V,uv,uk,o,kz,YH,E,I,Q,YE,S]
   ·linarith only[A,C,D,x,K,J,U,V,uv,uk,o,kz,YH,I,YD,Q,S]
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
  have W:-512≤yJ:=by norm_num[urn,eSpec] at jet;exact jet
  rcases cost with ⟨B,F⟩|⟨B,F⟩|⟨B,F,m⟩|⟨B,F,m⟩|⟨B,F⟩
  ·rcases ulh (ucN mix hp) B (by decide) with ⟨j,N⟩|⟨j,N,P⟩
   ·rcases hf with K|K
    ·rcases ubV hb0 (by decide) (-49) with n|n
     ·linarith only[A,D,E,h.q.hv.2,S,M,h.pay.floor,un,x,uk,f,R,s,lf,F,N,W,K,n]
     ·rcases ubS h.q.hp (by decide) (127) with V|V
      ·linarith only[A,D,h.q.hv.2,S,M,I,h.pay.floor,un,uk,yn,ya,f,R,s,F,N,W,K,n,V]
      ·linarith only[A,D,E,h.q.hv.2,h.q.hK,S,M,I,h.pay.floor,x,uk,f,R,s,F,N,W,n,V]
    ·linarith only[A,D,J,E,O,d,Q,M,C,I,x,yn,ya,f,R,B,F,N,W,K]
   ·rcases hf with K|K
    ·linarith only[A,D,J,E,S,Q,M,C,g,l,f,R,s,F,j,P,W,K]
    ·linarith only[A,D,J,E,O,d,Q,M,C,I,x,yn,ya,f,R,B,F,P,W,K]
  ·obtain ⟨j,N,P⟩:=uet (ucN mix hp) B (by decide)
   rcases hf with K|K
   ·linarith only[A,D,J,E,S,Q,M,C,g,l,f,R,s,B,F,P,W,K]
   ·rcases h.far1 R more B with n|n
    ·rcases ubS h.q.hp (by decide) (70) with V|V
     ·rcases step53 i (0) with U|U
      ·rcases step53 e (0) with o|o
       ·linarith only[A,O,h.q.ha,d,Q,R,B,K,V,U,o]
       ·rcases ubS h.q.hp (by decide) (69) with YA|YA
        ·linarith only[A,h.q.he.2,O,h.q.ha,d,Q,R,B,K,U,YA]
        ·rcases h.vCases with YB|⟨YB,YD,YH,YC,YG,YF⟩
         ·linarith only[A,D,d,S,Q,M,C,g,x,f,R,B,F,P,W,K,o,YA,YB]
         ·linarith only[A,h.q.he.2,R,B,K,V,YD,YC]
      ·linarith only[A,D,O,d,Q,M,C,I,x,yn,ya,f,R,s,B,F,P,W,K,U]
     ·rcases h.cash67 with U|⟨U,YL⟩
      ·linarith only[A,D,J,E,S,Q,M,C,g,f,R,s,B,F,P,W,V,U]
      ·rcases h.uCases with o|⟨o,YK,YE,YJ,YI⟩
       ·linarith only[A,D,J,E,S,Q,M,C,f,R,s,B,F,P,W,V,U,o]
       ·linarith only[A,D,J,E,O,d,Q,M,C,l,f,R,B,F,P,W,K,U,YE]
    ·linarith only[A,D,J,E,O,d,Q,M,C,I,x,yn,ya,f,B,F,P,W,K,n]
  ·rcases umh (ucN mix hp) B (by decide) with ⟨j,N,P⟩|⟨j,N⟩
   ·rcases hf with K|K
    ·linarith only[A,J,E,S,Q,M,C,g,l,f,R,s,B,m,N,P,W,K]
    ·linarith only[A,J,E,d,Q,M,C,I,un,x,yn,ya,f,R,gr,m,N,P,W,K]
   ·linarith only[A,D,E,S,M,h.pay.floor,g,l,x,f,R,s,hw,gr,her,m,j,N,W]
  ·obtain ⟨j,N⟩:=uqh (ucN mix hp) B (by decide)
   linarith only[A,D,E,S,M,h.pay.floor,g,l,x,f,R,s,hw,gr,her,B,m,N,W]
  ·obtain ⟨j,N⟩:=uqi (ucN mix hp) B (by decide)
   linarith only[A,D,E,S,M,h.pay.floor,g,l,x,f,R,s,hw,gr,her,B,F,N,W]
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
   rcases align75e1 eqn (lo.trans um67) eqn2 (lo.trans ur67) eqn3 ud (by decide) with ⟨⟨wx0,wx1⟩,⟨wx2,wx3⟩,S⟩|⟨⟨wx0,wx1,wx2,wx3⟩,⟨wx4,wx5,wx6,wx7⟩,S⟩|⟨⟨wx0,wx1,wx2,wx3⟩,⟨wx4,wx5,wx6,wx7⟩,S⟩|⟨⟨wx0,wx1,wx2⟩,⟨wx3,wx4,wx5⟩,S⟩
   ·rcases nu with F|F
    ·rcases ubS h.q.hp (by decide) (66) with O|O
     ·linarith only[A,h.q.he.2,P,h.q.hv.2,h.q.ha,U,hs,wx0,F,O]
     ·linarith only[A,I,J,E,P,Q,N,B,C,m,o,s,U,hk,hs,hL,wx0,wx1,wx3,S,F]
    ·rcases h.cash67 with O|⟨O,g⟩
     ·linarith only[A,I,E,V,Q,N,B,x,j,U,W,hs,hL,wx0,wx1,wx3,S,F,O]
     ·linarith only[A,I,E,V,Q,N,B,l,j,U,W,hs,hL,wx0,wx1,wx3,S,F,O]
   ·rcases nu with F|F
    ·linarith only[A,I,J,E,P,Q,N,B,C,m,o,s,U,hk,hs,wx0,wx1,wx3,wx7,S,F]
    ·linarith only[A,I,J,E,V,Q,N,B,x,j,U,W,hs,wx0,wx1,wx3,wx7,S,F]
   ·rcases nu with F|F
    ·linarith only[A,I,J,E,P,Q,N,B,C,m,o,s,U,hk,hs,wx0,wx1,wx3,wx7,S,F]
    ·rcases h.cash67 with O|⟨O,g⟩
     ·rcases step53 k (21) with n|n
      ·linarith only[A,I,P,h.b0,Q,N,B,x,U,W,hk,wx0,wx1,wx3,wx7,S,F,O,n]
      ·linarith only[A,I,E,V,Q,N,B,x,j,U,W,hs,wx0,wx1,wx3,wx7,S,F,O]
     ·linarith only[A,I,E,V,Q,N,B,l,j,U,W,hs,wx0,wx1,wx3,wx7,S,F,O]
   ·rcases nu with F|F
    ·linarith only[A,I,J,E,h.q.hs,V,N,B,C,m,uk,d,hs,rv,lmu,K,wx2,wx5,S,F]
    ·linarith only[A,I,J,E,V,Q,N,B,C,un,d,hs,rv,K,wx0,wx2,wx5,S]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,ubL,ubM] at y
   have y2:=rest2 (by omega)
   simp only[ubq,psiSpec] at y2
   have y71:-384+3*U67≤yT:=by linarith only[y,um67]
   have w71:-256+2*U67≤yW:=by linarith only[y2,ur67]
   have S:=rest3 (by omega)
   norm_num[urn,eSpec] at S
   rcases nu with f|f
   ·linarith only[A,J,E,P,Q,N,B,C,m,o,s,cm,hk,hs,hL,lmu,K,y71,w71,S,f]
   ·linarith only[A,J,E,V,Q,N,B,C,d,cm,W,hk,rv,lmu,K,y71,w71,S,f]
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
  have hw:r+1≤w:=high.hw
  obtain ⟨lm,la,lb⟩:=h.peak high
  obtain ⟨rest,hb2,hb3,one,se⟩:=cost
  rcases h.bucket hg with J|⟨J,YJ⟩|⟨J,YJ⟩|⟨J,YJ⟩
  ·specialize one J
   simp only[Main,Mode53.spec,ubL,ubM] at one
   have extra:=mainY J
   simp only[Main,ubq,psiSpec] at extra
   specialize jm J
   simp only[Main,urn,eSpec] at jm
   rcases one with ⟨C,N,U,YA⟩|⟨C,N,U⟩|⟨C,N,U⟩|⟨C,N⟩|⟨C,N,U,YA⟩|⟨C,N,U⟩|⟨C,N,U,_⟩|⟨C,N⟩
   ·have j:-512≤yJ:=by clear * - jm C;omega
    obtain ⟨YH,o,x,YG⟩:=compatibleMain67x0 (extra) C (by decide)
    linarith only[A,E,YI,YM,d,s,hg,hw,B,C]
   ·have j:0≤yJ:=by clear * - jm C;omega
    obtain ⟨YH,o,x⟩:=compatibleMain67x1 (extra) C (by decide)
    linarith only[A,E,YI,YM,d,s,hg,hw,B,C]
   ·have j:-256≤yJ:=by clear * - jm C;omega
    obtain ⟨YH,o,x⟩:=uqj (extra) C (by decide)
    linarith only[A,D,E,d,s,K,F,S,av,hg,g,hw,B,la,C,N,U,x,j]
   ·have j:-256≤yJ:=by clear * - jm C;omega
    obtain ⟨YH,o⟩:=uqk (extra) C (by decide)
    rcases ubS h.q.hp (by decide) (57) with W|W
    ·linarith only[A,D,P,E,d,s,K,F,S,un,av,hg,g,B,C,N,o,j,W]
    ·rcases h.cash67 with M|⟨M,V⟩
     ·rcases h.ueM high with ⟨Q,YB⟩|Q|⟨Q,YB,YF,YK⟩|⟨Q,YB,YF,YK⟩
      ·linarith only[A,M,Q]
      ·linarith only[A,D,P,I,O,R,K,F,ut,g,B,J,C,N,o,j,W,M,Q]
      ·linarith only[A,D,P,I,O,d,s,K,F,ut,hg,g,B,C,N,o,j,M,YB]
      ·linarith only[A,YE,E,YI,d,s,hg,hw,B,C,YF]
     ·rcases h.uCases with Q|⟨Q,YB,YF,YK,YO⟩
      ·linarith only[A,D,P,I,O,R,s,K,F,g,J,C,N,o,j,W,M,Q]
      ·linarith only[A,D,P,I,O,E,d,s,K,F,uv,hg,B,C,N,o,j,M,YF]
   ·have j:-512≤yJ:=by clear * - jm C;omega
    obtain ⟨YH,o,x,YG⟩:=uql (extra) C (by decide)
    rcases ubS h.q.hp (by decide) (51) with W|W
    ·rcases step53 i (0) with M|M
     ·rcases step53 e (0) with Q|Q
      ·linarith only[A,E,YM,d,hg,B,la,C,W,M,Q]
      ·rcases ubS h.q.hp (by decide) (50) with m|m
       ·linarith only[A,YE,E,YM,d,hg,B,la,C,M,m]
       ·linarith only[A,D,d,R,s,K,F,ut,av,hg,B,la,C,N,YA,YG,j,Q,m]
     ·linarith only[A,D,E,d,K,F,S,ut,av,hg,g,B,la,C,N,YA,YG,j,M]
    ·rcases h.cash67 with M|⟨M,V⟩
     ·linarith only[A,D,I,O,R,s,K,F,ut,g,J,C,N,YA,YG,j,W,M]
     ·rcases h.uCases with Q|⟨Q,YB,YF,YK,YO⟩
      ·linarith only[A,D,I,O,R,s,K,F,g,J,C,N,YA,YG,j,W,M,Q]
      ·rcases ubS h.q.hp (by decide) (52) with m|m
       ·rcases step53 i (0) with YD|YD
        ·linarith only[A,D,E,d,s,K,F,uv,hg,B,C,N,YA,YG,j,M,YF,m,YD]
        ·linarith only[A,D,E,s,K,F,um,g,B,J,C,N,YA,YG,j,W,M,V,YD]
       ·linarith only[A,D,I,O,E,d,s,K,F,uv,B,J,C,N,YA,YG,j,V,m]
   ·have j:0≤yJ:=by clear * - jm C;omega
    obtain ⟨YH,o,x⟩:=uqm (extra) C (by decide)
    rcases ubS h.q.hp (by decide) (44) with W|W
    ·linarith only[A,D,P,E,d,K,F,S,un,av,hg,g,B,la,C,U,x,j,W]
    ·rcases step53 e (0) with M|M
     ·rcases step53 k (83) with Q|Q
      ·linarith only[A,E,d,s,g,C,W,M,Q]
      ·linarith only[A,D,P,O,R,K,F,S,av,g,B,J,C,U,x,j,W,M,Q]
     ·rcases ubS (show (a-a%2)%2=0 by omega) (by decide) (1) with Q|Q
      ·rcases h.cash67 with m|⟨m,YT⟩
       ·linarith only[A,D,P,O,s,K,F,un,ut,uv,B,la,J,C,U,x,j,W,M]
       ·linarith only[A,D,P,O,d,s,K,F,av,B,J,C,U,x,j,W,M,m,YT]
      ·linarith only[A,D,P,O,d,s,K,F,um,ut,uv,ya,hg,B,C,U,x,j,M,Q]
   ·have j:-256≤yJ:=by clear * - jm C;omega
    obtain ⟨YH,o,x,_⟩:=uiO (extra) C (by decide)
    rcases h.cash67 with W|⟨W,YC⟩
    ·rcases h.ubv high with ⟨M,V⟩|⟨M,V,l,n⟩|⟨M,V,l,n⟩|⟨M,V,l,n,YL⟩|⟨M,V,l,n,YL⟩
     ·linarith only[A,W,M]
     ·rcases ubS h.q.hp (by decide) (42) with Q|Q
      ·rcases step53 p (373) with m|m
       ·linarith only[A,YE,E,YI,B,J,C,V,n,Q,m]
       ·linarith only[A,D,YE,E,R,K,ut,yn,ya,hg,f,lm,C,N,U,x,j,W,Q,m]
      ·rcases step53 p (399) with m|m
       ·rcases h.vCases with YD|⟨YD,YN,YS,YR,YQ,YP⟩
        ·linarith only[A,D,R,K,ut,g,B,J,C,N,U,x,j,W,V,n,Q,m,YD]
        ·linarith only[A,YI,B,f,J,C,n,m,YD,YN]
       ·rcases h.vCases with YD|⟨YD,YN,YS,YR,YQ,YP⟩
        ·linarith only[A,D,I,O,R,K,ut,B,J,C,N,U,x,j,W,V,Q,m,YD]
        ·linarith only[A,D,O,R,K,S,g,B,J,C,N,U,x,j,n,Q,YD,YN,YP]
     ·rcases h.vCases with Q|⟨Q,YB,YF,YK,YO,YU⟩
      ·rcases ubS h.q.hp (by decide) (42) with m|m
       ·linarith only[A,YE,YM,hg,lm,V,Q,m]
       ·linarith only[A,D,O,R,K,ut,B,lm,J,C,N,U,x,j,W,V,n,Q,m]
      ·linarith only[A,YE,O,f,l,Q,YB]
     ·linarith only[A,D,I,E,R,K,ut,g,B,lm,J,C,N,U,x,j,W,V,n]
     ·linarith only[A,D,I,E,R,K,ut,g,B,lm,J,C,N,U,x,j,W,V,n]
    ·rcases ubS h.q.hp (by decide) (43) with M|M
     ·rcases h.uCases with Q|⟨Q,YB,YF,YK,YO⟩
      ·rcases ubS h.q.hp (by decide) (42) with m|m
       ·linarith only[A,D,R,K,h.pay.floor,yn,ya,g,B,f,lm,J,C,N,U,x,j,YC,Q,m]
       ·linarith only[A,D,I,O,R,K,h.pay.floor,g,B,lm,J,C,N,U,x,j,YC,Q,m]
      ·linarith only[A,D,R,K,h.pay.floor,uv,g,B,lm,J,C,N,U,x,j,YC,M,Q,YF]
     ·linarith only[A,D,I,O,R,K,h.pay.floor,uv,g,B,high.w5,J,C,N,U,x,j,YC,M]
   ·have j:-512≤yJ:=by clear * - jm C;omega
    obtain ⟨YH,o⟩:=ued (extra) C (by decide)
    rcases se J C with ⟨W,YC⟩|W
    ·simp only at YC
     rcases h.ubv high with ⟨M,V⟩|⟨M,V,l,n⟩|⟨M,V,l,n⟩|⟨M,V,l,n,YL⟩|⟨M,V,l,n,YL⟩
     ·rcases h.cash67 with Q|⟨Q,YB⟩
      ·linarith only[A,M,Q]
      ·linarith only[A,D,P,I,O,R,K,h.pay.floor,av,g,B,f,lm,J,C,o,YC,j,YB]
     ·rcases ubS h.q.hp (by decide) (42) with Q|Q
      ·linarith only[A,D,P,E,R,K,ut,yn,ya,g,B,f,J,C,o,YC,j,M,n,Q]
      ·linarith only[A,D,P,O,R,K,ut,g,B,J,C,o,YC,j,M,V,l,n,Q]
     ·linarith only[A,D,P,O,R,K,ut,g,f,high.w5,lm,J,C,o,YC,j,M,V,n]
     ·linarith only[A,D,P,I,E,R,K,ut,g,B,lm,J,C,o,YC,j,M,V,n]
     ·linarith only[A,D,P,I,E,R,K,ut,g,B,lm,J,C,o,YC,j,M,V,n]
    ·rcases h.ubv high with ⟨M,V⟩|⟨M,V,l,n⟩|⟨M,V,l,n⟩|⟨M,V,l,n,YL⟩|⟨M,V,l,n,YL⟩
     ·rcases h.cash67 with Q|⟨Q,YB⟩
      ·linarith only[A,M,Q]
      ·linarith only[A,D,P,I,O,R,K,h.pay.floor,av,g,B,f,lm,J,N,o,W,j,YB]
     ·linarith only[A,D,P,I,E,R,K,ut,g,B,f,J,N,o,W,j,M,V,n]
     ·linarith only[A,D,P,O,R,K,ut,g,f,high.w5,lm,J,N,o,W,j,M,V,n]
     ·linarith only[A,D,P,I,E,R,K,ut,g,B,lm,J,N,o,W,j,M,V,n]
     ·linarith only[A,D,P,I,E,R,K,ut,g,B,lm,J,N,o,W,j,M,V,n]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,ubL,ubM] at y
   have y2:=restY (by omega)
   simp only[ubq,psiSpec] at y2
   have j:=jr (by omega)
   norm_num[urn,eSpec] at j
   linarith only[A,P,I,O,E,R,s,K,F,S,av,B,f,la,J,YJ,y,y2,j]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,ubL,ubM] at y
   have y2:=restY (by omega)
   simp only[ubq,psiSpec] at y2
   have j:=jr (by omega)
   norm_num[urn,eSpec] at j
   linarith only[A,P,I,O,E,R,s,K,F,S,av,cm,B,f,la,J,y,y2,j]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,ubL,ubM] at y
   have y2:=restY (by omega)
   simp only[ubq,psiSpec] at y2
   have j:=jr (by omega)
   norm_num[urn,eSpec] at j
   linarith only[A,P,I,O,E,R,s,K,F,S,av,B,f,la,J,YJ,y,y2,j]
end ProximityPrize.SubmissionBinaryLower.ube.ubf
end
namespace ProximityPrize.SubmissionBinaryLower.uga.Frame
open Lean (RArray)
open FQ RationalRows ube.ubf
set_option maxRecDepth 25000
set_option maxHeartbeats 240000000
theorem LF5181j (z:Site74) (J:ℚ) (b:J+512≤2*(2*(z.x18-z.x19)+(z.x15-2*z.x19))) (pay:∀ (d:Line53) (C E:ℤ),ule .e .psi 128 d C E → 0≤d.total 128 z.db (2*z.dt+z.du) (z.back+z.boost) z.dt z.x14 ((z.x18-z.x19)/2) z.x10 (z.x17+z.x15-z.x19) (z.x15-2*z.x19) (z.x4+z.x5) z.x5 z.x6 (z.x8-z.x27) z.joint z.cr z.xr z.sr+C*z.mix+E*J):F5181 z:=by
 have h:=pay ⟨30339569,26683295,-32687780,5591757,20885500,-26477117,-4403145,0,4000000010,43598271,644031,1665812,-11552465,4252893,1091719,0,616899⟩ (16225) (384062) ⟨by decide,by decide,by decide,jet75ek215k6⟩
 dsimp only [F5181,holds,coords,R5181,qval,coord]
 norm_num [Line53.total,Line53.offset] at h
 linear_combination (4:ℚ)/2*h + (1536248:ℚ)/2*b
theorem LF5222 (z:Site74) (pay:∀ (d:Line53) (C E:ℤ),ule .e .psi 128 d C E → 0≤d.total 128 z.db (2*z.dt+z.du) (z.back+z.boost) z.dt z.x14 ((z.x18-z.x19)/2) z.x10 (z.x17+z.x15-z.x19) (z.x15-2*z.x19) (z.x4+z.x5) z.x5 z.x6 (z.x8-z.x27) z.joint z.cr z.xr z.sr+C*z.mix+E*z.JB):F5222 z:=by
 have h:=pay ⟨30339569,26683295,-32687780,5591757,20885500,-26477117,-4403145,0,4000000010,43598271,644031,1665812,-11552465,4252893,1091719,0,616899⟩ (16225) (384062) ⟨by decide,by decide,by decide,jet75ek215k6⟩
 dsimp only [F5222,holds,coords,R5222,qval,coord]
 norm_num [Line53.total,Line53.offset] at h
 linear_combination (2:ℚ)/1*h
end ProximityPrize.SubmissionBinaryLower.uga.Frame

section
set_option maxHeartbeats 95000000
set_option maxRecDepth 7600
namespace ProximityPrize.SubmissionBinaryLower.ube.ubf
theorem cast75xj33k0:Rules53 .a 64 ⟨1040305,773689,239975,74765,445253,-519878,74718,0,298039,1039815,26663,49949,-408642,99345,25205,19864,16556⟩:=by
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
  rcases cost with ⟨F,G,V,n⟩|⟨F,G,V,n,YF⟩|⟨F,G⟩|⟨F,G,V⟩|⟨F,G⟩|⟨F,G,V⟩|⟨F,G,V⟩|⟨F,G⟩
  ·rcases h.ucJ with ⟨W,x⟩|⟨W,x⟩|⟨W,x,YC,YG⟩|⟨W,x,YC,YG⟩|⟨W,x,YC,YG⟩|⟨W,x,YC,YG⟩|⟨W,x,YC,YG⟩
   ·linarith only[B,U,A,h.q.hs,I,K,Q,ur,ue,g,F,G,V,n,W]
   ·rcases ubS h.q.hp (by decide) (0) with m|m
    ·rcases h.neg hz with O|⟨O,j⟩
     ·linarith only[B,A,J,h.b0,I,K,Q,re,f,hz.hw,F,G,V,n,W]
     ·linarith only[B,U,A,I,K,Q,re,f,g,F,G,V,n,W,O]
    ·linarith only[B,C,U,A,I,h.so,K,Q,f,F,G,V,n,W,m]
   ·linarith only[B,d,U,A,I,K,Q,f,S,F,G,V,n,W,x,YC]
   ·linarith only[B,d,U,A,I,K,Q,f,S,F,G,V,n,W,x,YC]
   ·linarith only[B,d,U,A,I,K,Q,f,S,F,G,V,n,W,x,YC]
   ·linarith only[B,U,A,I,K,f,l,S,F,G,V,n,W,x,YC,YG]
   ·linarith only[B,A,I,h.so,K,f,l,S,F,G,V,n,W,x,YC,YG]
  ·rcases h.noGPay with W|⟨W,x⟩|W
   ·rcases step53 k (2) with m|m
    ·linarith only[B,U,A,h.q.hs,I,Q,un,f,ue,g,F,G,V,n,YF]
    ·linarith only[B,U,A,I,Q,YH,f,av,ue,F,G,V,n,YF,W,m]
   ·linarith only[B,U,A,h.q.hs,I,Q,ur,ue,g,F,G,V,n,YF,W]
   ·linarith only[B,U,A,h.q.hs,I,Q,YH,ur,ue,g,F,G,V,n,YF]
  ·rcases step53 p (372) with W|W
   ·rcases h.noGPay with m|⟨m,YI⟩|m
    ·linarith only[B,D,E,C,A,M,I,K,Q,um,f,S,az,F,G,m]
    ·rcases h.cash67 with O|⟨O,j⟩
     ·linarith only[m,O]
     ·linarith only[B,D,E,C,A,J,I,K,h.pay.floor,av,ur,YD,S,F,G,j]
    ·rcases h.ucJ with ⟨O,j⟩|⟨O,j⟩|⟨O,j,YE,o⟩|⟨O,j,YE,o⟩|⟨O,j,YE,o⟩|⟨O,j,YE,o⟩|⟨O,j,YE,o⟩
     ·rcases h.cash67 with R|⟨R,YB⟩
      ·linarith only[O,R]
      ·linarith only[B,D,E,C,A,M,I,K,av,YD,S,az,F,G,m,YB]
     ·linarith only[B,D,E,C,A,I,K,N,f,l,F,G,W,m,O,j]
     ·rcases h.ucM with R|R|R|R|⟨R,YB⟩|R|R|R
      ·linarith only[O,R]
      ·linarith only[j,R]
      ·linarith only[B,D,E,C,A,J,I,K,f,S,F,G,O,YE,o,R]
      ·rcases ubS h.q.hp (by decide) (5) with P|P
       ·rcases ubS (show (a-a%2)%2=0 by omega) (by decide) (10) with s|s
        ·linarith only[B,D,E,C,A,I,K,N,f,ay,l,hz.hw,F,G,O,R,s]
        ·linarith only[B,D,E,C,A,I,K,N,f,l,S,F,G,O,R,P]
       ·linarith only[B,D,E,C,A,I,K,h.pay.floor,f,l,az,hz.hw,F,G,O,P]
      ·linarith only[B,D,E,A,J,I,K,N,f,l,S,F,G,O,R,YB]
      ·linarith only[B,D,E,C,A,J,I,K,f,l,hz.hw,F,G,O,YE,R]
      ·linarith only[B,D,E,C,A,J,I,K,N,f,l,hz.hw,F,G,O,R]
      ·linarith only[B,D,E,C,A,J,I,K,N,f,l,hz.hw,F,G,O,R]
     ·rcases h.zero67 with R|R|R|⟨R,YB⟩|R|R|R
      ·linarith only[O,R]
      ·linarith only[j,R]
      ·rcases h.ucM with P|P|P|P|⟨P,YA⟩|P|P|P
       ·linarith only[O,P]
       ·linarith only[C,j,P]
       ·linarith only[B,D,E,C,A,J,I,K,f,S,F,G,O,o,R,P]
       ·linarith only[B,D,E,C,A,I,K,N,f,l,S,F,G,O,o,P]
       ·linarith only[B,D,E,C,A,J,I,K,N,f,l,S,F,G,O,YA]
       ·linarith only[B,D,E,C,A,J,I,K,f,l,S,F,G,O,o,P]
       ·linarith only[B,D,E,C,A,M,J,I,K,N,f,S,F,G,O,P]
       ·linarith only[B,D,E,C,A,M,J,I,K,N,f,S,F,G,O,P]
      ·rcases h.ucM with P|P|P|P|⟨P,YA⟩|P|P|P
       ·linarith only[O,P]
       ·linarith only[j,P]
       ·linarith only[B,D,E,A,J,I,K,f,S,hz.hw,F,G,O,R,YB,P]
       ·linarith only[B,D,E,C,A,I,K,N,f,l,S,F,G,O,R,P]
       ·linarith only[B,D,E,C,A,M,J,I,K,N,f,S,F,G,O,YA]
       ·linarith only[B,D,E,C,A,M,J,I,K,f,S,F,G,O,R,P]
       ·linarith only[B,D,E,C,A,M,J,I,K,N,f,S,F,G,O,P]
       ·linarith only[B,D,E,C,A,M,J,I,K,N,f,S,F,G,O,P]
      ·linarith only[B,D,E,C,A,M,J,I,K,f,S,F,G,O,o,R]
      ·linarith only[B,D,E,C,A,M,J,I,K,N,f,S,F,G,O,R]
      ·linarith only[B,D,E,C,A,M,J,I,K,N,f,S,F,G,O,R]
     ·linarith only[B,D,E,A,M,J,I,K,f,l,S,F,G,O,YE,o]
     ·rcases h.neg hz with R|⟨R,YB⟩
      ·rcases h.zero67 with P|P|P|⟨P,YA⟩|P|P|P
       ·linarith only[O,P]
       ·linarith only[j,P]
       ·rcases h.ucM with s|s|s|s|⟨s,YJ⟩|s|s|s
        ·linarith only[O,s]
        ·linarith only[C,j,s]
        ·linarith only[B,D,E,C,A,J,I,K,f,S,F,G,O,o,P,s]
        ·linarith only[B,D,E,C,A,M,I,K,N,f,S,F,G,O,o,s]
        ·linarith only[B,D,E,A,J,I,K,N,re,f,l,F,G,O,s,YJ]
        ·linarith only[B,D,E,C,A,M,J,I,K,f,S,F,G,O,o,s]
        ·linarith only[B,D,E,C,A,J,I,K,N,f,l,S,F,G,O,s]
        ·linarith only[B,D,E,C,A,J,I,K,N,f,l,S,F,G,O,s]
       ·linarith only[B,D,E,C,A,M,J,I,K,N,f,S,F,G,O,YA]
       ·linarith only[B,D,E,C,A,M,J,I,K,f,S,F,G,O,o,P]
       ·linarith only[B,D,E,C,A,M,J,I,K,N,f,S,F,G,O,P]
       ·linarith only[B,D,E,C,A,M,J,I,K,N,f,S,F,G,O,P]
      ·rcases h.zero67 with P|P|P|⟨P,YA⟩|P|P|P
       ·linarith only[O,P]
       ·linarith only[j,P]
       ·linarith only[B,D,E,C,U,J,I,K,N,f,YD,F,G,O,R,P]
       ·linarith only[B,D,E,A,J,I,K,N,re,f,ue,F,G,O,R,YA]
       ·linarith only[B,D,E,C,U,A,J,h.q.ha,I,K,f,F,G,O,R,P]
       ·linarith only[B,D,E,U,A,J,I,K,N,f,ue,F,G,O,R,P]
       ·linarith only[B,D,E,U,A,J,I,K,N,f,ue,F,G,O,R,P]
     ·rcases h.zero67 with R|R|R|⟨R,YB⟩|R|R|R
      ·linarith only[O,R]
      ·linarith only[j,R]
      ·rcases h.ucM with P|P|P|P|⟨P,YA⟩|P|P|P
       ·linarith only[O,P]
       ·linarith only[C,j,P]
       ·linarith only[B,D,E,C,A,J,I,K,f,S,F,G,O,o,R,P]
       ·linarith only[B,D,E,C,A,M,I,K,N,f,S,F,G,O,o,P]
       ·linarith only[B,D,E,A,J,I,K,N,re,f,l,F,G,O,P,YA]
       ·linarith only[B,D,E,C,A,J,I,K,f,l,S,F,G,O,o,P]
       ·linarith only[B,D,E,C,A,M,J,I,K,N,f,S,F,G,O,P]
       ·linarith only[B,D,E,C,A,M,J,I,K,N,f,S,F,G,O,P]
      ·rcases h.ucM with P|P|P|P|⟨P,YA⟩|P|P|P
       ·linarith only[O,P]
       ·linarith only[j,P]
       ·linarith only[B,D,E,C,A,J,I,K,f,S,F,G,O,o,YB,P]
       ·linarith only[B,D,E,C,A,I,K,N,f,l,S,F,G,O,R,P]
       ·linarith only[B,D,E,C,A,M,J,I,K,N,f,S,F,G,O,YA]
       ·linarith only[B,D,E,C,A,M,J,I,K,f,S,F,G,O,o,P]
       ·linarith only[B,D,E,C,A,M,J,I,K,N,f,S,F,G,O,P]
       ·linarith only[B,D,E,C,A,M,J,I,K,N,f,S,F,G,O,P]
      ·linarith only[B,D,E,C,A,M,J,I,K,f,S,F,G,O,o,R]
      ·linarith only[B,D,E,C,A,M,J,I,K,N,f,S,F,G,O,R]
      ·linarith only[B,D,E,C,A,M,J,I,K,N,f,S,F,G,O,R]
   ·linarith only[B,D,E,U,A,J,I,K,YH,ur,ue,S,F,G,W]
  ·rcases h.noGPay with W|⟨W,x⟩|W
   ·linarith only[B,D,E,C,A,M,I,Q,um,f,S,az,F,G,V,W]
   ·linarith only[B,D,E,C,A,M,J,I,h.pay.floor,yn,ya,YD,S,F,G,V,x]
   ·linarith only[B,D,E,C,A,M,I,f,av,YD,S,az,F,G,V,W]
  ·rcases h.noGPay with W|⟨W,x⟩|W
   ·linarith only[C,A,M,h.b0,h.so,az,hz.hw,F,W]
   ·linarith only[B,D,E,C,A,M,J,I,K,h.pay.floor,yn,ya,YD,S,F,G,x]
   ·linarith only[B,D,E,C,A,M,I,K,f,av,YD,S,az,F,G,W]
  ·rcases h.neg hz with W|⟨W,x⟩
   ·rcases ubS h.q.hp (by decide) (7) with m|m
    ·linarith only[A,l,g,F,m]
    ·rcases h.cash67 with O|⟨O,j⟩
     ·rcases step53 k (0) with R|R
      ·linarith only[B,D,U,A,h.q.hK,I,K,Q,f,g,F,G,V,m,O]
      ·linarith only[B,D,d,U,A,I,K,Q,f,F,G,V,W,O,R]
     ·rcases h.uCases with R|⟨R,YB,YK,YM,YL⟩
      ·linarith only[B,D,U,A,h.q.hK,I,K,Q,g,F,G,V,m,O,R]
      ·linarith only[B,D,d,U,A,I,K,Q,uk,F,G,V,m,j,R,YK]
   ·rcases h.cash67 with m|⟨m,YI⟩
    ·rcases ubS h.q.hp (by decide) (7) with O|O
     ·linarith only[A,l,g,F,O]
     ·rcases step53 k (2) with R|R
      ·linarith only[B,D,C,U,A,I,K,Q,f,F,G,V,W,m,O]
      ·linarith only[B,D,U,A,h.q.ha,I,K,Q,h.pay.floor,f,F,G,V,m,O,R]
    ·rcases ubS h.q.hp (by decide) (7) with O|O
     ·linarith only[A,l,g,F,O]
     ·linarith only[B,D,U,A,I,K,Q,um,av,g,F,G,V,W,YI,O]
  ·linarith only[B,D,E,d,U,A,I,Q,um,f,uk,g,F,G,V]
  ·linarith only[B,D,E,d,U,A,I,K,Q,um,f,uk,g,F,G]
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
  rcases ucN cost hp with ⟨E,A⟩|⟨E,A,J⟩|⟨E,A,J⟩|⟨E,A⟩
  ·rcases hf with F|F
   ·linarith only[P,I,C,B,R,Q,D,h.pay.floor,U,M,S,j,N,K,f,A,F]
   ·linarith only[P,I,C,O,B,R,h.so,Q,D,M,S,V,W,N,K,E,A,F]
  ·rcases hf with F|F
   ·linarith only[P,I,C,O,B,R,h.so,Q,D,U,M,N,K,E,J,F]
   ·linarith only[P,I,C,O,B,R,h.so,Q,D,M,S,V,W,N,K,A,J,F]
  ·rcases hf with F|F
   ·linarith only[I,C,O,B,R,h.so,Q,D,U,M,N,K,E,A,J,F]
   ·linarith only[I,C,O,B,R,Q,D,M,S,N,K,ef,gr,E,A,J,F]
  ·linarith only[P,I,C,B,R,Q,h.pay.floor,U,M,S,N,K,f,hw,gr,E,A]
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
  have rv:2*v≤r:=by have :=h.q.hv;have :=n;by_cases t:v=1<;>[have :=hv t;skip]<;>omega
  obtain ⟨M,nu,lmu,xmu,nuq,rest,eqn⟩:=cost
  rcases h.step W with J|J
  ·specialize eqn J
   simp only[Mode53.spec,ubL,ubM] at eqn
   rcases eqn with ⟨I,P⟩|⟨I,P,Q,S⟩|⟨I,P,Q,S⟩|⟨I,P,Q⟩
   ·rcases nu with F|F
    ·linarith only[E,C,D,A,N,f,K,B,O,s,o,j,W,hk,hL,hX,I,P,F]
    ·linarith only[E,C,D,A,N,f,K,B,x,V,W,hk,hL,hX,I,P,F]
   ·rcases nu with F|F
    ·linarith only[E,C,D,A,N,f,K,B,O,s,o,j,W,hk,I,P,Q,S,F]
    ·linarith only[E,C,D,A,N,f,K,B,x,V,W,hk,I,P,Q,S,F]
   ·rcases nu with F|F
    ·linarith only[E,C,D,A,N,f,K,B,O,s,o,j,W,hk,I,P,Q,S,F]
    ·rcases step53 k (10) with R|R
     ·linarith only[E,A,N,f,K,B,x,V,W,l,hk,I,P,Q,S,F,R]
     ·linarith only[E,C,D,A,N,K,B,x,V,W,hk,I,P,Q,S,F,R]
   ·rcases nu with F|F
    ·linarith only[E,C,D,A,h.q.hs,N,K,B,O,s,m,o,j,hk,lmu,xmu,J,Q,F]
    ·rcases step53 k (1) with R|R
     ·rcases ubS (show (a-a%2)%2=0 by omega) (by decide) (0) with U|U
      ·linarith only[E,C,D,A,n,N,K,B,V,g,m,hk,J,I,P,Q]
      ·linarith only[E,C,D,A,N,K,B,h.limit,V,g,m,j,hk,J,I,P,Q,U]
     ·rcases step53 k (2) with U|U
      ·linarith only[E,C,D,A,n,N,K,B,V,m,hk,J,I,P,Q,R]
      ·linarith only[E,C,A,n,N,K,h.pay.floor,m,o,j,rb,l,hk,J,I,P,Q,U]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,ubL,ubM] at y
   rcases nu with I|I
   ·linarith only[C,D,A,N,f,K,B,O,s,o,j,d,hs,hX,lmu,xmu,J,y,I]
   ·rcases uca nuq with F|⟨F,YA⟩
    ·linarith only[C,D,A,N,f,K,B,x,V,d,hk,lmu,xmu,J,y,I,F]
    ·rcases step53 k (2) with R|R
     ·linarith only[C,D,A,n,N,K,B,V,g,m,d,hk,xmu,J,y,I,F]
     ·linarith only[C,A,N,K,h.pay.floor,s,m,d,rb,l,hk,xmu,J,y,I,F,YA,R]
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
  have hw:r+1≤w:=high.hw
  obtain ⟨lm,la,lb⟩:=h.peak high
  obtain ⟨rest,hb2,hb3,one,se⟩:=cost
  rcases h.bucket hg with I|⟨I,YA⟩|⟨I,YA⟩|⟨I,YA⟩
  ·specialize one I
   simp only[Main,Mode53.spec,ubL,ubM] at one
   rcases one with ⟨D,F,O,YG⟩|⟨D,F,O⟩|⟨D,F,O⟩|⟨D,F⟩|⟨D,F,O,YG⟩|⟨D,F,O⟩|⟨D,F,O,_⟩|⟨D,F⟩
   ·linarith only[A,d,YE,YJ,g,hg,hw,B,D]
   ·linarith only[A,d,YE,YJ,g,hg,hw,B,D]
   ·linarith only[C,E,A,YJ,g,N,K,h.pay.pole.1,av,yn,ya,hg,ie,hw,B,D,F,O]
   ·rcases ubS h.q.hp (by decide) (28) with Q|Q
    ·linarith only[C,R,E,o,A,YJ,N,K,s,av,yn,ya,hg,B,la,D,F,Q]
    ·linarith only[C,R,E,J,M,A,P,g,N,K,s,av,B,I,D,F,Q]
   ·rcases ubS h.q.hp (by decide) (25) with Q|Q
    ·linarith only[C,o,A,YJ,N,K,s,av,yn,ya,hg,B,la,D,F,O,YG,Q]
    ·linarith only[C,J,M,A,P,g,N,K,s,av,B,I,D,F,O,YG,Q]
   ·rcases ubS h.q.hp (by decide) (22) with Q|Q
    ·linarith only[C,R,M,A,YJ,N,K,s,av,yn,ya,hg,B,la,D,F,O,Q]
    ·rcases ubS (show (a-a%2)%2=0 by omega) (by decide) (0) with W|W
     ·rcases h.cash67 with f|⟨f,YD⟩
      ·linarith only[C,R,J,M,A,P,N,K,s,ay,B,I,D,F,O,Q,W,f]
      ·linarith only[C,R,J,M,A,P,N,K,av,ay,B,I,D,F,O,Q,W,YD]
     ·rcases step53 e (0) with f|f
      ·rcases h.cash67 with V|⟨V,YF⟩
       ·linarith only[C,R,M,A,P,g,N,K,s,ie,I,D,F,O,Q,V]
       ·rcases h.uCases with n|⟨n,YS,YO,YR,YQ⟩
        ·linarith only[C,R,M,A,P,g,N,K,ie,I,D,F,O,Q,V,n]
        ·rcases ubS h.q.hp (by decide) (23) with j|j
         ·linarith only[A,YJ,g,hg,ie,B,D,f,YO,j]
         ·linarith only[C,R,M,A,P,g,N,K,uv,ie,B,I,D,F,O,YF,j]
      ·linarith only[C,R,M,A,P,g,N,K,um,s,I,D,F,O,Q,f]
   ·rcases h.cash67 with Q|⟨Q,YI⟩
    ·rcases h.ubv high with ⟨W,S⟩|⟨W,S,x,m⟩|⟨W,S,x,m⟩|⟨W,S,x,m,YH⟩|⟨W,S,x,m,YH⟩
     ·linarith only[Q,W]
     ·rcases ubS h.q.hp (by decide) (21) with f|f
      ·rcases step53 p (194) with V|V
       ·rcases step53 i (0) with n|n
        ·linarith only[A,YE,D,x,m,f,V,n]
        ·rcases ubS h.q.hp (by decide) (20) with j|j
         ·linarith only[o,A,d,YE,hg,lm,j]
         ·rcases step53 p (158) with l|l
          ·linarith only[o,A,d,B,I,D,S,m,f,l]
          ·rcases step53 k (53) with YB|YB
           ·linarith only[C,E,A,P,N,s,ie,B,I,D,F,O,Q,x,n,j,l]
           ·linarith only[C,E,A,YE,P,N,s,ie,B,I,F,O,Q,m,f,n,YB]
       ·linarith only[C,E,A,YE,P,N,s,hg,B,lm,D,F,O,Q,x,f,V]
      ·rcases h.ueM high with ⟨V,YF⟩|V|⟨V,YF,YP,YK⟩|⟨V,YF,YP,YK⟩
       ·linarith only[Q,V]
       ·linarith only[C,E,J,M,A,P,N,s,B,I,D,F,O,Q,m,f,V]
       ·linarith only[C,E,J,M,A,P,N,s,B,I,D,F,O,Q,S,YF,YK]
       ·linarith only[C,E,M,P,N,s,ie,B,I,D,F,O,Q,S,x,f,YK]
     ·rcases h.ueM high with ⟨f,YD⟩|f|⟨f,YD,YM,YC⟩|⟨f,YD,YM,YC⟩
      ·linarith only[Q,f]
      ·rcases ubS h.q.hp (by decide) (21) with V|V
       ·rcases step53 i (0) with n|n
        ·rcases step53 e (0) with j|j
         ·linarith only[M,hg,U,lm,S,x,V,j]
         ·rcases step53 k (53) with l|l
          ·linarith only[B,lm,I,D,n,j,l]
          ·linarith only[C,E,o,YJ,P,N,s,av,B,I,D,F,O,Q,m,V,l]
        ·linarith only[o,d,S,n]
       ·linarith only[M,B,U,I,S,x,f,V]
      ·linarith only[C,E,M,A,P,N,s,B,I,D,F,O,Q,S,YD,YM,YC]
      ·rcases ubS h.q.hp (by decide) (25) with V|V
       ·rcases ubS h.q.hp (by decide) (21) with n|n
        ·linarith only[o,d,hg,lm,S,YD,n]
        ·rcases ubS (show (a-a%2)%2=0 by omega) (by decide) (1) with j|j
         ·linarith only[C,E,M,P,N,s,ay,ie,B,I,D,F,O,Q,S,YC,n,j]
         ·rcases ubS h.q.hp (by decide) (22) with l|l
          ·rcases step53 i (0) with YB|YB
           ·linarith only[C,E,P,N,s,ya,B,U,YL,I,D,F,O,Q,YC,j,l,YB]
           ·linarith only[o,d,S,YB]
          ·linarith only[C,E,M,P,N,s,ie,B,YL,I,D,F,O,Q,S,YC,l]
       ·rcases ubS (show (a-a%2)%2=0 by omega) (by decide) (8) with n|n
        ·linarith only[C,E,M,P,N,s,ay,ie,B,I,D,F,O,Q,S,YC,V,n]
        ·rcases step53 e (0) with j|j
         ·linarith only[M,ie,S,j]
         ·linarith only[C,E,A,P,N,h.pay.floor,s,B,YL,I,D,F,O,Q,S,V,j]
     ·linarith only[C,E,J,A,P,N,s,ie,B,lm,I,D,F,O,Q,S,m]
     ·linarith only[C,E,J,A,P,N,s,ie,B,lm,I,D,F,O,Q,S,m]
    ·rcases h.uCases with W|⟨W,S,x,m,YH⟩
     ·linarith only[C,E,J,M,A,P,N,h.pay.floor,B,U,lm,I,D,F,O,YI,W]
     ·linarith only[C,E,J,A,P,N,h.pay.floor,uv,ie,B,lm,I,D,F,O,YI,x]
   ·rcases se I D with ⟨Q,YI⟩|Q
    ·simp only at YI
     rcases h.ubv high with ⟨W,S⟩|⟨W,S,x,m⟩|⟨W,S,x,m⟩|⟨W,S,x,m,YH⟩|⟨W,S,x,m,YH⟩
     ·linarith only[C,R,E,J,A,P,N,h.pay.floor,av,ie,B,U,lm,I,D,F,S]
     ·linarith only[C,R,E,J,A,P,N,s,ie,B,U,I,D,F,W,S,m]
     ·linarith only[C,R,E,M,P,N,s,B,U,YL,lm,I,D,F,W,S,m]
     ·linarith only[C,R,E,J,A,P,N,s,ie,B,lm,I,D,F,W,S,m]
     ·linarith only[C,R,E,J,A,P,N,s,ie,B,lm,I,D,F,W,S,m]
    ·linarith only[C,R,E,J,A,P,N,h.pay.floor,s,av,ie,B,U,lm,I,F,Q]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,ubL,ubM] at y
   linarith only[R,E,J,M,A,P,g,N,K,s,av,yn,ya,B,U,I,YA,y]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,ubL,ubM] at y
   linarith only[R,E,J,M,A,P,g,N,K,s,av,yn,ya,cm,B,U,I,y]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,ubL,ubM] at y
   rcases ubV hb0 (by decide) (26) with YN|YN
   ·linarith only[R,E,J,M,A,P,g,N,K,s,av,yn,ya,B,U,I,YA,y]
   ·linarith only[R,E,J,A,P,N,K,h.pay.floor,s,av,cm,ie,B,U,lm,y,YN]
end ProximityPrize.SubmissionBinaryLower.ube.ubf
end
namespace ProximityPrize.SubmissionBinaryLower.uga.Frame
open Lean (RArray)
open FQ RationalRows ube.ubf
set_option maxRecDepth 25000
set_option maxHeartbeats 240000000
theorem LF5261 (z:Site74) (pay:∀ (d:Line53),ub6 .a 64 d → 0≤T0 64 z d):F5261 z:=by
 have h:=pay ⟨1040305,773689,239975,74765,445253,-519878,74718,0,298039,1039815,26663,49949,-408642,99345,25205,19864,16556⟩ ⟨by decide,by decide,by decide,cast75xj33k0⟩
 dsimp only [F5261,holds,coords,R5261,qval,coord]
 norm_num [Line53.total,Line53.offset] at h
 linear_combination (2:ℚ)/1*h
end ProximityPrize.SubmissionBinaryLower.uga.Frame

section
set_option maxHeartbeats 95000000
set_option maxRecDepth 7600
namespace ProximityPrize.SubmissionBinaryLower.ube.ubf
theorem cast75xt468k0:Rules53 .p 256 ⟨36220081,23975308,-30656909,6322966,18438805,-24761630,-5743249,0,1741468,10,624016,4163377,-9094903,84080,414212,808647,840610⟩:=by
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
  rcases cost with ⟨B,C,M,U⟩|⟨B,C,M,U,YA⟩|⟨B,C⟩|⟨B,C,M⟩|⟨B,C⟩|⟨B,C,M⟩|⟨B,C,M⟩|⟨B,C⟩
  ·rcases h.vCases with P|⟨P,x,YC,YE,YN,YM⟩
   ·rcases h.ucJ with ⟨f,o⟩|⟨f,o⟩|⟨f,o,YB,YD⟩|⟨f,o,YB,YD⟩|⟨f,o,YB,YD⟩|⟨f,o,YB,YD⟩|⟨f,o,YB,YD⟩
    ·linarith only[A,G,K,F,re,ue,g,R,YF,B,C,M,U,P,f]
    ·rcases h.neg hz with N|⟨N,m⟩
     ·rcases step53 i (0) with W|W
      ·rcases ubS (show (a-a%2)%2=0 by omega) (by decide) (0) with YH|YH
       ·linarith only[A,D,h.q.hK,G,K,F,d,R,B,C,M,U,f,N,W]
       ·linarith only[A,h.b0,G,K,F,j,re,d,ya,R,B,C,M,U,P,f,YH]
      ·linarith only[A,D,V,G,h.so,K,F,d,ez,B,C,M,U,f,W]
     ·linarith only[A,G,K,F,re,un,d,ue,YF,B,C,M,U,P,N]
    ·linarith only[A,s,S,G,K,F,d,R,B,C,M,U,P,f,o,YB]
    ·linarith only[A,s,S,G,K,F,d,R,B,C,M,U,P,f,o,YB]
    ·linarith only[A,S,D,G,K,F,d,ez,R,B,C,M,U,f,o,YB]
    ·linarith only[A,D,G,K,F,d,ez,R,B,C,M,U,f,o,YB,YD]
    ·linarith only[A,D,G,h.so,K,d,ez,R,B,C,M,U,f,o,YB,YD]
   ·linarith only[A,S,G,K,F,O,un,ez,g,kz,B,C,M,U,P]
  ·rcases h.ucJ with ⟨P,x⟩|⟨P,x⟩|⟨P,x,YC,YE⟩|⟨P,x,YC,YE⟩|⟨P,x,YC,YE⟩|⟨P,x,YC,YE⟩|⟨P,x,YC,YE⟩
   ·linarith only[A,E,S,G,F,un,ue,g,R,B,C,M,U,YA,P]
   ·rcases step53 i (0) with f|f
    ·rcases h.vCases with N|⟨N,m,l,n,YK,YJ⟩
     ·linarith only[A,h.q.hK,h.b0,G,F,re,d,R,B,C,M,U,YA,P,N]
     ·linarith only[A,E,h.b0,G,F,O,un,g,B,C,M,U,YA,x,N,m]
    ·linarith only[A,D,V,G,h.so,F,d,ez,B,C,M,U,YA,P,f]
   ·linarith only[A,s,S,G,F,d,ez,R,B,C,M,U,YA,P,x,YC]
   ·linarith only[A,s,S,G,F,d,ez,R,B,C,M,U,YA,P,x,YC]
   ·linarith only[A,s,S,G,F,d,ez,R,B,C,M,U,YA,P,x,YC]
   ·linarith only[A,D,G,F,d,ez,R,B,C,M,U,YA,P,x,YC,YE]
   ·linarith only[A,D,G,h.so,d,ez,R,B,C,M,U,YA,P,x,YC,YE]
  ·rcases h.noGPay with P|⟨P,x⟩|P
   ·linarith only[E,D,Q,h.b0,h.so,az,hz.hw,B,P]
   ·linarith only[A,I,J,E,D,V,G,K,h.pay.floor,av,ez,g,R,B,C,x]
   ·rcases h.vCases with f|⟨f,o,YB,YD,YI,YL⟩
    ·rcases h.ucJ with ⟨N,m⟩|⟨N,m⟩|⟨N,m,l,n⟩|⟨N,m,l,n⟩|⟨N,m,l,n⟩|⟨N,m,l,n⟩|⟨N,m,l,n⟩
     ·linarith only[A,I,J,E,D,Q,G,K,av,g,R,az,B,C,P,m]
     ·linarith only[A,I,J,G,K,j,re,d,ue,ez,B,C,P,f,N,m]
     ·linarith only[A,I,J,E,D,Q,V,G,K,j,d,R,B,C,N,n]
     ·linarith only[A,I,J,G,K,j,re,d,ue,ez,R,B,C,f,N,n]
     ·linarith only[A,I,J,D,Q,V,G,K,d,ez,R,B,C,N,l,n]
     ·rcases h.zero67 with W|W|W|⟨W,YG⟩|W|W|W
      ·linarith only[N,W]
      ·linarith only[m,W]
      ·linarith only[A,I,J,E,D,Q,V,G,K,j,d,R,B,C,N,W]
      ·linarith only[A,I,J,V,G,K,j,d,ez,R,B,C,f,N,W,YG]
      ·linarith only[A,I,J,E,D,Q,V,G,K,d,R,B,C,N,n,W]
      ·linarith only[A,I,J,V,G,K,j,d,ez,R,hz.hw,B,C,f,N,W]
      ·linarith only[A,I,J,E,D,Q,V,G,K,j,d,R,B,C,N,W]
     ·rcases h.zero67 with W|W|W|⟨W,YG⟩|W|W|W
      ·linarith only[N,W]
      ·linarith only[m,W]
      ·linarith only[A,I,J,E,D,Q,V,G,K,j,d,R,B,C,N,W]
      ·linarith only[A,I,J,E,D,Q,V,G,K,j,d,R,B,C,N,YG]
      ·linarith only[A,I,J,E,D,Q,V,G,K,d,R,B,C,N,n,W]
      ·linarith only[A,I,J,E,D,Q,V,G,K,j,d,R,B,C,N,W]
      ·linarith only[A,I,J,E,D,Q,V,G,K,j,d,R,B,C,N,W]
    ·rcases h.ucJ with ⟨N,m⟩|⟨N,m⟩|⟨N,m,l,n⟩|⟨N,m,l,n⟩|⟨N,m,l,n⟩|⟨N,m,l,n⟩|⟨N,m,l,n⟩
     ·linarith only[YI,N]
     ·linarith only[A,I,J,E,S,G,K,O,un,g,B,C,P,f,o,m]
     ·linarith only[A,I,J,E,S,G,K,O,un,g,B,C,f,o,l,n]
     ·linarith only[A,I,J,E,S,G,K,O,un,g,B,C,f,o,l,n]
     ·linarith only[A,I,J,E,S,G,K,O,un,g,B,C,f,o,l,n]
     ·linarith only[A,I,J,E,S,G,K,O,un,g,B,C,P,f,o,n]
     ·linarith only[A,I,J,E,S,G,K,O,un,g,B,C,P,f,o,n]
  ·linarith only[A,I,J,E,D,G,h.pay.floor,um,rb,ez,g,R,az,B,C,M]
  ·rcases h.noGPay with P|⟨P,x⟩|P
   ·linarith only[E,D,Q,h.b0,h.so,az,hz.hw,B,P]
   ·linarith only[A,I,J,E,D,V,G,K,h.pay.floor,av,ez,g,R,B,C,x]
   ·linarith only[A,I,J,E,D,G,K,O,d,av,ez,g,R,B,C,P]
  ·linarith only[A,I,s,S,G,K,F,d,uk,ez,kz,YF,B,C,M]
  ·linarith only[A,I,J,s,S,G,F,d,uk,ez,kz,YF,B,C,M]
  ·linarith only[A,I,J,s,S,G,K,F,d,uk,ez,kz,YF,B,C]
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
  rcases ucN cost hp with ⟨D,C⟩|⟨D,C,K⟩|⟨D,C,K⟩|⟨D,C⟩
  ·rcases hf with F|F
   ·linarith only[m,J,A,I,o,R,h.so,Q,E,B,S,g,P,O,C,F]
   ·linarith only[m,J,A,I,h.q.hv.1,R,h.so,Q,E,B,W,s,x,P,O,D,C,F]
  ·linarith only[m,J,A,I,R,h.so,Q,E,B,n,S,P,gr,her,C,K]
  ·rcases hf with F|F
   ·linarith only[J,A,I,o,R,h.so,Q,E,B,S,P,O,D,C,K,F]
   ·rcases ubS h.q.hp (by decide) (128) with N|N
    ·rcases h.vCases with V|⟨V,j,YB,f,YA,l⟩
     ·rcases h.bucket O with M|⟨M,U⟩|⟨M,U⟩|⟨M,U⟩
      ·linarith only[h.q.hc,J,A,I,R,Q,E,d,W,ef,her,D,C,K,F,V,M]
      ·linarith only[A,gr,N,M]
      ·linarith only[A,gr,N,M]
      ·linarith only[A,gr,N,M]
     ·linarith only[A,O,D,F,N,j,f]
    ·linarith only[J,A,I,R,h.so,Q,E,B,n,S,W,P,D,C,K,F,N]
  ·linarith only[m,J,A,I,o,R,Q,B,h.pay.floor,S,W,P,hw,gr,her,D,C]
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
  have rv:2*v≤r:=by have :=h.q.hv;have :=h.q.hr;by_cases t:v=1<;>[have :=hv t;skip]<;>omega
  obtain ⟨M,nu,lmu,xmu,nuq,rest,eqn⟩:=cost
  rcases h.step S with J|J
  ·specialize eqn J
   simp only[Mode53.spec,ubL,ubM] at eqn
   rcases eqn with ⟨E,I⟩|⟨E,I,P,Q⟩|⟨E,I,P,Q⟩|⟨E,I,P⟩
   ·rcases nu with F|F
    ·linarith only[D,B,C,U,O,K,N,A,R,m,o,s,S,hs,hL,hX,E,I,F]
    ·linarith only[D,B,C,O,K,N,A,R,j,S,x,hs,hL,hX,E,I,F]
   ·rcases nu with F|F
    ·linarith only[D,B,C,U,O,K,N,A,R,m,o,s,S,hs,E,I,P,Q,F]
    ·linarith only[D,B,C,O,K,N,A,R,j,S,x,hs,E,I,P,Q,F]
   ·rcases nu with F|F
    ·linarith only[D,B,C,U,O,K,N,A,R,m,o,s,S,hs,E,I,P,Q,F]
    ·linarith only[D,B,C,O,K,N,A,R,j,S,x,hs,E,I,P,Q,F]
   ·rcases nu with F|F
    ·linarith only[D,B,C,O,K,N,A,h.pay.pole.1,d,m,g,S,hs,rv,lmu,xmu,P,F]
    ·rcases uca nuq with n|⟨n,YF⟩
     ·linarith only[D,B,C,O,K,N,A,R,j,x,hs,J,E,I,P,F,n]
     ·rcases h.cash67 with f|⟨f,l⟩
      ·rcases ubS h.q.hp (by decide) (0) with W|W
       ·rcases h.vCases with V|⟨V,YE,YD,YC,YB,YA⟩
        ·linarith only[D,B,C,O,K,N,A,re,R,hs,J,E,I,P,f,V]
        ·linarith only[B,rv,W,V]
       ·linarith only[D,B,C,O,K,N,A,d,R,j,hs,J,E,I,P,W]
      ·linarith only[D,B,O,K,N,A,d,m,g,hk,hs,J,E,I,P,f,l]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,ubL,ubM] at y
   rcases nu with E|E
   ·linarith only[B,C,U,O,K,N,A,h.pay.pole.1,m,o,s,cm,hs,hX,lmu,xmu,J,y,E]
   ·linarith only[B,C,O,K,N,A,R,j,g,cm,hs,rv,lmu,xmu,J,y,E]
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
  have hw:r+1≤w:=high.hw
  obtain ⟨lm,la,lb⟩:=h.peak high
  obtain ⟨rest,hb2,hb3,one,se⟩:=cost
  rcases h.bucket hg with K|⟨K,l⟩|⟨K,l⟩|⟨K,l⟩
  ·specialize one K
   simp only[Main,Mode53.spec,ubL,ubM] at one
   rcases one with ⟨F,N,V,YB⟩|⟨F,N,V⟩|⟨F,N,V⟩|⟨F,N⟩|⟨F,N,V,YB⟩|⟨F,N,V⟩|⟨F,N,V,_⟩|⟨F,N⟩
   ·linarith only[D,C,YD,YE,YG,hg,hw,B,F]
   ·linarith only[D,C,YD,YE,YG,hg,hw,B,F]
   ·linarith only[M,O,A,D,YE,Q,J,E,ut,av,hg,hw,B,la,F,N,V]
   ·linarith only[M,S,O,A,R,D,YE,Q,J,E,ut,av,hg,B,la,F,N]
   ·rcases ubS h.q.hp (by decide) (101) with W|W
    ·linarith only[A,D,C,YD,YE,YG,hg,B,F,W]
    ·rcases h.cash67 with P|⟨P,U⟩
     ·rcases ubS h.q.hp (by decide) (102) with j|j
      ·rcases h.vCases with m|⟨m,YF,YI,YH,YP,YO⟩
       ·linarith only[M,A,R,f,Q,J,ut,hg,B,la,F,N,V,YB,W,P,m]
       ·linarith only[A,hg,B,F,j,YF,YH]
      ·rcases h.vCases with m|⟨m,YF,YI,YH,YP,YO⟩
       ·linarith only[M,A,R,f,YG,Q,J,ut,K,F,N,V,YB,P,j,m]
       ·linarith only[M,R,C,f,Q,J,E,ie,B,K,F,N,V,YB,j,YF,YO]
     ·rcases h.fix with j|⟨j,n,YA⟩
      ·linarith only[P,j]
      ·rcases h.uCases with m|⟨m,YF,YI,YH,YP⟩
       ·linarith only[M,A,R,YE,Q,J,yn,ya,hg,B,la,F,N,V,YB,P,n,m]
       ·linarith only[M,A,R,f,YG,Q,J,um,hg,B,F,N,V,YB,P,n,YI]
   ·rcases ubS h.q.hp (by decide) (89) with W|W
    ·rcases step53 i (0) with P|P
     ·linarith only[A,D,YD,YE,hg,B,la,F,W,P]
     ·linarith only[M,S,A,D,YG,Q,J,ut,av,yn,ya,hg,B,la,F,N,V,P]
    ·rcases h.vCases with P|⟨P,U,s,o,YC,YK⟩
     ·linarith only[M,S,A,R,f,YG,Q,J,um,ut,K,F,N,V,W,P]
     ·linarith only[M,S,R,C,f,Q,J,E,ie,B,K,F,N,V,W,U,YK]
   ·rcases h.vCases with W|⟨W,g,YR,YQ,YM,YL⟩
    ·rcases h.ubv high with ⟨P,U⟩|⟨P,U,s,o⟩|⟨P,U,s,o⟩|⟨P,U,s,o,YC⟩|⟨P,U,s,o,YC⟩
     ·linarith only[M,O,A,D,C,f,Q,h.pay.floor,av,B,I,lm,K,F,N,V,U]
     ·linarith only[M,O,A,D,C,f,Q,ut,B,I,K,F,N,V,P,U,o]
     ·linarith only[M,O,A,f,Q,ut,yn,ya,B,lm,K,F,N,V,W,P,U,o]
     ·linarith only[M,O,D,C,f,Q,ut,ie,B,lm,K,F,N,V,P,U,o]
     ·linarith only[M,O,D,C,f,Q,ut,ie,B,lm,K,F,N,V,P,U,o]
    ·rcases h.ubv high with ⟨P,U⟩|⟨P,U,s,o⟩|⟨P,U,s,o⟩|⟨P,U,s,o,YC⟩|⟨P,U,s,o,YC⟩
     ·linarith only[YM,P]
     ·linarith only[M,O,A,C,f,Q,E,B,I,K,F,N,V,W,g,YL,o]
     ·linarith only[A,R,I,W,g,s]
     ·linarith only[ie,I,W,g,U]
     ·linarith only[ie,I,W,g,U]
   ·rcases se K F with ⟨W,g⟩|W
    ·simp only at g
     rcases h.vCases with P|⟨P,U,s,o,YC,YK⟩
     ·rcases h.ubv high with ⟨j,n⟩|⟨j,n,YA,x⟩|⟨j,n,YA,x⟩|⟨j,n,YA,x,YJ⟩|⟨j,n,YA,x,YJ⟩
      ·linarith only[M,S,O,A,D,C,f,Q,h.pay.floor,av,B,I,lm,K,F,N,n]
      ·rcases ubS h.q.hp (by decide) (84) with m|m
       ·linarith only[A,D,C,YD,hg,lm,m]
       ·linarith only[M,S,O,A,f,Q,ut,B,K,F,N,P,j,n,YA,x,m]
      ·rcases ubS h.q.hp (by decide) (84) with m|m
       ·linarith only[A,C,YD,hg,lm,n,m]
       ·linarith only[M,S,O,A,f,Q,ut,B,lm,K,F,N,P,j,n,x,m]
      ·linarith only[M,S,O,D,C,f,Q,ut,ie,B,lm,K,F,N,j,n,x]
      ·linarith only[M,S,O,D,C,f,Q,ut,ie,B,lm,K,F,N,j,n,x]
     ·rcases h.ubv high with ⟨j,n⟩|⟨j,n,YA,x⟩|⟨j,n,YA,x⟩|⟨j,n,YA,x,YJ⟩|⟨j,n,YA,x,YJ⟩
      ·linarith only[YC,j]
      ·rcases ubS h.q.hp (by decide) (85) with m|m
       ·linarith only[A,C,hg,B,I,P,U,m]
       ·linarith only[M,S,O,R,C,f,Q,E,ie,B,K,F,N,U,YK,x,m]
      ·linarith only[A,R,I,P,U,YA]
      ·linarith only[ie,I,P,U,n]
      ·linarith only[ie,I,P,U,n]
    ·linarith only[M,S,O,A,D,C,f,Q,E,h.pay.floor,av,B,I,lm,K,N,W]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,ubL,ubM] at y
   rcases hb2 K with d|⟨d,YN⟩|d
   ·linarith only[S,O,A,R,D,YE,Q,J,E,ut,av,B,la,K,l,y,d]
   ·linarith only[O,A,R,D,YE,Q,J,E,ut,av,B,la,K,l,y,d,YN]
   ·rcases h.vCases with W|⟨W,g,YR,YQ,YM,YL⟩
    ·linarith only[S,O,A,D,C,f,Q,h.pay.floor,ut,av,B,I,lm,K,l,y,d]
    ·rcases h.ubv high with ⟨P,U⟩|⟨P,U,s,o⟩|⟨P,U,s,o⟩|⟨P,U,s,o,YC⟩|⟨P,U,s,o,YC⟩
     ·linarith only[YM,P]
     ·linarith only[S,O,A,C,f,Q,E,B,I,K,l,y,d,W,g,YL,o]
     ·linarith only[A,R,I,W,g,s]
     ·linarith only[ie,I,W,g,U]
     ·linarith only[ie,I,W,g,U]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,ubL,ubM] at y
   rcases hb3 K with d|⟨d,YN,YS⟩|d
   ·linarith only[S,O,A,R,D,YE,Q,J,E,ut,av,cm,B,la,K,y,d]
   ·rcases ubS h.q.hp (by decide) (255) with W|W
    ·linarith only[A,D,C,YD,lm,K,W]
    ·linarith only[A,R,f,YG,Q,J,ut,av,cm,B,I,K,y,d,YN,YS,W]
   ·linarith only[S,O,A,D,C,f,Q,E,h.pay.floor,av,cm,B,I,lm,K,y,d]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,ubL,ubM] at y
   linarith only[S,O,A,R,f,Q,J,E,ut,av,cm,B,I,lm,la,l,y]
end ProximityPrize.SubmissionBinaryLower.ube.ubf
end
namespace ProximityPrize.SubmissionBinaryLower.uga.Frame
open Lean (RArray)
open FQ RationalRows ube.ubf
set_option maxRecDepth 25000
set_option maxHeartbeats 240000000
theorem LF5141 (z:Site74) (pay:∀ (d:Line53),ub6 .p 256 d → 0≤T0 256 z d):F5141 z:=by
 have h:=pay ⟨36220081,23975308,-30656909,6322966,18438805,-24761630,-5743249,0,1741468,10,624016,4163377,-9094903,84080,414212,808647,840610⟩ ⟨by decide,by decide,by decide,cast75xt468k0⟩
 dsimp only [F5141,holds,coords,R5141,qval,coord]
 norm_num [Line53.total,Line53.offset] at h
 linear_combination (2:ℚ)/2*h
end ProximityPrize.SubmissionBinaryLower.uga.Frame

section
set_option maxHeartbeats 95000000
set_option maxRecDepth 7600
namespace ProximityPrize.SubmissionBinaryLower.ube.ubf
theorem cast75xj18k3:Rules53 .a 256 ⟨36005612,24046836,-30724577,6436504,18380949,-24817313,2063467,0,15937363,31632131,625029,8429645,-17085020,5312453,951004,0,885408⟩:=by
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
  rcases cost with ⟨C,D,U,W⟩|⟨C,D,U,W,YF⟩|⟨C,D⟩|⟨C,D,U⟩|⟨C,D⟩|⟨C,D,U⟩|⟨C,D,U⟩|⟨C,D⟩
  ·rcases h.ucJ with ⟨M,m⟩|⟨M,m⟩|⟨M,m,l,YB⟩|⟨M,m,l,YB⟩|⟨M,m,l,YB⟩|⟨M,m,l,YB⟩|⟨M,m,l,YB⟩
   ·linarith only[A,Q,P,F,N,O,un,ue,S,R,C,D,W,M]
   ·rcases ubS h.q.hp (by decide) (0) with f|f
    ·rcases h.noGPay with o|⟨o,n⟩|o
     ·linarith only[A,P,F,h.so,N,O,re,un,V,S,R,C,D,W]
     ·linarith only[M,o]
     ·rcases step53 e (0) with K|K
      ·linarith only[A,P,I,h.q.hK,F,N,O,un,V,S,C,D,W,K]
      ·linarith only[A,P,F,N,O,re,V,s,R,C,D,W,M,K]
    ·linarith only[A,P,F,N,O,un,V,uv,s,kz,C,D,W,f]
   ·linarith only[A,P,F,N,O,V,s,S,R,C,D,W,M,m,l]
   ·linarith only[A,P,F,N,O,V,s,S,R,C,D,W,M,m,l]
   ·linarith only[A,P,F,N,O,V,s,S,R,C,D,W,M,m,l]
   ·linarith only[A,j,P,F,N,V,s,R,C,D,W,M,m,l,YB]
   ·linarith only[A,j,P,F,N,V,s,R,C,D,W,M,m,l,YB]
  ·linarith only[A,P,F,h.so,O,h.pay.pole.1,un,ue,S,R,C,D,W,YF]
  ·rcases h.cash67 with M|⟨M,m⟩
   ·rcases h.noGPay with f|⟨f,g⟩|f
    ·linarith only[Q,B,G,h.b0,h.so,az,hz.hw,C,f]
    ·linarith only[M,f]
    ·rcases h.ucJ with ⟨o,n⟩|⟨o,n⟩|⟨o,n,YA,x⟩|⟨o,n,YA,x⟩|⟨o,n,YA,x⟩|⟨o,n,YA,x⟩|⟨o,n,YA,x⟩
     ·linarith only[M,o]
     ·linarith only[A,E,j,B,F,N,J,un,V,s,S,C,D,f,n]
     ·rcases h.ucM with K|K|K|K|⟨K,YC⟩|K|K|K
      ·linarith only[M,K]
      ·linarith only[n,K]
      ·linarith only[A,E,P,B,I,F,N,re,V,R,C,D,M,x,K]
      ·linarith only[A,E,Q,B,G,I,F,N,J,V,R,C,D,M,K]
      ·linarith only[A,E,B,I,F,N,J,un,V,S,hz.hw,C,D,K,YC]
      ·linarith only[A,E,Q,G,I,F,N,V,S,R,C,D,M,YA,K]
      ·linarith only[A,E,B,G,I,F,N,J,un,V,S,R,C,D,K]
      ·linarith only[A,E,B,G,I,F,N,J,V,S,R,C,D,M,K]
     ·linarith only[A,E,j,P,B,F,N,J,un,V,S,C,D,f,x]
     ·linarith only[A,E,I,F,N,re,V,s,S,R,C,D,M,YA,x]
     ·rcases h.zero67 with K|K|K|⟨K,YC⟩|K|K|K
      ·linarith only[M,K]
      ·linarith only[n,K]
      ·linarith only[A,E,Q,B,G,I,F,N,J,V,R,C,D,M,K]
      ·linarith only[A,E,B,G,I,F,N,J,un,V,S,R,C,D,YC]
      ·linarith only[A,E,Q,G,I,F,N,V,S,R,C,D,M,x,K]
      ·linarith only[A,E,B,G,I,F,N,J,un,V,S,R,C,D,K]
      ·linarith only[A,E,B,G,I,F,N,J,V,S,R,C,D,M,K]
     ·rcases h.zero67 with K|K|K|⟨K,YC⟩|K|K|K
      ·linarith only[M,K]
      ·linarith only[n,K]
      ·linarith only[A,E,Q,B,G,I,F,N,J,V,R,C,D,M,K]
      ·linarith only[A,E,B,G,I,F,N,J,un,V,S,R,C,D,YC]
      ·linarith only[A,E,Q,G,I,F,N,V,S,R,C,D,M,x,K]
      ·linarith only[A,E,B,G,I,F,N,J,un,V,S,R,C,D,K]
      ·linarith only[A,E,B,G,I,F,N,J,V,S,R,C,D,M,K]
   ·linarith only[A,E,Q,P,B,I,F,N,ur,yn,ya,R,C,D,M,m]
  ·rcases h.noGPay with M|⟨M,m⟩|M
   ·linarith only[Q,B,G,h.b0,h.so,az,hz.hw,C,M]
   ·linarith only[A,E,Q,B,I,F,h.pay.floor,av,s,S,R,C,D,U,m]
   ·rcases h.ucJ with ⟨f,g⟩|⟨f,g⟩|⟨f,g,YD,d⟩|⟨f,g,YD,d⟩|⟨f,g,YD,d⟩|⟨f,g,YD,d⟩|⟨f,g,YD,d⟩
    ·linarith only[A,E,Q,B,I,F,av,s,S,R,C,D,U,M,g]
    ·linarith only[A,E,j,B,F,J,un,V,s,S,C,D,U,M,g]
    ·linarith only[A,E,B,G,I,F,J,re,V,R,C,D,U,f,d]
    ·linarith only[A,E,j,P,B,F,J,un,V,S,C,D,U,M,d]
    ·linarith only[A,E,I,F,re,V,s,S,R,C,D,U,f,YD,d]
    ·linarith only[A,E,j,B,F,J,un,V,s,S,C,D,U,M,d]
    ·linarith only[A,E,j,B,F,J,un,V,s,S,C,D,U,M,d]
  ·linarith only[A,E,Q,B,F,N,um,V,rb,s,S,R,C,D]
  ·linarith only[A,E,P,F,N,O,V,uv,uk,s,kz,YE,C,U]
  ·linarith only[A,E,P,F,O,V,uv,uk,s,kz,YE,C,D,U]
  ·linarith only[A,E,P,F,N,O,V,uv,uk,s,kz,YE,C,D]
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
  rcases ucN cost hp with ⟨B,A⟩|⟨B,A,E⟩|⟨B,A,E⟩|⟨B,A⟩
  ·rcases hf with D|D
   ·linarith only[J,F,h.q.hv.2,h.q.hK,S,R,C,h.pay.floor,N,P,f,M,K,O,A,D]
   ·linarith only[J,h.q.he.1,F,S,h.so,R,C,I,W,P,U,V,M,K,B,A,D]
  ·rcases hf with D|D
   ·linarith only[J,F,S,h.so,R,C,I,N,Q,M,K,O,B,E,D]
   ·linarith only[J,h.q.he.1,F,S,h.so,R,C,I,W,P,U,V,M,K,A,E,D]
  ·linarith only[F,S,R,C,N,Q,M,K,O,ef,gr,her,B,A,E]
  ·linarith only[J,F,h.q.hv.2,S,R,h.pay.floor,N,Q,P,M,O,hw,gr,her,B,A]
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
  have rv:2*v≤r:=by have :=h.q.hv;have :=h.q.hr;by_cases t:v=1<;>[have :=hv t;skip]<;>omega
  obtain ⟨M,nu,lmu,xmu,nuq,rest,eqn⟩:=cost
  rcases h.step V with F|F
  ·specialize eqn F
   simp only[Mode53.spec,ubL,ubM] at eqn
   rcases eqn with ⟨E,K⟩|⟨E,K,S,Q⟩|⟨E,K,S,Q⟩|⟨E,K,S⟩
   ·rcases nu with C|C
    ·linarith only[I,J,D,O,P,N,A,R,W,f,j,V,U,hk,hL,E,K,C]
    ·linarith only[I,D,O,P,N,A,B,R,m,V,U,hk,hL,E,K,C]
   ·rcases nu with C|C
    ·linarith only[I,J,D,O,P,N,A,R,W,f,j,V,U,hk,E,K,Q,C]
    ·linarith only[I,D,O,P,N,A,B,R,m,V,U,hk,E,K,Q,C]
   ·rcases nu with C|C
    ·linarith only[I,J,D,O,P,N,A,R,W,f,j,V,U,hk,E,K,Q,C]
    ·linarith only[I,D,O,P,N,A,B,R,m,V,U,hk,E,K,Q,C]
   ·rcases nu with C|C
    ·linarith only[I,D,h.q.hr,O,N,A,B,W,x,n,U,hs,rv,lmu,F,S,C]
    ·linarith only[I,J,D,h.q.hr,h.q.hs,O,N,A,R,n,hk,rv,F,E,S]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,ubL,ubM] at y
   rcases nu with E|E
   ·linarith only[J,D,O,P,N,A,B,s,W,n,f,j,o,hs,lmu,F,y,E]
   ·rcases uca nuq with C|⟨C,d⟩
    ·linarith only[D,O,P,N,A,B,R,m,o,U,hk,lmu,F,y,E,C]
    ·linarith only[J,D,O,P,N,A,B,R,n,o,hk,rv,F,y,E,C]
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
  have hw:r+1≤w:=high.hw
  obtain ⟨lm,la,lb⟩:=h.peak high
  obtain ⟨rest,hb2,hb3,one,se⟩:=cost
  rcases h.bucket hg with I|⟨I,f⟩|⟨I,f⟩|⟨I,f⟩
  ·specialize one I
   simp only[Main,Mode53.spec,ubL,ubM] at one
   rcases one with ⟨F,M,P,YC⟩|⟨F,M,P⟩|⟨F,M,P⟩|⟨F,M⟩|⟨F,M,P,YC⟩|⟨F,M,P⟩|⟨F,M,P,_⟩|⟨F,M⟩
   ·linarith only[C,l,h.q.ha,h.b0,V,hg,hw,A,F]
   ·linarith only[C,l,h.q.ha,h.b0,V,hg,hw,A,F]
   ·linarith only[E,C,h.b0,V,K,B,U,av,yn,ya,hg,s,hw,A,F,M,P]
   ·linarith only[E,J,D,Q,N,V,K,B,U,av,yn,ya,hg,s,A,F,M]
   ·rcases ubS h.q.hp (by decide) (102) with S|S
    ·linarith only[E,Q,C,h.b0,K,B,U,av,yn,ya,hg,A,la,F,M,YC,S]
    ·linarith only[E,D,Q,N,V,K,B,o,av,s,A,I,F,M,YC,S]
   ·rcases ubS h.q.hp (by decide) (89) with S|S
    ·linarith only[E,J,h.q.he.2,C,h.b0,K,B,U,av,yn,ya,hg,A,la,F,P,S]
    ·rcases h.cash67 with R|⟨R,W⟩
     ·rcases h.ueM high with ⟨j,YE⟩|j|⟨j,YE,YD,YI⟩|⟨j,YE,YD,YI⟩
      ·linarith only[R,j]
      ·linarith only[E,J,D,Q,N,K,B,o,s,A,I,F,P,S,R,j]
      ·linarith only[E,J,Q,N,V,K,B,o,uv,hg,s,A,F,P,R,YE]
      ·linarith only[E,J,h.q.he.2,Q,C,h.b0,V,K,h.pay.floor,o,hg,A,F,P,R,YD]
     ·rcases h.uCases with j|⟨j,YE,YD,YI,YM⟩
      ·rcases ubS h.modT (by decide) (0) with YG|YG
       ·linarith only[R,j,YG]
       ·linarith only[E,J,D,Q,N,V,K,B,s,I,F,P,S,j,YG]
      ·linarith only[E,J,D,Q,C,N,V,K,B,uv,hg,A,F,P,R,YD]
   ·rcases h.ubv high with ⟨S,m⟩|⟨S,m,YB,d⟩|⟨S,m,YB,d⟩|⟨S,m,YB,d,YK⟩|⟨S,m,YB,d,YK⟩
    ·rcases h.cash67 with R|⟨R,W⟩
     ·linarith only[S,R]
     ·linarith only[E,D,N,K,av,s,A,O,lm,I,F,M,P,S,m,W]
    ·rcases ubS h.q.hp (by decide) (85) with R|R
     ·rcases step53 p (834) with j|j
      ·linarith only[E,C,N,K,o,yn,ya,s,A,O,I,F,M,P,S,d,R]
      ·linarith only[E,N,K,un,o,av,hg,A,O,lm,F,M,P,YB,R,j]
     ·linarith only[E,Q,N,K,o,s,A,I,F,M,P,S,m,YB,d,R]
    ·rcases h.ueM high with ⟨R,W⟩|R|⟨R,W,YA,n⟩|⟨R,W,YA,n⟩
     ·linarith only[S,R]
     ·linarith only[E,h.q.he.2,N,K,o,A,O,lm,I,F,M,P,S,m,d,R]
     ·linarith only[E,Q,N,K,o,s,A,I,F,M,P,S,m,W,YA,n]
     ·linarith only[E,l,N,K,o,s,A,O,high.w5,lm,I,F,M,P,S,n]
    ·linarith only[E,D,C,N,K,o,s,A,lm,I,F,M,P,S,m,d]
    ·linarith only[E,D,C,N,K,o,s,A,lm,I,F,M,P,S,m,d]
   ·rcases se I F with ⟨S,m⟩|S
    ·simp only at m
     rcases h.ubv high with ⟨R,W⟩|⟨R,W,YA,n⟩|⟨R,W,YA,n⟩|⟨R,W,YA,n,YJ⟩|⟨R,W,YA,n,YJ⟩
     ·linarith only[E,J,D,N,K,h.pay.floor,av,yn,ya,s,A,O,lm,I,F,M,W]
     ·linarith only[E,J,D,C,N,K,o,yn,ya,s,A,O,I,F,M,R,n]
     ·linarith only[E,J,l,N,K,o,s,A,O,high.w5,lm,I,F,M,R,n]
     ·linarith only[E,J,D,C,N,K,o,s,A,lm,I,F,M,R,W,n]
     ·linarith only[E,J,D,C,N,K,o,s,A,lm,I,F,M,R,W,n]
    ·linarith only[E,J,l,N,K,U,h.pay.floor,un,av,s,A,O,lm,I,M,S]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,ubL,ubM] at y
   linarith only[J,D,Q,C,N,V,K,B,U,av,yn,ya,A,O,I,f,y]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,ubL,ubM] at y
   linarith only[J,D,Q,C,N,V,K,B,U,av,yn,ya,cm,A,O,I,y]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,ubL,ubM] at y
   rcases h.ubv high with ⟨x,g⟩|⟨x,g,YH,YF⟩|⟨x,g,YH,YF⟩|⟨x,g,YH,YF,YL⟩|⟨x,g,YH,YF,YL⟩
   ·linarith only[J,D,Q,C,N,V,K,B,av,yn,ya,A,O,I,f,y,x]
   ·rcases ubV hb0 (by decide) (26) with S|S
    ·linarith only[J,D,Q,N,V,K,B,o,av,yn,ya,A,O,I,f,y,x]
    ·linarith only[J,D,Q,C,N,K,B,o,yn,ya,cm,A,O,y,x,YF,S]
   ·linarith only[J,Q,N,K,B,un,o,av,A,O,lm,la,I,f,y,g]
   ·linarith only[J,D,C,N,V,K,B,o,s,A,lm,I,f,y,x,g]
   ·linarith only[J,D,C,N,V,K,B,o,s,A,lm,I,f,y,x,g]
end ProximityPrize.SubmissionBinaryLower.ube.ubf
end
namespace ProximityPrize.SubmissionBinaryLower.uga.Frame
open Lean (RArray)
open FQ RationalRows ube.ubf
set_option maxRecDepth 25000
set_option maxHeartbeats 240000000
theorem LF5254 (z:Site74) (pay:∀ (d:Line53),ub6 .a 256 d → 0≤T0 256 z d):F5254 z:=by
 have h:=pay ⟨36005612,24046836,-30724577,6436504,18380949,-24817313,2063467,0,15937363,31632131,625029,8429645,-17085020,5312453,951004,0,885408⟩ ⟨by decide,by decide,by decide,cast75xj18k3⟩
 dsimp only [F5254,holds,coords,R5254,qval,coord]
 norm_num [Line53.total,Line53.offset] at h
 linear_combination (2:ℚ)/2*h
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
theorem LF5274 (z:Site74) (pay:∀ (d:Line53),ub6 .f 1024 d → 0≤T0 1024 z d):F5274 z:=by change (0:ℚ)≤0;exact le_rfl
end ProximityPrize.SubmissionBinaryLower.uga.Frame

section
set_option maxHeartbeats 95000000
set_option maxRecDepth 7600
namespace ProximityPrize.SubmissionBinaryLower.ube.ubf
theorem cast75xs1142k0:RulesSp73 .g 32 ⟨98892137,88929853,-138072741,33702566,35333930,-69036355,-16537385,14698300,5183254,142409999,0,-300057,-25461014,0,3889968,202652,1032590⟩ 10000010:=by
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
  rcases cost with ⟨C,B,K,J⟩|⟨C,B⟩|⟨C,B⟩|⟨C,B⟩|⟨C,B⟩
  ·rcases h.vCases with F|⟨F,YB,YA,l,g,m⟩
   ·rcases h.ucJ with ⟨I,M⟩|⟨I,M⟩|⟨I,M,P,V⟩|⟨I,M,P,V⟩|⟨I,M,P,V⟩|⟨I,M,P,V⟩|⟨I,M,P,V⟩
    ·linarith only[E,D,h.q.hv.1,N,h.so,W,j,U,O,az,C,B,K,J,I]
    ·rcases ubS h.q.hp (by decide) (0) with n|n
     ·linarith only[E,D,N,h.so,re,f,S,W,O,C,B,K,J,F]
     ·linarith only[E,G,D,h.b0,h.so,f,S,j,C,B,K,J,F,M,n]
    ·linarith only[E,G,D,N,f,S,j,O,C,B,K,J,F,M,P]
    ·linarith only[E,G,D,N,f,S,j,O,C,B,K,J,F,M,P]
    ·linarith only[E,G,D,N,f,S,j,O,C,B,K,J,F,M,P]
    ·linarith only[E,G,D,N,f,S,j,O,C,B,K,J,F,M,P]
    ·linarith only[E,G,D,N,f,S,j,O,C,B,K,J,F,M,P]
   ·linarith only[E,D,N,A,W,s,U,kz,C,B,K,J,F,m]
  ·rcases h.vCases with F|⟨F,YB,YA,l,g,m⟩
   ·rcases ubS (show (a-a%2)%2=0 by omega) (by decide) (19) with I|I
    ·linarith only[E,R,Q,D,N,A,S,o,ue,W,O,C,B,F]
    ·linarith only[E,R,Q,G,D,h.b0,h.so,A,h.limit,S,ya,C,B,F,I]
   ·linarith only[E,R,Q,h.q.he.1,D,N,A,W,U,O,C,B,F,m]
  ·linarith only[E,R,Q,h.q.he.1,D,N,A,S,o,W,U,O,C,B]
  ·linarith only[E,R,Q,h.q.he.1,D,N,A,S,o,W,U,O,C,B]
  ·rcases ubS h.q.hp (by decide) (3) with F|F
   ·linarith only[h.q.hv.1,s,x,C,F]
   ·rcases h.vCases with I|⟨I,M,P,V,YC,d⟩
    ·linarith only[E,R,Q,G,D,N,h.so,A,S,uk,W,B,F,I]
    ·linarith only[E,R,Q,D,N,A,W,s,kz,C,B,F,I,d]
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
  rcases cost with ⟨A,B⟩|⟨A,B⟩|⟨A,B,C⟩|⟨A,B,C⟩|⟨A,B⟩
  ·linarith only[F,E,D,h.q.hv.2,h.b0,h.so,h.pay.pole.1,P,R,I,O,K,J,gr,her,B,sB]
  ·linarith only[F,E,D,h.b0,h.so,M,P,I,O,K,N,J,gr,her,A,B,sB]
  ·linarith only[F,E,D,h.b0,h.so,M,P,I,O,K,N,J,gr,her,A,C,sB]
  ·linarith only[F,E,h.q.he.2,D,h.bi,M,Q,I,K,J,hw,gr,her,A,C,sB]
  ·linarith only[F,E,h.q.he.2,D,h.bi,M,Q,I,K,J,hw,gr,her,A,B,sB]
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
  have rv:2*v≤r:=by have :=h.q.hv;have :=h.q.hr;by_cases t:v=1<;>[have :=hv t;skip]<;>omega
  obtain ⟨M,nu,lmu,xmu,nuq,rest,eqn⟩:=cost
  rcases h.step S with J|J
  ·specialize eqn J
   simp only[Mode53.spec,ubL,ubM] at eqn
   rcases eqn with ⟨B,F⟩|⟨B,F,K,P⟩|⟨B,F,K,P⟩|⟨B,F,K⟩
   ·rcases nu with D|D
    ·linarith only[I,E,C,O,N,A,V,W,Q,S,R,hk,hL,hX,B,F,sB,D]
    ·linarith only[I,C,m,O,N,U,f,Q,S,R,hk,hL,hX,B,F,sB,D]
   ·rcases nu with D|D
    ·linarith only[I,E,C,O,N,A,V,W,Q,S,R,hk,B,F,K,P,sB,D]
    ·linarith only[I,C,m,O,N,U,f,Q,S,R,hk,B,F,K,P,sB,D]
   ·rcases nu with D|D
    ·linarith only[I,E,C,O,N,A,V,W,Q,S,R,hk,B,F,K,P,sB,D]
    ·linarith only[I,C,m,O,N,U,f,Q,S,R,hk,B,F,K,P,sB,D]
   ·linarith only[I,E,C,h.q.hr,O,N,A,n,Q,R,hk,J,B,F,K,sn]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,ubL,ubM] at y
   rcases nu with B|B
   ·linarith only[E,C,O,N,A,V,W,Q,j,R,hs,lmu,xmu,J,y,sn,sB,B]
   ·linarith only[E,C,O,N,A,U,Q,j,R,hk,rv,lmu,xmu,J,y,sn,B]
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
  have hw:r+1≤w:=high.hw
  obtain ⟨lm,la,lb⟩:=h.peak high
  obtain ⟨rest,hb2,hb3,one,se⟩:=cost
  rcases h.bucket hg with I|⟨I,g⟩|⟨I,g⟩|⟨I,g⟩
  ·specialize one I
   simp only[Main,Mode53.spec,ubL,ubM] at one
   rcases one with ⟨C,F,N,YB⟩|⟨C,F,N⟩|⟨C,F,N⟩|⟨C,F⟩|⟨C,F,N,YB⟩|⟨C,F,N⟩|⟨C,F,N,_⟩|⟨C,F⟩
   ·linarith only[x,h.q.hv.2,P,V,U,hg,hw,A,C]
   ·linarith only[x,h.q.hv.2,P,V,U,hg,hw,A,C]
   ·linarith only[J,K,x,P,V,U,d,av,m,hg,n,hw,A,C,F,N,sB]
   ·linarith only[J,S,K,D,E,P,V,U,B,av,m,hg,n,A,C,F,sB]
   ·rcases h.vCases with M|⟨M,W,YF,YE,YD,YA⟩
    ·linarith only[J,D,E,P,V,U,d,av,m,hg,A,C,F,N,YB,sB,M]
    ·linarith only[J,E,V,U,B,m,hg,n,A,C,F,N,YB,sB,M,W,YA]
   ·rcases ubS h.q.hp (by decide) (11) with M|M
    ·rcases h.vCases with Q|⟨Q,R,f,j,YC,YI⟩
     ·rcases step53 e (0) with s|s
      ·linarith only[x,P,V,U,hg,n,A,C,M,s]
      ·linarith only[J,S,E,V,U,d,av,m,hg,A,la,C,F,N,sB,Q,s]
     ·linarith only[h.q.he.2,hg,A,C,M,R,j]
    ·linarith only[J,S,D,E,V,U,d,av,ay,n,A,I,C,F,N,sB,M]
   ·rcases h.vCases with M|⟨M,W,YF,YE,YD,YA⟩
    ·rcases h.ubv high with ⟨Q,R⟩|⟨Q,R,f,j⟩|⟨Q,R,f,j⟩|⟨Q,R,f,j,YC⟩|⟨Q,R,f,j,YC⟩
     ·linarith only[J,K,D,E,o,av,m,ay,A,lm,I,C,F,N,sB,M,Q]
     ·rcases ubS h.q.hp (by decide) (10) with s|s
      ·linarith only[J,K,x,P,o,d,m,hg,A,O,C,F,N,sB,Q,f,s]
      ·linarith only[J,K,D,E,o,d,m,A,I,C,F,N,sB,M,Q,R,s]
     ·linarith only[J,K,E,P,o,d,m,A,lm,I,C,F,N,sB,M,Q,R]
     ·linarith only[J,K,D,o,d,ay,n,A,lm,I,C,F,N,sB,M,Q,R]
     ·linarith only[J,K,D,o,d,ay,n,A,lm,I,C,F,N,sB,M,Q,R]
    ·rcases h.ubv high with ⟨Q,R⟩|⟨Q,R,f,j⟩|⟨Q,R,f,j⟩|⟨Q,R,f,j,YC⟩|⟨Q,R,f,j,YC⟩
     ·linarith only[YD,Q]
     ·linarith only[J,K,E,o,B,m,n,A,O,I,C,F,N,sn,M,W,YA]
     ·linarith only[h.q.he.2,E,O,M,W,f]
     ·linarith only[n,O,M,W,R]
     ·linarith only[n,O,M,W,R]
   ·rcases se I C with ⟨M,W⟩|M
    ·simp only at W
     linarith only[J,S,K,D,E,o,B,d,m,n,A,O,lm,I,C,W,sn]
    ·linarith only[J,S,K,D,E,o,B,d,m,n,A,O,lm,I,F,M,sn]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,ubL,ubM] at y
   linarith only[S,K,D,E,P,V,U,B,d,m,n,A,O,I,g,y,sn]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,ubL,ubM] at y
   rcases hb3 I with l|⟨l,YH,YG⟩|l
   ·linarith only[S,K,D,E,P,V,U,B,av,m,cm,n,A,I,y,sB,l]
   ·rcases h.vCases with M|⟨M,W,YF,YE,YD,YA⟩
    ·linarith only[D,E,P,V,U,B,av,m,cm,lm,I,y,sn,l,YH,YG,M]
    ·linarith only[E,o,B,m,cm,n,A,O,I,y,sn,l,YH,YG,M,W,YA]
   ·linarith only[S,K,D,E,o,B,d,m,cm,n,A,O,lm,I,y,sn,l]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,ubL,ubM] at y
   linarith only[S,K,D,E,P,V,U,B,d,m,cm,n,A,O,g,y,sn]
end ProximityPrize.SubmissionBinaryLower.ube.ubf
end
namespace ProximityPrize.SubmissionBinaryLower.uga.Frame
open Lean (RArray)
open FQ RationalRows ube.ubf
set_option maxRecDepth 25000
set_option maxHeartbeats 240000000
theorem LF5217 (z:Site74) {sel:FifthJet.Trial} (pay:∀ (d:Line53) (C E:ℤ),uiA sel 32 d C E → 0≤T0 32 z d+C*z.mix+E*z.x23):F5217 z:=by
 have h:=pay ⟨98892137,88929853,-138072741,33702566,35333930,-69036355,-16537385,14698300,5183254,142409999,0,-300057,-25461014,0,3889968,202652,1032590⟩ (0) (10000010) ⟨by decide,by decide,by decide,gsp75 cast75xs1142k0⟩
 dsimp only [F5217,holds,coords,R5217,qval,coord]
 norm_num [Line53.total,Line53.offset] at h
 linear_combination (2:ℚ)/1*h
end ProximityPrize.SubmissionBinaryLower.uga.Frame

section
set_option maxHeartbeats 95000000
set_option maxRecDepth 7600
namespace ProximityPrize.SubmissionBinaryLower.ube.ubf
theorem cast75xs1256k0:RulesSp73 .g 64 ⟨4000000500,2453522089,-3999999980,975789030,1024211085,-1999999975,-414062502,185643566,288237025,2000000010,0,908296842,-947942330,0,236985614,0,0⟩ 3511519431:=by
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
  rcases cost with ⟨A,E,l,g⟩|⟨A,E⟩|⟨A,E⟩|⟨A,E⟩|⟨A,E⟩
  ·rcases h.vCases with F|⟨F,x,s,o,n,j⟩
   ·rcases h.ucJ with ⟨K,J⟩|⟨K,J⟩|⟨K,J,N,Q⟩|⟨K,J,N,Q⟩|⟨K,J,N,Q⟩|⟨K,J,N,Q⟩|⟨K,J,N,Q⟩
    ·linarith only[C,B,h.q.hs,I,ue,R,P,M,A,E,F,K]
    ·rcases ubS h.q.hp (by decide) (0) with f|f
     ·linarith only[C,B,h.q.hK,I,re,O,S,R,M,A,E,F]
     ·linarith only[C,G,B,I,h.so,O,S,V,A,E,F,J,f]
    ·linarith only[C,G,B,I,O,S,V,M,A,E,F,J,N]
    ·linarith only[C,G,B,I,O,S,V,M,A,E,F,J,N]
    ·linarith only[C,G,B,I,O,S,V,M,A,E,F,J,N]
    ·linarith only[C,G,B,I,O,S,V,M,A,E,F,J,N]
    ·linarith only[C,G,B,I,O,S,V,M,A,E,F,J,N]
   ·linarith only[C,B,I,D,O,R,m,P,d,A,E,F]
  ·linarith only[C,U,h.q.he.1,B,h.q.hr,I,D,O,R,P,M,A]
  ·linarith only[C,U,h.q.he.1,B,h.q.hr,I,D,O,R,P,M,A]
  ·linarith only[C,U,h.q.he.1,B,h.q.hr,I,D,O,R,P,M,A]
  ·rcases h.vCases with F|⟨F,x,s,o,n,j⟩
   ·rcases ubS h.q.hp (by decide) (7) with K|K
    ·linarith only[h.q.hv.1,m,W,A,K]
    ·linarith only[C,U,G,B,I,h.so,D,S,uk,R,F,K]
   ·linarith only[C,U,B,I,D,R,m,d,W,A,F,j]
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
  rcases cost with ⟨B,C⟩|⟨B,C⟩|⟨B,C,N⟩|⟨B,C,N⟩|⟨B,C⟩
  ·linarith only[E,D,h.b0,h.so,A,J,I,F,M,K,gr,her,B,sB]
  ·linarith only[E,D,h.b0,h.so,A,J,I,F,M,K,gr,her,B,sB]
  ·linarith only[E,D,h.bi,A,J,I,F,M,K,hw,ef,gr,her,sB]
  ·linarith only[E,D,h.bi,A,J,I,F,M,K,hw,gr,her,B,sB]
  ·linarith only[E,D,h.bi,A,J,I,F,M,K,hw,gr,her,B,sB]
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
  have rv:2*v≤r:=by have :=h.q.hv;have :=h.q.hr;by_cases t:v=1<;>[have :=hv t;skip]<;>omega
  obtain ⟨M,nu,lmu,xmu,nuq,rest,eqn⟩:=cost
  rcases h.step Q with E|E
  ·specialize eqn E
   simp only[Mode53.spec,ubL,ubM] at eqn
   rcases eqn with ⟨B,F⟩|⟨B,F,S,V⟩|⟨B,F,S,V⟩|⟨B,F,S⟩
   ·rcases nu with C|C
    ·linarith only[D,J,K,A,P,R,U,N,Q,O,hk,hs,hL,B,sB,C]
    ·linarith only[D,I,K,h.so,A,P,R,N,Q,O,hs,hL,B,sB,C]
   ·rcases nu with C|C
    ·linarith only[D,J,K,A,P,R,U,N,Q,O,hk,hs,B,F,sB,C]
    ·linarith only[D,I,K,h.so,A,P,R,N,Q,O,hs,B,F,sB,C]
   ·rcases nu with C|C
    ·linarith only[D,J,K,A,P,R,U,N,Q,O,hk,hs,B,F,sB,C]
    ·linarith only[D,I,K,h.so,A,P,R,N,Q,O,hs,B,F,sB,C]
   ·linarith only[D,J,K,A,W,j,N,O,hk,hs,rv,E,B,sn]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,ubL,ubM] at y
   rcases nu with B|B
   ·linarith only[I,J,K,A,P,U,N,f,O,hk,hs,lmu,E,sn,sB,B]
   ·linarith only[I,J,K,A,W,N,f,O,hk,hs,rv,lmu,E,sn,B]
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
  have hw:r+1≤w:=high.hw
  obtain ⟨d,la,lb⟩:=h.peak high
  obtain ⟨rest,hb2,hb3,one,se⟩:=cost
  rcases h.bucket g with E|⟨E,f⟩|⟨E,f⟩|⟨E,f⟩
  ·specialize one E
   simp only[Main,Mode53.spec,ubL,ubM] at one
   rcases one with ⟨C,I,W,YG⟩|⟨C,I,W⟩|⟨C,I,W⟩|⟨C,I⟩|⟨C,I,W,YG⟩|⟨C,I,W⟩|⟨C,I,W,_⟩|⟨C,I⟩
   ·linarith only[h.q.hv.1,YC,V,YB,S,g,hw,B,C]
   ·linarith only[h.q.hv.1,YC,V,YB,S,g,hw,B,C]
   ·linarith only[F,h.q.hv.1,YB,S,A,un,l,R,g,m,hw,B,C,I,sB]
   ·linarith only[F,K,D,YB,S,A,un,uv,l,R,g,m,B,C,sB]
   ·linarith only[F,D,YB,S,A,un,uv,l,R,g,m,B,C,I,sB]
   ·rcases ubS h.q.hp (by decide) (22) with J|J
    ·rcases h.vCases with N|⟨N,P,o,n,YD,YF⟩
     ·linarith only[F,K,V,YB,S,A,l,R,g,B,la,C,sB,J,N]
     ·linarith only[h.q.he.2,g,B,C,J,P,n]
    ·rcases h.vCases with N|⟨N,P,o,n,YD,YF⟩
     ·rcases ubS (show (a-a%2)%2=0 by omega) (by decide) (0) with j|j
      ·linarith only[F,K,M,D,O,s,l,ay,B,E,C,sB,J,N,j]
      ·linarith only[F,K,M,D,YB,S,s,l,g,B,C,sB,J,N,j]
     ·linarith only[F,K,D,YC,O,A,R,m,B,E,C,sB,J,P,YF]
   ·rcases h.vCases with J|⟨J,x,YJ,YI,YH,YE⟩
    ·rcases h.ubv high with ⟨N,P⟩|⟨N,P,o,n⟩|⟨N,P,o,n⟩|⟨N,P,o,n,YD⟩|⟨N,P,o,n,YD⟩
     ·linarith only[F,M,D,O,l,R,B,d,E,C,I,sn,sB,J,N]
     ·rcases ubS h.q.hp (by decide) (21) with j|j
      ·linarith only[F,V,O,s,R,g,B,d,C,I,sB,J,N,o,j]
      ·linarith only[F,M,D,O,s,ay,B,E,C,I,sB,J,N,P,j]
     ·linarith only[F,D,V,O,s,R,B,d,E,C,I,sB,J,N,P]
     ·linarith only[F,M,O,s,ay,m,B,d,E,C,I,sB,J,N,P]
     ·linarith only[F,M,O,s,ay,m,B,d,E,C,I,sB,J,N,P]
    ·linarith only[F,D,O,A,R,m,B,Q,E,C,I,sn,J,x,YE]
   ·rcases se E C with ⟨J,x⟩|J
    ·simp only at x
     linarith only[F,K,D,O,A,s,R,ay,m,B,Q,d,E,C,sn]
    ·linarith only[F,K,D,O,A,s,R,ay,m,B,Q,d,E,J,sn]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,ubL,ubM] at y
   linarith only[K,D,O,A,s,uv,R,ay,m,B,Q,la,E,f,sn]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,ubL,ubM] at y
   rcases hb3 E with U|⟨U,YA,YL⟩|U
   ·linarith only[K,D,YB,S,A,un,uv,l,R,cm,m,B,E,sB,U]
   ·rcases h.vCases with J|⟨J,x,YJ,YI,YH,YE⟩
    ·linarith only[M,D,V,O,S,A,l,R,cm,B,d,E,sn,YA,J]
    ·linarith only[D,O,A,R,cm,m,B,Q,E,sn,U,YA,J,x,YE]
   ·linarith only[K,D,O,A,s,R,ay,cm,m,B,Q,d,E,sn,U]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,ubL,ubM] at y
   rcases h.vCases with U|⟨U,YA,YL,YN,YM,YK⟩
   ·linarith only[K,M,D,V,O,S,A,s,R,cm,B,d,f,sn,U]
   ·linarith only[K,D,YC,O,S,A,R,cm,m,B,Q,f,sn,YA,YK]
end ProximityPrize.SubmissionBinaryLower.ube.ubf
end
namespace ProximityPrize.SubmissionBinaryLower.uga.Frame
open Lean (RArray)
open FQ RationalRows ube.ubf
set_option maxRecDepth 25000
set_option maxHeartbeats 240000000
theorem LF5221 (z:Site74) {sel:FifthJet.Trial} (pay:∀ (d:Line53) (C E:ℤ),uiA sel 64 d C E → 0≤T0 64 z d+C*z.mix+E*z.x23):F5221 z:=by
 have h:=pay ⟨4000000500,2453522089,-3999999980,975789030,1024211085,-1999999975,-414062502,185643566,288237025,2000000010,0,908296842,-947942330,0,236985614,0,0⟩ (0) (3511519431) ⟨by decide,by decide,by decide,gsp75 cast75xs1256k0⟩
 dsimp only [F5221,holds,coords,R5221,qval,coord]
 norm_num [Line53.total,Line53.offset] at h
 linear_combination (2:ℚ)/2*h
end ProximityPrize.SubmissionBinaryLower.uga.Frame

section
set_option maxHeartbeats 95000000
set_option maxRecDepth 7600
namespace ProximityPrize.SubmissionBinaryLower.ube.ubf
theorem cast75xp587k0:EvenRules53 1024 ⟨65160155,65160155,-113925183,32605695,24357022,-56962577,-32554007,8197055,48904482,97570744,0,-12295577,120,0,0,0,0⟩:=by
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
  rcases cost with J|J|J
  ·rcases h.vCases with C|⟨C,L,Q,P,d,W⟩
   ·rcases h.ucJ with ⟨D,F⟩|⟨D,F⟩|⟨D,F,K,S⟩|⟨D,F,K,S⟩|⟨D,F,K,S⟩|⟨D,F,K,S⟩|⟨D,F,K,S⟩
    ·linarith only[B,A,f,R,N,U,E,O,J,C,D]
    ·rcases ubS h.q.hp (by decide) (0) with V|V
     ·linarith only[B,A,G,h.q.hs,M,R,E,J,D,V]
     ·linarith only[B,h.q.he.2,A,h.b0,h.so,M,N,J,C,D,F,V]
    ·linarith only[B,A,M,N,E,O,J,C,D,F,K]
    ·linarith only[B,A,M,N,E,O,J,C,D,F,K]
    ·linarith only[B,A,M,N,E,O,J,C,D,F,K]
    ·linarith only[B,A,M,N,E,O,J,C,D,F,K]
    ·linarith only[B,A,M,N,E,O,J,C,D,F,K]
   ·linarith only[B,A,h.b0,h.so,h.pay.pole.1,R,m,j,J,C,W]
  ·rcases h.ucJ with ⟨C,L⟩|⟨C,L⟩|⟨C,L,Q,P⟩|⟨C,L,Q,P⟩|⟨C,L,Q,P⟩|⟨C,L,Q,P⟩|⟨C,L,Q,P⟩
   ·linarith only[B,I,A,o,R,N,U,E,O,J,C]
   ·linarith only[B,A,h.limit,s,M,n,N,m,U,J,L]
   ·linarith only[B,I,A,G,M,R,N,E,O,J,C]
   ·linarith only[B,I,A,G,M,R,N,E,O,J,C]
   ·linarith only[B,I,A,G,M,R,N,E,O,J,C]
   ·linarith only[B,I,A,G,M,R,N,E,O,J,C]
   ·linarith only[B,I,A,G,M,R,N,E,O,J,C]
  ·linarith only[B,h.q.he.2,A,h.b0,h.so,h.pay.pole.1,M,f,R,j,J]
 ·intro k r e w a H G c b v i p T u h lev hb0 B E hw
  norm_num[ubJ] at lev
  subst H
  obtain ⟨Q,N,O,L,K,V,D,M,P,A,J,U,S,R⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  rcases h.vCases with C|⟨C,j,I,f,W,F⟩
  ·linarith only[h.q.hc,h.q.he.1,h.q.hi,h.q.hs,h.b0,h.so,h.pay.pole.1,D,A,B,hw,C]
  ·linarith only[h.q.hc,h.q.hi,h.q.hv.2,h.b0,h.so,h.pay.pole.1,A,B,E,hw,I,F]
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
  have hw:r+1≤w:=high.hw
  obtain ⟨R,la,lb⟩:=h.peak high.toHigh53
  rcases ubV hb0 (by decide) (2) with I|I
  ·rcases ubS h.q.hp (by decide) (409) with A|A
   ·linarith only[h.q.hv.1,h.b0,h.so,h.pay.pole.1,K,L,F,J,N,B,la,I,A]
   ·rcases ubS (show (a-a%2)%2=0 by omega) (by decide) (0) with C|C
    ·linarith only[D,E,h.b0,h.so,M,K,O,F,J,N,B,A,C]
    ·linarith only[D,E,h.b0,h.so,M,K,S,F,J,N,B,I,C]
  ·rcases h.vCases with A|⟨A,Q,W,V,U,P⟩
   ·rcases ubS h.q.hp (by decide) (342) with C|C
    ·linarith only[D,E,M,K,L,O,F,J,B,R,I,A]
    ·linarith only[D,E,M,K,L,O,F,B,R,I,A,C]
   ·linarith only[E,h.pay.pole.1,L,F,J,N,B,high.w2,I,A,Q,P]
end ProximityPrize.SubmissionBinaryLower.ube.ubf
end
namespace ProximityPrize.SubmissionBinaryLower.uga.Frame
open Lean (RArray)
open FQ RationalRows ube.ubf
set_option maxRecDepth 25000
set_option maxHeartbeats 240000000
theorem LF5164 (z:Site74) (pay:∀ (d:Line53),ub6 .even 1024 d → 0≤T0 1024 z d):F5164 z:=by
 have h:=pay ⟨65160155,65160155,-113925183,32605695,24357022,-56962577,-32554007,8197055,48904482,97570744,0,-12295577,120,0,0,0,0⟩ ⟨by decide,by decide,by decide,⟨by decide,by decide,cast75xp587k0⟩⟩
 dsimp only [F5164,holds,coords,R5164,qval,coord]
 norm_num [Line53.total,Line53.offset] at h
 linear_combination (2:ℚ)/1*h
end ProximityPrize.SubmissionBinaryLower.uga.Frame

section
set_option maxHeartbeats 95000000
set_option maxRecDepth 7600
namespace ProximityPrize.SubmissionBinaryLower.ube.ubf
theorem cast75xp634k0:EvenRules53 512 ⟨110847179,96375516,-193777204,55505170,41383557,-67945261,-55341556,0,83203174,220120938,0,0,120,0,0,0,0⟩:=by
 constructor
 ·intro k r e w a H c b v i p T u h lev hb0 hz cost
  norm_num[ubJ] at lev
  subst H
  obtain ⟨j,D,V,S,R,x,W,U,f,P,Q,s,n,m⟩:=h.basics
  have F:=h.q.hc
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨I,E,C,G,J,o,d⟩:=h.noG hz
  rcases cost with B|B|B
  ·rcases h.vCases with A|⟨A,O,N,M,L,K⟩
   ·linarith only[F,h.q.hr,h.bi,h.so,D,E,C,B,A]
   ·linarith only[F,h.q.hi,h.bi,h.so,D,I,G,B,A]
  ·linarith only[F,h.q.he.1,h.q.hv.2,h.bi,h.so,D,C,hz.hw,B]
  ·linarith only[F,h.q.he.2,h.q.hv.1,h.bi,h.so,D,I,G,B]
 ·intro k r e w a H G c b v i p T u h lev hb0 D C hw
  norm_num[ubJ] at lev
  subst H
  obtain ⟨O,B,M,K,J,S,N,L,E,F,I,R,Q,P⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  rcases ubV hb0 (by decide) (0) with A|A
  ·linarith only[h.q.hc,h.q.hi,h.q.hs,h.bi,h.so,B,E,D,C,A]
  ·linarith only[h.q.hc,h.q.he.1,h.q.hi,h.bi,h.so,B,D,C,hw,A]
 ·intro k r e w a H G c b v i p T u h lev hb0 high
  norm_num[ubJ] at lev
  subst H
  obtain ⟨Q,B,N,L,K,U,O,M,P,F,I,S,E,R⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have D:=high.hi
  have C:=high.src
  have hw:r+1≤w:=high.hw
  obtain ⟨J,la,lb⟩:=h.peak high.toHigh53
  rcases ubV hb0 (by decide) (2) with A|A
  ·linarith only[h.q.he.1,h.q.hi,h.b0,h.so,B,F,I,E,D,C,high.eq,A]
  ·linarith only[h.q.he.1,h.q.hi,h.bi,B,E,D,C,high.eq,high.w5,J,A]
end ProximityPrize.SubmissionBinaryLower.ube.ubf
end
namespace ProximityPrize.SubmissionBinaryLower.uga.Frame
open Lean (RArray)
open FQ RationalRows ube.ubf
set_option maxRecDepth 25000
set_option maxHeartbeats 240000000
theorem LF5170 (z:Site74) (pay:∀ (d:Line53),ub6 .even 512 d → 0≤T0 512 z d):F5170 z:=by
 have h:=pay ⟨110847179,96375516,-193777204,55505170,41383557,-67945261,-55341556,0,83203174,220120938,0,0,120,0,0,0,0⟩ ⟨by decide,by decide,by decide,⟨by decide,by decide,cast75xp634k0⟩⟩
 dsimp only [F5170,holds,coords,R5170,qval,coord]
 norm_num [Line53.total,Line53.offset] at h
 linear_combination (2:ℚ)/2*h
end ProximityPrize.SubmissionBinaryLower.uga.Frame

section
set_option maxHeartbeats 95000000
set_option maxRecDepth 7600
namespace ProximityPrize.SubmissionBinaryLower.ube.ubf
theorem cast76xa763k30:Rules53 .f 512 ⟨122850623,122850623,-245700226,56211459,66638779,-122850098,-21034248,0,34171363,280757653,0,22802235,-49110647,4000000002,3401884,0,1183440⟩:=by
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
  rcases cost with ⟨D,C,x,M⟩|⟨D,C⟩|⟨tn71,C⟩
  ·rcases h.vCases with K|⟨K,n,YD,YC,YB,YA⟩
   ·rcases h.ucJ with ⟨E,G⟩|⟨E,G⟩|⟨E,G,N,R⟩|⟨E,G,N,R⟩|⟨E,G,N,R⟩|⟨E,G,N,R⟩|⟨E,G,N,R⟩
    ·linarith only[B,A,h.b0,h.so,F,U,f,J,D,C,M,K,E]
    ·rcases ubS (show (a-a%2)%2=0 by omega) (by decide) (1) with W|W
     ·rcases ubS (show (a-a%2)%2=0 by omega) (by decide) (0) with V|V
      ·linarith only[B,A,h.q.hs,F,U,S,f,J,D,C,M,K]
      ·linarith only[B,A,F,h.limit,U,S,f,o,J,D,C,M,K,V]
     ·linarith only[B,O,A,F,h.limit,S,o,J,D,C,M,K,E,W]
    ·linarith only[B,O,A,F,S,J,D,C,M,K,E,G,N]
    ·linarith only[B,O,A,F,S,J,D,C,M,K,E,G,N]
    ·linarith only[B,O,A,F,S,J,D,C,M,K,E,G,N]
    ·linarith only[B,O,A,F,S,J,D,C,M,K,E,G,N]
    ·linarith only[B,O,A,F,S,J,D,C,M,K,E,G,N]
   ·linarith only[B,A,F,h.pay.pole.1,U,j,Q,s,D,C,M,K]
  ·rcases h.noGPay with K|⟨K,n⟩|K
   ·linarith only[I,d,h.q.hv.2,h.b0,h.so,az,hz.hw,D,K]
   ·linarith only[B,P,I,A,d,F,U,Q,J,D,C,K]
   ·rcases h.ucJ with ⟨E,G⟩|⟨E,G⟩|⟨E,G,N,R⟩|⟨E,G,N,R⟩|⟨E,G,N,R⟩|⟨E,G,N,R⟩|⟨E,G,N,R⟩
    ·linarith only[B,P,I,A,F,U,Q,J,hz.hw,D,C,E]
    ·linarith only[B,P,A,F,h.limit,U,S,g,j,Q,D,C,G]
    ·linarith only[B,P,I,A,d,F,U,S,Q,J,D,C]
    ·linarith only[B,P,I,A,F,U,S,Q,J,hz.hw,D,C]
    ·linarith only[B,P,I,A,F,U,S,Q,J,hz.hw,D,C]
    ·linarith only[B,P,I,A,F,U,S,Q,J,hz.hw,D,C]
    ·linarith only[B,P,I,A,F,U,S,Q,J,hz.hw,D,C]
  ·have tf:4*(k-r+w)≤ -512:=by omega
   linarith only[B,P,O,A,F,S,l,j,s,m,C,tf]
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hb0 D E hw hf hp cost
  norm_num[ubJ] at lev
  subst H
  obtain ⟨V,M,J,I,Q,N,S,R,U,O,P,f,F,W⟩:=h.basics
  have K:=h.q.he.1
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ef,gr,her,lf⟩:=h.outside D hw hf
  obtain ⟨cost,more⟩:=cost
  rcases cost with ⟨B,A⟩|⟨B,A⟩
  ·rcases more (by omega) with C|C
   ·linarith only[h.q.hL,K,h.q.hi,h.b0,h.so,h.cz,h.pay.pole.1,M,N,F,D,E,B,A,C]
   ·linarith only[h.q.hL,K,h.q.hi,h.b0,h.so,h.cz,J,I,F,D,E,B,A,C]
  ·linarith only[h.q.hL,K,h.q.hi,h.b0,h.so,h.cz,J,I,F,D,E,gr,B,A]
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
  have rv:2*v≤r:=by have :=h.q.hv;have :=h.q.hr;by_cases t:v=1<;>[have :=hv t;skip]<;>omega
  obtain ⟨M,nu,lmu,xmu,nuq,rest,eqn⟩:=cost
  rcases h.step S with I|I
  ·specialize eqn I
   simp only[Mode53.spec,ubL,ubM] at eqn
   rcases eqn with ⟨E,J⟩|⟨E,J,R,P⟩|⟨E,J,R,P⟩|⟨E,J,R⟩
   ·rcases nu with D|D
    ·linarith only[F,B,C,O,K,N,A,U,V,W,S,Q,hk,hL,E,J,D]
    ·linarith only[F,B,C,O,K,N,j,f,S,Q,hk,hL,E,J,D]
   ·rcases nu with D|D
    ·linarith only[F,B,C,O,K,N,A,U,V,W,S,Q,hk,E,J,P,D]
    ·linarith only[F,B,C,O,K,N,j,f,S,Q,hk,E,J,P,D]
   ·rcases nu with D|D
    ·linarith only[F,B,C,O,K,N,A,U,V,W,S,Q,hk,E,J,P,D]
    ·linarith only[F,B,C,O,K,N,j,f,S,Q,hk,E,J,P,D]
   ·rcases nu with D|D
    ·linarith only[F,B,C,O,K,N,A,U,m,Q,hk,rv,lmu,I,R,D]
    ·linarith only[F,C,h.q.hs,O,K,N,A,o,s,Q,hk,I,E,R]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,ubL,ubM] at y
   rcases nu with E|E
   ·linarith only[B,C,O,K,N,A,U,V,W,n,Q,hs,rv,lmu,I,y,E]
   ·linarith only[B,C,O,K,N,A,m,n,Q,hk,rv,lmu,I,y,E]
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
  have hw:r+1≤w:=high.hw
  obtain ⟨d,la,lb⟩:=h.peak high
  obtain ⟨rest,hb2,hb3,one,se⟩:=cost
  rcases h.bucket n with I|⟨I,j⟩|⟨I,j⟩|⟨I,j⟩
  ·specialize one I
   simp only[Main,Mode53.spec,ubL,ubM] at one
   rcases one with ⟨B,F,J,x⟩|⟨B,F,J⟩|⟨B,F,J⟩|⟨B,F⟩|⟨B,F,J,x⟩|⟨B,F,J⟩|⟨B,F,J,_⟩|⟨B,F⟩
   ·linarith only[S,h.q.hv.2,h.q.ha,Q,o,n,hw,A,B]
   ·linarith only[S,h.q.hv.2,h.q.ha,Q,o,n,hw,A,B]
   ·linarith only[E,S,Q,o,M,U,m,n,V,hw,A,la,B,F,J]
   ·rcases ubS h.q.hp (by decide) (230) with K|K
    ·linarith only[E,N,S,Q,M,s,un,m,n,V,A,la,B,F,K]
    ·linarith only[E,N,C,D,Q,o,M,U,m,V,A,I,B,F,K]
   ·linarith only[E,C,D,Q,M,s,U,m,n,V,A,la,B,F,x]
   ·rcases ubS h.q.hp (by decide) (179) with K|K
    ·rcases step53 e (0) with O|O
     ·linarith only[S,h.q.ha,Q,o,n,V,A,B,K,O]
     ·rcases h.vCases with W|⟨W,YB,YG,YA,YF,YE⟩
      ·linarith only[E,N,h.q.hv.2,Q,M,U,m,yn,l,n,A,la,B,J,O,W]
      ·linarith only[h.q.he.2,n,A,B,K,YB,YA]
    ·rcases ubS (show (a-a%2)%2=0 by omega) (by decide) (1) with O|O
     ·rcases ubS (show (a-a%2)%2=0 by omega) (by decide) (0) with W|W
      ·linarith only[E,N,C,D,M,U,m,ay,V,A,I,B,J,K,W]
      ·linarith only[E,N,C,D,Q,o,M,U,m,V,A,I,B,J,K]
     ·linarith only[E,N,C,D,Q,o,M,um,U,l,n,V,A,B,J,O]
   ·rcases h.ubv high with ⟨K,P⟩|⟨K,P,f,g⟩|⟨K,P,f,g⟩|⟨K,P,f,g,YD⟩|⟨K,P,f,g,YD⟩
    ·linarith only[E,C,D,M,m,V,A,R,d,I,B,F,J,K]
    ·rcases ubS h.q.hp (by decide) (170) with O|O
     ·linarith only[E,S,M,U,yn,l,n,A,R,B,F,J,K,f,O]
     ·rcases step53 p (1679) with W|W
      ·linarith only[E,D,M,U,V,A,I,B,F,J,K,P,f,O]
      ·linarith only[E,D,M,U,V,A,I,B,F,J,K,P,f,O]
    ·rcases h.vCases with O|⟨O,YC,YK,YJ,YI,YH⟩
     ·linarith only[E,D,M,U,yn,l,A,d,I,B,F,J,K,P,O]
     ·linarith only[h.q.he.2,D,R,f,O,YC]
    ·linarith only[E,C,D,M,U,V,A,d,I,B,F,J,K,P]
    ·linarith only[E,C,D,M,U,V,A,d,I,B,F,J,K,P]
   ·rcases se I B with ⟨K,P⟩|K
    ·simp only at P
     linarith only[E,N,C,D,M,U,m,V,A,R,d,I,B,P]
    ·linarith only[E,N,C,D,M,U,m,V,A,R,d,I,F,K]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,ubL,ubM] at y
   linarith only[N,C,D,Q,o,M,U,m,V,A,R,la,I,j,y]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,ubL,ubM] at y
   linarith only[N,C,D,Q,o,M,U,m,cm,V,A,R,la,I,y]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,ubL,ubM] at y
   linarith only[N,C,D,Q,M,s,U,m,V,A,d,la,I,j,y]
end ProximityPrize.SubmissionBinaryLower.ube.ubf
end
namespace ProximityPrize.SubmissionBinaryLower.uga.Frame
open Lean (RArray)
open FQ RationalRows ube.ubf
set_option maxRecDepth 25000
set_option maxHeartbeats 240000000
theorem LF6024 (z:Site74) (pay:∀ (d:Line53),ub6 .f 512 d → 0≤T0 512 z d):F6024 z:=by
 have h:=pay ⟨122850623,122850623,-245700226,56211459,66638779,-122850098,-21034248,0,34171363,280757653,0,22802235,-49110647,4000000002,3401884,0,1183440⟩ ⟨by decide,by decide,by decide,cast76xa763k30⟩
 dsimp only [F6024,holds,coords,R6024,qval,coord]
 norm_num [Line53.total,Line53.offset] at h
 linear_combination (2:ℚ)/1*h
end ProximityPrize.SubmissionBinaryLower.uga.Frame

section
set_option maxHeartbeats 95000000
set_option maxRecDepth 7600
namespace ProximityPrize.SubmissionBinaryLower.ube.ubf
theorem cast76xa774k0:Rules53 .f 512 ⟨24499275,500,-70930331,16807435,18657855,-35465150,-7691387,8166260,6762904,98151222,0,-2683055,-12425998,4000000002,1022155,573268,220589⟩:=by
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
  rcases cost with ⟨C,B,M,K⟩|⟨C,B⟩|⟨tn71,B⟩
  ·rcases h.vCases with R|⟨R,YC,YF,YE,YD,YB⟩
   ·rcases h.ucJ with ⟨E,J⟩|⟨E,J⟩|⟨E,J,Q,U⟩|⟨E,J,Q,U⟩|⟨E,J,Q,U⟩|⟨E,J,Q,U⟩|⟨E,J,Q,U⟩
    ·linarith only[A,I,G,h.so,F,g,m,W,f,N,C,B,M,K,E]
    ·rcases ubS (show (a-a%2)%2=0 by omega) (by decide) (0) with n|n
     ·rcases step53 i (0) with j|j
      ·linarith only[A,h.q.hK,G,F,re,V,m,N,C,B,M,K,R,E,j]
      ·rcases step53 k (-1) with d|d
       ·linarith only[A,I,D,o,h.so,F,h.pay.pole.1,uk,m,W,C,B,M,K,d]
       ·linarith only[A,D,o,G,F,V,m,W,C,B,M,K,E,j,d]
     ·rcases step53 i (0) with j|j
      ·linarith only[A,G,F,h.limit,re,V,ya,N,C,B,M,K,R,E,n,j]
      ·linarith only[A,D,o,G,h.so,F,V,W,C,B,M,K,E,n,j]
    ·linarith only[A,x,G,F,V,s,W,N,C,B,M,K,R,E,J,Q]
    ·linarith only[A,h.q.hi,G,F,V,s,W,N,C,B,M,K,R,E,J,Q]
    ·linarith only[A,x,G,F,V,s,W,N,C,B,M,K,R,E,J,Q]
    ·linarith only[A,x,G,F,V,s,W,N,C,B,M,K,R,E,J,Q]
    ·linarith only[A,h.q.hi,G,F,V,s,W,N,C,B,M,K,R,E,J,Q]
   ·linarith only[A,h.q.hi,G,F,h.pay.pole.1,m,W,f,kz,C,B,M,K,R,YB]
  ·rcases h.noGPay with R|⟨R,YC⟩|R
   ·linarith only[S,I,D,h.b0,h.so,l,hz.hw,C,R]
   ·linarith only[A,P,O,S,G,F,m,s,W,f,N,l,hz.hw,C,B,R]
   ·rcases h.ucJ with ⟨E,J⟩|⟨E,J⟩|⟨E,J,Q,U⟩|⟨E,J,Q,U⟩|⟨E,J,Q,U⟩|⟨E,J,Q,U⟩|⟨E,J,Q,U⟩
    ·linarith only[A,P,O,D,G,F,m,s,W,f,N,l,hz.hw,C,B,E]
    ·linarith only[A,P,O,D,G,F,h.limit,g,V,uv,s,W,f,C,B,J]
    ·linarith only[A,P,O,I,D,o,G,F,V,m,W,N,C,B,E]
    ·linarith only[A,P,O,I,D,o,G,F,V,m,W,N,C,B,E]
    ·linarith only[A,P,O,S,I,D,G,F,g,V,m,f,N,C,B]
    ·linarith only[A,P,O,S,I,D,G,F,g,V,m,f,N,C,B]
    ·rcases ubS (show (a-a%2)%2=0 by omega) (by decide) (0) with n|n
     ·linarith only[A,P,O,S,o,G,F,V,m,s,W,N,C,B,E,Q]
     ·linarith only[A,P,O,S,I,D,G,F,g,V,f,N,C,B,n]
  ·have tf:4*(k-r+w)≤ -512:=by omega
   linarith only[A,P,O,x,I,G,F,V,uk,m,W,kz,YA,B,tf]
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
  rcases cost with ⟨B,A⟩|⟨B,A⟩
  ·rcases hf with E|E
   ·rcases more (by omega) with D|D
    ·linarith only[P,O,C,h.q.ha,h.bi,h.so,h.cz,h.pay.pole.1,N,M,I,K,F,J,A,E,D]
    ·linarith only[P,O,C,h.q.hi,h.bi,h.so,h.cz,N,M,I,Q,K,F,J,B,A,D]
   ·linarith only[P,O,C,h.q.hi,h.bi,h.so,h.cz,h.pay.pole.1,R,M,S,I,K,F,J,A,E]
  ·linarith only[P,O,C,h.q.hi,h.bi,h.so,h.cz,N,M,I,Q,K,F,J,gr,B,A]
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
  have rv:2*v≤r:=by have :=h.q.hv;have :=h.q.hr;by_cases t:v=1<;>[have :=hv t;skip]<;>omega
  obtain ⟨M,nu,lmu,xmu,nuq,rest,eqn⟩:=cost
  rcases h.step U with O|O
  ·specialize eqn O
   simp only[Mode53.spec,ubL,ubM] at eqn
   rcases eqn with ⟨D,F⟩|⟨D,F,J,Q⟩|⟨D,F,J,Q⟩|⟨D,F,J⟩
   ·rcases nu with C|C
    ·linarith only[E,B,I,f,N,P,K,A,V,R,U,S,hk,hL,hX,D,F,C]
    ·linarith only[E,B,W,N,P,K,m,V,R,o,U,S,hk,hL,hX,D,F,C]
   ·rcases nu with C|C
    ·linarith only[E,B,I,f,N,P,K,A,V,R,U,S,hk,D,F,J,Q,C]
    ·linarith only[E,B,W,N,P,K,m,V,R,o,U,S,hk,D,F,J,Q,C]
   ·rcases nu with C|C
    ·linarith only[E,B,I,f,N,P,K,A,V,R,U,S,hk,D,F,J,Q,C]
    ·rcases step53 k (85) with j|j
     ·linarith only[E,I,N,P,K,m,V,R,o,U,S,hk,D,F,J,Q,C,j]
     ·linarith only[E,W,N,K,m,V,R,o,U,S,hk,hs,D,F,J,Q,C,j]
   ·rcases nu with C|C
    ·linarith only[E,B,I,f,N,P,K,A,V,n,R,U,S,hk,lmu,xmu,J,C]
    ·linarith only[E,B,W,h.q.hr,N,P,K,A,n,R,S,hk,O,D,F,J]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,ubL,ubM] at y
   rcases nu with D|D
   ·linarith only[B,I,f,N,P,K,A,m,n,R,s,S,hs,lmu,xmu,O,y,D]
   ·linarith only[B,W,N,P,K,A,x,n,R,s,S,hk,lmu,xmu,O,y,D]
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
  have hw:r+1≤w:=high.hw
  obtain ⟨l,la,lb⟩:=h.peak high
  obtain ⟨rest,hb2,hb3,one,se⟩:=cost
  rcases h.bucket hg with F|⟨F,s⟩|⟨F,s⟩|⟨F,s⟩
  ·specialize one F
   simp only[Main,Mode53.spec,ubL,ubM] at one
   rcases one with ⟨B,D,J,YB⟩|⟨B,D,J⟩|⟨B,D,J⟩|⟨B,D⟩|⟨B,D,J,YB⟩|⟨B,D,J⟩|⟨B,D,J,_⟩|⟨B,D⟩
   ·linarith only[N,h.q.hv.2,n,m,f,hg,hw,A,B]
   ·linarith only[N,h.q.hv.2,n,m,f,hg,hw,A,B]
   ·linarith only[C,I,N,m,f,K,j,o,x,hg,W,hw,A,la,B,D,J]
   ·rcases ubS h.q.hp (by decide) (230) with M|M
    ·linarith only[C,O,I,N,n,f,K,j,o,x,hg,W,A,la,B,D,M]
    ·rcases ubS (show (a-a%2)%2=0 by omega) (by decide) (0) with P|P
     ·linarith only[C,O,I,E,R,Q,K,j,o,ay,W,A,F,B,D,M,P]
     ·linarith only[C,O,I,E,Q,f,K,j,o,ya,hg,W,A,B,D,M,P]
   ·linarith only[C,E,N,Q,f,K,j,o,x,hg,W,A,la,B,D,J,YB]
   ·rcases ubS h.q.hp (by decide) (179) with M|M
    ·rcases step53 i (0) with P|P
     ·rcases step53 e (0) with S|S
      ·linarith only[N,n,m,f,hg,A,B,M,P,S]
      ·linarith only[C,O,m,K,un,j,o,x,hg,A,la,B,D,J,M,P,S]
     ·rcases ubS h.q.hp (by decide) (178) with S|S
      ·linarith only[h.q.he.2,N,h.q.hv.2,n,m,f,hg,A,B,S]
      ·linarith only[C,O,N,Q,f,K,j,o,ay,W,A,F,B,D,J,P,S]
    ·rcases ubS (show (a-a%2)%2=0 by omega) (by decide) (0) with P|P
     ·linarith only[C,O,E,R,Q,K,j,o,ay,W,A,F,B,D,J,M,P]
     ·rcases step53 k (333) with S|S
      ·linarith only[C,O,N,m,f,K,um,j,ay,W,A,F,B,D,J,M,S]
      ·rcases ubS h.q.hp (by decide) (180) with d|d
       ·linarith only[C,O,E,R,Q,K,j,o,W,A,F,B,D,J,M,P,S]
       ·linarith only[C,O,E,m,Q,K,um,j,ay,W,A,F,B,D,J,S,d]
   ·rcases h.ubv high with ⟨M,V⟩|⟨M,V,g,YA⟩|⟨M,V,g,YA⟩|⟨M,V,g,YA,YD⟩|⟨M,V,g,YA,YD⟩
    ·linarith only[C,I,E,R,Q,K,o,x,ay,W,A,l,F,B,D,J,M]
    ·rcases ubS h.q.hp (by decide) (170) with P|P
     ·linarith only[C,I,N,n,Q,K,j,x,W,high.w2,l,F,B,D,J,M,P]
     ·rcases step53 p (1679) with S|S
      ·linarith only[C,I,R,Q,K,j,ay,W,A,F,B,D,J,M,V,YA,P,S]
      ·rcases ubS (show (a-a%2)%2=0 by omega) (by decide) (0) with d|d
       ·linarith only[C,I,E,R,Q,K,j,x,W,A,F,B,D,J,M,V,P]
       ·linarith only[C,I,R,Q,K,j,ya,W,A,F,B,D,J,M,V,g,d]
    ·rcases h.vCases with P|⟨P,YC,YH,YG,YF,YE⟩
     ·linarith only[C,I,R,n,Q,K,j,x,A,l,F,B,D,J,M,V,P]
     ·linarith only[h.q.he.2,R,high.w2,g,P,YC]
    ·linarith only[C,I,E,R,Q,K,j,ay,W,A,l,F,B,D,J,M,V]
    ·rcases ubS h.q.hp (by decide) (171) with P|P
     ·linarith only[C,I,N,Q,K,j,ay,W,A,l,F,B,D,J,M,V,P]
     ·linarith only[C,I,E,R,Q,K,j,ay,W,A,high.w5,F,B,D,J,M,P]
   ·rcases se F B with ⟨M,V⟩|M
    ·simp only at V
     linarith only[C,O,I,E,m,Q,K,U,j,o,x,W,A,l,F,B,V]
    ·linarith only[C,O,I,E,m,Q,K,U,j,o,x,W,A,l,F,D,M]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,ubL,ubM] at y
   linarith only[O,I,E,m,Q,f,K,U,un,o,x,W,A,l,F,s,y]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,ubL,ubM] at y
   linarith only[O,I,E,m,Q,f,K,U,un,o,x,cm,W,A,l,F,y]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,ubL,ubM] at y
   linarith only[O,I,E,Q,f,K,U,un,o,x,W,A,high.w2,l,F,s,y]
end ProximityPrize.SubmissionBinaryLower.ube.ubf
end
namespace ProximityPrize.SubmissionBinaryLower.uga.Frame
open Lean (RArray)
open FQ RationalRows ube.ubf
set_option maxRecDepth 25000
set_option maxHeartbeats 240000000
theorem LF6031 (z:Site74) (pay:∀ (d:Line53),ub6 .f 512 d → 0≤T0 512 z d):F6031 z:=by
 have h:=pay ⟨24499275,500,-70930331,16807435,18657855,-35465150,-7691387,8166260,6762904,98151222,0,-2683055,-12425998,4000000002,1022155,573268,220589⟩ ⟨by decide,by decide,by decide,cast76xa774k0⟩
 dsimp only [F6031,holds,coords,R6031,qval,coord]
 norm_num [Line53.total,Line53.offset] at h
 linear_combination (2:ℚ)/1*h
end ProximityPrize.SubmissionBinaryLower.uga.Frame

section
set_option maxHeartbeats 95000000
set_option maxRecDepth 7600
namespace ProximityPrize.SubmissionBinaryLower.ube.ubf
theorem cast76xb8k9:Rules53 .a 128 ⟨25921629,25921629,-32346170,7054790,19146147,-26200797,2528728,0,16884205,-46245,651565,4082577,-18207565,5628187,1034397,0,938030⟩:=by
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
  rcases cost with ⟨C,D,n,x⟩|⟨C,D,n,x,YD⟩|⟨C,D⟩|⟨C,D,n⟩|⟨C,D⟩|⟨C,D,n⟩|⟨C,D,n⟩|⟨C,D⟩
  ·rcases h.vCases with U|⟨U,s,g,YB,Yj,Yf⟩
   ·rcases h.cash67 with M|⟨M,d⟩
    ·rcases h.ucJ with ⟨K,j⟩|⟨K,j⟩|⟨K,j,YC,YE⟩|⟨K,j,YC,YE⟩|⟨K,j,YC,YE⟩|⟨K,j,YC,YE⟩|⟨K,j,YC,YE⟩
     ·linarith only[M,K]
     ·rcases ubS (show (a-a%2)%2=0 by omega) (by decide) (0) with J|J
      ·linarith only[A,I,E,N,re,un,m,ue,S,C,D,x,U]
      ·linarith only[A,E,N,Q,re,un,m,ue,ya,S,C,D,x,U,J]
     ·linarith only[A,V,G,E,N,m,S,C,D,x,U,M,j,YC]
     ·linarith only[A,V,G,E,N,m,S,C,D,x,U,M,j,YC]
     ·linarith only[A,V,G,E,N,m,S,C,D,x,U,M,j,YC]
     ·linarith only[A,V,G,E,m,S,C,D,x,U,M,j,YC,YE]
     ·linarith only[A,V,E,m,l,S,C,D,x,U,M,j,YC,YE]
    ·linarith only[A,I,E,N,re,ue,f,S,C,D,x,U,M]
   ·rcases h.neg hz with M|⟨M,d⟩
    ·linarith only[A,G,E,N,O,un,l,f,kz,D,x,U,M]
    ·linarith only[A,F,G,E,N,O,un,f,C,D,x,U,M]
  ·rcases h.ucJ with ⟨U,s⟩|⟨U,s⟩|⟨U,s,g,YB⟩|⟨U,s,g,YB⟩|⟨U,s,g,YB⟩|⟨U,s,g,YB⟩|⟨U,s,g,YB⟩
   ·linarith only[A,G,YK,YJ,N,un,ue,f,S,C,D,x,YD,U]
   ·rcases h.vCases with M|⟨M,d,YF,o,YW,YV⟩
    ·linarith only[A,I,N,re,un,m,ue,S,C,D,x,YD,M]
    ·linarith only[A,F,G,N,O,un,f,C,D,x,YD,s,M,d]
   ·linarith only[A,G,N,m,l,f,S,C,D,x,YD,U,s,g]
   ·linarith only[A,G,N,m,l,f,S,C,D,x,YD,U,s,g]
   ·linarith only[A,G,N,m,l,f,S,C,D,x,YD,U,s,g]
   ·linarith only[A,V,G,m,l,S,C,D,x,YD,U,s,g,YB]
   ·linarith only[A,V,G,m,l,S,C,D,x,YD,U,s,g,YB]
  ·rcases h.noGPay with U|⟨U,s⟩|U
   ·linarith only[F,P,R,YK,YJ,az,hz.hw,C,U]
   ·rcases h.cash67 with M|⟨M,d⟩
    ·linarith only[U,M]
    ·linarith only[A,B,F,G,P,I,E,av,ur,S,C,D,s,d]
   ·rcases h.ucJ with ⟨M,d⟩|⟨M,d⟩|⟨M,d,YF,o⟩|⟨M,d,YF,o⟩|⟨M,d,YF,o⟩|⟨M,d,YF,o⟩|⟨M,d,YF,o⟩
    ·linarith only[A,B,F,P,R,I,E,av,f,S,C,D,U,d]
    ·linarith only[A,B,V,P,E,Q,un,m,l,f,C,D,U,d]
    ·rcases h.ucM with K|K|K|K|⟨K,j⟩|K|K|K
     ·linarith only[M,K]
     ·linarith only[d,K]
     ·linarith only[A,B,G,P,I,E,re,m,S,C,D,M,o,K]
     ·linarith only[A,B,F,P,I,E,Q,m,l,S,C,D,M,K]
     ·linarith only[A,B,P,I,E,Q,un,m,f,hz.hw,C,D,K,j]
     ·linarith only[A,B,F,R,I,E,m,f,S,C,D,M,YF,K]
     ·linarith only[A,B,P,R,I,E,Q,m,f,S,C,D,M,K]
     ·linarith only[A,B,P,R,I,E,Q,m,f,S,C,D,M,K]
    ·rcases h.vCases with K|⟨K,j,YC,YE,YQ,YO⟩
     ·rcases h.zero67 with J|J|J|⟨J,YA⟩|J|J|J
      ·linarith only[M,J]
      ·linarith only[d,J]
      ·rcases h.ucM with W|W|W|W|⟨W,YI⟩|W|W|W
       ·linarith only[M,W]
       ·linarith only[d,W]
       ·linarith only[A,B,F,G,P,I,E,m,S,C,D,M,J,W]
       ·linarith only[A,B,F,P,R,I,E,Q,m,S,C,D,M,W]
       ·linarith only[A,B,I,E,Q,re,m,S,C,D,M,K,W,YI]
       ·linarith only[A,B,I,E,re,m,S,C,D,M,YF,o,K,W]
       ·linarith only[A,B,I,E,Q,re,m,l,S,C,D,M,K,W]
       ·linarith only[A,B,I,E,Q,re,m,l,S,C,D,M,K,W]
      ·linarith only[A,B,I,E,Q,re,m,l,S,C,D,M,K,YA]
      ·linarith only[A,B,I,E,re,m,yn,ya,S,C,D,M,o,K,J]
      ·linarith only[A,B,I,E,Q,re,m,l,S,C,D,M,K,J]
      ·linarith only[A,B,I,E,Q,re,m,l,S,C,D,M,K,J]
     ·rcases h.zero67 with J|J|J|⟨J,YA⟩|J|J|J
      ·linarith only[M,J]
      ·linarith only[d,J]
      ·linarith only[A,B,F,G,E,O,un,f,C,D,o,K,j,J]
      ·linarith only[A,B,F,G,E,O,un,f,C,D,o,K,j,YA]
      ·linarith only[A,B,F,G,E,O,un,f,C,D,o,K,j,J]
      ·linarith only[A,B,F,G,E,O,un,f,C,D,o,K,j,J]
      ·linarith only[A,B,F,G,E,O,un,f,C,D,o,K,j,J]
    ·rcases h.zero67 with K|K|K|⟨K,j⟩|K|K|K
     ·linarith only[M,K]
     ·linarith only[d,K]
     ·linarith only[A,B,F,P,R,I,E,m,S,C,D,M,o,K]
     ·linarith only[A,B,P,I,E,un,m,f,S,C,D,o,K,j]
     ·rcases h.vCases with J|⟨J,YA,YM,YL,YN,YP⟩
      ·linarith only[A,B,F,R,I,E,m,S,C,D,M,YF,K,J]
      ·linarith only[A,B,F,G,E,O,un,f,C,D,YF,o,J,YA]
     ·linarith only[A,B,P,R,I,E,m,f,S,C,D,M,o,K]
     ·linarith only[A,B,P,R,I,E,m,f,S,C,D,M,o,K]
    ·rcases h.zero67 with K|K|K|⟨K,j⟩|K|K|K
     ·linarith only[M,K]
     ·linarith only[d,K]
     ·rcases h.ucM with J|J|J|J|⟨J,YA⟩|J|J|J
      ·linarith only[M,J]
      ·linarith only[d,J]
      ·linarith only[A,B,F,G,P,I,E,m,S,C,D,M,K,J]
      ·linarith only[A,B,F,P,R,I,E,Q,m,S,C,D,M,J]
      ·linarith only[A,B,F,I,E,Q,m,l,f,S,C,D,M,YA]
      ·linarith only[A,B,F,I,E,m,l,f,S,C,D,M,o,J]
      ·rcases h.vCases with W|⟨W,YI,YU,YT,YS,YR⟩
       ·linarith only[A,B,R,I,E,Q,re,m,S,C,D,M,J,W]
       ·linarith only[A,B,F,G,E,O,un,f,C,D,o,K,W,YI]
      ·linarith only[A,B,F,I,E,Q,m,l,f,S,C,D,M,J]
     ·rcases h.vCases with J|⟨J,YA,YM,YL,YN,YP⟩
      ·rcases h.ucM with W|W|W|W|⟨W,YI⟩|W|W|W
       ·linarith only[M,W]
       ·linarith only[d,W]
       ·linarith only[A,B,I,E,re,m,ue,S,C,D,M,j,J,W]
       ·linarith only[A,B,R,E,Q,re,m,S,hz.hw,C,D,M,J,W]
       ·linarith only[A,B,I,E,Q,re,m,l,S,C,D,M,J,YI]
       ·linarith only[A,B,R,I,E,m,l,S,C,D,M,o,J,W]
       ·linarith only[A,B,I,E,Q,re,m,l,S,C,D,M,J,W]
       ·linarith only[A,B,I,E,Q,re,m,l,S,C,D,M,J,W]
      ·linarith only[A,B,F,G,E,O,un,f,C,D,o,j,J,YA]
     ·linarith only[A,B,F,R,I,E,m,f,S,C,D,M,o,K]
     ·linarith only[A,B,P,R,I,E,Q,m,f,S,C,D,M,K]
     ·linarith only[A,B,P,R,I,E,Q,m,f,S,C,D,M,K]
    ·rcases h.vCases with K|⟨K,j,YC,YE,YQ,YO⟩
     ·rcases h.zero67 with J|J|J|⟨J,YA⟩|J|J|J
      ·linarith only[M,J]
      ·linarith only[d,J]
      ·linarith only[A,B,F,P,R,I,E,Q,m,S,C,D,M,J]
      ·linarith only[A,B,I,E,Q,re,m,l,S,C,D,M,K,YA]
      ·linarith only[A,B,R,I,E,m,l,S,C,D,M,o,K,J]
      ·linarith only[A,B,I,E,Q,re,m,l,S,C,D,M,K,J]
      ·linarith only[A,B,I,E,Q,re,m,l,S,C,D,M,K,J]
     ·rcases h.zero67 with J|J|J|⟨J,YA⟩|J|J|J
      ·linarith only[M,J]
      ·linarith only[d,J]
      ·linarith only[A,B,F,G,E,O,un,f,C,D,o,K,j,J]
      ·linarith only[A,B,F,G,E,O,un,f,C,D,o,K,j,YA]
      ·linarith only[A,B,F,G,E,O,un,f,C,D,o,K,j,J]
      ·linarith only[A,B,F,G,E,O,un,f,C,D,o,K,j,J]
      ·linarith only[A,B,F,G,E,O,un,f,C,D,o,K,j,J]
  ·linarith only[A,B,F,P,R,h.pay.floor,um,rb,f,S,az,C,D,n]
  ·linarith only[A,B,F,P,R,E,h.pay.floor,um,rb,f,S,az,C,D]
  ·rcases h.ucJ with ⟨U,s⟩|⟨U,s⟩|⟨U,s,g,YB⟩|⟨U,s,g,YB⟩|⟨U,s,g,YB⟩|⟨U,s,g,YB⟩|⟨U,s,g,YB⟩
   ·rcases h.neg hz with M|⟨M,d⟩
    ·rcases h.fix with K|⟨K,j,YC⟩
     ·linarith only[U,K]
     ·rcases h.uCases with J|⟨J,YA,YM,YL,YN⟩
      ·rcases ubS h.q.hp (by decide) (15) with W|W
       ·linarith only[P,l,YG,C,W]
       ·linarith only[A,B,V,G,YK,YJ,E,N,C,n,U,j,J,W]
      ·rcases h.cash67 with W|⟨W,YI⟩
       ·linarith only[YA,W]
       ·linarith only[A,B,V,G,E,uk,C,n,U,M,j,J,YM,YI]
    ·rcases h.cash67 with K|⟨K,j⟩
     ·linarith only[U,K]
     ·linarith only[A,B,G,E,uv,av,l,YG,C,n,U,M,d,j]
   ·rcases h.neg hz with M|⟨M,d⟩
    ·rcases ubS h.q.hp (by decide) (15) with K|K
     ·linarith only[P,l,YG,C,K]
     ·rcases h.vCases with J|⟨J,YA,YM,YL,YN,YP⟩
      ·rcases ubS (show (a-a%2)%2=0 by omega) (by decide) (0) with W|W
       ·rcases step53 e (0) with YH|YH
        ·linarith only[A,B,G,h.q.hK,E,N,m,n,U,M,K,J,YH]
        ·linarith only[A,B,G,E,N,m,ay,l,C,n,U,s,K,W,YH]
       ·rcases step53 k (0) with YH|YH
        ·linarith only[A,B,G,YK,YJ,E,N,m,C,n,U,K,J,YH]
        ·linarith only[A,B,V,G,E,N,m,C,n,U,M,J,YH]
      ·linarith only[s,M,YA,YL]
    ·rcases h.vCases with K|⟨K,j,YC,YE,YQ,YO⟩
     ·rcases ubS h.q.hp (by decide) (15) with J|J
      ·linarith only[P,l,YG,C,J]
      ·linarith only[A,B,G,E,N,m,YG,C,n,U,M,K,J]
     ·rcases ubS h.q.hp (by decide) (16) with J|J
      ·linarith only[G,l,C,d,K,J]
      ·linarith only[A,B,F,G,R,E,N,O,C,n,M,YO,J]
   ·linarith only[A,B,V,G,YK,YJ,E,h.pay.floor,m,l,C,n,U,s,g]
   ·linarith only[A,B,V,G,YK,YJ,E,m,l,C,n,U,s,g,YB]
   ·linarith only[A,B,V,G,YK,YJ,E,h.pay.floor,m,l,C,n,U,s,g]
   ·linarith only[A,B,V,G,YK,YJ,E,m,l,C,n,U,s,g,YB]
   ·linarith only[A,B,V,G,YK,YJ,E,m,l,C,n,U,s,g,YB]
  ·rcases ubS h.q.hp (by decide) (15) with U|U
   ·linarith only[P,l,YG,C,U]
   ·linarith only[A,B,G,R,N,m,uv,l,kz,YG,D,n,U]
  ·linarith only[A,B,V,G,E,N,m,uv,uk,l,YG,C,D]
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
  rcases ucN cost hp with ⟨E,B⟩|⟨E,B,I⟩|⟨E,B,I⟩|⟨E,B⟩
  ·rcases hf with F|F
   ·linarith only[M,C,N,D,A,h.pay.floor,R,Q,P,f,K,J,S,B,F]
   ·linarith only[M,C,U,h.b0,h.so,N,D,A,O,P,V,W,K,J,E,B,F]
  ·rcases hf with F|F
   ·linarith only[M,C,h.b0,h.so,N,D,A,O,Q,K,J,S,E,I,F]
   ·linarith only[M,C,U,h.b0,h.so,N,D,A,O,P,V,W,K,J,B,I,F]
  ·rcases hf with F|F
   ·linarith only[C,h.b0,h.so,N,D,A,O,Q,K,J,S,E,B,I,F]
   ·linarith only[C,U,h.b0,h.so,N,D,O,R,P,K,J,her,E,B,I,F]
  ·linarith only[M,C,U,h.q.hv.2,N,h.pay.floor,R,Q,P,K,hw,gr,her,E,B]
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
  have rv:2*v≤r:=by have :=h.q.hv;have :=h.q.hr;by_cases t:v=1<;>[have :=hv t;skip]<;>omega
  obtain ⟨M,nu,lmu,xmu,nuq,rest,eqn⟩:=cost
  rcases h.step x with E|E
  ·specialize eqn E
   simp only[Mode53.spec,ubL,ubM] at eqn
   rcases eqn with ⟨K,W⟩|⟨K,W,U,j⟩|⟨K,W,U,j⟩|⟨K,W,U⟩
   ·rcases nu with J|J
    ·linarith only[I,B,D,Q,P,F,A,C,un,av,yn,l,x,hk,hL,K,W,J]
    ·linarith only[I,B,D,S,Q,P,F,A,C,n,x,hk,hL,K,W,J]
   ·rcases nu with J|J
    ·linarith only[I,B,D,Q,P,F,A,C,un,av,yn,l,x,hk,K,W,j,J]
    ·linarith only[I,B,D,S,Q,P,F,A,C,n,x,hk,K,W,j,J]
   ·rcases nu with J|J
    ·linarith only[I,B,D,Q,P,F,A,C,un,av,yn,l,x,hk,K,W,j,J]
    ·linarith only[I,B,D,S,Q,P,F,A,C,n,x,hk,K,W,j,J]
   ·rcases nu with J|J
    ·linarith only[I,B,D,Q,P,F,A,re,s,av,o,hk,rv,lmu,E,U,J]
    ·rcases uca nuq with V|⟨V,YF⟩
     ·linarith only[I,B,D,S,Q,P,F,A,C,n,hk,E,K,U,J,V]
     ·rcases h.vCases with N|⟨N,YE,YD,YC,YB,YA⟩
      ·rcases step53 k (0) with O|O
       ·rcases h.cash67 with R|⟨R,g⟩
        ·rcases step53 i (0) with d|d
         ·linarith only[I,Q,P,F,A,C,un,o,hk,E,K,U,N,O,d]
         ·linarith only[I,B,S,Q,P,F,A,re,s,hk,E,K,U,R,d]
        ·linarith only[I,B,Q,P,F,A,re,uk,o,hk,E,K,U,N,R]
       ·rcases ubS (show (a-a%2)%2=0 by omega) (by decide) (1) with R|R
        ·linarith only[I,B,D,F,A,C,o,hk,E,K,U,N,O]
        ·linarith only[I,B,D,F,A,h.limit,s,o,l,hk,E,K,U,N,O,R]
      ·rcases ubS h.q.hp (by decide) (0) with O|O
       ·linarith only[B,rv,N,O]
       ·linarith only[I,B,D,S,Q,P,F,A,C,hk,E,K,U,YA,O]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,ubL,ubM] at y
   rcases nu with K|K
   ·linarith only[B,D,Q,P,F,A,C,un,av,o,yn,l,m,hs,lmu,E,y,K]
   ·rcases uca nuq with J|⟨J,f⟩
    ·linarith only[B,D,S,Q,P,F,A,C,n,m,hk,lmu,E,y,K,J]
    ·rcases ubS h.q.hp (by decide) (0) with V|V
     ·rcases h.vCases with N|⟨N,YE,YD,YC,YB,YA⟩
      ·rcases step53 k (0) with O|O
       ·rcases h.cash67 with R|⟨R,g⟩
        ·linarith only[h.q.hs,Q,P,F,A,re,s,m,hk,E,y,J,f,N,O,R]
        ·linarith only[B,Q,P,F,A,re,uk,o,m,hk,E,y,J,f,N,R]
       ·rcases h.cash67 with R|⟨R,g⟩
        ·linarith only[B,D,F,A,re,s,m,hk,E,y,J,f,N,O,R]
        ·linarith only[B,D,F,o,yn,l,m,hk,E,y,J,f,V,N,O,R,g]
      ·linarith only[B,rv,V,N]
     ·rcases step53 k (2) with N|N
      ·linarith only[D,F,A,s,n,m,ie,hk,hs,E,y,J,f,V,N]
      ·rcases step53 k (3) with O|O
       ·linarith only[B,D,F,A,un,s,n,m,hk,E,y,J,f,V,N]
       ·linarith only[B,D,F,C,h.pay.floor,n,av,m,ie,hk,E,y,J,f,V,O]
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
  have hw:r+1≤w:=high.hw
  obtain ⟨x,la,lb⟩:=h.peak high
  obtain ⟨rest,hb2,hb3,one,se⟩:=cost
  rcases h.bucket hg with F|⟨F,l⟩|⟨F,l⟩|⟨F,l⟩
  ·specialize one F
   simp only[Main,Mode53.spec,ubL,ubM] at one
   rcases one with ⟨C,E,Q,g⟩|⟨C,E,Q⟩|⟨C,E,Q⟩|⟨C,E⟩|⟨C,E,Q,g⟩|⟨C,E,Q⟩|⟨C,E,Q,_⟩|⟨C,E⟩
   ·linarith only[K,I,h.q.ha,s,h.so,hg,hw,B,C]
   ·linarith only[K,I,h.q.ha,s,h.so,hg,hw,B,C]
   ·linarith only[D,A,K,s,M,O,J,av,yn,ya,hg,hw,B,la,C,E,Q]
   ·linarith only[D,V,A,U,s,M,O,J,un,av,yn,ya,hg,B,la,C,E]
   ·rcases h.cash67 with W|⟨W,d⟩
    ·rcases ubS h.q.hp (by decide) (51) with N|N
     ·linarith only[D,A,U,s,M,O,un,ut,av,yn,ya,hg,B,la,C,E,g]
     ·linarith only[D,A,U,s,h.so,M,O,un,ut,uv,F,C,E,g,N]
    ·linarith only[D,A,U,s,M,O,un,av,yn,ya,hg,B,la,C,E,g,W]
   ·linarith only[D,V,A,U,s,M,O,J,un,av,yn,ya,hg,B,la,C,Q]
   ·rcases h.vCases with W|⟨W,d,YH,YG,YF,YE⟩
    ·rcases h.ubv high with ⟨N,P⟩|⟨N,P,m,j⟩|⟨N,P,m,j⟩|⟨N,P,m,j,YB⟩|⟨N,P,m,j,YB⟩
     ·rcases h.cash67 with S|⟨S,f⟩
      ·linarith only[N,S]
      ·linarith only[D,A,U,M,av,yn,ya,B,x,F,C,E,Q,W,P,f]
     ·rcases ubS h.q.hp (by decide) (42) with S|S
      ·rcases step53 p (373) with n|n
       ·linarith only[A,K,I,B,F,C,P,j,S,n]
       ·linarith only[D,A,M,ut,yn,ya,hg,x,C,E,Q,W,N,m,S,n]
      ·linarith only[D,U,M,ut,B,F,C,E,Q,W,N,P,m,j,S]
     ·rcases h.ueM high with ⟨S,f⟩|S|⟨S,f,YA,o⟩|⟨S,f,YA,o⟩
      ·linarith only[N,S]
      ·rcases ubS h.q.hp (by decide) (42) with n|n
       ·linarith only[A,h.q.ha,hg,x,W,P,n]
       ·linarith only[U,B,F,W,P,m,S,n]
      ·linarith only[D,A,M,ut,B,F,C,E,Q,W,N,P,f,YA,o]
      ·rcases ubS h.q.hp (by decide) (42) with n|n
       ·linarith only[A,I,hg,x,P,f,n]
       ·linarith only[D,A,M,ut,high.w5,x,F,C,E,Q,W,N,P,o,n]
     ·linarith only[D,K,I,M,ut,ie,B,x,F,C,E,Q,N,P,j]
     ·linarith only[D,K,I,M,ut,ie,B,x,F,C,E,Q,N,P,j]
    ·rcases h.ubv high with ⟨N,P⟩|⟨N,P,m,j⟩|⟨N,P,m,j⟩|⟨N,P,m,j,YB⟩|⟨N,P,m,j,YB⟩
     ·linarith only[YF,N]
     ·linarith only[D,A,I,M,J,B,R,F,C,E,Q,W,d,YE,j]
     ·linarith only[A,U,R,W,d,m]
     ·linarith only[ie,R,W,d,P]
     ·linarith only[ie,R,W,d,P]
   ·rcases se F C with ⟨W,d⟩|W
    ·simp only at d
     rcases h.vCases with N|⟨N,P,m,j,YB,YD⟩
     ·rcases h.ubv high with ⟨S,f⟩|⟨S,f,YA,o⟩|⟨S,f,YA,o⟩|⟨S,f,YA,o,YC⟩|⟨S,f,YA,o,YC⟩
      ·linarith only[D,V,A,K,I,M,h.pay.floor,av,B,R,x,F,C,E,f]
      ·linarith only[D,V,A,K,I,M,ut,yn,ya,B,R,F,C,E,S,o]
      ·linarith only[D,V,A,M,ut,yn,ya,B,x,F,C,E,N,S,f,o]
      ·linarith only[D,V,K,I,M,ut,ie,B,x,F,C,E,S,f,o]
      ·linarith only[D,V,K,I,M,ut,ie,B,x,F,C,E,S,f,o]
     ·linarith only[D,V,A,I,M,J,h.pay.floor,B,R,F,C,E,N,P,YD]
    ·linarith only[D,V,A,K,I,M,h.pay.floor,ut,av,B,R,x,F,E,W]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,ubL,ubM] at y
   linarith only[V,A,U,s,M,O,J,un,av,B,R,x,la,F,l,y]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,ubL,ubM] at y
   linarith only[V,A,U,s,M,O,J,un,av,cm,B,R,x,la,F,y]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,ubL,ubM] at y
   linarith only[V,A,U,s,M,O,J,un,av,B,R,x,la,F,l,y]
end ProximityPrize.SubmissionBinaryLower.ube.ubf
end
namespace ProximityPrize.SubmissionBinaryLower.uga.Frame
open Lean (RArray)
open FQ RationalRows ube.ubf
set_option maxRecDepth 25000
set_option maxHeartbeats 240000000
theorem LF6044 (z:Site74) (pay:∀ (d:Line53),ub6 .a 128 d → 0≤T0 128 z d):F6044 z:=by
 have h:=pay ⟨25921629,25921629,-32346170,7054790,19146147,-26200797,2528728,0,16884205,-46245,651565,4082577,-18207565,5628187,1034397,0,938030⟩ ⟨by decide,by decide,by decide,cast76xb8k9⟩
 dsimp only [F6044,holds,coords,R6044,qval,coord]
 norm_num [Line53.total,Line53.offset] at h
 linear_combination (2:ℚ)/2*h
end ProximityPrize.SubmissionBinaryLower.uga.Frame

section
set_option maxHeartbeats 95000000
set_option maxRecDepth 7600
namespace ProximityPrize.SubmissionBinaryLower.ube.ubf
theorem jet76db271k0:JRulesB72 .d .psi 2048 ⟨17718089,16899910,-23415220,5842051,12237413,-18079324,-3230235,0,1910591,18939418,314782,2518250,-7453405,4000000002,710618,138407,181992⟩ 417089 27680:=by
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
  rcases cost with ⟨C,D,f,W⟩|⟨C,D⟩|⟨C,D⟩|⟨C,D⟩|⟨C,D⟩
  ·have V:0≤yJ:=by clear * - lev jet C h;have:=h.cz;omega
   rcases uqn (mix) C (by omega) with ⟨YC,O,YE,l⟩|⟨YC,O,YE,l,YN⟩
   ·rcases h.cash67 with R|⟨R,YM⟩
    ·rcases h.neg hz with P|⟨P,g⟩
     ·rcases h.vCases with j|⟨j,YG,YL,YK,YJ,YI⟩
      ·rcases h.ucJ with ⟨U,x⟩|⟨U,x⟩|⟨U,x,YB,YF⟩|⟨U,x,YB,YF⟩|⟨U,x,YB,YF⟩|⟨U,x,YB,YF⟩|⟨U,x,YB,YF⟩
       ·linarith only[lev,A,R,U]
       ·linarith only[lev,A,B,YA,K,G,M,re,un,ut,ue,Q,C,D,f,W,l,V,j]
       ·linarith only[lev,A,B,N,E,K,G,M,ut,ez,Q,C,D,f,W,l,V,R,x,YB]
       ·linarith only[lev,A,B,s,N,K,G,M,ut,Q,C,D,f,W,l,V,R,j,x,YB]
       ·linarith only[lev,A,B,s,N,K,G,M,ut,Q,C,D,f,W,l,V,R,j,x,YB]
       ·linarith only[lev,A,B,s,E,K,G,ut,ez,Q,C,D,f,W,l,V,R,x,YB,YF]
       ·linarith only[lev,A,B,E,K,h.so,G,ut,ez,Q,C,D,f,W,l,V,R,x,YB,YF]
      ·linarith only[lev,A,B,N,K,G,M,S,un,ez,m,Q,kz,D,f,W,l,V,j]
     ·linarith only[lev,A,B,J,N,E,K,G,M,un,ut,m,C,D,f,W,l,V,P]
    ·rcases ubS h.modT (by omega) (0) with P|P
     ·linarith only[lev,A,B,s,N,K,G,M,uv,uk,m,C,D,f,W,l,V,R,P]
     ·linarith only[lev,A,B,N,K,G,M,un,ue,m,Q,kz,C,D,f,W,l,V,P]
   ·linarith only[lev,A,B,N,K,M,S,un,ue,m,Q,kz,C,D,f,W,l,YN,lev,V]
  ·have V:-(2*H)≤yJ:=by clear * - lev jet C h;have:=h.cz;omega
   rcases uhz (mix) C (by omega) with ⟨YC,O⟩|⟨YC,O,YE⟩
   ·rcases h.noGPay with R|⟨R,YM⟩|R
    ·linarith only[lev,A,J,E,o,h.b0,h.so,az,hz.hw,C,lev,R]
    ·rcases h.cash67 with P|⟨P,g⟩
     ·linarith only[lev,A,R,P]
     ·linarith only[lev,A,B,F,I,J,N,E,K,G,av,ur,yn,ya,Q,C,D,O,lev,V,R,g]
    ·rcases h.ucJ with ⟨P,g⟩|⟨P,g⟩|⟨P,g,YD,d⟩|⟨P,g,YD,d⟩|⟨P,g,YD,d⟩|⟨P,g,YD,d⟩|⟨P,g,YD,d⟩
     ·linarith only[lev,A,B,F,I,J,E,YA,K,G,av,ez,m,Q,C,D,O,lev,V,R,g]
     ·linarith only[lev,A,B,F,I,N,K,G,n,un,ut,uv,ez,m,C,D,O,lev,V,R,g]
     ·rcases h.vCases with j|⟨j,YG,YL,YK,YJ,YI⟩
      ·linarith only[lev,A,B,F,I,J,E,o,YA,K,G,n,ut,Q,C,D,O,lev,V,P,d]
      ·linarith only[lev,A,B,F,I,J,N,K,G,S,un,m,C,D,O,lev,V,YD,d,j,YG]
     ·linarith only[lev,A,B,F,I,s,E,K,G,n,un,ut,ez,m,Q,C,D,O,lev,V,d]
     ·linarith only[lev,A,B,F,I,E,o,YA,K,G,ut,ez,Q,C,D,O,lev,V,P,YD,d]
     ·rcases h.vCases with j|⟨j,YG,YL,YK,YJ,YI⟩
      ·rcases h.zero67 with U|U|U|⟨U,x⟩|U|U|U
       ·linarith only[lev,A,P,U]
       ·linarith only[lev,A,g,U]
       ·linarith only[lev,A,B,F,I,J,E,K,G,n,re,ut,ez,Q,C,D,O,lev,V,P,U]
       ·linarith only[lev,A,B,F,I,E,o,YA,K,G,n,ut,ez,Q,C,D,O,lev,V,P,x]
       ·linarith only[lev,A,B,F,I,J,E,o,YA,K,G,ut,Q,C,D,O,lev,V,P,d,U]
       ·linarith only[lev,A,B,F,I,E,o,YA,K,G,n,ut,ez,Q,C,D,O,lev,V,P,U]
       ·linarith only[lev,A,B,F,I,J,E,o,YA,K,G,n,ut,Q,C,D,O,lev,V,P,U]
      ·linarith only[lev,A,B,F,I,J,N,K,G,S,un,m,C,D,O,lev,V,R,d,j,YG]
     ·rcases h.vCases with j|⟨j,YG,YL,YK,YJ,YI⟩
      ·linarith only[lev,A,B,F,I,K,G,n,re,un,ut,ue,ez,Q,C,D,O,lev,V,d,j]
      ·linarith only[lev,A,B,F,I,J,N,K,G,S,un,m,C,D,O,lev,V,YD,d,j,YG]
   ·linarith only[lev,A,B,F,I,J,K,h.pay.floor,um,rb,ez,m,Q,az,hz.hw,C,D,O,YE,lev,V]
  ·have V:-(2*H)≤yJ:=by clear * - lev jet C h;have:=h.cz;omega
   obtain ⟨YC,O⟩:=ugc (mix) C (by omega)
   linarith only[lev,A,B,F,I,J,E,K,G,h.pay.floor,um,rb,ez,m,Q,az,C,D,O,lev,V]
  ·have V:-(2*H)≤yJ:=by clear * - lev jet C h;have:=h.cz;omega
   obtain ⟨YC,O⟩:=ugT (mix) C (by omega)
   linarith only[lev,A,B,F,I,J,E,K,G,h.pay.floor,um,rb,ez,m,Q,az,C,D,O,lev,V]
  ·have V:-(2*H)≤yJ:=by clear * - lev jet C h;have:=h.cz;omega
   rcases uqo (mix) C (by omega) with ⟨YC,O,YE⟩|⟨YC,O,YE⟩|⟨YC,O⟩
   ·rcases ubS h.q.hp (by omega) (255) with R|R
    ·linarith only[lev,A,E,ez,YH,C,lev,R]
    ·linarith only[lev,A,B,F,s,N,K,G,M,ut,uk,ez,kz,YH,C,D,O,YE,V,R]
   ·linarith only[lev,A,B,F,I,N,h.so,M,S,ut,uk,ez,kz,YH,C,D,O,YE,lev,V]
   ·linarith only[lev,A,B,F,I,s,N,K,G,M,ut,uk,ez,kz,YH,D,YC,O,lev,V]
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
  have U:-(2*H)≤yJ:=by norm_num[urn,dSpec] at jet;exact jet
  rcases cost with ⟨C,D⟩|⟨C,D⟩|⟨C,D,R⟩|⟨C,D,R⟩|⟨C,D⟩
  ·rcases ulh (ucN mix hp) C (by omega) with ⟨N,J⟩|⟨N,J,P⟩
   ·rcases hf with K|K
    ·linarith only[lev,A,S,I,F,O,M,h.bi,Q,E,B,h.pay.floor,un,f,uk,W,V,D,J,lev,U,K]
    ·linarith only[lev,A,S,I,F,l,O,g,d,x,Q,E,B,f,n,o,W,C,D,J,lev,U,K]
   ·rcases hf with K|K
    ·linarith only[lev,A,S,I,F,M,d,x,Q,E,B,s,j,W,V,D,N,P,lev,U,K]
    ·linarith only[lev,A,S,I,F,l,O,g,d,x,Q,E,B,f,n,o,W,C,D,P,lev,U,K]
  ·obtain ⟨N,J,P⟩:=uet (ucN mix hp) C (by omega)
   rcases hf with K|K
   ·linarith only[lev,A,S,I,F,M,d,x,Q,E,B,s,j,W,V,C,D,P,lev,U,K]
   ·linarith only[lev,A,S,I,F,l,O,g,d,x,Q,E,B,f,n,o,W,C,D,P,lev,U,K]
  ·rcases umh (ucN mix hp) C (by omega) with ⟨N,J,P⟩|⟨N,J⟩
   ·linarith only[lev,A,F,d,h.bi,x,Q,E,s,j,m,V,ef,gr,her,C,R,J,P,lev,U]
   ·linarith only[lev,A,I,F,O,M,h.bi,Q,B,h.pay.floor,j,f,m,V,hw,gr,her,R,N,J,lev,U]
  ·obtain ⟨N,J⟩:=uqh (ucN mix hp) C (by omega)
   linarith only[lev,A,I,F,O,M,h.bi,Q,B,h.pay.floor,j,f,m,V,hw,gr,her,C,R,J,lev,U]
  ·obtain ⟨N,J⟩:=uqi (ucN mix hp) C (by omega)
   linarith only[lev,A,I,F,O,M,h.bi,Q,B,h.pay.floor,j,f,m,V,hw,gr,her,C,D,J,lev,U]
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
  have rv:2*v≤r:=by have :=h.q.hv;have :=h.q.hr;by_cases t:v=1<;>[have :=hv t;skip]<;>omega
  obtain ⟨M,nu,lmu,xmu,nuq,rest,eqn⟩:=cost
  obtain ⟨R,nu2,lmu2,xmu2,nuq2,rest2,eqn2⟩:=mix
  obtain ⟨U67,nu,lmu,xmu,nuq,um67,ur67⟩:=uq7 nu lmu xmu nuq nu2 lmu2 xmu2 nuq2
  obtain ⟨D,nu3,lmu3,xmu3,nuq3,rest3,eqn3⟩:=jet
  rcases h.step U with I|I
  ·specialize eqn I
   simp only[Mode53.spec,ubL,ubM] at eqn
   specialize eqn2 I
   simp only[ubq,psiSpec] at eqn2
   specialize eqn3 I
   simp only[urn,dSpec] at eqn3
   obtain ⟨U75,nu,lmu,xmu,nuq,lo,ud⟩:=uq7 nu lmu xmu nuq nu3 lmu3 xmu3 nuq3
   rcases align75d1 eqn (lo.trans um67) eqn2 (lo.trans ur67) eqn3 ud (by omega) with ⟨⟨wx0,wx1⟩,⟨wx2,wx3⟩,N⟩|⟨⟨wx0,wx1,wx2,wx3⟩,⟨wx4,wx5,wx6,wx7⟩,N⟩|⟨⟨wx0,wx1,wx2,wx3⟩,⟨wx4,wx5,wx6,wx7⟩,N⟩|⟨⟨wx0,wx1,wx2⟩,⟨wx3,wx4,wx5⟩,N⟩
   ·rcases nu with E|E
    ·linarith only[lev,A,K,F,J,S,Q,P,O,C,B,m,W,f,U,hs,hX,lmu,wx0,wx1,wx3,lev,N,E]
    ·linarith only[lev,A,K,d,Q,P,O,C,B,j,o,U,n,hs,hL,xmu,wx0,wx1,wx3,lev,N,E]
   ·rcases nu with E|E
    ·linarith only[lev,A,K,F,J,S,Q,P,O,C,B,m,W,f,U,hs,wx0,wx1,wx2,wx3,wx7,lev,N,E]
    ·linarith only[lev,A,K,d,Q,P,O,C,B,j,o,U,n,hk,wx0,wx1,wx2,wx3,wx7,lev,N,E]
   ·rcases nu with E|E
    ·linarith only[lev,A,K,F,J,S,Q,P,O,C,B,m,W,f,U,hs,lmu,wx0,wx2,wx3,wx7,lev,N,E]
    ·linarith only[lev,A,d,Q,P,O,C,B,j,o,s,U,n,hs,lmu,wx0,wx2,wx3,wx7,lev,N,E]
   ·rcases nu with E|E
    ·linarith only[lev,A,K,F,J,h.q.hs,Q,P,O,C,B,m,W,f,hs,rv,lmu,xmu,I,wx2,wx5,lev,N,E]
    ·linarith only[lev,A,K,F,J,h.bi,O,C,B,j,g,x,hs,rv,I,wx0,wx1,wx2,wx5,lev,N]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,ubL,ubM] at y
   have y2:=rest2 (by omega)
   simp only[ubq,psiSpec] at y2
   have y71:(-3*H)+3*U67≤yT:=by linarith only[lev,y,um67]
   have w71:(-2*H)+2*U67≤yW:=by linarith only[lev,y2,ur67]
   have N:=rest3 (by omega)
   norm_num[urn,dSpec] at N
   rcases nu with V|V
   ·linarith only[lev,A,F,J,S,Q,P,O,C,B,m,W,f,s,hs,hL,hX,lmu,I,y71,w71,lev,N,V]
   ·linarith only[lev,A,F,J,Q,P,O,C,j,x,s,n,hs,rv,lmu,xmu,I,y71,w71,lev,N,V]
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
  have hw:r+1≤w:=high.hw
  obtain ⟨lm,la,lb⟩:=h.peak high
  obtain ⟨rest,hb2,hb3,one,se⟩:=cost
  rcases h.bucket hg with K|⟨K,YF⟩|⟨K,YF⟩|⟨K,YF⟩
  ·specialize one K
   simp only[Main,Mode53.spec,ubL,ubM] at one
   have extra:=mainY K
   simp only[Main,ubq,psiSpec] at extra
   specialize jm K
   simp only[Main,urn,dSpec] at jm
   rcases one with ⟨C,M,S,YH⟩|⟨C,M,S⟩|⟨C,M,S⟩|⟨C,M⟩|⟨C,M,S,YH⟩|⟨C,M,S⟩|⟨C,M,S,_⟩|⟨C,M⟩
   ·have m:(2*H)≤yJ:=by clear * - lev jm C;omega
    obtain ⟨YD,x,o,YJ⟩:=compatibleMain67x0 (extra) C (by omega)
    linarith only[lev,A,E,h.q.hv.2,h.q.ha,g,YA,hg,hw,B,C,lev]
   ·have m:0≤yJ:=by clear * - lev jm C;omega
    obtain ⟨YD,x,o⟩:=compatibleMain67x1 (extra) C (by omega)
    linarith only[lev,A,E,h.q.hv.2,h.q.ha,g,YA,hg,hw,B,C,lev]
   ·have m:-(2*H)≤yJ:=by clear * - lev jm C;omega
    obtain ⟨YD,x,o⟩:=uqj (extra) C (by omega)
    linarith only[lev,A,F,J,E,g,YA,P,N,D,av,yn,ya,hg,ie,hw,B,C,M,S,o,lev,m]
   ·have m:(4*H)≤yJ:=by clear * - lev jm C;omega
    have ineq:=ex rfl rfl K C
    obtain ⟨YD,x⟩:=uqk (extra) C (by omega)
    rcases ubS h.q.hp (by omega) (922) with W|W
    ·rcases h.cash67 with O|⟨O,f⟩
     ·linarith only[lev,A,F,Q,J,I,R,g,YA,P,N,un,ut,av,yn,ya,hg,B,C,M,lev,m,ineq]
     ·linarith only[lev,A,F,Q,J,I,R,E,g,YA,P,N,av,yn,ya,hg,B,C,M,lev,m,ineq,O]
    ·rcases ubS h.q.hp (by omega) (27340) with O|O
     ·linarith only[lev,A,F,Q,J,I,R,E,g,YA,P,N,D,av,yn,ya,hg,B,C,M,m,ineq,W]
     ·linarith only[lev,A,F,Q,J,I,R,E,g,YA,P,N,D,av,yn,ya,hg,B,C,M,m,ineq,O]
   ·have m:(2*H)≤yJ:=by clear * - lev jm C;omega
    obtain ⟨YD,x,o,YJ⟩:=uql (extra) C (by omega)
    rcases ubS h.q.hp (by omega) (819) with W|W
    ·linarith only[lev,A,F,E,g,YA,P,N,D,av,yn,ya,hg,B,la,C,M,S,YH,YJ,lev,m,W]
    ·linarith only[lev,A,F,I,E,g,P,N,D,ut,av,hg,ie,B,la,C,M,S,YH,YJ,m,W]
   ·have m:0≤yJ:=by clear * - lev jm C;omega
    obtain ⟨YD,x,o⟩:=uqm (extra) C (by omega)
    rcases ubS h.q.hp (by omega) (716) with W|W
    ·linarith only[lev,A,F,Q,E,g,YA,P,N,D,av,yn,ya,hg,B,la,C,M,S,o,lev,m,W]
    ·linarith only[lev,A,F,Q,I,R,E,g,YA,P,N,D,av,yn,ya,hg,B,C,M,S,o,m,W]
   ·have m:-(2*H)≤yJ:=by clear * - lev jm C;omega
    obtain ⟨YD,x,o,_⟩:=uiO (extra) C (by omega)
    rcases h.vCases with W|⟨W,l,YQ,YP,YO,YN⟩
    ·rcases h.ubv high with ⟨O,f⟩|⟨O,f,YC,d⟩|⟨O,f,YC,d⟩|⟨O,f,YC,d,YG⟩|⟨O,f,YC,d,YG⟩
     ·rcases h.cash67 with V|⟨V,j⟩
      ·linarith only[lev,A,O,V]
      ·linarith only[lev,A,F,J,I,R,s,P,av,yn,ya,B,lm,K,C,M,S,o,lev,m,W,O,j]
     ·linarith only[lev,A,F,J,I,s,P,ut,yn,ya,ie,B,lm,K,C,M,S,o,lev,m,W,O,d]
     ·rcases h.ueM high with ⟨V,j⟩|V|⟨V,j,YB,n⟩|⟨V,j,YB,n⟩
      ·linarith only[lev,A,O,V]
      ·linarith only[lev,A,F,J,YE,h.q.ha,s,P,ut,B,lm,K,C,M,S,o,lev,m,W,O,f,d]
      ·linarith only[lev,A,F,J,R,s,P,ut,B,K,C,M,S,o,lev,m,W,O,f,j,YB,n]
      ·linarith only[lev,A,F,J,YE,s,P,ut,B,lm,K,C,M,S,o,lev,m,W,O,f,j,n]
     ·linarith only[lev,A,F,J,I,E,s,P,ut,ie,B,lm,K,C,M,S,o,lev,m,O,f,d]
     ·linarith only[lev,A,F,J,I,E,s,P,ut,ie,B,lm,K,C,M,S,o,lev,m,O,f,d]
    ·rcases h.ubv high with ⟨O,f⟩|⟨O,f,YC,d⟩|⟨O,f,YC,d⟩|⟨O,f,YC,d,YG⟩|⟨O,f,YC,d,YG⟩
     ·linarith only[lev,A,YO,O]
     ·linarith only[lev,A,F,J,R,s,P,D,ie,B,U,K,C,M,S,o,lev,m,W,l,YN,d]
     ·linarith only[lev,A,YE,R,U,W,l,YC]
     ·linarith only[lev,A,ie,U,W,l,f]
     ·linarith only[lev,A,ie,U,W,l,f]
   ·have m:-(2*H)≤yJ:=by clear * - lev jm C;omega
    obtain ⟨YD,x⟩:=ued (extra) C (by omega)
    rcases se K C with ⟨W,l⟩|W
    ·simp only at l
     rcases h.vCases with O|⟨O,f,YC,d,YG,YM⟩
     ·rcases h.ubv high with ⟨V,j⟩|⟨V,j,YB,n⟩|⟨V,j,YB,n⟩|⟨V,j,YB,n,YI⟩|⟨V,j,YB,n,YI⟩
      ·rcases h.cash67 with YK|⟨YK,YL⟩
       ·linarith only[lev,A,V,YK]
       ·linarith only[lev,A,F,Q,J,I,R,s,P,av,yn,ya,B,lm,K,C,x,l,lev,m,O,V,YL]
      ·linarith only[lev,A,F,Q,J,I,s,P,ut,yn,ya,ie,B,lm,K,C,x,l,lev,m,O,V,n]
      ·linarith only[lev,A,F,Q,J,YE,s,P,ut,yn,ya,B,lm,K,C,x,l,lev,m,O,V,j,n]
      ·linarith only[lev,A,F,Q,J,I,E,s,P,ut,ie,B,lm,K,C,x,l,lev,m,V,j,n]
      ·linarith only[lev,A,F,Q,J,I,E,s,P,ut,ie,B,lm,K,C,x,l,lev,m,V,j,n]
     ·rcases h.ubv high with ⟨V,j⟩|⟨V,j,YB,n⟩|⟨V,j,YB,n⟩|⟨V,j,YB,n,YI⟩|⟨V,j,YB,n,YI⟩
      ·linarith only[lev,A,YG,V]
      ·linarith only[lev,A,F,Q,J,R,s,P,D,ie,B,U,K,C,x,l,lev,m,O,f,YM,n]
      ·linarith only[lev,A,YE,R,U,O,f,YB]
      ·linarith only[lev,A,ie,U,O,f,j]
      ·linarith only[lev,A,ie,U,O,f,j]
    ·linarith only[lev,A,F,Q,J,E,h.q.hv.2,s,P,h.pay.floor,ut,av,ie,B,U,lm,K,M,x,W,lev,m]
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
end ProximityPrize.SubmissionBinaryLower.ube.ubf
end
namespace ProximityPrize.SubmissionBinaryLower.uga.Frame
open Lean (RArray)
open FQ RationalRows ube.ubf
set_option maxRecDepth 25000
set_option maxHeartbeats 240000000
theorem LF6057 (z:Site74) (J:ℚ) (b:J+4096≤(2*(z.x18-z.x19)+(z.x15-2*z.x19))) (pay:∀ (d:Line53) (C E:ℤ),ule .d .psi 2048 d C E → 0≤d.total 2048 z.db (2*z.dt+z.du) (z.back+z.boost) z.dt z.x14 ((z.x18-z.x19)/2) z.x10 (z.x17+z.x15-z.x19) (z.x15-2*z.x19) (z.x4+z.x5) z.x5 z.x6 (z.x8-z.x27) z.joint z.cr z.xr z.sr+C*z.mix+E*J):F6057 z:=by
 have h:=pay ⟨17718089,16899910,-23415220,5842051,12237413,-18079324,-3230235,0,1910591,18939418,314782,2518250,-7453405,4000000002,710618,138407,181992⟩ (417089) (27680) ⟨by decide,by decide,by decide,jet76db271k0⟩
 dsimp only [F6057,holds,coords,R6057,qval,coord]
 norm_num [Line53.total,Line53.offset] at h
 linear_combination (4:ℚ)/2*h + (110720:ℚ)/2*b
end ProximityPrize.SubmissionBinaryLower.uga.Frame

section
set_option maxHeartbeats 95000000
set_option maxRecDepth 7600
namespace ProximityPrize.SubmissionBinaryLower.ube.ubf
theorem cast76xt1050k0:MixRules62 .psi 256 ⟨196070530,119339787,-149565214,37275829,137162663,-5271184,-66991329,-24913938,6802473,77870460,0,67029383,-28765356,17547082,4686080,0,1124275⟩ 0:=by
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
  rcases cost with ⟨B,C,x,Q⟩|⟨B,C⟩|⟨B,C⟩|⟨B,C⟩|⟨B,C⟩
  ·rcases uqn (mix) B (by decide) with ⟨M,J,W,n⟩|⟨M,J,W,n,YB⟩
   ·rcases ubS h.q.hp (by decide) (3) with P|P
    ·rcases ubS (show (a-a%2)%2=0 by omega) (by decide) (0) with j|j
     ·linarith only[G,D,O,h.q.hs,K,f,S,A,g,N,V,C,Q,j]
     ·linarith only[G,D,K,f,S,A,E,U,R,m,N,B,C,Q,j]
    ·linarith only[G,D,h.q.hi,K,f,S,A,E,U,d,R,B,C,Q,P]
   ·linarith only[G,D,O,K,f,A,E,U,o,R,N,B,C,Q,n]
  ·rcases uhz (mix) B (by decide) with ⟨M,J⟩|⟨M,J,W⟩
   ·rcases h.noGPay with P|⟨P,YA⟩|P
    ·linarith only[D,h.q.hv.1,F,h.b0,f,l,hz.hw,B,P]
    ·linarith only[G,I,D,F,O,K,S,E,R,m,N,hz.hw,B,C,P]
    ·linarith only[G,I,D,F,O,K,S,A,E,U,R,N,hz.hw,B,C]
   ·linarith only[G,I,D,F,O,K,A,E,U,R,N,hz.hw,B,C,J]
  ·obtain ⟨M,J⟩:=ugc (mix) B (by decide)
   linarith only[G,I,D,F,O,K,S,A,E,U,R,N,hz.hw,B,C]
  ·obtain ⟨M,J⟩:=ugT (mix) B (by decide)
   linarith only[G,I,D,F,O,K,S,A,E,U,R,N,hz.hw,B,C]
  ·rcases uqo (mix) B (by decide) with ⟨M,J,W⟩|⟨M,J,W⟩|⟨M,J⟩
   ·linarith only[G,I,F,K,f,S,A,E,U,o,R,s,V,B,C]
   ·linarith only[G,I,F,K,f,A,E,U,o,R,s,V,B,C,J]
   ·linarith only[G,I,F,K,f,S,A,E,U,o,R,s,V,C,M]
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
  rcases cost with ⟨B,C⟩|⟨B,C⟩|⟨B,C,J⟩|⟨B,C,J⟩|⟨B,C⟩
  ·rcases ulh (ucN mix hp) B (by decide) with ⟨E,I⟩|⟨E,I,V⟩
   ·linarith only[K,M,F,S,h.so,R,A,D,O,N,Q,U,P,gr,B,C]
   ·linarith only[K,M,F,S,h.so,R,A,D,O,N,Q,U,P,gr,B,C]
  ·obtain ⟨E,I,V⟩:=uet (ucN mix hp) B (by decide)
   linarith only[K,M,F,S,h.so,R,A,D,O,N,Q,U,P,gr,B,C]
  ·rcases umh (ucN mix hp) B (by decide) with ⟨E,I,V⟩|⟨E,I⟩
   ·linarith only[M,F,S,R,A,D,O,N,Q,U,P,ef,gr,J,E,I]
   ·linarith only[K,W,F,S,R,A,D,O,N,Q,P,hw,ef,gr,J,E]
  ·obtain ⟨E,I⟩:=uqh (ucN mix hp) B (by decide)
   linarith only[K,W,F,S,R,A,D,O,N,Q,P,hw,ef,gr,B,J]
  ·obtain ⟨E,I⟩:=uqi (ucN mix hp) B (by decide)
   linarith only[K,W,F,S,R,A,D,O,N,Q,P,hw,ef,gr,B,C]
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
  have rv:2*v≤r:=by have :=h.q.hv;have :=W;by_cases t:v=1<;>[have :=hv t;skip]<;>omega
  obtain ⟨M,nu,lmu,xmu,nuq,rest,eqn⟩:=cost
  obtain ⟨R,nu2,lmu2,xmu2,nuq2,rest2,eqn2⟩:=mix
  obtain ⟨U67,nu,lmu,xmu,nuq,um67,ur67⟩:=uq7 nu lmu xmu nuq nu2 lmu2 xmu2 nuq2
  rcases h.step P with E|E
  ·specialize eqn E
   simp only[Mode53.spec,ubL,ubM] at eqn
   specialize eqn2 E
   simp only[ubq,psiSpec] at eqn2
   rcases uz3 eqn eqn2 um67 ur67 (by decide) with ⟨⟨wx0,wx1⟩,⟨wx2,wx3⟩⟩|⟨⟨wx0,wx1,wx2,wx3⟩,⟨wx4,wx5,wx6,wx7⟩⟩|⟨⟨wx0,wx1,wx2,wx3⟩,⟨wx4,wx5,wx6,wx7⟩⟩|⟨⟨wx0,wx1,wx2⟩,⟨wx3,wx4,wx5⟩⟩
   ·rcases nu with C|C
    ·linarith only[F,B,D,f,J,S,I,A,V,N,P,O,hs,hL,wx0,wx1,C]
    ·linarith only[F,B,D,J,S,I,A,K,U,N,P,O,hs,hL,wx0,wx1,C]
   ·rcases nu with C|C
    ·linarith only[F,B,D,f,J,S,I,A,V,N,P,O,hs,wx0,wx1,wx3,C]
    ·linarith only[F,B,D,J,S,I,A,K,U,N,P,O,hs,wx0,wx1,wx3,C]
   ·rcases nu with C|C
    ·linarith only[F,B,D,f,J,S,I,A,V,N,P,O,hs,wx0,wx1,wx3,C]
    ·linarith only[F,B,D,J,S,I,A,K,U,N,P,O,hs,wx0,wx1,wx3,C]
   ·linarith only[F,B,W,J,I,A,K,j,m,N,O,hs,rv,E,wx0,wx2]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,ubL,ubM] at y
   have y2:=rest2 (by omega)
   simp only[ubq,psiSpec] at y2
   have y71:-768+3*U67≤yT:=by linarith only[y,um67]
   have w71:-512+2*U67≤yW:=by linarith only[y2,ur67]
   rcases nu with Q|Q
   ·linarith only[B,h.q.hi,W,f,h.q.hs,J,S,I,A,o,N,n,hk,lmu,E,y71,Q]
   ·linarith only[B,W,J,I,A,K,j,m,N,n,O,hs,rv,lmu,E,y71,Q]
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
  have hw:r+1≤w:=high.hw
  obtain ⟨g,la,lb⟩:=h.peak high
  obtain ⟨rest,hb2,hb3,one,se⟩:=cost
  rcases h.bucket x with K|⟨K,o⟩|⟨K,o⟩|⟨K,o⟩
  ·specialize one K
   simp only[Main,Mode53.spec,ubL,ubM] at one
   have extra:=mainY K
   simp only[Main,ubq,psiSpec] at extra
   rcases one with ⟨A,I,J,YB⟩|⟨A,I,J⟩|⟨A,I,J⟩|⟨A,I⟩|⟨A,I,J,YB⟩|⟨A,I,J⟩|⟨A,I,J,_⟩|⟨A,I⟩
   ·obtain ⟨n,m,d,YH⟩:=compatibleMain67x0 (extra) A (by decide)
    linarith only[F,h.q.hv.2,V,h.b0,U,x,hw,B,A]
   ·obtain ⟨n,m,d⟩:=compatibleMain67x1 (extra) A (by decide)
    linarith only[F,h.q.hv.2,V,h.b0,U,x,hw,B,A]
   ·obtain ⟨n,m,d⟩:=uqj (extra) A (by decide)
    linarith only[E,F,V,h.b0,U,M,C,l,W,x,j,hw,B,A,I,J]
   ·obtain ⟨n,m⟩:=uqk (extra) A (by decide)
    rcases ubS h.q.hp (by decide) (115) with O|O
    ·linarith only[E,N,F,V,U,M,C,l,W,x,j,B,la,A,I,O]
    ·linarith only[E,N,D,R,F,P,U,M,C,s,W,x,B,A,I,O]
   ·obtain ⟨n,m,d,YH⟩:=uql (extra) A (by decide)
    linarith only[E,D,F,V,h.b0,P,U,M,C,l,W,x,B,A,I,YB]
   ·obtain ⟨n,m,d⟩:=uqm (extra) A (by decide)
    rcases ubS h.q.hp (by decide) (89) with O|O
    ·linarith only[E,N,F,V,U,M,C,l,W,x,j,B,la,A,J,O]
    ·rcases h.ueM high with ⟨f,YC⟩|f|⟨f,YC,YE,YF⟩|⟨f,YC,YE,YF⟩
     ·linarith only[E,N,D,R,F,P,U,M,l,W,x,B,A,J,O,f]
     ·linarith only[E,N,D,h.b0,P,M,C,s,W,j,B,K,A,J,O,f]
     ·linarith only[E,N,D,F,h.b0,P,U,M,un,s,W,x,B,A,J,YC]
     ·linarith only[E,N,h.q.he.2,F,h.b0,P,U,M,un,s,W,x,B,A,J,YE]
   ·obtain ⟨n,m,d,_⟩:=uiO (extra) A (by decide)
    rcases h.ubv high with ⟨O,S⟩|⟨O,S,YA,YD⟩|⟨O,S,YA,YD⟩|⟨O,S,YA,YD,YG⟩|⟨O,S,YA,YD,YG⟩
    ·linarith only[E,D,R,P,M,l,W,j,B,Q,g,K,A,I,J,O]
    ·rcases ubS h.q.hp (by decide) (85) with f|f
     ·linarith only[E,F,P,M,un,s,W,j,Q,g,K,A,I,J,S,f]
     ·linarith only[E,R,P,M,un,s,W,j,B,K,A,I,J,S,YA,f]
    ·linarith only[E,R,P,M,un,s,W,j,Q,high.w5,g,K,A,I,J,S]
    ·linarith only[E,D,R,P,M,un,s,W,j,B,g,K,A,I,J,S]
    ·linarith only[E,D,R,P,M,un,s,W,j,B,g,K,A,I,J,S]
   ·obtain ⟨n,m⟩:=ued (extra) A (by decide)
    rcases se K A with ⟨O,S⟩|O
    ·simp only at S
     linarith only[E,N,D,R,P,M,C,s,W,j,B,Q,g,K,A,S]
    ·linarith only[E,N,D,R,P,M,C,s,W,j,B,Q,g,K,I,O]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,ubL,ubM] at y
   have y2:=restY (by omega)
   simp only[ubq,psiSpec] at y2
   linarith only[N,D,V,P,U,M,C,l,W,j,B,Q,g,K,o,y]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,ubL,ubM] at y
   have y2:=restY (by omega)
   simp only[ubq,psiSpec] at y2
   linarith only[N,D,V,P,U,M,C,l,W,cm,j,B,Q,g,K,y]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,ubL,ubM] at y
   have y2:=restY (by omega)
   simp only[ubq,psiSpec] at y2
   linarith only[N,D,P,U,M,C,un,l,W,cm,j,B,Q,g,o,y]
end ProximityPrize.SubmissionBinaryLower.ube.ubf
end
namespace ProximityPrize.SubmissionBinaryLower.uga.Frame
open Lean (RArray)
open FQ RationalRows ube.ubf
set_option maxRecDepth 25000
set_option maxHeartbeats 240000000
theorem LF6079 (z:Site74) (pay:∀ (d:Line53) (C:ℤ),udV .psi 256 d C → 0≤T0 256 z d+C*z.mix):F6079 z:=by
 have h:=pay ⟨196070530,119339787,-149565214,37275829,137162663,-5271184,-66991329,-24913938,6802473,77870460,0,67029383,-28765356,17547082,4686080,0,1124275⟩ (0) ⟨by decide,by decide,by decide,cast76xt1050k0⟩
 dsimp only [F6079,holds,coords,R6079,qval,coord]
 norm_num [Line53.total,Line53.offset] at h
 linear_combination (2:ℚ)/1*h
end ProximityPrize.SubmissionBinaryLower.uga.Frame

section
set_option maxHeartbeats 95000000
set_option maxRecDepth 7600
namespace ProximityPrize.SubmissionBinaryLower.ube.ubf
theorem cast76xa999k0:MixRules62 .aux 2048 ⟨31500640,6250500,-99999980,25461358,24538757,-49999975,-6038829,0,18248028,107999823,0,9249933,-22558233,5935771,1352172,0,267238⟩ 982967:=by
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
  rcases cost with ⟨B,C,YE,R⟩|⟨B,C⟩|⟨B,C⟩|⟨B,C⟩|⟨B,C⟩
  ·rcases uqn (mix) B (by omega) with ⟨n,O,d,W⟩|⟨n,O,d,W,YD⟩
   ·rcases h.vCases with U|⟨U,YC,YI,YH,YG,YF⟩
    ·rcases h.ucJ with ⟨M,N⟩|⟨M,N⟩|⟨M,N,V,f⟩|⟨M,N,V,f⟩|⟨M,N,V,f⟩|⟨M,N,V,f⟩|⟨M,N,V,f⟩
     ·linarith only[lev,A,D,F,o,G,s,j,S,P,B,C,R,W,M]
     ·rcases ubS (show (a-a%2)%2=0 by omega) (by omega) (0) with YB|YB
      ·rcases ubS h.q.hp (by omega) (0) with g|g
       ·rcases step53 i (0) with x|x
        ·linarith only[lev,A,I,F,G,re,m,P,B,C,R,W,U,M,x]
        ·rcases step53 k (-1) with YA|YA
         ·linarith only[lev,A,D,J,I,o,G,K,uk,j,C,R,n,W,YA]
         ·linarith only[lev,A,J,I,F,G,K,j,S,B,C,R,W,x,YA]
       ·linarith only[lev,A,Q,h.q.hi,F,G,m,ay,B,C,R,W,U,M,N,YB,g]
      ·rcases step53 k (-1) with g|g
       ·linarith only[lev,A,D,I,o,G,m,j,kz,C,R,n,W,M,g]
       ·rcases step53 i (0) with x|x
        ·linarith only[lev,A,F,G,h.limit,re,m,ya,P,B,C,R,W,U,M,YB,x]
        ·linarith only[lev,A,J,I,F,G,m,j,B,C,R,W,M,g,x]
     ·linarith only[lev,A,F,o,G,m,j,P,B,C,R,W,U,M,N,V]
     ·linarith only[lev,A,F,o,G,m,j,P,B,C,R,W,U,M,N,V]
     ·linarith only[lev,A,F,o,G,m,j,P,B,C,R,W,U,M,N,V]
     ·linarith only[lev,A,F,o,G,m,j,P,B,C,R,W,U,M,N,V]
     ·linarith only[lev,A,F,o,G,m,j,P,B,C,R,W,U,M,N,V]
    ·rcases ubS (show (a-a%2)%2=0 by omega) (by omega) (0) with M|M
     ·linarith only[lev,A,h.q.hi,F,G,K,s,j,S,kz,B,C,R,W,U]
     ·linarith only[lev,ya,YC,M]
   ·linarith only[lev,A,F,o,K,re,s,j,S,P,B,C,R,W,YD,lev]
  ·rcases uhz (mix) B (by omega) with ⟨n,O⟩|⟨n,O,d⟩
   ·rcases h.noGPay with U|⟨U,YC⟩|U
    ·linarith only[lev,Q,D,J,h.b0,o,az,hz.hw,B,lev,U]
    ·linarith only[lev,A,E,D,J,I,F,G,j,S,P,B,C,O,lev,U]
    ·rcases h.ucJ with ⟨M,N⟩|⟨M,N⟩|⟨M,N,V,f⟩|⟨M,N,V,f⟩|⟨M,N,V,f⟩|⟨M,N,V,f⟩|⟨M,N,V,f⟩
     ·linarith only[lev,A,E,Q,D,I,F,G,j,S,P,B,C,O,lev,M]
     ·linarith only[lev,A,E,h.q.hi,F,G,h.limit,s,m,uv,j,S,B,C,O,lev,N]
     ·linarith only[lev,A,E,D,J,I,F,G,s,m,S,P,B,C,O,lev]
     ·linarith only[lev,A,E,Q,I,F,G,s,m,j,S,P,B,C,O,lev]
     ·linarith only[lev,A,E,Q,I,F,G,s,m,j,S,P,B,C,O,lev]
     ·linarith only[lev,A,E,D,J,I,F,G,s,m,S,P,B,C,O,lev]
     ·linarith only[lev,A,E,D,J,I,F,G,s,m,S,P,B,C,O,lev]
   ·linarith only[lev,A,E,Q,D,I,F,K,j,S,P,B,C,O,d,lev]
  ·obtain ⟨n,O⟩:=ugc (mix) B (by omega)
   rcases h.noGPay with U|⟨U,YC⟩|U
   ·linarith only[lev,Q,D,J,h.b0,o,az,hz.hw,B,lev,U]
   ·linarith only[lev,A,E,D,J,I,F,G,j,S,P,B,C,O,lev,U]
   ·rcases h.ucJ with ⟨M,N⟩|⟨M,N⟩|⟨M,N,V,f⟩|⟨M,N,V,f⟩|⟨M,N,V,f⟩|⟨M,N,V,f⟩|⟨M,N,V,f⟩
    ·linarith only[lev,A,E,Q,D,I,F,G,j,S,P,B,C,O,lev,M]
    ·linarith only[lev,A,E,h.q.hi,F,G,h.limit,s,m,uv,j,S,B,C,O,lev,N]
    ·linarith only[lev,A,E,D,J,I,F,G,s,m,S,P,B,C,O,lev]
    ·linarith only[lev,A,E,D,J,I,F,G,s,m,S,P,B,C,O,lev]
    ·linarith only[lev,A,E,Q,I,F,G,s,m,j,S,P,B,C,O,lev]
    ·linarith only[lev,A,E,D,J,I,F,G,s,m,S,P,B,C,O,lev]
    ·linarith only[lev,A,E,D,J,I,F,G,s,m,S,P,B,C,O,lev]
  ·obtain ⟨n,O⟩:=ugT (mix) B (by omega)
   linarith only[lev,A,E,Q,F,G,K,s,j,S,P,hz.hw,B,C,O,lev]
  ·rcases uqo (mix) B (by omega) with ⟨n,O,d⟩|⟨n,O,d⟩|⟨n,O⟩
   ·linarith only[lev,A,E,h.q.he.2,F,G,K,m,uk,j,kz,l,B,C,d,lev]
   ·linarith only[lev,A,E,h.q.he.2,F,K,m,uk,j,kz,l,B,C,O,d,lev]
   ·linarith only[lev,A,E,h.q.he.2,F,G,K,m,uk,j,kz,l,C,n,O,lev]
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
  rcases cost with ⟨A,C⟩|⟨A,C⟩|⟨A,C,Q⟩|⟨A,C,Q⟩|⟨A,C⟩
  ·rcases ulh (ucN mix hp) A (by omega) with ⟨K,F⟩|⟨K,F,N⟩
   ·rcases hf with I|I
    ·linarith only[lev,M,E,D,s,P,n,O,B,x,d,S,R,C,F,lev,I]
    ·linarith only[lev,M,E,J,D,P,n,O,B,m,W,f,S,R,A,C,F,lev,I]
   ·rcases hf with I|I
    ·linarith only[lev,M,E,J,D,P,n,O,o,V,S,R,C,K,N,lev,I]
    ·linarith only[lev,M,E,J,D,P,n,O,B,m,W,f,S,R,A,C,N,lev,I]
  ·obtain ⟨K,F,N⟩:=uet (ucN mix hp) A (by omega)
   rcases hf with I|I
   ·linarith only[lev,M,E,J,D,P,n,O,V,U,S,R,A,C,N,lev,I]
   ·linarith only[lev,M,E,J,D,P,n,O,B,m,W,f,S,R,A,C,N,lev,I]
  ·rcases umh (ucN mix hp) A (by omega) with ⟨K,F,N⟩|⟨K,F⟩
   ·linarith only[lev,M,J,D,P,O,o,V,R,ef,gr,her,A,Q,F,N,lev]
   ·linarith only[lev,E,D,s,P,O,V,U,j,R,hw,gr,her,Q,K,F,lev]
  ·obtain ⟨K,F⟩:=uqh (ucN mix hp) A (by omega)
   linarith only[lev,E,D,s,P,O,B,U,j,R,hw,gr,her,A,Q,F,lev]
  ·obtain ⟨K,F⟩:=uqi (ucN mix hp) A (by omega)
   linarith only[lev,E,h.q.he.2,D,P,O,B,U,j,R,hw,gr,her,A,C,F,lev]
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
  have rv:2*v≤r:=by have :=h.q.hv;have :=m;by_cases t:v=1<;>[have :=hv t;skip]<;>omega
  obtain ⟨M,nu,lmu,xmu,nuq,rest,eqn⟩:=cost
  obtain ⟨R,nu2,lmu2,xmu2,nuq2,rest2,eqn2⟩:=mix
  obtain ⟨U67,nu,lmu,xmu,nuq,um67,ur67⟩:=uq7 nu lmu xmu nuq nu2 lmu2 xmu2 nuq2
  rcases h.step P with K|K
  ·specialize eqn K
   simp only[Mode53.spec,ubL,ubM] at eqn
   specialize eqn2 K
   simp only[ubq,auxSpec] at eqn2
   rcases u1e eqn eqn2 um67 ur67 (by omega) with ⟨⟨wx0,wx1⟩,⟨wx2,wx3⟩⟩|⟨⟨wx0,wx1,wx2,wx3⟩,⟨wx4,wx5,wx6,wx7⟩⟩|⟨⟨wx0,wx1,wx2,wx3⟩,⟨wx4,wx5,wx6,wx7⟩⟩|⟨⟨wx0,wx1,wx2⟩,⟨wx3,wx4,wx5⟩⟩
   ·rcases nu with D|D
    ·rcases ubS h.q.hp (by omega) (1075) with N|N
     ·linarith only[lev,C,x,J,F,I,A,W,S,U,P,O,hk,lmu,wx0,wx1,wx3,lev,D,N]
     ·linarith only[lev,C,B,E,J,F,I,A,W,S,U,P,O,hs,lmu,wx0,wx1,wx3,D,N]
    ·linarith only[lev,C,B,E,J,F,I,V,d,P,O,hk,lmu,wx0,wx1,wx3,lev,D]
   ·rcases nu with D|D
    ·linarith only[lev,C,B,x,J,F,I,A,W,S,U,P,O,hs,wx0,wx1,wx3,wx7,lev,D]
    ·linarith only[lev,C,B,E,J,F,I,j,V,P,O,hk,wx0,wx1,wx3,wx7,lev,D]
   ·rcases nu with D|D
    ·linarith only[lev,C,B,x,J,F,I,A,W,S,U,P,O,hs,lmu,wx0,wx3,wx7,lev,D]
    ·rcases ubS h.q.hp (by omega) (511) with N|N
     ·linarith only[lev,C,h.q.hv.2,J,F,I,j,V,P,O,hk,lmu,wx0,wx3,wx7,lev,D,N]
     ·rcases ubS h.q.hp (by omega) (3218) with f|f
      ·linarith only[lev,C,B,E,J,F,I,j,V,P,O,hk,lmu,wx0,wx3,wx7,D,N]
      ·linarith only[lev,C,B,E,J,F,I,j,V,P,O,hk,lmu,wx0,wx3,wx7,D,f]
   ·rcases nu with D|D
    ·linarith only[lev,C,B,E,m,J,F,I,A,n,S,U,O,hk,lmu,K,wx2,wx5,lev,D]
    ·linarith only[lev,C,B,E,m,J,F,I,A,o,O,hk,K,wx0,wx2,wx5,lev]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,ubL,ubM] at y
   have y2:=rest2 (by omega)
   simp only[ubq,auxSpec] at y2
   have y71:(-3*H)+3*U67≤yT:=by linarith only[lev,y,um67]
   have w71:(-4*H)+2*U67≤yW:=by linarith only[lev,y2,ur67]
   rcases nu with Q|Q
   ·linarith only[lev,B,E,J,F,I,A,W,n,S,U,s,O,hk,lmu,K,y71,w71,lev,Q]
   ·linarith only[lev,B,E,m,J,F,I,A,o,s,O,hk,lmu,K,y71,w71,lev,Q]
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
  have hw:r+1≤w:=high.hw
  obtain ⟨d,la,lb⟩:=h.peak high
  obtain ⟨rest,hb2,hb3,one,se⟩:=cost
  rcases h.bucket l with F|⟨F,n⟩|⟨F,n⟩|⟨F,n⟩
  ·specialize one F
   simp only[Main,Mode53.spec,ubL,ubM] at one
   have extra:=mainY F
   simp only[Main,ubq,auxSpec] at extra
   rcases one with ⟨A,E,J,YA⟩|⟨A,E,J⟩|⟨A,E,J⟩|⟨A,E⟩|⟨A,E,J,YA⟩|⟨A,E,J⟩|⟨A,E,J,_⟩|⟨A,E⟩
   ·obtain ⟨j,U,N,YE⟩:=compatibleMain67x0 (extra) A (by omega)
    linarith only[lev,R,h.q.hv.2,h.q.ha,h.b0,m,l,hw,B,A,lev]
   ·obtain ⟨j,U,N⟩:=compatibleMain67x1 (extra) A (by omega)
    linarith only[lev,R,h.q.hv.2,h.q.ha,h.b0,m,l,hw,B,A,lev]
   ·obtain ⟨j,U,N⟩:=uqj (extra) A (by omega)
    linarith only[lev,I,R,h.b0,m,K,C,o,s,x,l,f,hw,B,A,E,J,N,lev]
   ·obtain ⟨j,U⟩:=uqk (extra) A (by omega)
    linarith only[lev,I,Q,D,M,O,m,K,C,o,s,x,l,f,B,A,E,U,lev]
   ·obtain ⟨j,U,N,YE⟩:=uql (extra) A (by omega)
    linarith only[lev,I,D,M,O,m,K,C,o,s,x,l,f,B,A,E,YA,YE,lev]
   ·obtain ⟨j,U,N⟩:=uqm (extra) A (by omega)
    rcases ubS h.q.hp (by omega) (716) with P|P
    ·linarith only[lev,I,Q,R,m,K,C,o,s,x,l,f,B,la,A,J,N,lev,P]
    ·linarith only[lev,I,Q,D,M,O,m,K,C,o,s,x,l,f,B,A,J,N,P]
   ·obtain ⟨j,U,N,_⟩:=uiO (extra) A (by omega)
    rcases h.vCases with P|⟨P,g,YJ,YI,YH,YG⟩
    ·rcases h.ubv high with ⟨S,V⟩|⟨S,V,YD,YC⟩|⟨S,V,YD,YC⟩|⟨S,V,YD,YC,YF⟩|⟨S,V,YD,YC,YF⟩
     ·linarith only[lev,I,D,O,K,o,f,B,W,d,F,A,E,J,N,lev,P,S]
     ·rcases ubS h.q.hp (by omega) (682) with YB|YB
      ·linarith only[lev,I,R,O,K,ut,s,x,f,W,d,F,A,E,J,N,lev,S,YB]
      ·linarith only[lev,I,D,R,O,K,ut,f,B,W,F,A,E,J,N,S,V,YB]
     ·linarith only[lev,I,M,O,K,ut,s,x,B,d,F,A,E,J,N,lev,P,S,V]
     ·linarith only[lev,I,D,O,K,ut,f,B,d,F,A,E,J,N,lev,P,S,V]
     ·linarith only[lev,I,D,O,K,ut,f,B,d,F,A,E,J,N,lev,P,S,V]
    ·linarith only[lev,I,M,O,K,C,f,B,W,F,A,E,J,N,lev,P,g,YG]
   ·obtain ⟨j,U⟩:=ued (extra) A (by omega)
    rcases se F A with ⟨P,g⟩|P
    ·simp only at g
     linarith only[lev,I,Q,D,M,O,K,ut,o,f,B,W,d,F,A,U,g,lev]
    ·linarith only[lev,I,Q,M,O,K,C,ut,o,f,B,W,d,F,E,U,P,lev]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,ubL,ubM] at y
   have y2:=restY (by omega)
   simp only[ubq,auxSpec] at y2
   linarith only[lev,Q,D,M,O,m,K,C,o,s,x,f,B,d,F,n,y,y2,lev]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,ubL,ubM] at y
   have y2:=restY (by omega)
   simp only[ubq,auxSpec] at y2
   linarith only[lev,Q,D,M,O,m,K,C,o,s,x,cm,f,B,d,F,y,y2,lev]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,ubL,ubM] at y
   have y2:=restY (by omega)
   simp only[ubq,auxSpec] at y2
   linarith only[lev,Q,D,M,O,m,K,C,o,s,x,f,B,d,F,n,y,y2,lev]
end ProximityPrize.SubmissionBinaryLower.ube.ubf
end
namespace ProximityPrize.SubmissionBinaryLower.uga.Frame
open Lean (RArray)
open FQ RationalRows ube.ubf
set_option maxRecDepth 25000
set_option maxHeartbeats 240000000
theorem LF6085 (z:Site74) (pay:∀ (d:Line53) (C:ℤ),udV .aux 2048 d C → 0≤T0 2048 z d+C*z.mix):F6085 z:=by
 have h:=pay ⟨31500640,6250500,-99999980,25461358,24538757,-49999975,-6038829,0,18248028,107999823,0,9249933,-22558233,5935771,1352172,0,267238⟩ (982967) ⟨by decide,by decide,by decide,cast76xa999k0⟩
 dsimp only [F6085,holds,coords,R6085,qval,coord]
 norm_num [Line53.total,Line53.offset] at h
 linear_combination (2:ℚ)/1*h
end ProximityPrize.SubmissionBinaryLower.uga.Frame

section
set_option maxHeartbeats 95000000
set_option maxRecDepth 7600
namespace ProximityPrize.SubmissionBinaryLower.ube.ubf
theorem jet76z298k1:JRulesB72 .z .psi 256 ⟨26690108,26690108,-33046262,4176039,22596209,-26772109,2597574,0,15118772,35545683,649395,5018554,-18938731,15313569,3023753,265446,0⟩ 0 0:=by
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
  rcases cost with ⟨C,N,R,YC⟩|⟨C,N⟩|⟨C,N⟩|⟨C,N⟩|⟨C,N⟩
  ·rcases uqn (mix) C (by decide) with ⟨m,W,s,YB⟩|⟨m,W,s,YB,YH⟩
   ·rcases h.vCases with P|⟨P,YA,YG,YF,YE,YD⟩
    ·rcases h.ucJ with ⟨J,O⟩|⟨J,O⟩|⟨J,O,U,Q⟩|⟨J,O,U,Q⟩|⟨J,O,U,Q⟩|⟨J,O,U,Q⟩|⟨J,O,U,Q⟩
     ·linarith only[A,B,h.q.hr,K,D,re,ue,V,S,C,N,R,P,J]
     ·rcases ubS h.q.hp (by decide) (0) with l|l
      ·linarith only[A,B,G,h.q.hs,K,D,re,n,S,C,N,R,P,J]
      ·linarith only[A,B,F,G,h.b0,h.so,K,D,n,C,N,R,P,J,l]
     ·linarith only[A,B,F,G,K,D,n,S,C,N,R,P,J,O,U]
     ·linarith only[A,B,F,G,K,D,n,S,C,N,R,P,J,O,U]
     ·linarith only[A,B,F,G,K,D,n,S,C,N,R,P,J,O,U]
     ·linarith only[A,B,F,G,K,n,S,C,N,R,P,J,O,U,Q]
     ·linarith only[A,B,G,E,K,n,x,S,C,N,R,J,O,U,Q]
    ·linarith only[A,B,G,K,D,h.pay.pole.1,g,x,V,kz,C,N,R,P]
   ·linarith only[A,B,G,h.b0,h.so,D,h.pay.pole.1,g,ue,V,S,C,N,R,YB]
  ·rcases uhz (mix) C (by decide) with ⟨m,W⟩|⟨m,W,s⟩
   ·rcases h.noGPay with P|⟨P,YA⟩|P
    ·linarith only[A,j,E,f,h.b0,h.so,az,hz.hw,C,P]
    ·linarith only[A,B,I,M,j,E,f,h.q.hr,K,h.pay.floor,av,V,S,C,YA]
    ·rcases h.ucJ with ⟨J,O⟩|⟨J,O⟩|⟨J,O,U,Q⟩|⟨J,O,U,Q⟩|⟨J,O,U,Q⟩|⟨J,O,U,Q⟩|⟨J,O,U,Q⟩
     ·linarith only[A,B,I,M,j,E,f,h.q.hr,K,av,V,S,C,P,O]
     ·linarith only[A,B,I,M,F,E,K,o,g,n,x,V,C,P,O]
     ·linarith only[A,B,I,M,E,h.q.hr,K,o,re,n,ue,S,C,J,Q]
     ·linarith only[A,B,I,M,F,G,E,K,o,g,n,V,C,P,Q]
     ·linarith only[A,B,I,M,G,K,re,n,yn,ya,V,S,C,J,U,Q]
     ·linarith only[A,B,I,M,F,E,K,o,g,n,x,V,C,P,Q]
     ·linarith only[A,B,I,M,F,E,K,o,g,n,x,V,C,P,Q]
   ·linarith only[A,B,I,M,j,E,f,h.pay.floor,um,rb,V,S,az,C,W]
  ·obtain ⟨m,W⟩:=ugc (mix) C (by decide)
   linarith only[A,B,I,M,j,E,f,K,h.pay.floor,um,rb,V,S,az,C]
  ·obtain ⟨m,W⟩:=ugT (mix) C (by decide)
   linarith only[A,B,I,M,j,E,f,K,h.pay.floor,um,rb,V,S,az,C]
  ·rcases uqo (mix) C (by decide) with ⟨m,W,s⟩|⟨m,W,s⟩|⟨m,W⟩
   ·linarith only[A,B,I,F,G,K,D,n,uv,uk,x,d,C,W]
   ·linarith only[A,B,I,M,F,G,D,n,uv,uk,x,d,C,W]
   ·linarith only[A,B,I,M,F,G,K,D,n,uv,uk,x,d,m]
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
  rcases cost with ⟨B,I⟩|⟨B,I⟩|⟨B,I,U⟩|⟨B,I,U⟩|⟨B,I⟩
  ·rcases ulh (ucN mix hp) B (by decide) with ⟨C,F⟩|⟨C,F,S⟩
   ·linarith only[A,J,E,D,h.q.hv.2,R,K,h.pay.floor,N,M,V,W,Q,O,gr,her]
   ·linarith only[A,J,E,D,h.b0,h.so,R,K,N,M,Q,P,O,gr,her,C]
  ·obtain ⟨C,F,S⟩:=uet (ucN mix hp) B (by decide)
   linarith only[A,J,E,D,h.b0,h.so,R,K,N,M,Q,P,O,gr,her,B]
  ·rcases umh (ucN mix hp) B (by decide) with ⟨C,F,S⟩|⟨C,F⟩
   ·linarith only[A,E,D,h.b0,h.so,R,K,N,M,Q,P,O,gr,her,B,F]
   ·linarith only[A,J,E,D,R,h.pay.floor,N,M,V,Q,P,O,hw,gr,her,C]
  ·obtain ⟨C,F⟩:=uqh (ucN mix hp) B (by decide)
   linarith only[A,J,E,D,R,h.pay.floor,N,M,V,Q,P,O,hw,gr,her,B]
  ·obtain ⟨C,F⟩:=uqi (ucN mix hp) B (by decide)
   linarith only[A,J,E,D,R,h.pay.floor,N,M,V,Q,P,O,hw,gr,her,B]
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
  have rv:2*v≤r:=by have :=h.q.hv;have :=h.q.hr;by_cases t:v=1<;>[have :=hv t;skip]<;>omega
  obtain ⟨M,nu,lmu,xmu,nuq,rest,eqn⟩:=cost
  obtain ⟨R,nu2,lmu2,xmu2,nuq2,rest2,eqn2⟩:=mix
  obtain ⟨U67,nu,lmu,xmu,nuq,um67,ur67⟩:=uq7 nu lmu xmu nuq nu2 lmu2 xmu2 nuq2
  rcases h.step Q with E|E
  ·specialize eqn E
   simp only[Mode53.spec,ubL,ubM] at eqn
   specialize eqn2 E
   simp only[ubq,psiSpec] at eqn2
   rcases uz3 eqn eqn2 um67 ur67 (by decide) with ⟨⟨wx0,wx1⟩,⟨wx2,wx3⟩⟩|⟨⟨wx0,wx1,wx2,wx3⟩,⟨wx4,wx5,wx6,wx7⟩⟩|⟨⟨wx0,wx1,wx2,wx3⟩,⟨wx4,wx5,wx6,wx7⟩⟩|⟨⟨wx0,wx1,wx2⟩,⟨wx3,wx4,wx5⟩⟩
   ·have lh:=(logs rfl E).1 hL
    rcases nu with F|F
    ·linarith only[A,J,I,D,P,O,K,B,C,V,W,f,Q,N,hk,hX,wx0,lh,F]
    ·linarith only[A,J,D,o,P,O,K,B,U,j,Q,N,hk,hX,wx0,lh,F]
   ·rcases nu with F|F
    ·linarith only[A,J,I,D,P,O,K,B,C,V,W,f,Q,N,hk,wx0,wx1,wx2,F]
    ·linarith only[A,J,D,o,P,O,K,B,U,j,Q,N,hk,wx0,wx1,wx2,F]
   ·rcases nu with F|F
    ·linarith only[A,J,I,D,P,O,K,B,C,V,W,f,Q,N,hk,wx0,wx1,wx2,F]
    ·linarith only[A,J,D,o,P,O,K,B,U,j,Q,N,hk,wx0,wx1,wx2,F]
   ·have lz:=(logs rfl E).2 wx0
    linarith only[A,J,I,D,P,O,K,B,C,U,m,hk,rv,E,wx1,lz]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,ubL,ubM] at y
   have y2:=rest2 (by omega)
   simp only[ubq,psiSpec] at y2
   have y71:-768+3*U67≤yT:=by linarith only[y,um67]
   have w71:-512+2*U67≤yW:=by linarith only[y2,ur67]
   rcases nu with S|S
   ·linarith only[A,I,D,h.q.hr,h.q.hK,K,B,C,s,V,n,N,hs,lmu,xmu,E,S]
   ·linarith only[A,I,D,P,O,K,B,U,m,n,N,hk,rv,lmu,xmu,E,S]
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
  have hw:r+1≤w:=high.hw
  obtain ⟨lm,la,lb⟩:=h.peak high
  obtain ⟨rest,hb2,hb3,one,se⟩:=cost
  rcases h.bucket hg with F|⟨F,x⟩|⟨F,x⟩|⟨F,x⟩
  ·specialize one F
   simp only[Main,Mode53.spec,ubL,ubM] at one
   have extra:=mainY F
   simp only[Main,ubq,psiSpec] at extra
   rcases one with ⟨D,M,W,YG⟩|⟨D,M,W⟩|⟨D,M,W⟩|⟨D,M⟩|⟨D,M,W,YG⟩|⟨D,M,W⟩|⟨D,M,W,_⟩|⟨D,M⟩
   ·have lz:=(logs rfl F).1 M
    obtain ⟨n,m,l,YI⟩:=compatibleMain67x0 (extra) D (by decide)
    linarith only[A,N,h.q.hv.2,h.q.ha,V,h.so,hg,hw,C,D]
   ·obtain ⟨n,m,l⟩:=compatibleMain67x1 (extra) D (by decide)
    linarith only[A,N,h.q.hv.2,h.q.ha,V,h.so,hg,hw,C,D]
   ·have lz:=(logs rfl F).1 M
    obtain ⟨n,m,l⟩:=uqj (extra) D (by decide)
    linarith only[A,J,K,N,V,O,I,B,ut,s,hg,o,hw,C,la,D,lz]
   ·obtain ⟨n,m⟩:=uqk (extra) D (by decide)
    linarith only[A,J,P,K,E,Q,V,O,I,B,un,s,hg,o,C,la,D]
   ·have lz:=(logs rfl F).1 M
    obtain ⟨n,m,l,YI⟩:=uql (extra) D (by decide)
    linarith only[A,J,E,Q,V,O,I,B,un,s,hg,o,C,la,D,W,lz]
   ·obtain ⟨n,m,l⟩:=uqm (extra) D (by decide)
    rcases ubS h.q.hp (by decide) (90) with S|S
    ·rcases h.vCases with f|⟨f,g,YF,YE,YD,d⟩
     ·rcases ubS h.q.hp (by decide) (89) with YB|YB
      ·linarith only[A,J,P,N,V,h.so,O,I,ut,s,yn,ya,hg,C,la,D,M,YB]
      ·linarith only[A,J,P,E,Q,V,h.so,O,I,ut,s,C,F,D,M,f,YB]
     ·linarith only[A,J,P,Q,h.q.hv.2,V,h.so,O,I,B,hg,o,C,D,M,g,d]
    ·rcases h.vCases with f|⟨f,g,YF,YE,YD,d⟩
     ·linarith only[A,J,P,E,Q,V,h.so,O,I,um,ut,F,D,M,S,f]
     ·linarith only[A,J,P,Q,O,B,h.pay.floor,o,C,F,D,M,S,f,g,d]
   ·have lz:=(logs rfl F).1 M
    obtain ⟨n,m,l,_⟩:=uiO (extra) D (by decide)
    rcases h.ubv high with ⟨S,U⟩|⟨S,U,YC,j⟩|⟨S,U,YC,j⟩|⟨S,U,YC,j,YH⟩|⟨S,U,YC,j,YH⟩
    ·linarith only[A,J,K,E,O,h.pay.floor,s,yn,ya,o,C,R,lm,F,D,lz,U]
    ·linarith only[A,J,K,E,N,O,ut,yn,ya,o,C,R,F,D,lz,S,j]
    ·linarith only[A,J,K,Q,O,ut,s,C,R,lm,F,D,lz,S,U,j]
    ·linarith only[A,J,K,E,N,O,ut,o,C,lm,F,D,lz,S,U,j]
    ·linarith only[A,J,K,E,N,O,ut,o,C,lm,F,D,lz,S,U,j]
   ·obtain ⟨n,m⟩:=ued (extra) D (by decide)
    rcases se F D with ⟨S,U⟩|S
    ·simp only at U
     rcases h.vCases with f|⟨f,g,YF,YE,YD,d⟩
     ·linarith only[A,J,P,K,E,N,O,h.pay.floor,ut,s,yn,ya,o,R,lm,F,D]
     ·linarith only[A,J,P,K,Q,O,B,h.pay.floor,o,C,R,F,D,f,g,d]
    ·linarith only[A,J,P,K,E,O,B,h.pay.floor,s,yn,ya,o,C,R,lm,F,S]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,ubL,ubM] at y
   have y2:=restY (by omega)
   simp only[ubq,psiSpec] at y2
   linarith only[A,P,K,E,Q,N,V,O,I,B,s,yn,ya,C,R,la,F,x]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,ubL,ubM] at y
   have y2:=restY (by omega)
   simp only[ubq,psiSpec] at y2
   rcases hb3 F with YA|⟨YA,YK,YJ⟩|YA
   ·linarith only[A,P,K,E,Q,V,O,I,B,un,s,cm,o,C,la,F,YA]
   ·linarith only[A,E,Q,O,I,B,un,s,cm,C,R,lm,F,YA,YK,YJ]
   ·linarith only[A,P,K,E,O,B,h.pay.floor,s,yn,ya,cm,o,C,R,lm,F,YA]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,ubL,ubM] at y
   have y2:=restY (by omega)
   simp only[ubq,psiSpec] at y2
   linarith only[A,P,K,E,Q,N,V,O,I,B,s,yn,ya,C,R,la,F,x]
end ProximityPrize.SubmissionBinaryLower.ube.ubf
end
namespace ProximityPrize.SubmissionBinaryLower.uga.Frame
open Lean (RArray)
open FQ RationalRows ube.ubf
set_option maxRecDepth 25000
set_option maxHeartbeats 240000000
theorem LF6098 (z:Site74) (J:ℚ) (b:J≤0) (pay:∀ (d:Line53) (C E:ℤ),ule .z .psi 256 d C E → 0≤d.total 256 z.db (2*z.dt+z.du) (z.back+z.boost) z.dt z.x14 ((z.x18-z.x19)/2) z.x10 (z.x17+z.x15-z.x19) (z.x15-2*z.x19) (z.x4+z.x5) z.x5 z.x6 (z.x8-z.x27) z.joint z.cr z.xr z.sr+C*z.mix+E*J):F6098 z:=by
 have h:=pay ⟨26690108,26690108,-33046262,4176039,22596209,-26772109,2597574,0,15118772,35545683,649395,5018554,-18938731,15313569,3023753,265446,0⟩ (0) (0) ⟨by decide,by decide,by decide,jet76z298k1⟩
 dsimp only [F6098,holds,coords,R6098,qval,coord]
 norm_num [Line53.total,Line53.offset] at h
 linear_combination (4:ℚ)/2*h + (0:ℚ)/2*b
end ProximityPrize.SubmissionBinaryLower.uga.Frame

section
set_option maxHeartbeats 95000000
set_option maxRecDepth 7600
namespace ProximityPrize.SubmissionBinaryLower.ube.ubf
theorem jet76z225k0:JRulesB72 .z .skip 128 ⟨27056146,27056146,-33040511,4145924,22621592,-20050798,2597229,0,15283689,26323963,649309,5047164,-18939003,0,3055653,201737,0⟩ 0 0:=by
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
  rcases cost with ⟨C,M,R,YA⟩|⟨C,M⟩|⟨C,M⟩|⟨C,M⟩|⟨C,M⟩
  ·rcases h.vCases with G|⟨G,d,YE,YD,YC,YB⟩
   ·rcases h.ucJ with ⟨D,I⟩|⟨D,I⟩|⟨D,I,Q,O⟩|⟨D,I,Q,O⟩|⟨D,I,Q,O⟩|⟨D,I,Q,O⟩|⟨D,I,Q,O⟩
    ·linarith only[A,B,P,h.q.hs,E,ur,ue,o,C,M,R,G,D]
    ·rcases step53 i (0) with x|x
     ·linarith only[A,B,U,h.q.hK,h.b0,h.bi,E,re,W,o,M,R,G,D]
     ·linarith only[A,B,m,U,h.q.hK,E,W,f,C,M,R,D,x]
    ·linarith only[A,B,n,P,E,W,S,C,M,R,G,D,I,Q]
    ·linarith only[A,B,n,P,E,W,S,C,M,R,G,D,I,Q]
    ·linarith only[A,B,n,P,E,W,S,C,M,R,G,D,I,Q]
    ·linarith only[A,B,P,W,f,S,C,M,R,G,D,I,Q,O]
    ·linarith only[A,B,P,W,f,S,C,M,R,G,D,I,Q,O]
   ·linarith only[A,B,N,P,E,h.pay.pole.1,s,V,kz,C,M,R,G]
  ·rcases h.noGPay with G|⟨G,d⟩|G
   ·linarith only[A,N,F,m,h.b0,h.so,g,hz.hw,C,G]
   ·linarith only[A,B,K,J,N,F,U,h.pay.floor,f,V,S,g,C,d]
   ·rcases h.ucJ with ⟨D,I⟩|⟨D,I⟩|⟨D,I,Q,O⟩|⟨D,I,Q,O⟩|⟨D,I,Q,O⟩|⟨D,I,Q,O⟩|⟨D,I,Q,O⟩
    ·linarith only[A,B,K,J,N,U,av,f,V,S,hz.hw,C,G,I]
    ·linarith only[A,B,K,J,F,m,j,s,W,f,V,C,G,I]
    ·linarith only[A,B,K,J,N,P,F,U,j,W,S,C,D,O]
    ·linarith only[A,B,K,J,N,U,j,s,W,ue,V,C,G,O]
    ·linarith only[A,B,K,J,F,U,W,yn,ya,V,S,C,D,Q,O]
    ·linarith only[A,B,K,J,n,F,j,s,W,f,V,C,G,O]
    ·linarith only[A,B,K,J,F,m,U,j,s,W,V,C,G,O]
  ·linarith only[A,B,K,J,N,F,h.pay.floor,um,rb,f,V,S,g,C]
  ·linarith only[A,B,K,J,N,F,h.pay.floor,um,rb,f,V,S,g,C]
  ·rcases ubS h.q.hp (by decide) (15) with G|G
   ·linarith only[A,F,f,o,C,G]
   ·rcases h.neg hz with D|⟨D,I⟩
    ·linarith only[A,B,K,J,P,h.b0,h.so,E,W,l,f,C,G,D]
    ·linarith only[A,B,K,J,P,E,W,l,f,C,G,D,I]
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
  rcases cost with ⟨B,C⟩|⟨B,C⟩|⟨B,C,O⟩|⟨B,C,O⟩|⟨B,C⟩
  ·linarith only[A,F,E,D,h.q.hv.2,Q,h.pay.floor,J,I,P,R,N,K,gr,her]
  ·linarith only[A,F,E,D,h.b0,h.so,Q,J,I,N,M,K,gr,her,B]
  ·linarith only[A,F,E,D,h.b0,h.so,Q,J,I,N,M,K,gr,her,B]
  ·linarith only[A,F,E,D,h.pay.floor,J,I,P,N,M,K,hw,gr,her,B]
  ·linarith only[A,F,E,D,h.pay.floor,J,I,P,N,M,K,hw,gr,her,B]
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
  have rv:2*v≤r:=by have :=h.q.hv;have :=h.q.hr;by_cases t:v=1<;>[have :=hv t;skip]<;>omega
  obtain ⟨M,nu,lmu,xmu,nuq,rest,eqn⟩:=cost
  rcases h.step S with I|I
  ·specialize eqn I
   simp only[Mode53.spec,ubL,ubM] at eqn
   rcases eqn with ⟨D,J⟩|⟨D,J,O,m⟩|⟨D,J,O,m⟩|⟨D,J,O⟩
   ·have lh:=(logs rfl I).1 hL
    rcases nu with F|F
    ·linarith only[A,K,N,E,R,Q,B,C,W,f,j,S,P,hk,hX,D,lh,F]
    ·linarith only[A,K,E,s,R,Q,B,U,V,S,P,hk,hX,D,lh,F]
   ·rcases nu with F|F
    ·linarith only[A,K,N,E,R,Q,B,C,W,f,j,S,P,hk,D,J,O,F]
    ·linarith only[A,K,E,s,R,Q,B,U,V,S,P,hk,D,J,O,F]
   ·rcases nu with F|F
    ·linarith only[A,K,N,E,R,Q,B,C,W,f,j,S,P,hk,D,J,O,F]
    ·linarith only[A,K,E,s,R,Q,B,U,V,S,P,hk,D,J,O,F]
   ·have lz:=(logs rfl I).2 D
    linarith only[A,K,N,E,R,Q,B,C,U,n,hk,rv,I,J,lz]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,ubL,ubM] at y
   rcases nu with D|D
   ·linarith only[A,N,E,h.q.hr,h.q.hK,B,C,x,W,o,P,hs,lmu,xmu,I,D]
   ·linarith only[A,E,R,Q,B,U,V,n,o,P,hk,rv,lmu,xmu,I,D]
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
  have hw:r+1≤w:=high.hw
  obtain ⟨g,la,lb⟩:=h.peak high
  obtain ⟨rest,hb2,hb3,one,se⟩:=cost
  rcases h.bucket hg with D|⟨D,x⟩|⟨D,x⟩|⟨D,x⟩
  ·specialize one D
   simp only[Main,Mode53.spec,ubL,ubM] at one
   rcases one with ⟨F,Q,f,YD⟩|⟨F,Q,f⟩|⟨F,Q,f⟩|⟨F,Q⟩|⟨F,Q,f,YD⟩|⟨F,Q,f⟩|⟨F,Q,f,_⟩|⟨F,Q⟩
   ·have lz:=(logs rfl D).1 Q
    linarith only[A,J,h.q.hv.2,h.q.ha,W,h.so,hg,hw,B,F]
   ·linarith only[A,J,h.q.hv.2,h.q.ha,W,h.so,hg,hw,B,F]
   ·have lz:=(logs rfl D).1 Q
    linarith only[A,I,M,J,W,K,C,o,n,hg,m,hw,B,la,F,lz]
   ·rcases ubS h.q.hp (by decide) (57) with O|O
    ·linarith only[A,I,N,M,J,W,K,C,un,n,hg,m,B,la,F,O]
    ·linarith only[A,I,N,M,E,S,W,h.so,K,o,n,m,B,D,F,O]
   ·have lz:=(logs rfl D).1 Q
    rcases ubS h.q.hp (by decide) (51) with O|O
    ·linarith only[A,I,J,W,K,C,un,n,hg,m,B,la,F,f,lz,O]
    ·linarith only[A,I,E,S,W,h.so,K,o,n,m,B,D,F,f,lz,O]
   ·rcases ubS h.q.hp (by decide) (44) with O|O
    ·linarith only[A,I,N,J,W,K,C,un,n,hg,m,B,la,F,Q,O]
    ·rcases step53 k (83) with P|P
     ·linarith only[A,I,N,J,W,h.so,K,o,n,m,B,D,F,Q,O,P]
     ·rcases h.vCases with j|⟨j,YA,YK,YJ,YI,YE⟩
      ·linarith only[A,I,N,E,S,K,o,n,l,ya,hg,B,F,Q,P,j]
      ·linarith only[A,I,N,S,K,C,m,B,D,F,Q,O,j,YA,YE]
   ·have lz:=(logs rfl D).1 Q
    rcases h.vCases with O|⟨O,YC,YN,YM,YL,YF⟩
    ·rcases h.ubv high with ⟨P,U⟩|⟨P,U,s,V⟩|⟨P,U,s,V⟩|⟨P,U,s,V,YB⟩|⟨P,U,s,V,YB⟩
     ·rcases h.cash67 with j|⟨j,YA⟩
      ·linarith only[A,P,j]
      ·linarith only[A,I,M,E,S,n,B,R,g,D,F,lz,O,U,YA]
     ·rcases ubS h.q.hp (by decide) (42) with j|j
      ·linarith only[A,I,M,J,o,l,ya,m,R,g,D,F,lz,P,V,j]
      ·linarith only[A,I,M,E,S,o,B,D,F,lz,O,P,U,V,j]
     ·linarith only[A,I,M,h.q.he.2,o,l,ya,B,g,D,F,lz,O,P,U,V]
     ·linarith only[A,I,M,E,J,o,m,B,g,D,F,lz,P,U,V]
     ·linarith only[A,I,M,E,J,o,m,B,g,D,F,lz,P,U,V]
    ·linarith only[A,I,M,S,C,h.pay.floor,m,B,R,D,F,lz,O,YC,YF]
   ·rcases se D F with ⟨O,YC⟩|O
    ·simp only at YC
     rcases h.ubv high with ⟨P,U⟩|⟨P,U,s,V⟩|⟨P,U,s,V⟩|⟨P,U,s,V,YB⟩|⟨P,U,s,V,YB⟩
     ·linarith only[A,I,N,M,E,h.pay.floor,n,l,ya,m,B,R,g,D,F,U]
     ·linarith only[A,I,N,M,E,J,o,l,ya,m,B,R,D,F,P,V]
     ·linarith only[A,I,N,M,h.q.he.2,S,o,n,B,R,g,D,F,P,V]
     ·linarith only[A,I,N,M,E,J,o,m,B,g,D,F,P,U,V]
     ·linarith only[A,I,N,M,E,J,o,m,B,g,D,F,P,U,V]
    ·linarith only[A,I,N,M,E,C,h.pay.floor,n,l,ya,m,B,R,g,D,O]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,ubL,ubM] at y
   linarith only[A,N,M,E,S,J,W,K,C,n,l,ya,B,R,la,D,x]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,ubL,ubM] at y
   rcases hb3 D with d|⟨d,YH,YG⟩|d
   ·rcases ubS h.q.hp (by decide) (134) with O|O
    ·linarith only[A,N,M,J,W,K,C,un,n,cm,m,B,la,D,d,O]
    ·linarith only[A,N,M,E,S,W,h.so,K,o,n,cm,m,B,D,d,O]
   ·linarith only[A,E,S,K,C,un,n,cm,B,R,g,D,d,YH,YG]
   ·linarith only[A,N,M,E,C,h.pay.floor,n,l,ya,cm,m,B,R,g,D,d]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,ubL,ubM] at y
   linarith only[A,N,M,E,S,J,W,K,C,n,l,ya,B,R,la,D,x]
end ProximityPrize.SubmissionBinaryLower.ube.ubf
end
namespace ProximityPrize.SubmissionBinaryLower.uga.Frame
open Lean (RArray)
open FQ RationalRows ube.ubf
set_option maxRecDepth 25000
set_option maxHeartbeats 240000000
theorem LF6104 (z:Site74) (J:ℚ) (b:J≤0) (pay:∀ (d:Line53) (C E:ℤ),ule .z .skip 128 d C E → 0≤d.total 128 z.db (2*z.dt+z.du) (z.back+z.boost) z.dt z.x14 ((z.x18-z.x19)/2) z.x10 (z.x17+z.x15-z.x19) (z.x15-2*z.x19) (z.x4+z.x5) z.x5 z.x6 (z.x8-z.x27) z.joint z.cr z.xr z.sr+C*z.mix+E*J):F6104 z:=by
 have h:=pay ⟨27056146,27056146,-33040511,4145924,22621592,-20050798,2597229,0,15283689,26323963,649309,5047164,-18939003,0,3055653,201737,0⟩ (0) (0) ⟨by decide,by decide,by decide,jet76z225k0⟩
 dsimp only [F6104,holds,coords,R6104,qval,coord]
 norm_num [Line53.total,Line53.offset] at h
 linear_combination (4:ℚ)/4*h + (0:ℚ)/4*b
end ProximityPrize.SubmissionBinaryLower.uga.Frame

section
set_option maxHeartbeats 95000000
set_option maxRecDepth 7600
namespace ProximityPrize.SubmissionBinaryLower.ube.ubf
theorem cast76xb148k10:Rules53 .f 32 ⟨27914032,27751007,-31432090,7444423,18178763,-25623046,-2077501,0,7954695,45101974,580821,8050600,-13767944,0,1147396,0,305948⟩:=by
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
  rcases cost with ⟨F,E,YS,m⟩|⟨F,E⟩|⟨tn71,E⟩
  ·rcases h.ucJ with ⟨S,x⟩|⟨S,x⟩|⟨S,x,YB,YG⟩|⟨S,x,YB,YG⟩|⟨S,x,YB,YG⟩|⟨S,x,YB,YG⟩|⟨S,x,YB,YG⟩
   ·linarith only[A,U,B,J,N,un,W,O,kz,F,E,m,S]
   ·rcases ubS h.q.hp (by decide) (0) with M|M
    ·rcases step53 i (0) with R|R
     ·linarith only[A,K,YI,J,N,re,un,V,W,O,F,E,m]
     ·rcases step53 k (-1) with Q|Q
      ·linarith only[A,D,K,YH,N,n,uk,o,F,E,m,R,Q]
      ·linarith only[A,B,K,J,N,n,o,W,F,E,m,R,Q]
    ·linarith only[A,U,J,N,un,V,uv,o,O,kz,E,m,M]
   ·linarith only[A,f,U,J,N,V,o,O,F,E,m,S,x,YB]
   ·linarith only[A,f,U,J,N,V,o,O,F,E,m,S,x,YB]
   ·linarith only[A,f,U,J,N,V,o,O,F,E,m,S,x,YB]
   ·linarith only[A,f,U,J,V,o,O,F,E,m,S,x,YB,YG]
   ·rcases ubS (show (a-a%2)%2=0 by omega) (by decide) (1) with M|M
    ·linarith only[A,U,B,J,V,o,O,F,E,m,S,x,YB,YG]
    ·linarith only[A,B,YI,YH,V,ya,o,O,F,E,m,S,x,YG,M]
  ·rcases h.noGPay with S|⟨S,x⟩|S
   ·rcases h.cash67 with M|⟨M,s⟩
    ·rcases h.vCases with R|⟨R,YD,YR,YQ,YP,YO⟩
     ·rcases h.ucJ with ⟨Q,j⟩|⟨Q,j⟩|⟨Q,j,YC,l⟩|⟨Q,j,YC,l⟩|⟨Q,j,YC,l⟩|⟨Q,j,YC,l⟩|⟨Q,j,YC,l⟩
      ·linarith only[M,Q]
      ·linarith only[A,C,B,D,YH,N,G,V,o,F,E,S,M,j]
      ·linarith only[A,C,I,B,D,K,J,G,V,O,F,E,M,l]
      ·rcases h.ucM with P|P|P|P|⟨P,YF⟩|P|P|P
       ·linarith only[M,P]
       ·linarith only[j,P]
       ·linarith only[A,C,K,J,re,V,O,F,E,S,M,R,l,P]
       ·linarith only[A,C,I,B,D,K,J,G,V,O,F,E,M,P]
       ·linarith only[A,C,B,D,K,J,G,re,V,O,F,E,M,YF]
       ·linarith only[A,C,K,J,re,V,O,F,E,S,M,R,l,P]
       ·linarith only[A,C,B,D,K,J,G,re,V,O,F,E,M,P]
       ·linarith only[A,C,I,B,D,K,J,G,V,O,F,E,M,P]
      ·linarith only[A,C,I,B,D,J,re,V,O,F,E,M,YC,l]
      ·rcases h.zero67 with P|P|P|⟨P,YF⟩|P|P|P
       ·linarith only[M,P]
       ·linarith only[j,P]
       ·linarith only[A,C,I,B,D,K,J,G,V,O,F,E,M,P]
       ·linarith only[A,C,J,G,re,V,o,O,hz.hw,F,E,M,R,YF]
       ·linarith only[A,C,J,re,V,o,O,hz.hw,F,E,M,R,l,P]
       ·linarith only[A,C,J,G,re,V,o,O,hz.hw,F,E,M,R,P]
       ·linarith only[A,C,I,B,D,K,J,G,V,O,F,E,M,P]
      ·rcases h.zero67 with P|P|P|⟨P,YF⟩|P|P|P
       ·linarith only[M,P]
       ·linarith only[j,P]
       ·linarith only[A,C,I,B,D,K,J,G,V,O,F,E,M,P]
       ·linarith only[A,C,B,D,K,J,G,re,V,O,F,E,M,YF]
       ·linarith only[A,C,I,B,D,K,J,V,O,F,E,M,l,P]
       ·linarith only[A,C,B,D,K,J,G,re,V,O,F,E,M,P]
       ·linarith only[A,C,I,B,D,K,J,G,V,O,F,E,M,P]
     ·linarith only[I,D,O,az,F,S,R,YD]
    ·linarith only[A,C,I,B,J,av,yn,ya,W,O,F,E,S,M,s]
   ·linarith only[A,C,I,B,D,K,J,N,av,W,O,F,E,x]
   ·rcases h.ucJ with ⟨M,s⟩|⟨M,s⟩|⟨M,s,YJ,d⟩|⟨M,s,YJ,d⟩|⟨M,s,YJ,d⟩|⟨M,s,YJ,d⟩|⟨M,s,YJ,d⟩
    ·linarith only[A,C,I,B,D,K,J,av,W,O,F,E,S,s]
    ·linarith only[A,C,f,U,J,G,un,V,o,W,F,E,S,s]
    ·linarith only[A,C,I,B,D,J,G,un,V,W,O,F,E,d]
    ·rcases h.zero67 with R|R|R|⟨R,YD⟩|R|R|R
     ·linarith only[M,R]
     ·linarith only[s,R]
     ·linarith only[A,C,I,B,J,G,un,V,W,O,F,E,d,R]
     ·rcases step53 i (0) with Q|Q
      ·linarith only[A,C,B,K,J,G,un,V,W,O,F,E,YD,Q]
      ·linarith only[A,C,D,K,J,G,V,o,O,F,E,M,d,Q]
     ·linarith only[A,C,K,J,re,un,V,av,W,O,F,E,d,R]
     ·rcases step53 i (0) with Q|Q
      ·linarith only[A,C,B,K,J,G,un,V,W,O,F,E,R,Q]
      ·linarith only[A,C,B,D,K,J,G,V,o,O,F,E,M,R]
     ·linarith only[A,C,I,B,K,J,G,V,o,O,F,E,M,R]
    ·linarith only[A,C,I,B,J,un,V,o,W,O,F,E,YJ,d]
    ·rcases h.zero67 with R|R|R|⟨R,YD⟩|R|R|R
     ·linarith only[M,R]
     ·linarith only[s,R]
     ·linarith only[A,C,I,D,J,G,un,V,W,O,hz.hw,F,E,R]
     ·rcases h.ucM with Q|Q|Q|Q|⟨Q,j⟩|Q|Q|Q
      ·linarith only[M,Q]
      ·linarith only[s,Q]
      ·linarith only[A,C,U,B,K,J,un,V,W,O,F,E,YD,Q]
      ·linarith only[A,C,I,B,D,K,J,G,V,O,F,E,M,Q]
      ·linarith only[A,C,I,J,G,un,V,o,W,O,hz.hw,F,E,j]
      ·linarith only[A,C,I,J,un,V,o,W,O,hz.hw,F,E,d,Q]
      ·linarith only[A,C,I,J,G,un,V,o,W,O,hz.hw,F,E,Q]
      ·linarith only[A,C,B,D,J,G,un,V,W,O,hz.hw,F,E,Q]
     ·linarith only[A,C,I,J,un,V,o,W,O,hz.hw,F,E,d,R]
     ·linarith only[A,C,I,J,G,un,V,o,W,O,hz.hw,F,E,R]
     ·linarith only[A,C,B,D,J,G,un,V,W,O,hz.hw,F,E,R]
    ·rcases h.vCases with R|⟨R,YD,YR,YQ,YP,YO⟩
     ·rcases h.zero67 with Q|Q|Q|⟨Q,j⟩|Q|Q|Q
      ·linarith only[M,Q]
      ·linarith only[s,Q]
      ·linarith only[A,C,I,B,D,K,J,G,V,O,F,E,M,Q]
      ·linarith only[A,C,B,D,K,J,G,re,V,O,F,E,M,j]
      ·linarith only[A,C,I,B,D,K,J,V,O,F,E,M,d,Q]
      ·linarith only[A,C,B,D,K,J,G,re,V,O,F,E,M,Q]
      ·linarith only[A,C,I,B,D,K,J,G,V,O,F,E,M,Q]
     ·linarith only[A,C,I,U,J,n,un,W,F,E,S,d,R,YD]
  ·have tf:4*(k-r+w)≤ -32:=by omega
   rcases ubS h.q.hp (by decide) (3) with S|S
   ·linarith only[B,o,YL,tf,S]
   ·rcases ubV hb0 (by decide) (-2) with M|M
    ·linarith only[A,C,f,U,J,N,V,uk,o,kz,YL,E,M]
    ·rcases h.cash67 with R|⟨R,YD⟩
     ·rcases h.vCases with Q|⟨Q,j,YC,l,YT,YM⟩
      ·rcases step53 k (0) with P|P
       ·rcases h.ucJ with ⟨YE,g⟩|⟨YE,g⟩|⟨YE,g,YA,YK⟩|⟨YE,g,YA,YK⟩|⟨YE,g,YA,YK⟩|⟨YE,g,YA,YK⟩|⟨YE,g,YA,YK⟩
        ·linarith only[R,YE]
        ·rcases ubS (show (a-a%2)%2=0 by omega) (by decide) (8) with YN|YN
         ·linarith only[A,C,B,YI,YH,N,V,o,E,S,M,R,P]
         ·linarith only[A,C,B,YI,YH,N,V,o,E,S,M,R,P]
        ·linarith only[B,D,YI,YH,tf,P,g,YA]
        ·linarith only[B,D,YI,YH,tf,P,g,YA]
        ·linarith only[B,D,YI,YH,tf,P,g,YA]
        ·linarith only[B,D,YI,YH,tf,P,g,YA]
        ·linarith only[B,D,YI,YH,tf,P,g,YA]
       ·linarith only[A,C,f,U,J,N,V,E,S,M,R,Q,P]
      ·rcases h.neg hz with P|⟨P,YF⟩
       ·linarith only[A,C,U,J,N,n,o,kz,E,tf,Q,YM,P]
       ·linarith only[A,C,U,J,N,n,o,E,tf,Q,YM,P,YF]
     ·rcases h.fix with Q|⟨Q,j,YC⟩
      ·linarith only[R,Q]
      ·linarith only[A,C,f,U,J,N,av,uk,E,S,M,R,j,YC]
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
  rcases cost with ⟨D,B⟩|⟨D,B⟩
  ·rcases hf with F|F
   ·rcases more (by omega) with E|E
    ·linarith only[J,C,I,U,S,A,K,f,R,V,W,N,M,B,F,E]
    ·linarith only[J,C,I,U,S,A,Q,P,N,M,O,D,B,E]
   ·rcases more (by omega) with E|E
    ·linarith only[J,C,I,h.q.hv.1,U,S,A,K,R,V,W,N,M,D,B,E]
    ·linarith only[J,C,I,U,S,A,Q,P,N,M,O,D,B,E]
  ·rcases hf with F|F
   ·linarith only[J,C,I,U,S,A,Q,P,N,M,O,D,B,F]
   ·linarith only[J,C,I,U,S,A,K,f,R,N,M,O,hw,B,F]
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
  have rv:2*v≤r:=by have :=h.q.hv;have :=h.q.hr;by_cases t:v=1<;>[have :=hv t;skip]<;>omega
  obtain ⟨M,nu,lmu,xmu,nuq,rest,eqn⟩:=cost
  rcases h.step W with J|J
  ·specialize eqn J
   simp only[Mode53.spec,ubL,ubM] at eqn
   rcases eqn with ⟨I,O⟩|⟨I,O,S,R⟩|⟨I,O,S,R⟩|⟨I,O,S⟩
   ·rcases nu with F|F
    ·linarith only[E,B,D,j,P,A,C,n,d,o,W,hk,hs,hL,I,O,F]
    ·linarith only[E,B,D,P,A,f,s,W,V,hk,hs,hL,I,O,F]
   ·rcases nu with F|F
    ·linarith only[E,B,D,j,P,A,C,n,d,o,W,hk,hs,I,O,R,F]
    ·linarith only[E,B,D,P,A,f,s,W,V,hk,hs,I,O,R,F]
   ·rcases nu with F|F
    ·linarith only[E,B,D,j,P,A,C,n,d,o,W,hk,hs,I,O,R,F]
    ·rcases step53 k (4) with Q|Q
     ·linarith only[E,j,h.so,A,um,f,W,V,hk,hs,I,O,R,F,Q]
     ·rcases h.cash67 with N|⟨N,YB⟩
      ·rcases h.vCases with K|⟨K,m,l,YG,YF,g⟩
       ·linarith only[E,B,h.b0,h.so,A,f,W,V,hk,I,O,R,F,N,K]
       ·rcases ubS h.q.hp (by decide) (7) with U|U
        ·linarith only[h.q.he.2,h.q.hv.2,W,I,F,K,U]
        ·linarith only[E,D,h.b0,h.so,A,C,V,hk,J,O,R,K,g,U]
      ·rcases h.fix with K|⟨K,m,l⟩
       ·linarith only[N,K]
       ·linarith only[E,B,h.b0,h.so,A,um,W,V,hk,I,O,R,F,N,m]
   ·rcases nu with F|F
    ·linarith only[E,B,D,h.q.hs,P,A,C,f,n,hk,hs,rv,lmu,J,S,F]
    ·rcases uca nuq with Q|⟨Q,YD⟩
     ·linarith only[E,B,D,P,A,f,s,V,hk,hs,J,I,S,F,Q]
     ·rcases h.vCases with N|⟨N,YB,YJ,YI,YH,YA⟩
      ·rcases h.cash67 with K|⟨K,m⟩
       ·rcases ubS (show (a-a%2)%2=0 by omega) (by decide) (0) with U|U
        ·linarith only[E,B,D,h.q.hr,h.q.hs,P,A,f,hk,J,I,S,N,K]
        ·linarith only[E,B,D,P,A,h.limit,f,o,hk,hs,J,I,S,N,K,U]
       ·linarith only[E,B,D,h.q.hr,h.q.hs,P,A,ur,hk,J,I,S,N,K]
      ·rcases ubS h.q.hp (by decide) (0) with K|K
       ·linarith only[h.q.he.2,rv,N,K]
       ·linarith only[E,D,h.b0,h.so,A,C,V,hk,J,I,S,N,YA,K]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,ubL,ubM] at y
   rcases nu with I|I
   ·linarith only[B,D,h.q.hs,P,A,C,un,n,x,hk,hs,rv,lmu,J,y,I]
   ·rcases uca nuq with F|⟨F,YE⟩
    ·linarith only[B,D,P,A,f,s,x,V,hk,hs,lmu,J,y,I,F]
    ·rcases h.vCases with Q|⟨Q,YD,YM,YL,YK,YC⟩
     ·linarith only[B,D,h.q.hr,h.q.hs,P,A,C,ur,x,hk,J,y,I,F,Q]
     ·rcases ubS h.q.hp (by decide) (0) with N|N
      ·linarith only[h.q.he.2,rv,Q,N]
      ·linarith only[D,h.b0,h.so,A,C,x,V,hk,J,y,F,YE,Q,YC,N]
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
  have hw:r+1≤w:=high.hw
  obtain ⟨lm,la,lb⟩:=h.peak high
  obtain ⟨rest,hb2,hb3,one,se⟩:=cost
  rcases h.bucket hg with F|⟨F,YB⟩|⟨F,YB⟩|⟨F,YB⟩
  ·specialize one F
   simp only[Main,Mode53.spec,ubL,ubM] at one
   rcases one with ⟨E,P,M,YH⟩|⟨E,P,M⟩|⟨E,P,M⟩|⟨E,P⟩|⟨E,P,M,YH⟩|⟨E,P,M⟩|⟨E,P,M,_⟩|⟨E,P⟩
   ·linarith only[C,l,YD,S,m,hg,hw,A,E]
   ·linarith only[C,l,YD,S,m,hg,hw,A,E]
   ·linarith only[D,C,S,m,B,R,av,yn,ya,hg,g,hw,A,E,P,M]
   ·rcases h.vCases with O|⟨O,f,YF,d,YR,Yj⟩
    ·rcases ubS h.q.hp (by decide) (14) with N|N
     ·rcases step53 i (0) with Q|Q
      ·linarith only[D,J,C,S,B,x,av,yn,ya,hg,A,la,E,P,N,Q]
      ·linarith only[D,J,C,S,B,x,av,yn,ya,hg,g,A,la,E,P,Q]
     ·rcases ubS (show (a-a%2)%2=0 by omega) (by decide) (0) with Q|Q
      ·linarith only[D,J,I,K,U,B,x,av,ay,A,F,E,P,O,N,Q]
      ·rcases h.cash67 with V|⟨V,YC⟩
       ·linarith only[D,J,I,K,S,m,B,x,F,E,P,O,N,V]
       ·linarith only[D,J,I,K,S,m,B,av,A,F,E,P,O,N,V]
    ·rcases ubS h.q.hp (by decide) (14) with N|N
     ·linarith only[j,hg,A,E,f,d,N]
     ·linarith only[D,J,K,U,B,R,g,A,F,E,P,O,f,Yj,N]
   ·rcases ubS h.q.hp (by decide) (12) with O|O
    ·linarith only[D,C,S,m,B,R,un,av,hg,g,A,E,P,YH,O]
    ·linarith only[D,I,K,S,m,B,x,av,g,A,F,E,P,YH,O]
   ·rcases ubS h.q.hp (by decide) (11) with O|O
    ·rcases h.cash67 with N|⟨N,s⟩
     ·rcases ubS h.q.hp (by decide) (10) with Q|Q
      ·linarith only[j,C,l,YD,S,m,hg,A,E,Q]
      ·rcases h.vCases with V|⟨V,YC,YW,YP,YV,YU⟩
       ·rcases step53 i (0) with n|n
        ·rcases step53 e (0) with o|o
         ·linarith only[C,YD,S,hg,A,la,E,O,n,o]
         ·linarith only[D,J,S,U,B,x,A,la,F,E,M,N,Q,V,o]
        ·rcases h.ueM high with ⟨o,YO⟩|o|⟨o,YO,YN,YS⟩|⟨o,YO,YN,YS⟩
         ·linarith only[N,o]
         ·linarith only[D,J,C,U,B,x,g,A,F,E,M,N,Q,n,o]
         ·linarith only[D,J,C,S,m,B,x,g,F,E,M,N,Q,n]
         ·linarith only[j,C,S,m,hg,A,E,O,YN]
       ·linarith only[j,hg,A,E,O,YC,YP]
     ·rcases h.fix with Q|⟨Q,YA,YJ⟩
      ·linarith only[N,Q]
      ·rcases ubS h.modT (by decide) (0) with V|V
       ·linarith only[j,C,l,S,m,av,hg,A,E,O,N,V]
       ·rcases step53 i (0) with n|n
        ·linarith only[D,J,C,S,B,av,yn,ya,hg,A,la,E,M,O,V,n]
        ·linarith only[D,J,C,S,B,av,yn,ya,hg,g,A,la,E,M,V,n]
    ·rcases h.vCases with N|⟨N,s,YK,YE,Yf,YQ⟩
     ·rcases ubS (show (a-a%2)%2=0 by omega) (by decide) (0) with Q|Q
      ·linarith only[D,J,I,K,U,B,x,av,ay,A,F,E,M,O,N,Q]
      ·rcases h.cash67 with V|⟨V,YC⟩
       ·rcases step53 k (21) with n|n
        ·linarith only[D,J,C,S,m,B,x,g,F,E,M,O,V,n]
        ·linarith only[D,J,I,K,U,B,x,F,E,M,O,N,V,n]
       ·rcases h.uCases with n|⟨n,Ys,YT,Yo,Yn⟩
        ·linarith only[D,J,I,K,S,m,B,F,E,M,O,N,V,n]
        ·rcases ubS h.q.hp (by decide) (12) with o|o
         ·linarith only[D,J,C,S,m,B,um,hg,g,A,E,M,V,YT,o]
         ·linarith only[D,J,I,K,C,S,m,um,A,F,E,M,V,YC,o]
     ·linarith only[D,J,K,U,R,h.pay.floor,g,A,F,E,M,O,N,s,YQ]
   ·rcases h.ubv high with ⟨O,f⟩|⟨O,f,YF,d⟩|⟨O,f,YF,d⟩|⟨O,f,YF,d,YR⟩|⟨O,f,YF,d,YR⟩
    ·rcases h.cash67 with N|⟨N,s⟩
     ·linarith only[O,N]
     ·linarith only[D,I,K,U,av,g,A,W,lm,F,E,P,M,f,s]
    ·rcases ubS h.q.hp (by decide) (10) with N|N
     ·rcases step53 p (53) with Q|Q
      ·linarith only[j,C,l,A,F,E,f,d,N,Q]
      ·linarith only[D,j,C,U,x,yn,ya,hg,W,lm,E,P,M,O,N,Q]
     ·rcases h.vCases with Q|⟨Q,YA,YJ,YM,YL,YI⟩
      ·rcases step53 p (79) with V|V
       ·linarith only[D,U,x,g,A,F,E,P,M,O,f,d,N,Q,V]
       ·linarith only[D,I,K,U,x,A,F,E,P,M,O,f,N,Q,V]
      ·linarith only[D,K,U,R,g,A,F,E,P,M,d,N,Q,YA,YI]
    ·rcases h.ueM high with ⟨N,s⟩|N|⟨N,s,YK,YE⟩|⟨N,s,YK,YE⟩
     ·linarith only[O,N]
     ·rcases h.vCases with Q|⟨Q,YA,YJ,YM,YL,YI⟩
      ·linarith only[D,K,YD,U,x,A,lm,F,E,P,M,O,f,d,Q]
      ·linarith only[j,K,W,YF,N,Q]
     ·rcases h.vCases with Q|⟨Q,YA,YJ,YM,YL,YI⟩
      ·linarith only[D,K,U,x,A,F,E,P,M,O,f,s,YK,YE,Q]
      ·linarith only[s,YA]
     ·rcases ubS h.q.hp (by decide) (12) with Q|Q
      ·rcases h.vCases with V|⟨V,YC,YW,YP,YV,YU⟩
       ·linarith only[D,K,U,x,A,lm,F,E,P,M,O,f,s,YE,V]
       ·linarith only[s,YC]
      ·linarith only[D,K,U,h.pay.floor,x,g,A,high.w5,F,E,P,M,O,f,Q]
    ·rcases h.vCases with N|⟨N,s,YK,YE,Yf,YQ⟩
     ·linarith only[D,I,C,U,x,g,A,lm,F,E,P,M,O,f,d]
     ·linarith only[g,W,f,N,s]
    ·rcases ubS h.q.hp (by decide) (15) with N|N
     ·rcases h.vCases with Q|⟨Q,YA,YJ,YM,YL,YI⟩
      ·linarith only[D,I,C,U,x,g,A,lm,F,E,P,M,O,f,d]
      ·linarith only[g,W,f,Q,YA]
     ·linarith only[D,I,K,U,x,g,A,high.w5,F,E,P,M,O,d,N]
   ·rcases se F E with ⟨O,f⟩|O
    ·simp only at f
     linarith only[D,J,I,C,U,h.pay.floor,x,av,g,A,W,lm,F,E,f]
    ·linarith only[D,J,I,C,U,h.pay.floor,x,av,g,A,W,lm,F,P,O]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,ubL,ubM] at y
   linarith only[J,I,K,S,m,B,R,un,av,A,W,lm,F,YB,y]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,ubL,ubM] at y
   rcases hb3 F with YG|⟨YG,Ym,Yx⟩|YG
   ·linarith only[J,I,K,C,S,m,B,R,un,av,cm,A,F,y,YG]
   ·rcases ubS h.q.hp (by decide) (31) with O|O
    ·linarith only[j,C,l,YD,lm,F,O]
    ·linarith only[I,K,U,B,R,x,av,cm,A,W,lm,F,y,YG,Ym]
   ·linarith only[J,I,C,U,h.pay.floor,x,av,cm,g,A,W,lm,F,y,YG]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,ubL,ubM] at y
   linarith only[J,I,K,S,m,B,R,un,av,A,W,lm,F,YB,y]
end ProximityPrize.SubmissionBinaryLower.ube.ubf
end
namespace ProximityPrize.SubmissionBinaryLower.uga.Frame
open Lean (RArray)
open FQ RationalRows ube.ubf
set_option maxRecDepth 25000
set_option maxHeartbeats 240000000
theorem LF6116 (z:Site74) (pay:∀ (d:Line53),ub6 .f 32 d → 0≤T0 32 z d):F6116 z:=by
 have h:=pay ⟨27914032,27751007,-31432090,7444423,18178763,-25623046,-2077501,0,7954695,45101974,580821,8050600,-13767944,0,1147396,0,305948⟩ ⟨by decide,by decide,by decide,cast76xb148k10⟩
 dsimp only [F6116,holds,coords,R6116,qval,coord]
 norm_num [Line53.total,Line53.offset] at h
 linear_combination (2:ℚ)/1*h
end ProximityPrize.SubmissionBinaryLower.uga.Frame

section
set_option maxHeartbeats 95000000
set_option maxRecDepth 7600
namespace ProximityPrize.SubmissionBinaryLower.ube.ubf
theorem cast76xt639k4:EvenRules53 512 ⟨112017260,74678340,-114472911,32573815,24662766,-57236440,-32702201,4019754,8043243,10,0,-6029625,96208,0,0,0,0⟩:=by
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
  rcases cost with K|K|K
  ·rcases h.vCases with F|⟨F,Q,f,W,YA,x⟩
   ·rcases h.ucJ with ⟨R,I⟩|⟨R,I⟩|⟨R,I,O,m⟩|⟨R,I,O,m⟩|⟨R,I,O,m⟩|⟨R,I,O,m⟩|⟨R,I,O,m⟩
    ·linarith only[B,A,J,E,V,uk,j,S,M,U,K,R]
    ·rcases ubS h.q.hp (by decide) (0) with D|D
     ·linarith only[B,A,J,h.q.hs,E,P,N,j,M,K,D]
     ·linarith only[B,C,A,E,V,P,N,S,K,F,I,D]
    ·rcases ubS h.q.hp (by decide) (0) with D|D
     ·linarith only[C,K,I,O,D]
     ·rcases ubS (show (a-a%2)%2=0 by omega) (by decide) (1) with G|G
      ·linarith only[B,A,E,P,N,S,U,K,F,I,D,G]
      ·linarith only[B,C,A,E,V,P,N,K,F,D,G]
    ·rcases ubS h.q.hp (by decide) (0) with D|D
     ·linarith only[C,K,I,O,D]
     ·rcases ubS (show (a-a%2)%2=0 by omega) (by decide) (1) with G|G
      ·linarith only[B,A,E,P,N,S,U,K,F,I,D,G]
      ·linarith only[B,C,A,E,V,P,N,M,F,D,G]
    ·rcases ubS h.q.hp (by decide) (0) with D|D
     ·linarith only[C,K,I,O,D]
     ·rcases ubS (show (a-a%2)%2=0 by omega) (by decide) (1) with G|G
      ·linarith only[B,A,E,P,N,S,U,K,F,I,D,G]
      ·linarith only[B,C,A,E,V,P,N,K,F,D,G]
    ·rcases ubS h.q.hp (by decide) (0) with D|D
     ·linarith only[C,K,I,O,D]
     ·rcases ubS (show (a-a%2)%2=0 by omega) (by decide) (1) with G|G
      ·linarith only[B,A,E,P,N,S,U,K,F,I,D,G]
      ·linarith only[B,C,A,E,V,P,N,K,F,D,G]
    ·rcases ubS h.q.hp (by decide) (0) with D|D
     ·linarith only[C,K,I,O,D]
     ·rcases ubS (show (a-a%2)%2=0 by omega) (by decide) (1) with G|G
      ·linarith only[B,A,E,P,N,S,U,K,F,I,D,G]
      ·linarith only[B,C,A,E,V,P,N,d,M,F,I,G]
   ·linarith only[B,A,E,V,h.pay.pole.1,j,n,kz,K,F,x]
  ·rcases h.ucJ with ⟨F,Q⟩|⟨F,Q⟩|⟨F,Q,f,W⟩|⟨F,Q,f,W⟩|⟨F,Q,f,W⟩|⟨F,Q,f,W⟩|⟨F,Q,f,W⟩
   ·linarith only[B,L,A,E,l,j,S,M,U,hz.hw,K,F]
   ·linarith only[B,A,E,h.limit,P,N,g,S,n,s,K,Q]
   ·linarith only[B,L,A,J,E,P,N,j,S,M,U,K]
   ·linarith only[B,L,A,J,E,P,N,j,S,M,U,K]
   ·linarith only[B,L,A,J,E,P,N,j,S,M,U,K]
   ·linarith only[B,L,A,J,E,P,N,j,S,M,U,K]
   ·linarith only[B,L,A,J,E,P,N,j,S,M,U,K]
  ·linarith only[B,C,A,E,V,h.pay.pole.1,N,j,n,o,K]
 ·intro k r e w a H G c b v i p T u h lev hb0 K s hw
  norm_num[ubJ] at lev
  subst H
  obtain ⟨n,J,j,Q,N,g,m,f,R,I,W,d,x,o⟩:=h.basics
  have A:=h.pay.pole.1
  have C:=h.q.he.2
  have D:=h.q.hi
  have E:=h.q.hc
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  rcases ubV hb0 (by decide) (0) with L|L
  ·rcases step53 k (1) with F|F
   ·rcases ubV hb0 (by decide) (-1) with B|B
    ·linarith only[E,C,D,h.q.hK,h.bi,h.so,A,J,N,I,K,B]
    ·rcases h.vCases with M|⟨M,V,P,O,U,S⟩
     ·linarith only[E,C,D,h.bi,h.so,J,Q,R,I,K,L,M]
     ·linarith only[F,B,P,O]
   ·rcases ubS h.q.hp (by decide) (0) with B|B
    ·linarith only[E,C,D,h.bi,A,J,N,I,K,L,F,B]
    ·linarith only[E,C,D,h.bi,h.so,A,J,N,I,K,L,B]
  ·linarith only[E,C,D,h.bi,h.so,A,J,N,I,K,hw,L]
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
  have hw:r+1≤w:=high.hw
  obtain ⟨W,la,lb⟩:=h.peak high.toHigh53
  rcases ubV hb0 (by decide) (2) with j|j
  ·linarith only[B,D,F,N,A,P,n,Q,s,o,C,la,j]
  ·rcases h.vCases with I|⟨I,O,l,g,d,R⟩
   ·rcases h.bucket s with E|⟨E,K⟩|⟨E,K⟩|⟨E,K⟩
    ·rcases ubS h.q.hp (by decide) (170) with J|J
     ·linarith only[h.q.hc,B,h.q.ha,F,A,P,S,C,W,j,I,E,J]
     ·linarith only[h.q.hc,B,D,F,A,P,n,C,high.w5,j,I,E,J]
    ·linarith only[B,D,F,N,A,P,S,C,W,la,I,E,K]
    ·rcases ubV hb0 (by decide) (7) with J|J
     ·linarith only[B,D,F,N,A,P,S,Q,C,la,I,E,J]
     ·rcases ubS h.q.hp (by decide) (511) with M|M
      ·linarith only[B,h.q.hv.1,V,h.q.ha,W,E,M]
      ·rcases ubS (show (a-a%2)%2=0 by omega) (by decide) (0) with U|U
       ·rcases step53 e (0) with L|L
        ·linarith only[D,F,N,A,P,S,Q,o,C,W,la,E,L]
        ·linarith only[D,F,A,P,n,Q,C,I,E,J,M,U,L]
       ·rcases ubV hb0 (by decide) (8) with L|L
        ·rcases ubS h.q.hp (by decide) (512) with f|f
         ·linarith only[B,h.q.hv.1,N,A,P,x,Q,C,W,E,U,L,f]
         ·linarith only[B,D,F,N,A,P,n,Q,C,I,E,L,f]
        ·linarith only[B,D,F,A,P,Q,C,high.w5,W,I,E,U,L]
    ·linarith only[B,D,F,N,A,P,S,Q,C,W,la,I,K]
   ·rcases h.bucket s with E|⟨E,K⟩|⟨E,K⟩|⟨E,K⟩
    ·linarith only[h.q.hc,B,D,F,A,S,C,m,j,I,O,R,E]
    ·linarith only[B,D,F,N,A,S,C,m,I,O,R,E,K]
    ·rcases ubV hb0 (by decide) (7) with J|J
     ·linarith only[B,D,V,F,N,A,S,Q,C,O,R,E,J]
     ·rcases ubS h.q.hp (by decide) (512) with M|M
      ·linarith only[B,V,C,m,I,O,E,M]
      ·linarith only[D,V,F,A,S,Q,o,C,O,R,E,J,M]
    ·linarith only[B,D,F,N,A,S,Q,C,m,I,O,R,K]
end ProximityPrize.SubmissionBinaryLower.ube.ubf
end
namespace ProximityPrize.SubmissionBinaryLower.uga.Frame
open Lean (RArray)
open FQ RationalRows ube.ubf
set_option maxRecDepth 25000
set_option maxHeartbeats 240000000
theorem LF6133 (z:Site74) (pay:∀ (d:Line53),ub6 .even 512 d → 0≤T0 512 z d):F6133 z:=by
 have h:=pay ⟨112017260,74678340,-114472911,32573815,24662766,-57236440,-32702201,4019754,8043243,10,0,-6029625,96208,0,0,0,0⟩ ⟨by decide,by decide,by decide,⟨by decide,by decide,cast76xt639k4⟩⟩
 dsimp only [F6133,holds,coords,R6133,qval,coord]
 norm_num [Line53.total,Line53.offset] at h
 linear_combination (2:ℚ)/1*h
end ProximityPrize.SubmissionBinaryLower.uga.Frame

section
set_option maxHeartbeats 95000000
set_option maxRecDepth 7600
namespace ProximityPrize.SubmissionBinaryLower.ube.ubf
theorem cast76xb591k11:EvenRules53 128 ⟨129474489,82216842,-40509953,55847816,40270764,-16294890,-54771017,-4235240,13423575,10863287,0,8470488,120,0,0,0,0⟩:=by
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
  rcases cost with E|E|E
  ·rcases ubS h.q.hp (by decide) (9) with L|L
   ·rcases ubS (show (a-a%2)%2=0 by omega) (by decide) (0) with I|I
    ·linarith only[C,B,O,N,A,P,J,F,hz.hw,E,I]
    ·rcases step53 i (0) with G|G
     ·linarith only[C,B,O,N,A,D,J,K,F,E,I,G]
     ·linarith only[C,B,h.q.hr,O,N,A,D,J,K,M,E,G]
   ·linarith only[C,h.q.he.2,B,h.b0,O,N,A,D,J,K,E,L]
  ·linarith only[C,B,O,N,A,D,J,K,M,F,hz.hw,E]
  ·linarith only[C,h.q.he.2,B,h.q.hK,O,N,A,D,J,K,M,E]
 ·intro k r e w a H G c b v i p T u h lev hb0 D J hw
  norm_num[ubJ] at lev
  subst H
  obtain ⟨I,C,P,N,M,W,Q,O,R,L,F,V,U,S⟩:=h.basics
  have A:=h.pay.pole.1
  have K:=h.q.hv.1
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  rcases ubV hb0 (by decide) (0) with E|E
  ·rcases ubS (show (a-a%2)%2=0 by omega) (by decide) (0) with B|B
   ·linarith only[h.q.hc,K,h.q.hr,h.bi,h.so,A,I,C,D,J,hw,B]
   ·linarith only[h.q.hc,K,h.b0,h.bi,h.so,A,h.limit,I,C,F,D,E,B]
  ·linarith only[h.q.hc,h.q.he.2,K,h.bi,h.so,A,h.limit,C,F,D,J,hw,E]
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
  have hw:r+1≤w:=high.hw
  obtain ⟨P,la,lb⟩:=h.peak R
  rcases ubV hb0 (by decide) (2) with S|S
  ·rcases ubS h.q.hp (by decide) (50) with C|C
   ·linarith only[f,B,h.q.hv.2,h.q.ha,h.b0,N,s,A,S,C]
   ·rcases ubS (show (a-a%2)%2=0 by omega) (by decide) (0) with E|E
    ·linarith only[I,B,h.b0,N,J,M,W,s,Q,A,la,S,E]
    ·linarith only[f,B,F,N,J,M,O,W,s,Q,A,S,E]
  ·rcases h.bucket s with C|⟨C,U⟩|⟨C,U⟩|⟨C,U⟩
   ·rcases h.ubv R with ⟨E,D⟩|⟨E,D,K,L⟩|⟨E,D,K,L⟩|⟨E,D,K,L,n⟩|⟨E,D,K,L,n⟩
    ·linarith only[m,I,j,F,M,O,Q,A,o,P,S,C,E]
    ·linarith only[m,j,F,M,V,O,A,high.w2,P,S,C,D,K]
    ·linarith only[m,j,F,M,V,O,Q,A,o,P,S,C,D]
    ·linarith only[m,I,j,F,M,V,O,Q,A,o,P,S,C]
    ·linarith only[m,I,j,F,M,V,O,Q,A,o,P,S,C]
   ·linarith only[B,h.q.ha,F,N,J,M,O,Q,A,P,la,C,U]
   ·rcases h.ubv R with ⟨E,D⟩|⟨E,D,K,L⟩|⟨E,D,K,L⟩|⟨E,D,K,L,n⟩|⟨E,D,K,L,n⟩
    ·linarith only[I,B,F,N,M,O,W,Q,A,P,la,C,E]
    ·linarith only[B,F,N,M,V,O,W,A,high.w2,P,la,C,D]
    ·linarith only[f,B,F,N,M,V,O,W,A,P,la,C,D]
    ·linarith only[f,B,F,N,M,V,O,W,Q,A,P,C,D]
    ·linarith only[B,h.q.hv.2,F,N,M,V,O,W,Q,A,P,C,D]
   ·linarith only[I,B,F,N,J,M,O,W,Q,A,P,la,U]
end ProximityPrize.SubmissionBinaryLower.ube.ubf
end
namespace ProximityPrize.SubmissionBinaryLower.uga.Frame
open Lean (RArray)
open FQ RationalRows ube.ubf
set_option maxRecDepth 25000
set_option maxHeartbeats 240000000
theorem LF6145 (z:Site74) (pay:∀ (d:Line53),ub6 .even 128 d → 0≤T0 128 z d):F6145 z:=by
 have h:=pay ⟨129474489,82216842,-40509953,55847816,40270764,-16294890,-54771017,-4235240,13423575,10863287,0,8470488,120,0,0,0,0⟩ ⟨by decide,by decide,by decide,⟨by decide,by decide,cast76xb591k11⟩⟩
 dsimp only [F6145,holds,coords,R6145,qval,coord]
 norm_num [Line53.total,Line53.offset] at h
 linear_combination (2:ℚ)/1*h
end ProximityPrize.SubmissionBinaryLower.uga.Frame

section
set_option maxHeartbeats 95000000
set_option maxRecDepth 7600
namespace ProximityPrize.SubmissionBinaryLower.ube.ubf
theorem cast76xu629k64:EvenRules53 32 ⟨23945338,12294182,-40779024,12256247,8133390,-13278865,-11688638,0,2987760,21246234,0,8963254,120,0,0,0,0⟩:=by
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
  rcases cost with L|L|L
  ·rcases h.vCases with I|⟨I,P,YD,YC,o,YB⟩
   ·rcases h.ucJ with ⟨J,F⟩|⟨J,F⟩|⟨J,F,G,R⟩|⟨J,F,G,R⟩|⟨J,F,G,R⟩|⟨J,F,G,R⟩|⟨J,F,G,R⟩
    ·linarith only[B,E,M,g,O,S,f,L,I,J]
    ·rcases ubS h.q.hp (by decide) (0) with C|C
     ·rcases ubS (show (a-a%2)%2=0 by omega) (by decide) (0) with Q|Q
      ·rcases step53 i (0) with N|N
       ·linarith only[B,K,h.q.hr,E,O,W,f,L,C,N]
       ·rcases step53 k (-1) with U|U
        ·linarith only[B,K,h.q.hr,M,A,O,S,L,N,U]
        ·linarith only[B,x,E,A,O,S,L,C,N,U]
      ·rcases step53 i (0) with N|N
       ·linarith only[B,K,E,h.limit,O,W,j,f,L,C,Q,N]
       ·rcases step53 k (-1) with U|U
        ·linarith only[B,K,h.q.hr,M,A,O,S,L,N,U]
        ·linarith only[B,x,E,A,O,S,L,C,N,U]
     ·rcases ubS (show (a-a%2)%2=0 by omega) (by decide) (2) with Q|Q
      ·linarith only[B,E,M,O,W,s,S,f,I,F,C,Q]
      ·rcases ubS (show (a-a%2)%2=0 by omega) (by decide) (3) with N|N
       ·linarith only[B,D,E,M,O,W,S,L,I,C]
       ·linarith only[B,D,E,M,h.limit,O,W,j,S,L,I,N]
    ·rcases ubS h.q.hp (by decide) (0) with C|C
     ·linarith only[D,L,F,G,C]
     ·linarith only[B,D,E,M,O,W,S,L,I,C]
    ·rcases ubS h.q.hp (by decide) (0) with C|C
     ·linarith only[D,L,F,G,C]
     ·linarith only[B,D,E,M,O,W,S,L,I,C]
    ·rcases ubS h.q.hp (by decide) (0) with C|C
     ·linarith only[D,L,F,G,C]
     ·linarith only[B,D,E,M,O,W,S,L,I,C]
    ·rcases ubS h.q.hp (by decide) (0) with C|C
     ·linarith only[D,L,F,G,C]
     ·linarith only[B,D,E,M,O,W,S,L,I,C]
    ·rcases ubS (show (a-a%2)%2=0 by omega) (by decide) (1) with C|C
     ·rcases ubS h.q.hp (by decide) (0) with Q|Q
      ·linarith only[D,L,F,G,Q]
      ·linarith only[B,E,M,O,W,s,l,L,I,G,C,Q]
     ·linarith only[B,D,K,E,M,O,W,j,S,L,F,C]
   ·rcases h.ucJ with ⟨J,F⟩|⟨J,F⟩|⟨J,F,G,R⟩|⟨J,F,G,R⟩|⟨J,F,G,R⟩|⟨J,F,G,R⟩|⟨J,F,G,R⟩
    ·linarith only[o,J]
    ·linarith only[B,d,V,E,A,O,m,L,I,P,F]
    ·rcases ubS (show (a-a%2)%2=0 by omega) (by decide) (0) with C|C
     ·linarith only[B,V,E,A,O,S,n,L,I,P,G]
     ·linarith only[j,P,C]
    ·rcases ubS (show (a-a%2)%2=0 by omega) (by decide) (0) with C|C
     ·linarith only[B,d,V,E,A,O,m,n,I,P,G]
     ·linarith only[j,P,C]
    ·rcases ubS (show (a-a%2)%2=0 by omega) (by decide) (0) with C|C
     ·linarith only[B,V,E,A,O,S,n,L,I,P,G]
     ·linarith only[j,P,C]
    ·rcases ubS (show (a-a%2)%2=0 by omega) (by decide) (0) with C|C
     ·linarith only[B,V,E,A,O,S,n,L,I,P,G]
     ·linarith only[j,P,C]
    ·rcases ubS (show (a-a%2)%2=0 by omega) (by decide) (0) with C|C
     ·linarith only[B,d,V,E,A,O,m,n,I,P,G]
     ·linarith only[j,P,C]
  ·linarith only[B,K,x,E,M,A,O,f,hz.hw,L]
  ·linarith only[B,D,K,E,M,A,O,S,n,L]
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
  rcases ubV hb0 (by decide) (0) with L|L
  ·rcases h.vCases with K|⟨K,P,O,N,m,j⟩
   ·rcases step53 k (0) with D|D
    ·rcases step53 i (0) with C|C
     ·rcases ubS (show (a-a%2)%2=0 by omega) (by decide) (0) with E|E
      ·linarith only[B,W,V,h.q.hr,h.b0,Q,A,F,I,D,C]
      ·linarith only[B,W,V,h.b0,Q,A,h.limit,F,S,I,D,C,E]
     ·linarith only[B,V,R,Q,A,f,F,I,M,L,C]
    ·linarith only[B,W,J,R,Q,A,F,I,L,K,D]
   ·rcases ubS (show (a-a%2)%2=0 by omega) (by decide) (0) with D|D
    ·rcases step53 k (1) with C|C
     ·linarith only[B,J,U,R,A,F,I,M,O,N,C]
     ·rcases ubS h.q.hp (by decide) (0) with E|E
      ·linarith only[B,J,U,R,A,F,I,M,L,C,E]
      ·linarith only[B,J,R,Q,A,F,I,M,L,K,E]
    ·linarith only[S,P,D]
  ·linarith only[B,J,U,R,Q,A,F,I,M,hw,L]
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
  have hw:r+1≤w:=high.hw
  obtain ⟨d,la,lb⟩:=h.peak high.toHigh53
  rcases ubV hb0 (by decide) (2) with S|S
  ·rcases ubS (show (a-a%2)%2=0 by omega) (by decide) (0) with I|I
   ·rcases ubS h.q.hp (by decide) (12) with F|F
    ·linarith only[R,h.q.ha,f,A,P,o,x,U,B,la,S,F]
    ·rcases h.vCases with O|⟨O,YH,YG,YF,YE,YD⟩
     ·rcases step53 k (19) with Q|Q
      ·linarith only[C,R,h.b0,f,A,P,o,x,U,F,Q]
      ·linarith only[C,J,E,f,A,P,g,o,B,S,I,O,Q]
     ·linarith only[J,E,f,A,P,o,x,U,S,F,O]
   ·rcases h.vCases with F|⟨F,j,YC,YB,YA,l⟩
    ·linarith only[C,R,E,f,A,P,s,o,x,U,B,S,I]
    ·linarith only[s,I,j]
  ·rcases h.bucket x with I|⟨I,m⟩|⟨I,m⟩|⟨I,m⟩
   ·rcases h.vCases with F|⟨F,j,YC,YB,YA,l⟩
    ·rcases ubS h.q.hp (by decide) (11) with O|O
     ·rcases ubS (show (a-a%2)%2=0 by omega) (by decide) (1) with Q|Q
      ·rcases step53 i (0) with N|N
       ·rcases V (0) J C A with L|L|L
        ·rcases ubS h.q.hp (by decide) (10) with M|M
         ·linarith only[h.q.he.2,h.q.ha,x,d,N,M]
         ·rcases ubS (show (a-a%2)%2=0 by omega) (by decide) (0) with W|W
          ·linarith only[D,C,h.b0,E,A,P,g,B,S,I,F,M,W]
          ·linarith only[D,E,P,s,B,d,S,I,F,O,N,L,W]
        ·rcases ubS h.q.hp (by decide) (10) with M|M
         ·linarith only[h.q.he.2,h.q.ha,x,d,N,M]
         ·linarith only[D,C,h.b0,E,A,P,av,B,S,I,L,M]
        ·linarith only[g,Q,L]
       ·linarith only[D,h.q.hv.2,E,A,P,g,U,B,d,S,I,Q,N]
      ·linarith only[D,E,A,P,s,U,K,d,S,I,F,O,Q]
     ·rcases V (10) J C A with Q|Q|Q
      ·rcases ubS (show (a-a%2)%2=0 by omega) (by decide) (3) with N|N
       ·rcases step53 i (0) with L|L
        ·linarith only[D,C,E,P,K,S,I,F,O,Q,L]
        ·linarith only[D,R,E,A,P,g,U,B,S,I,O,N,L]
       ·linarith only[D,E,A,P,s,U,B,K,S,I,F,Q,N]
      ·rcases V (1) J C A with N|N|N
       ·rcases ubS (show (a-a%2)%2=0 by omega) (by decide) (3) with L|L
        ·rcases ubS (show (a-a%2)%2=0 by omega) (by decide) (2) with M|M
         ·linarith only[D,E,A,P,g,U,B,S,I,F,O,N,M]
         ·rcases step53 i (0) with W|W
          ·linarith only[D,C,E,P,s,B,K,S,I,F,N,M,W]
          ·linarith only[D,R,E,A,P,g,U,B,S,I,O,L,W]
        ·linarith only[D,E,A,P,s,U,B,K,S,I,F,N,L]
       ·linarith only[D,C,J,E,A,P,B,S,I,F,O,N]
       ·rcases ubS h.q.hp (by decide) (12) with L|L
        ·linarith only[h.q.he.2,R,h.q.hv.2,x,B,K,N,L]
        ·rcases V (2) J C A with M|M|M
         ·linarith only[D,E,A,P,U,K,S,I,F,L,M]
         ·linarith only[D,C,J,E,A,P,B,S,I,F,L,M]
         ·linarith only[D,C,E,A,P,U,B,K,S,I,F,M]
      ·linarith only[D,C,E,f,A,P,U,B,K,I,F,Q]
    ·linarith only[D,J,E,A,P,U,B,n,S,I,F,j]
   ·rcases ubV hb0 (by decide) (5) with F|F
    ·linarith only[C,R,E,f,A,P,yn,s,U,B,I,m,F]
    ·linarith only[J,h.q.hv.2,E,A,P,U,n,K,I,m,F]
   ·rcases h.vCases with F|⟨F,j,YC,YB,YA,l⟩
    ·linarith only[C,E,f,A,P,o,U,B,n,d,I,F]
    ·rcases ubV hb0 (by decide) (7) with O|O
     ·linarith only[J,E,f,A,P,o,U,B,I,F,j,O]
     ·linarith only[J,E,A,P,o,U,B,n,I,F,j,O]
   ·linarith only[C,J,E,f,A,P,o,U,B,n,d,m]
end ProximityPrize.SubmissionBinaryLower.ube.ubf
end
namespace ProximityPrize.SubmissionBinaryLower.uga.Frame
open Lean (RArray)
open FQ RationalRows ube.ubf
set_option maxRecDepth 25000
set_option maxHeartbeats 240000000
theorem LF6151 (z:Site74) (pay:∀ (d:Line53),ub6 .even 32 d → 0≤T0 32 z d):F6151 z:=by
 have h:=pay ⟨23945338,12294182,-40779024,12256247,8133390,-13278865,-11688638,0,2987760,21246234,0,8963254,120,0,0,0,0⟩ ⟨by decide,by decide,by decide,⟨by decide,by decide,cast76xu629k64⟩⟩
 dsimp only [F6151,holds,coords,R6151,qval,coord]
 norm_num [Line53.total,Line53.offset] at h
 linear_combination (2:ℚ)/1*h
end ProximityPrize.SubmissionBinaryLower.uga.Frame

section
set_option maxHeartbeats 95000000
set_option maxRecDepth 7600
namespace ProximityPrize.SubmissionBinaryLower.ube.ubf
theorem cast76xa1147k0:MixRules62 .aux 512 ⟨163554027,155528756,-245700226,57958453,64891785,-122850098,-16583869,0,47452006,368550379,0,28526331,-53486578,15156711,3396994,0,283092⟩ 2490058:=by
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
  rcases cost with ⟨A,D,YB,O⟩|⟨A,D⟩|⟨A,D⟩|⟨A,D⟩|⟨A,D⟩
  ·rcases uqn (mix) A (by decide) with ⟨W,K,j,R⟩|⟨W,K,j,R,YA⟩
   ·rcases h.vCases with G|⟨G,l,YH,YG,YF,YE⟩
    ·rcases h.ucJ with ⟨S,Q⟩|⟨S,Q⟩|⟨S,Q,U,o⟩|⟨S,Q,U,o⟩|⟨S,Q,U,o⟩|⟨S,Q,U,o⟩|⟨S,Q,U,o⟩
     ·linarith only[C,E,h.q.hs,I,J,f,ue,P,A,D,O,R,G,S]
     ·rcases step53 i (0) with g|g
      ·linarith only[C,h.q.hs,h.b0,I,J,re,f,s,P,A,D,O,R,G]
      ·rcases step53 k (-1) with d|d
       ·linarith only[C,m,n,h.b0,h.so,J,B,uk,ez,D,O,R,g,d]
       ·linarith only[C,m,n,I,J,f,s,ez,A,D,O,R,g,d]
     ·linarith only[C,N,E,I,J,f,s,P,A,D,O,R,G,Q,U]
     ·linarith only[C,N,E,I,J,f,s,P,A,D,O,R,G,Q,U]
     ·linarith only[C,N,E,I,J,f,s,P,A,D,O,R,G,Q,U]
     ·linarith only[C,N,E,I,J,f,s,P,A,D,O,R,G,Q,U]
     ·linarith only[C,N,E,I,J,f,s,P,A,D,O,R,G,Q,U]
    ·linarith only[C,E,I,J,B,f,ez,V,kz,A,D,O,R,G]
   ·linarith only[C,E,I,B,f,ue,V,P,kz,A,D,O,R,YA]
  ·rcases uhz (mix) A (by decide) with ⟨W,K⟩|⟨W,K,j⟩
   ·rcases h.noGPay with G|⟨G,l⟩|G
    ·linarith only[F,h.q.hv.1,m,h.b0,h.so,az,hz.hw,A,G]
    ·linarith only[C,M,F,E,n,I,J,f,V,P,A,D,K,G]
    ·rcases h.vCases with S|⟨S,Q,U,o,YD,YC⟩
     ·linarith only[C,M,F,E,I,J,B,ue,P,A,D,K,S]
     ·linarith only[C,M,F,E,I,J,B,f,V,P,A,D,K,S]
   ·linarith only[C,M,F,E,n,I,B,f,V,P,A,D,K,j]
  ·obtain ⟨W,K⟩:=ugc (mix) A (by decide)
   rcases h.noGPay with G|⟨G,l⟩|G
   ·linarith only[F,h.q.hv.1,m,h.b0,h.so,az,hz.hw,A,G]
   ·linarith only[C,M,F,E,n,I,J,f,V,P,A,D,K,G]
   ·linarith only[C,M,F,E,I,J,B,f,ue,V,P,A,D,K]
  ·obtain ⟨W,K⟩:=ugT (mix) A (by decide)
   rcases h.noGPay with G|⟨G,l⟩|G
   ·linarith only[F,h.q.hv.1,m,h.b0,h.so,az,hz.hw,A,G]
   ·linarith only[C,M,F,E,n,I,J,f,V,P,A,D,K,G]
   ·linarith only[C,M,F,E,I,J,B,f,ue,V,P,A,D,K]
  ·rcases uqo (mix) A (by decide) with ⟨W,K,j⟩|⟨W,K,j⟩|⟨W,K⟩
   ·linarith only[C,M,N,E,I,J,B,s,ez,kz,x,A,D,j]
   ·linarith only[C,M,N,E,I,B,s,ez,kz,x,A,D,K,j]
   ·linarith only[C,M,N,E,I,J,B,s,ez,kz,x,D,W,K]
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
  rcases cost with ⟨B,D⟩|⟨B,D⟩|⟨B,D,M⟩|⟨B,D,M⟩|⟨B,D⟩
  ·rcases ulh (ucN mix hp) B (by decide) with ⟨J,F⟩|⟨J,F,N⟩
   ·rcases hf with K|K
    ·linarith only[I,C,E,V,U,O,A,S,j,R,P,Q,D,F,K]
    ·linarith only[I,C,E,V,U,O,A,W,f,R,P,Q,B,D,F,K]
   ·rcases hf with K|K
    ·linarith only[I,C,E,V,U,O,A,S,R,P,Q,D,J,N,K]
    ·linarith only[I,C,E,V,U,O,A,W,f,R,P,Q,B,D,N,K]
  ·obtain ⟨J,F,N⟩:=uet (ucN mix hp) B (by decide)
   linarith only[I,C,E,V,U,O,A,S,R,P,Q,gr,B,D,N]
  ·rcases umh (ucN mix hp) B (by decide) with ⟨J,F,N⟩|⟨J,F⟩
   ·linarith only[C,E,V,U,O,A,S,R,P,Q,gr,B,M,F,N]
   ·linarith only[I,C,E,h.bi,O,A,S,R,P,Q,hw,gr,M,J,F]
  ·obtain ⟨J,F⟩:=uqh (ucN mix hp) B (by decide)
   linarith only[I,C,E,h.bi,O,A,S,R,P,Q,hw,gr,B,M,F]
  ·obtain ⟨J,F⟩:=uqi (ucN mix hp) B (by decide)
   linarith only[I,C,E,h.bi,O,A,S,R,P,Q,hw,gr,B,D,F]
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
  have rv:2*v≤r:=by have :=h.q.hv;have :=S;by_cases t:v=1<;>[have :=hv t;skip]<;>omega
  obtain ⟨M,nu,lmu,xmu,nuq,rest,eqn⟩:=cost
  obtain ⟨R,nu2,lmu2,xmu2,nuq2,rest2,eqn2⟩:=mix
  obtain ⟨U67,nu,lmu,xmu,nuq,um67,ur67⟩:=uq7 nu lmu xmu nuq nu2 lmu2 xmu2 nuq2
  rcases h.step Q with F|F
  ·specialize eqn F
   simp only[Mode53.spec,ubL,ubM] at eqn
   specialize eqn2 F
   simp only[ubq,auxSpec] at eqn2
   rcases u1e eqn eqn2 um67 ur67 (by decide) with ⟨⟨wx0,wx1⟩,⟨wx2,wx3⟩⟩|⟨⟨wx0,wx1,wx2,wx3⟩,⟨wx4,wx5,wx6,wx7⟩⟩|⟨⟨wx0,wx1,wx2,wx3⟩,⟨wx4,wx5,wx6,wx7⟩⟩|⟨⟨wx0,wx1,wx2⟩,⟨wx3,wx4,wx5⟩⟩
   ·rcases nu with E|E
    ·rcases ubS h.q.hp (by decide) (268) with N|N
     ·linarith only[D,h.q.hv.1,K,J,I,A,P,V,W,Q,O,hk,hL,wx0,wx1,wx3,E,N]
     ·linarith only[D,B,C,K,J,I,A,P,O,hk,hL,F,wx1,wx3,N]
    ·linarith only[D,B,C,K,J,I,A,P,Q,O,hk,hL,wx0,wx1,wx3,E]
   ·rcases nu with E|E
    ·linarith only[D,B,C,K,J,I,A,P,V,W,Q,O,hk,wx0,wx1,wx3,wx7,E]
    ·linarith only[D,B,C,K,J,I,A,P,Q,O,hk,wx0,wx1,wx3,wx7,E]
   ·rcases nu with E|E
    ·linarith only[D,B,C,K,J,I,A,P,V,W,Q,O,hk,wx0,wx1,wx3,wx7,E]
    ·rcases step53 k (85) with N|N
     ·linarith only[D,h.q.hv.1,K,J,I,A,P,Q,O,hk,wx0,wx1,wx3,wx7,E,N]
     ·linarith only[D,B,C,h.bi,I,A,P,Q,O,hk,wx0,wx1,wx3,wx7,E,N]
   ·rcases nu with E|E
    ·linarith only[D,B,C,S,K,J,I,A,m,f,O,hk,lmu,F,wx2,wx5,E]
    ·linarith only[D,B,C,S,K,J,I,A,f,O,hk,F,wx0,wx2,wx5]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,ubL,ubM] at y
   have y2:=rest2 (by omega)
   simp only[ubq,auxSpec] at y2
   have y71:-1536+3*U67≤yT:=by linarith only[y,um67]
   have w71:-2048+2*U67≤yW:=by linarith only[y2,ur67]
   rcases nu with U|U
   ·linarith only[B,C,S,K,J,I,A,n,m,j,O,hs,lmu,F,y71,w71,U]
   ·linarith only[B,C,S,K,J,I,A,f,j,O,hk,lmu,F,y71,w71,U]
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
  have hw:r+1≤w:=high.hw
  obtain ⟨lm,la,lb⟩:=h.peak high
  obtain ⟨rest,hb2,hb3,one,se⟩:=cost
  rcases h.bucket g with F|⟨F,x⟩|⟨F,x⟩|⟨F,x⟩
  ·specialize one F
   simp only[Main,Mode53.spec,ubL,ubM] at one
   have extra:=mainY F
   simp only[Main,ubq,auxSpec] at extra
   rcases one with ⟨A,I,J,YA⟩|⟨A,I,J⟩|⟨A,I,J⟩|⟨A,I⟩|⟨A,I,J,YA⟩|⟨A,I,J⟩|⟨A,I,J,_⟩|⟨A,I⟩
   ·obtain ⟨s,j,P,YC⟩:=compatibleMain67x0 (extra) A (by decide)
    linarith only[M,h.q.hv.2,h.q.ha,V,n,g,hw,C,A]
   ·obtain ⟨s,j,P⟩:=compatibleMain67x1 (extra) A (by decide)
    linarith only[M,h.q.hv.2,h.q.ha,V,n,g,hw,C,A]
   ·obtain ⟨s,j,P⟩:=uqj (extra) A (by decide)
    linarith only[D,M,V,n,N,B,av,g,m,hw,C,la,A,I,J,P]
   ·obtain ⟨s,j⟩:=uqk (extra) A (by decide)
    rcases ubS h.q.hp (by decide) (230) with R|R
    ·linarith only[D,O,M,V,N,B,d,av,g,m,C,la,A,I,j,R]
    ·linarith only[D,O,E,K,V,n,N,B,o,m,F,A,I,j,R]
   ·obtain ⟨s,j,P,YC⟩:=uql (extra) A (by decide)
    linarith only[D,E,K,V,n,N,B,av,g,m,C,la,A,I,YA,YC]
   ·obtain ⟨s,j,P⟩:=uqm (extra) A (by decide)
    rcases ubS h.q.hp (by decide) (179) with R|R
    ·rcases step53 i (0) with Q|Q
     ·rcases step53 e (0) with S|S
      ·linarith only[M,h.q.ha,V,n,g,C,A,R,Q,S]
      ·linarith only[D,O,V,N,B,d,av,g,C,la,A,J,P,R,Q,S]
     ·rcases ubS h.q.hp (by decide) (178) with S|S
      ·linarith only[h.q.he.2,M,h.q.hv.2,h.q.ha,V,n,g,C,A,S]
      ·linarith only[D,O,M,V,n,N,d,o,m,F,A,J,P,Q,S]
    ·rcases ubS (show (a-a%2)%2=0 by omega) (by decide) (0) with Q|Q
     ·linarith only[D,O,E,K,f,N,B,o,ay,m,C,F,A,J,P,R,Q]
     ·rcases step53 k (333) with S|S
      ·linarith only[D,O,M,V,n,N,d,o,m,F,A,J,P,R,S]
      ·linarith only[D,O,E,K,f,N,B,o,m,F,A,J,P,R,S]
   ·obtain ⟨s,j,P,_⟩:=uiO (extra) A (by decide)
    rcases h.ubv high with ⟨R,W⟩|⟨R,W,l,YB⟩|⟨R,W,l,YB⟩|⟨R,W,l,YB,YD⟩|⟨R,W,l,YB,YD⟩
    ·linarith only[D,E,K,f,N,av,m,C,U,lm,F,A,I,J,P,R]
    ·rcases ubS h.q.hp (by decide) (170) with Q|Q
     ·linarith only[D,M,f,N,d,o,yn,ya,g,m,U,lm,A,I,J,P,Q]
     ·rcases ubS (show (a-a%2)%2=0 by omega) (by decide) (0) with S|S
      ·linarith only[D,E,K,f,N,d,o,m,C,F,A,I,J,P,W,Q]
      ·linarith only[D,K,f,N,d,o,ya,m,C,F,A,I,J,P,W,l,S]
    ·linarith only[D,K,f,N,d,o,m,U,high.w5,F,A,I,J,P,W]
    ·rcases ubS h.q.hp (by decide) (171) with Q|Q
     ·linarith only[D,M,f,N,d,o,g,m,C,lm,A,I,J,P,W,Q]
     ·linarith only[D,E,K,f,N,d,o,m,high.w5,F,A,I,J,P,Q]
    ·rcases ubS h.q.hp (by decide) (171) with Q|Q
     ·linarith only[D,M,f,N,d,o,g,m,C,lm,A,I,J,P,W,Q]
     ·linarith only[D,E,K,f,N,d,o,m,high.w5,F,A,I,J,P,Q]
   ·obtain ⟨s,j⟩:=ued (extra) A (by decide)
    rcases se F A with ⟨R,W⟩|R
    ·simp only at W
     linarith only[D,O,E,K,f,N,B,o,m,C,U,lm,F,A,j,W]
    ·linarith only[D,O,E,K,f,N,B,o,m,C,U,lm,F,I,j,R]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,ubL,ubM] at y
   have y2:=restY (by omega)
   simp only[ubq,auxSpec] at y2
   linarith only[O,E,K,V,n,N,B,av,m,C,U,la,F,x,y,y2]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,ubL,ubM] at y
   have y2:=restY (by omega)
   simp only[ubq,auxSpec] at y2
   linarith only[O,E,K,V,n,N,B,av,cm,m,C,U,la,F,y,y2]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,ubL,ubM] at y
   have y2:=restY (by omega)
   simp only[ubq,auxSpec] at y2
   linarith only[O,E,K,V,n,N,B,av,yn,ya,m,C,U,F,x,y,y2]
end ProximityPrize.SubmissionBinaryLower.ube.ubf
end
namespace ProximityPrize.SubmissionBinaryLower.uga.Frame
open Lean (RArray)
open FQ RationalRows ube.ubf
set_option maxRecDepth 25000
set_option maxHeartbeats 240000000
theorem LF6171 (z:Site74) (pay:∀ (d:Line53) (C:ℤ),udV .aux 512 d C → 0≤T0 512 z d+C*z.mix):F6171 z:=by
 have h:=pay ⟨163554027,155528756,-245700226,57958453,64891785,-122850098,-16583869,0,47452006,368550379,0,28526331,-53486578,15156711,3396994,0,283092⟩ (2490058) ⟨by decide,by decide,by decide,cast76xa1147k0⟩
 dsimp only [F6171,holds,coords,R6171,qval,coord]
 norm_num [Line53.total,Line53.offset] at h
 linear_combination (2:ℚ)/1*h
end ProximityPrize.SubmissionBinaryLower.uga.Frame

section
set_option maxHeartbeats 95000000
set_option maxRecDepth 7600
namespace ProximityPrize.SubmissionBinaryLower.ube.ubf
theorem cast76xt472k0:Rules53 .p 32 ⟨500,500,20,45,70,25,-2,0,10,-54304744,0,0,1697144,0,0,0,0⟩:=by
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
  rcases cost with ⟨A,D,G,N⟩|⟨A,D,G,N,Q⟩|⟨A,D⟩|⟨A,D,G⟩|⟨A,D⟩|⟨A,D,G⟩|⟨A,D,G⟩|⟨A,D⟩
  ·linarith only[F,C,E,B,J,h.q.hs,M,I]
  ·linarith only[F,C,E,B,J,h.q.hs,M,I]
  ·linarith only[F,C,E,B,J,M,K,A]
  ·linarith only[F,C,E,B,J,M,K,A]
  ·linarith only[F,C,E,B,J,M,K,A]
  ·linarith only[F,C,E,B,O,P,I,A]
  ·linarith only[F,C,E,B,O,P,I,A]
  ·linarith only[F,C,E,B,O,P,I,A]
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
theorem LF6184 (z:Site74) (pay:∀ (d:Line53),ub6 .p 32 d → 0≤T0 32 z d):F6184 z:=by
 have h:=pay ⟨500,500,20,45,70,25,-2,0,10,-54304744,0,0,1697144,0,0,0,0⟩ ⟨by decide,by decide,by decide,cast76xt472k0⟩
 dsimp only [F6184,holds,coords,R6184,qval,coord]
 norm_num [Line53.total,Line53.offset] at h
 linear_combination (2:ℚ)/1*h
end ProximityPrize.SubmissionBinaryLower.uga.Frame

section
set_option maxHeartbeats 95000000
set_option maxRecDepth 7600
namespace ProximityPrize.SubmissionBinaryLower.ube.ubf
theorem cast76xb486k10:Rules53 .p 512 ⟨87685102,87685102,-95070155,23780063,53413035,-77192957,-20062285,0,4000000010,154385975,1409826,16675344,-25846346,22630,1125630,1949725,2582462⟩:=by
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
  rcases cost with ⟨A,C,O,m⟩|⟨A,C,O,m,YB⟩|⟨A,C⟩|⟨A,C,O⟩|⟨A,C⟩|⟨A,C,O⟩|⟨A,C,O⟩|⟨A,C⟩
  ·rcases h.vCases with I|⟨I,j,l,f,YJ,YI⟩
   ·rcases ubS h.q.hp (by decide) (0) with U|U
    ·rcases ubS (show (a-a%2)%2=0 by omega) (by decide) (0) with S|S
     ·rcases h.ucJ with ⟨d,W⟩|⟨d,W⟩|⟨d,W,s,YA⟩|⟨d,W,s,YA⟩|⟨d,W,s,YA⟩|⟨d,W,s,YA⟩|⟨d,W,s,YA⟩
      ·linarith only[B,J,D,K,G,re,V,Q,g,A,C,O,m,d]
      ·linarith only[B,J,K,G,re,x,Q,g,A,C,O,m,I,d]
      ·linarith only[P,A,U,W,s]
      ·linarith only[P,A,U,W,s]
      ·linarith only[P,A,U,W,s]
      ·linarith only[P,A,U,W,s]
      ·linarith only[P,A,U,W,s]
     ·linarith only[B,J,D,K,G,N,R,re,ya,V,Q,A,C,O,m,S]
    ·linarith only[B,P,J,h.b0,h.so,K,G,x,V,Q,C,O,m,I,U]
   ·rcases ubS (show (a-a%2)%2=0 by omega) (by decide) (0) with U|U
    ·linarith only[B,J,K,G,N,un,ez,V,kz,A,C,O,m,I]
    ·linarith only[ya,j,U]
  ·linarith only[B,J,G,N,un,ue,V,Q,g,A,C,O,m,YB]
  ·rcases h.ucJ with ⟨I,j⟩|⟨I,j⟩|⟨I,j,l,f⟩|⟨I,j,l,f⟩|⟨I,j,l,f⟩|⟨I,j,l,f⟩|⟨I,j,l,f⟩
   ·linarith only[B,E,F,M,D,o,n,K,h.pay.floor,av,V,Q,A,C,j]
   ·linarith only[B,E,F,J,K,R,x,uv,rb,ez,V,A,C,I,j]
   ·linarith only[B,E,F,M,D,o,n,K,R,x,Q,A,C,I,f]
   ·linarith only[B,E,F,P,J,D,K,R,un,x,V,Q,A,C,f]
   ·linarith only[B,E,F,D,n,K,re,x,ez,Q,A,C,I,l,f]
   ·rcases h.vCases with U|⟨U,YD,YH,YG,YF,YE⟩
    ·rcases h.zero67 with S|S|S|⟨S,YC⟩|S|S|S
     ·linarith only[I,S]
     ·linarith only[j,S]
     ·linarith only[B,E,F,M,D,o,n,K,R,x,Q,A,C,I,S]
     ·linarith only[B,E,F,D,n,K,R,x,ez,Q,A,C,I,S,YC]
     ·linarith only[B,E,F,M,D,o,n,K,x,Q,A,C,I,f,S]
     ·linarith only[B,E,F,M,D,o,n,K,R,x,Q,A,C,I,S]
     ·linarith only[B,E,F,M,D,o,n,K,R,x,Q,A,C,I,S]
    ·linarith only[B,E,F,M,J,K,N,un,V,A,C,l,f,U,YD]
   ·linarith only[B,E,F,P,J,K,R,un,x,ez,V,Q,A,C,f]
  ·linarith only[B,E,F,M,D,um,x,rb,ez,V,Q,A,C,O]
  ·linarith only[B,E,F,M,D,K,um,x,rb,ez,V,Q,A,C]
  ·linarith only[B,E,J,h.b0,h.so,K,G,N,x,uk,ez,g,A,C,O]
  ·linarith only[B,E,F,J,h.b0,h.so,G,N,x,uk,ez,g,A,C,O]
  ·rcases ubS h.q.hp (by decide) (127) with I|I
   ·linarith only[D,ez,g,A,I]
   ·linarith only[B,E,F,J,h.b0,h.so,K,G,x,uk,ez,kz,g,C,I]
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
  rcases ucN cost hp with ⟨B,A⟩|⟨B,A,C⟩|⟨B,A,C⟩|⟨B,A⟩
  ·rcases hf with K|K
   ·linarith only[Q,J,F,I,h.b0,h.so,h.cz,D,E,O,W,N,M,P,A,K]
   ·linarith only[Q,J,F,I,h.q.hv.1,h.b0,h.so,h.cz,D,E,S,U,V,N,M,B,A,K]
  ·linarith only[Q,J,F,I,h.b0,h.so,h.cz,D,O,R,N,M,P,gr,A,C]
  ·linarith only[J,F,I,h.b0,h.cz,D,O,R,N,M,P,ef,gr,B,A,C]
  ·linarith only[Q,J,I,h.cz,E,h.pay.floor,O,S,N,M,P,hw,gr,her,B,A]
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
  have rv:2*v≤r:=by have :=h.q.hv;have :=h.q.hr;by_cases t:v=1<;>[have :=hv t;skip]<;>omega
  obtain ⟨M,nu,lmu,xmu,nuq,rest,eqn⟩:=cost
  rcases h.step U with K|K
  ·specialize eqn K
   simp only[Mode53.spec,ubL,ubM] at eqn
   rcases eqn with ⟨F,J⟩|⟨F,J,N,R⟩|⟨F,J,N,R⟩|⟨F,J,N⟩
   ·rcases nu with E|E
    ·linarith only[I,C,D,S,Q,O,P,A,B,m,V,W,U,hs,hL,hX,F,J,E]
    ·linarith only[I,C,D,Q,O,P,A,j,n,U,f,hs,hL,hX,F,J,E]
   ·rcases nu with E|E
    ·linarith only[I,C,D,S,Q,O,P,A,B,m,V,W,U,hs,F,J,N,R,E]
    ·linarith only[I,C,D,Q,O,P,A,j,n,U,f,hs,F,J,N,R,E]
   ·rcases nu with E|E
    ·linarith only[I,C,D,S,Q,O,P,A,B,m,V,W,U,hs,F,J,N,R,E]
    ·linarith only[I,C,D,Q,O,P,A,j,n,U,f,hs,F,J,N,R,E]
   ·rcases nu with E|E
    ·linarith only[I,C,D,Q,O,P,A,B,s,o,V,W,f,hs,lmu,xmu,K,N,E]
    ·linarith only[I,C,D,Q,O,P,A,B,s,o,f,hs,K,F,J,N]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,ubL,ubM] at y
   rcases nu with F|F
   ·linarith only[C,D,S,Q,O,P,A,B,m,V,W,x,hs,hX,lmu,xmu,K,y,F]
   ·linarith only[C,D,Q,O,P,A,B,j,d,x,hs,rv,lmu,xmu,K,y,F]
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
  have hw:r+1≤w:=high.hw
  obtain ⟨l,la,lb⟩:=h.peak high
  obtain ⟨rest,hb2,hb3,one,se⟩:=cost
  rcases h.bucket hg with I|⟨I,g⟩|⟨I,g⟩|⟨I,g⟩
  ·specialize one I
   simp only[Main,Mode53.spec,ubL,ubM] at one
   rcases one with ⟨B,D,O,d⟩|⟨B,D,O⟩|⟨B,D,O⟩|⟨B,D⟩|⟨B,D,O,d⟩|⟨B,D,O⟩|⟨B,D,O,_⟩|⟨B,D⟩
   ·linarith only[F,YA,h.q.ha,m,j,hg,hw,A,B]
   ·linarith only[F,YA,h.q.ha,m,j,hg,hw,A,B]
   ·linarith only[C,K,F,m,j,M,J,N,x,yn,ya,hg,n,hw,A,B,D,O]
   ·rcases ubS h.q.hp (by decide) (230) with S|S
    ·linarith only[C,Q,K,F,m,j,M,J,N,x,yn,ya,hg,n,A,B,D,S]
    ·linarith only[C,Q,K,E,P,m,j,M,J,o,x,n,A,I,B,D,S]
   ·rcases ubS h.q.hp (by decide) (204) with S|S
    ·linarith only[C,F,m,j,M,J,N,x,yn,ya,hg,n,A,B,D,O,d,S]
    ·rcases ubS (show (a-a%2)%2=0 by omega) (by decide) (0) with R|R
     ·linarith only[C,E,P,m,j,M,J,o,x,n,A,I,B,D,O,d,S]
     ·linarith only[C,E,P,F,m,j,M,J,o,x,ya,hg,A,B,D,O,d,R]
   ·rcases ubS h.q.hp (by decide) (179) with S|S
    ·rcases step53 e (0) with R|R
     ·linarith only[F,h.q.ha,m,j,hg,n,A,B,S,R]
     ·rcases h.vCases with W|⟨W,YC,YI,YF,YH,YG⟩
      ·rcases ubS h.q.hp (by decide) (178) with YB|YB
       ·linarith only[h.q.he.2,F,YA,h.q.ha,m,j,hg,A,B,YB]
       ·linarith only[C,Q,P,m,j,M,J,o,x,A,I,B,D,O,R,W,YB]
      ·linarith only[h.q.he.2,hg,A,B,S,YC,YF]
    ·rcases ubS (show (a-a%2)%2=0 by omega) (by decide) (0) with R|R
     ·linarith only[C,Q,E,P,M,J,o,x,ay,n,A,I,B,D,O,S,R]
     ·rcases step53 k (333) with W|W
      ·linarith only[C,Q,F,m,j,M,J,um,o,n,I,B,D,O,S,W]
      ·linarith only[C,Q,P,M,J,o,x,ya,n,A,I,B,D,O,S,R,W]
   ·rcases h.vCases with S|⟨S,YE,YM,YL,YK,YJ⟩
    ·rcases h.ubv high with ⟨R,V⟩|⟨R,V,s,f⟩|⟨R,V,s,f⟩|⟨R,V,s,f,YD⟩|⟨R,V,s,f,YD⟩
     ·linarith only[C,K,E,M,h.pay.floor,x,n,A,U,l,I,B,D,O,S,V]
     ·linarith only[C,K,E,P,F,M,o,A,U,I,B,D,O,R,V,f]
     ·linarith only[C,K,P,M,o,yn,ya,A,l,I,B,D,O,S,R,V,f]
     ·linarith only[C,K,E,F,M,o,n,A,l,I,B,D,O,R,V,f]
     ·rcases ubS h.q.hp (by decide) (171) with W|W
      ·linarith only[C,K,F,M,o,n,A,l,I,B,D,O,R,V,f,W]
      ·linarith only[C,K,E,M,o,n,A,high.w5,I,B,D,O,S,R,f,W]
    ·linarith only[C,K,P,M,N,h.pay.floor,n,A,U,I,B,D,O,S,YE,YJ]
   ·rcases se I B with ⟨S,YE⟩|S
    ·simp only at YE
     rcases h.ubv high with ⟨R,V⟩|⟨R,V,s,f⟩|⟨R,V,s,f⟩|⟨R,V,s,f,YD⟩|⟨R,V,s,f,YD⟩
     ·linarith only[C,Q,K,E,P,M,h.pay.floor,x,n,A,U,l,I,B,D,V]
     ·rcases ubS h.q.hp (by decide) (170) with W|W
      ·linarith only[C,Q,K,F,YA,M,o,yn,ya,n,U,I,B,D,R,f,W]
      ·linarith only[C,Q,K,E,P,M,o,n,A,I,B,D,R,V,f,W]
     ·rcases h.vCases with W|⟨W,YC,YI,YF,YH,YG⟩
      ·linarith only[C,Q,K,P,M,o,yn,ya,A,l,I,B,D,R,V,f,W]
      ·linarith only[h.q.he.2,P,U,s,W,YC]
     ·linarith only[C,Q,K,E,F,M,o,n,A,l,I,B,D,R,V,f]
     ·linarith only[C,Q,K,E,F,M,o,n,A,l,I,B,D,R,V,f]
    ·linarith only[C,Q,K,E,M,N,h.pay.floor,o,x,n,A,U,l,I,D,S]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,ubL,ubM] at y
   linarith only[Q,K,E,P,m,j,M,J,N,un,x,yn,ya,U,l,I,g,y]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,ubL,ubM] at y
   linarith only[Q,K,E,P,m,j,M,J,N,un,x,yn,ya,cm,U,l,I,y]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,ubL,ubM] at y
   linarith only[Q,K,E,P,m,j,M,J,N,un,x,yn,ya,cm,U,l,g,y]
end ProximityPrize.SubmissionBinaryLower.ube.ubf
end
namespace ProximityPrize.SubmissionBinaryLower.uga.Frame
open Lean (RArray)
open FQ RationalRows ube.ubf
set_option maxRecDepth 25000
set_option maxHeartbeats 240000000
theorem LF6192 (z:Site74) (pay:∀ (d:Line53),ub6 .p 512 d → 0≤T0 512 z d):F6192 z:=by
 have h:=pay ⟨87685102,87685102,-95070155,23780063,53413035,-77192957,-20062285,0,4000000010,154385975,1409826,16675344,-25846346,22630,1125630,1949725,2582462⟩ ⟨by decide,by decide,by decide,cast76xb486k10⟩
 dsimp only [F6192,holds,coords,R6192,qval,coord]
 norm_num [Line53.total,Line53.offset] at h
 linear_combination (2:ℚ)/1*h
end ProximityPrize.SubmissionBinaryLower.uga.Frame

section
set_option maxHeartbeats 95000000
set_option maxRecDepth 7600
namespace ProximityPrize.SubmissionBinaryLower.ube.ubf
theorem cast76xb466k8:Rules53 .p 256 ⟨92697859,90592596,-77184767,19757743,48492660,-68250263,-17365747,0,4520497,-10582738,1403510,15563426,-23134267,300666,994276,1693335,2378228⟩:=by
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
  rcases cost with ⟨C,D,O,R⟩|⟨C,D,O,R,o⟩|⟨C,D⟩|⟨C,D,O⟩|⟨C,D⟩|⟨C,D,O⟩|⟨C,D,O⟩|⟨C,D⟩
  ·rcases h.ucJ with ⟨I,S⟩|⟨I,S⟩|⟨I,S,V,m⟩|⟨I,S,V,m⟩|⟨I,S,V,m⟩|⟨I,S,V,m⟩|⟨I,S,V,m⟩
   ·linarith only[A,E,G,Q,F,un,ue,j,P,YA,C,D,O,R,I]
   ·rcases ubS h.q.hp (by decide) (0) with l|l
    ·rcases ubS (show (a-a%2)%2=0 by omega) (by decide) (0) with f|f
     ·linarith only[A,E,G,Q,F,re,un,W,j,P,YA,C,D,O,R]
     ·linarith only[A,E,G,Q,F,U,re,un,W,ya,j,P,C,D,O,R,f]
    ·linarith only[A,E,G,Q,F,W,s,P,kz,C,D,O,R,I,l]
   ·linarith only[A,K,E,G,Q,F,W,s,P,C,D,O,R,I,S,V]
   ·linarith only[A,K,E,G,Q,F,W,s,P,C,D,O,R,I,S,V]
   ·linarith only[A,K,E,G,Q,F,W,s,P,C,D,O,R,I,S,V]
   ·linarith only[A,K,E,B,G,Q,W,P,C,D,O,R,I,S,V,m]
   ·linarith only[A,E,B,G,Q,W,s,P,C,D,O,R,I,S,V,m]
  ·rcases h.ucJ with ⟨I,S⟩|⟨I,S⟩|⟨I,S,V,m⟩|⟨I,S,V,m⟩|⟨I,S,V,m⟩|⟨I,S,V,m⟩|⟨I,S,V,m⟩
   ·linarith only[A,E,G,F,un,ue,j,P,YA,C,D,O,R,o,I]
   ·linarith only[A,E,B,G,F,un,W,j,P,kz,C,D,O,R,o]
   ·linarith only[A,K,E,G,F,W,s,P,C,D,O,R,o,I,S,V]
   ·linarith only[A,K,E,G,F,W,s,P,C,D,O,R,o,I,S,V]
   ·linarith only[A,K,E,G,F,W,s,P,C,D,O,R,o,I,S,V]
   ·linarith only[A,K,E,B,G,W,P,C,D,O,R,o,I,S,V,m]
   ·linarith only[A,E,B,G,W,s,P,C,D,O,R,o,I,S,V,m]
  ·rcases ubS h.q.hp (by decide) (17) with I|I
   ·rcases h.noGPay with l|⟨l,YD⟩|l
    ·linarith only[B,h.q.hv.2,s,az,hz.hw,C,I,l]
    ·linarith only[A,J,N,M,B,x,G,Q,h.pay.floor,yn,ya,s,j,P,C,D,YD]
    ·rcases h.ucJ with ⟨f,g⟩|⟨f,g⟩|⟨f,g,YB,d⟩|⟨f,g,YB,d⟩|⟨f,g,YB,d⟩|⟨f,g,YB,d⟩|⟨f,g,YB,d⟩
     ·linarith only[A,J,N,M,B,h.q.hv.2,G,Q,av,yn,ya,j,P,C,D,l,g]
     ·linarith only[A,J,N,K,E,G,Q,U,un,W,s,j,C,D,l,g]
     ·linarith only[A,J,N,M,E,B,x,G,Q,U,W,P,C,D,f,d]
     ·linarith only[A,J,N,K,E,B,G,Q,U,un,W,j,P,C,D,d]
     ·linarith only[A,J,N,B,G,Q,re,un,W,ue,yn,ya,P,C,D,YB,d]
     ·rcases h.zero67 with n|n|n|⟨n,YC⟩|n|n|n
      ·linarith only[f,n]
      ·linarith only[g,n]
      ·linarith only[A,J,N,M,E,B,x,G,Q,U,W,P,C,D,f,n]
      ·linarith only[A,J,N,M,B,x,G,Q,U,un,W,ue,P,C,D,YC]
      ·linarith only[A,J,N,M,E,B,x,G,Q,W,P,C,D,f,d,n]
      ·linarith only[A,J,N,M,E,B,x,G,Q,U,W,P,C,D,f,n]
      ·linarith only[A,J,N,M,E,B,x,G,Q,U,W,P,C,D,f,n]
     ·linarith only[A,J,N,K,E,G,Q,U,un,W,s,j,P,C,D,d]
   ·linarith only[A,J,N,M,B,G,Q,h.pay.floor,um,W,s,P,az,C,D,I]
  ·rcases ubS (show (a-a%2)%2=0 by omega) (by decide) (127) with I|I
   ·linarith only[A,J,N,M,B,G,um,W,rb,s,j,P,C,D,O]
   ·linarith only[A,J,N,M,B,G,h.pay.floor,U,um,W,ya,s,P,C,D,O,I]
  ·rcases h.noGPay with I|⟨I,S⟩|I
   ·linarith only[M,B,h.q.hv.2,h.b0,h.so,az,hz.hw,C,I]
   ·linarith only[A,J,N,M,B,x,G,Q,h.pay.floor,yn,ya,s,j,P,C,D,S]
   ·linarith only[A,J,N,M,B,G,Q,h.pay.pole.1,W,av,s,j,P,C,D,I]
  ·linarith only[A,J,K,E,G,Q,F,W,uk,s,kz,YA,C,D,O]
  ·linarith only[A,J,N,K,E,G,F,W,uk,s,kz,YA,C,D,O]
  ·rcases ubS h.q.hp (by decide) (63) with I|I
   ·linarith only[B,s,YA,C,I]
   ·linarith only[A,J,N,K,E,h.b0,h.so,Q,F,W,uk,s,kz,D,I]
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
  rcases ucN cost hp with ⟨F,A⟩|⟨F,A,K⟩|⟨F,A,K⟩|⟨F,A⟩
  ·rcases hf with E|E
   ·linarith only[O,J,C,I,V,U,P,D,B,Q,n,N,M,S,A,E]
   ·linarith only[O,J,C,I,h.q.hv.1,V,U,P,D,B,R,W,f,N,M,F,A,E]
  ·rcases hf with E|E
   ·linarith only[O,J,C,I,V,U,P,D,Q,j,N,M,S,A,K,E]
   ·linarith only[O,J,C,I,h.q.hv.1,V,U,P,D,B,R,W,f,N,M,A,K,E]
  ·rcases hf with E|E
   ·linarith only[J,C,I,V,U,P,D,Q,j,N,M,S,F,A,K,E]
   ·linarith only[J,C,I,V,U,P,D,B,m,R,N,M,her,F,A,K,E]
  ·linarith only[O,J,C,I,h.q.hv.2,h.bi,P,B,h.pay.floor,Q,R,N,hw,gr,her,F,A]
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
  have rv:2*v≤r:=by have :=h.q.hv;have :=h.q.hr;by_cases t:v=1<;>[have :=hv t;skip]<;>omega
  obtain ⟨M,nu,lmu,xmu,nuq,rest,eqn⟩:=cost
  rcases h.step V with J|J
  ·specialize eqn J
   simp only[Mode53.spec,ubL,ubM] at eqn
   rcases eqn with ⟨E,K⟩|⟨E,K,N,S⟩|⟨E,K,N,S⟩|⟨E,K,N⟩
   ·rcases nu with I|I
    ·linarith only[F,B,D,R,Q,P,O,A,C,f,m,n,V,hs,hL,hX,E,K,I]
    ·linarith only[F,B,D,Q,P,O,A,C,U,o,V,hs,hL,hX,E,K,I]
   ·rcases nu with I|I
    ·linarith only[F,B,D,R,Q,P,O,A,U,f,m,n,V,hs,E,K,N,S,I]
    ·linarith only[F,B,D,Q,P,O,A,C,U,o,V,hs,E,K,N,S,I]
   ·rcases nu with I|I
    ·linarith only[F,B,D,R,Q,P,O,A,C,f,m,n,V,hs,E,K,N,S,I]
    ·linarith only[F,B,D,Q,P,O,A,C,U,o,V,hs,E,K,N,S,I]
   ·rcases nu with I|I
    ·linarith only[F,B,D,Q,P,O,A,x,U,f,s,hs,rv,lmu,xmu,J,N,I]
    ·rcases uca nuq with j|⟨j,l⟩
     ·linarith only[F,B,D,Q,P,O,A,C,U,o,hs,J,E,K,N,I,j]
     ·rcases step53 k (0) with W|W
      ·linarith only[F,B,R,Q,P,O,A,g,U,s,hk,J,E,K,N,W]
      ·linarith only[F,B,D,h.bi,O,A,C,U,s,hs,rv,J,E,K,N,W]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,ubL,ubM] at y
   rcases nu with E|E
   ·linarith only[B,D,R,Q,P,O,A,U,f,m,n,d,hs,hX,lmu,xmu,J,y,E]
   ·linarith only[B,D,Q,P,O,A,x,U,s,d,hs,rv,lmu,xmu,J,y,E]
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
  have hw:r+1≤w:=high.hw
  obtain ⟨lm,la,lb⟩:=h.peak high
  obtain ⟨rest,hb2,hb3,one,se⟩:=cost
  rcases h.bucket hg with I|⟨I,s⟩|⟨I,s⟩|⟨I,s⟩
  ·specialize one I
   simp only[Main,Mode53.spec,ubL,ubM] at one
   rcases one with ⟨F,J,Q,YE⟩|⟨F,J,Q⟩|⟨F,J,Q⟩|⟨F,J⟩|⟨F,J,Q,YE⟩|⟨F,J,Q⟩|⟨F,J,Q,_⟩|⟨F,J⟩
   ·linarith only[C,E,YD,W,YC,hg,hw,B,F]
   ·linarith only[C,E,YD,W,YC,hg,hw,B,F]
   ·rcases ubS h.q.hp (by decide) (127) with S|S
    ·linarith only[A,C,E,YD,W,YC,hg,B,F,S]
    ·linarith only[C,E,W,YC,ie,hw,F,S]
   ·linarith only[K,O,M,A,R,C,W,P,N,D,n,l,hg,B,la,F,J]
   ·rcases ubS h.q.hp (by decide) (102) with S|S
    ·linarith only[K,A,R,C,W,P,N,D,n,l,hg,B,la,F,J,Q,YE]
    ·linarith only[K,A,R,W,YC,P,N,D,n,uv,I,F,J,Q,YE,S]
   ·rcases ubS h.q.hp (by decide) (89) with S|S
    ·rcases step53 i (0) with V|V
     ·linarith only[A,C,YD,W,hg,B,la,F,S,V]
     ·rcases ubS h.q.hp (by decide) (88) with d|d
      ·linarith only[A,C,E,YD,W,YC,hg,B,F,d]
      ·rcases step53 k (165) with YA|YA
       ·linarith only[C,E,W,YC,ie,F,d,YA]
       ·linarith only[K,O,A,E,f,P,N,D,l,B,I,F,J,Q,V,d,YA]
    ·rcases h.ueM high with ⟨V,j⟩|V|⟨V,j,g,o⟩|⟨V,j,g,o⟩
     ·linarith only[K,O,A,R,W,YC,P,N,uv,l,B,I,F,J,Q,S,V]
     ·linarith only[K,O,R,E,f,P,N,D,l,ie,B,I,F,J,Q,S,V]
     ·linarith only[K,O,A,R,W,YC,P,N,n,hg,B,F,J,Q,S,V,j]
     ·linarith only[K,O,A,C,E,W,YC,P,h.pay.floor,n,hg,B,F,J,Q,V,g]
   ·rcases h.ubv high with ⟨S,x⟩|⟨S,x,YF,YB⟩|⟨S,x,YF,YB⟩|⟨S,x,YF,YB,YK⟩|⟨S,x,YF,YB,YK⟩
    ·linarith only[K,M,A,f,P,h.pay.floor,uv,l,ie,B,U,lm,I,F,J,Q,x]
    ·linarith only[K,M,A,C,f,P,n,yn,ya,B,U,I,F,J,Q,S,YF,YB]
    ·linarith only[K,M,A,R,f,P,un,n,uv,B,U,high.w5,I,F,J,Q,YB]
    ·linarith only[K,M,C,E,f,P,n,ie,B,lm,I,F,J,Q,S,x,YB]
    ·linarith only[K,M,C,E,f,P,n,ie,B,lm,I,F,J,Q,S,x,YB]
   ·rcases se I F with ⟨S,x⟩|S
    ·simp only at x
     rcases h.ubv high with ⟨V,j⟩|⟨V,j,g,o⟩|⟨V,j,g,o⟩|⟨V,j,g,o,YJ⟩|⟨V,j,g,o,YJ⟩
     ·linarith only[K,O,M,A,f,P,h.pay.floor,uv,l,ie,B,U,lm,I,F,J,j]
     ·linarith only[K,O,M,A,C,f,P,n,yn,ya,B,U,I,F,J,V,g,o]
     ·rcases ubS h.q.hp (by decide) (84) with d|d
      ·linarith only[A,E,YD,hg,lm,j,d]
      ·rcases step53 k (277) with YA|YA
       ·linarith only[K,O,M,A,E,f,P,n,B,U,lm,I,F,J,V,o,YA]
       ·rcases h.vCases with YG|⟨YG,YI,YP,YO,YN,YM⟩
        ·linarith only[K,O,M,A,R,f,P,n,B,I,J,S,V,o,d,YA,YG]
        ·linarith only[A,R,U,g,YG,YI]
     ·linarith only[K,O,M,C,E,f,P,n,ie,B,lm,I,F,J,V,j,o]
     ·linarith only[K,O,M,C,E,f,P,n,ie,B,lm,I,F,J,V,j,o]
    ·linarith only[K,O,M,A,E,f,P,D,h.pay.floor,n,l,B,U,lm,I,J,S]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,ubL,ubM] at y
   rcases hb2 I with m|⟨m,YH⟩|m
   ·linarith only[O,M,A,R,C,W,P,N,D,n,l,B,la,I,s,y,m]
   ·linarith only[M,A,R,C,W,P,N,D,n,l,B,la,I,s,y,m,YH]
   ·linarith only[O,M,A,E,f,P,D,h.pay.floor,n,l,B,U,lm,I,s,y,m]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,ubL,ubM] at y
   rcases hb3 I with m|⟨m,YH,YL⟩|m
   ·linarith only[O,M,A,R,C,W,P,N,D,n,l,cm,B,la,I,y,m]
   ·linarith only[A,R,C,W,P,N,D,n,l,cm,B,la,I,y,m,YH,YL]
   ·linarith only[O,M,A,E,f,P,D,h.pay.floor,n,l,cm,B,U,lm,I,y,m]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,ubL,ubM] at y
   linarith only[O,M,A,R,W,P,N,D,n,l,cm,B,U,lm,la,s,y]
end ProximityPrize.SubmissionBinaryLower.ube.ubf
end
namespace ProximityPrize.SubmissionBinaryLower.uga.Frame
open Lean (RArray)
open FQ RationalRows ube.ubf
set_option maxRecDepth 25000
set_option maxHeartbeats 240000000
theorem LF6206 (z:Site74) (pay:∀ (d:Line53),ub6 .p 256 d → 0≤T0 256 z d):F6206 z:=by
 have h:=pay ⟨92697859,90592596,-77184767,19757743,48492660,-68250263,-17365747,0,4520497,-10582738,1403510,15563426,-23134267,300666,994276,1693335,2378228⟩ ⟨by decide,by decide,by decide,cast76xb466k8⟩
 dsimp only [F6206,holds,coords,R6206,qval,coord]
 norm_num [Line53.total,Line53.offset] at h
 linear_combination (2:ℚ)/1*h
end ProximityPrize.SubmissionBinaryLower.uga.Frame

section
set_option maxHeartbeats 95000000
set_option maxRecDepth 7600
namespace ProximityPrize.SubmissionBinaryLower.ube.ubf
theorem cast76xa535k2:Rules53 .a 256 ⟨187500500,159375500,-249999980,61523482,63476632,-124999975,-12956505,0,57341134,187500010,0,25260033,-58526156,18403598,3392213,0,2997161⟩:=by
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
  rcases cost with ⟨C,D,S,O⟩|⟨C,D,S,O,d⟩|⟨C,D⟩|⟨C,D,S⟩|⟨C,D⟩|⟨C,D,S⟩|⟨C,D,S⟩|⟨C,D⟩
  ·rcases h.vCases with K|⟨K,n,YD,YC,YB,YA⟩
   ·rcases h.ucJ with ⟨I,M⟩|⟨I,M⟩|⟨I,M,P,W⟩|⟨I,M,P,W⟩|⟨I,M,P,W⟩|⟨I,M,P,W⟩|⟨I,M,P,W⟩
    ·linarith only[B,A,h.q.hs,F,J,j,ue,N,C,D,O,K,I]
    ·rcases ubS h.q.hp (by decide) (0) with x|x
     ·linarith only[B,A,h.q.hs,F,J,re,f,N,C,D,O,K,I]
     ·linarith only[B,U,A,F,o,J,f,C,D,O,K,I,x]
    ·linarith only[B,U,A,F,J,f,N,C,D,O,K,I,M,P]
    ·linarith only[B,U,A,F,J,f,N,C,D,O,K,I,M,P]
    ·linarith only[B,U,A,F,J,f,N,C,D,O,K,I,M,P]
    ·linarith only[B,U,A,F,J,f,N,C,D,O,K,I,M,P]
    ·linarith only[B,U,A,F,J,f,N,C,D,O,K,I,M,P]
   ·rcases ubS (show (a-a%2)%2=0 by omega) (by decide) (0) with I|I
    ·linarith only[B,A,F,J,V,j,s,Q,g,C,D,O,K]
    ·linarith only[ya,n,I]
  ·linarith only[B,A,F,o,V,j,ue,Q,N,C,D,O,d]
  ·rcases h.noGPay with K|⟨K,n⟩|K
   ·linarith only[E,h.q.hv.1,h.q.hv.2,h.b0,o,az,hz.hw,C,K]
   ·linarith only[B,G,E,A,R,F,J,j,Q,N,C,D,K]
   ·rcases h.ucJ with ⟨I,M⟩|⟨I,M⟩|⟨I,M,P,W⟩|⟨I,M,P,W⟩|⟨I,M,P,W⟩|⟨I,M,P,W⟩|⟨I,M,P,W⟩
    ·linarith only[B,G,E,A,R,F,J,j,Q,N,C,D,I]
    ·linarith only[B,G,A,F,J,h.limit,j,f,uv,s,Q,C,D,M]
    ·linarith only[B,G,E,A,R,F,J,j,f,Q,N,C,D]
    ·linarith only[B,G,E,A,R,F,J,j,f,Q,N,C,D]
    ·linarith only[B,G,E,A,R,F,J,j,f,Q,N,C,D]
    ·linarith only[B,G,E,A,F,J,j,f,Q,N,hz.hw,C,D]
    ·linarith only[B,G,E,A,R,F,J,j,f,Q,N,C,D]
  ·linarith only[B,G,E,A,R,F,V,j,Q,N,C,D,S]
  ·rcases h.noGPay with K|⟨K,n⟩|K
   ·linarith only[E,h.q.hv.1,h.q.hv.2,h.b0,o,az,hz.hw,C,K]
   ·linarith only[B,G,E,A,R,F,J,j,Q,N,C,D,K]
   ·linarith only[B,G,E,A,R,F,J,V,j,Q,N,C,D]
  ·linarith only[B,G,A,F,o,J,f,l,s,g,m,C,S]
  ·linarith only[B,G,A,F,o,f,l,s,g,m,C,D,S]
  ·linarith only[B,G,A,F,o,J,f,l,s,g,m,C,D]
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
  rcases ucN cost hp with ⟨B,A⟩|⟨B,A,E⟩|⟨B,A,E⟩|⟨B,A⟩
  ·rcases hf with D|D
   ·linarith only[I,h.q.he.2,F,h.q.hK,h.bi,h.so,P,O,N,K,M,J,A,D]
   ·linarith only[I,h.q.he.1,F,h.b0,h.so,P,C,Q,R,K,M,J,B,A,D]
  ·rcases hf with D|D
   ·linarith only[I,h.q.he.2,F,h.bi,h.so,P,O,N,K,M,J,B,E,D]
   ·linarith only[I,h.q.he.1,F,h.b0,h.so,P,C,Q,R,K,M,J,A,E,D]
  ·linarith only[F,h.bi,h.so,P,C,O,N,K,J,gr,her,B,A,E]
  ·linarith only[I,F,h.q.hv.2,h.bi,P,C,N,K,J,hw,gr,her,B,A]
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
  have rv:2*v≤r:=by have :=h.q.hv;have :=h.q.hr;by_cases t:v=1<;>[have :=hv t;skip]<;>omega
  obtain ⟨M,nu,lmu,xmu,nuq,rest,eqn⟩:=cost
  rcases h.step R with F|F
  ·specialize eqn F
   simp only[Mode53.spec,ubL,ubM] at eqn
   rcases eqn with ⟨D,I⟩|⟨D,I,P,N⟩|⟨D,I,P,N⟩|⟨D,I,P⟩
   ·rcases nu with C|C
    ·linarith only[E,B,h.b0,J,K,A,Q,S,U,V,R,O,hk,hL,D,I,C]
    ·linarith only[E,B,h.bi,J,K,A,Q,W,R,O,hk,hL,D,I,C]
   ·rcases nu with C|C
    ·linarith only[E,B,h.b0,J,K,A,Q,S,U,V,R,O,hk,D,I,N,C]
    ·linarith only[E,B,h.bi,J,K,A,Q,W,R,O,hk,D,I,N,C]
   ·rcases nu with C|C
    ·linarith only[E,B,h.b0,J,K,A,Q,S,U,V,R,O,hk,D,I,N,C]
    ·linarith only[E,B,h.bi,J,K,A,Q,W,R,O,hk,D,I,N,C]
   ·rcases nu with C|C
    ·linarith only[E,B,h.q.hr,h.b0,J,K,A,S,j,O,hk,rv,lmu,F,P,C]
    ·linarith only[E,n,B,h.bi,J,K,A,f,o,hk,rv,F,D,P]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,ubL,ubM] at y
   rcases nu with D|D
   ·linarith only[n,B,h.b0,J,K,A,Q,S,m,O,hk,rv,lmu,F,y,D]
   ·linarith only[n,B,h.bi,J,K,f,j,m,O,hk,rv,lmu,F,y,D]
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
  have hw:r+1≤w:=high.hw
  obtain ⟨g,la,lb⟩:=h.peak high
  obtain ⟨rest,hb2,hb3,one,se⟩:=cost
  rcases h.bucket l with I|⟨I,x⟩|⟨I,x⟩|⟨I,x⟩
  ·specialize one I
   simp only[Main,Mode53.spec,ubL,ubM] at one
   rcases one with ⟨C,F,O,YA⟩|⟨C,F,O⟩|⟨C,F,O⟩|⟨C,F⟩|⟨C,F,O,YA⟩|⟨C,F,O⟩|⟨C,F,O,_⟩|⟨C,F⟩
   ·linarith only[W,h.q.hv.2,h.q.ha,f,V,l,hw,A,C]
   ·linarith only[W,h.q.hv.2,h.q.ha,f,V,l,hw,A,C]
   ·linarith only[B,W,f,V,M,D,d,yn,ya,l,m,hw,A,C,F,O]
   ·linarith only[B,K,E,f,V,M,D,un,d,yn,ya,l,m,A,C,F]
   ·rcases ubS h.q.hp (by decide) (102) with Q|Q
    ·linarith only[B,W,f,M,D,un,d,l,m,A,la,C,F,YA,Q]
    ·linarith only[B,E,R,V,M,D,o,uv,m,I,C,F,YA,Q]
   ·rcases ubS h.q.hp (by decide) (89) with Q|Q
    ·linarith only[B,K,f,V,M,D,un,d,yn,ya,l,A,la,C,O,Q]
    ·rcases h.ueM high with ⟨N,U⟩|N|⟨N,U,j,s⟩|⟨N,U,j,s⟩
     ·linarith only[B,K,E,f,V,M,uv,d,m,A,I,C,O,Q,N]
     ·rcases ubS (show (a-a%2)%2=0 by omega) (by decide) (0) with P|P
      ·linarith only[B,K,J,E,R,M,o,d,m,A,I,C,O,Q,N]
      ·linarith only[ya,N,P]
     ·rcases ubS h.q.hp (by decide) (90) with P|P
      ·linarith only[B,K,h.q.he.2,E,f,V,M,o,l,A,C,O,N,U,P]
      ·linarith only[B,K,E,R,V,M,un,o,uv,m,I,C,O,P]
     ·linarith only[B,K,h.q.he.2,E,W,f,V,M,o,l,A,C,O,N,j]
   ·rcases h.vCases with Q|⟨Q,YF,YK,YJ,YI,YH⟩
    ·rcases h.ubv high with ⟨N,U⟩|⟨N,U,j,s⟩|⟨N,U,j,s⟩|⟨N,U,j,s,YE⟩|⟨N,U,j,s,YE⟩
     ·linarith only[B,J,E,R,M,d,A,S,g,I,C,F,O,Q,N]
     ·rcases ubS h.q.hp (by decide) (85) with P|P
      ·linarith only[B,R,M,o,yn,ya,l,A,g,C,F,O,Q,N,j,P]
      ·linarith only[B,J,E,R,M,o,A,I,C,F,O,Q,N,U,P]
     ·linarith only[B,E,R,M,o,yn,ya,A,g,I,C,F,O,Q,N,U]
     ·rcases ubS h.q.hp (by decide) (85) with P|P
      ·linarith only[W,h.q.hv.2,l,m,A,g,U,P]
      ·linarith only[B,J,E,R,M,o,A,g,I,C,F,O,Q,N,P]
     ·rcases ubS h.q.hp (by decide) (86) with P|P
      ·linarith only[B,J,R,M,o,m,A,g,I,C,F,O,Q,N,U]
      ·linarith only[B,J,E,R,M,o,high.w5,I,C,F,O,Q,N,P]
    ·linarith only[B,E,R,M,D,m,A,S,I,C,F,O,Q,YF,YH]
   ·rcases se I C with ⟨Q,YF⟩|Q
    ·simp only at YF
     rcases h.vCases with N|⟨N,U,j,s,YE,YD⟩
     ·rcases h.ubv high with ⟨P,n⟩|⟨P,n,YC,YB⟩|⟨P,n,YC,YB⟩|⟨P,n,YC,YB,YG⟩|⟨P,n,YC,YB,YG⟩
      ·linarith only[B,K,J,E,R,M,d,A,S,g,I,C,F,N,P]
      ·linarith only[B,K,J,E,R,M,o,A,S,I,C,F,N,P,n]
      ·linarith only[B,K,E,R,M,o,yn,ya,A,g,I,C,F,N,P,n]
      ·linarith only[B,K,J,R,M,o,m,A,g,I,C,F,N,P,n]
      ·linarith only[B,K,J,R,M,o,m,A,g,I,C,F,N,P,n]
     ·linarith only[B,K,E,R,M,D,m,A,S,I,C,F,N,U,YD]
    ·rcases h.vCases with N|⟨N,U,j,s,YE,YD⟩
     ·linarith only[B,K,J,E,R,M,o,d,A,S,g,I,F,Q,N]
     ·linarith only[B,K,E,R,M,D,m,A,S,I,F,Q,N,U,YD]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,ubL,ubM] at y
   linarith only[K,J,E,f,V,M,D,un,d,m,A,S,I,x,y]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,ubL,ubM] at y
   linarith only[K,J,E,f,V,M,D,un,d,cm,m,A,S,I,y]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,ubL,ubM] at y
   linarith only[K,J,E,f,V,M,D,d,yn,ya,m,A,S,I,x,y]
end ProximityPrize.SubmissionBinaryLower.ube.ubf
end
namespace ProximityPrize.SubmissionBinaryLower.uga.Frame
open Lean (RArray)
open FQ RationalRows ube.ubf
set_option maxRecDepth 25000
set_option maxHeartbeats 240000000
theorem LF6234 (z:Site74) (pay:∀ (d:Line53),ub6 .a 256 d → 0≤T0 256 z d):F6234 z:=by
 have h:=pay ⟨187500500,159375500,-249999980,61523482,63476632,-124999975,-12956505,0,57341134,187500010,0,25260033,-58526156,18403598,3392213,0,2997161⟩ ⟨by decide,by decide,by decide,cast76xa535k2⟩
 dsimp only [F6234,holds,coords,R6234,qval,coord]
 norm_num [Line53.total,Line53.offset] at h
 linear_combination (2:ℚ)/1*h
end ProximityPrize.SubmissionBinaryLower.uga.Frame

section
set_option maxHeartbeats 95000000
set_option maxRecDepth 7600
namespace ProximityPrize.SubmissionBinaryLower.ube.ubf
theorem cast76xb43k37:EvenRules53 128 ⟨5167722,1846410,-6766107,1944279,3396976,-5341116,-3222990,411639,1083459,-637610,151014,283834,31049,0,0,0,0⟩:=by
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
  rcases cost with K|K|K
  ·rcases ubS h.q.hp (by decide) (1) with L|L
   ·rcases ubS (show (a-a%2)%2=0 by omega) (by decide) (1) with YC|YC
    ·rcases ubS h.q.hp (by decide) (0) with I|I
     ·rcases h.noGPay with YB|⟨YB,YG⟩|YB
      ·rcases h.neg hz with R|⟨R,N⟩
       ·rcases h.ucJ with ⟨J,P⟩|⟨J,P⟩|⟨J,P,V,l⟩|⟨J,P,V,l⟩|⟨J,P,V,l⟩|⟨J,P,V,l⟩|⟨J,P,V,l⟩
        ·linarith only[C,A,G,M,B,re,j,S,Q,m,K,J]
        ·rcases step53 i (0) with U|U
         ·linarith only[C,A,x,G,B,re,d,o,j,m,K,U]
         ·rcases step53 k (-1) with s|s
          ·linarith only[C,A,F,x,M,B,D,uk,g,S,K,P,s]
          ·linarith only[C,F,G,B,D,j,S,Q,K,I,U,s]
        ·linarith only[E,K,I,P,V]
        ·linarith only[E,K,I,P,V]
        ·linarith only[E,K,I,P,V]
        ·linarith only[E,K,I,P,V]
        ·linarith only[E,K,I,P,V]
       ·rcases step53 i (0) with J|J
        ·linarith only[C,x,h.b0,G,B,D,re,d,j,Q,K,R]
        ·linarith only[C,F,x,G,B,D,j,S,Q,K,R,J]
      ·linarith only[C,A,G,M,B,re,j,S,Q,m,K,YB]
      ·rcases h.ucJ with ⟨R,N⟩|⟨R,N⟩|⟨R,N,W,YA⟩|⟨R,N,W,YA⟩|⟨R,N,W,YA⟩|⟨R,N,W,YA⟩|⟨R,N,W,YA⟩
       ·rcases ubS h.modT (by decide) (0) with J|J
        ·linarith only[A,Q,I,R,J]
        ·linarith only[C,A,G,M,B,re,d,j,S,m,K,J]
       ·rcases step53 i (0) with J|J
        ·rcases step53 k (1) with U|U
         ·linarith only[C,A,h.q.hK,G,B,re,d,o,j,m,K,J]
         ·linarith only[C,E,h.b0,G,B,d,o,j,Q,K,I,U]
        ·rcases step53 k (3) with U|U
         ·rcases h.neg hz with s|⟨s,YF⟩
          ·rcases step53 k (-1) with YD|YD
           ·linarith only[C,A,F,x,M,B,D,uk,g,S,K,N,YD]
           ·linarith only[C,F,G,B,D,j,S,Q,K,I,J,YD]
          ·linarith only[C,F,x,G,B,D,j,S,Q,K,J,s]
         ·linarith only[C,A,G,D,j,ya,S,Q,K,I,YB,J,U]
       ·linarith only[E,K,I,N,W]
       ·linarith only[E,K,I,N,W]
       ·linarith only[E,K,I,N,W]
       ·linarith only[E,K,I,N,W]
       ·linarith only[E,K,I,N,W]
     ·linarith only[C,h.q.hi,G,M,B,D,o,g,S,az,K,YC,I]
    ·rcases ubS h.q.hp (by decide) (0) with I|I
     ·linarith only[E,A,h.limit,ya,S,YC,I]
     ·linarith only[C,E,A,G,M,B,D,o,S,K,YC,I]
   ·linarith only[C,E,A,G,M,B,D,o,g,S,az,K,L]
  ·rcases h.noGPay with L|⟨L,O⟩|L
   ·linarith only[h.q.he.1,A,F,h.b0,M,az,hz.hw,K,L]
   ·linarith only[C,h.q.he.1,A,F,G,h.pay.floor,j,g,Q,m,az,K,O]
   ·linarith only[C,h.q.he.1,A,F,G,D,h.pay.floor,o,g,m,az,K,L]
  ·rcases h.ucJ with ⟨L,O⟩|⟨L,O⟩|⟨L,O,f,n⟩|⟨L,O,f,n⟩|⟨L,O,f,n⟩|⟨L,O,f,n⟩|⟨L,O,f,n⟩
   ·linarith only[C,E,A,G,M,B,uk,j,S,YE,K,L]
   ·linarith only[C,E,h.q.hK,G,B,d,o,j,S,kz,YE,K]
   ·linarith only[C,A,F,G,M,h.pay.floor,d,o,g,S,K,O,f]
   ·linarith only[C,A,F,G,M,d,o,g,S,K,O,f,n]
   ·linarith only[C,A,F,G,M,h.pay.floor,d,o,g,S,K,O,f]
   ·linarith only[C,A,F,G,M,d,o,g,S,K,O,f,n]
   ·linarith only[C,A,F,G,M,d,o,g,S,K,O,f,n]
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
  rcases ubV hb0 (by decide) (-1) with n|n
  ·linarith only[D,B,C,h.q.hK,F,A,Q,h.pay.floor,P,j,W,O,N,n]
  ·rcases ubV hb0 (by decide) (0) with E|E
   ·rcases h.cash67 with M|⟨M,S⟩
    ·rcases step53 k (0) with I|I
     ·rcases step53 i (0) with L|L
      ·linarith only[D,J,h.b0,V,A,Q,P,g,O,N,n,I,L]
      ·rcases step53 k (-1) with K|K
       ·linarith only[J,C,h.b0,V,m,l,n,K]
       ·linarith only[D,B,C,F,A,m,P,U,O,N,E,L,K]
     ·rcases ubS h.q.hp (by decide) (19) with L|L
      ·rcases step53 k (5) with K|K
       ·rcases step53 k (3) with f|f
        ·rcases h.vCases with R|⟨R,YC,s,YB,YA,o⟩
         ·linarith only[D,B,h.q.hi,F,A,m,P,U,O,N,E,I,R]
         ·linarith only[D,B,C,F,V,A,Q,O,N,E,R,s,o]
        ·linarith only[D,B,h.q.hi,F,A,h.pay.floor,P,U,j,W,O,N,E,f]
       ·linarith only[D,B,h.q.hi,F,A,h.pay.floor,P,U,j,W,O,N,E,K]
      ·linarith only[D,B,J,C,F,V,A,P,U,O,N,E,L]
    ·rcases h.uCases with I|⟨I,YF,x,YE,YD⟩
     ·linarith only[D,B,J,C,F,V,A,m,O,N,E,M,I]
     ·linarith only[D,B,J,C,F,V,d,ay,N,E,M,S,I,x]
   ·rcases h.cash67 with M|⟨M,S⟩
    ·linarith only[D,B,C,F,A,h.pay.floor,P,U,j,W,O,N,hw,E]
    ·linarith only[D,B,C,F,V,A,P,W,O,N,hw,E,M,S]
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
  have hw:r+1≤w:=high.hw
  obtain ⟨x,la,lb⟩:=h.peak V
  rcases h.ubv V with ⟨l,W⟩|⟨l,W,Z2,Z3⟩|⟨l,W,Z2,Z3⟩|⟨l,W,Z2,Z3,Z4⟩|⟨l,W,Z2,Z3,Z4⟩
  ·rcases ubV hb0 (by decide) (2) with K|K
   ·rcases h.uCases with I|⟨I,S,YM,YU,YT⟩
    ·rcases ubS h.q.hp (by decide) (50) with J|J
     ·linarith only[A,D,C,YC,h.b0,M,d,B,K,J]
     ·linarith only[A,D,C,F,M,E,f,n,d,B,l,K,I,J]
    ·linarith only[A,D,C,F,M,E,uv,f,n,d,B,l,K,YM]
   ·rcases h.cash67 with I|⟨I,S⟩
    ·linarith only[l,I]
    ·rcases h.bucket d with J|⟨J,O⟩|⟨J,O⟩|⟨J,O⟩
     ·rcases h.uCases with L|⟨L,j,YL,YS,YR⟩
      ·rcases ubS h.modT (by decide) (46) with m|m
       ·linarith only[N,A,C,F,P,f,B,U,Q,x,l,K,S,J]
       ·linarith only[N,A,D,C,F,h.pay.floor,P,g,f,B,x,K,J,m]
      ·rcases ubS h.q.hp (by decide) (42) with m|m
       ·linarith only[A,D,C,d,x,YL,m]
       ·linarith only[N,C,F,uv,f,ie,B,Q,l,K,S,J,L,m]
     ·linarith only[A,D,C,F,M,E,av,g,B,x,la,l,J,O]
     ·linarith only[A,D,C,F,M,E,av,g,n,B,x,la,l,J]
     ·linarith only[A,D,C,F,M,E,av,g,n,B,x,la,l,O]
  ·rcases ubV hb0 (by decide) (2) with K|K
   ·rcases ubS h.q.hp (by decide) (50) with I|I
    ·linarith only[A,D,C,YC,h.b0,M,d,B,K,I]
    ·rcases h.ueM V with ⟨J,O⟩|J|⟨J,O,YA,o⟩|⟨J,O,YA,o⟩
     ·linarith only[l,J]
     ·linarith only[A,D,C,F,E,P,R,g,n,B,la,K,I,J]
     ·linarith only[A,D,C,F,M,E,P,R,f,n,d,B,K,O]
     ·linarith only[A,D,h.b0,M,h.pay.floor,P,R,f,n,d,ie,B,K,YA]
   ·rcases ubS h.q.hp (by decide) (42) with I|I
    ·rcases step53 p (373) with J|J
     ·linarith only[A,D,C,YC,W,Z3,K,I,J]
     ·rcases ubV hb0 (by decide) (3) with L|L
      ·linarith only[A,D,C,F,P,R,g,n,B,U,W,K,I,J]
      ·linarith only[A,D,C,YC,F,P,R,g,n,B,U,Z3,I,L]
    ·rcases h.ueM V with ⟨J,O⟩|J|⟨J,O,YA,o⟩|⟨J,O,YA,o⟩
     ·linarith only[l,J]
     ·rcases h.bucket d with L|⟨L,j⟩|⟨L,j⟩|⟨L,j⟩
      ·linarith only[N,h.q.he.1,h.q.hi,F,P,R,g,ie,B,Z3,K,I,J,L]
      ·linarith only[A,C,F,E,P,R,g,B,U,la,W,Z2,L,j]
      ·rcases ubV hb0 (by decide) (8) with m|m
       ·rcases ubS h.q.hp (by decide) (127) with s|s
        ·linarith only[A,D,C,YC,x,L,s]
        ·linarith only[A,C,F,E,P,R,g,n,B,U,la,J,L,s]
       ·linarith only[A,D,C,F,P,R,g,n,B,U,W,Z3,L,m]
      ·linarith only[A,D,C,YC,F,E,P,R,g,n,B,la,Z2,j]
     ·rcases h.bucket d with L|⟨L,j⟩|⟨L,j⟩|⟨L,j⟩
      ·linarith only[N,D,C,F,P,R,f,B,W,Z2,K,I,o,L]
      ·linarith only[A,D,C,F,M,E,P,R,f,B,Z2,O,L,j]
      ·linarith only[A,D,C,F,M,E,P,R,f,n,B,Z2,O,L]
      ·linarith only[A,D,C,F,M,E,P,R,f,n,B,Z2,O,j]
     ·rcases h.bucket d with L|⟨L,j⟩|⟨L,j⟩|⟨L,j⟩
      ·linarith only[N,A,C,F,P,R,f,B,W,Z2,K,I,o,L]
      ·linarith only[A,F,M,E,P,R,f,ie,B,W,Z2,O,L,j]
      ·linarith only[A,F,M,E,P,R,f,n,ie,B,W,Z2,O,L]
      ·linarith only[A,F,M,E,P,R,f,n,ie,B,W,Z2,O,j]
  ·rcases ubV hb0 (by decide) (2) with K|K
   ·linarith only[A,D,h.b0,M,h.pay.floor,P,R,f,n,d,B,W,Z2,K]
   ·rcases h.bucket d with I|⟨I,S⟩|⟨I,S⟩|⟨I,S⟩
    ·rcases h.ueM V with ⟨J,O⟩|J|⟨J,O,YA,o⟩|⟨J,O,YA,o⟩
     ·linarith only[l,J]
     ·linarith only[N,A,F,P,R,g,B,U,x,W,Z3,K,I,J]
     ·linarith only[N,A,C,F,P,R,f,B,W,K,I,O,YA,o]
     ·rcases ubS h.q.hp (by decide) (52) with L|L
      ·rcases ubS (show (a-a%2)%2=0 by omega) (by decide) (17) with m|m
       ·rcases ubS h.q.hp (by decide) (51) with s|s
        ·rcases ubS (show (a-a%2)%2=0 by omega) (by decide) (15) with YD|YD
         ·rcases h.vCases with YB|⟨YB,YF,YJ,YI,YH,YG⟩
          ·rcases ubS h.q.hp (by decide) (50) with YE|YE
           ·linarith only[N,A,F,P,R,f,B,Q,W,K,I,o,YB,YE]
           ·linarith only[N,h.q.hi,F,P,R,f,B,W,K,I,o,YD,YB,YE]
          ·linarith only[O,YF]
         ·rcases h.vCases with YB|⟨YB,YF,YJ,YI,YH,YG⟩
          ·linarith only[N,A,F,P,R,B,Q,W,K,I,o,s,YD,YB]
          ·linarith only[ya,YD,YF]
        ·linarith only[N,h.q.hi,F,h.pay.floor,P,R,f,ie,B,Q,K,I,m,s]
       ·rcases h.vCases with s|⟨s,YK,YQ,YP,YO,YN⟩
        ·linarith only[A,ya,d,B,Q,W,L,m,s]
        ·linarith only[ya,m,YK]
      ·linarith only[N,A,F,h.pay.floor,P,R,f,ie,B,Q,W,K,I,L]
    ·linarith only[A,F,M,E,P,R,g,B,U,x,la,W,I,S]
    ·rcases ubV hb0 (by decide) (8) with J|J
     ·linarith only[A,F,M,E,P,R,g,n,B,x,la,W,I,J]
     ·linarith only[A,C,F,h.pay.floor,P,R,f,n,B,Q,W,Z3,I,J]
    ·linarith only[A,F,M,E,P,R,g,n,B,U,x,la,W,S]
  ·rcases ubV hb0 (by decide) (2) with K|K
   ·linarith only[D,C,h.b0,M,P,R,f,n,d,ie,B,W,Z3,K]
   ·rcases h.bucket d with I|⟨I,S⟩|⟨I,S⟩|⟨I,S⟩
    ·linarith only[N,D,C,F,P,R,f,ie,B,Q,x,Z3,K,I]
    ·linarith only[A,D,C,F,M,E,P,R,f,B,x,W,I,S]
    ·linarith only[A,D,C,F,M,E,P,R,f,n,B,x,W,I]
    ·linarith only[A,D,C,F,M,E,P,R,f,n,B,x,W,S]
  ·rcases ubV hb0 (by decide) (2) with K|K
   ·linarith only[A,D,h.b0,M,P,R,f,n,d,ie,B,W,Z3,K]
   ·rcases h.bucket d with I|⟨I,S⟩|⟨I,S⟩|⟨I,S⟩
    ·linarith only[N,D,C,F,P,R,f,ie,B,Q,x,Z3,K,I]
    ·linarith only[A,D,C,F,M,E,P,R,f,B,x,W,I,S]
    ·linarith only[A,D,C,F,M,E,P,R,f,n,B,x,W,I]
    ·linarith only[A,D,F,M,E,P,R,f,n,ie,B,x,W,S]
end ProximityPrize.SubmissionBinaryLower.ube.ubf
end
namespace ProximityPrize.SubmissionBinaryLower.uga.Frame
open Lean (RArray)
open FQ RationalRows ube.ubf
set_option maxRecDepth 25000
set_option maxHeartbeats 240000000
theorem LF6245 (z:Site74) (pay:∀ (d:Line53),ub6 .even 128 d → 0≤T0 128 z d):F6245 z:=by
 have h:=pay ⟨5167722,1846410,-6766107,1944279,3396976,-5341116,-3222990,411639,1083459,-637610,151014,283834,31049,0,0,0,0⟩ ⟨by decide,by decide,by decide,⟨by decide,by decide,cast76xb43k37⟩⟩
 dsimp only [F6245,holds,coords,R6245,qval,coord]
 norm_num [Line53.total,Line53.offset] at h
 linear_combination (2:ℚ)/1*h
end ProximityPrize.SubmissionBinaryLower.uga.Frame
