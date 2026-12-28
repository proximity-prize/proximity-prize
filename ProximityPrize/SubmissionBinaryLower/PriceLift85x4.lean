import ProximityPrize.SubmissionBinaryLower.PriceBlock85x10
import ProximityPrize.SubmissionBinaryLower.PriceMix74
import ProximityPrize.SubmissionBinaryLower.PriceRate74x22
import ProximityPrize.SubmissionBinaryLower.PriceRate74x20
import ProximityPrize.SubmissionBinaryLower.PriceRate74x47
import ProximityPrize.SubmissionBinaryLower.PriceRate74x18
import ProximityPrize.SubmissionBinaryLower.PriceRate74x50
import ProximityPrize.SubmissionBinaryLower.PriceRate74x34
import ProximityPrize.SubmissionBinaryLower.PriceRate74x23
import ProximityPrize.SubmissionBinaryLower.PriceRate74x32
import ProximityPrize.SubmissionBinaryLower.PriceRate74x8
import ProximityPrize.SubmissionBinaryLower.PriceRate74x39
import ProximityPrize.SubmissionBinaryLower.PriceRate74x40
import ProximityPrize.SubmissionBinaryLower.PriceRate74x17
import ProximityPrize.SubmissionBinaryLower.PriceRate74x46
import ProximityPrize.SubmissionBinaryLower.PriceRate74x7
import ProximityPrize.SubmissionBinaryLower.PriceRate74x54
import ProximityPrize.SubmissionBinaryLower.PriceRate74x57
import ProximityPrize.SubmissionBinaryLower.PriceRate74x56
import ProximityPrize.SubmissionBinaryLower.PriceRows85
import ProximityPrize.SubmissionBinaryLower.Rates85BranchA32Cert0x66
import ProximityPrize.SubmissionBinaryLower.Rates85Join70F32
import ProximityPrize.SubmissionBinaryLower.Rates85PointG64Skip63
import ProximityPrize.SubmissionBinaryLower.Rates85PriceLive1x80q0N70
import ProximityPrize.SubmissionBinaryLower.Rates85ScoreSiteA32x60
set_option Elab.async false
set_option linter.all false
namespace ProximityPrize.SubmissionBinaryLower.uga.Frame
open Lean (RArray)
open FQ RationalRows
set_option maxRecDepth 25000
set_option maxHeartbeats 240000000
open ube.ubf

private abbrev T0 (g:ℤ) (z:Site74) (d:Line53):=d.total g z.db (2*z.dt+z.du) z.back z.dt z.x14 ((z.x18-z.x19)/2) z.x10 (z.x17+z.x15-z.x19) (z.x15-2*z.x19) (z.x4+z.x5) z.x5 z.x6 (z.x8-z.x27) z.joint z.cr z.xr z.sr
theorem uCJv (z:Site74) (pay:∀ (d:Line53),ub6 .p 64 d → 0≤d.total 64 z.db (2*z.dt+z.du) z.back z.dt z.x14 ((z.x18-z.x19)/2) z.x10 (z.x17+z.x15-z.x19) (z.x15-2*z.x19) (z.x4+z.x5) z.x5 z.x6 (z.x8-z.x27) z.joint z.cr z.xr z.sr) (ha:z.x20=z.x8-z.x27):F566 z:=by change (0:ℚ)≤0;exact le_rfl
theorem uCJw (z:Site74) (pay:∀ (d:Line53) (C:ℤ),udV .aux 64 d C → 0≤d.total 64 z.db (2*z.dt+z.du) z.back z.dt z.x14 ((z.x18-z.x19)/2) z.x10 (z.x17+z.x15-z.x19) (z.x15-2*z.x19) (z.x4+z.x5) z.x5 z.x6 (z.x8-z.x27) z.joint z.cr z.xr z.sr+C*z.mix) (ha:z.x20=z.x8-z.x27):F567 z:=by change (0:ℚ)≤0;exact le_rfl
theorem uCJx (z:Site74) (pay:∀ (d:Line53) (C:ℤ),udV .aux 64 d C → 0≤T0 64 z d+C*z.mix):F568 z:=by
 exact (le_refl (0:ℚ))
theorem uCJy (z:Site74) (pay:∀ (d:Line53) (E:ℤ),0≤d.n → 0≤d.p → 0≤d.l → RulesSp73 .p 32 d E → 0≤T0 32 z d+E*z.x23):F569 z:=by
 exact (le_refl (0:ℚ))
theorem uAfp (z:Site74) (pay:∀ (d:Line53),ub6 .a 128 d → 0≤T0 128 z d):F570 z:=by
 exact (le_refl (0:ℚ))
theorem uAwr (z:Site74) (pay:∀ (d:Line53),ub6 .p 128 d → 0≤T0 128 z d):F571 z:=by
 have h:=pay ⟨100000000,198080,-100000000,25981963,25404597,-50643760,-18580852,0,3461473,99257200,0,100000000,-10588189,2352121,163818,1300620,1054696⟩ ⟨by decide,by decide,by decide,uDC1⟩
 dsimp only [F571,holds,coords,R571,qval,coord]
 norm_num [Line53.total,Line53.offset] at h
 linear_combination (2:ℚ)*h
theorem uCJz (z:Site74) (pay:∀ (d:Line53),ub6 .p 128 d → 0≤d.total 128 z.db (2*z.dt+z.du) z.back z.dt z.x14 ((z.x18-z.x19)/2) z.x10 (z.x17+z.x15-z.x19) (z.x15-2*z.x19) (z.x4+z.x5) z.x5 z.x6 (z.x8-z.x27) z.joint z.cr z.xr z.sr) (ha:z.x20=z.x8-z.x27) (hz:2*z.dt+z.du=0):F572 z:=by
 exact (le_refl (0:ℚ))
theorem uCJ0 (z:Site74) (pay:∀ (d:Line53),ub6 .a 64 d → 0≤d.total 64 z.db (2*z.dt+z.du) z.back z.dt z.x14 ((z.x18-z.x19)/2) z.x10 (z.x17+z.x15-z.x19) (z.x15-2*z.x19) (z.x4+z.x5) z.x5 z.x6 (z.x8-z.x27) z.joint z.cr z.xr z.sr) (ha:z.x20=z.x8-z.x27):F573 z:=by
 exact (le_refl (0:ℚ))
theorem uCJ1 (z:Site74) (pay:∀ (d:Line53),ub6 .a 64 d → 0≤T0 64 z d):F574 z:=by
 have h:=pay ⟨100000000,64267001,-100000000,28176309,22133232,-50302258,-9455873,14089766,7422350,91159150,0,100000000,-19739421,4011838,1351735,1507127,661356⟩ ⟨by decide,by decide,by decide,uBDY⟩
 dsimp only [F574,holds,coords,R574,qval,coord]
 norm_num [Line53.total,Line53.offset] at h
 linear_combination (2:ℚ)*h
theorem uCJ2 (z:Site74) (pay:∀ (d:Line53),ub6 .f 64 d → 0≤d.total 64 z.db (2*z.dt+z.du) z.back z.dt z.x14 ((z.x18-z.x19)/2) z.x10 (z.x17+z.x15-z.x19) (z.x15-2*z.x19) (z.x4+z.x5) z.x5 z.x6 (z.x8-z.x27) z.joint z.cr z.xr z.sr) (ha:z.x20=z.x8-z.x27):F575 z:=by
 have h:=pay ⟨100000000,67990244,-100000000,22356895,27646912,-50000000,-9952924,15572710,8452131,98709984,0,100000000,-19246287,0,1286210,3799,473475⟩ ⟨by decide,by decide,by decide,uBDZ⟩
 change 30617756508416+((-16904262)*z.cr+(164627252*z.db+((-164596796)*z.dt+(100007614*z.du+((-197419968)*z.joint+((-946950)*z.sr+((-22356895)*z.x10+((-19905848)*z.x14+(44706176*z.x15+((-55293824)*z.x17+(29199211*z.x18+((-173905387)*z.x19+((-31145420)*z.x20+((-200000000)*z.x4+((-135980488)*z.x5+(200000000*z.x6+((-7598)*z.xr)))))))))))))))))≤0
 rw[ha]
 norm_num [Line53.total,Line53.offset] at h
 linear_combination (2:ℚ)*h
theorem uCJ3 (z:Site74) (pay:∀ (d:Line53),ub6 .f 64 d → 0≤T0 64 z d):F576 z:=by
 exact (le_refl (0:ℚ))
theorem uCJ4 (z:Site74) (pay:∀ (d:Line53),ub6 .f 2048 d → 0≤d.total 2048 z.db (2*z.dt+z.du) z.back z.dt z.x14 ((z.x18-z.x19)/2) z.x10 (z.x17+z.x15-z.x19) (z.x15-2*z.x19) (z.x4+z.x5) z.x5 z.x6 (z.x8-z.x27) z.joint z.cr z.xr z.sr) (ha:z.x20=z.x8-z.x27):F577 z:=by
 have h:=pay ⟨100000000,51972,-100000000,23998673,28210141,-52156841,-10988656,25986,7547637,-40540133,0,100000000,-18210116,0,1371322,96748,458195⟩ ⟨by decide,by decide,by decide,uBDM⟩
 change 30622748483584+((-15095274)*z.cr+(174392286*z.db+((-156721774)*z.dt+(104417628*z.du+(81080266*z.joint+((-916390)*z.sr+((-23998673)*z.x10+((-21977312)*z.x14+(47893400*z.x15+((-56420282)*z.x17+(29198772*z.x18+((-181405854)*z.x19+((-51972)*z.x20+((-200000000)*z.x4+((-103944)*z.x5+(200000000*z.x6+((-193496)*z.xr)))))))))))))))))≤0
 rw[ha]
 norm_num [Line53.total,Line53.offset] at h
 linear_combination (2:ℚ)*h
theorem uCJ5 (z:Site74) (pay:∀ (d:Line53),ub6 .f 2048 d → 0≤T0 2048 z d):F578 z:=by
 exact (le_refl (0:ℚ))
theorem uCJ6 (z:Site74) (pay:∀ (d:Line53),ub6 .f 64 d → 0≤T0 64 z d):F579 z:=by
 exact (le_refl (0:ℚ))
theorem uCJ7 (z:Site74) (pay:∀ (d:Line53) (C:ℤ),udV .psi 256 d C → 0≤T0 256 z d+C*z.mix):F580 z:=by
 have h:=pay ⟨65136461,63772822,-61216000,12780727,37219347,-49999925,-9718126,0,100000000,100000000,909092,100000000,-19966694,0,1899237,0,995118⟩ (569171) ⟨by decide,by decide,by decide,uDDz⟩
 dsimp only [F580,holds,coords,R580,qval,coord]
 norm_num [Line53.total,Line53.offset] at h
 linear_combination (2:ℚ)*h
theorem uCJ8 (z:Site74) (pay:∀ (d:Line53) (C:ℤ),udV .skip 32 d C → 0≤T0 32 z d+C*z.mix):F581 z:=by
 exact (le_refl (0:ℚ))
theorem uCJ9 (z:Site74) (pay:∀ (d:Line53) (C:ℤ),udV .skip 32 d C → 0≤d.total 32 z.db (2*z.dt+z.du) z.back z.dt z.x14 ((z.x18-z.x19)/2) z.x10 (z.x17+z.x15-z.x19) (z.x15-2*z.x19) (z.x4+z.x5) z.x5 z.x6 (z.x8-z.x27) z.joint z.cr z.xr z.sr+C*z.mix) (ha:z.x20=z.x8-z.x27) (hz:2*z.dt+z.du=0):F582 z:=by
 exact (le_refl (0:ℚ))
theorem uCKA (z:Site74) (pay:∀ (d:Line53) (C:ℤ),udV .skip 64 d C → 0≤T0 64 z d+C*z.mix):F583 z:=by
 have h:=pay ⟨65139364,63775727,-61212909,13077904,36938096,-50000000,-16088039,0,5399506,66301602,909591,60427028,-13928056,100,0,1513831,1043618⟩ (0) ⟨by decide,by decide,by decide,uCgT⟩
 dsimp only [F583,holds,coords,R583,qval,coord]
 norm_num [Line53.total,Line53.offset] at h
 linear_combination (2:ℚ)*h
theorem uCKB (z:Site74) (pay:∀ (d:Line53) (C E:ℤ),uiA .aux 128 d C E → 0≤T0 128 z d+C*z.mix+E*z.x23):F584 z:=by
 exact (le_refl (0:ℚ))
theorem uCKC (z:Site74) (pay:∀ (d:Line53) (C:ℤ),udV .psi 16 d C → 0≤T0 16 z d+C*z.mix):F585 z:=by
 have h:=pay ⟨100000000,40859986,-100000000,24954745,31661005,-56201932,-15905241,0,496686,0,0,100000000,-14316940,0,1166954,0,479856⟩ (935820) ⟨by decide,by decide,by decide,uDEg⟩
 dsimp only [F585,holds,coords,R585,qval,coord]
 norm_num [Line53.total,Line53.offset] at h
 linear_combination (2:ℚ)*h
theorem uAfq (z:Site74) (pay:∀ (d:Line53),ub6 .f 128 d → 0≤T0 128 z d):F586 z:=by change (0:ℚ)≤0;exact le_rfl
theorem uAfr (z:Site74) (pay:∀ (d:Line53),ub6 .f 32 d → 0≤T0 32 z d):F587 z:=by
 exact (le_refl (0:ℚ))
theorem uCKD (z:Site74) (pay:∀ (d:Line53) (C:ℤ),udV .skip 32 d C → 0≤d.total 32 z.db (2*z.dt+z.du) z.back z.dt z.x14 ((z.x18-z.x19)/2) z.x10 (z.x17+z.x15-z.x19) (z.x15-2*z.x19) (z.x4+z.x5) z.x5 z.x6 (z.x8-z.x27) z.joint z.cr z.xr z.sr+C*z.mix) (ha:z.x20=z.x8-z.x27):F588 z:=by
 have h:=pay ⟨100000000,72391,-100000000,51876138,60228899,-3373106,-42984095,3850827,6428227,-31002930,0,100000000,-19426828,60735,320519,1925413,1446670⟩ (0) ⟨by decide,by decide,by decide,uBDI⟩
 change 32721308254432+((-6428227)*z.cr+(206965270*z.db+(41454878*z.dt+(112105037*z.du+(31002930*z.joint+((-1446670)*z.sr+((-25938069)*z.x10+((-42984095)*z.x14+((-56855793)*z.x15+((-60228899)*z.x17+(31175094*z.x18+(22307593*z.x19+((-3850827)*z.x20+((-100000000)*z.x4+((-72391)*z.x5+(100000000*z.x6+((-1925413)*z.xr)))))))))))))))))≤0
 rw[ha]
 norm_num [Line53.total,Line53.offset] at h
 linear_combination (1:ℚ)*h
theorem uAws (z:Site74) (pay:∀ (d:Line53) (C:ℤ),udV .skip 32 d C → 0≤T0 32 z d+C*z.mix):F589 z:=by
 have h:=pay ⟨100000000,72391,-100000000,51876138,60228899,-3373106,-42984095,3850827,6428227,-31002930,0,100000000,-19426828,60735,320519,1925413,1446670⟩ (0) ⟨by decide,by decide,by decide,uBDI⟩
 dsimp only [F589,holds,coords,R589,qval,coord]
 norm_num [Line53.total,Line53.offset] at h
 linear_combination (1:ℚ)*h
theorem uAwt (z:Site74) (pay:∀ (d:Line53),ub6 .even 128 d → 0≤T0 128 z d):F590 z:=by
 have h:=pay ⟨59791581,55231475,-64445593,22346732,29966911,-52296241,-31522997,1083253,10741052,100000000,1067278,-549563,17402,0,0,0,0⟩ ⟨by decide,by decide,by decide,⟨by decide,by decide,uDDN⟩⟩
 dsimp only [F590,holds,coords,R590,qval,coord]
 norm_num [Line53.total,Line53.offset] at h
 linear_combination (2:ℚ)*h
theorem uCKE (z:Site74) (pay:∀ (d:Line53),ub6 .f 32 d → 0≤T0 32 z d):F591 z:=by
 exact (le_refl (0:ℚ))
theorem uCKF (z:Site74) (pay:∀ (d:Line53),ub6 .f 32 d → 0≤d.total 32 z.db (2*z.dt+z.du) z.back z.dt z.x14 ((z.x18-z.x19)/2) z.x10 (z.x17+z.x15-z.x19) (z.x15-2*z.x19) (z.x4+z.x5) z.x5 z.x6 (z.x8-z.x27) z.joint z.cr z.xr z.sr) (ha:z.x20=z.x8-z.x27) (hz:2*z.dt+z.du=0):F592 z:=by
 exact (le_refl (0:ℚ))
theorem uCKG (z:Site74) (pay:∀ (d:Line53) (E:ℤ),0≤d.n → 0≤d.p → 0≤d.l → RulesSp73 .a 128 d E → 0≤d.total 128 z.db (2*z.dt+z.du) z.back z.dt z.x14 ((z.x18-z.x19)/2) z.x10 (z.x17+z.x15-z.x19) (z.x15-2*z.x19) (z.x4+z.x5) z.x5 z.x6 (z.x8-z.x27) z.joint z.cr z.xr z.sr+E*z.x23) (ha:z.x20=z.x8-z.x27):F593 z:=by
 have h:=pay ⟨100000000,100000000,-100000000,25271515,24760803,-50000000,-8088722,1952683,3208911,-100000000,0,100000000,-23498557,1952683,4827088,88436,293978⟩ (74508716) (by decide) (by decide) (by decide) uDDH
 change 33122898399232+((-6417822)*z.cr+(166785110*z.db+((-166526566)*z.dt+(100064636*z.du+(200000000*z.joint+((-587956)*z.sr+((-25271515)*z.x10+((-16177444)*z.x14+(50478394*z.x15+((-49521606)*z.x17+(29634596*z.x18+((-180112990)*z.x19+((-3905366)*z.x20+((-149017432)*z.x23+((-200000000)*z.x4+((-200000000)*z.x5+(200000000*z.x6+((-176872)*z.xr))))))))))))))))))≤0
 rw[ha]
 norm_num [Line53.total,Line53.offset] at h
 linear_combination (2:ℚ)*h
theorem uCKH (z:Site74) (pay:∀ (d:Line53),ub6 .even 32 d → 0≤T0 32 z d):F594 z:=by
 have h:=pay ⟨201320523,140648635,-145932044,65099940,44360373,-14895780,-63257000,10235403,17063686,2000,0,6000,6000,0,0,0,0⟩ ⟨by decide,by decide,by decide,⟨by decide,by decide,uBSj⟩⟩
 dsimp only [F594,holds,coords,R594,qval,coord]
 norm_num [Line53.total,Line53.offset] at h
 linear_combination (1:ℚ)*h
theorem uAwu (z:Site74) (pay:∀ (d:Line53) (C:ℤ),udV .aux 32 d C → 0≤T0 32 z d+C*z.mix):F595 z:=by
 have h:=pay ⟨100000000,0,-100000000,9728234,90553559,-100000000,9446441,33560411,9528499,100000000,8960379,-56114112,-72835593,9451632,8020178,2681967,1752984⟩ (1391934) ⟨by decide,by decide,by decide,uDEZ⟩
 dsimp only [F595,holds,coords,R595,qval,coord]
 norm_num [Line53.total,Line53.offset] at h
 linear_combination (1:ℚ)*h
theorem uCKI (z:Site74) (pay:∀ (d:Line53) (C:ℤ),udV .skip 16 d C → 0≤T0 16 z d+C*z.mix):F596 z:=by
 have h:=pay ⟨100000000,50743557,-100000000,28678930,31931054,-60521741,-22064627,-44037,3042120,-170,0,100000000,-10204130,0,44032,3474777,0⟩ (0) ⟨by decide,by decide,by decide,uBCw⟩
 dsimp only [F596,holds,coords,R596,qval,coord]
 norm_num [Line53.total,Line53.offset] at h
 linear_combination (2:ℚ)*h
theorem uCKJ (z:Site74) (pay:∀ (d:Line53) (C:ℤ),udV .skip 16 d C → 0≤d.total 16 z.db (2*z.dt+z.du) z.back z.dt z.x14 ((z.x18-z.x19)/2) z.x10 (z.x17+z.x15-z.x19) (z.x15-2*z.x19) (z.x4+z.x5) z.x5 z.x6 (z.x8-z.x27) z.joint z.cr z.xr z.sr+C*z.mix) (ha:z.x20=z.x8-z.x27) (hz:2*z.dt+z.du=0):F597 z:=by
 have h:=pay ⟨100000000,50743557,-100000000,28678930,31931054,-60521741,-22064627,-44037,3042120,-170,0,100000000,-10204130,0,44032,3474777,0⟩ (0) ⟨by decide,by decide,by decide,uBCw⟩
 change 33836245549056+((-6084240)*z.cr+(222707082*z.db+((-137827210)*z.dt+(121219968*z.du+(340*z.joint+((-28678930)*z.x10+((-44129254)*z.x14+(57181374*z.x15+((-63862108)*z.x17+(32268757*z.x18+((-210493613)*z.x19+(88074*z.x20+((-200000000)*z.x4+((-101487114)*z.x5+(200000000*z.x6+((-6949554)*z.xr))))))))))))))))≤0
 rw[ha]
 rw[hz] at h
 norm_num [Line53.total,Line53.offset] at h
 linear_combination (2:ℚ)*h + (121219968:ℚ)*hz
theorem uCKK (z:Site74) (pay:∀ (d:Line53) (C E:ℤ),uiA .psi 512 d C E → 0≤d.total 512 z.db (2*z.dt+z.du) z.back z.dt z.x14 ((z.x18-z.x19)/2) z.x10 (z.x17+z.x15-z.x19) (z.x15-2*z.x19) (z.x4+z.x5) z.x5 z.x6 (z.x8-z.x27) z.joint z.cr z.xr z.sr+C*z.mix+E*z.x23) (ha:z.x20=z.x8-z.x27):F598 z:=by
 exact (le_refl (0:ℚ))
theorem uCKL (z:Site74) (pay:∀ (d:Line53) (E:ℤ),0≤d.n → 0≤d.p → 0≤d.l → RulesSp73 .f 128 d E → 0≤T0 128 z d+E*z.x23):F599 z:=by
 have h:=pay ⟨100000000,71570432,-100000000,25103369,25308121,-50401808,-9000599,0,4817174,-100000000,0,100000000,-24316458,0,6004310,0,19656⟩ (100000000) (by decide) (by decide) (by decide) uDDh
 dsimp only [F599,holds,coords,R599,qval,coord]
 norm_num [Line53.total,Line53.offset] at h
 linear_combination (2:ℚ)*h
theorem uCKM (z:Site74) (pay:∀ (d:Line53),ub6 .even 32 d → 0≤T0 32 z d):F600 z:=by
 exact (le_refl (0:ℚ))
theorem uCKN (z:Site74) (pay:∀ (d:Line53),ub6 .even 32 d → 0≤d.total 32 z.db (2*z.dt+z.du) z.back z.dt z.x14 ((z.x18-z.x19)/2) z.x10 (z.x17+z.x15-z.x19) (z.x15-2*z.x19) (z.x4+z.x5) z.x5 z.x6 (z.x8-z.x27) z.joint z.cr z.xr z.sr) (ha:z.x20=z.x8-z.x27) (hz:2*z.dt+z.du=0):F601 z:=by
 exact (le_refl (0:ℚ))
theorem uCKO (z:Site74) (pay:∀ (d:Line53) (C E:ℤ),uiA .psi 64 d C E → 0≤T0 64 z d+C*z.mix+E*z.x23):F602 z:=by
 exact (le_refl (0:ℚ))
theorem uAwv (z:Site74) (pay:∀ (d:Line53),ub6 .even 1024 d → 0≤T0 1024 z d):F603 z:=by
 have h:=pay ⟨139334795,64661070,-100789928,33977441,25252598,-22847613,-33781746,-2704093,8341254,50,0,5000000000,50,0,0,0,0⟩ ⟨by decide,by decide,by decide,⟨by decide,by decide,(uBCE (P:=1024) (by decide))⟩⟩
 dsimp only [F603,holds,coords,R603,qval,coord]
 norm_num [Line53.total,Line53.offset] at h
 linear_combination (2:ℚ)*h
theorem uAww (z:Site74) (pay:∀ (d:Line53),ub6 .even 2048 d → 0≤T0 2048 z d):F603 z:=by
 have h:=pay ⟨139334795,64661070,-100789928,33977441,25252598,-22847613,-33781746,-2704093,8341254,50,0,5000000000,50,0,0,0,0⟩ ⟨by decide,by decide,by decide,⟨by decide,by decide,(uBCE (P:=2048) (by decide))⟩⟩
 dsimp only [F603,holds,coords,R603,qval,coord]
 norm_num [Line53.total,Line53.offset] at h
 linear_combination (2:ℚ)*h
theorem uAwx (z:Site74) (pay:∀ (d:Line53) (C:ℤ),udV .aux 128 d C → 0≤T0 128 z d+C*z.mix):F604 z:=by change (0:ℚ)≤0;exact le_rfl
theorem uCKP (z:Site74) (pay:∀ (d:Line53) (C:ℤ),udV .psi 16 d C → 0≤d.total 16 z.db (2*z.dt+z.du) z.back z.dt z.x14 ((z.x18-z.x19)/2) z.x10 (z.x17+z.x15-z.x19) (z.x15-2*z.x19) (z.x4+z.x5) z.x5 z.x6 (z.x8-z.x27) z.joint z.cr z.xr z.sr+C*z.mix) (ha:z.x20=z.x8-z.x27) (hz:2*z.dt+z.du=0):F605 z:=by
 exact (le_refl (0:ℚ))
theorem uCKQ (z:Site74) (pay:∀ (d:Line53) (C E:ℤ),ule .z .psi 64 d C E → 0≤d.total 64 z.db (2*z.dt+z.du) (z.back+z.boost) z.dt z.x14 ((z.x18-z.x19)/2) z.x10 (z.x17+z.x15-z.x19) (z.x15-2*z.x19) (z.x4+z.x5) z.x5 z.x6 (z.x8-z.x27) z.joint z.cr z.xr z.sr+C*z.mix+E*z.JB):F606 z:=by
 exact (le_refl (0:ℚ))
theorem uAwy (z:Site74) (pay:∀ (d:Line53),ub6 .f 128 d → 0≤T0 128 z d):F607 z:=by
 have h:=pay ⟨100000000,100000000,-49054287,19142363,42957196,-62088700,-5712806,0,12600125,49043428,967965,100000000,-30998432,0,2200637,311915,714101⟩ ⟨by decide,by decide,by decide,uDDW⟩
 dsimp only [F607,holds,coords,R607,qval,coord]
 norm_num [Line53.total,Line53.offset] at h
 linear_combination (2:ℚ)*h
theorem uCKR (z:Site74) (pay:∀ (d:Line53),ub6 .a 128 d → 0≤T0 128 z d):F608 z:=by
 exact (le_refl (0:ℚ))
theorem uAwz (z:Site74) (pay:∀ (d:Line53) (C:ℤ),udV .aux 128 d C → 0≤T0 128 z d+C*z.mix):F609 z:=by
 have h:=pay ⟨100000000,100000000,-50661113,25358173,38378251,-63695879,-2971593,0,16219711,54048235,856917,100000000,-34709934,8672181,2198342,284965,443267⟩ (1425091) ⟨by decide,by decide,by decide,uDCv⟩
 dsimp only [F609,holds,coords,R609,qval,coord]
 norm_num [Line53.total,Line53.offset] at h
 linear_combination (2:ℚ)*h
theorem uCKS (z:Site74) (pay:∀ (d:Line53) (C:ℤ),udV .psi 16 d C → 0≤d.total 16 z.db (2*z.dt+z.du) z.back z.dt z.x14 ((z.x18-z.x19)/2) z.x10 (z.x17+z.x15-z.x19) (z.x15-2*z.x19) (z.x4+z.x5) z.x5 z.x6 (z.x8-z.x27) z.joint z.cr z.xr z.sr+C*z.mix) (ha:z.x20=z.x8-z.x27):F610 z:=by
 exact (le_refl (0:ℚ))
theorem uAw0 (z:Site74) (pay:∀ (d:Line53),ub6 .a 32 d → 0≤T0 32 z d):F611 z:=by
 have h:=pay ⟨143378272,109703944,-269915584,74603930,64694292,-139298182,-26419073,0,13356907,0,0,5000000000,-49593833,7907488,4217432,4598336,1309219⟩ ⟨by decide,by decide,by decide,uDNV⟩
 dsimp only [F611,holds,coords,R611,qval,coord]
 norm_num [Line53.total,Line53.offset] at h
 linear_combination (1:ℚ)*h
theorem uAw1 (z:Site74) (pay:∀ (d:Line53),ub6 .p 512 d → 0≤T0 512 z d):F612 z:=by
 have h:=pay ⟨150000450,87223937,-134840195,33166563,34254135,-67420097,-21748435,0,3262315,85906367,0,5000000000,-16583131,3742280,679639,1359277,1631133⟩ ⟨by decide,by decide,by decide,(uAaJ (P:=512) (by decide))⟩
 dsimp only [F612,holds,coords,R612,qval,coord]
 norm_num [Line53.total,Line53.offset] at h
 linear_combination (2:ℚ)*h
theorem uCKT (z:Site74) (pay:∀ (d:Line53),ub6 .p 1024 d → 0≤T0 1024 z d):F613 z:=by
 have h:=pay ⟨150000450,87223937,-134840195,33166563,34254135,-67420097,-21748435,0,3262315,85906367,0,5000000000,-16583131,3742280,679639,1359277,1631133⟩ ⟨by decide,by decide,by decide,(uAaJ (P:=1024) (by decide))⟩
 dsimp only [F613,holds,coords,R613,qval,coord]
 norm_num [Line53.total,Line53.offset] at h
 linear_combination (2:ℚ)*h
theorem uAw2 (z:Site74) (pay:∀ (d:Line53),ub6 .p 2048 d → 0≤T0 2048 z d):F614 z:=by
 have h:=pay ⟨150000450,87223937,-134840195,33166563,34254135,-67420097,-21748435,0,3262315,85906367,0,5000000000,-16583131,3742280,679639,1359277,1631133⟩ ⟨by decide,by decide,by decide,(uAaJ (P:=2048) (by decide))⟩
 dsimp only [F614,holds,coords,R614,qval,coord]
 norm_num [Line53.total,Line53.offset] at h
 linear_combination (2:ℚ)*h
theorem uCKU (z:Site74) (pay:∀ (d:Line53) (C E:ℤ),ule .e .psi 64 d C E → 0≤d.total 64 z.db (2*z.dt+z.du) (z.back+z.boost) z.dt z.x14 ((z.x18-z.x19)/2) z.x10 (z.x17+z.x15-z.x19) (z.x15-2*z.x19) (z.x4+z.x5) z.x5 z.x6 (z.x8-z.x27) z.joint z.cr z.xr z.sr+C*z.mix+E*z.JB):F615 z:=by
 have h:=pay ⟨72478262,66892258,-78029519,14539117,48858384,-63396948,-12254780,0,3375823,100000000,1475878,-14809225,-26161117,0,2412018,0,1478027⟩ (0) (803943) ⟨by decide,by decide,by decide,uDCf⟩
 dsimp only [F615,holds,coords,R615,qval,coord]
 norm_num [Line53.total,Line53.offset] at h
 linear_combination (2:ℚ)*h
theorem uCKV (z:Site74) (pay:∀ (d:Line53) (C E:ℤ),ule .e .psi 64 d C E → 0≤d.total 64 z.db (2*z.dt+z.du) (z.back+z.boost) z.dt z.x14 ((z.x18-z.x19)/2) z.x10 (z.x17+z.x15-z.x19) (z.x15-2*z.x19) (z.x4+z.x5) z.x5 z.x6 (z.x8-z.x27) z.joint z.cr z.xr z.sr+C*z.mix+E*z.JB):F616 z:=by
 exact (le_refl (0:ℚ))
theorem uCKW (z:Site74) (pay:∀ (d:Line53) (C E:ℤ),ule .d .psi 64 d C E → 0≤d.total 64 z.db (2*z.dt+z.du) (z.back+z.boost) z.dt z.x14 ((z.x18-z.x19)/2) z.x10 (z.x17+z.x15-z.x19) (z.x15-2*z.x19) (z.x4+z.x5) z.x5 z.x6 (z.x8-z.x27) z.joint z.cr z.xr z.sr+C*z.mix+E*z.JB):F617 z:=by
 exact (le_refl (0:ℚ))
theorem uCKX (z:Site74) (pay:∀ (d:Line53),ub6 .a 256 d → 0≤T0 256 z d):F618 z:=by
 exact (le_refl (0:ℚ))
theorem uAw3 (z:Site74) (pay:∀ (d:Line53) (C:ℤ),udV .psi 64 d C → 0≤T0 64 z d+C*z.mix):F619 z:=by
 exact (le_refl (0:ℚ))
end ProximityPrize.SubmissionBinaryLower.uga.Frame

section
set_option maxHeartbeats 95000000
set_option maxRecDepth 7600
namespace ProximityPrize.SubmissionBinaryLower.ube.ubf
theorem jet75dv385k0:JRulesB72 .d .psi 64 ⟨26996069,18981227,-22971422,5171360,13451320,-18622540,-3069928,0,448820,8600555,448302,710741,-7970164,0,743398,0,185958⟩ 553843 0:=by
 constructor
 ·intro k r e w a H c b v i p T u z L xT yT yW yJ h lev hb0 hz cost mix jet _ _ _
  norm_num[ubJ] at lev
  subst H
  obtain ⟨re,un,um,n,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have A:=le_max_right (T-2) 0
  have B:=h.q.hc
  have C:=h.q.hv.1
  have D:=h.q.hL
  have F:=h.q.he.1
  have J:=h.bi
  have K:=h.q.hr
  have M:=h.limit
  have N:=h.q.hv.2
  have O:=h.q.he.2
  have P:=h.pay.pos
  have V:=h.q.hi
  have YA:=h.so
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨s,o,U,kz,YC,az,ar⟩:=h.noG hz
  simp only[Zero,ubq,psiSpec] at mix
  change Zero45 _ _ _ _ _ at cost
  rcases cost with ⟨E,G,YG,x⟩|⟨E,G⟩|⟨E,G⟩|⟨E,G⟩|⟨E,G⟩
  ·rcases uqn (mix) E (by decide) with ⟨l,S,d,YE⟩|⟨l,S,d,YE,YB⟩
   ·rcases ubS h.q.hp (by decide) (0) with j|j
    ·rcases h.ucJ with ⟨I,Q⟩|⟨I,Q⟩|⟨I,Q,f,W⟩|⟨I,Q,f,W⟩|⟨I,Q,f,W⟩|⟨I,Q,f,W⟩|⟨I,Q,f,W⟩
     ·linarith only[A,B,V,C,J,P,re,o,U,YC,E,G,x,YE,I]
     ·linarith only[A,B,V,J,YA,P,re,n,o,U,E,G,x,YE,I]
     ·linarith only[A,O,E,j,Q,f]
     ·linarith only[A,O,E,j,Q,f]
     ·linarith only[A,O,E,j,Q,f]
     ·linarith only[A,O,E,j,Q,f]
     ·linarith only[A,O,E,j,Q,f]
    ·rcases h.cash67 with I|⟨I,Q⟩
     ·linarith only[A,B,F,V,J,P,n,o,U,E,G,x,YE,j,I]
     ·linarith only[A,B,O,V,J,YA,P,s,o,E,G,x,YE,j,I]
   ·rcases ubS (show (a-a%2)%2=0 by omega) (by decide) (1) with j|j
    ·rcases h.ucJ with ⟨I,Q⟩|⟨I,Q⟩|⟨I,Q,f,W⟩|⟨I,Q,f,W⟩|⟨I,Q,f,W⟩|⟨I,Q,f,W⟩|⟨I,Q,f,W⟩
     ·linarith only[A,B,V,J,P,un,ue,o,U,YC,E,G,x,YB,I]
     ·linarith only[A,B,V,C,J,P,un,n,o,U,YC,E,G,x,YB]
     ·linarith only[A,B,O,V,J,P,n,s,U,E,G,x,YB,I,Q,f]
     ·linarith only[A,B,O,V,J,P,n,s,U,E,G,x,YB,I,Q,f]
     ·linarith only[A,B,O,V,J,P,n,s,U,E,G,x,YB,I,Q,f]
     ·linarith only[A,B,O,C,J,n,s,U,E,G,x,YB,I,Q,f,W]
     ·linarith only[A,B,C,J,YA,n,s,U,E,G,x,YB,I,Q,f,W]
    ·linarith only[A,B,O,V,C,J,P,M,n,ya,o,U,E,G,x,YB,j]
  ·rcases uhz (mix) E (by decide) with ⟨l,S⟩|⟨l,S,d⟩
   ·rcases h.noGPay with j|⟨j,YF⟩|j
    ·linarith only[A,B,D,F,C,J,P,um,n,s,U,az,E,G,S,j]
    ·rcases h.cash67 with I|⟨I,Q⟩
     ·linarith only[A,j,I]
     ·linarith only[A,B,D,F,C,K,J,h.pay.floor,yn,ya,s,o,U,E,G,S,Q]
    ·rcases h.ucJ with ⟨I,Q⟩|⟨I,Q⟩|⟨I,Q,f,W⟩|⟨I,Q,f,W⟩|⟨I,Q,f,W⟩|⟨I,Q,f,W⟩|⟨I,Q,f,W⟩
     ·rcases h.cash67 with R|⟨R,g⟩
      ·linarith only[A,I,R]
      ·linarith only[A,B,D,F,C,K,J,s,o,U,az,E,G,S,j,g]
     ·linarith only[A,B,D,O,V,J,M,un,n,s,o,E,G,S,j,Q]
     ·rcases h.ucM with R|R|R|R|⟨R,g⟩|R|R|R
      ·linarith only[A,I,R]
      ·linarith only[A,Q,R]
      ·linarith only[A,B,D,F,C,K,J,n,U,E,G,S,I,f,W,R]
      ·linarith only[A,B,D,F,C,K,J,M,n,s,U,E,G,S,I,R]
      ·linarith only[A,B,D,F,C,N,K,J,M,n,U,E,G,S,I,g]
      ·linarith only[A,B,D,F,C,N,K,J,n,U,E,G,S,I,f,R]
      ·linarith only[A,B,D,F,C,N,K,J,M,n,U,E,G,S,I,R]
      ·linarith only[A,B,D,F,C,N,K,J,M,n,U,E,G,S,I,R]
     ·rcases h.zero67 with R|R|R|⟨R,g⟩|R|R|R
      ·linarith only[A,I,R]
      ·linarith only[A,Q,R]
      ·linarith only[A,B,D,C,J,M,un,n,s,o,U,E,G,S,W,R]
      ·linarith only[A,B,D,C,N,K,J,M,n,U,E,G,S,I,W,g]
      ·linarith only[A,B,D,F,C,N,K,J,n,U,E,G,S,I,W,R]
      ·linarith only[A,B,D,F,C,N,K,J,M,n,U,E,G,S,I,R]
      ·rcases step53 p (281) with m|m
       ·linarith only[A,B,D,F,C,N,K,J,M,n,U,E,G,S,I,R]
       ·linarith only[A,B,D,V,K,J,un,n,ue,o,U,E,G,S,m]
     ·linarith only[A,B,D,C,N,K,J,n,s,U,E,G,S,I,f,W]
     ·rcases h.zero67 with R|R|R|⟨R,g⟩|R|R|R
      ·linarith only[A,I,R]
      ·linarith only[A,Q,R]
      ·linarith only[A,B,D,F,J,M,n,s,o,U,hz.hw,E,G,S,I,R]
      ·rcases h.ucM with m|m|m|m|⟨m,YD⟩|m|m|m
       ·linarith only[A,I,m]
       ·linarith only[A,Q,m]
       ·linarith only[A,B,D,K,J,re,n,o,U,E,G,S,I,R,g,m]
       ·linarith only[A,B,D,F,C,K,J,M,n,s,U,E,G,S,I,m]
       ·linarith only[A,B,D,C,N,K,J,M,n,U,E,G,S,I,m,YD]
       ·linarith only[A,B,D,F,C,N,K,J,n,U,E,G,S,I,W,m]
       ·linarith only[A,B,D,F,C,N,K,J,M,n,U,E,G,S,I,m]
       ·linarith only[A,B,D,F,C,N,K,J,M,n,U,E,G,S,I,m]
      ·linarith only[A,B,D,F,C,N,K,J,n,U,E,G,S,I,W,R]
      ·linarith only[A,B,D,F,C,N,K,J,M,n,U,E,G,S,I,R]
      ·linarith only[A,B,D,F,C,N,K,J,M,n,U,E,G,S,I,R]
     ·rcases h.zero67 with R|R|R|⟨R,g⟩|R|R|R
      ·linarith only[A,I,R]
      ·linarith only[A,Q,R]
      ·linarith only[A,B,D,F,J,M,n,s,o,U,hz.hw,E,G,S,I,R]
      ·rcases h.ucM with m|m|m|m|⟨m,YD⟩|m|m|m
       ·linarith only[A,I,m]
       ·linarith only[A,Q,m]
       ·linarith only[A,B,D,K,J,re,n,o,U,E,G,S,I,W,g,m]
       ·linarith only[A,B,D,F,C,K,J,M,n,s,U,E,G,S,I,m]
       ·linarith only[A,B,D,C,N,K,J,M,n,U,E,G,S,I,m,YD]
       ·linarith only[A,B,D,F,C,N,K,J,n,U,E,G,S,I,W,m]
       ·linarith only[A,B,D,F,C,N,K,J,M,n,U,E,G,S,I,m]
       ·linarith only[A,B,D,F,C,K,J,M,n,s,U,E,G,S,I,m]
      ·linarith only[A,B,D,F,C,K,J,n,s,U,E,G,S,I,W,R]
      ·linarith only[A,B,D,F,C,K,J,M,n,s,U,E,G,S,I,R]
      ·linarith only[A,B,D,F,C,K,J,M,n,s,U,E,G,S,I,R]
   ·linarith only[A,B,D,F,C,K,J,h.pay.floor,av,rb,s,o,U,E,G,d]
  ·obtain ⟨l,S⟩:=ugc (mix) E (by decide)
   rcases h.noGPay with j|⟨j,YF⟩|j
   ·linarith only[A,F,C,N,h.b0,YA,az,hz.hw,E,j]
   ·rcases h.cash67 with I|⟨I,Q⟩
    ·linarith only[A,j,I]
    ·linarith only[A,B,D,F,C,K,J,h.pay.floor,yn,ya,s,o,U,E,G,S,Q]
   ·rcases h.ucJ with ⟨I,Q⟩|⟨I,Q⟩|⟨I,Q,f,W⟩|⟨I,Q,f,W⟩|⟨I,Q,f,W⟩|⟨I,Q,f,W⟩|⟨I,Q,f,W⟩
    ·linarith only[A,B,D,F,C,J,av,s,o,U,az,E,G,S,j,Q]
    ·linarith only[A,B,D,O,V,J,M,un,n,s,o,E,G,S,j,Q]
    ·linarith only[A,B,D,F,C,N,K,J,M,n,U,E,G,S,I,W]
    ·linarith only[A,B,D,O,C,J,M,un,n,s,o,U,E,G,S,W]
    ·linarith only[A,B,D,C,N,K,J,n,s,U,E,G,S,I,f,W]
    ·linarith only[A,B,D,O,V,J,M,un,n,s,o,E,G,S,j,W]
    ·linarith only[A,B,D,O,V,J,M,un,n,s,o,E,G,S,j,W]
  ·obtain ⟨l,S⟩:=ugT (mix) E (by decide)
   linarith only[A,B,D,F,C,K,J,h.pay.floor,av,rb,s,o,U,E,G,S]
  ·rcases uqo (mix) E (by decide) with ⟨l,S,d⟩|⟨l,S,d⟩|⟨l,S⟩
   ·rcases ubS h.q.hp (by decide) (7) with j|j
    ·linarith only[A,C,s,YC,E,j]
    ·rcases h.ucJ with ⟨I,Q⟩|⟨I,Q⟩|⟨I,Q,f,W⟩|⟨I,Q,f,W⟩|⟨I,Q,f,W⟩|⟨I,Q,f,W⟩|⟨I,Q,f,W⟩
     ·linarith only[A,B,D,V,J,P,uv,av,uk,s,kz,E,G,d,j,Q]
     ·linarith only[A,B,D,V,J,YA,P,n,s,kz,E,G,d,j,I]
     ·linarith only[A,B,D,O,h.b0,J,YA,P,n,s,E,G,d,I,Q,f]
     ·linarith only[A,B,D,O,V,J,YA,n,s,E,G,d,I,Q,f,W]
     ·linarith only[A,B,D,O,V,J,YA,P,n,s,E,G,d,I,Q,f]
     ·linarith only[A,B,D,O,V,J,YA,n,s,E,G,d,I,Q,f,W]
     ·linarith only[A,B,D,O,V,J,YA,n,s,E,G,d,I,Q,f,W]
   ·rcases ubS h.q.hp (by decide) (7) with j|j
    ·linarith only[A,C,s,YC,E,j]
    ·linarith only[A,B,D,V,J,P,n,uv,uk,s,kz,E,G,d,j]
   ·rcases ubS h.q.hp (by decide) (15) with j|j
    ·linarith only[A,C,s,YC,l,j]
    ·rcases ubV hb0 (by decide) (-3) with I|I
     ·linarith only[A,B,D,V,J,P,n,uv,uk,s,kz,YC,G,S,I]
     ·rcases h.cash67 with R|⟨R,g⟩
      ·linarith only[A,B,D,V,J,YA,P,n,s,kz,G,S,j,I,R]
      ·rcases h.fix with m|⟨m,YD,YH⟩
       ·linarith only[A,R,m]
       ·linarith only[A,B,D,O,V,J,P,av,uk,G,S,j,I,R,g,YD]
 ·intro k r e w a H G c b v i p T u z L xT yT yW yJ h lev hb0 m g hw hf hp cost mix jet
  norm_num[ubJ] at lev
  subst H
  obtain ⟨re,un,um,ut,d,n,uk,ur,ue,s,x,ay,W,rb⟩:=h.basics
  have A:=le_max_right (T-2) 0
  have B:=h.pay.pole.1
  have C:=h.q.he.2
  have D:=h.pay.pos
  have F:=h.q.hi
  have K:=h.q.hL
  have N:=h.bi
  have Q:=h.q.hv.1
  have S:=h.so
  have V:=h.q.hv.2
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ef,gr,her,lf⟩:=h.outside m hw hf
  obtain ⟨cost,more⟩:=cost
  simp only[ubq,psiSpec] at mix
  rcases cost with ⟨E,J⟩|⟨E,J⟩|⟨E,J,P⟩|⟨E,J,P⟩|⟨E,J⟩
  ·rcases ulh (ucN mix hp) E (by decide) with ⟨R,M⟩|⟨R,M,O⟩
   ·rcases hf with I|I
    ·linarith only[A,K,C,F,h.q.hK,N,D,B,h.pay.floor,n,uk,W,m,g,J,M,I]
    ·linarith only[A,K,C,F,Q,N,S,D,B,n,s,x,W,m,E,J,M,I]
   ·rcases hf with I|I
    ·linarith only[A,K,C,F,N,S,D,B,un,d,W,m,J,R,O,I]
    ·linarith only[A,K,C,F,Q,N,S,D,B,n,s,x,W,m,E,J,O,I]
  ·obtain ⟨R,M,O⟩:=uet (ucN mix hp) E (by decide)
   rcases hf with I|I
   ·linarith only[A,K,C,F,N,S,D,B,d,W,m,g,E,J,O,I]
   ·rcases h.far1 m more E with U|U
    ·rcases ubS h.q.hp (by decide) (34) with j|j
     ·linarith only[A,C,Q,V,h.q.ha,h.b0,S,m,E,I,j]
     ·rcases h.vCases with f|⟨f,YA,YG,YF,YE,l⟩
      ·linarith only[A,K,C,F,N,S,D,B,n,s,x,W,E,J,O,I,j,f]
      ·linarith only[A,K,C,F,V,N,S,D,B,W,m,E,J,O,I,YA,l]
    ·linarith only[A,K,C,F,Q,N,S,D,B,n,s,x,W,E,J,O,I,U]
  ·rcases umh (ucN mix hp) E (by decide) with ⟨R,M,O⟩|⟨R,M⟩
   ·rcases hf with I|I
    ·linarith only[A,C,F,N,S,D,B,un,d,W,m,E,P,M,O,I]
    ·rcases h.bucket m with U|⟨U,o⟩|⟨U,o⟩|⟨U,o⟩
     ·rcases h.vCases with j|⟨j,YD,YI,YC,YH,YB⟩
      ·linarith only[A,h.q.hc,F,N,D,B,ut,n,ef,her,E,P,M,O,I,U,j]
      ·rcases ubS h.q.hp (by decide) (32) with f|f
       ·linarith only[A,C,m,R,I,YD,YC,f]
       ·linarith only[A,h.q.hc,F,V,N,S,D,B,g,E,P,M,O,U,YB,f]
     ·linarith only[A,C,F,Q,N,S,D,B,n,s,x,P,R,M,O,I,U,o]
     ·linarith only[A,C,F,Q,N,S,D,B,n,s,x,W,P,R,M,O,I,U]
     ·linarith only[A,C,F,Q,N,S,D,B,n,s,x,P,R,M,O,I,U,o]
   ·linarith only[A,K,C,F,V,N,B,h.pay.floor,d,n,W,hw,gr,her,P,R,M]
  ·obtain ⟨R,M⟩:=uqh (ucN mix hp) E (by decide)
   linarith only[A,K,C,F,V,N,B,h.pay.floor,d,n,W,hw,gr,her,E,P,M]
  ·obtain ⟨R,M⟩:=uqi (ucN mix hp) E (by decide)
   linarith only[A,K,C,F,V,N,B,h.pay.floor,d,n,W,hw,gr,her,E,J,M]
 ·intro k r e w a H G c b v i p T u z L xT yT yW yJ h lev U ie hk hs hv hL hX cost mix jet logs
  norm_num[ubJ] at lev
  subst H
  obtain ⟨re,l,x,S,f,j,uk,g,o,m,n,ay,d,rb⟩:=h.basics
  have A:=le_max_right (T-2) 0
  have B:=h.pay.pos
  have C:=h.q.he.2
  have D:=h.q.hi
  have E:=h.pay.pole.1
  have F:=h.q.hc
  have K:=h.bi
  have N:=h.so
  have P:=h.q.hv.2
  have Q:=h.q.hv.1
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have rv:2*v≤r:=by have :=h.q.hv;have :=h.q.hr;by_cases t:v=1<;>[have :=hv t;skip]<;>omega
  obtain ⟨M,nu,lmu,xmu,nuq,rest,eqn⟩:=cost
  obtain ⟨R,nu2,lmu2,xmu2,nuq2,rest2,eqn2⟩:=mix
  obtain ⟨U67,nu,lmu,xmu,nuq,um67,ur67⟩:=uq7 nu lmu xmu nuq nu2 lmu2 xmu2 nuq2
  rcases h.step U with I|I
  ·specialize eqn I
   simp only[Mode53.spec,ubL,ubM] at eqn
   specialize eqn2 I
   simp only[ubq,psiSpec] at eqn2
   rcases uz3 eqn eqn2 um67 ur67 (by decide) with ⟨⟨wx0,wx1⟩,⟨wx2,wx3⟩⟩|⟨⟨wx0,wx1,wx2,wx3⟩,⟨wx4,wx5,wx6,wx7⟩⟩|⟨⟨wx0,wx1,wx2,wx3⟩,⟨wx4,wx5,wx6,wx7⟩⟩|⟨⟨wx0,wx1,wx2⟩,⟨wx3,wx4,wx5⟩⟩
   ·rcases nu with J|J
    ·linarith only[A,F,C,D,Q,K,N,B,E,j,m,n,U,hs,hL,wx0,wx1,wx3,J]
    ·linarith only[A,F,C,D,P,K,N,B,S,f,U,hs,hL,wx0,wx1,wx3,J]
   ·rcases nu with J|J
    ·linarith only[A,F,C,D,Q,K,N,B,E,j,m,n,U,hs,wx0,wx1,wx3,wx7,J]
    ·linarith only[A,F,C,D,P,K,N,B,S,f,U,hs,wx0,wx1,wx3,wx7,J]
   ·rcases nu with J|J
    ·linarith only[A,F,C,D,Q,K,N,B,E,j,m,n,U,hs,wx0,wx1,wx3,wx7,J]
    ·rcases ubS h.q.hp (by decide) (15) with O|O
     ·linarith only[A,F,C,P,K,N,B,x,S,U,hk,wx0,wx1,wx3,wx7,J,O]
     ·linarith only[A,F,D,K,N,B,x,S,f,ie,hs,I,wx1,wx3,wx7,O]
   ·rcases nu with J|J
    ·linarith only[A,F,C,D,K,N,B,E,l,j,o,hs,rv,lmu,I,wx2,wx5,J]
    ·rcases uca nuq with O|⟨O,YE⟩
     ·linarith only[A,F,C,D,P,K,N,B,S,f,hs,I,wx0,wx2,wx5,J,O]
     ·rcases h.vCases with V|⟨V,YD,YC,YB,YA,s⟩
      ·linarith only[A,F,D,K,B,re,S,uk,g,o,hs,I,wx0,wx2,wx5,V]
      ·linarith only[A,F,C,D,K,N,B,E,hs,rv,I,wx0,wx2,wx5,V,s]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,ubL,ubM] at y
   have y2:=rest2 (by omega)
   simp only[ubq,psiSpec] at y2
   have y71:-192+3*U67≤yT:=by linarith only[y,um67]
   have w71:-128+2*U67≤yW:=by linarith only[y2,ur67]
   rcases nu with W|W
   ·linarith only[A,C,D,Q,K,N,B,E,j,m,n,d,hs,hL,lmu,I,y71,w71,W]
   ·linarith only[A,C,D,K,N,B,S,f,o,d,hs,rv,lmu,I,y71,w71,W]
 ·intro k r e w a H G c b v i p T u z L xT yT yW yJ h lev hb0 high cost restY mainY jr jm logs ex
  norm_num[ubJ] at lev
  subst H
  obtain ⟨re,un,um,d,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have A:=le_max_right (T-2) 0
  have B:=high.eq
  have C:=h.q.he.2
  have D:=h.q.hv.1
  have F:=h.q.hv.2
  have I:=h.q.hL
  have K:=h.q.hc
  have M:=h.pay.pos
  have N:=h.bi
  have R:=high.w2
  have W:=h.q.hi
  have l:=h.so
  have YD:=h.pay.pole.1
  have YG:=h.b0
  have YH:=h.q.ha
  have YN:=high.w5
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have hg:=high.hi
  have ie:=high.src
  have hw:r+1≤w:=high.hw
  obtain ⟨lm,la,lb⟩:=h.peak high
  obtain ⟨rest,hb2,hb3,one,se⟩:=cost
  rcases h.bucket hg with E|⟨E,x⟩|⟨E,x⟩|⟨E,x⟩
  ·specialize one E
   simp only[Main,Mode53.spec,ubL,ubM] at one
   have extra:=mainY E
   simp only[Main,ubq,psiSpec] at extra
   rcases one with ⟨J,Q,f,YJ⟩|⟨J,Q,f⟩|⟨J,Q,f⟩|⟨J,Q⟩|⟨J,Q,f,YJ⟩|⟨J,Q,f⟩|⟨J,Q,f,_⟩|⟨J,Q⟩
   ·obtain ⟨V,S,U,o⟩:=compatibleMain67x0 (extra) J (by decide)
    linarith only[A,D,F,YH,YG,l,hg,hw,B,J]
   ·obtain ⟨V,S,U⟩:=compatibleMain67x1 (extra) J (by decide)
    linarith only[A,D,F,YH,YG,l,hg,hw,B,J]
   ·obtain ⟨V,S,U⟩:=uqj (extra) J (by decide)
    linarith only[A,K,C,D,YG,l,M,d,av,hg,hw,B,la,J,Q,f,U]
   ·have ineq:=ex rfl rfl E J
    obtain ⟨V,S⟩:=uqk (extra) J (by decide)
    rcases ubS h.q.hp (by decide) (28) with P|P
    ·linarith only[A,K,I,C,D,YG,l,M,YD,av,yn,ya,hg,B,J,Q,ineq,P]
    ·rcases step53 k (35) with O|O
     ·linarith only[A,K,I,D,YG,l,M,d,av,ie,B,E,J,Q,ineq,P,O]
     ·rcases h.cash67 with j|⟨j,YF⟩
      ·linarith only[A,K,I,C,W,N,l,M,un,d,av,hg,B,J,Q,ineq,P]
      ·linarith only[A,K,I,C,W,N,l,M,av,B,E,J,Q,ineq,P,O,YF]
   ·obtain ⟨V,S,U,o⟩:=uql (extra) J (by decide)
    rcases ubS h.q.hp (by decide) (25) with P|P
    ·linarith only[A,K,C,D,YG,M,YD,av,yn,ya,hg,B,la,J,Q,YJ,o,P]
    ·linarith only[A,K,W,N,l,M,d,uv,av,ie,B,E,J,Q,YJ,o,P]
   ·obtain ⟨V,S,U⟩:=uqm (extra) J (by decide)
    rcases ubS h.q.hp (by decide) (22) with P|P
    ·linarith only[A,K,I,C,W,D,YG,M,d,av,hg,B,la,J,f,U,P]
    ·rcases step53 e (0) with O|O
     ·linarith only[A,K,I,W,N,l,M,d,av,ie,B,E,J,f,U,P,O]
     ·linarith only[A,K,I,W,F,N,l,M,YD,uv,E,J,f,U,P,O]
   ·obtain ⟨V,S,U,_⟩:=uiO (extra) J (by decide)
    rcases h.ubv high with ⟨P,m⟩|⟨P,m,YE,YC⟩|⟨P,m,YE,YC⟩|⟨P,m,YE,YC,YP⟩|⟨P,m,YE,YC,YP⟩
    ·rcases h.cash67 with O|⟨O,n⟩
     ·linarith only[A,P,O]
     ·linarith only[A,K,C,F,N,h.pay.floor,uv,av,B,R,lm,E,J,Q,f,U,n]
    ·rcases ubS h.q.hp (by decide) (21) with O|O
     ·rcases step53 p (194) with j|j
      ·rcases ubS h.q.hp (by decide) (20) with YB|YB
       ·linarith only[A,C,D,F,YH,hg,lm,YB]
       ·linarith only[A,K,N,d,ie,B,R,E,J,Q,f,U,P,m,YE,YC,YB]
      ·linarith only[A,K,N,un,d,av,B,R,lm,E,J,Q,f,U,YE,O,j]
     ·rcases h.ueM high with ⟨j,YF⟩|j|⟨j,YF,YQ,YK⟩|⟨j,YF,YQ,YK⟩
      ·linarith only[A,P,j]
      ·linarith only[A,K,h.q.he.1,W,N,d,ie,B,E,J,Q,f,U,P,YC,O,j]
      ·rcases ubS (show (a-a%2)%2=0 by omega) (by decide) (0) with YB|YB
       ·linarith only[A,ay,YF,YB]
       ·linarith only[A,K,W,N,d,ie,B,E,J,Q,f,U,P,m,YE,O,YK]
      ·linarith only[A,K,W,N,d,ie,B,E,J,Q,f,U,P,m,YE,O,YK]
    ·rcases h.vCases with O|⟨O,n,YA,g,YI,YO⟩
     ·rcases ubS h.q.hp (by decide) (20) with j|j
      ·linarith only[A,C,F,YH,hg,lm,m,j]
      ·rcases step53 i (0) with YB|YB
       ·linarith only[A,K,C,N,d,B,lm,E,J,Q,f,U,P,YC,O,j,YB]
       ·linarith only[A,C,m,O,YB]
     ·linarith only[A,C,W,R,YE,O,n]
    ·linarith only[A,K,D,F,N,d,ie,B,lm,E,J,Q,f,U,P,m,YC]
    ·rcases ubS h.q.hp (by decide) (25) with O|O
     ·rcases ubS h.q.hp (by decide) (21) with j|j
      ·linarith only[A,D,F,hg,ie,B,lm,m,j]
      ·linarith only[A,K,h.q.he.1,D,N,d,ie,B,lm,E,J,Q,f,U,P,YC,j]
     ·linarith only[A,K,h.q.he.1,D,N,d,ie,B,YN,E,J,Q,f,U,P,YC,O]
   ·obtain ⟨V,S⟩:=ued (extra) J (by decide)
    rcases se E J with ⟨P,m⟩|P
    ·simp only at m
     rcases h.ubv high with ⟨O,n⟩|⟨O,n,YA,g⟩|⟨O,n,YA,g⟩|⟨O,n,YA,g,YI⟩|⟨O,n,YA,g,YI⟩
     ·rcases h.cash67 with j|⟨j,YF⟩
      ·linarith only[A,O,j]
      ·linarith only[A,K,I,C,F,N,h.pay.floor,uv,av,B,R,lm,E,J,S,m,YF]
     ·linarith only[A,K,I,C,D,F,N,d,B,R,E,J,S,m,O,YA,g]
     ·rcases ubS h.q.hp (by decide) (20) with j|j
      ·linarith only[A,C,F,YH,hg,lm,n,j]
      ·linarith only[A,K,I,C,N,d,uv,ie,B,R,YN,E,J,S,m,O,g]
     ·linarith only[A,K,I,D,F,N,d,ie,B,lm,E,J,S,m,O,n,g]
     ·linarith only[A,K,I,C,D,N,d,ie,B,lm,E,J,S,m,O,n,g]
    ·rcases h.ubv high with ⟨O,n⟩|⟨O,n,YA,g⟩|⟨O,n,YA,g⟩|⟨O,n,YA,g,YI⟩|⟨O,n,YA,g,YI⟩
     ·linarith only[A,K,I,C,F,N,h.pay.floor,av,yn,ya,B,R,lm,E,Q,S,P,n]
     ·linarith only[A,K,I,C,D,F,N,d,B,R,E,Q,S,P,O,YA,g]
     ·linarith only[A,K,I,C,N,d,uv,ie,B,R,YN,E,Q,S,P,O,g]
     ·linarith only[A,K,I,D,F,N,d,ie,B,lm,E,Q,S,P,O,n,g]
     ·linarith only[A,K,I,D,F,N,d,ie,B,lm,E,Q,S,P,O,n,g]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,ubL,ubM] at y
   have y2:=restY (by omega)
   simp only[ubq,psiSpec] at y2
   rcases hb2 E with s|⟨s,YM⟩|s
   ·linarith only[A,I,C,W,D,YG,l,M,d,av,B,la,E,x,y,y2,s]
   ·linarith only[A,C,W,D,YG,l,M,d,av,B,la,E,x,y,y2,s,YM]
   ·rcases h.ubv high with ⟨V,S⟩|⟨V,S,U,o⟩|⟨V,S,U,o⟩|⟨V,S,U,o,YL⟩|⟨V,S,U,o,YL⟩
    ·rcases h.cash67 with P|⟨P,m⟩
     ·linarith only[A,V,P]
     ·linarith only[A,I,C,N,M,h.pay.floor,uv,av,B,R,lm,E,x,y,y2,s,m]
    ·rcases step53 p (53) with P|P
     ·linarith only[A,I,D,F,N,d,B,E,x,y,y2,s,V,S,U,o,P]
     ·rcases h.vCases with O|⟨O,n,YA,g,YI,YO⟩
      ·linarith only[A,I,N,d,yn,ya,B,lm,E,x,y,y2,s,V,U,o,P,O]
      ·linarith only[A,I,C,F,N,YD,B,R,E,x,y,y2,s,o,O,n,YO]
    ·rcases h.vCases with P|⟨P,m,YE,YC,YP,YR⟩
     ·linarith only[A,I,C,N,d,yn,ya,B,lm,E,x,y,y2,s,V,S,o,P]
     ·linarith only[A,C,W,R,U,P,m]
    ·linarith only[A,I,D,F,N,d,ie,B,lm,E,x,y,y2,s,V,S,o]
    ·linarith only[A,I,D,F,N,d,ie,B,lm,E,x,y,y2,s,V,S,o]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,ubL,ubM] at y
   have y2:=restY (by omega)
   simp only[ubq,psiSpec] at y2
   rcases hb3 E with s|⟨s,YM,YS⟩|s
   ·linarith only[A,I,C,W,D,YG,l,M,d,av,cm,B,la,E,y,y2,s]
   ·rcases ubS h.q.hp (by decide) (63) with V|V
    ·linarith only[A,C,D,F,YH,lm,E,V]
    ·linarith only[A,C,W,N,l,M,d,av,cm,B,R,E,y,y2,s,YM,V]
   ·rcases h.ubv high with ⟨V,S⟩|⟨V,S,U,o⟩|⟨V,S,U,o⟩|⟨V,S,U,o,YL⟩|⟨V,S,U,o,YL⟩
    ·linarith only[A,I,C,F,N,h.pay.floor,un,av,cm,B,R,lm,E,y,y2,s,S]
    ·linarith only[A,I,C,D,F,N,d,cm,B,R,E,y,y2,s,V,U,o]
    ·linarith only[A,I,C,F,N,d,uv,cm,B,R,YN,E,y,y2,s,V,o]
    ·linarith only[A,I,D,F,N,d,cm,ie,B,lm,E,y,y2,s,V,S,o]
    ·linarith only[A,I,C,D,N,d,cm,ie,B,lm,E,y,y2,s,V,S,o]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,ubL,ubM] at y
   have y2:=restY (by omega)
   simp only[ubq,psiSpec] at y2
   linarith only[A,I,C,W,N,l,M,d,av,B,R,lm,la,E,x,y,y2]
end ProximityPrize.SubmissionBinaryLower.ube.ubf
end
namespace ProximityPrize.SubmissionBinaryLower.uga.Frame
open Lean (RArray)
open FQ RationalRows ube.ubf
set_option maxRecDepth 25000
set_option maxHeartbeats 240000000
theorem LF5088 (z:Site74) (pay:∀ (d:Line53) (C E:ℤ),ule .d .psi 64 d C E → 0≤d.total 64 z.db (2*z.dt+z.du) (z.back+z.boost) z.dt z.x14 ((z.x18-z.x19)/2) z.x10 (z.x17+z.x15-z.x19) (z.x15-2*z.x19) (z.x4+z.x5) z.x5 z.x6 (z.x8-z.x27) z.joint z.cr z.xr z.sr+C*z.mix+E*z.JB):F5088 z:=by
 have h:=pay ⟨26996069,18981227,-22971422,5171360,13451320,-18622540,-3069928,0,448820,8600555,448302,710741,-7970164,0,743398,0,185958⟩ (553843) (0) ⟨by decide,by decide,by decide,jet75dv385k0⟩
 dsimp only [F5088,holds,coords,R5088,qval,coord]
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
theorem LF5188 (z:Site74) (pay:∀ (d:Line53) (C E:ℤ),ule .d .psi 128 d C E → 0≤d.total 128 z.db (2*z.dt+z.du) (z.back+z.boost) z.dt z.x14 ((z.x18-z.x19)/2) z.x10 (z.x17+z.x15-z.x19) (z.x15-2*z.x19) (z.x4+z.x5) z.x5 z.x6 (z.x8-z.x27) z.joint z.cr z.xr z.sr+C*z.mix+E*z.JB):F5188 z:=by change (0:ℚ)≤0;exact le_rfl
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
theorem LF5260 (z:Site74) (pay:∀ (d:Line53),ub6 .a 64 d → 0≤T0 64 z d):F5260 z:=by change (0:ℚ)≤0;exact le_rfl
end ProximityPrize.SubmissionBinaryLower.uga.Frame

section
set_option maxHeartbeats 95000000
set_option maxRecDepth 7600
namespace ProximityPrize.SubmissionBinaryLower.ube.ubf
theorem cast75xbig271k0:MixRules62 .psi 2048 ⟨18634892,15617016,-22356506,4711866,12361245,-17072971,-3440298,0,862944,23476774,271738,1832332,-6601110,456817,641892,122477,393311⟩ 21071:=by
 constructor
 ·intro k r e w a H c b v i p T u z L xT yT yW h lev hb0 hz cost mix
  norm_num[ubJ] at lev
  obtain ⟨re,un,um,g,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have A:=h.q.hc
  have B:=h.q.hv.1
  have E:=h.q.hv.2
  have F:=h.pay.pos
  have G:=h.q.hL
  have I:=h.bi
  have J:=h.q.hX
  have K:=h.cz
  have P:=h.q.hr
  have S:=h.q.he.2
  have U:=h.q.hi
  have j:=h.q.he.1
  have s:=h.limit
  have l:=h.pay.pole.1
  have YD:=h.so
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ez,m,O,kz,YB,az,ar⟩:=h.noG hz
  simp only[Zero,ubq,psiSpec] at mix
  change Zero45 _ _ _ _ _ at cost
  rcases cost with ⟨C,D,f,W⟩|⟨C,D⟩|⟨C,D⟩|⟨C,D⟩|⟨C,D⟩
  ·rcases uqn (mix) C (by omega) with ⟨d,M,YA,x⟩|⟨d,M,YA,x,YH⟩
   ·rcases h.cash67 with R|⟨R,YC⟩
    ·rcases h.ucJ with ⟨N,Q⟩|⟨N,Q⟩|⟨N,Q,o,n⟩|⟨N,Q,o,n⟩|⟨N,Q,o,n⟩|⟨N,Q,o,n⟩|⟨N,Q,o,n⟩
     ·linarith only[lev,R,N]
     ·rcases ubS h.q.hp (by omega) (0) with V|V
      ·rcases step53 i (0) with YF|YF
       ·linarith only[lev,A,P,h.b0,I,K,F,re,un,g,m,O,C,D,f,W,x]
       ·rcases step53 k (-1) with YE|YE
        ·linarith only[lev,A,B,P,YD,K,F,l,uk,ez,D,f,W,d,x,YF,YE]
        ·linarith only[lev,A,E,P,I,K,F,l,ez,m,C,D,f,W,x,YF,YE]
      ·linarith only[lev,A,U,I,K,F,g,uv,ez,O,kz,D,f,W,x,R,V]
     ·linarith only[lev,A,S,U,I,K,F,g,ez,O,C,D,f,W,x,R,Q,o]
     ·linarith only[lev,A,S,U,I,K,F,g,ez,O,C,D,f,W,x,R,Q,o]
     ·linarith only[lev,A,S,U,I,K,F,g,ez,O,C,D,f,W,x,R,Q,o]
     ·linarith only[lev,A,S,B,I,K,g,ez,O,C,D,f,W,x,R,Q,o,n]
     ·linarith only[lev,A,S,B,I,K,g,ez,O,C,D,f,W,x,R,Q,o,n]
    ·rcases ubS h.q.hp (by omega) (0) with N|N
     ·rcases ubS h.modT (by omega) (0) with V|V
      ·linarith only[lev,B,m,R,N,V]
      ·linarith only[lev,A,U,I,K,F,re,un,m,O,YB,C,D,f,W,x,V]
     ·linarith only[lev,A,S,U,I,YD,K,F,ez,m,C,D,f,W,x,R,N]
   ·linarith only[lev,A,U,I,YD,F,l,un,ue,m,O,C,D,f,W,x,YH,lev]
  ·rcases uhz (mix) C (by omega) with ⟨d,M⟩|⟨d,M,YA⟩
   ·rcases h.noGPay with R|⟨R,YC⟩|R
    ·linarith only[lev,j,B,E,h.b0,YD,az,hz.hw,C,lev,R]
    ·linarith only[lev,A,G,J,j,B,E,P,I,K,h.pay.floor,av,m,O,C,D,M,lev,YC]
    ·rcases h.ucJ with ⟨N,Q⟩|⟨N,Q⟩|⟨N,Q,o,n⟩|⟨N,Q,o,n⟩|⟨N,Q,o,n⟩|⟨N,Q,o,n⟩|⟨N,Q,o,n⟩
     ·linarith only[lev,A,G,J,B,P,I,K,av,ez,m,O,hz.hw,C,D,M,lev,R,Q]
     ·linarith only[lev,A,G,J,S,U,I,K,s,un,g,ez,m,C,D,M,lev,R,Q]
     ·linarith only[lev,A,G,J,B,E,P,I,K,s,g,m,O,C,D,M,lev,N,n]
     ·linarith only[lev,A,G,J,S,B,I,K,s,un,g,ue,m,O,C,D,M,lev,n]
     ·linarith only[lev,A,G,J,B,E,I,K,re,g,O,hz.hw,C,D,M,lev,N,o,n]
     ·linarith only[lev,A,G,J,S,U,I,K,s,un,g,ez,m,O,C,D,M,lev,n]
     ·rcases h.zero67 with V|V|V|⟨V,YG⟩|V|V|V
      ·linarith only[lev,N,V]
      ·linarith only[lev,Q,V]
      ·linarith only[lev,A,G,J,j,B,E,P,I,K,s,g,O,C,D,M,lev,N,V]
      ·linarith only[lev,A,G,J,B,E,P,I,K,s,g,ez,O,C,D,M,lev,N,YG]
      ·linarith only[lev,A,G,J,j,B,E,P,I,K,g,O,C,D,M,lev,N,n,V]
      ·linarith only[lev,A,G,J,B,E,P,I,K,s,g,ez,O,C,D,M,lev,N,V]
      ·linarith only[lev,A,G,J,B,E,P,I,K,s,g,ez,O,C,D,M,lev,N,V]
   ·linarith only[lev,A,G,J,j,B,E,I,h.pay.floor,um,rb,m,O,az,C,D,M,YA,lev]
  ·obtain ⟨d,M⟩:=ugc (mix) C (by omega)
   rcases h.noGPay with R|⟨R,YC⟩|R
   ·linarith only[lev,j,B,E,h.b0,YD,az,hz.hw,C,lev,R]
   ·linarith only[lev,A,G,J,j,B,E,P,I,K,h.pay.floor,av,m,O,C,D,M,lev,YC]
   ·linarith only[lev,A,G,J,B,E,P,I,K,l,un,av,m,O,C,D,M,lev,R]
  ·obtain ⟨d,M⟩:=ugT (mix) C (by omega)
   linarith only[lev,A,G,J,j,B,E,I,K,h.pay.floor,um,rb,m,O,az,C,D,M,lev]
  ·rcases uqo (mix) C (by omega) with ⟨d,M,YA⟩|⟨d,M,YA⟩|⟨d,M⟩
   ·linarith only[lev,A,G,U,I,YD,K,F,g,uk,ez,kz,YB,C,D,M,YA,lev]
   ·linarith only[lev,A,G,J,U,I,YD,F,g,uk,ez,kz,YB,C,D,M,YA,lev]
   ·linarith only[lev,A,G,J,U,I,YD,K,F,g,uk,ez,kz,YB,D,d,M,lev]
 ·intro k r e w a H G c b v i p T u z L xT yT yW h lev hb0 W V hw hf hp cost mix
  norm_num[ubJ] at lev
  obtain ⟨re,g,um,o,j,f,l,ur,ue,m,n,ay,s,rb⟩:=h.basics
  have A:=h.pay.pole.1
  have D:=h.q.hX
  have E:=h.q.hL
  have F:=h.pay.pos
  have K:=h.q.hi
  have M:=h.q.he.1
  have O:=h.q.hc
  have Q:=h.cz
  have S:=h.bi
  have U:=h.q.hv.2
  have x:=h.so
  have d:=h.q.hv.1
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ef,gr,her,lf⟩:=h.outside W hw hf
  obtain ⟨cost,more⟩:=cost
  simp only[ubq,psiSpec] at mix
  rcases cost with ⟨B,C⟩|⟨B,C⟩|⟨B,C,R⟩|⟨B,C,R⟩|⟨B,C⟩
  ·rcases ulh (ucN mix hp) B (by omega) with ⟨N,I⟩|⟨N,I,P⟩
   ·rcases hf with J|J
    ·linarith only[lev,O,E,D,K,U,S,Q,A,h.pay.floor,g,f,l,W,V,lf,C,I,lev,J]
    ·linarith only[lev,O,E,D,M,K,d,h.b0,x,Q,F,A,f,m,n,W,B,C,I,lev,J]
   ·rcases hf with J|J
    ·linarith only[lev,O,E,D,M,K,S,x,Q,F,o,j,W,V,C,N,P,lev,J]
    ·linarith only[lev,O,E,D,M,K,d,h.b0,x,Q,F,A,f,m,n,W,B,C,P,lev,J]
  ·obtain ⟨N,I,P⟩:=uet (ucN mix hp) B (by omega)
   rcases hf with J|J
   ·linarith only[lev,O,E,D,M,K,S,x,Q,F,o,j,W,V,B,C,P,lev,J]
   ·linarith only[lev,O,E,D,M,d,h.b0,S,x,Q,F,A,f,m,n,W,B,C,P,lev,J]
  ·rcases umh (ucN mix hp) B (by omega) with ⟨N,I,P⟩|⟨N,I⟩
   ·linarith only[lev,O,D,M,K,S,x,Q,F,o,j,V,gr,her,B,R,I,P,lev]
   ·linarith only[lev,E,D,K,U,S,Q,A,h.pay.floor,j,f,s,V,hw,gr,her,R,N,I,lev]
  ·obtain ⟨N,I⟩:=uqh (ucN mix hp) B (by omega)
   linarith only[lev,E,D,U,h.b0,S,Q,A,h.pay.floor,j,f,s,V,hw,gr,her,B,R,I,lev]
  ·obtain ⟨N,I⟩:=uqi (ucN mix hp) B (by omega)
   linarith only[lev,E,D,K,U,S,Q,A,h.pay.floor,j,f,s,V,hw,gr,her,B,C,I,lev]
 ·intro k r e w a H G c b v i p T u z L xT yT yW h lev P V hk hs hv hL hX cost mix
  norm_num[ubJ] at lev
  obtain ⟨g,s,x,W,j,f,d,m,o,S,U,ay,n,l⟩:=h.basics
  have A:=h.pay.pos
  have B:=h.q.he.1
  have C:=h.pay.pole.1
  have D:=h.q.hi
  have I:=h.q.hc
  have J:=h.so
  have K:=h.cz
  have N:=h.bi
  have O:=h.q.hv.1
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have rv:2*v≤r:=by have :=h.q.hv;have :=h.q.hr;by_cases t:v=1<;>[have :=hv t;skip]<;>omega
  obtain ⟨M,nu,lmu,xmu,nuq,rest,eqn⟩:=cost
  obtain ⟨R,nu2,lmu2,xmu2,nuq2,rest2,eqn2⟩:=mix
  obtain ⟨U67,nu,lmu,xmu,nuq,um67,ur67⟩:=uq7 nu lmu xmu nuq nu2 lmu2 xmu2 nuq2
  rcases h.step P with F|F
  ·specialize eqn F
   simp only[Mode53.spec,ubL,ubM] at eqn
   specialize eqn2 F
   simp only[ubq,psiSpec] at eqn2
   rcases uz3 eqn eqn2 um67 ur67 (by omega) with ⟨⟨wx0,wx1⟩,⟨wx2,wx3⟩⟩|⟨⟨wx0,wx1,wx2,wx3⟩,⟨wx4,wx5,wx6,wx7⟩⟩|⟨⟨wx0,wx1,wx2,wx3⟩,⟨wx4,wx5,wx6,wx7⟩⟩|⟨⟨wx0,wx1,wx2⟩,⟨wx3,wx4,wx5⟩⟩
   ·rcases nu with E|E
    ·linarith only[lev,I,B,D,O,N,J,K,A,C,f,S,U,P,hs,lmu,xmu,wx0,wx1,wx3,lev,E]
    ·linarith only[lev,I,B,D,N,J,K,A,W,j,P,V,hs,hX,lmu,wx0,wx1,wx3,lev,E]
   ·rcases nu with E|E
    ·linarith only[lev,I,B,D,O,N,J,K,A,C,f,S,U,P,hs,xmu,wx0,wx1,wx3,wx7,lev,E]
    ·linarith only[lev,I,B,D,N,J,K,A,W,j,P,V,hs,wx0,wx1,wx2,wx3,wx7,lev,E]
   ·rcases nu with E|E
    ·linarith only[lev,I,B,D,O,N,J,K,A,C,f,S,U,P,hs,lmu,xmu,wx0,wx3,wx7,lev,E]
    ·linarith only[lev,I,B,D,N,J,K,A,W,j,P,V,hs,lmu,wx0,wx2,wx3,wx7,lev,E]
   ·rcases nu with E|E
    ·linarith only[lev,I,D,h.q.hr,N,J,K,A,C,m,o,S,U,V,hs,lmu,xmu,F,wx2,wx5,lev,E]
    ·linarith only[lev,I,B,D,h.q.hr,N,J,K,A,C,m,hs,rv,F,wx0,wx1,wx2,wx5,lev]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,ubL,ubM] at y
   have y2:=rest2 (by omega)
   simp only[ubq,psiSpec] at y2
   have y71:(-3*H)+3*U67≤yT:=by linarith only[lev,y,um67]
   have w71:(-2*H)+2*U67≤yW:=by linarith only[lev,y2,ur67]
   rcases nu with Q|Q
   ·linarith only[lev,B,D,O,J,K,A,C,f,S,U,n,hk,hs,hL,hX,lmu,F,y71,w71,lev,Q]
   ·linarith only[lev,B,D,N,J,K,A,W,m,n,V,hs,rv,lmu,xmu,F,y71,w71,lev,Q]
 ·intro k r e w a H G c b v i p T u z L xT yT yW h lev hb0 high cost restY mainY _
  norm_num[ubJ] at lev
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have A:=high.eq
  have B:=h.q.hv.1
  have C:=h.q.he.1
  have E:=h.q.hc
  have F:=h.q.hX
  have K:=h.pay.pole.1
  have M:=h.q.hL
  have N:=h.q.hi
  have O:=h.cz
  have P:=high.w2
  have R:=h.pay.pos
  have V:=h.bi
  have g:=h.so
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have hg:=high.hi
  have d:=high.src
  have hw:r+1≤w:=high.hw
  obtain ⟨lm,la,lb⟩:=h.peak high
  obtain ⟨rest,hb2,hb3,one,se⟩:=cost
  rcases h.bucket hg with I|⟨I,l⟩|⟨I,l⟩|⟨I,l⟩
  ·specialize one I
   simp only[Main,Mode53.spec,ubL,ubM] at one
   have extra:=mainY I
   simp only[Main,ubq,psiSpec] at extra
   rcases one with ⟨D,J,Q,YA⟩|⟨D,J,Q⟩|⟨D,J,Q⟩|⟨D,J⟩|⟨D,J,Q,YA⟩|⟨D,J,Q⟩|⟨D,J,Q,_⟩|⟨D,J⟩
   ·obtain ⟨x,f,n,YE⟩:=compatibleMain67x0 (extra) D (by omega)
    linarith only[lev,B,h.q.hv.2,h.q.ha,h.b0,g,hg,hw,A,D,lev]
   ·obtain ⟨x,f,n⟩:=compatibleMain67x1 (extra) D (by omega)
    linarith only[lev,B,h.q.hv.2,h.q.ha,h.b0,g,hg,hw,A,D,lev]
   ·obtain ⟨x,f,n⟩:=uqj (extra) D (by omega)
    linarith only[lev,E,F,B,h.b0,g,O,R,K,av,yn,ya,hg,d,hw,A,D,J,Q,n,lev]
   ·obtain ⟨x,f⟩:=uqk (extra) D (by omega)
    linarith only[lev,E,M,F,C,N,B,h.b0,g,O,R,K,av,yn,ya,hg,A,D,J,f,lev]
   ·obtain ⟨x,f,n,YE⟩:=uql (extra) D (by omega)
    linarith only[lev,E,C,N,B,h.b0,g,O,R,K,av,yn,ya,hg,A,D,J,Q,YA,YE,lev]
   ·obtain ⟨x,f,n⟩:=uqm (extra) D (by omega)
    rcases ubS h.q.hp (by omega) (716) with U|U
    ·linarith only[lev,E,M,B,h.b0,g,O,R,K,av,yn,ya,hg,d,A,D,J,Q,n,lev,U]
    ·linarith only[lev,E,M,C,N,B,h.b0,g,O,R,K,av,yn,ya,hg,A,D,J,Q,n,U]
   ·obtain ⟨x,f,n,_⟩:=uiO (extra) D (by omega)
    rcases h.ubv high with ⟨U,j⟩|⟨U,j,YC,s⟩|⟨U,j,YC,s⟩|⟨U,j,YC,s,YG⟩|⟨U,j,YC,s,YG⟩
    ·linarith only[lev,E,F,C,N,V,O,h.pay.floor,av,d,A,P,lm,I,D,J,Q,n,lev,j]
    ·linarith only[lev,E,F,C,N,B,V,O,ut,A,P,I,D,J,Q,n,lev,U,j,s]
    ·linarith only[lev,E,F,N,V,O,ut,d,P,high.w5,lm,I,D,J,Q,n,lev,U,j,s]
    ·linarith only[lev,E,F,C,B,V,O,ut,d,A,lm,I,D,J,Q,n,lev,U,j,s]
    ·linarith only[lev,E,F,C,B,V,O,ut,d,A,lm,I,D,J,Q,n,lev,U,j,s]
   ·obtain ⟨x,f⟩:=ued (extra) D (by omega)
    rcases se I D with ⟨U,j⟩|U
    ·simp only at j
     rcases h.ubv high with ⟨S,W⟩|⟨S,W,o,m⟩|⟨S,W,o,m⟩|⟨S,W,o,m,YB⟩|⟨S,W,o,m,YB⟩
     ·rcases h.cash67 with YD|⟨YD,YF⟩
      ·linarith only[lev,S,YD]
      ·linarith only[lev,E,M,F,C,N,V,O,av,d,A,P,lm,I,D,f,j,lev,S,YF]
     ·linarith only[lev,E,M,F,C,N,B,V,O,ut,A,P,I,D,f,j,lev,S,W,m]
     ·linarith only[lev,E,M,F,N,V,O,ut,d,P,high.w5,lm,I,D,f,j,lev,S,W,m]
     ·linarith only[lev,E,M,F,C,B,V,O,ut,d,A,lm,I,D,f,j,lev,S,W,m]
     ·linarith only[lev,E,M,F,C,B,V,O,ut,d,A,lm,I,D,f,j,lev,S,W,m]
    ·rcases h.ubv high with ⟨S,W⟩|⟨S,W,o,m⟩|⟨S,W,o,m⟩|⟨S,W,o,m,YB⟩|⟨S,W,o,m,YB⟩
     ·linarith only[lev,E,M,F,C,N,V,O,h.pay.floor,av,d,A,P,lm,I,J,f,U,lev,W]
     ·linarith only[lev,E,M,F,C,N,B,V,O,ut,A,P,I,J,f,U,lev,S,W,m]
     ·linarith only[lev,E,M,F,N,V,O,ut,d,P,high.w5,lm,I,J,f,U,lev,S,W,m]
     ·linarith only[lev,E,M,F,C,B,V,O,ut,d,A,lm,I,J,f,U,lev,S,W,m]
     ·linarith only[lev,E,M,F,C,B,V,O,ut,d,A,lm,I,J,f,U,lev,S,W,m]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,ubL,ubM] at y
   have y2:=restY (by omega)
   simp only[ubq,psiSpec] at y2
   linarith only[lev,M,F,C,N,B,V,g,O,R,K,av,yn,ya,A,P,I,l,y,y2,lev]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,ubL,ubM] at y
   have y2:=restY (by omega)
   simp only[ubq,psiSpec] at y2
   linarith only[lev,M,F,C,N,B,V,g,O,R,K,av,yn,ya,cm,A,P,I,y,y2,lev]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,ubL,ubM] at y
   have y2:=restY (by omega)
   simp only[ubq,psiSpec] at y2
   linarith only[lev,M,F,C,N,V,g,O,R,K,av,yn,ya,A,P,lm,I,l,y,y2,lev]
end ProximityPrize.SubmissionBinaryLower.ube.ubf
end
namespace ProximityPrize.SubmissionBinaryLower.uga.Frame
open Lean (RArray)
open FQ RationalRows ube.ubf
set_option maxRecDepth 25000
set_option maxHeartbeats 240000000
theorem LF5191 (z:Site74) (pay:∀ (d:Line53) (C:ℤ),udV .psi 2048 d C → 0≤T0 2048 z d+C*z.mix):F5191 z:=by
 have h:=pay ⟨18634892,15617016,-22356506,4711866,12361245,-17072971,-3440298,0,862944,23476774,271738,1832332,-6601110,456817,641892,122477,393311⟩ (21071) ⟨by decide,by decide,by decide,cast75xbig271k0⟩
 dsimp only [F5191,holds,coords,R5191,qval,coord]
 norm_num [Line53.total,Line53.offset] at h
 linear_combination (2:ℚ)/1*h
end ProximityPrize.SubmissionBinaryLower.uga.Frame

section
set_option maxHeartbeats 95000000
set_option maxRecDepth 7600
namespace ProximityPrize.SubmissionBinaryLower.ube.ubf
theorem cast75xp821k0:MixRules62 .aux 1024 ⟨81305358,75313000,-114999980,29242082,28258033,-57499975,-6949228,0,20996832,124244993,0,14205828,-25967050,6866215,1567203,0,306506⟩ 1129319:=by
 constructor
 ·intro k r e w a H c b v i p T u z L xT yT yW h lev hb0 hz cost mix
  norm_num[ubJ] at lev
  subst H
  obtain ⟨re,W,um,m,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have B:=h.q.hc
  have C:=h.q.hi
  have E:=h.q.he.1
  have F:=h.pay.pole.1
  have G:=h.q.hL
  have I:=h.cz
  have J:=h.bi
  have P:=h.q.hr
  have o:=h.q.he.2
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨x,S,M,d,s,az,ar⟩:=h.noG hz
  simp only[Zero,ubq,auxSpec] at mix
  change Zero45 _ _ _ _ _ at cost
  rcases cost with ⟨A,D,YB,Q⟩|⟨A,D⟩|⟨A,D⟩|⟨A,D⟩|⟨A,D⟩
  ·rcases uqn (mix) A (by decide) with ⟨j,K,n,V⟩|⟨j,K,n,V,YA⟩
   ·rcases h.vCases with O|⟨O,l,YF,YE,YD,YC⟩
    ·rcases h.ucJ with ⟨R,N⟩|⟨R,N⟩|⟨R,N,U,f⟩|⟨R,N,U,f⟩|⟨R,N,U,f⟩|⟨R,N,U,f⟩|⟨R,N,U,f⟩
     ·linarith only[B,C,h.q.hs,J,I,W,ue,M,A,D,Q,V,O,R]
     ·rcases step53 i (0) with g|g
      ·linarith only[B,h.q.hK,h.b0,J,I,re,W,m,M,A,D,Q,V,O]
      ·linarith only[B,h.q.hv.2,P,h.q.hK,h.so,I,W,m,x,A,D,Q,V,g]
     ·linarith only[B,o,C,J,I,W,m,M,A,D,Q,V,O,N,U]
     ·linarith only[B,o,C,J,I,W,m,M,A,D,Q,V,O,N,U]
     ·linarith only[B,o,C,J,I,W,m,M,A,D,Q,V,O,N,U]
     ·linarith only[B,o,C,J,I,W,m,M,A,D,Q,V,O,N,U]
     ·linarith only[B,o,C,J,I,W,m,M,A,D,Q,V,O,N,U]
    ·linarith only[B,C,J,I,F,W,x,S,d,A,D,Q,V,O]
   ·linarith only[B,C,J,F,W,S,M,d,s,A,D,Q,V,YA]
  ·rcases uhz (mix) A (by decide) with ⟨j,K⟩|⟨j,K,n⟩
   ·rcases h.noGPay with O|⟨O,l⟩|O
    ·linarith only[E,h.q.hv.1,h.q.hv.2,h.b0,h.so,az,hz.hw,A,O]
    ·linarith only[B,G,E,C,P,J,I,W,S,M,A,D,K,O]
    ·rcases h.ucJ with ⟨R,N⟩|⟨R,N⟩|⟨R,N,U,f⟩|⟨R,N,U,f⟩|⟨R,N,U,f⟩|⟨R,N,U,f⟩|⟨R,N,U,f⟩
     ·linarith only[B,G,E,C,P,J,I,W,S,M,A,D,K,R]
     ·linarith only[B,G,C,J,I,h.limit,W,m,uv,x,S,A,D,K,N]
     ·linarith only[B,G,E,C,P,J,I,W,m,S,M,A,D,K]
     ·linarith only[B,G,E,C,P,J,I,W,m,S,M,A,D,K]
     ·linarith only[B,G,E,C,P,J,I,W,m,S,M,A,D,K]
     ·linarith only[B,G,E,C,J,I,W,m,ue,S,M,A,D,K]
     ·linarith only[B,G,E,C,P,J,I,W,m,S,M,A,D,K]
   ·linarith only[B,G,E,C,P,J,F,W,S,M,A,D,K,n]
  ·obtain ⟨j,K⟩:=ugc (mix) A (by decide)
   rcases h.noGPay with O|⟨O,l⟩|O
   ·linarith only[E,h.q.hv.1,h.q.hv.2,h.b0,h.so,az,hz.hw,A,O]
   ·linarith only[B,G,E,C,P,J,I,W,S,M,A,D,K,O]
   ·linarith only[B,G,E,C,P,J,I,F,W,S,M,A,D,K]
  ·obtain ⟨j,K⟩:=ugT (mix) A (by decide)
   linarith only[B,G,E,C,P,J,I,F,W,S,M,A,D,K]
  ·rcases uqo (mix) A (by decide) with ⟨j,K,n⟩|⟨j,K,n⟩|⟨j,K⟩
   ·linarith only[B,G,C,h.b0,h.so,I,F,m,x,d,s,A,D,n]
   ·linarith only[B,G,C,h.b0,h.so,F,m,x,d,s,A,D,K,n]
   ·linarith only[B,G,C,h.b0,h.so,I,F,m,x,d,s,D,j,K]
 ·intro k r e w a H G c b v i p T u z L xT yT yW h lev hb0 R P hw hf hp cost mix
  norm_num[ubJ] at lev
  subst H
  obtain ⟨l,o,d,f,m,j,s,x,g,V,W,ay,Q,rb⟩:=h.basics
  have A:=h.pay.pole.1
  have C:=h.q.hi
  have F:=h.q.he.1
  have J:=h.q.hL
  have K:=h.cz
  have S:=h.so
  have U:=h.b0
  have n:=h.q.hv.2
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ef,gr,her,lf⟩:=h.outside R hw hf
  obtain ⟨cost,more⟩:=cost
  simp only[ubq,auxSpec] at mix
  rcases cost with ⟨B,D⟩|⟨B,D⟩|⟨B,D,O⟩|⟨B,D,O⟩|⟨B,D⟩
  ·rcases ulh (ucN mix hp) B (by decide) with ⟨N,I⟩|⟨N,I,M⟩
   ·rcases hf with E|E
    ·linarith only[J,h.q.he.2,C,h.bi,S,K,A,o,s,Q,R,P,D,I,E]
    ·linarith only[J,F,C,U,S,K,A,j,V,W,Q,R,P,B,D,I,E]
   ·rcases hf with E|E
    ·linarith only[J,F,C,U,S,K,A,f,Q,R,P,D,N,M,E]
    ·linarith only[J,F,C,U,S,K,A,j,V,W,Q,R,P,B,D,M,E]
  ·obtain ⟨N,I,M⟩:=uet (ucN mix hp) B (by decide)
   rcases hf with E|E
   ·linarith only[J,F,C,U,S,K,A,f,Q,R,P,B,D,M,E]
   ·linarith only[J,F,C,U,S,K,A,j,V,W,Q,R,P,B,D,M,E]
  ·rcases umh (ucN mix hp) B (by decide) with ⟨N,I,M⟩|⟨N,I⟩
   ·rcases hf with E|E
    ·linarith only[F,C,U,S,K,A,f,Q,R,P,B,O,I,M,E]
    ·linarith only[F,C,U,S,K,A,j,V,W,Q,R,P,her,O,I,M,E]
   ·linarith only[J,C,n,h.bi,K,A,f,Q,P,hw,gr,her,O,N,I]
  ·obtain ⟨N,I⟩:=uqh (ucN mix hp) B (by decide)
   linarith only[J,C,n,h.bi,K,A,m,Q,P,hw,gr,her,B,O,I]
  ·obtain ⟨N,I⟩:=uqi (ucN mix hp) B (by decide)
   linarith only[J,C,n,h.bi,K,A,m,Q,P,hw,gr,her,B,D,I]
 ·intro k r e w a H G c b v i p T u z L xT yT yW h lev O N hk hs hv hL hX cost mix
  norm_num[ubJ] at lev
  subst H
  obtain ⟨re,n,l,S,g,m,uk,W,ue,U,V,ay,j,rb⟩:=h.basics
  have A:=h.pay.pole.1
  have B:=h.q.he.1
  have C:=h.q.hi
  have E:=h.q.hc
  have I:=h.so
  have J:=h.cz
  have K:=h.b0
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have rv:2*v≤r:=by have :=h.q.hv;have :=h.q.hr;by_cases t:v=1<;>[have :=hv t;skip]<;>omega
  obtain ⟨M,nu,lmu,xmu,nuq,rest,eqn⟩:=cost
  obtain ⟨R,nu2,lmu2,xmu2,nuq2,rest2,eqn2⟩:=mix
  obtain ⟨U67,nu,lmu,xmu,nuq,um67,ur67⟩:=uq7 nu lmu xmu nuq nu2 lmu2 xmu2 nuq2
  rcases h.step O with F|F
  ·specialize eqn F
   simp only[Mode53.spec,ubL,ubM] at eqn
   specialize eqn2 F
   simp only[ubq,auxSpec] at eqn2
   rcases u1e eqn eqn2 um67 ur67 (by decide) with ⟨⟨wx0,wx1⟩,⟨wx2,wx3⟩⟩|⟨⟨wx0,wx1,wx2,wx3⟩,⟨wx4,wx5,wx6,wx7⟩⟩|⟨⟨wx0,wx1,wx2,wx3⟩,⟨wx4,wx5,wx6,wx7⟩⟩|⟨⟨wx0,wx1,wx2⟩,⟨wx3,wx4,wx5⟩⟩
   ·rcases nu with D|D
    ·linarith only[E,B,C,K,I,J,A,S,U,V,O,N,hk,hL,wx0,wx1,wx3,D]
    ·linarith only[E,B,C,K,I,J,A,S,O,N,hk,hL,wx0,wx1,wx3,D]
   ·rcases nu with D|D
    ·linarith only[E,B,C,K,I,J,A,S,U,V,O,N,hk,wx0,wx1,wx3,wx7,D]
    ·linarith only[E,B,C,K,I,J,A,S,O,N,hk,wx0,wx1,wx3,wx7,D]
   ·rcases nu with D|D
    ·linarith only[E,B,C,K,I,J,A,S,U,V,O,N,hk,wx0,wx1,wx3,wx7,D]
    ·rcases h.vCases with P|⟨P,d,x,s,o,f⟩
     ·linarith only[E,B,C,K,I,J,A,S,O,hk,wx0,wx1,wx3,wx7,D,P]
     ·linarith only[E,C,K,I,J,A,O,N,hk,wx0,wx1,wx3,wx7,D,P,f]
   ·rcases nu with D|D
    ·linarith only[E,B,C,h.q.hr,K,I,J,A,m,W,N,hk,lmu,F,wx2,wx5,D]
    ·linarith only[E,B,C,h.q.hr,K,I,J,A,W,N,hk,F,wx0,wx2,wx5]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,ubL,ubM] at y
   have y2:=rest2 (by omega)
   simp only[ubq,auxSpec] at y2
   have y71:-3072+3*U67≤yT:=by linarith only[y,um67]
   have w71:-4096+2*U67≤yW:=by linarith only[y2,ur67]
   rcases nu with Q|Q
   ·linarith only[B,C,K,I,J,A,n,m,j,N,hs,rv,lmu,F,y71,w71,Q]
   ·linarith only[B,C,K,I,J,A,W,j,N,hk,rv,lmu,F,y71,w71,Q]
 ·intro k r e w a H G c b v i p T u z L xT yT yW h lev hb0 high cost restY mainY _
  norm_num[ubJ] at lev
  subst H
  obtain ⟨re,g,um,d,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have A:=high.eq
  have B:=h.pay.pole.1
  have D:=h.q.he.1
  have E:=h.q.hc
  have I:=h.q.hi
  have M:=h.cz
  have P:=h.q.hL
  have R:=high.w2
  have S:=h.q.hv.1
  have f:=h.bi
  have j:=h.b0
  have o:=h.so
  have YB:=h.q.hv.2
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have x:=high.hi
  have n:=high.src
  have hw:r+1≤w:=high.hw
  obtain ⟨l,la,lb⟩:=h.peak high
  obtain ⟨rest,hb2,hb3,one,se⟩:=cost
  rcases h.bucket x with K|⟨K,s⟩|⟨K,s⟩|⟨K,s⟩
  ·specialize one K
   simp only[Main,Mode53.spec,ubL,ubM] at one
   have extra:=mainY K
   simp only[Main,ubq,auxSpec] at extra
   rcases one with ⟨C,F,J,YC⟩|⟨C,F,J⟩|⟨C,F,J⟩|⟨C,F⟩|⟨C,F,J,YC⟩|⟨C,F,J⟩|⟨C,F,J,_⟩|⟨C,F⟩
   ·obtain ⟨m,V,N,YF⟩:=compatibleMain67x0 (extra) C (by decide)
    linarith only[S,YB,h.q.ha,j,o,x,hw,A,C]
   ·obtain ⟨m,V,N⟩:=compatibleMain67x1 (extra) C (by decide)
    linarith only[S,YB,h.q.ha,j,o,x,hw,A,C]
   ·obtain ⟨m,V,N⟩:=uqj (extra) C (by decide)
    linarith only[E,S,j,o,M,B,g,av,x,n,hw,A,C,F,J,N]
   ·obtain ⟨m,V⟩:=uqk (extra) C (by decide)
    linarith only[E,P,D,I,j,o,M,B,g,av,x,n,A,C,F,V]
   ·obtain ⟨m,V,N,YF⟩:=uql (extra) C (by decide)
    linarith only[E,D,I,j,o,M,B,g,av,x,n,A,C,F,YC,YF]
   ·obtain ⟨m,V,N⟩:=uqm (extra) C (by decide)
    rcases ubS h.q.hp (by decide) (358) with O|O
    ·rcases step53 i (0) with U|U
     ·linarith only[E,P,S,j,M,B,g,av,x,A,la,C,J,N,O,U]
     ·linarith only[E,P,S,j,o,M,B,d,yn,ya,x,n,A,C,J,N,U]
    ·rcases ubS (show (a-a%2)%2=0 by omega) (by decide) (0) with U|U
     ·linarith only[E,P,D,I,f,M,B,d,ay,n,A,K,C,J,N,O,U]
     ·linarith only[E,P,D,I,j,o,M,B,d,ya,x,n,A,C,J,N,U]
   ·obtain ⟨m,V,N,_⟩:=uiO (extra) C (by decide)
    rcases h.vCases with O|⟨O,YA,YK,YJ,YI,YH⟩
    ·rcases h.ubv high with ⟨U,W⟩|⟨U,W,YE,YD⟩|⟨U,W,YE,YD⟩|⟨U,W,YE,YD,YG⟩|⟨U,W,YE,YD,YG⟩
     ·linarith only[E,D,I,f,M,av,A,R,l,K,C,F,J,N,O,U]
     ·rcases ubS h.q.hp (by decide) (341) with Q|Q
      ·linarith only[E,f,M,g,d,yn,ya,x,A,R,l,C,F,J,N,O,Q]
      ·linarith only[E,D,I,f,M,g,d,A,K,C,F,J,N,O,W,Q]
     ·rcases ubS h.q.hp (by decide) (341) with Q|Q
      ·linarith only[E,f,M,g,d,yn,ya,x,A,l,C,F,J,N,O,W,Q]
      ·linarith only[E,I,f,M,g,d,high.w5,K,C,F,J,N,O,W,Q]
     ·rcases ubS h.q.hp (by decide) (341) with Q|Q
      ·linarith only[S,YB,x,n,A,l,W,Q]
      ·linarith only[E,D,I,f,M,g,d,A,l,K,C,F,J,N,O,Q]
     ·rcases ubS h.q.hp (by decide) (341) with Q|Q
      ·linarith only[S,YB,x,n,A,l,W,Q]
      ·linarith only[E,D,I,f,M,g,d,A,l,K,C,F,J,N,O,Q]
    ·linarith only[E,I,f,M,B,n,A,R,K,C,F,J,N,O,YA,YH]
   ·obtain ⟨m,V⟩:=ued (extra) C (by decide)
    rcases se K C with ⟨O,YA⟩|O
    ·simp only at YA
     linarith only[E,P,D,I,f,M,B,d,n,A,R,l,K,C,V,YA]
    ·linarith only[E,P,D,I,f,M,B,d,n,A,R,l,K,F,V,O]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,ubL,ubM] at y
   have y2:=restY (by omega)
   simp only[ubq,auxSpec] at y2
   linarith only[P,D,I,j,o,M,B,av,yn,ya,n,A,R,K,s,y,y2]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,ubL,ubM] at y
   have y2:=restY (by omega)
   simp only[ubq,auxSpec] at y2
   linarith only[P,D,I,j,o,M,B,av,yn,ya,cm,n,A,R,K,y,y2]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,ubL,ubM] at y
   have y2:=restY (by omega)
   simp only[ubq,auxSpec] at y2
   linarith only[P,D,I,j,o,M,B,av,yn,ya,n,A,R,K,s,y,y2]
end ProximityPrize.SubmissionBinaryLower.ube.ubf
end
namespace ProximityPrize.SubmissionBinaryLower.uga.Frame
open Lean (RArray)
open FQ RationalRows ube.ubf
set_option maxRecDepth 25000
set_option maxHeartbeats 240000000
theorem LF5208 (z:Site74) (pay:∀ (d:Line53) (C:ℤ),udV .aux 1024 d C → 0≤T0 1024 z d+C*z.mix):F5208 z:=by
 have h:=pay ⟨81305358,75313000,-114999980,29242082,28258033,-57499975,-6949228,0,20996832,124244993,0,14205828,-25967050,6866215,1567203,0,306506⟩ (1129319) ⟨by decide,by decide,by decide,cast75xp821k0⟩
 dsimp only [F5208,holds,coords,R5208,qval,coord]
 norm_num [Line53.total,Line53.offset] at h
 linear_combination (2:ℚ)/1*h
end ProximityPrize.SubmissionBinaryLower.uga.Frame

section
set_option maxHeartbeats 95000000
set_option maxRecDepth 7600
namespace ProximityPrize.SubmissionBinaryLower.ube.ubf
theorem cast75xh7k133:Rules53 .a 128 ⟨5073772,5073772,20,1181276,1355475,-2536611,-324398,0,1014237,1505637,0,660338,-1124765,338078,69925,0,56345⟩:=by
 constructor
 ·intro k r e w a H c b v i p T u z L xT yT h lev hb0 hz cost
  norm_num[ubJ] at lev
  subst H
  obtain ⟨re,U,um,S,uv,av,uk,x,m,yn,g,ay,cm,rb⟩:=h.basics
  have A:=h.q.hv.1
  have B:=h.q.hi
  have C:=h.q.hc
  have F:=h.q.he.2
  have K:=h.q.hL
  have N:=h.cz
  have P:=h.pay.pole.1
  have f:=h.q.hr
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ez,d,I,kz,s,l,ar⟩:=h.noG hz
  simp only[Mode53.zero,Zero,Mode53.spec] at cost
  rcases cost with ⟨D,E,R,G⟩|⟨D,E,R,G,Q⟩|⟨D,E⟩|⟨D,E,R⟩|⟨D,E⟩|⟨D,E,R⟩|⟨D,E,R⟩|⟨D,E⟩
  ·rcases h.ucJ with ⟨M,J⟩|⟨M,J⟩|⟨M,J,O,W⟩|⟨M,J,O,W⟩|⟨M,J,O,W⟩|⟨M,J,O,W⟩|⟨M,J,O,W⟩
   ·linarith only[C,B,A,h.q.hs,N,U,m,I,D,E,G,M]
   ·rcases ubS (show (a-a%2)%2=0 by omega) (by decide) (0) with V|V
    ·linarith only[C,B,A,h.q.hs,N,U,S,m,I,D,E,G]
    ·linarith only[C,B,A,N,h.limit,U,S,m,g,I,D,E,G,V]
   ·linarith only[C,F,B,A,N,U,S,I,D,E,G,J,O]
   ·linarith only[C,F,B,A,N,U,S,I,D,E,G,J,O]
   ·linarith only[C,F,B,A,N,U,S,I,D,E,G,J,O]
   ·linarith only[C,F,B,A,N,U,S,I,D,E,G,J,O]
   ·linarith only[C,F,B,A,N,U,S,I,D,E,G,J,O]
  ·rcases h.ucJ with ⟨M,J⟩|⟨M,J⟩|⟨M,J,O,W⟩|⟨M,J,O,W⟩|⟨M,J,O,W⟩|⟨M,J,O,W⟩|⟨M,J,O,W⟩
   ·linarith only[C,B,A,h.q.hs,U,m,I,D,E,G,Q,M]
   ·linarith only[C,B,A,h.q.hs,U,S,m,I,D,E,G,Q]
   ·linarith only[C,F,B,A,U,S,I,D,E,G,Q,J,O]
   ·linarith only[C,F,B,A,U,S,I,D,E,G,Q,J,O]
   ·linarith only[C,F,B,A,U,S,I,D,E,G,Q,J,O]
   ·linarith only[C,F,B,A,U,S,I,D,E,G,Q,J,O]
   ·linarith only[C,F,B,A,U,S,I,D,E,G,Q,J,O]
  ·rcases h.noGPay with M|⟨M,J⟩|M
   ·linarith only[h.q.he.1,A,h.q.hv.2,h.b0,h.so,l,hz.hw,D,M]
   ·linarith only[C,K,B,A,f,N,x,m,I,D,E,M]
   ·rcases h.ucJ with ⟨V,j⟩|⟨V,j⟩|⟨V,j,o,n⟩|⟨V,j,o,n⟩|⟨V,j,o,n⟩|⟨V,j,o,n⟩|⟨V,j,o,n⟩
    ·linarith only[C,K,h.q.he.1,B,A,N,m,I,D,E,V]
    ·linarith only[C,K,F,B,A,N,h.limit,U,S,m,D,E,j]
    ·linarith only[C,K,B,A,N,U,S,d,I,hz.hw,D,E]
    ·linarith only[C,K,B,A,f,N,U,S,m,I,D,E]
    ·linarith only[C,K,B,A,f,N,U,S,m,I,D,E]
    ·linarith only[C,K,B,A,f,N,U,S,m,I,D,E]
    ·linarith only[C,K,B,A,f,N,U,S,m,I,D,E]
  ·linarith only[C,K,B,A,f,P,x,m,I,D,E,R]
  ·linarith only[C,K,B,A,f,N,P,x,m,I,D,E]
  ·linarith only[C,K,F,B,A,h.b0,h.so,N,P,S,s,D,R]
  ·linarith only[C,K,F,B,A,h.b0,h.so,P,S,s,D,E,R]
  ·linarith only[C,K,F,B,A,h.b0,h.so,N,P,S,s,D,E]
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hb0 K n hw hf hp cost
  norm_num[ubJ] at lev
  subst H
  obtain ⟨j,U,V,J,R,s,W,S,f,P,Q,o,M,m⟩:=h.basics
  have A:=h.pay.pole.1
  have D:=h.q.hv.1
  have F:=h.q.hi
  have N:=h.q.hL
  have O:=h.q.he.2
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ef,gr,her,lf⟩:=h.outside K hw hf
  simp only[Mode53.far,Mode53.spec] at cost
  rcases ucN cost hp with ⟨C,B⟩|⟨C,B,E⟩|⟨C,B,E⟩|⟨C,B⟩
  ·rcases hf with I|I
   ·linarith only[N,O,F,D,h.q.hK,h.b0,h.so,h.cz,A,J,M,K,B,I]
   ·linarith only[N,O,F,D,h.b0,h.so,h.cz,A,J,P,Q,M,K,C,B,I]
  ·linarith only[N,F,D,h.b0,h.so,h.cz,A,J,M,K,gr,her,C,E]
  ·linarith only[F,D,h.b0,h.so,h.cz,A,J,M,K,gr,her,C,B,E]
  ·linarith only[N,O,F,D,h.cz,A,J,M,hw,gr,her,C,B]
 ·intro k r e w a H G c b v i p T u z L xT yT h lev S ie hk hs hv hL hX cost
  norm_num[ubJ] at lev
  subst H
  obtain ⟨o,d,g,U,x,f,l,n,j,V,W,ay,m,rb⟩:=h.basics
  have A:=h.pay.pole.1
  have B:=h.q.hv.1
  have D:=h.q.hi
  have E:=h.q.he.2
  have J:=h.q.hc
  have N:=h.cz
  have O:=h.so
  have P:=h.b0
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have rv:2*v≤r:=by have :=h.q.hv;have :=h.q.hr;by_cases t:v=1<;>[have :=hv t;skip]<;>omega
  obtain ⟨M,nu,lmu,xmu,nuq,rest,eqn⟩:=cost
  rcases h.step S with I|I
  ·specialize eqn I
   simp only[Mode53.spec,ubL,ubM] at eqn
   rcases eqn with ⟨F,K⟩|⟨F,K,R,Q⟩|⟨F,K,R,Q⟩|⟨F,K,R⟩
   ·rcases nu with C|C
    ·linarith only[J,E,D,B,P,O,N,A,f,V,W,S,hk,hL,F,K,C]
    ·linarith only[J,E,D,B,P,O,N,A,U,S,hk,hL,F,K,C]
   ·rcases nu with C|C
    ·linarith only[J,E,D,B,P,O,N,A,f,V,W,S,hk,F,K,Q,C]
    ·linarith only[J,E,D,B,P,O,N,A,U,S,hk,F,K,Q,C]
   ·rcases nu with C|C
    ·linarith only[J,E,D,B,P,O,N,A,f,V,W,S,hk,F,K,Q,C]
    ·linarith only[J,E,D,B,P,O,N,A,U,S,hk,F,K,Q,C]
   ·rcases nu with C|C
    ·linarith only[J,D,B,h.q.hs,P,O,N,A,f,j,V,W,hk,lmu,I,R,C]
    ·linarith only[J,D,B,h.q.hs,N,A,o,U,n,hk,I,F,R]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,ubL,ubM] at y
   rcases nu with F|F
   ·linarith only[E,D,B,P,O,N,A,U,j,V,W,m,hs,lmu,I,y,F]
   ·rcases uca nuq with C|⟨C,s⟩
    ·linarith only[E,D,B,P,O,N,A,U,m,hk,lmu,I,y,F,C]
    ·linarith only[D,B,h.q.hr,h.q.hs,N,A,n,j,m,hk,I,y,F,C]
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hb0 high cost
  norm_num[ubJ] at lev
  subst H
  obtain ⟨re,s,um,R,uv,av,uk,ur,ue,o,m,ay,cm,rb⟩:=h.basics
  have A:=h.q.hv.1
  have B:=high.eq
  have C:=h.pay.pole.1
  have E:=h.q.hc
  have F:=h.q.hi
  have I:=h.q.he.2
  have M:=h.q.hL
  have N:=h.cz
  have S:=h.b0
  have V:=h.q.he.1
  have n:=h.q.ha
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have x:=high.hi
  have ie:=high.src
  have hw:r+1≤w:=high.hw
  obtain ⟨W,la,lb⟩:=h.peak high
  obtain ⟨rest,hb2,hb3,one,se⟩:=cost
  rcases h.bucket x with J|⟨J,f⟩|⟨J,f⟩|⟨J,f⟩
  ·specialize one J
   simp only[Main,Mode53.spec,ubL,ubM] at one
   rcases one with ⟨D,K,O,g⟩|⟨D,K,O⟩|⟨D,K,O⟩|⟨D,K⟩|⟨D,K,O,g⟩|⟨D,K,O⟩|⟨D,K,O,_⟩|⟨D,K⟩
   ·linarith only[A,h.q.hv.2,n,S,h.so,x,hw,B,D]
   ·linarith only[A,h.q.hv.2,n,S,h.so,x,hw,B,D]
   ·linarith only[E,A,S,h.so,N,C,R,x,ie,hw,B,la,D,K,O]
   ·rcases ubS h.q.hp (by decide) (57) with P|P
    ·linarith only[E,M,I,A,S,N,C,R,o,m,x,B,la,D,K,P]
    ·linarith only[E,M,V,F,A,S,h.so,N,C,R,J,D,K,P]
   ·rcases ubS h.q.hp (by decide) (50) with P|P
    ·linarith only[I,A,h.q.hv.2,n,S,h.so,x,B,D,P]
    ·linarith only[E,F,A,S,N,C,R,o,m,x,B,la,D,K,g,P]
   ·rcases ubS h.q.hp (by decide) (44) with P|P
    ·linarith only[E,M,I,A,S,N,C,R,o,m,x,B,la,D,O,P]
    ·rcases step53 k (83) with Q|Q
     ·linarith only[E,M,A,S,h.so,N,s,R,ie,J,D,O,P,Q]
     ·rcases ubS (show (a-a%2)%2=0 by omega) (by decide) (0) with l|l
      ·rcases step53 e (0) with YD|YD
       ·linarith only[E,M,F,A,N,C,R,ie,J,D,O,P,Q]
       ·linarith only[E,M,F,A,N,C,R,ay,B,J,D,O,P,l,YD]
      ·linarith only[E,M,I,F,A,N,C,R,m,B,J,D,O,Q,l]
   ·rcases h.ubv high with ⟨P,U⟩|⟨P,U,YC,YB⟩|⟨P,U,YC,YB⟩|⟨P,U,YC,YB,YG⟩|⟨P,U,YC,YB,YG⟩
    ·linarith only[E,I,F,A,N,av,o,m,B,W,J,D,K,O,P]
    ·rcases ubS h.q.hp (by decide) (42) with Q|Q
     ·linarith only[E,I,A,n,N,s,R,x,B,W,D,K,O,Q]
     ·linarith only[E,V,F,A,N,s,R,B,J,D,K,O,U,Q]
    ·rcases ubS h.q.hp (by decide) (42) with Q|Q
     ·linarith only[I,n,x,B,high.w2,W,U,Q]
     ·linarith only[E,F,N,s,R,B,high.w2,W,J,D,K,O,U,Q]
    ·linarith only[E,V,F,A,N,s,R,B,W,J,D,K,O,U]
    ·linarith only[E,V,F,A,N,s,R,B,W,J,D,K,O,U]
   ·rcases se J D with ⟨P,U⟩|P
    ·simp only at U
     rcases h.ubv high with ⟨Q,j⟩|⟨Q,j,d,YA⟩|⟨Q,j,d,YA⟩|⟨Q,j,d,YA,YF⟩|⟨Q,j,d,YA,YF⟩
     ·linarith only[E,M,I,F,A,N,av,o,m,B,W,J,D,K,Q]
     ·linarith only[E,M,F,A,n,N,s,R,B,W,J,D,K,d]
     ·linarith only[E,M,I,F,A,N,s,R,o,m,B,W,J,D,K]
     ·linarith only[E,M,V,F,A,N,s,R,B,W,J,D,K,j]
     ·linarith only[E,M,V,F,A,N,s,R,B,W,J,D,K,j]
    ·linarith only[E,M,I,F,A,N,C,R,o,m,B,W,J,K,P]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,ubL,ubM] at y
   linarith only[M,I,F,A,S,N,C,R,o,m,B,W,la,J,f,y]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,ubL,ubM] at y
   linarith only[M,I,F,A,S,N,C,R,o,m,cm,B,W,la,J,y]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,ubL,ubM] at y
   rcases ubV hb0 (by decide) (26) with YE|YE
   ·linarith only[M,I,F,A,S,N,C,R,o,m,B,W,la,J,f,y]
   ·linarith only[M,I,F,A,S,N,C,R,o,m,cm,B,W,la,y,YE]
end ProximityPrize.SubmissionBinaryLower.ube.ubf
end
namespace ProximityPrize.SubmissionBinaryLower.uga.Frame
open Lean (RArray)
open FQ RationalRows ube.ubf
set_option maxRecDepth 25000
set_option maxHeartbeats 240000000
theorem LF5248 (z:Site74) (pay:∀ (d:Line53),ub6 .a 128 d → 0≤T0 128 z d):F5248 z:=by
 have h:=pay ⟨5073772,5073772,20,1181276,1355475,-2536611,-324398,0,1014237,1505637,0,660338,-1124765,338078,69925,0,56345⟩ ⟨by decide,by decide,by decide,cast75xh7k133⟩
 dsimp only [F5248,holds,coords,R5248,qval,coord]
 norm_num [Line53.total,Line53.offset] at h
 linear_combination (2:ℚ)/1*h
end ProximityPrize.SubmissionBinaryLower.uga.Frame

section
set_option maxHeartbeats 95000000
set_option maxRecDepth 7600
namespace ProximityPrize.SubmissionBinaryLower.ube.ubf
theorem cast75xs821k0:MixRules62 .aux 1024 ⟨500,500,20,45,70,25,-2,0,10,-124244944,0,0,121453,0,0,0,0⟩ 0:=by
 constructor
 ·intro k r e w a H c b v i p T u z L xT yT yW h lev hb0 hz cost mix
  norm_num[ubJ] at lev
  subst H
  obtain ⟨x,o,P,n,m,av,Q,O,s,f,j,ay,cm,d⟩:=h.basics
  have B:=h.q.hv.1
  have C:=h.q.he.1
  have D:=h.q.hi
  have E:=h.q.hc
  have J:=h.q.hr
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨l,V,M,g,K,az,ar⟩:=h.noG hz
  simp only[Zero,ubq,auxSpec] at mix
  change Zero45 _ _ _ _ _ at cost
  rcases cost with ⟨A,I,U,S⟩|⟨A,I⟩|⟨A,I⟩|⟨A,I⟩|⟨A,I⟩
  ·rcases uqn (mix) A (by decide) with ⟨F,G,N,R⟩|⟨F,G,N,R,W⟩
   ·linarith only[E,C,D,B,J,h.q.hs,O,K]
   ·linarith only[E,C,D,B,J,h.q.hs,O,K]
  ·rcases uhz (mix) A (by decide) with ⟨F,G⟩|⟨F,G,N⟩
   ·linarith only[E,C,D,B,J,O,M,A]
   ·linarith only[E,C,D,B,J,O,M,A]
  ·obtain ⟨F,G⟩:=ugc (mix) A (by decide)
   linarith only[E,C,D,B,J,O,M,A]
  ·obtain ⟨F,G⟩:=ugT (mix) A (by decide)
   linarith only[E,C,D,B,J,O,M,A]
  ·rcases uqo (mix) A (by decide) with ⟨F,G,N⟩|⟨F,G,N⟩|⟨F,G⟩
   ·linarith only[E,C,D,B,P,Q,K,A]
   ·linarith only[E,C,D,B,P,Q,K,A]
   ·linarith only[E,C,D,B,P,Q,K,F]
 ·intro k r e w a H G c b v i p T u z L xT yT yW h lev hb0 K n hw hf hp cost mix
  norm_num[ubJ] at lev
  subst H
  obtain ⟨j,W,M,U,S,x,P,V,f,Q,R,s,o,m⟩:=h.basics
  have B:=h.q.hv.1
  have C:=h.q.he.2
  have E:=h.q.hi
  have F:=h.q.hc
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ef,gr,her,lf⟩:=h.outside K hw hf
  obtain ⟨cost,more⟩:=cost
  simp only[ubq,auxSpec] at mix
  rcases cost with ⟨A,I⟩|⟨A,I⟩|⟨A,I,O⟩|⟨A,I,O⟩|⟨A,I⟩
  ·rcases ulh (ucN mix hp) A (by decide) with ⟨D,J⟩|⟨D,J,N⟩
   ·linarith only[F,C,E,B,h.b0,h.so,M,P,K,her]
   ·linarith only[F,C,E,B,h.b0,h.so,M,K,her,D]
  ·obtain ⟨D,J,N⟩:=uet (ucN mix hp) A (by decide)
   linarith only[F,C,E,B,h.b0,h.so,M,K,her,A]
  ·rcases umh (ucN mix hp) A (by decide) with ⟨D,J,N⟩|⟨D,J⟩
   ·linarith only[F,C,E,B,h.b0,M,K,ef,her,A]
   ·linarith only[F,C,E,B,M,K,hw,her,D]
  ·obtain ⟨D,J⟩:=uqh (ucN mix hp) A (by decide)
   linarith only[F,C,E,B,M,K,hw,her,A]
  ·obtain ⟨D,J⟩:=uqi (ucN mix hp) A (by decide)
   linarith only[F,C,E,B,M,K,hw,her,A]
 ·intro k r e w a H G c b v i p T u z L xT yT yW h lev I j hk hs hv hL hX cost mix
  norm_num[ubJ] at lev
  subst H
  obtain ⟨W,E,U,Q,P,n,V,S,F,N,O,m,K,f⟩:=h.basics
  have A:=h.q.hv.1
  have B:=h.q.he.2
  have D:=h.q.hi
  have J:=h.q.hc
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have rv:2*v≤r:=by have :=h.q.hv;have :=h.q.hr;by_cases t:v=1<;>[have :=hv t;skip]<;>omega
  obtain ⟨M,nu,lmu,xmu,nuq,rest,eqn⟩:=cost
  obtain ⟨R,nu2,lmu2,xmu2,nuq2,rest2,eqn2⟩:=mix
  obtain ⟨U67,nu,lmu,xmu,nuq,um67,ur67⟩:=uq7 nu lmu xmu nuq nu2 lmu2 xmu2 nuq2
  rcases h.step I with C|C
  ·specialize eqn C
   simp only[Mode53.spec,ubL,ubM] at eqn
   specialize eqn2 C
   simp only[ubq,auxSpec] at eqn2
   rcases u1e eqn eqn2 um67 ur67 (by decide) with ⟨⟨wx0,wx1⟩,⟨wx2,wx3⟩⟩|⟨⟨wx0,wx1,wx2,wx3⟩,⟨wx4,wx5,wx6,wx7⟩⟩|⟨⟨wx0,wx1,wx2,wx3⟩,⟨wx4,wx5,wx6,wx7⟩⟩|⟨⟨wx0,wx1,wx2⟩,⟨wx3,wx4,wx5⟩⟩
   ·linarith only[J,B,D,A,E,F,I,hk,hs]
   ·linarith only[J,B,D,A,E,F,I,hk,hs]
   ·linarith only[J,B,D,A,E,F,I,hk,hs]
   ·linarith only[J,B,D,A,E,F,I,hk,hs]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,ubL,ubM] at y
   have y2:=rest2 (by omega)
   simp only[ubq,auxSpec] at y2
   have y71:-3072+3*U67≤yT:=by linarith only[y,um67]
   have w71:-4096+2*U67≤yW:=by linarith only[y2,ur67]
   linarith only[B,D,A,E,F,K,hk,hs,C]
 ·intro k r e w a H G c b v i p T u z L xT yT yW h lev hb0 high cost restY mainY _
  norm_num[ubJ] at lev
  subst H
  obtain ⟨re,l,um,d,x,S,uk,g,ue,U,V,ay,s,rb⟩:=h.basics
  have B:=h.q.hv.1
  have C:=high.eq
  have D:=h.q.he.2
  have F:=h.q.hi
  have J:=h.q.hc
  have P:=h.b0
  have o:=h.so
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have R:=high.hi
  have ie:=high.src
  have hw:r+1≤w:=high.hw
  obtain ⟨W,la,lb⟩:=h.peak high
  obtain ⟨rest,hb2,hb3,one,se⟩:=cost
  rcases h.bucket R with E|⟨E,O⟩|⟨E,O⟩|⟨E,O⟩
  ·specialize one E
   simp only[Main,Mode53.spec,ubL,ubM] at one
   have extra:=mainY E
   simp only[Main,ubq,auxSpec] at extra
   rcases one with ⟨A,I,K,j⟩|⟨A,I,K⟩|⟨A,I,K⟩|⟨A,I⟩|⟨A,I,K,j⟩|⟨A,I,K⟩|⟨A,I,K,_⟩|⟨A,I⟩
   ·obtain ⟨N,M,Q,n⟩:=compatibleMain67x0 (extra) A (by decide)
    linarith only[B,h.q.hv.2,h.q.ha,P,o,R,hw,C,A]
   ·obtain ⟨N,M,Q⟩:=compatibleMain67x1 (extra) A (by decide)
    linarith only[B,h.q.hv.2,h.q.ha,P,o,R,hw,C,A]
   ·obtain ⟨N,M,Q⟩:=uqj (extra) A (by decide)
    linarith only[J,D,B,P,o,S,R,hw,C,la,A]
   ·obtain ⟨N,M⟩:=uqk (extra) A (by decide)
    linarith only[J,D,F,B,P,o,S,R,C,la,A]
   ·obtain ⟨N,M,Q,n⟩:=uql (extra) A (by decide)
    linarith only[J,D,F,B,P,o,S,R,C,la,A]
   ·obtain ⟨N,M,Q⟩:=uqm (extra) A (by decide)
    linarith only[J,D,F,B,P,o,S,R,C,la,A]
   ·obtain ⟨N,M,Q,_⟩:=uiO (extra) A (by decide)
    linarith only[J,D,F,B,S,U,V,R,C,W,A]
   ·obtain ⟨N,M⟩:=ued (extra) A (by decide)
    rcases se E A with ⟨f,m⟩|f
    ·simp only at m
     linarith only[J,D,F,B,S,U,V,R,C,W,A]
    ·linarith only[J,D,F,B,S,U,V,R,C,W,f]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,ubL,ubM] at y
   have y2:=restY (by omega)
   simp only[ubq,auxSpec] at y2
   linarith only[D,F,B,P,S,U,V,C,W,la,E,O]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,ubL,ubM] at y
   have y2:=restY (by omega)
   simp only[ubq,auxSpec] at y2
   linarith only[D,F,B,P,S,U,V,s,C,W,la,E]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,ubL,ubM] at y
   have y2:=restY (by omega)
   simp only[ubq,auxSpec] at y2
   linarith only[D,F,B,P,S,U,V,C,W,la,E,O]
end ProximityPrize.SubmissionBinaryLower.ube.ubf
end
namespace ProximityPrize.SubmissionBinaryLower.uga.Frame
open Lean (RArray)
open FQ RationalRows ube.ubf
set_option maxRecDepth 25000
set_option maxHeartbeats 240000000
theorem LF5209 (z:Site74) (pay:∀ (d:Line53) (C:ℤ),udV .aux 1024 d C → 0≤T0 1024 z d+C*z.mix):F5209 z:=by
 have h:=pay ⟨500,500,20,45,70,25,-2,0,10,-124244944,0,0,121453,0,0,0,0⟩ (0) ⟨by decide,by decide,by decide,cast75xs821k0⟩
 dsimp only [F5209,holds,coords,R5209,qval,coord]
 norm_num [Line53.total,Line53.offset] at h
 linear_combination (2:ℚ)/1*h
end ProximityPrize.SubmissionBinaryLower.uga.Frame

section
set_option maxHeartbeats 95000000
set_option maxRecDepth 7600
namespace ProximityPrize.SubmissionBinaryLower.ube.ubf
theorem cast75xp629k35:EvenRules53 32 ⟨408799647,284989442,-328773433,145296068,100200302,-166510857,-139692921,0,34130860,70020417,0,0,480775,0,0,0,0⟩:=by
 constructor
 ·intro k r e w a H c b v i p T u h lev hb0 hz cost
  norm_num[ubJ] at lev
  subst H
  obtain ⟨W,K,x,o,n,av,d,s,g,m,S,V,cm,l⟩:=h.basics
  have A:=h.q.hv.1
  have B:=h.q.hc
  have C:=h.q.hi
  have E:=h.so
  have F:=h.bi
  have O:=h.q.he.2
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ez,j,G,U,f,P,ar⟩:=h.noG hz
  rcases cost with J|J|J
  ·rcases ubS h.q.hp (by decide) (1) with R|R
   ·rcases h.ucJ with ⟨L,D⟩|⟨L,D⟩|⟨L,D,N,M⟩|⟨L,D,N,M⟩|⟨L,D,N,M⟩|⟨L,D,N,M⟩|⟨L,D,N,M⟩
    ·linarith only[B,C,A,F,E,K,G,U,J]
    ·rcases ubS h.q.hp (by decide) (0) with I|I
     ·rcases ubS (show (a-a%2)%2=0 by omega) (by decide) (0) with Q|Q
      ·linarith only[B,C,A,F,E,W,K,G,J]
      ·linarith only[B,A,F,E,h.limit,K,S,G,J,I,Q]
     ·linarith only[B,O,C,A,F,E,K,G,I]
    ·rcases ubS (show (a-a%2)%2=0 by omega) (by decide) (1) with I|I
     ·linarith only[B,A,F,E,K,V,G,P,J,D,I]
     ·linarith only[B,O,A,h.b0,F,E,K,S,J,D,I]
    ·rcases ubS (show (a-a%2)%2=0 by omega) (by decide) (1) with I|I
     ·linarith only[B,A,F,E,K,V,G,P,J,D,I]
     ·linarith only[B,C,A,F,E,K,S,G,J,D,I]
    ·linarith only[B,C,A,F,E,K,G,P,J,D]
    ·linarith only[B,C,A,F,E,K,G,P,J,D]
    ·linarith only[B,C,A,F,E,K,G,P,J,D]
   ·linarith only[B,O,C,A,F,E,K,J,R]
  ·linarith only[B,h.q.he.1,C,A,F,E,K,G,J]
  ·linarith only[B,O,C,A,F,E,K,U,J]
 ·intro k r e w a H G c b v i p T u h lev hb0 I O hw
  norm_num[ubJ] at lev
  subst H
  obtain ⟨N,F,V,S,R,n,W,U,M,P,Q,m,j,f⟩:=h.basics
  have B:=h.q.hc
  have C:=h.q.hv.2
  have D:=h.q.he.2
  have L:=h.so
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  rcases ubV hb0 (by decide) (0) with K|K
  ·rcases step53 i (0) with E|E
   ·rcases step53 k (0) with A|A
    ·rcases ubV hb0 (by decide) (-1) with J|J
     ·linarith only[B,D,C,h.q.hK,h.bi,L,F,I,A,J]
     ·linarith only[B,h.q.hv.1,h.q.hr,h.b0,L,F,M,I,E,A]
    ·linarith only[B,D,h.b0,h.bi,L,F,M,I,K,A]
   ·rcases step53 k (-1) with A|A
    ·linarith only[B,h.q.hv.1,C,h.b0,L,N,F,I,O,A]
    ·linarith only[B,D,C,h.bi,L,F,I,K,E,A]
  ·linarith only[B,D,h.q.hi,C,h.bi,L,F,I,hw,K]
 ·intro k r e w a H G c b v i p T u h lev hb0 high
  norm_num[ubJ] at lev
  subst H
  obtain ⟨re,J,um,l,g,av,uk,ur,ue,d,f,x,O,rb⟩:=h.basics
  have A:=h.q.he.2
  have B:=h.q.hi
  have C:=high.eq
  have I:=h.bi
  have K:=h.q.hv.1
  have M:=high.w2
  have Q:=h.so
  have R:=h.q.hc
  have V:=high.w5
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have U:=high.hi
  have j:=high.src
  have hw:r+1≤w:=high.hw
  obtain ⟨S,la,lb⟩:=h.peak high.toHigh53
  rcases ubV hb0 (by decide) (2) with N|N
  ·rcases ubS h.q.hp (by decide) (12) with D|D
   ·linarith only[A,K,h.b0,Q,J,O,U,C,la,N,D]
   ·rcases ubS (show (a-a%2)%2=0 by omega) (by decide) (0) with F|F
    ·linarith only[A,B,K,I,Q,J,x,O,C,N,D,F]
    ·rcases step53 k (19) with E|E
     ·linarith only[K,h.b0,Q,J,f,O,U,C,N,D,F,E]
     ·linarith only[A,B,I,Q,J,O,U,N,D,E]
  ·rcases h.bucket U with D|⟨D,P⟩|⟨D,P⟩|⟨D,P⟩
   ·rcases ubS h.q.hp (by decide) (11) with F|F
    ·rcases h.vCases with E|⟨E,W,s,o,n,m⟩
     ·rcases ubS (show (a-a%2)%2=0 by omega) (by decide) (1) with L|L
      ·linarith only[R,B,I,J,C,V,S,N,D,F,E]
      ·linarith only[R,I,J,f,j,V,S,N,D,F,E,L]
     ·linarith only[R,A,B,I,J,U,M,N,F,E]
    ·rcases h.vCases with E|⟨E,W,s,o,n,m⟩
     ·linarith only[R,h.q.he.1,B,I,J,V,N,D,F,E]
     ·linarith only[R,B,I,J,j,C,N,D,F,E,W]
   ·linarith only[A,B,I,Q,J,C,M,S,la,D,P]
   ·rcases ubV hb0 (by decide) (7) with F|F
    ·linarith only[A,B,K,h.b0,Q,J,O,C,la,D,F]
    ·rcases ubS (show (a-a%2)%2=0 by omega) (by decide) (0) with E|E
     ·linarith only[A,B,h.b0,J,x,O,C,M,S,la,D,E]
     ·rcases ubV hb0 (by decide) (8) with L|L
      ·linarith only[A,B,K,I,Q,J,f,O,C,D,E,L]
      ·linarith only[B,h.q.hv.2,I,J,O,j,M,V,D,L]
   ·linarith only[A,B,I,Q,J,O,C,M,S,la,P]
end ProximityPrize.SubmissionBinaryLower.ube.ubf
end
namespace ProximityPrize.SubmissionBinaryLower.uga.Frame
open Lean (RArray)
open FQ RationalRows ube.ubf
set_option maxRecDepth 25000
set_option maxHeartbeats 240000000
theorem LF5054 (z:Site74) (pay:∀ (d:Line53),ub6 .even 32 d → 0≤T0 32 z d):F5054 z:=by
 have h:=pay ⟨408799647,284989442,-328773433,145296068,100200302,-166510857,-139692921,0,34130860,70020417,0,0,480775,0,0,0,0⟩ ⟨by decide,by decide,by decide,⟨by decide,by decide,cast75xp629k35⟩⟩
 dsimp only [F5054,holds,coords,R5054,qval,coord]
 norm_num [Line53.total,Line53.offset] at h
 linear_combination (2:ℚ)/2*h
end ProximityPrize.SubmissionBinaryLower.uga.Frame

section
set_option maxHeartbeats 95000000
set_option maxRecDepth 7600
namespace ProximityPrize.SubmissionBinaryLower.ube.ubf
theorem jet76zb1132k5:JRulesB72 .z .skip 32 ⟨2606380407,2606380407,-2603922203,924818030,1156878793,-2081696683,-144905084,215346273,799392400,4000000010,0,290640552,-1135089689,0,167123733,7889536,12075423⟩ 0 0:=by
 constructor
 ·intro k r e w a H c b v i p T u z L xT yT yW yJ h lev hb0 hz cost mix jet _ _ _
  norm_num[ubJ] at lev
  subst H
  obtain ⟨x,o,um,P,uv,av,s,S,R,O,j,g,cm,rb⟩:=h.basics
  have A:=le_max_right (T-2) 0
  have B:=h.pay.pole.1
  have E:=h.q.hi
  have F:=h.q.hc
  have W:=h.q.hX
  have f:=h.q.hL
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨n,J,K,m,U,d,ar⟩:=h.noG hz
  change Zero45 _ _ _ _ _ at cost
  rcases cost with ⟨D,C,I,G⟩|⟨D,C⟩|⟨D,C⟩|⟨D,C⟩|⟨D,C⟩
  ·rcases h.vCases with N|⟨N,V,YC,YB,YA,l⟩
   ·rcases ubS (show (a-a%2)%2=0 by omega) (by decide) (0) with M|M
    ·linarith only[A,F,E,h.q.hs,B,P,R,O,K,D,C,I,G,N]
    ·rcases ubS h.q.hp (by decide) (0) with Q|Q
     ·linarith only[A,F,E,h.q.hv.1,B,h.limit,x,j,J,K,D,C,I,G,M]
     ·linarith only[A,F,h.q.he.2,E,h.b0,h.so,P,g,J,d,D,C,I,G,N,Q]
   ·rcases ubS (show (a-a%2)%2=0 by omega) (by decide) (0) with M|M
    ·linarith only[A,F,E,B,o,O,n,J,m,D,C,I,G,N]
    ·linarith only[A,j,V,M]
  ·linarith only[A,F,f,W,E,B,P,S,R,O,J,K,D,C]
  ·linarith only[A,F,f,W,E,B,P,S,R,O,J,K,D,C]
  ·linarith only[A,F,f,W,E,B,P,S,R,O,J,K,D,C]
  ·linarith only[A,F,f,W,E,B,P,s,O,n,m,U,D,C]
 ·intro k r e w a H G c b v i p T u z L xT yT yW yJ h lev hb0 P Q hw hf hp cost mix jet
  norm_num[ubJ] at lev
  subst H
  obtain ⟨o,f,j,O,U,R,m,W,n,M,V,S,N,s⟩:=h.basics
  have A:=le_max_right (T-2) 0
  have D:=h.q.hi
  have E:=h.q.hX
  have F:=h.q.hL
  have K:=h.q.he.1
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ef,gr,her,lf⟩:=h.outside P hw hf
  obtain ⟨cost,more⟩:=cost
  rcases cost with ⟨B,C⟩|⟨B,C⟩|⟨B,C,J⟩|⟨B,C,J⟩|⟨B,C⟩
  ·rcases hf with I|I
   ·linarith only[A,F,E,h.q.he.2,D,h.q.hK,h.b0,h.so,O,R,M,S,N,P,Q,C,I]
   ·linarith only[A,F,E,K,D,h.q.ha,h.b0,h.so,h.pay.pole.1,O,R,M,N,P,B,C,I]
  ·rcases hf with I|I
   ·linarith only[A,F,E,K,D,h.b0,h.so,O,R,M,S,N,P,Q,B,C,I]
   ·linarith only[A,F,E,K,D,h.q.hv.1,h.q.ha,h.b0,h.so,h.pay.pole.1,R,M,N,P,B,C,I]
  ·linarith only[A,F,E,K,D,h.b0,O,R,M,S,N,P,Q,ef,gr,B,J]
  ·linarith only[A,F,E,D,h.q.hv.2,O,U,M,N,Q,hw,gr,her,B,J]
  ·linarith only[A,F,E,D,h.q.hv.2,O,U,M,N,Q,hw,gr,her,B,C]
 ·intro k r e w a H G c b v i p T u z L xT yT yW yJ h lev S j hk hs hv hL hX cost mix jet logs
  norm_num[ubJ] at lev
  subst H
  obtain ⟨re,un,um,f,uv,V,uk,s,ue,R,ya,m,x,rb⟩:=h.basics
  have A:=le_max_right (T-2) 0
  have B:=h.pay.pole.1
  have C:=h.q.he.1
  have D:=h.q.hi
  have K:=h.q.hc
  have O:=h.so
  have P:=h.b0
  have U:=h.q.hv.1
  have o:=h.q.ha
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have rv:2*v≤r:=by have :=h.q.hv;have :=h.q.hr;by_cases t:v=1<;>[have :=hv t;skip]<;>omega
  obtain ⟨M,nu,lmu,xmu,nuq,rest,eqn⟩:=cost
  rcases h.step S with J|J
  ·specialize eqn J
   simp only[Mode53.spec,ubL,ubM] at eqn
   rcases eqn with ⟨E,I⟩|⟨E,I,N,Q⟩|⟨E,I,N,Q⟩|⟨E,I,N⟩
   ·have lh:=(logs rfl J).1 hL
    rcases nu with F|F
    ·linarith only[A,K,C,D,U,o,P,O,B,V,R,S,hk,hX,E,I,lh,F]
    ·rcases h.vCases with W|⟨W,YA,l,g,d,n⟩
     ·linarith only[A,K,C,D,P,O,f,V,R,m,S,hk,hX,E,I,lh,F,W]
     ·linarith only[A,K,D,P,O,B,R,S,j,hk,hX,E,I,lh,F,W,n]
   ·rcases nu with F|F
    ·linarith only[A,K,C,D,U,o,P,O,B,V,R,S,hk,E,I,N,Q,F]
    ·linarith only[A,K,C,D,P,O,f,V,R,m,S,j,hk,E,I,N,Q,F]
   ·rcases nu with F|F
    ·linarith only[A,K,C,D,U,o,P,O,B,V,R,S,hk,E,I,N,Q,F]
    ·linarith only[A,K,C,D,P,O,f,V,R,m,S,j,hk,E,I,N,Q,F]
   ·have lz:=(logs rfl J).2 E
    linarith only[A,K,C,D,h.q.hr,P,O,B,s,R,j,hk,J,I,N,lz]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,ubL,ubM] at y
   rcases nu with E|E
   ·linarith only[A,C,D,U,o,P,O,B,V,R,x,hs,hX,lmu,xmu,J,y,E]
   ·linarith only[A,C,D,P,O,B,f,s,R,x,hk,rv,lmu,xmu,J,y,E]
 ·intro k r e w a H G c b v i p T u z L xT yT yW yJ h lev hb0 high cost restY mainY jr jm logs ex
  norm_num[ubJ] at lev
  subst H
  obtain ⟨re,un,um,m,uv,s,uk,ur,ue,j,ya,ay,cm,rb⟩:=h.basics
  have A:=le_max_right (T-2) 0
  have B:=high.eq
  have C:=h.q.he.1
  have D:=h.pay.pole.1
  have I:=h.q.hc
  have J:=h.q.hX
  have K:=h.q.hi
  have M:=h.q.hL
  have N:=h.q.hv.1
  have O:=high.w2
  have V:=h.b0
  have o:=h.q.ha
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have hg:=high.hi
  have l:=high.src
  have hw:r+1≤w:=high.hw
  obtain ⟨g,la,lb⟩:=h.peak high
  obtain ⟨rest,hb2,hb3,one,se⟩:=cost
  rcases h.bucket hg with F|⟨F,d⟩|⟨F,d⟩|⟨F,d⟩
  ·specialize one F
   simp only[Main,Mode53.spec,ubL,ubM] at one
   rcases one with ⟨E,Q,P,YB⟩|⟨E,Q,P⟩|⟨E,Q,P⟩|⟨E,Q⟩|⟨E,Q,P,YB⟩|⟨E,Q,P⟩|⟨E,Q,P,_⟩|⟨E,Q⟩
   ·have lz:=(logs rfl F).1 Q
    linarith only[A,N,h.q.hv.2,o,V,h.so,hg,hw,B,E]
   ·linarith only[A,N,h.q.hv.2,o,V,h.so,hg,hw,B,E]
   ·have lz:=(logs rfl F).1 Q
    linarith only[A,I,J,N,V,h.so,m,s,j,hg,l,hw,B,la,E,P,lz]
   ·linarith only[A,I,M,J,C,K,N,V,D,m,s,j,hg,B,la,E,Q]
   ·have lz:=(logs rfl F).1 Q
    linarith only[A,I,C,K,N,V,D,m,s,j,hg,B,la,E,P,YB,lz]
   ·rcases ubS h.q.hp (by decide) (11) with U|U
    ·rcases step53 i (0) with R|R
     ·rcases step53 e (0) with W|W
      ·linarith only[A,N,o,V,h.so,hg,B,E,U,R,W]
      ·linarith only[A,I,M,o,V,h.bi,D,m,s,j,hg,B,la,E,Q,P,W]
     ·linarith only[A,I,M,N,o,V,m,s,j,hg,l,B,la,E,Q,P,R]
    ·linarith only[A,I,M,C,K,V,h.so,m,s,ay,l,B,F,E,Q,P,U]
   ·have lz:=(logs rfl F).1 Q
    rcases h.vCases with U|⟨U,f,YO,YN,YM,YG⟩
    ·rcases h.ubv high with ⟨R,S⟩|⟨R,S,n,x⟩|⟨R,S,n,x⟩|⟨R,S,n,x,YD⟩|⟨R,S,n,x,YD⟩
     ·linarith only[A,I,J,C,K,s,j,B,O,g,F,E,P,lz,U,R]
     ·linarith only[A,I,J,C,K,N,m,j,B,O,F,E,P,lz,R,S]
     ·linarith only[A,I,J,K,o,m,j,B,g,F,E,P,lz,U,R,S]
     ·linarith only[A,I,J,C,m,ay,l,B,g,F,E,P,lz,U,R,S]
     ·linarith only[A,I,J,C,m,ay,l,B,g,F,E,P,lz,U,R,S]
    ·linarith only[A,I,J,K,D,j,l,B,O,F,E,P,lz,U,f,YG]
   ·rcases se F E with ⟨U,f⟩|U
    ·simp only at f
     rcases h.ubv high with ⟨R,S⟩|⟨R,S,n,x⟩|⟨R,S,n,x⟩|⟨R,S,n,x,YD⟩|⟨R,S,n,x,YD⟩
     ·linarith only[A,I,M,J,C,K,s,j,l,B,O,g,F,E,f,R]
     ·rcases h.vCases with W|⟨W,YF,YL,YK,YJ,YE⟩
      ·rcases ubS h.q.hp (by decide) (10) with YC|YC
       ·linarith only[A,I,M,J,N,o,m,j,hg,O,g,E,f,R,n,YC]
       ·linarith only[A,I,M,J,C,K,m,j,B,F,E,f,R,S,W,YC]
      ·linarith only[A,I,M,J,K,D,j,l,B,O,F,E,f,W,YF,YE]
     ·linarith only[A,I,M,J,K,un,m,s,j,B,O,g,F,E,f,S]
     ·rcases ubS h.q.hp (by decide) (11) with W|W
      ·linarith only[A,I,M,J,N,m,ay,hg,l,B,g,E,f,R,S,W]
      ·linarith only[A,I,M,J,C,K,m,ay,l,B,high.w5,F,E,f,R,W]
     ·linarith only[A,I,M,J,C,K,m,ay,l,B,g,F,E,f,R,S]
    ·linarith only[A,I,M,J,C,K,D,m,s,j,B,O,g,F,Q,U]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,ubL,ubM] at y
   linarith only[A,M,J,C,K,V,h.so,D,s,j,B,O,g,la,F,d,y]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,ubL,ubM] at y
   rcases hb3 F with YA|⟨YA,YI,YH⟩|YA
   ·linarith only[A,M,J,C,K,N,V,D,m,s,j,cm,B,la,F,y,YA]
   ·linarith only[A,C,K,V,h.so,D,s,j,cm,O,g,la,F,y,YA,YI,YH]
   ·linarith only[A,M,J,C,K,D,m,s,j,cm,B,O,g,F,y,YA]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,ubL,ubM] at y
   linarith only[A,M,J,C,K,N,V,D,m,s,j,B,O,la,F,d,y]
end ProximityPrize.SubmissionBinaryLower.ube.ubf
end
namespace ProximityPrize.SubmissionBinaryLower.uga.Frame
open Lean (RArray)
open FQ RationalRows ube.ubf
set_option maxRecDepth 25000
set_option maxHeartbeats 240000000
theorem LF6004 (z:Site74) (J:ℚ) (b:J≤0) (pay:∀ (d:Line53) (C E:ℤ),ule .z .skip 32 d C E → 0≤d.total 32 z.db (2*z.dt+z.du) (z.back+z.boost) z.dt z.x14 ((z.x18-z.x19)/2) z.x10 (z.x17+z.x15-z.x19) (z.x15-2*z.x19) (z.x4+z.x5) z.x5 z.x6 (z.x8-z.x27) z.joint z.cr z.xr z.sr+C*z.mix+E*J):F6004 z:=by
 have h:=pay ⟨2606380407,2606380407,-2603922203,924818030,1156878793,-2081696683,-144905084,215346273,799392400,4000000010,0,290640552,-1135089689,0,167123733,7889536,12075423⟩ (0) (0) ⟨by decide,by decide,by decide,jet76zb1132k5⟩
 dsimp only [F6004,holds,coords,R6004,qval,coord]
 norm_num [Line53.total,Line53.offset] at h
 linear_combination (4:ℚ)/2*h + (0:ℚ)/2*b
end ProximityPrize.SubmissionBinaryLower.uga.Frame

section
set_option maxHeartbeats 95000000
set_option maxRecDepth 7600
namespace ProximityPrize.SubmissionBinaryLower.ube.ubf
theorem jet76t190k19:uAos .skip 1024 ⟨4000000500,4000000500,-3999999980,1256629867,2743370248,-3999999975,-993533198,0,1865892652,4000000010,93778690,645983228,-1446676435,414315767,206300728,0,0⟩ 0 207157881:=by
 constructor
 ·intro k r e w a H c b v i p T u z L xT yT yW yJ h lev hb0 hz cost mix jet _
  norm_num[ubJ] at lev
  subst H
  obtain ⟨re,f,m,U,g,av,l,ur,ue,yn,d,ay,cm,rb⟩:=h.basics
  have B:=h.q.hv.1
  have C:=h.q.hc
  have E:=h.cz
  have F:=h.pay.pole.1
  have G:=h.q.hv.2
  have I:=h.pay.pos
  have K:=h.q.hL
  have R:=h.q.hi
  have s:=h.q.he.2
  have x:=h.q.he.1
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨P,N,S,kz,j,Q,ar⟩:=h.noG hz
  change Zero45 _ _ _ _ _ at cost
  simp only[Zero,urn,urj] at jet
  rcases cost with ⟨A,J,o,n⟩|⟨A,J⟩|⟨A,J⟩|⟨A,J⟩|⟨A,J⟩
  ·have M:0≤yJ+2*z:=by clear * - jet A h;have:=h.cz;omega
   rcases h.vCases with D|⟨D,O,YD,YC,YB,YA⟩
   ·rcases ubS h.q.hp (by decide) (5) with W|W
    ·rcases ubS (show (a-a%2)%2=0 by omega) (by decide) (0) with V|V
     ·linarith only[C,R,B,h.q.hK,E,I,F,re,N,S,A,J,M]
     ·linarith only[C,R,B,E,I,F,h.limit,U,ue,d,S,A,J,M,V]
    ·linarith only[C,s,R,h.b0,h.so,E,I,m,U,A,J,M,D,W]
   ·linarith only[C,R,E,I,F,f,P,N,kz,A,J,M,D]
  ·have M:-2048≤yJ:=by clear * - jet A h;have:=h.cz;omega
   rcases h.noGPay with D|⟨D,O⟩|D
   ·linarith only[x,B,G,h.b0,h.so,Q,hz.hw,A,D]
   ·linarith only[C,K,B,G,E,h.pay.floor,f,P,N,Q,hz.hw,A,M,O]
   ·linarith only[C,K,B,G,E,F,U,P,N,Q,hz.hw,A,M,D]
  ·have M:-2048≤yJ:=by clear * - jet A h;have:=h.cz;omega
   rcases h.noGPay with D|⟨D,O⟩|D
   ·linarith only[x,B,G,h.b0,h.so,Q,hz.hw,A,D]
   ·linarith only[C,K,B,G,E,h.pay.floor,f,P,N,Q,hz.hw,A,M,O]
   ·linarith only[C,K,B,G,E,F,U,P,N,Q,hz.hw,A,M,D]
  ·have M:-2048≤yJ:=by clear * - jet A h;have:=h.cz;omega
   linarith only[C,K,x,B,G,E,h.pay.floor,m,rb,N,S,Q,A,M]
  ·have M:-2048≤yJ:=by clear * - jet A h;have:=h.cz;omega
   rcases h.neg hz with D|⟨D,O⟩
   ·linarith only[C,K,s,h.q.hK,h.b0,h.so,E,I,U,l,P,A,M,D]
   ·linarith only[C,K,s,R,E,I,U,g,P,j,A,M,D]
 ·intro k r e w a H G c b v i p T u z L xT yT yW yJ h lev hb0 E O hw hf hp cost mix jet
  norm_num[ubJ] at lev
  subst H
  obtain ⟨n,f,V,N,M,Q,j,W,m,S,U,s,K,o⟩:=h.basics
  have C:=h.q.hL
  have D:=h.pay.pos
  have F:=h.q.hi
  have R:=h.cz
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ef,gr,her,lf⟩:=h.outside E hw hf
  obtain ⟨cost,more⟩:=cost
  have J:-2048≤yJ:=by norm_num[urn,urj] at jet;exact jet
  rcases cost with ⟨A,B⟩|⟨A,B⟩|⟨A,B,P⟩|⟨A,B,P⟩|⟨A,B⟩
  ·rcases hf with I|I
   ·linarith only[C,h.q.he.2,h.b0,h.so,R,D,V,N,M,K,E,O,A,J,I]
   ·linarith only[C,h.q.he.1,F,h.q.hv.1,h.b0,h.so,R,D,h.pay.pole.1,Q,S,U,K,E,A,J,I]
  ·linarith only[C,F,h.b0,h.so,R,D,N,M,K,E,O,gr,her,A,J]
  ·linarith only[C,F,h.b0,R,D,N,M,K,E,O,ef,gr,her,A,J]
  ·linarith only[C,F,h.q.hv.2,R,h.pay.floor,N,M,Q,K,E,O,hw,her,A,J]
  ·linarith only[C,F,h.q.hv.2,R,h.pay.floor,N,M,Q,K,E,O,hw,her,A,J]
 ·intro k r e w a H G c b v i p T u z L xT yT yW yJ h lev R U hk hs hv hL hX cost mix jet logs
  norm_num[ubJ] at lev
  subst H
  obtain ⟨re,g,m,Q,j,V,uk,o,l,W,f,ay,s,rb⟩:=h.basics
  have A:=h.pay.pos
  have F:=h.q.hc
  have J:=h.q.he.1
  have N:=h.q.hi
  have O:=h.cz
  have P:=h.pay.pole.1
  have x:=h.q.hv.1
  have d:=h.q.he.2
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have rv:2*v≤r:=by have :=h.q.hv;have :=h.q.hr;by_cases t:v=1<;>[have :=hv t;skip]<;>omega
  obtain ⟨M,nu,lmu,xmu,nuq,rest,eqn⟩:=cost
  obtain ⟨D,nu3,lmu3,xmu3,nuq3,rest3,eqn3⟩:=jet
  rcases h.step R with E|E
  ·specialize eqn E
   simp only[Mode53.spec,ubL,ubM] at eqn
   specialize eqn3 E
   simp only[urn,urj] at eqn3
   obtain ⟨U75,nu,lmu,xmu,nuq,lo,ud⟩:=uq7 nu lmu xmu nuq nu3 lmu3 xmu3 nuq3
   rcases align75t0 eqn lo eqn3 ud (by decide) with ⟨⟨B,I⟩,K⟩|⟨⟨B,I,S,n⟩,K⟩|⟨⟨B,I,S,n⟩,K⟩|⟨⟨B,I,S⟩,K⟩
   ·rcases nu with C|C
    ·linarith only[F,J,N,x,h.b0,h.so,O,A,P,V,W,f,R,hs,hL,B,K,C]
    ·linarith only[F,d,O,A,m,Q,j,R,U,hk,hs,hL,B,K,C]
   ·rcases nu with C|C
    ·linarith only[F,J,N,x,h.b0,h.so,O,A,Q,V,W,f,R,hs,B,I,K,C]
    ·linarith only[F,d,O,A,m,Q,j,R,U,hk,hs,B,I,K,C]
   ·rcases nu with C|C
    ·linarith only[F,J,N,x,h.b0,h.so,O,A,Q,V,W,f,R,hs,B,I,K,C]
    ·linarith only[F,d,O,A,m,Q,j,R,U,hk,hs,B,I,K,C]
   ·linarith only[F,J,N,h.q.hK,O,A,P,Q,o,hs,rv,E,B,K]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,ubL,ubM] at y
   have K:=rest3 (by omega)
   norm_num[urn,urj] at K
   rcases nu with B|B
   ·linarith only[N,h.q.hK,O,A,P,g,V,l,s,U,hk,hs,lmu,E,K,B]
   ·linarith only[J,N,h.q.hr,h.q.hK,O,A,Q,o,s,hs,rv,lmu,E,K,B]
 ·intro k r e w a H G c b v i p T u z L xT yT yW yJ h lev hb0 high cost restY mainY jr jm logs
  norm_num[ubJ] at lev
  subst H
  obtain ⟨re,un,um,W,uv,g,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have A:=high.eq
  have C:=h.q.hv.1
  have D:=h.q.hc
  have F:=h.q.hL
  have J:=h.q.he.1
  have K:=h.cz
  have M:=h.pay.pos
  have N:=high.w2
  have U:=h.q.hv.2
  have m:=h.b0
  have o:=h.q.hi
  have YB:=h.q.he.2
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have hg:=high.hi
  have f:=high.src
  have hw:r+1≤w:=high.hw
  obtain ⟨d,la,lb⟩:=h.peak high
  obtain ⟨rest,hb2,hb3,one,se⟩:=cost
  rcases h.bucket hg with E|⟨E,x⟩|⟨E,x⟩|⟨E,x⟩
  ·specialize one E
   simp only[Main,Mode53.spec,ubL,ubM] at one
   specialize jm E
   simp only[Main,urn,urj] at jm
   rcases one with ⟨B,O,s,YC⟩|⟨B,O,s⟩|⟨B,O,s⟩|⟨B,O⟩|⟨B,O,s,YC⟩|⟨B,O,s⟩|⟨B,O,s,_⟩|⟨B,O⟩
   ·have Q:-2048≤yJ:=by clear * - jm B;omega
    linarith only[C,U,h.q.ha,m,h.so,hg,hw,A,B]
   ·have Q:-2048≤yJ:=by clear * - jm B;omega
    linarith only[C,U,h.q.ha,m,h.so,hg,hw,A,B]
   ·have Q:-2048≤yJ:=by clear * - jm B;omega
    linarith only[D,C,m,K,M,W,g,yn,ya,hg,f,hw,A,la,B,O,Q]
   ·have Q:-2048≤yJ:=by clear * - jm B;omega
    linarith only[D,F,J,C,m,K,M,W,g,yn,ya,hg,f,A,la,B,Q]
   ·have Q:-1024≤yJ:=by clear * - jm B;omega
    linarith only[D,J,C,m,K,M,W,g,yn,ya,hg,f,A,la,B,O,Q]
   ·have Q:1024≤yJ:=by clear * - jm B;omega
    rcases ubS h.q.hp (by decide) (358) with P|P
    ·rcases step53 i (0) with I|I
     ·linarith only[D,F,C,m,K,M,h.pay.pole.1,g,yn,ya,hg,A,la,B,Q,P,I]
     ·linarith only[D,F,C,m,h.so,K,M,W,g,yn,ya,hg,f,A,B,Q,I]
    ·rcases ubS (show (a-a%2)%2=0 by omega) (by decide) (0) with I|I
     ·linarith only[D,F,J,o,K,M,W,g,ay,f,A,E,B,Q,P,I]
     ·linarith only[D,F,J,o,m,h.so,K,M,W,g,f,A,E,B,Q,P]
   ·have Q:-2048≤yJ:=by clear * - jm B;omega
    rcases h.ubv high with ⟨P,V⟩|⟨P,V,l,n⟩|⟨P,V,l,n⟩|⟨P,V,l,n,YD⟩|⟨P,V,l,n,YD⟩
    ·linarith only[D,U,K,h.pay.floor,g,yn,ya,f,A,N,d,E,B,O,Q,V]
    ·rcases ubS h.q.hp (by decide) (341) with I|I
     ·linarith only[D,C,K,W,f,A,N,E,B,O,Q,P,V,l,n]
     ·linarith only[D,o,K,W,f,A,E,B,O,Q,P,V,l,n,I]
    ·rcases h.vCases with I|⟨I,R,j,S,YA,YE⟩
     ·linarith only[D,YB,K,W,A,high.w5,d,E,B,O,Q,P,V,n,I]
     ·linarith only[YB,o,N,l,I,R]
    ·rcases ubS h.q.hp (by decide) (341) with I|I
     ·linarith only[C,U,hg,f,A,d,V,I]
     ·linarith only[D,J,C,K,W,f,A,d,E,B,O,Q,P,n,I]
    ·linarith only[D,J,C,K,W,f,A,d,E,B,O,Q,P,V,n]
   ·have Q:-2048≤yJ:=by clear * - jm B;omega
    rcases se E B with ⟨P,V⟩|P
    ·simp only at V
     rcases h.ubv high with ⟨I,R⟩|⟨I,R,j,S⟩|⟨I,R,j,S⟩|⟨I,R,j,S,YA⟩|⟨I,R,j,S,YA⟩
     ·linarith only[D,F,U,K,h.pay.floor,g,yn,ya,f,A,N,d,E,B,Q,R]
     ·linarith only[D,F,C,K,W,f,A,N,E,B,Q,I,R,j,S]
     ·linarith only[D,F,YB,K,W,uv,f,A,N,high.w5,E,B,Q,I,S]
     ·linarith only[D,F,J,C,K,W,f,A,d,E,B,Q,I,R,S]
     ·linarith only[D,F,J,C,K,W,f,A,d,E,B,Q,I,R,S]
    ·rcases h.ubv high with ⟨I,R⟩|⟨I,R,j,S⟩|⟨I,R,j,S⟩|⟨I,R,j,S,YA⟩|⟨I,R,j,S,YA⟩
     ·linarith only[D,F,U,K,h.pay.floor,g,yn,ya,f,A,N,d,E,P,Q,R]
     ·linarith only[D,F,C,U,K,W,A,N,E,P,Q,I,R,j,S]
     ·linarith only[D,F,YB,K,W,uv,f,A,N,high.w5,E,P,Q,I,S]
     ·linarith only[D,F,J,C,K,W,f,A,d,E,P,Q,I,R,S]
     ·linarith only[D,F,J,C,K,W,f,A,d,E,P,Q,I,R,S]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,ubL,ubM] at y
   have Q:=jr (by omega)
   norm_num[urn,urj] at Q
   linarith only[F,J,o,m,h.so,K,M,W,g,yn,ya,A,N,d,E,x,Q]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,ubL,ubM] at y
   have Q:=jr (by omega)
   norm_num[urn,urj] at Q
   linarith only[F,J,o,m,K,M,W,g,yn,ya,cm,A,N,d,la,E,Q]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,ubL,ubM] at y
   have Q:=jr (by omega)
   norm_num[urn,urj] at Q
   linarith only[F,J,o,C,m,h.so,K,M,W,g,cm,A,N,la,x,Q]
end ProximityPrize.SubmissionBinaryLower.ube.ubf
end
namespace ProximityPrize.SubmissionBinaryLower.uga.Frame
open Lean (RArray)
open FQ RationalRows ube.ubf
set_option maxRecDepth 25000
set_option maxHeartbeats 240000000
theorem LF6007 (z:Site74) (J:ℚ) (b:4*J≤3*(2*(z.x18-z.x19)+(z.x15-2*z.x19))) (pay:∀ (d:Line53) (C E:ℤ),u9u .skip 1024 d C E → 0≤T0 1024 z d+C*z.mix+E*J):F6007 z:=by
 have h:=pay ⟨4000000500,4000000500,-3999999980,1256629867,2743370248,-3999999975,-993533198,0,1865892652,4000000010,93778690,645983228,-1446676435,414315767,206300728,0,0⟩ (0) (207157881) ⟨by decide,by decide,by decide,jet76t190k19⟩
 dsimp only [F6007,holds,coords,R6007,qval,coord]
 norm_num [Line53.total,Line53.offset] at h
 linear_combination (4:ℚ)/1*h + (207157881:ℚ)/1*b
end ProximityPrize.SubmissionBinaryLower.uga.Frame

section
set_option maxHeartbeats 95000000
set_option maxRecDepth 7600
namespace ProximityPrize.SubmissionBinaryLower.ube.ubf
theorem cast76xt936k2:MixRules62 .aux 16 ⟨132683591,94010672,-132683071,34846713,37602571,-72449144,-17426229,4879347,3683580,80410206,0,15047563,-25805144,2104611,2780238,510674,876752⟩ 350767:=by
 constructor
 ·intro k r e w a H c b v i p T u z L xT yT yW h lev hb0 hz cost mix
  norm_num[ubJ] at lev
  subst H
  obtain ⟨re,V,um,m,uv,av,uk,ur,ue,j,ya,ay,cm,rb⟩:=h.basics
  have A:=h.q.hi
  have B:=h.q.hc
  have E:=h.q.hL
  have F:=h.q.hX
  have G:=h.pay.pole.1
  have I:=h.q.hv.1
  have J:=h.bi
  have K:=h.cz
  have P:=h.q.hr
  have S:=h.q.he.2
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ez,R,Q,kz,YB,az,ar⟩:=h.noG hz
  simp only[Zero,ubq,auxSpec] at mix
  change Zero45 _ _ _ _ _ at cost
  rcases cost with ⟨C,D,f,W⟩|⟨C,D⟩|⟨C,D⟩|⟨C,D⟩|⟨C,D⟩
  ·rcases uqn (mix) C (by decide) with ⟨x,N,s,d⟩|⟨x,N,s,d,YE⟩
   ·rcases h.vCases with O|⟨O,o,YA,l,YG,YF⟩
    ·rcases h.ucJ with ⟨M,U⟩|⟨M,U⟩|⟨M,U,n,g⟩|⟨M,U,n,g⟩|⟨M,U,n,g⟩|⟨M,U,n,g⟩|⟨M,U,n,g⟩
     ·linarith only[B,A,I,h.q.hs,J,K,V,j,R,Q,C,D,f,W,d,M]
     ·linarith only[B,A,h.q.hs,J,K,V,m,ue,j,Q,C,D,f,W,d,O]
     ·linarith only[B,S,A,J,K,V,m,ay,Q,C,D,f,W,d,O,U,n]
     ·linarith only[B,S,A,J,K,V,m,ay,Q,C,D,f,W,d,O,U,n]
     ·linarith only[B,S,A,J,K,V,m,ay,Q,C,D,f,W,d,O,U,n]
     ·linarith only[B,S,A,J,K,V,m,ay,Q,C,D,f,W,d,O,U,n]
     ·linarith only[B,S,A,J,K,V,m,ay,Q,C,D,f,W,d,O,U,n]
    ·linarith only[B,A,J,K,G,V,j,ez,R,kz,C,D,f,W,d,O]
   ·linarith only[B,A,J,G,V,ue,j,R,Q,YB,C,D,f,W,d,YE]
  ·rcases uhz (mix) C (by decide) with ⟨x,N⟩|⟨x,N,s⟩
   ·rcases h.ucJ with ⟨O,o⟩|⟨O,o⟩|⟨O,o,YA,l⟩|⟨O,o,YA,l⟩|⟨O,o,YA,l⟩|⟨O,o,YA,l⟩|⟨O,o,YA,l⟩
    ·linarith only[B,E,F,A,P,J,K,V,ue,j,R,Q,C,D,N,O]
    ·linarith only[B,E,F,h.q.he.1,A,J,K,h.limit,V,m,ay,ez,R,C,D,N,o]
    ·linarith only[B,E,F,A,I,P,J,K,V,m,j,R,Q,C,D,N]
    ·linarith only[B,E,F,A,I,P,J,K,V,m,j,R,Q,C,D,N]
    ·rcases h.zero67 with M|M|M|⟨M,U⟩|M|M|M
     ·linarith only[O,M]
     ·linarith only[o,M]
     ·linarith only[B,E,F,A,I,P,J,K,V,m,j,R,Q,C,D,N]
     ·linarith only[B,E,F,A,I,P,J,K,V,m,j,R,Q,C,D,N]
     ·linarith only[B,E,F,A,I,P,J,K,V,m,j,R,Q,C,D,N]
     ·linarith only[B,E,F,A,I,P,J,K,V,m,j,R,Q,C,D,N]
     ·linarith only[B,E,F,A,I,P,J,K,V,m,j,R,Q,C,D,N]
    ·rcases h.zero67 with M|M|M|⟨M,U⟩|M|M|M
     ·linarith only[O,M]
     ·linarith only[o,M]
     ·linarith only[B,E,F,A,I,P,J,K,V,m,j,R,Q,C,D,N]
     ·linarith only[B,E,F,A,I,P,J,K,V,m,j,R,Q,C,D,N]
     ·linarith only[B,E,F,A,I,P,J,K,V,m,j,R,Q,C,D,N]
     ·linarith only[B,E,F,A,I,P,J,K,V,m,j,R,Q,C,D,N]
     ·linarith only[B,E,F,A,I,P,J,K,V,m,j,R,Q,C,D,N]
    ·linarith only[B,E,F,A,I,P,J,K,V,m,j,R,Q,C,D,N]
   ·rcases h.noGPay with O|⟨O,o⟩|O
    ·linarith only[B,E,F,A,J,G,V,ur,ue,j,R,Q,C,D,N,s]
    ·linarith only[B,E,F,A,P,J,V,ue,j,R,Q,C,D,N,s,O]
    ·linarith only[B,E,F,A,J,G,V,ur,ue,j,R,Q,C,D,N,s]
  ·obtain ⟨x,N⟩:=ugc (mix) C (by decide)
   linarith only[B,E,F,A,J,K,G,V,ur,ue,j,R,Q,C,D,N]
  ·obtain ⟨x,N⟩:=ugT (mix) C (by decide)
   linarith only[B,E,F,A,J,K,G,V,ur,ue,j,R,Q,C,D,N]
  ·rcases uqo (mix) C (by decide) with ⟨x,N,s⟩|⟨x,N,s⟩|⟨x,N⟩
   ·rcases ubS h.q.hp (by decide) (1) with O|O
    ·linarith only[I,ez,YB,C,O]
    ·rcases h.vCases with M|⟨M,U,n,g,YD,YC⟩
     ·linarith only[B,E,S,A,J,h.so,K,G,m,ay,az,D,x,N,s,O,M]
     ·linarith only[B,E,A,J,K,G,j,ez,kz,C,D,N,s,O,M,YC]
   ·rcases ubS h.q.hp (by decide) (1) with O|O
    ·linarith only[I,ez,YB,C,O]
    ·rcases h.vCases with M|⟨M,U,n,g,YD,YC⟩
     ·linarith only[B,E,F,S,A,J,h.so,G,m,ay,az,D,x,N,s,O,M]
     ·linarith only[B,E,F,A,J,G,j,ez,kz,C,D,N,s,O,M,YC]
   ·linarith only[B,E,F,S,A,J,h.so,K,G,m,j,ez,YB,D,x,N]
 ·intro k r e w a H G c b v i p T u z L xT yT yW h lev hb0 j W hw hf hp cost mix
  norm_num[ubJ] at lev
  subst H
  obtain ⟨re,f,d,o,m,n,g,x,l,U,s,ay,V,rb⟩:=h.basics
  have A:=h.pay.pole.1
  have C:=h.q.hi
  have D:=h.q.hX
  have F:=h.q.hL
  have K:=h.cz
  have M:=h.q.he.2
  have N:=h.bi
  have S:=h.so
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ef,gr,her,lf⟩:=h.outside j hw hf
  obtain ⟨cost,more⟩:=cost
  simp only[ubq,auxSpec] at mix
  rcases cost with ⟨B,E⟩|⟨B,E⟩|⟨B,E,Q⟩|⟨B,E,Q⟩|⟨B,E⟩
  ·rcases ulh (ucN mix hp) B (by decide) with ⟨P,J⟩|⟨P,J,O⟩
   ·rcases hf with I|I
    ·linarith only[F,D,C,h.q.hK,N,S,K,A,f,m,U,V,j,W,E,J,I]
    ·rcases ubS h.q.hp (by decide) (9) with R|R
     ·linarith only[F,D,M,h.q.hv.1,h.q.ha,h.b0,S,K,A,o,U,V,j,B,E,J,I,R]
     ·linarith only[F,D,M,C,N,S,K,A,f,n,U,V,j,W,E,J,I,R]
   ·rcases hf with I|I
    ·linarith only[F,D,C,N,S,K,A,f,m,U,V,j,W,E,P,O,I]
    ·linarith only[F,D,M,C,N,S,K,A,f,n,U,V,j,W,B,E,O,I]
  ·obtain ⟨P,J,O⟩:=uet (ucN mix hp) B (by decide)
   rcases hf with I|I
   ·linarith only[F,D,C,N,S,K,A,f,m,U,V,j,W,B,E,O,I]
   ·rcases h.far1 j more B with R|R
    ·linarith only[F,M,C,N,S,K,A,f,n,U,V,j,W,B,E,O,I,R]
    ·linarith only[F,D,M,C,N,S,K,A,f,n,U,V,W,B,E,O,I,R]
  ·rcases umh (ucN mix hp) B (by decide) with ⟨P,J,O⟩|⟨P,J⟩
   ·rcases hf with I|I
    ·linarith only[D,C,N,S,K,A,f,m,U,V,j,W,B,Q,J,O,I]
    ·linarith only[D,M,C,N,S,K,A,f,n,U,V,j,W,Q,P,J,O,I]
   ·linarith only[F,D,C,h.q.hv.2,N,K,A,o,U,V,W,hw,ef,gr,Q,P,J]
  ·obtain ⟨P,J⟩:=uqh (ucN mix hp) B (by decide)
   linarith only[F,D,C,N,K,A,f,m,U,V,W,hw,ef,gr,B,Q,J]
  ·obtain ⟨P,J⟩:=uqi (ucN mix hp) B (by decide)
   linarith only[F,D,C,N,K,A,f,m,U,V,W,hw,ef,gr,B,E,J]
 ·intro k r e w a H G c b v i p T u z L xT yT yW h lev U P hk hs hv hL hX cost mix
  norm_num[ubJ] at lev
  subst H
  obtain ⟨g,V,x,S,j,W,d,m,n,O,s,ay,f,l⟩:=h.basics
  have A:=h.pay.pole.1
  have B:=h.q.hi
  have D:=h.q.hc
  have F:=h.q.hv.2
  have I:=h.so
  have J:=h.cz
  have K:=h.bi
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have rv:2*v≤r:=by have :=h.q.hv;have :=h.q.hr;by_cases t:v=1<;>[have :=hv t;skip]<;>omega
  obtain ⟨M,nu,lmu,xmu,nuq,rest,eqn⟩:=cost
  obtain ⟨R,nu2,lmu2,xmu2,nuq2,rest2,eqn2⟩:=mix
  obtain ⟨U67,nu,lmu,xmu,nuq,um67,ur67⟩:=uq7 nu lmu xmu nuq nu2 lmu2 xmu2 nuq2
  rcases h.step U with E|E
  ·specialize eqn E
   simp only[Mode53.spec,ubL,ubM] at eqn
   specialize eqn2 E
   simp only[ubq,auxSpec] at eqn2
   rcases u1e eqn eqn2 um67 ur67 (by decide) with ⟨⟨wx0,wx1⟩,⟨wx2,wx3⟩⟩|⟨⟨wx0,wx1,wx2,wx3⟩,⟨wx4,wx5,wx6,wx7⟩⟩|⟨⟨wx0,wx1,wx2,wx3⟩,⟨wx4,wx5,wx6,wx7⟩⟩|⟨⟨wx0,wx1,wx2⟩,⟨wx3,wx4,wx5⟩⟩
   ·rcases nu with C|C
    ·rcases ubS h.q.hp (by decide) (8) with N|N
     ·linarith only[D,B,h.q.hv.1,K,I,J,A,V,W,O,U,hs,hL,hX,wx0,wx1,wx3,C,N]
     ·linarith only[D,B,K,I,J,A,S,j,O,P,hs,hL,hX,E,wx1,wx3,N]
    ·linarith only[D,B,F,K,I,J,A,S,O,U,P,hs,hL,hX,wx0,wx1,wx3,C]
   ·rcases nu with C|C
    ·linarith only[D,B,F,K,I,J,A,V,W,O,U,P,hs,wx0,wx1,wx2,wx3,wx7,C]
    ·linarith only[D,B,F,K,I,J,A,S,O,U,P,hs,wx0,wx1,wx2,wx3,wx7,C]
   ·rcases nu with C|C
    ·linarith only[D,B,F,K,I,J,A,V,W,O,U,P,hs,wx0,wx1,wx2,wx3,wx7,C]
    ·rcases ubS h.q.hp (by decide) (3) with N|N
     ·linarith only[D,h.q.he.2,F,K,I,J,A,S,O,U,hk,wx0,wx1,wx2,wx3,wx7,C,N]
     ·linarith only[D,B,F,K,I,J,A,S,O,P,hs,E,wx1,wx2,wx3,wx7,N]
   ·rcases nu with C|C
    ·linarith only[D,B,K,I,J,A,V,W,n,O,U,P,hs,rv,lmu,xmu,wx2,wx5,C]
    ·linarith only[D,h.q.he.1,B,K,I,J,A,S,m,O,hs,rv,E,wx0,wx1,wx2,wx5]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,ubL,ubM] at y
   have y2:=rest2 (by omega)
   simp only[ubq,auxSpec] at y2
   have y71:-48+3*U67≤yT:=by linarith only[y,um67]
   have w71:-64+2*U67≤yW:=by linarith only[y2,ur67]
   rcases nu with Q|Q
   ·linarith only[h.q.he.2,B,K,I,J,A,V,W,O,f,P,hs,hL,hX,lmu,E,y71,w71,Q]
   ·rcases uca nuq with C|⟨C,o⟩
    ·linarith only[B,F,K,I,J,A,S,O,f,P,hs,lmu,xmu,E,y71,w71,Q,C]
    ·linarith only[h.q.he.1,B,K,I,J,A,S,O,f,P,hs,rv,xmu,E,y71,w71,Q,C]
 ·intro k r e w a H G c b v i p T u z L xT yT yW h lev hb0 high cost restY mainY _
  norm_num[ubJ] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,d,ya,ay,cm,rb⟩:=h.basics
  have A:=h.pay.pole.1
  have B:=high.eq
  have C:=h.q.hi
  have F:=h.q.hc
  have I:=h.q.hX
  have K:=h.cz
  have N:=high.w2
  have O:=h.bi
  have Q:=h.q.hL
  have R:=h.q.he.1
  have m:=h.q.hv.1
  have n:=h.so
  have x:=h.q.ha
  have YB:=h.q.he.2
  have YJ:=h.q.hv.2
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have hg:=high.hi
  have g:=high.src
  have hw:r+1≤w:=high.hw
  obtain ⟨lm,la,lb⟩:=h.peak high
  obtain ⟨rest,hb2,hb3,one,se⟩:=cost
  rcases h.bucket hg with E|⟨E,l⟩|⟨E,l⟩|⟨E,l⟩
  ·specialize one E
   simp only[Main,Mode53.spec,ubL,ubM] at one
   have extra:=mainY E
   simp only[Main,ubq,auxSpec] at extra
   rcases one with ⟨D,J,M,YC⟩|⟨D,J,M⟩|⟨D,J,M⟩|⟨D,J⟩|⟨D,J,M,YC⟩|⟨D,J,M⟩|⟨D,J,M,_⟩|⟨D,J⟩
   ·obtain ⟨s,j,V,YH⟩:=compatibleMain67x0 (extra) D (by decide)
    linarith only[m,YJ,x,h.b0,n,hg,hw,B,D]
   ·obtain ⟨s,j,V⟩:=compatibleMain67x1 (extra) D (by decide)
    linarith only[m,YJ,x,h.b0,n,hg,hw,B,D]
   ·obtain ⟨s,j,V⟩:=uqj (extra) D (by decide)
    linarith only[F,I,m,x,h.b0,n,K,A,av,d,hg,g,hw,B,D,J,M,V]
   ·obtain ⟨s,j⟩:=uqk (extra) D (by decide)
    rcases ubS h.q.hp (by decide) (7) with S|S
    ·linarith only[F,Q,I,C,m,x,h.b0,K,A,av,d,hg,B,la,D,J,j,S]
    ·linarith only[F,Q,I,C,O,n,K,A,ut,uv,ay,g,B,E,D,J,j,S]
   ·obtain ⟨s,j,V,YH⟩:=uql (extra) D (by decide)
    rcases ubS h.q.hp (by decide) (6) with S|S
    ·linarith only[F,C,m,x,h.b0,K,A,av,d,hg,B,la,D,J,M,YC,YH,S]
    ·rcases ubS (show (a-a%2)%2=0 by omega) (by decide) (0) with P|P
     ·linarith only[F,R,C,O,K,A,ut,ay,g,B,E,D,J,M,YC,YH,S,P]
     ·linarith only[F,C,O,n,K,A,ut,uv,g,E,D,J,M,YC,YH,S,P]
   ·obtain ⟨s,j,V⟩:=uqm (extra) D (by decide)
    rcases ubS h.q.hp (by decide) (5) with S|S
    ·linarith only[F,Q,YB,m,h.b0,K,A,un,av,d,hg,B,la,D,J,M,V,S]
    ·rcases h.vCases with P|⟨P,o,YG,YF,YE,YA⟩
     ·rcases h.ueM high with ⟨U,YL⟩|U|⟨U,YL,YN,YP⟩|⟨U,YL,YN,YP⟩
      ·linarith only[F,Q,R,C,O,n,K,av,ay,B,E,D,J,M,V,S,P,U]
      ·linarith only[F,Q,R,C,O,K,A,ut,d,B,E,D,J,M,V,S,P,U]
      ·linarith only[F,Q,R,C,O,n,K,un,ut,ay,hg,B,D,J,M,V,P,YL]
      ·linarith only[F,Q,C,O,n,K,un,ut,ay,hg,B,D,J,M,V,S,P,YN]
     ·linarith only[F,Q,C,O,K,A,d,g,B,E,D,J,M,V,S,P,o,YA]
   ·obtain ⟨s,j,V,_⟩:=uiO (extra) D (by decide)
    rcases h.ubv high with ⟨S,W⟩|⟨S,W,YD,YM⟩|⟨S,W,YD,YM⟩|⟨S,W,YD,YM,YQ⟩|⟨S,W,YD,YM,YQ⟩
    ·linarith only[F,I,C,O,K,uv,av,ay,g,B,N,lm,E,D,J,M,V,S]
    ·rcases h.vCases with P|⟨P,o,YG,YF,YE,YA⟩
     ·rcases ubS h.q.hp (by decide) (5) with U|U
      ·linarith only[F,I,x,O,K,un,ut,d,B,lm,E,D,J,M,V,YD,P,U]
      ·linarith only[F,I,R,C,O,K,un,ut,ay,B,E,D,J,M,V,W,P,U]
     ·rcases ubS h.q.hp (by decide) (5) with U|U
      ·linarith only[YB,YJ,hg,B,N,P,o,U]
      ·linarith only[F,I,C,O,K,A,d,g,B,E,D,J,M,V,P,o,YA,U]
    ·rcases h.vCases with P|⟨P,o,YG,YF,YE,YA⟩
     ·rcases ubS h.q.hp (by decide) (5) with U|U
      ·rcases step53 e (0) with YK|YK
       ·linarith only[C,hg,N,lm,W,YD,U,YK]
       ·linarith only[F,I,C,x,O,K,un,ut,d,B,lm,E,D,J,M,V,P,YK]
      ·linarith only[F,I,C,O,K,un,ut,ay,B,high.w5,E,D,J,M,V,W,P,U]
     ·linarith only[YB,C,N,YD,P,o]
    ·rcases h.vCases with P|⟨P,o,YG,YF,YE,YA⟩
     ·linarith only[F,I,R,O,K,un,ut,ay,g,B,lm,E,D,J,M,V,W,P]
     ·linarith only[g,N,W,P,o]
    ·rcases h.vCases with P|⟨P,o,YG,YF,YE,YA⟩
     ·rcases ubS h.q.hp (by decide) (5) with U|U
      ·linarith only[m,YJ,hg,g,B,lm,W,U]
      ·linarith only[F,I,R,C,O,K,un,ut,ay,B,lm,E,D,J,M,V,P,U]
     ·linarith only[g,N,W,P,o]
   ·obtain ⟨s,j⟩:=ued (extra) D (by decide)
    rcases se E D with ⟨S,W⟩|S
    ·simp only at W
     rcases h.vCases with P|⟨P,o,YG,YF,YE,YA⟩
     ·linarith only[F,Q,I,R,C,O,K,A,ut,d,B,N,lm,E,D,j,W,P]
     ·linarith only[F,Q,I,C,O,K,A,d,g,B,N,E,D,j,W,P,o,YA]
    ·linarith only[F,Q,I,C,O,K,A,ut,d,ay,g,B,N,lm,E,J,j,S]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,ubL,ubM] at y
   have y2:=restY (by omega)
   simp only[ubq,auxSpec] at y2
   rcases hb2 E with f|⟨f,YI⟩|f
   ·linarith only[Q,I,YB,C,O,n,K,A,un,av,d,g,B,E,l,y,y2,f]
   ·linarith only[I,C,O,n,K,A,un,uv,av,d,g,B,E,l,y,y2,f,YI]
   ·linarith only[Q,I,C,O,K,A,ut,d,ay,g,B,N,lm,E,l,y,y2,f]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,ubL,ubM] at y
   have y2:=restY (by omega)
   simp only[ubq,auxSpec] at y2
   rcases hb3 E with f|⟨f,YI,YO⟩|f
   ·linarith only[Q,I,YB,C,O,n,K,A,un,av,d,cm,g,B,E,y,y2,f]
   ·rcases h.vCases with s|⟨s,j,V,YH,YS,YR⟩
    ·linarith only[R,C,x,O,n,K,A,ut,d,cm,B,N,E,y,y2,YI,YO,s]
    ·linarith only[C,O,K,A,d,cm,g,B,N,E,y,y2,f,YI,YO,s,j,YR]
   ·linarith only[Q,I,C,O,K,A,ut,d,ay,cm,g,B,N,lm,E,y,y2,f]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,ubL,ubM] at y
   have y2:=restY (by omega)
   simp only[ubq,auxSpec] at y2
   rcases ubV hb0 (by decide) (26) with f|f
   ·linarith only[Q,I,R,C,O,n,K,A,un,av,d,g,B,N,l,y,y2,f]
   ·linarith only[Q,I,R,C,O,n,K,A,un,av,d,cm,B,N,lm,y,y2,f]
end ProximityPrize.SubmissionBinaryLower.ube.ubf
end
namespace ProximityPrize.SubmissionBinaryLower.uga.Frame
open Lean (RArray)
open FQ RationalRows ube.ubf
set_option maxRecDepth 25000
set_option maxHeartbeats 240000000
theorem LF6011 (z:Site74) (pay:∀ (d:Line53) (C:ℤ),udV .aux 16 d C → 0≤T0 16 z d+C*z.mix):F6011 z:=by
 have h:=pay ⟨132683591,94010672,-132683071,34846713,37602571,-72449144,-17426229,4879347,3683580,80410206,0,15047563,-25805144,2104611,2780238,510674,876752⟩ (350767) ⟨by decide,by decide,by decide,cast76xt936k2⟩
 dsimp only [F6011,holds,coords,R6011,qval,coord]
 norm_num [Line53.total,Line53.offset] at h
 linear_combination (2:ℚ)/1*h
end ProximityPrize.SubmissionBinaryLower.uga.Frame

section
set_option maxHeartbeats 95000000
set_option maxRecDepth 7600
namespace ProximityPrize.SubmissionBinaryLower.ube.ubf
theorem jet76zb1075k0:JRulesB72 .z .skip 256 ⟨38063261,15282976,-109148490,20756767,36115394,-41589546,-2166993,0,30956002,105954803,0,16974170,-30955872,4000000002,5159333,0,0⟩ 0 0:=by
 constructor
 ·intro k r e w a H c b v i p T u z L xT yT yW yJ h lev hb0 hz cost mix jet _ _ _
  norm_num[ubJ] at lev
  subst H
  obtain ⟨x,W,um,V,s,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have A:=le_max_right (T-2) 0
  have B:=h.q.hc
  have D:=h.q.hv.2
  have E:=h.q.he.1
  have G:=h.cz
  have I:=h.bi
  have M:=h.q.hL
  have Q:=h.q.hr
  have U:=h.q.hi
  have f:=h.pay.pole.1
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨j,R,N,d,n,az,ar⟩:=h.noG hz
  change Zero45 _ _ _ _ _ at cost
  rcases cost with ⟨C,J,l,g⟩|⟨C,J⟩|⟨C,J⟩|⟨C,J⟩|⟨C,J⟩
  ·rcases h.vCases with P|⟨P,o,YD,YC,YB,YA⟩
   ·rcases h.ucJ with ⟨F,K⟩|⟨F,K⟩|⟨F,K,O,S⟩|⟨F,K,O,S⟩|⟨F,K,O,S⟩|⟨F,K,O,S⟩|⟨F,K,O,S⟩
    ·linarith only[A,B,U,h.q.hv.1,I,h.so,G,W,uk,R,C,J,F]
    ·rcases ubS (show (a-a%2)%2=0 by omega) (by decide) (0) with m|m
     ·linarith only[A,B,h.q.hs,I,h.so,G,x,V,N,C,J,P,F]
     ·linarith only[A,B,I,h.so,G,h.limit,x,V,ya,N,C,J,P,F,m]
    ·linarith only[A,B,h.q.he.2,I,G,V,j,N,C,J,P,F,K,O]
    ·linarith only[A,B,U,I,G,V,j,N,C,J,P,F,K,O]
    ·linarith only[A,B,h.q.he.2,I,G,V,j,N,C,J,P,F,K,O]
    ·linarith only[A,B,U,I,G,V,j,N,C,J,P,F,K,O]
    ·linarith only[A,B,U,I,G,V,j,N,C,J,P,F,K,O]
   ·linarith only[A,B,U,I,G,f,W,j,R,d,C,J,P]
  ·rcases h.noGPay with P|⟨P,o⟩|P
   ·linarith only[A,E,h.q.hv.1,D,h.b0,h.so,az,hz.hw,C,P]
   ·linarith only[A,B,M,E,D,Q,I,G,W,R,N,C,P]
   ·rcases h.ucJ with ⟨F,K⟩|⟨F,K⟩|⟨F,K,O,S⟩|⟨F,K,O,S⟩|⟨F,K,O,S⟩|⟨F,K,O,S⟩|⟨F,K,O,S⟩
    ·linarith only[A,B,M,E,D,Q,I,G,W,R,N,C,F]
    ·linarith only[A,B,M,U,I,G,h.limit,W,V,s,j,R,C,K]
    ·linarith only[A,B,M,E,D,Q,I,G,W,V,R,N,C]
    ·linarith only[A,B,M,E,D,Q,I,G,W,V,R,N,C]
    ·linarith only[A,B,M,E,D,Q,I,G,W,V,R,N,C]
    ·linarith only[A,B,M,E,D,Q,I,G,W,V,R,N,C]
    ·linarith only[A,B,M,E,D,Q,I,G,W,V,R,N,C]
  ·linarith only[A,B,M,E,D,Q,I,G,f,W,R,N,C]
  ·linarith only[A,B,M,E,D,Q,I,G,f,W,R,N,C]
  ·linarith only[A,B,M,U,D,I,G,V,s,j,d,n,C]
 ·intro k r e w a H G c b v i p T u z L xT yT yW yJ h lev hb0 E J hw hf hp cost mix jet
  norm_num[ubJ] at lev
  subst H
  obtain ⟨d,s,S,M,R,av,U,o,x,m,n,l,K,g⟩:=h.basics
  have A:=le_max_right (T-2) 0
  have D:=h.q.hL
  have F:=h.q.hi
  have P:=h.cz
  have Q:=h.bi
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ef,gr,her,lf⟩:=h.outside E hw hf
  obtain ⟨cost,more⟩:=cost
  rcases cost with ⟨B,C⟩|⟨B,C⟩|⟨B,C,N⟩|⟨B,C,N⟩|⟨B,C⟩
  ·linarith only[A,D,F,h.q.hK,Q,h.so,P,M,U,K,E,J,gr,her]
  ·linarith only[A,D,F,Q,h.so,P,S,M,K,E,J,gr,her,B]
  ·rcases h.vCases with I|⟨I,j,f,W,V,O⟩
   ·linarith only[A,D,h.q.he.1,Q,P,S,M,K,E,J,ef,gr,B,I]
   ·linarith only[A,D,F,Q,h.so,P,h.pay.pole.1,K,E,J,her,B,I,O]
  ·linarith only[A,D,h.q.he.2,F,Q,P,M,R,K,E,J,hw,her,B]
  ·linarith only[A,D,h.q.he.2,F,Q,P,M,R,K,E,J,hw,her,B]
 ·intro k r e w a H G c b v i p T u z L xT yT yW yJ h lev R Q hk hs hv hL hX cost mix jet logs
  norm_num[ubJ] at lev
  subst H
  obtain ⟨re,x,g,U,j,V,d,s,l,W,f,ay,n,rb⟩:=h.basics
  have A:=le_max_right (T-2) 0
  have B:=h.pay.pole.1
  have D:=h.q.hi
  have I:=h.q.hc
  have K:=h.q.he.1
  have N:=h.so
  have O:=h.cz
  have P:=h.bi
  have o:=h.q.he.2
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have rv:2*v≤r:=by have :=h.q.hv;have :=h.q.hr;by_cases t:v=1<;>[have :=hv t;skip]<;>omega
  obtain ⟨M,nu,lmu,xmu,nuq,rest,eqn⟩:=cost
  rcases h.step R with F|F
  ·specialize eqn F
   simp only[Mode53.spec,ubL,ubM] at eqn
   rcases eqn with ⟨C,J⟩|⟨C,J,S,m⟩|⟨C,J,S,m⟩|⟨C,J,S⟩
   ·have lh:=(logs rfl F).1 hL
    rcases nu with E|E
    ·linarith only[A,I,K,D,P,N,O,B,V,W,f,R,Q,hs,C,lh,E]
    ·linarith only[A,I,o,D,P,N,O,U,j,R,Q,hk,C,lh,E]
   ·rcases nu with E|E
    ·linarith only[A,I,K,D,P,N,O,B,V,W,f,R,Q,hs,C,J,E]
    ·linarith only[A,I,o,D,P,N,O,U,j,R,Q,hk,C,J,E]
   ·rcases nu with E|E
    ·linarith only[A,I,K,D,P,N,O,B,V,W,f,R,Q,hs,C,J,E]
    ·linarith only[A,I,o,D,P,N,O,U,j,R,Q,hk,C,J,E]
   ·have lz:=(logs rfl F).2 C
    linarith only[A,I,D,h.q.hr,h.q.hK,P,N,O,B,s,Q,rv,F,lz]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,ubL,ubM] at y
   rcases nu with C|C
   ·linarith only[A,K,D,P,N,O,B,x,V,n,Q,hk,rv,lmu,F,C]
   ·linarith only[A,K,D,P,N,O,B,U,d,n,Q,rv,lmu,F,C]
 ·intro k r e w a H G c b v i p T u z L xT yT yW yJ h lev hb0 high cost restY mainY jr jm logs ex
  norm_num[ubJ] at lev
  subst H
  obtain ⟨re,un,um,n,uv,s,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have A:=le_max_right (T-2) 0
  have B:=high.eq
  have C:=h.q.he.1
  have D:=h.q.hc
  have I:=h.q.hi
  have J:=h.pay.pole.1
  have K:=h.q.hL
  have M:=h.cz
  have N:=h.bi
  have Q:=h.q.hv.1
  have U:=h.so
  have W:=high.w2
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have l:=high.hi
  have S:=high.src
  have hw:r+1≤w:=high.hw
  obtain ⟨g,la,lb⟩:=h.peak high
  obtain ⟨rest,hb2,hb3,one,se⟩:=cost
  rcases h.bucket l with F|⟨F,o⟩|⟨F,o⟩|⟨F,o⟩
  ·specialize one F
   simp only[Main,Mode53.spec,ubL,ubM] at one
   rcases one with ⟨E,R,j,YC⟩|⟨E,R,j⟩|⟨E,R,j⟩|⟨E,R⟩|⟨E,R,j,YC⟩|⟨E,R,j⟩|⟨E,R,j,_⟩|⟨E,R⟩
   ·have lz:=(logs rfl F).1 R
    linarith only[A,Q,h.q.hv.2,h.q.ha,h.b0,U,l,hw,B,E]
   ·linarith only[A,Q,h.q.hv.2,h.q.ha,h.b0,U,l,hw,B,E]
   ·have lz:=(logs rfl F).1 R
    linarith only[A,D,Q,h.b0,U,M,J,un,s,l,S,hw,B,E,lz]
   ·linarith only[A,D,K,C,I,N,U,M,J,un,s,l,S,B,E]
   ·have lz:=(logs rfl F).1 R
    linarith only[A,D,C,I,N,U,M,J,un,s,l,S,B,E,lz]
   ·rcases ubS h.q.hp (by decide) (89) with P|P
    ·linarith only[A,D,K,Q,U,M,J,un,s,l,S,B,la,E,P]
    ·rcases h.ueM high with ⟨O,V⟩|O|⟨O,V,m,x⟩|⟨O,V,m,x⟩
     ·linarith only[A,D,K,C,I,N,U,M,s,S,B,F,E,P,O]
     ·linarith only[A,D,K,C,I,N,M,n,s,S,B,F,E,P,O]
     ·rcases ubS h.q.hp (by decide) (90) with YA|YA
      ·linarith only[A,D,K,Q,N,U,M,n,l,S,B,E,O,V,YA]
      ·linarith only[A,D,K,C,I,N,U,M,n,S,F,E,O,YA]
     ·linarith only[A,D,K,h.q.he.2,I,Q,h.b0,U,M,n,l,B,E,O,m]
   ·have lz:=(logs rfl F).1 R
    rcases h.ubv high with ⟨P,f⟩|⟨P,f,d,YB⟩|⟨P,f,d,YB⟩|⟨P,f,d,YB,YE⟩|⟨P,f,d,YB,YE⟩
    ·linarith only[A,D,C,I,N,M,s,S,B,W,g,F,E,lz,P]
    ·rcases ubS h.q.hp (by decide) (85) with O|O
     ·linarith only[A,D,Q,N,M,n,yn,ya,l,S,B,W,E,lz,P,O]
     ·linarith only[A,D,I,N,M,n,S,B,F,E,lz,P,f,d,O]
    ·linarith only[A,D,I,N,M,n,S,B,W,F,E,lz,P,f,d]
    ·linarith only[A,D,C,I,N,M,n,S,B,g,F,E,lz,P,f]
    ·linarith only[A,D,C,I,N,M,n,S,B,g,F,E,lz,P,f]
   ·rcases se F E with ⟨P,f⟩|P
    ·simp only at f
     linarith only[A,D,K,C,Q,N,M,J,n,s,S,W,g,F,E]
    ·rcases h.ubv high with ⟨O,V⟩|⟨O,V,m,x⟩|⟨O,V,m,x⟩|⟨O,V,m,x,YD⟩|⟨O,V,m,x,YD⟩
     ·linarith only[A,D,K,C,I,N,M,s,S,B,W,g,F,P,O]
     ·linarith only[A,D,K,C,Q,N,M,n,yn,ya,S,B,W,F,P,O]
     ·linarith only[A,D,K,I,N,M,n,S,B,W,F,P,O,V,m]
     ·linarith only[A,D,K,C,I,N,M,n,S,B,g,F,P,O,V]
     ·linarith only[A,D,K,C,I,N,M,n,S,B,g,F,P,O,V]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,ubL,ubM] at y
   linarith only[A,K,C,I,N,U,M,J,un,s,S,B,g,F,o]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,ubL,ubM] at y
   linarith only[A,K,C,I,N,U,M,J,un,s,cm,S,B,g,F]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,ubL,ubM] at y
   linarith only[A,K,C,I,N,U,M,J,un,s,S,B,g,F,o]
end ProximityPrize.SubmissionBinaryLower.ube.ubf
end
namespace ProximityPrize.SubmissionBinaryLower.uga.Frame
open Lean (RArray)
open FQ RationalRows ube.ubf
set_option maxRecDepth 25000
set_option maxHeartbeats 240000000
theorem LF6021 (z:Site74) (J:ℚ) (b:J≤0) (pay:∀ (d:Line53) (C E:ℤ),ule .z .skip 256 d C E → 0≤d.total 256 z.db (2*z.dt+z.du) (z.back+z.boost) z.dt z.x14 ((z.x18-z.x19)/2) z.x10 (z.x17+z.x15-z.x19) (z.x15-2*z.x19) (z.x4+z.x5) z.x5 z.x6 (z.x8-z.x27) z.joint z.cr z.xr z.sr+C*z.mix+E*J):F6021 z:=by
 have h:=pay ⟨38063261,15282976,-109148490,20756767,36115394,-41589546,-2166993,0,30956002,105954803,0,16974170,-30955872,4000000002,5159333,0,0⟩ (0) (0) ⟨by decide,by decide,by decide,jet76zb1075k0⟩
 dsimp only [F6021,holds,coords,R6021,qval,coord]
 norm_num [Line53.total,Line53.offset] at h
 linear_combination (4:ℚ)/2*h + (0:ℚ)/2*b
end ProximityPrize.SubmissionBinaryLower.uga.Frame

section
set_option maxHeartbeats 95000000
set_option maxRecDepth 7600
namespace ProximityPrize.SubmissionBinaryLower.ube.ubf
theorem cast76xa33k0:Rules53 .a 64 ⟨1209727,1209727,20,273753,1410479,-1684092,273706,0,1262512,3368243,69965,154422,-1340150,420836,72047,0,70138⟩:=by
 constructor
 ·intro k r e w a H c b v i p T u z L xT yT h lev hb0 hz cost
  norm_num[ubJ] at lev
  subst H
  obtain ⟨x,un,um,S,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have A:=h.q.hv.1
  have B:=h.q.hc
  have C:=h.q.hL
  have E:=h.q.hr
  have G:=h.cz
  have I:=h.limit
  have J:=h.q.hv.2
  have K:=h.q.he.1
  have N:=h.pay.pos
  have U:=h.q.hi
  have W:=h.q.he.2
  have YD:=h.b0
  have YH:=h.so
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨n,l,o,kz,YE,az,ar⟩:=h.noG hz
  simp only[Mode53.zero,Zero,Mode53.spec] at cost
  rcases cost with ⟨D,F,f,j⟩|⟨D,F,f,j,YA⟩|⟨D,F⟩|⟨D,F,f⟩|⟨D,F⟩|⟨D,F,f⟩|⟨D,F,f⟩|⟨D,F⟩
  ·rcases h.ucJ with ⟨R,g⟩|⟨R,g⟩|⟨R,g,YC,YG⟩|⟨R,g,YC,YG⟩|⟨R,g,YC,YG⟩|⟨R,g,YC,YG⟩|⟨R,g,YC,YG⟩
   ·linarith only[B,U,A,G,N,x,uk,ur,l,D,F,j,R]
   ·rcases step53 k (2) with M|M
    ·rcases step53 i (0) with Q|Q
     ·rcases h.neg hz with O|⟨O,d⟩
      ·rcases ubS (show (a-a%2)%2=0 by omega) (by decide) (0) with P|P
       ·linarith only[B,A,h.q.hK,G,N,S,o,D,F,j,R,Q,O]
       ·linarith only[B,A,YD,h.bi,G,N,I,x,S,ya,o,D,F,j,R,P]
      ·rcases ubS (show (a-a%2)%2=0 by omega) (by decide) (0) with P|P
       ·linarith only[B,A,E,YD,h.bi,G,N,x,S,D,F,j,R,O]
       ·linarith only[B,A,YD,h.bi,G,N,I,x,S,ya,D,F,j,R,O,P]
     ·linarith only[B,A,E,h.q.hK,G,N,S,n,D,F,j,R,Q]
    ·linarith only[B,U,A,h.q.ha,G,N,h.pay.floor,x,S,D,F,j,R,M]
   ·linarith only[B,W,U,A,G,N,S,o,D,F,j,R,g,YC]
   ·linarith only[B,W,U,A,G,N,S,o,D,F,j,R,g,YC]
   ·linarith only[B,W,U,A,G,N,S,o,D,F,j,R,g,YC]
   ·linarith only[B,A,G,N,S,n,o,D,F,j,R,g,YC,YG]
   ·linarith only[B,A,G,N,S,n,o,D,F,j,R,g,YC,YG]
  ·rcases h.noGPay with R|⟨R,g⟩|R
   ·linarith only[B,U,A,N,h.pay.pole.1,x,ur,l,o,D,F,j,YA]
   ·linarith only[B,U,A,N,x,uk,ur,l,D,F,j,YA,R]
   ·rcases step53 k (-1) with M|M
    ·linarith only[B,A,E,N,h.pay.pole.1,uk,n,kz,D,F,j,YA,M]
    ·rcases ubS (show (a-a%2)%2=0 by omega) (by decide) (0) with Q|Q
     ·rcases step53 k (2) with O|O
      ·linarith only[B,U,A,N,x,S,l,YE,D,F,j,YA,M]
      ·linarith only[B,W,A,h.q.ha,S,av,n,l,D,F,j,YA,R,O]
     ·linarith only[B,A,N,I,x,S,ue,ya,l,o,D,F,j,YA,Q]
  ·rcases h.noGPay with R|⟨R,g⟩|R
   ·linarith only[B,C,K,A,J,G,N,um,S,o,az,D,F,R]
   ·rcases h.cash67 with M|⟨M,V⟩
    ·linarith only[R,M]
    ·linarith only[B,C,K,A,J,E,G,h.pay.floor,av,l,o,D,F,V]
   ·rcases h.ucJ with ⟨M,V⟩|⟨M,V⟩|⟨M,V,s,m⟩|⟨M,V,s,m⟩|⟨M,V,s,m⟩|⟨M,V,s,m⟩|⟨M,V,s,m⟩
    ·rcases h.cash67 with Q|⟨Q,YB⟩
     ·linarith only[M,Q]
     ·linarith only[B,C,K,A,J,E,G,av,l,o,D,F,R,YB]
    ·linarith only[B,C,A,J,G,I,x,S,n,D,F,R,M,V]
    ·rcases h.ucM with Q|Q|Q|Q|⟨Q,YB⟩|Q|Q|Q
     ·linarith only[M,Q]
     ·linarith only[V,Q]
     ·linarith only[B,C,E,G,x,S,o,hz.hw,D,F,M,s,m,Q]
     ·linarith only[B,C,K,A,E,G,I,S,n,hz.hw,D,F,M,Q]
     ·linarith only[B,C,K,A,E,G,I,S,n,D,F,M,Q,YB]
     ·linarith only[B,C,K,A,E,G,S,n,hz.hw,D,F,M,s,Q]
     ·linarith only[B,C,K,A,E,G,I,S,n,hz.hw,D,F,M,Q]
     ·linarith only[B,C,K,A,E,G,I,S,n,hz.hw,D,F,M,Q]
    ·rcases h.neg hz with Q|⟨Q,YB⟩
     ·rcases h.zero67 with O|O|O|⟨O,d⟩|O|O|O
      ·linarith only[M,O]
      ·linarith only[V,O]
      ·rcases h.ucM with P|P|P|P|⟨P,YF⟩|P|P|P
       ·linarith only[M,P]
       ·linarith only[V,P]
       ·linarith only[B,C,A,E,G,x,S,o,D,F,M,m,O,P]
       ·linarith only[B,C,K,A,E,G,I,S,n,hz.hw,D,F,M,P]
       ·linarith only[B,C,K,A,E,G,I,S,n,hz.hw,D,F,M,YF]
       ·linarith only[B,C,K,A,E,G,S,n,hz.hw,D,F,M,m,P]
       ·linarith only[B,C,K,A,E,G,I,S,n,hz.hw,D,F,M,P]
       ·linarith only[B,C,K,A,E,G,I,S,n,hz.hw,D,F,M,P]
      ·rcases h.ucM with P|P|P|P|⟨P,YF⟩|P|P|P
       ·linarith only[M,P]
       ·linarith only[V,P]
       ·linarith only[B,C,A,E,G,x,S,n,D,F,M,O,d,P]
       ·linarith only[B,C,K,A,E,G,I,S,n,hz.hw,D,F,M,P]
       ·linarith only[B,C,A,J,E,G,I,x,S,hz.hw,D,F,M,YF]
       ·linarith only[B,C,A,J,E,G,x,S,hz.hw,D,F,M,O,P]
       ·linarith only[B,C,A,J,E,G,I,x,S,hz.hw,D,F,M,P]
       ·linarith only[B,C,A,J,E,G,I,x,S,hz.hw,D,F,M,P]
      ·linarith only[B,C,A,J,E,G,x,S,hz.hw,D,F,M,m,O]
      ·linarith only[B,C,A,J,E,G,I,x,S,hz.hw,D,F,M,O]
      ·linarith only[B,C,A,J,E,G,I,S,n,hz.hw,D,F,M,O]
     ·rcases h.zero67 with O|O|O|⟨O,d⟩|O|O|O
      ·linarith only[M,O]
      ·linarith only[V,O]
      ·linarith only[B,C,K,U,E,G,I,S,l,D,F,M,Q,O]
      ·linarith only[B,C,A,J,E,G,I,x,S,D,F,M,Q,d]
      ·linarith only[B,C,K,A,J,E,h.q.ha,G,S,D,F,M,Q,O]
      ·linarith only[B,C,A,J,E,G,I,x,S,D,F,M,Q,O]
      ·linarith only[B,C,A,J,E,G,I,x,S,D,F,M,Q,O]
    ·linarith only[B,C,A,J,E,G,S,n,o,D,F,M,s,m]
    ·rcases h.neg hz with Q|⟨Q,YB⟩
     ·rcases h.zero67 with O|O|O|⟨O,d⟩|O|O|O
      ·linarith only[M,O]
      ·linarith only[V,O]
      ·rcases h.ucM with P|P|P|P|⟨P,YF⟩|P|P|P
       ·linarith only[M,P]
       ·linarith only[V,P]
       ·linarith only[B,C,K,A,E,G,S,o,D,F,M,m,O,P]
       ·linarith only[B,C,K,A,E,G,I,S,n,hz.hw,D,F,M,P]
       ·linarith only[B,C,K,A,E,G,I,S,n,hz.hw,D,F,M,YF]
       ·linarith only[B,C,K,A,E,G,S,n,hz.hw,D,F,M,m,P]
       ·linarith only[B,C,K,A,E,G,I,S,n,hz.hw,D,F,M,P]
       ·linarith only[B,C,K,A,E,G,I,S,n,hz.hw,D,F,M,P]
      ·rcases h.ucM with P|P|P|P|⟨P,YF⟩|P|P|P
       ·linarith only[M,P]
       ·linarith only[V,P]
       ·linarith only[B,C,A,E,G,x,S,n,D,F,M,m,d,P]
       ·linarith only[B,C,K,A,E,G,I,S,n,hz.hw,D,F,M,P]
       ·linarith only[B,C,A,J,E,G,I,S,n,hz.hw,D,F,M,YF]
       ·linarith only[B,C,A,J,E,G,S,n,hz.hw,D,F,M,m,P]
       ·linarith only[B,C,A,J,E,G,I,S,n,hz.hw,D,F,M,P]
       ·linarith only[B,C,A,J,E,G,I,S,n,hz.hw,D,F,M,P]
      ·linarith only[B,C,A,J,E,G,S,n,hz.hw,D,F,M,m,O]
      ·linarith only[B,C,A,J,E,G,I,S,n,hz.hw,D,F,M,O]
      ·linarith only[B,C,K,A,J,E,G,I,S,o,D,F,M,O]
     ·rcases h.zero67 with O|O|O|⟨O,d⟩|O|O|O
      ·linarith only[M,O]
      ·linarith only[V,O]
      ·linarith only[B,C,K,U,E,G,I,S,l,D,F,M,Q,O]
      ·linarith only[B,C,A,J,E,G,I,x,S,D,F,M,Q,d]
      ·linarith only[B,C,K,A,J,E,h.q.ha,G,S,D,F,M,Q,O]
      ·linarith only[B,C,A,J,E,G,I,x,S,D,F,M,Q,O]
      ·linarith only[B,C,A,J,E,G,I,x,S,D,F,M,Q,O]
    ·rcases h.zero67 with Q|Q|Q|⟨Q,YB⟩|Q|Q|Q
     ·linarith only[M,Q]
     ·linarith only[V,Q]
     ·rcases h.ucM with O|O|O|O|⟨O,d⟩|O|O|O
      ·linarith only[M,O]
      ·linarith only[V,O]
      ·linarith only[B,C,A,E,G,x,S,o,D,F,M,m,Q,O]
      ·linarith only[B,C,K,A,E,G,I,S,n,hz.hw,D,F,M,O]
      ·linarith only[B,C,K,A,E,G,I,S,n,D,F,M,O,d]
      ·linarith only[B,C,K,A,E,G,S,n,hz.hw,D,F,M,m,O]
      ·linarith only[B,C,K,A,E,G,I,S,n,hz.hw,D,F,M,O]
      ·linarith only[B,C,K,A,E,G,I,S,n,hz.hw,D,F,M,O]
     ·rcases h.ucM with O|O|O|O|⟨O,d⟩|O|O|O
      ·linarith only[M,O]
      ·linarith only[V,O]
      ·linarith only[B,C,A,E,G,x,S,n,D,F,M,m,YB,O]
      ·linarith only[B,C,K,A,E,G,I,S,n,hz.hw,D,F,M,O]
      ·linarith only[B,C,A,J,E,G,I,S,n,D,F,M,O,d]
      ·linarith only[B,C,K,A,J,E,G,S,o,D,F,M,m,O]
      ·linarith only[B,C,A,J,E,G,I,x,S,hz.hw,D,F,M,O]
      ·linarith only[B,C,K,A,J,E,G,I,S,o,D,F,M,O]
     ·linarith only[B,C,A,J,E,G,x,S,hz.hw,D,F,M,m,Q]
     ·linarith only[B,C,A,J,E,G,I,x,S,hz.hw,D,F,M,Q]
     ·linarith only[B,C,A,J,E,G,I,S,n,hz.hw,D,F,M,Q]
  ·linarith only[B,C,K,A,J,E,h.pay.floor,yn,ya,rb,l,o,D,F,f]
  ·rcases h.noGPay with R|⟨R,g⟩|R
   ·linarith only[K,A,J,YD,YH,az,hz.hw,D,R]
   ·rcases h.cash67 with M|⟨M,V⟩
    ·linarith only[R,M]
    ·linarith only[B,C,K,A,J,E,G,h.pay.floor,av,l,o,D,F,V]
   ·linarith only[B,C,K,A,J,G,S,av,yn,ya,l,o,D,F,R]
  ·rcases ubS h.q.hp (by decide) (7) with R|R
   ·linarith only[A,n,YE,D,R]
   ·rcases h.ucJ with ⟨M,V⟩|⟨M,V⟩|⟨M,V,s,m⟩|⟨M,V,s,m⟩|⟨M,V,s,m⟩|⟨M,V,s,m⟩|⟨M,V,s,m⟩
    ·rcases h.uCases with Q|⟨Q,YB,YI,YK,YJ⟩
     ·linarith only[B,C,U,A,h.q.hK,G,N,YE,D,f,R,M,Q]
     ·rcases h.cash67 with O|⟨O,d⟩
      ·linarith only[YB,O]
      ·rcases ubS h.modT (by decide) (2) with P|P
       ·linarith only[B,C,W,U,A,G,uk,D,f,R,Q,YI,d,P]
       ·linarith only[B,C,U,A,G,N,uv,uk,D,f,R,YI,d,P]
    ·rcases ubS (show (a-a%2)%2=0 by omega) (by decide) (0) with Q|Q
     ·rcases step53 e (0) with O|O
      ·linarith only[B,C,U,A,YD,YH,G,N,S,YE,f,R,M,O]
      ·rcases h.neg hz with P|⟨P,YF⟩
       ·linarith only[B,C,U,A,G,N,S,ay,D,f,R,M,V,Q,O]
       ·linarith only[B,C,U,A,G,N,S,D,f,R,M,O,P]
     ·rcases ubS (show (a-a%2)%2=0 by omega) (by decide) (16) with O|O
      ·rcases step53 k (0) with P|P
       ·linarith only[B,C,U,A,h.q.hK,G,N,S,YE,D,f,R,M]
       ·linarith only[B,C,U,A,G,N,S,YE,D,f,R,M,P]
      ·linarith only[B,C,A,YD,YH,G,N,h.pay.floor,I,S,ya,D,f,R,M,O]
    ·linarith only[B,C,W,U,A,YD,YH,G,N,S,D,f,M,V,s]
    ·linarith only[B,C,W,A,YD,YH,G,S,n,D,f,M,V,s,m]
    ·linarith only[B,C,W,U,A,YD,YH,G,N,S,D,f,M,V,s]
    ·linarith only[B,C,W,A,YD,YH,G,S,n,D,f,M,V,s,m]
    ·linarith only[B,C,W,A,YD,YH,G,S,n,D,f,M,V,s,m]
  ·linarith only[B,C,W,A,N,um,S,uk,n,YE,D,F,f]
  ·linarith only[B,C,W,A,G,N,um,S,uk,n,YE,D,F]
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hb0 K R hw hf hp cost
  norm_num[ubJ] at lev
  subst H
  obtain ⟨s,n,Q,O,j,S,f,m,o,V,W,d,M,x⟩:=h.basics
  have B:=h.q.hv.1
  have C:=h.pay.pos
  have E:=h.q.he.1
  have J:=h.q.hL
  have P:=h.cz
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ef,gr,her,lf⟩:=h.outside K hw hf
  simp only[Mode53.far,Mode53.spec] at cost
  rcases ucN cost hp with ⟨D,A⟩|⟨D,A,I⟩|⟨D,A,I⟩|⟨D,A⟩
  ·rcases hf with F|F
   ·rcases h.cash67 with N|⟨N,U⟩
    ·linarith only[J,B,h.q.hv.2,h.q.ha,h.q.hK,P,C,h.pay.floor,O,M,K,R,A,F,N]
    ·linarith only[J,E,B,P,C,Q,S,f,M,K,R,A,F,N,U]
   ·linarith only[J,E,h.q.hi,B,h.b0,h.so,P,C,O,S,V,W,M,K,D,A,F]
  ·rcases hf with F|F
   ·linarith only[J,E,B,h.b0,h.so,P,C,Q,O,M,K,R,D,I,F]
   ·linarith only[J,E,h.q.hi,B,h.b0,h.so,P,C,O,S,V,W,M,K,A,I,F]
  ·linarith only[E,h.q.hi,B,h.b0,P,C,Q,O,M,K,ef,gr,D,A,I]
  ·linarith only[J,E,B,P,h.pay.floor,Q,O,S,M,K,R,hw,gr,D,A]
 ·intro k r e w a H G c b v i p T u z L xT yT h lev f o hk hs hv hL hX cost
  norm_num[ubJ] at lev
  subst H
  obtain ⟨re,un,m,S,uv,d,g,j,ue,n,W,ay,x,rb⟩:=h.basics
  have A:=h.pay.pos
  have B:=h.q.hv.1
  have C:=h.q.he.1
  have E:=h.q.hc
  have J:=h.q.hi
  have K:=h.cz
  have O:=h.pay.pole.1
  have U:=h.so
  have V:=h.b0
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have rv:2*v≤r:=by have :=h.q.hv;have :=h.q.hr;by_cases t:v=1<;>[have :=hv t;skip]<;>omega
  obtain ⟨M,nu,lmu,xmu,nuq,rest,eqn⟩:=cost
  rcases h.step f with I|I
  ·specialize eqn I
   simp only[Mode53.spec,ubL,ubM] at eqn
   rcases eqn with ⟨F,N⟩|⟨F,N,R,Q⟩|⟨F,N,R,Q⟩|⟨F,N,R⟩
   ·rcases nu with D|D
    ·linarith only[E,C,J,B,V,U,K,A,S,d,n,W,f,hk,hL,F,N,D]
    ·linarith only[E,C,B,V,U,K,A,m,S,f,o,hk,hL,F,N,D]
   ·rcases nu with D|D
    ·linarith only[E,C,J,B,V,U,K,A,S,d,n,W,f,hk,F,N,Q,D]
    ·linarith only[E,C,B,V,U,K,A,m,S,f,o,hk,F,N,Q,D]
   ·rcases nu with D|D
    ·linarith only[E,C,J,B,V,U,K,A,S,d,n,W,f,hk,F,N,Q,D]
    ·rcases ubS h.q.hp (by decide) (15) with P|P
     ·linarith only[E,B,V,U,K,A,m,S,f,o,hk,F,N,Q,D,P]
     ·linarith only[E,C,J,B,V,U,K,A,m,S,hk,I,N,Q,P]
   ·rcases nu with D|D
    ·linarith only[E,C,J,B,h.q.hr,h.q.hs,K,A,O,j,n,W,hk,lmu,I,R,D]
    ·rcases uca nuq with P|⟨P,YA⟩
     ·linarith only[E,C,B,V,U,K,A,m,S,o,hk,I,F,R,D,P]
     ·rcases ubS (show (a-a%2)%2=0 by omega) (by decide) (0) with s|s
      ·linarith only[E,C,J,B,h.q.hr,h.q.hs,K,A,O,j,hk,I,F,R]
      ·linarith only[E,C,J,B,K,A,h.limit,S,g,j,W,hk,I,F,R,s]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,ubL,ubM] at y
   rcases nu with F|F
   ·linarith only[C,J,B,K,A,O,d,g,j,n,W,x,hs,lmu,I,y,F]
   ·rcases uca nuq with D|⟨D,l⟩
    ·linarith only[C,B,V,U,K,A,m,S,x,o,hk,lmu,I,y,F,D]
    ·rcases ubS (show (a-a%2)%2=0 by omega) (by decide) (0) with P|P
     ·linarith only[C,J,B,h.q.hr,h.q.hK,K,A,O,j,x,hk,I,y,F,D]
     ·linarith only[C,J,B,K,A,h.limit,S,g,j,W,x,hk,I,y,D,l,P]
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hb0 high cost
  norm_num[ubJ] at lev
  subst H
  obtain ⟨re,un,um,m,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have A:=h.q.hv.1
  have B:=high.eq
  have C:=h.pay.pos
  have D:=h.q.hc
  have F:=h.q.he.1
  have J:=h.cz
  have K:=h.q.hL
  have P:=h.q.hi
  have R:=h.q.hv.2
  have U:=h.b0
  have W:=h.q.he.2
  have j:=h.so
  have l:=high.w2
  have YA:=h.q.ha
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have hg:=high.hi
  have x:=high.src
  have hw:r+1≤w:=high.hw
  obtain ⟨lm,la,lb⟩:=h.peak high
  obtain ⟨rest,hb2,hb3,one,se⟩:=cost
  rcases h.bucket hg with I|⟨I,d⟩|⟨I,d⟩|⟨I,d⟩
  ·specialize one I
   simp only[Main,Mode53.spec,ubL,ubM] at one
   rcases one with ⟨E,M,O,YB⟩|⟨E,M,O⟩|⟨E,M,O⟩|⟨E,M⟩|⟨E,M,O,YB⟩|⟨E,M,O⟩|⟨E,M,O,_⟩|⟨E,M⟩
   ·linarith only[A,R,YA,U,j,hg,hw,B,E]
   ·linarith only[A,R,YA,U,j,hg,hw,B,E]
   ·linarith only[D,A,U,j,J,C,m,av,hg,x,hw,B,la,E,M,O]
   ·linarith only[D,K,F,A,U,J,C,m,av,yn,ya,hg,x,B,la,E,M]
   ·rcases ubS h.q.hp (by decide) (25) with Q|Q
    ·linarith only[D,A,U,J,C,m,av,yn,ya,hg,x,B,la,E,M,YB,Q]
    ·rcases h.ueM high with ⟨N,o⟩|N|⟨N,o,YG,YC⟩|⟨N,o,YG,YC⟩
     ·linarith only[D,F,P,A,U,j,J,C,av,B,I,E,M,YB,Q,N]
     ·linarith only[D,F,P,A,J,C,m,av,B,I,E,M,YB,Q,N]
     ·linarith only[D,F,P,A,U,j,J,C,m,hg,B,E,M,YB,N,o]
     ·linarith only[D,W,A,U,j,J,h.pay.floor,m,hg,x,B,E,M,YB,N,YG]
   ·rcases ubS h.q.hp (by decide) (22) with Q|Q
    ·rcases step53 i (0) with N|N
     ·linarith only[D,K,A,U,J,C,m,av,yn,ya,hg,B,la,E,O,Q,N]
     ·rcases ubS h.q.hp (by decide) (21) with S|S
      ·linarith only[W,A,R,YA,U,j,hg,B,E,S]
      ·rcases step53 k (41) with V|V
       ·rcases ubS (show (a-a%2)%2=0 by omega) (by decide) (0) with f|f
        ·rcases h.cash67 with YE|⟨YE,YR⟩
         ·linarith only[D,K,A,J,C,m,ay,x,B,I,E,O,N,S,f,YE]
         ·linarith only[D,K,A,J,C,av,ay,x,B,I,E,O,N,S,f,YE]
        ·linarith only[W,A,R,U,j,ya,hg,B,E,Q,f]
       ·linarith only[D,K,A,J,C,h.pay.pole.1,av,x,B,I,E,O,N,S,V]
    ·rcases ubS (show (a-a%2)%2=0 by omega) (by decide) (0) with N|N
     ·rcases h.cash67 with S|⟨S,YF⟩
      ·linarith only[D,K,F,P,A,J,C,m,ay,B,I,E,O,Q,N,S]
      ·linarith only[D,K,F,P,A,J,C,av,ay,B,I,E,O,Q,N,YF]
     ·rcases h.cash67 with S|⟨S,YF⟩
      ·rcases step53 e (0) with V|V
       ·linarith only[D,K,P,A,U,j,J,C,m,x,I,E,O,Q,S]
       ·rcases ubS (show (a-a%2)%2=0 by omega) (by decide) (1) with f|f
        ·linarith only[D,K,P,A,J,C,m,ay,B,I,E,O,Q,S,V,f]
        ·linarith only[D,K,P,A,U,j,J,C,m,ya,hg,B,E,O,S,V,f]
      ·rcases h.uCases with V|⟨V,YU,YN,YT,YS⟩
       ·rcases ubS h.modT (by decide) (0) with f|f
        ·linarith only[S,V,f]
        ·linarith only[D,K,F,P,A,U,j,J,C,I,E,O,Q,V,f]
       ·rcases ubS h.q.hp (by decide) (23) with f|f
        ·linarith only[D,K,A,U,j,J,C,uv,hg,x,B,E,O,S,YN,f]
        ·linarith only[D,K,F,P,A,U,j,J,C,uv,B,I,E,O,YF,f]
   ·rcases h.ubv high with ⟨Q,n⟩|⟨Q,n,YH,g⟩|⟨Q,n,YH,g⟩|⟨Q,n,YH,g,YP⟩|⟨Q,n,YH,g,YP⟩
    ·rcases h.cash67 with N|⟨N,o⟩
     ·linarith only[Q,N]
     ·linarith only[D,F,A,J,h.pay.floor,av,x,B,l,lm,I,E,M,O,o]
    ·rcases ubS h.q.hp (by decide) (21) with N|N
     ·rcases ubS h.q.hp (by decide) (20) with S|S
      ·linarith only[W,A,R,YA,hg,lm,S]
      ·rcases step53 i (0) with V|V
       ·linarith only[D,A,YA,J,m,hg,B,E,M,O,Q,YH,g,N,V]
       ·rcases step53 p (158) with f|f
        ·linarith only[W,A,R,B,I,E,n,g,N,f]
        ·rcases ubS (show (a-a%2)%2=0 by omega) (by decide) (0) with YE|YE
         ·rcases step53 k (53) with YM|YM
          ·linarith only[D,A,J,m,ay,x,B,I,E,M,O,Q,S,V,f,YE]
          ·linarith only[D,A,YA,J,m,x,B,I,M,O,Q,g,N,V,YM]
         ·linarith only[W,ya,hg,B,n,N,YE]
     ·linarith only[D,F,A,J,m,x,B,I,E,M,O,Q,n,g,N]
    ·rcases ubS h.q.hp (by decide) (21) with N|N
     ·rcases ubS h.q.hp (by decide) (20) with S|S
      ·linarith only[W,R,YA,hg,lm,n,S]
      ·rcases step53 i (0) with V|V
       ·linarith only[D,J,un,m,av,yn,ya,B,lm,I,E,M,O,g,N,V]
       ·linarith only[W,R,n,V]
     ·rcases h.ueM high with ⟨S,YF⟩|S|⟨S,YF,YK,YJ⟩|⟨S,YF,YK,YJ⟩
      ·linarith only[Q,S]
      ·linarith only[P,B,l,I,n,YH,N,S]
      ·rcases step53 p (194) with V|V
       ·linarith only[D,P,J,m,x,B,I,E,M,O,Q,n,N,YK,YJ]
       ·linarith only[D,P,J,m,x,B,I,E,M,O,Q,n,N,YK,V]
      ·linarith only[D,P,J,m,x,high.w5,lm,I,E,M,O,Q,n,N,YJ]
    ·rcases ubS h.q.hp (by decide) (22) with N|N
     ·linarith only[D,F,A,J,m,x,B,lm,I,E,M,O,Q,n,g]
     ·linarith only[D,F,A,J,m,x,B,high.w5,I,E,M,O,Q,g,N]
    ·linarith only[D,F,A,J,m,x,B,lm,I,E,M,O,Q,n,g]
   ·rcases se I E with ⟨Q,n⟩|Q
    ·simp only at n
     rcases h.ubv high with ⟨N,o⟩|⟨N,o,YG,YC⟩|⟨N,o,YG,YC⟩|⟨N,o,YG,YC,YO⟩|⟨N,o,YG,YC,YO⟩
     ·linarith only[D,K,A,R,J,h.pay.floor,av,x,B,l,lm,I,E,M,o]
     ·linarith only[D,K,F,A,J,m,x,B,l,I,E,M,N,o,YC]
     ·linarith only[D,K,W,R,J,m,B,l,lm,I,E,M,N,o,YC]
     ·linarith only[D,K,F,A,J,m,x,B,lm,I,E,M,N,o,YC]
     ·linarith only[D,K,F,A,J,m,x,B,lm,I,E,M,N,o,YC]
    ·linarith only[D,K,A,R,J,h.pay.floor,m,av,x,B,l,lm,I,M,Q]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,ubL,ubM] at y
   linarith only[K,F,P,A,U,J,C,m,av,yn,ya,B,lm,la,I,d,y]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,ubL,ubM] at y
   rcases hb3 I with s|⟨s,YD,YI⟩|s
   ·linarith only[K,F,P,A,U,j,J,C,m,av,yn,ya,cm,B,I,y,s]
   ·linarith only[F,P,A,U,J,C,m,av,yn,ya,cm,lm,la,I,y,s,YD]
   ·linarith only[K,A,R,J,h.pay.floor,m,av,cm,x,B,l,lm,I,y,s]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,ubL,ubM] at y
   rcases h.ubv high with ⟨s,YD⟩|⟨s,YD,YI,YL⟩|⟨s,YD,YI,YL⟩|⟨s,YD,YI,YL,YQ⟩|⟨s,YD,YI,YL,YQ⟩
   ·linarith only[K,F,P,A,U,j,J,C,av,yn,ya,B,lm,I,d,y,s]
   ·linarith only[K,F,P,A,YA,U,j,J,C,m,B,lm,I,d,y,s]
   ·linarith only[K,P,U,J,C,m,av,yn,ya,B,lm,la,I,d,y,s,YD]
   ·linarith only[K,F,A,U,j,J,C,m,x,B,lm,I,d,y,s,YD]
   ·linarith only[K,F,A,U,j,J,C,m,x,B,lm,I,d,y,s,YD]
end ProximityPrize.SubmissionBinaryLower.ube.ubf
end
namespace ProximityPrize.SubmissionBinaryLower.uga.Frame
open Lean (RArray)
open FQ RationalRows ube.ubf
set_option maxRecDepth 25000
set_option maxHeartbeats 240000000
theorem LF6033 (z:Site74) (pay:∀ (d:Line53),ub6 .a 64 d → 0≤T0 64 z d):F6033 z:=by
 have h:=pay ⟨1209727,1209727,20,273753,1410479,-1684092,273706,0,1262512,3368243,69965,154422,-1340150,420836,72047,0,70138⟩ ⟨by decide,by decide,by decide,cast76xa33k0⟩
 dsimp only [F6033,holds,coords,R6033,qval,coord]
 norm_num [Line53.total,Line53.offset] at h
 linear_combination (2:ℚ)/1*h
end ProximityPrize.SubmissionBinaryLower.uga.Frame

section
set_option maxHeartbeats 95000000
set_option maxRecDepth 7600
namespace ProximityPrize.SubmissionBinaryLower.ube.ubf
theorem jet76eb1009k0:JRulesB72 .e .psi 2048 ⟨27401623,500,-73684186,17329806,19512412,-36842078,-10071364,0,7926472,58256522,0,9133711,-10766063,28448,1064032,0,0⟩ 871163 320769:=by
 constructor
 ·intro k r e w a H c b v i p T u z L xT yT yW yJ h lev hb0 hz cost mix jet _ _ _
  norm_num[ubJ] at lev
  obtain ⟨re,m,um,s,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have A:=le_max_right (T-2) 0
  have B:=h.q.hc
  have D:=h.pay.pole.1
  have E:=h.q.hv.2
  have F:=h.cz
  have G:=h.q.hv.1
  have I:=h.bi
  have K:=h.q.hL
  have O:=h.q.he.1
  have S:=h.q.hr
  have j:=h.so
  have YB:=h.q.hi
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨o,W,N,kz,YC,az,ar⟩:=h.noG hz
  simp only[Zero,ubq,psiSpec] at mix
  change Zero45 _ _ _ _ _ at cost
  simp only[Zero,urn,eSpec] at jet
  rcases cost with ⟨C,J,YG,YF⟩|⟨C,J⟩|⟨C,J⟩|⟨C,J⟩|⟨C,J⟩
  ·have U:0≤yJ:=by clear * - lev jet C h;have:=h.cz;omega
   rcases uqn (mix) C (by omega) with ⟨n,M,l,V⟩|⟨n,M,l,V,YE⟩
   ·rcases h.vCases with Q|⟨Q,YD,YK,YJ,YI,YH⟩
    ·rcases h.ucJ with ⟨R,P⟩|⟨R,P⟩|⟨R,P,f,x⟩|⟨R,P,f,x⟩|⟨R,P,f,x⟩|⟨R,P,f,x⟩|⟨R,P,f,x⟩
     ·linarith only[lev,A,B,G,I,j,F,m,o,W,N,C,J,V,U,R]
     ·rcases ubS (show (a-a%2)%2=0 by omega) (by omega) (0) with YA|YA
      ·rcases step53 i (0) with g|g
       ·linarith only[lev,A,B,h.q.hK,I,F,re,m,s,N,C,J,V,U,Q,g]
       ·rcases step53 k (-1) with d|d
        ·linarith only[lev,A,B,G,E,S,j,F,D,uk,o,J,n,V,U,d]
        ·linarith only[lev,A,B,E,S,I,F,m,s,o,C,J,V,U,g,d]
      ·rcases step53 k (-1) with g|g
       ·linarith only[lev,A,B,G,E,S,j,F,m,s,o,J,n,V,U,g]
       ·rcases step53 i (0) with d|d
        ·linarith only[lev,A,B,I,F,h.limit,re,m,s,ya,N,C,J,V,U,Q,YA,d]
        ·linarith only[lev,A,B,E,S,I,F,m,s,o,C,J,V,U,g,d]
     ·linarith only[lev,A,B,I,j,F,m,s,o,N,C,J,V,U,Q,P,f]
     ·linarith only[lev,A,B,I,j,F,m,s,o,N,C,J,V,U,Q,P,f]
     ·linarith only[lev,A,B,I,j,F,m,s,o,N,C,J,V,U,Q,P,f]
     ·linarith only[lev,A,B,I,j,F,m,s,o,N,C,J,V,U,Q,P,f]
     ·linarith only[lev,A,B,I,j,F,m,s,o,N,C,J,V,U,Q,P,f]
    ·rcases h.neg hz with R|⟨R,P⟩
     ·rcases ubS (show (a-a%2)%2=0 by omega) (by omega) (0) with YA|YA
      ·linarith only[lev,A,B,E,I,F,D,m,o,W,N,kz,J,V,U,Q]
      ·linarith only[lev,A,ya,YD,YA]
     ·linarith only[lev,A,B,O,YB,I,F,D,m,W,C,J,V,U,Q,R]
   ·linarith only[lev,A,B,G,I,j,D,m,o,W,N,C,J,V,YE,lev,U]
  ·have U:-(2*H)≤yJ:=by clear * - lev jet C h;have:=h.cz;omega
   rcases uhz (mix) C (by omega) with ⟨n,M⟩|⟨n,M,l⟩
   ·rcases h.noGPay with Q|⟨Q,YD⟩|Q
    ·linarith only[lev,A,O,G,E,h.b0,j,az,hz.hw,C,lev,Q]
    ·linarith only[lev,A,B,K,O,S,I,F,o,W,N,hz.hw,C,M,lev,U,Q]
    ·rcases h.ucJ with ⟨R,P⟩|⟨R,P⟩|⟨R,P,f,x⟩|⟨R,P,f,x⟩|⟨R,P,f,x⟩|⟨R,P,f,x⟩|⟨R,P,f,x⟩
     ·linarith only[lev,A,B,K,O,S,I,F,o,W,N,hz.hw,C,M,lev,U,R]
     ·linarith only[lev,A,B,K,YB,I,F,h.limit,m,s,uv,o,W,C,M,lev,U,P]
     ·linarith only[lev,A,B,K,G,E,S,I,F,m,s,W,N,C,M,lev,U]
     ·linarith only[lev,A,B,K,O,G,E,I,F,m,s,W,N,C,M,lev,U]
     ·linarith only[lev,A,B,K,G,E,S,I,F,m,s,o,N,C,M,lev,U]
     ·linarith only[lev,A,B,K,O,G,E,I,F,m,s,W,N,C,M,lev,U]
     ·linarith only[lev,A,B,K,O,G,E,I,F,m,s,W,N,C,M,lev,U]
   ·linarith only[lev,A,B,K,O,S,I,D,o,W,N,hz.hw,C,M,l,lev,U]
  ·have U:-(4*H)≤yJ:=by clear * - lev jet C h;have:=h.cz;omega
   obtain ⟨n,M⟩:=ugc (mix) C (by omega)
   rcases h.noGPay with Q|⟨Q,YD⟩|Q
   ·linarith only[lev,A,O,G,E,h.b0,j,az,hz.hw,C,lev,Q]
   ·linarith only[lev,A,B,K,G,E,S,I,F,m,W,N,C,M,lev,U,Q]
   ·linarith only[lev,A,B,K,G,E,I,F,D,m,W,N,hz.hw,C,M,lev,U]
  ·have U:-(4*H)≤yJ:=by clear * - lev jet C h;have:=h.cz;omega
   obtain ⟨n,M⟩:=ugT (mix) C (by omega)
   linarith only[lev,A,B,K,G,E,S,I,F,D,m,W,N,C,M,lev,U]
  ·have U:-(4*H)≤yJ:=by clear * - lev jet C h;have:=h.cz;omega
   rcases uqo (mix) C (by omega) with ⟨n,M,l⟩|⟨n,M,l⟩|⟨n,M⟩
   ·linarith only[lev,A,B,K,YB,I,j,F,D,s,o,kz,YC,C,l,lev,U]
   ·linarith only[lev,A,B,K,YB,I,j,D,s,o,kz,YC,C,M,l,lev,U]
   ·linarith only[lev,A,B,K,YB,I,j,F,D,s,o,kz,YC,n,M,lev,U]
 ·intro k r e w a H G c b v i p T u z L xT yT yW yJ h lev hb0 V R hw hf hp cost mix jet
  norm_num[ubJ] at lev
  obtain ⟨re,g,l,U,s,o,x,d,ue,m,n,ay,W,rb⟩:=h.basics
  have A:=le_max_right (T-2) 0
  have B:=h.pay.pole.1
  have D:=h.q.hv.2
  have F:=h.q.hL
  have J:=h.q.hi
  have O:=h.cz
  have P:=h.bi
  have S:=h.q.hc
  have j:=h.so
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ef,gr,her,lf⟩:=h.outside V hw hf
  obtain ⟨cost,more⟩:=cost
  simp only[ubq,psiSpec] at mix
  have Q:-(4*H)≤yJ:=by norm_num[urn,eSpec] at jet;exact jet
  rcases cost with ⟨C,M⟩|⟨C,M⟩|⟨C,M,f⟩|⟨C,M,f⟩|⟨C,M⟩
  ·rcases ulh (ucN mix hp) C (by omega) with ⟨I,E⟩|⟨I,E,N⟩
   ·rcases hf with K|K
    ·linarith only[lev,A,S,F,J,D,P,j,O,B,s,x,V,R,E,lev,Q,K]
    ·linarith only[lev,A,S,F,h.q.hv.1,D,P,j,O,B,o,m,n,V,R,C,E,lev,Q,K]
   ·rcases hf with K|K
    ·linarith only[lev,A,S,F,J,D,P,j,O,B,U,V,R,C,N,lev,Q,K]
    ·linarith only[lev,A,S,F,h.q.hv.1,D,P,j,O,B,o,m,n,V,R,C,N,lev,Q,K]
  ·obtain ⟨I,E,N⟩:=uet (ucN mix hp) C (by omega)
   linarith only[lev,A,S,F,J,P,j,O,B,U,W,R,gr,her,C,N,lev,Q]
  ·rcases umh (ucN mix hp) C (by omega) with ⟨I,E,N⟩|⟨I,E⟩
   ·linarith only[lev,A,J,P,j,O,B,U,W,R,ef,gr,her,I,E,N,lev,Q]
   ·linarith only[lev,A,F,J,D,P,O,B,U,W,R,hw,gr,her,I,E,lev,Q]
  ·obtain ⟨I,E⟩:=uqh (ucN mix hp) C (by omega)
   linarith only[lev,A,F,J,D,P,O,B,U,W,R,hw,gr,her,C,E,lev,Q]
  ·obtain ⟨I,E⟩:=uqi (ucN mix hp) C (by omega)
   linarith only[lev,A,F,J,D,P,O,B,U,W,R,hw,gr,her,C,E,lev,Q]
 ·intro k r e w a H G c b v i p T u z L xT yT yW yJ h lev Q P hk hs hv hL hX cost mix jet logs
  norm_num[ubJ] at lev
  obtain ⟨n,un,um,f,uv,m,uk,x,l,V,W,ay,d,rb⟩:=h.basics
  have A:=le_max_right (T-2) 0
  have B:=h.pay.pole.1
  have E:=h.q.hc
  have I:=h.so
  have J:=h.cz
  have K:=h.bi
  have O:=h.q.hv.2
  have S:=h.q.hv.1
  have g:=h.q.he.2
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have rv:2*v≤r:=by have :=h.q.hv;have :=h.q.hr;by_cases t:v=1<;>[have :=hv t;skip]<;>omega
  obtain ⟨M,nu,lmu,xmu,nuq,rest,eqn⟩:=cost
  obtain ⟨R,nu2,lmu2,xmu2,nuq2,rest2,eqn2⟩:=mix
  obtain ⟨U67,nu,lmu,xmu,nuq,um67,ur67⟩:=uq7 nu lmu xmu nuq nu2 lmu2 xmu2 nuq2
  obtain ⟨D,nu3,lmu3,xmu3,nuq3,rest3,eqn3⟩:=jet
  rcases h.step Q with F|F
  ·specialize eqn F
   simp only[Mode53.spec,ubL,ubM] at eqn
   specialize eqn2 F
   simp only[ubq,psiSpec] at eqn2
   specialize eqn3 F
   simp only[urn,eSpec] at eqn3
   obtain ⟨U75,nu,lmu,xmu,nuq,lo,ud⟩:=uq7 nu lmu xmu nuq nu3 lmu3 xmu3 nuq3
   rcases align75e1 eqn (lo.trans um67) eqn2 (lo.trans ur67) eqn3 ud (by omega) with ⟨⟨wx0,wx1⟩,⟨wx2,wx3⟩,N⟩|⟨⟨wx0,wx1,wx2,wx3⟩,⟨wx4,wx5,wx6,wx7⟩,N⟩|⟨⟨wx0,wx1,wx2,wx3⟩,⟨wx4,wx5,wx6,wx7⟩,N⟩|⟨⟨wx0,wx1,wx2⟩,⟨wx3,wx4,wx5⟩,N⟩
   ·rcases nu with C|C
    ·rcases h.vCases with j|⟨j,s,YC,YB,YA,o⟩
     ·linarith only[lev,A,E,S,O,K,I,J,B,f,V,W,Q,P,hk,lmu,wx0,wx3,lev,N,C]
     ·linarith only[lev,A,E,O,K,I,J,B,Q,P,hk,hL,wx0,wx3,lev,N,C,j,s,o]
    ·linarith only[lev,A,E,O,K,I,J,B,f,Q,P,hk,hs,hL,wx0,wx3,lev,N,C]
   ·rcases nu with C|C
    ·linarith only[lev,A,E,S,O,K,I,J,B,m,V,W,Q,P,hk,wx0,wx1,wx7,lev,N,C]
    ·linarith only[lev,A,E,g,h.q.hi,K,I,J,B,f,Q,P,hk,wx0,wx1,wx7,lev,N,C]
   ·rcases nu with C|C
    ·linarith only[lev,A,E,S,O,K,I,J,B,m,V,W,Q,P,hk,lmu,wx0,wx7,lev,N,C]
    ·linarith only[lev,A,E,g,h.q.hi,K,I,J,B,f,Q,P,hk,lmu,wx0,wx7,lev,N,C]
   ·rcases nu with C|C
    ·linarith only[lev,A,E,h.q.hr,K,I,J,B,n,m,l,V,W,P,hs,lmu,F,wx5,lev,N,C]
    ·linarith only[lev,A,E,h.q.hr,K,I,J,B,n,x,P,hs,rv,F,wx0,wx5,lev,N]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,ubL,ubM] at y
   have y2:=rest2 (by omega)
   simp only[ubq,psiSpec] at y2
   have y71:(-3*H)+3*U67≤yT:=by linarith only[lev,y,um67]
   have w71:(-2*H)+2*U67≤yW:=by linarith only[lev,y2,ur67]
   have N:=rest3 (by omega)
   norm_num[urn,eSpec] at N
   rcases nu with U|U
   ·linarith only[lev,A,g,S,K,I,J,B,m,V,W,d,P,hk,hL,lmu,F,w71,lev,N,U]
   ·linarith only[lev,A,K,I,J,B,n,f,x,d,P,hs,rv,lmu,F,w71,lev,N,U]
 ·intro k r e w a H G c b v i p T u z L xT yT yW yJ h lev hb0 high cost restY mainY jr jm logs ex
  norm_num[ubJ] at lev
  obtain ⟨re,un,um,g,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have A:=le_max_right (T-2) 0
  have C:=h.pay.pole.1
  have D:=high.eq
  have E:=h.q.hv.1
  have F:=h.q.hc
  have K:=high.w2
  have M:=h.cz
  have O:=h.bi
  have P:=h.q.hL
  have V:=h.q.he.1
  have f:=h.so
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have l:=high.hi
  have j:=high.src
  have hw:r+1≤w:=high.hw
  obtain ⟨lm,la,lb⟩:=h.peak high
  obtain ⟨rest,hb2,hb3,one,se⟩:=cost
  rcases h.bucket l with I|⟨I,x⟩|⟨I,x⟩|⟨I,x⟩
  ·specialize one I
   simp only[Main,Mode53.spec,ubL,ubM] at one
   have extra:=mainY I
   simp only[Main,ubq,psiSpec] at extra
   specialize jm I
   simp only[Main,urn,eSpec] at jm
   rcases one with ⟨B,J,n,YC⟩|⟨B,J,n⟩|⟨B,J,n⟩|⟨B,J⟩|⟨B,J,n,YC⟩|⟨B,J,n⟩|⟨B,J,n,_⟩|⟨B,J⟩
   ·have Q:-(4*H)≤yJ:=by clear * - lev jm B;omega
    obtain ⟨s,W,S,YB⟩:=compatibleMain67x0 (extra) B (by omega)
    linarith only[lev,A,E,h.q.hv.2,h.q.ha,h.b0,f,l,hw,D,B,lev]
   ·have Q:0≤yJ:=by clear * - lev jm B;omega
    obtain ⟨s,W,S⟩:=compatibleMain67x1 (extra) B (by omega)
    linarith only[lev,A,E,h.q.hv.2,h.q.ha,h.b0,f,l,hw,D,B,lev]
   ·have Q:-(2*H)≤yJ:=by clear * - lev jm B;omega
    obtain ⟨s,W,S⟩:=uqj (extra) B (by omega)
    linarith only[lev,A,F,E,f,M,C,g,av,l,j,hw,D,la,B,J,S,lev,Q]
   ·have Q:-(2*H)≤yJ:=by clear * - lev jm B;omega
    obtain ⟨s,W⟩:=uqk (extra) B (by omega)
    rcases ubS h.q.hp (by omega) (312460) with N|N
    ·linarith only[lev,A,F,P,E,O,f,M,C,un,av,l,j,D,la,B,W,lev,Q]
    ·linarith only[lev,A,F,P,V,E,O,f,M,C,av,l,j,D,la,B,W,Q,N]
   ·have Q:-(4*H)≤yJ:=by clear * - lev jm B;omega
    obtain ⟨s,W,S,YB⟩:=uql (extra) B (by omega)
    linarith only[lev,A,F,V,E,O,f,M,C,av,l,j,D,la,B,J,YB,lev,Q]
   ·have Q:0≤yJ:=by clear * - lev jm B;omega
    obtain ⟨s,W,S⟩:=uqm (extra) B (by omega)
    rcases ubS h.q.hp (by omega) (111968) with N|N
    ·rcases ubS (show (a-a%2)%2=0 by omega) (by omega) (0) with U|U
     ·linarith only[lev,A,F,P,E,h.q.ha,O,f,M,C,av,l,j,D,la,B,S,lev,Q]
     ·linarith only[lev,A,F,P,E,h.q.hv.2,O,f,M,C,g,ya,l,j,D,B,S,lev,Q,U]
    ·linarith only[lev,A,F,P,V,E,O,f,M,C,av,l,j,D,la,B,S,Q,N]
   ·have Q:-(2*H)≤yJ:=by clear * - lev jm B;omega
    obtain ⟨s,W,S,_⟩:=uiO (extra) B (by omega)
    rcases h.vCases with N|⟨N,d,YG,YF,YE,YD⟩
    ·rcases h.ubv high with ⟨U,R⟩|⟨U,R,m,o⟩|⟨U,R,m,o⟩|⟨U,R,m,o,YA⟩|⟨U,R,m,o,YA⟩
     ·linarith only[lev,A,F,V,O,M,av,j,D,K,lm,I,B,J,S,lev,Q,N,U]
     ·linarith only[lev,A,F,V,E,O,M,un,g,j,D,K,I,B,J,S,lev,Q,R]
     ·linarith only[lev,A,F,h.q.he.2,O,M,un,g,yn,ya,D,lm,I,B,J,S,lev,Q,N,R]
     ·linarith only[lev,A,F,V,O,M,un,g,j,D,lm,I,B,J,S,lev,Q,N,R]
     ·linarith only[lev,A,F,V,O,M,un,g,j,D,lm,I,B,J,S,lev,Q,N,R]
    ·rcases h.ubv high with ⟨U,R⟩|⟨U,R,m,o⟩|⟨U,R,m,o⟩|⟨U,R,m,o,YA⟩|⟨U,R,m,o,YA⟩
     ·linarith only[lev,A,YE,U]
     ·linarith only[lev,A,F,h.q.hi,O,M,C,j,D,K,I,B,J,S,lev,Q,N,d,YD]
     ·linarith only[lev,A,h.q.he.2,h.q.hi,K,N,d,m]
     ·linarith only[lev,A,j,K,N,d,R]
     ·linarith only[lev,A,j,K,N,d,R]
   ·have Q:-(4*H)≤yJ:=by clear * - lev jm B;omega
    obtain ⟨s,W⟩:=ued (extra) B (by omega)
    rcases se I B with ⟨N,d⟩|N
    ·simp only at d
     linarith only[lev,A,F,P,h.q.hi,O,M,C,g,j,D,K,high.w5,lm,I,B,W,lev,Q]
    ·linarith only[lev,A,F,P,h.q.hi,O,M,C,g,j,D,K,high.w5,lm,I,W,N,lev,Q]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,ubL,ubM] at y
   have y2:=restY (by omega)
   simp only[ubq,psiSpec] at y2
   have Q:=jr (by omega)
   norm_num[urn,eSpec] at Q
   linarith only[lev,A,P,E,O,f,M,C,g,av,j,D,K,la,I,x,y2,lev,Q]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,ubL,ubM] at y
   have y2:=restY (by omega)
   simp only[ubq,psiSpec] at y2
   have Q:=jr (by omega)
   norm_num[urn,eSpec] at Q
   linarith only[lev,A,P,E,O,f,M,C,g,av,cm,j,D,K,la,I,y2,lev,Q]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,ubL,ubM] at y
   have y2:=restY (by omega)
   simp only[ubq,psiSpec] at y2
   have Q:=jr (by omega)
   norm_num[urn,eSpec] at Q
   linarith only[lev,A,P,O,f,M,C,un,av,j,D,K,lm,la,I,x,y2,lev,Q]
end ProximityPrize.SubmissionBinaryLower.ube.ubf
end
namespace ProximityPrize.SubmissionBinaryLower.uga.Frame
open Lean (RArray)
open FQ RationalRows ube.ubf
set_option maxRecDepth 25000
set_option maxHeartbeats 240000000
theorem LF6052 (z:Site74) (J:ℚ) (b:J+8192≤2*(2*(z.x18-z.x19)+(z.x15-2*z.x19))) (pay:∀ (d:Line53) (C E:ℤ),ule .e .psi 2048 d C E → 0≤d.total 2048 z.db (2*z.dt+z.du) (z.back+z.boost) z.dt z.x14 ((z.x18-z.x19)/2) z.x10 (z.x17+z.x15-z.x19) (z.x15-2*z.x19) (z.x4+z.x5) z.x5 z.x6 (z.x8-z.x27) z.joint z.cr z.xr z.sr+C*z.mix+E*J):F6052 z:=by
 have h:=pay ⟨27401623,500,-73684186,17329806,19512412,-36842078,-10071364,0,7926472,58256522,0,9133711,-10766063,28448,1064032,0,0⟩ (871163) (320769) ⟨by decide,by decide,by decide,jet76eb1009k0⟩
 dsimp only [F6052,holds,coords,R6052,qval,coord]
 norm_num [Line53.total,Line53.offset] at h
 linear_combination (4:ℚ)/2*h + (1283076:ℚ)/2*b
end ProximityPrize.SubmissionBinaryLower.uga.Frame

section
set_option maxHeartbeats 95000000
set_option maxRecDepth 7600
namespace ProximityPrize.SubmissionBinaryLower.ube.ubf
theorem cast76xb3k5:Rules53 .a 1024 ⟨27042267,25556673,-32152939,7468115,18524725,-25992700,1809428,0,16960923,10,646400,4378199,-17440751,5721748,827462,0,943114⟩:=by
 constructor
 ·intro k r e w a H c b v i p T u z L xT yT h lev hb0 hz cost
  norm_num[ubJ] at lev
  subst H
  obtain ⟨re,g,um,V,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have A:=h.q.hc
  have B:=h.pay.pos
  have E:=h.q.hi
  have F:=h.bi
  have G:=h.q.hv.1
  have M:=h.cz
  have P:=h.q.he.2
  have S:=h.q.hL
  have d:=h.limit
  have l:=h.q.hv.2
  have YA:=h.q.he.1
  have YB:=h.q.hr
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨f,U,N,kz,YC,az,ar⟩:=h.noG hz
  simp only[Mode53.zero,Zero,Mode53.spec] at cost
  rcases cost with ⟨C,D,n,J⟩|⟨C,D,n,J,m⟩|⟨C,D⟩|⟨C,D,n⟩|⟨C,D⟩|⟨C,D,n⟩|⟨C,D,n⟩|⟨C,D⟩
  ·rcases h.cash67 with I|⟨I,W⟩
   ·rcases h.noGPay with j|⟨j,YD⟩|j
    ·rcases h.ucJ with ⟨R,K⟩|⟨R,K⟩|⟨R,K,O,Q⟩|⟨R,K,O,Q⟩|⟨R,K,O,Q⟩|⟨R,K,O,Q⟩|⟨R,K,O,Q⟩
     ·linarith only[I,R]
     ·rcases step53 i (0) with x|x
      ·linarith only[A,G,h.q.hK,h.b0,F,M,B,g,V,U,N,C,D,J]
      ·linarith only[A,l,YB,h.q.hK,h.so,M,B,V,f,C,D,J,I,x]
     ·linarith only[A,E,F,M,B,V,f,U,N,C,D,J,I,K,O]
     ·linarith only[A,E,F,M,B,V,f,U,N,C,D,J,I,K,O]
     ·linarith only[A,E,F,M,B,V,f,U,N,C,D,J,I,K,O]
     ·linarith only[A,P,E,F,M,V,f,N,C,D,J,I,K,O,Q]
     ·linarith only[A,P,G,F,M,V,f,N,C,D,J,I,K,O,Q]
    ·linarith only[I,j]
    ·rcases h.ucJ with ⟨R,K⟩|⟨R,K⟩|⟨R,K,O,Q⟩|⟨R,K,O,Q⟩|⟨R,K,O,Q⟩|⟨R,K,O,Q⟩|⟨R,K,O,Q⟩
     ·linarith only[I,R]
     ·rcases step53 i (0) with x|x
      ·linarith only[A,G,h.q.hK,h.b0,F,M,B,g,V,U,N,C,D,J]
      ·linarith only[A,l,YB,h.q.hK,h.so,M,B,V,f,C,D,J,I,x]
     ·linarith only[A,E,F,M,B,V,f,U,N,C,D,J,I,K,O]
     ·linarith only[A,E,F,M,B,V,f,U,N,C,D,J,I,K,O]
     ·linarith only[A,E,F,M,B,V,f,U,N,C,D,J,I,K,O]
     ·linarith only[A,P,E,F,M,V,f,N,C,D,J,I,K,O,Q]
     ·linarith only[A,P,G,F,M,V,f,N,C,D,J,I,K,O,Q]
   ·linarith only[A,E,F,h.so,M,B,g,ue,U,N,C,D,J,I]
  ·rcases h.ucJ with ⟨I,W⟩|⟨I,W⟩|⟨I,W,o,s⟩|⟨I,W,o,s⟩|⟨I,W,o,s⟩|⟨I,W,o,s⟩|⟨I,W,o,s⟩
   ·linarith only[A,E,F,h.so,B,g,ue,U,N,C,D,J,m,I]
   ·linarith only[A,E,G,F,h.so,B,g,V,U,N,C,D,J,m]
   ·linarith only[A,E,F,B,V,f,U,N,C,D,J,m,I,W,o]
   ·linarith only[A,E,F,B,V,f,U,N,C,D,J,m,I,W,o]
   ·linarith only[A,E,F,B,V,f,U,N,C,D,J,m,I,W,o]
   ·linarith only[A,P,E,F,V,f,N,C,D,J,m,I,W,o,s]
   ·linarith only[A,P,G,F,V,f,N,C,D,J,m,I,W,o,s]
  ·rcases h.cash67 with I|⟨I,W⟩
   ·rcases h.noGPay with j|⟨j,YD⟩|j
    ·linarith only[YA,G,l,h.b0,h.so,az,hz.hw,C,j]
    ·linarith only[I,j]
    ·rcases h.ucJ with ⟨R,K⟩|⟨R,K⟩|⟨R,K,O,Q⟩|⟨R,K,O,Q⟩|⟨R,K,O,Q⟩|⟨R,K,O,Q⟩|⟨R,K,O,Q⟩
     ·linarith only[I,R]
     ·linarith only[A,S,P,G,F,M,d,g,V,f,U,C,D,j,K]
     ·linarith only[A,S,YA,G,l,YB,F,M,d,V,N,C,D,I,Q]
     ·linarith only[A,S,P,E,G,F,M,d,g,V,U,C,D,j,Q]
     ·linarith only[A,S,G,YB,F,M,re,V,f,N,C,D,I,O,Q]
     ·linarith only[A,S,P,E,F,M,d,g,V,f,U,C,D,j,Q]
     ·linarith only[A,S,P,G,F,M,d,g,V,f,U,C,D,j,Q]
   ·linarith only[A,S,E,YB,F,M,ur,ue,N,az,hz.hw,C,D,I,W]
  ·linarith only[A,S,YA,G,F,h.pay.floor,um,rb,f,U,N,az,C,D,n]
  ·linarith only[A,S,YA,G,F,M,h.pay.floor,um,rb,f,U,N,az,C,D]
  ·linarith only[A,S,E,F,M,B,V,uv,uk,f,kz,YC,C,n]
  ·linarith only[A,S,E,F,B,V,uv,uk,f,kz,YC,C,D,n]
  ·linarith only[A,S,E,F,M,B,V,uv,uk,f,kz,YC,C,D]
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hb0 M V hw hf hp cost
  norm_num[ubJ] at lev
  subst H
  obtain ⟨n,Q,f,O,N,P,j,W,m,S,U,s,K,o⟩:=h.basics
  have C:=h.q.he.2
  have D:=h.pay.pos
  have I:=h.q.hi
  have J:=h.q.hL
  have R:=h.cz
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ef,gr,her,lf⟩:=h.outside M hw hf
  simp only[Mode53.far,Mode53.spec] at cost
  rcases ucN cost hp with ⟨B,A⟩|⟨B,A,F⟩|⟨B,A,F⟩|⟨B,A⟩
  ·rcases hf with E|E
   ·linarith only[J,C,I,h.q.hv.2,h.q.hK,h.bi,R,D,h.pay.floor,O,N,P,K,M,A,E]
   ·linarith only[J,C,I,h.b0,h.so,R,D,h.pay.pole.1,Q,P,S,U,K,M,B,A,E]
  ·rcases hf with E|E
   ·linarith only[J,C,I,h.q.hv.2,h.b0,h.so,R,D,O,N,K,M,B,F,E]
   ·linarith only[J,C,I,h.b0,h.so,R,D,h.pay.pole.1,Q,P,S,U,K,M,A,F,E]
  ·linarith only[C,I,h.b0,h.so,R,D,Q,O,N,K,gr,her,B,A,F]
  ·linarith only[J,C,I,h.bi,R,h.pay.floor,O,N,P,K,V,hw,gr,her,B,A]
 ·intro k r e w a H G c b v i p T u z L xT yT h lev U o hk hs hv hL hX cost
  norm_num[ubJ] at lev
  subst H
  obtain ⟨re,j,um,S,W,f,uk,ur,m,s,x,ay,d,rb⟩:=h.basics
  have A:=h.pay.pos
  have B:=h.q.he.2
  have C:=h.q.hi
  have D:=h.pay.pole.1
  have I:=h.q.hc
  have K:=h.so
  have N:=h.cz
  have O:=h.b0
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have rv:2*v≤r:=by have :=h.q.hv;have :=h.q.hr;by_cases t:v=1<;>[have :=hv t;skip]<;>omega
  obtain ⟨M,nu,lmu,xmu,nuq,rest,eqn⟩:=cost
  rcases h.step U with J|J
  ·specialize eqn J
   simp only[Mode53.spec,ubL,ubM] at eqn
   rcases eqn with ⟨F,P⟩|⟨F,P,Q,R⟩|⟨F,P,Q,R⟩|⟨F,P,Q⟩
   ·rcases nu with E|E
    ·linarith only[I,B,C,O,K,N,A,D,j,f,s,x,U,hk,hL,F,P,E]
    ·linarith only[I,B,C,O,K,N,A,S,W,U,o,hk,hL,F,P,E]
   ·rcases nu with E|E
    ·linarith only[I,B,C,O,K,N,A,D,j,f,s,x,U,hk,F,P,R,E]
    ·linarith only[I,B,C,O,K,N,A,S,W,U,o,hk,F,P,R,E]
   ·rcases nu with E|E
    ·linarith only[I,B,C,O,K,N,A,D,j,f,s,x,U,hk,F,P,R,E]
    ·linarith only[I,B,C,O,K,N,A,S,W,U,o,hk,F,P,R,E]
   ·rcases nu with E|E
    ·linarith only[I,B,C,O,K,N,A,D,S,f,m,hk,rv,lmu,J,Q,E]
    ·rcases uca nuq with n|⟨n,YA⟩
     ·linarith only[I,B,C,O,K,N,A,S,W,o,hk,J,F,Q,E,n]
     ·rcases h.cash67 with V|⟨V,g⟩
      ·linarith only[I,B,C,O,K,N,A,S,m,hk,rv,J,F,Q,V]
      ·linarith only[I,B,O,K,N,A,re,j,f,m,hk,J,F,Q,V,g]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,ubL,ubM] at y
   rcases nu with F|F
   ·linarith only[B,C,h.q.hv.1,O,K,N,A,D,j,f,m,d,hs,lmu,J,y,F]
   ·rcases uca nuq with E|⟨E,l⟩
    ·linarith only[B,C,h.q.hv.2,O,K,N,A,D,W,d,hk,lmu,J,y,F,E]
    ·linarith only[B,C,O,K,N,A,S,W,m,d,hk,rv,J,y,E,l]
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hb0 high cost
  norm_num[ubJ] at lev
  subst H
  obtain ⟨re,l,um,d,uv,s,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have A:=h.q.he.2
  have B:=high.eq
  have D:=h.q.hv.2
  have I:=h.pay.pole.1
  have J:=h.pay.pos
  have K:=h.q.hv.1
  have M:=h.q.hc
  have P:=h.cz
  have R:=high.w2
  have S:=h.q.hi
  have U:=h.q.hL
  have W:=h.b0
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have o:=high.hi
  have ie:=high.src
  have hw:r+1≤w:=high.hw
  obtain ⟨n,la,lb⟩:=h.peak high
  obtain ⟨rest,hb2,hb3,one,se⟩:=cost
  rcases h.bucket o with F|⟨F,j⟩|⟨F,j⟩|⟨F,j⟩
  ·specialize one F
   simp only[Main,Mode53.spec,ubL,ubM] at one
   rcases one with ⟨C,E,N,x⟩|⟨C,E,N⟩|⟨C,E,N⟩|⟨C,E⟩|⟨C,E,N,x⟩|⟨C,E,N⟩|⟨C,E,N,_⟩|⟨C,E⟩
   ·linarith only[K,D,h.q.ha,W,h.so,o,hw,B,C]
   ·linarith only[K,D,h.q.ha,W,h.so,o,hw,B,C]
   ·linarith only[M,A,K,W,P,J,I,s,yn,ya,o,hw,B,la,C,E,N]
   ·linarith only[M,U,A,S,W,P,J,I,l,s,yn,ya,o,B,la,C,E]
   ·linarith only[M,A,S,W,P,J,I,l,s,yn,ya,o,B,la,C,E,x]
   ·rcases ubS h.q.hp (by decide) (358) with O|O
    ·rcases ubS h.q.hp (by decide) (357) with Q|Q
     ·linarith only[A,K,D,h.q.ha,W,h.so,o,B,C,Q]
     ·rcases h.cash67 with g|⟨g,YJ⟩
      ·rcases h.vCases with YA|⟨YA,YD,YI,YC,YH,YG⟩
       ·linarith only[M,U,A,S,W,P,J,d,B,la,F,C,N,Q,g,YA]
       ·linarith only[A,o,B,C,O,YD,YC]
      ·linarith only[M,U,A,S,W,P,J,l,s,o,B,la,C,N,Q,g]
    ·linarith only[M,U,A,S,D,W,h.so,P,J,I,uv,F,C,N,O]
   ·rcases h.ubv high with ⟨O,V⟩|⟨O,V,m,f⟩|⟨O,V,m,f⟩|⟨O,V,m,f,YF⟩|⟨O,V,m,f,YF⟩
    ·rcases h.fix with Q|⟨Q,YB,YE⟩
     ·linarith only[O,Q]
     ·linarith only[M,A,K,D,h.bi,P,h.pay.floor,s,B,R,n,F,C,E,N,V]
    ·rcases ubS h.q.hp (by decide) (340) with Q|Q
     ·linarith only[A,K,D,h.q.ha,o,n,Q]
     ·linarith only[M,A,D,h.bi,P,d,B,R,F,C,E,N,O,m,f,Q]
    ·rcases h.vCases with Q|⟨Q,YB,YE,YM,YL,YK⟩
     ·linarith only[M,A,h.bi,P,d,yn,ya,B,n,F,C,E,N,O,V,f,Q]
     ·linarith only[A,S,R,m,Q,YB]
    ·linarith only[M,K,D,h.bi,P,d,ie,B,n,F,C,E,N,O,V,f]
    ·linarith only[M,K,D,h.bi,P,d,ie,B,n,F,C,E,N,O,V,f]
   ·rcases se F C with ⟨O,V⟩|O
    ·simp only at V
     linarith only[M,U,A,K,D,h.bi,P,h.pay.floor,d,s,B,R,n,F,C,E]
    ·linarith only[M,U,A,K,D,h.bi,P,h.pay.floor,d,s,B,R,n,F,E,O]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,ubL,ubM] at y
   linarith only[U,A,S,W,P,J,I,l,s,B,R,n,la,F,j,y]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,ubL,ubM] at y
   linarith only[U,A,S,W,P,J,I,l,s,cm,B,R,n,la,F,y]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,ubL,ubM] at y
   linarith only[U,A,S,W,P,J,I,l,s,B,R,n,la,F,j,y]
end ProximityPrize.SubmissionBinaryLower.ube.ubf
end
namespace ProximityPrize.SubmissionBinaryLower.uga.Frame
open Lean (RArray)
open FQ RationalRows ube.ubf
set_option maxRecDepth 25000
set_option maxHeartbeats 240000000
theorem LF6064 (z:Site74) (pay:∀ (d:Line53),ub6 .a 1024 d → 0≤T0 1024 z d):F6064 z:=by
 have h:=pay ⟨27042267,25556673,-32152939,7468115,18524725,-25992700,1809428,0,16960923,10,646400,4378199,-17440751,5721748,827462,0,943114⟩ ⟨by decide,by decide,by decide,cast76xb3k5⟩
 dsimp only [F6064,holds,coords,R6064,qval,coord]
 norm_num [Line53.total,Line53.offset] at h
 linear_combination (2:ℚ)/1*h
end ProximityPrize.SubmissionBinaryLower.uga.Frame

section
set_option maxHeartbeats 95000000
set_option maxRecDepth 7600
namespace ProximityPrize.SubmissionBinaryLower.ube.ubf
theorem cast76xt1053k3:MixRules62 .psi 256 ⟨30734064,500,-82582761,19110855,22180650,-41291366,-11622755,0,1524033,103071834,0,10244524,-11778351,1382149,1165409,0,132356⟩ 987604:=by
 constructor
 ·intro k r e w a H c b v i p T u z L xT yT yW h lev hb0 hz cost mix
  norm_num[ubJ] at lev
  subst H
  obtain ⟨l,m,um,j,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have A:=h.q.hc
  have D:=h.q.hv.2
  have E:=h.pay.pole.1
  have F:=h.q.hv.1
  have G:=h.bi
  have I:=h.q.hL
  have J:=h.cz
  have o:=h.so
  have s:=h.q.hr
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨V,U,M,kz,x,az,ar⟩:=h.noG hz
  simp only[Zero,ubq,psiSpec] at mix
  change Zero45 _ _ _ _ _ at cost
  rcases cost with ⟨B,C,YC,P⟩|⟨B,C⟩|⟨B,C⟩|⟨B,C⟩|⟨B,C⟩
  ·rcases uqn (mix) B (by decide) with ⟨W,K,n,S⟩|⟨W,K,n,S,YB⟩
   ·rcases h.vCases with O|⟨O,YA,YG,YF,YE,YD⟩
    ·rcases h.ucJ with ⟨Q,N⟩|⟨Q,N⟩|⟨Q,N,R,f⟩|⟨Q,N,R,f⟩|⟨Q,N,R,f⟩|⟨Q,N,R,f⟩|⟨Q,N,R,f⟩
     ·linarith only[A,F,G,o,J,m,V,U,M,B,C,P,S,Q]
     ·rcases step53 i (0) with g|g
      ·linarith only[A,h.q.hs,G,J,l,m,j,M,B,C,P,S,O,g]
      ·rcases step53 k (-1) with d|d
       ·linarith only[A,F,D,s,o,J,E,uk,V,C,P,W,S,d]
       ·linarith only[A,D,s,G,J,m,j,V,B,C,P,S,g,d]
     ·linarith only[A,G,o,J,m,j,V,M,B,C,P,S,O,N,R]
     ·linarith only[A,G,o,J,m,j,V,M,B,C,P,S,O,N,R]
     ·linarith only[A,G,o,J,m,j,V,M,B,C,P,S,O,N,R]
     ·linarith only[A,G,o,J,m,j,V,M,B,C,P,S,O,N,R]
     ·linarith only[A,G,o,J,m,j,V,M,B,C,P,S,O,N,R]
    ·linarith only[A,h.q.hi,G,J,E,m,V,U,kz,B,C,P,S,O]
   ·linarith only[A,F,G,o,E,m,V,U,M,B,C,P,S,YB]
  ·rcases uhz (mix) B (by decide) with ⟨W,K⟩|⟨W,K,n⟩
   ·rcases h.noGPay with O|⟨O,YA⟩|O
    ·linarith only[h.q.he.1,F,D,h.b0,o,az,hz.hw,B,O]
    ·linarith only[A,I,D,G,J,l,V,U,M,hz.hw,B,C,K,O]
    ·rcases h.ucJ with ⟨Q,N⟩|⟨Q,N⟩|⟨Q,N,R,f⟩|⟨Q,N,R,f⟩|⟨Q,N,R,f⟩|⟨Q,N,R,f⟩|⟨Q,N,R,f⟩
     ·linarith only[A,I,D,G,J,l,V,U,M,hz.hw,B,C,K,Q]
     ·linarith only[A,I,h.q.hi,G,J,h.limit,m,j,uv,V,U,B,C,K,N]
     ·linarith only[A,I,F,D,G,J,m,j,U,M,hz.hw,B,C,K]
     ·linarith only[A,I,F,D,s,G,J,m,j,V,M,B,C,K]
     ·linarith only[A,I,F,D,s,G,J,m,j,V,M,B,C,K]
     ·linarith only[A,I,F,D,s,G,J,m,j,U,M,B,C,K]
     ·linarith only[A,I,F,D,G,J,m,j,U,M,hz.hw,B,C,K]
   ·linarith only[A,I,D,G,E,l,j,V,M,hz.hw,B,C,K,n]
  ·obtain ⟨W,K⟩:=ugc (mix) B (by decide)
   rcases h.noGPay with O|⟨O,YA⟩|O
   ·linarith only[h.q.he.1,F,D,h.b0,o,az,hz.hw,B,O]
   ·linarith only[A,I,D,G,J,l,V,U,M,hz.hw,B,C,K,O]
   ·linarith only[A,I,D,G,J,E,l,j,V,M,hz.hw,B,C,K]
  ·obtain ⟨W,K⟩:=ugT (mix) B (by decide)
   linarith only[A,I,F,D,s,G,J,E,m,U,M,B,C,K]
  ·rcases uqo (mix) B (by decide) with ⟨W,K,n⟩|⟨W,K,n⟩|⟨W,K⟩
   ·linarith only[A,I,h.q.he.2,F,G,J,E,j,V,kz,x,B,C,n]
   ·linarith only[A,I,h.q.he.2,F,G,E,j,V,kz,x,B,C,K,n]
   ·linarith only[A,I,h.q.he.2,G,J,E,j,uk,V,kz,x,C,W,K]
 ·intro k r e w a H G c b v i p T u z L xT yT yW h lev hb0 U N hw hf hp cost mix
  norm_num[ubJ] at lev
  subst H
  obtain ⟨g,j,x,S,o,n,m,s,d,W,f,ay,O,l⟩:=h.basics
  have A:=h.pay.pole.1
  have F:=h.q.hi
  have I:=h.q.hL
  have J:=h.q.he.1
  have P:=h.cz
  have Q:=h.bi
  have V:=h.q.hv.2
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ef,gr,her,lf⟩:=h.outside U hw hf
  obtain ⟨cost,more⟩:=cost
  simp only[ubq,psiSpec] at mix
  rcases cost with ⟨B,C⟩|⟨B,C⟩|⟨B,C,K⟩|⟨B,C,K⟩|⟨B,C⟩
  ·rcases ulh (ucN mix hp) B (by decide) with ⟨E,D⟩|⟨E,D,M⟩
   ·rcases hf with R|R
    ·linarith only[I,J,F,Q,h.so,P,A,j,m,O,U,N,C,D,R]
    ·linarith only[I,J,h.q.hv.1,Q,h.so,P,A,n,W,f,O,U,N,B,C,D,R]
   ·linarith only[I,J,F,Q,h.so,P,A,S,O,U,N,gr,C,E,M]
  ·obtain ⟨E,D,M⟩:=uet (ucN mix hp) B (by decide)
   linarith only[I,J,F,Q,h.so,P,A,S,O,U,N,gr,B,C,M]
  ·rcases umh (ucN mix hp) B (by decide) with ⟨E,D,M⟩|⟨E,D⟩
   ·linarith only[J,F,Q,P,A,S,O,U,N,ef,gr,B,K,D,M]
   ·linarith only[I,F,V,Q,P,A,S,O,N,hw,gr,her,K,E,D]
  ·obtain ⟨E,D⟩:=uqh (ucN mix hp) B (by decide)
   linarith only[I,F,V,Q,P,A,S,O,N,hw,gr,her,B,K,D]
  ·obtain ⟨E,D⟩:=uqi (ucN mix hp) B (by decide)
   linarith only[I,F,V,Q,P,A,S,O,N,hw,gr,her,B,C,D]
 ·intro k r e w a H G c b v i p T u z L xT yT yW h lev O K hk hs hv hL hX cost mix
  norm_num[ubJ] at lev
  subst H
  obtain ⟨g,o,s,W,n,f,x,j,d,U,V,ay,m,l⟩:=h.basics
  have A:=h.pay.pole.1
  have B:=h.q.he.1
  have D:=h.q.hc
  have F:=h.so
  have I:=h.cz
  have J:=h.bi
  have N:=h.q.hv.1
  have P:=h.q.hi
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have rv:2*v≤r:=by have :=h.q.hv;have :=h.q.hr;by_cases t:v=1<;>[have :=hv t;skip]<;>omega
  obtain ⟨M,nu,lmu,xmu,nuq,rest,eqn⟩:=cost
  obtain ⟨R,nu2,lmu2,xmu2,nuq2,rest2,eqn2⟩:=mix
  obtain ⟨U67,nu,lmu,xmu,nuq,um67,ur67⟩:=uq7 nu lmu xmu nuq nu2 lmu2 xmu2 nuq2
  rcases h.step O with E|E
  ·specialize eqn E
   simp only[Mode53.spec,ubL,ubM] at eqn
   specialize eqn2 E
   simp only[ubq,psiSpec] at eqn2
   rcases uz3 eqn eqn2 um67 ur67 (by decide) with ⟨⟨wx0,wx1⟩,⟨wx2,wx3⟩⟩|⟨⟨wx0,wx1,wx2,wx3⟩,⟨wx4,wx5,wx6,wx7⟩⟩|⟨⟨wx0,wx1,wx2,wx3⟩,⟨wx4,wx5,wx6,wx7⟩⟩|⟨⟨wx0,wx1,wx2⟩,⟨wx3,wx4,wx5⟩⟩
   ·rcases nu with C|C
    ·rcases ubS h.q.hp (by decide) (134) with Q|Q
     ·linarith only[D,N,J,F,I,A,f,U,V,O,K,hk,hL,wx0,wx1,wx3,C,Q]
     ·linarith only[D,B,P,J,F,I,A,W,K,hk,hL,E,wx1,wx3,Q]
    ·linarith only[D,B,P,J,F,I,A,W,O,K,hk,hL,wx0,wx1,wx3,C]
   ·rcases nu with C|C
    ·linarith only[D,B,N,J,F,I,A,f,U,V,O,K,hk,wx0,wx1,wx3,wx7,C]
    ·linarith only[D,B,P,J,F,I,A,W,O,K,hk,wx0,wx1,wx3,wx7,C]
   ·rcases nu with C|C
    ·linarith only[D,B,N,J,F,I,A,f,U,V,O,K,hk,wx0,wx1,wx3,wx7,C]
    ·linarith only[D,B,P,J,F,I,A,W,O,K,hk,wx0,wx1,wx3,wx7,C]
   ·rcases nu with C|C
    ·linarith only[D,B,P,h.q.hr,J,F,I,A,j,U,V,K,hs,lmu,E,wx2,wx5,C]
    ·linarith only[D,B,h.q.hs,J,F,I,A,W,K,hk,rv,E,wx0,wx2,wx5]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,ubL,ubM] at y
   have y2:=rest2 (by omega)
   simp only[ubq,psiSpec] at y2
   have y71:-768+3*U67≤yT:=by linarith only[y,um67]
   have w71:-512+2*U67≤yW:=by linarith only[y2,ur67]
   rcases nu with S|S
   ·linarith only[B,N,J,F,I,A,f,U,V,m,K,hs,hL,lmu,E,y71,w71,S]
   ·linarith only[B,h.q.hr,J,F,I,A,j,m,K,hs,rv,lmu,E,y71,w71,S]
 ·intro k r e w a H G c b v i p T u z L xT yT yW h lev hb0 high cost restY mainY _
  norm_num[ubJ] at lev
  subst H
  obtain ⟨re,un,um,s,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have A:=high.eq
  have B:=h.pay.pole.1
  have D:=h.q.hc
  have E:=h.q.he.1
  have I:=h.q.hv.1
  have M:=h.cz
  have O:=h.q.hi
  have P:=h.bi
  have Q:=h.q.hL
  have U:=h.so
  have W:=high.w2
  have YC:=h.q.hv.2
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have d:=high.hi
  have f:=high.src
  have hw:r+1≤w:=high.hw
  obtain ⟨lm,la,lb⟩:=h.peak high
  obtain ⟨rest,hb2,hb3,one,se⟩:=cost
  rcases h.bucket d with F|⟨F,x⟩|⟨F,x⟩|⟨F,x⟩
  ·specialize one F
   simp only[Main,Mode53.spec,ubL,ubM] at one
   have extra:=mainY F
   simp only[Main,ubq,psiSpec] at extra
   rcases one with ⟨C,J,K,m⟩|⟨C,J,K⟩|⟨C,J,K⟩|⟨C,J⟩|⟨C,J,K,m⟩|⟨C,J,K⟩|⟨C,J,K,_⟩|⟨C,J⟩
   ·obtain ⟨o,j,R,YA⟩:=compatibleMain67x0 (extra) C (by decide)
    linarith only[I,YC,h.q.ha,h.b0,U,d,hw,A,C]
   ·obtain ⟨o,j,R⟩:=compatibleMain67x1 (extra) C (by decide)
    linarith only[I,YC,h.q.ha,h.b0,U,d,hw,A,C]
   ·obtain ⟨o,j,R⟩:=uqj (extra) C (by decide)
    linarith only[D,I,h.b0,U,M,B,av,yn,ya,d,f,hw,A,C,J,K,R]
   ·obtain ⟨o,j⟩:=uqk (extra) C (by decide)
    linarith only[D,Q,E,I,P,U,M,B,av,d,f,A,la,C,J,j]
   ·obtain ⟨o,j,R,YA⟩:=uql (extra) C (by decide)
    rcases h.vCases with S|⟨S,V,g,YB,YF,YG⟩
    ·rcases ubS h.q.hp (by decide) (102) with N|N
     ·linarith only[D,I,U,M,B,s,yn,ya,d,f,A,la,C,J,m,YA,N]
     ·rcases ubS (show (a-a%2)%2=0 by omega) (by decide) (0) with n|n
      ·linarith only[D,E,O,P,M,B,s,ay,A,F,C,J,m,YA,S,N,n]
      ·linarith only[D,E,I,P,U,M,B,s,ya,d,f,A,C,J,m,YA,n]
    ·linarith only[D,O,P,U,M,B,d,f,A,C,J,m,YA,S,V,YG]
   ·obtain ⟨o,j,R⟩:=uqm (extra) C (by decide)
    rcases ubS h.q.hp (by decide) (89) with S|S
    ·linarith only[D,Q,I,U,M,B,av,yn,ya,d,f,A,la,C,K,R,S]
    ·rcases h.ueM high with ⟨N,l⟩|N|⟨N,l,YD,YE⟩|⟨N,l,YD,YE⟩
     ·linarith only[D,Q,E,O,P,U,M,av,f,A,F,C,K,R,S,N]
     ·linarith only[D,Q,E,O,P,M,B,s,f,A,F,C,K,R,S,N]
     ·rcases ubS h.q.hp (by decide) (90) with n|n
      ·linarith only[D,Q,I,P,U,M,un,s,d,f,A,C,K,R,l,n]
      ·linarith only[D,Q,E,O,P,U,M,un,s,f,F,C,K,R,n]
     ·linarith only[D,Q,h.q.he.2,I,h.b0,P,U,M,un,s,d,A,C,K,R,YD]
   ·obtain ⟨o,j,R,_⟩:=uiO (extra) C (by decide)
    rcases h.ubv high with ⟨S,V⟩|⟨S,V,g,YB⟩|⟨S,V,g,YB⟩|⟨S,V,g,YB,YF⟩|⟨S,V,g,YB,YF⟩
    ·linarith only[D,E,O,P,M,av,f,A,W,lm,F,C,J,K,R,S]
    ·rcases ubS h.q.hp (by decide) (85) with N|N
     ·linarith only[D,P,M,un,s,yn,ya,f,A,W,F,C,J,K,R,V,N]
     ·linarith only[D,O,P,M,un,s,f,A,F,C,J,K,R,V,g,N]
    ·rcases h.vCases with N|⟨N,l,YD,YE,YI,YH⟩
     ·linarith only[D,O,P,M,un,s,yn,ya,A,lm,F,C,J,K,R,V,N]
     ·linarith only[h.q.he.2,O,W,g,N,l]
    ·rcases ubS h.q.hp (by decide) (85) with N|N
     ·linarith only[I,YC,d,f,A,lm,V,N]
     ·linarith only[D,E,O,P,M,un,s,f,A,lm,F,C,J,K,R,N]
    ·rcases ubS h.q.hp (by decide) (85) with N|N
     ·linarith only[I,YC,d,f,A,lm,V,N]
     ·linarith only[D,E,O,P,M,un,s,f,A,lm,F,C,J,K,R,N]
   ·obtain ⟨o,j⟩:=ued (extra) C (by decide)
    rcases se F C with ⟨S,V⟩|S
    ·simp only at V
     linarith only[D,Q,E,O,P,M,B,s,f,A,W,lm,F,C,j,V]
    ·linarith only[D,Q,E,O,P,M,B,s,f,A,W,lm,F,J,j,S]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,ubL,ubM] at y
   have y2:=restY (by omega)
   simp only[ubq,psiSpec] at y2
   linarith only[Q,E,P,U,M,B,un,av,f,A,W,lm,F,x,y,y2]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,ubL,ubM] at y
   have y2:=restY (by omega)
   simp only[ubq,psiSpec] at y2
   linarith only[Q,E,P,U,M,B,un,av,cm,f,A,W,lm,F,y,y2]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,ubL,ubM] at y
   have y2:=restY (by omega)
   simp only[ubq,psiSpec] at y2
   linarith only[Q,E,I,P,U,M,B,av,yn,ya,f,A,W,F,x,y,y2]
end ProximityPrize.SubmissionBinaryLower.ube.ubf
end
namespace ProximityPrize.SubmissionBinaryLower.uga.Frame
open Lean (RArray)
open FQ RationalRows ube.ubf
set_option maxRecDepth 25000
set_option maxHeartbeats 240000000
theorem LF6078 (z:Site74) (pay:∀ (d:Line53) (C:ℤ),udV .psi 256 d C → 0≤T0 256 z d+C*z.mix):F6078 z:=by
 have h:=pay ⟨30734064,500,-82582761,19110855,22180650,-41291366,-11622755,0,1524033,103071834,0,10244524,-11778351,1382149,1165409,0,132356⟩ (987604) ⟨by decide,by decide,by decide,cast76xt1053k3⟩
 dsimp only [F6078,holds,coords,R6078,qval,coord]
 norm_num [Line53.total,Line53.offset] at h
 linear_combination (2:ℚ)/1*h
end ProximityPrize.SubmissionBinaryLower.uga.Frame

section
set_option maxHeartbeats 95000000
set_option maxRecDepth 7600
namespace ProximityPrize.SubmissionBinaryLower.ube.ubf
theorem jet76e298k1:JRulesB72 .e .psi 256 ⟨32423468,25406394,-31503871,5035449,20465570,-25500879,-4074016,0,1695216,25595924,626789,4356860,-11283982,1415708,1091117,0,575820⟩ 54143 353095:=by
 constructor
 ·intro k r e w a H c b v i p T u z L xT yT yW yJ h lev hb0 hz cost mix jet _ _ _
  norm_num[ubJ] at lev
  subst H
  obtain ⟨re,un,um,o,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have A:=le_max_right (T-2) 0
  have B:=h.q.hv.1
  have C:=h.q.hc
  have D:=h.q.hL
  have F:=h.q.he.1
  have I:=h.q.hr
  have J:=h.cz
  have K:=h.bi
  have M:=h.limit
  have N:=h.q.hv.2
  have R:=h.pay.pos
  have V:=h.pay.pole.1
  have f:=h.q.hi
  have d:=h.q.he.2
  have YE:=h.so
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨l,n,S,kz,YI,az,ar⟩:=h.noG hz
  simp only[Zero,ubq,psiSpec] at mix
  change Zero45 _ _ _ _ _ at cost
  simp only[Zero,urn,eSpec] at jet
  rcases cost with ⟨E,G,YM,x⟩|⟨E,G⟩|⟨E,G⟩|⟨E,G⟩|⟨E,G⟩
  ·have W:0≤yJ:=by clear * - jet E h;have:=h.cz;omega
   rcases uqn (mix) E (by decide) with ⟨YD,Q,YH,YB⟩|⟨YD,Q,YH,YB,YJ⟩
   ·rcases h.vCases with s|⟨s,YG,YU,YT,YS,YR⟩
    ·rcases h.ucJ with ⟨O,m⟩|⟨O,m⟩|⟨O,m,g,j⟩|⟨O,m,g,j⟩|⟨O,m,g,j⟩|⟨O,m,g,j⟩|⟨O,m,g,j⟩
     ·rcases ubS h.modT (by decide) (0) with U|U
      ·linarith only[A,C,d,f,B,K,J,R,uk,n,S,G,x,YB,W,O,U]
      ·rcases step53 i (0) with P|P
       ·linarith only[A,C,B,h.q.hK,h.b0,K,J,R,un,n,S,E,G,x,YB,W,U]
       ·rcases ubS (show (a-a%2)%2=0 by omega) (by decide) (0) with YA|YA
        ·linarith only[A,C,B,I,K,YE,J,R,l,n,E,G,x,YB,W,U,P]
        ·linarith only[A,C,B,K,YE,J,R,un,l,n,E,G,x,YB,W,U,P]
     ·rcases step53 i (0) with U|U
      ·linarith only[A,C,h.q.hK,h.b0,K,J,R,re,o,S,E,G,x,YB,W,s,O]
      ·rcases ubS h.q.hp (by decide) (0) with P|P
       ·rcases step53 k (-1) with YA|YA
        ·rcases ubS (show (a-a%2)%2=0 by omega) (by decide) (0) with YK|YK
         ·linarith only[A,C,B,I,YE,J,R,V,uk,l,G,x,YD,YB,W,U,YA]
         ·linarith only[A,C,B,I,YE,J,R,V,uk,l,G,x,YD,YB,W,U,YA]
        ·linarith only[A,C,B,I,K,J,R,V,l,n,E,G,x,YB,W,U,YA]
       ·linarith only[A,C,N,K,YE,J,R,o,l,E,G,x,YB,W,O,U,P]
     ·linarith only[A,C,d,f,K,J,R,o,S,E,G,x,YB,W,s,O,m,g]
     ·linarith only[A,C,d,f,K,J,R,o,S,E,G,x,YB,W,s,O,m,g]
     ·linarith only[A,C,d,f,K,J,R,o,S,E,G,x,YB,W,s,O,m,g]
     ·linarith only[A,C,d,B,K,J,o,l,S,E,G,x,YB,W,O,m,g,j]
     ·linarith only[A,C,B,K,YE,J,o,l,S,E,G,x,YB,W,O,m,g,j]
    ·linarith only[A,C,f,K,J,R,V,un,l,n,kz,E,G,x,YB,W,s]
   ·rcases h.noGPay with s|⟨s,YG⟩|s
    ·linarith only[A,C,f,K,YE,R,V,un,ue,n,S,E,G,x,YB,YJ,W]
    ·linarith only[A,C,f,K,YE,R,un,ue,n,S,E,G,x,YB,YJ,W,s]
    ·linarith only[A,C,f,K,YE,R,V,un,ue,n,S,E,G,x,YB,YJ,W]
  ·have W:-512≤yJ:=by clear * - jet E h;have:=h.cz;omega
   rcases uhz (mix) E (by decide) with ⟨YD,Q⟩|⟨YD,Q,YH⟩
   ·rcases h.noGPay with s|⟨s,YG⟩|s
    ·linarith only[A,F,B,N,h.b0,YE,az,hz.hw,E,s]
    ·linarith only[A,C,D,B,I,K,J,h.pay.floor,av,l,n,S,hz.hw,E,G,Q,W,YG]
    ·rcases h.ucJ with ⟨O,m⟩|⟨O,m⟩|⟨O,m,g,j⟩|⟨O,m,g,j⟩|⟨O,m,g,j⟩|⟨O,m,g,j⟩|⟨O,m,g,j⟩
     ·linarith only[A,C,D,B,I,K,J,av,l,n,S,hz.hw,E,G,Q,W,s,m]
     ·linarith only[A,C,D,d,B,K,J,M,un,o,l,n,E,G,Q,W,s,m]
     ·rcases h.ucM with U|U|U|U|⟨U,YC⟩|U|U|U
      ·linarith only[A,O,U]
      ·linarith only[A,m,U]
      ·linarith only[A,C,D,F,B,I,K,J,o,S,E,G,Q,W,O,g,j,U]
      ·linarith only[A,C,D,F,B,I,K,J,M,o,l,S,E,G,Q,W,O,U]
      ·linarith only[A,C,D,B,N,I,K,J,M,o,n,S,E,G,Q,W,O,YC]
      ·linarith only[A,C,D,F,B,N,I,K,J,o,S,E,G,Q,W,O,g,U]
      ·linarith only[A,C,D,F,B,N,I,K,J,M,o,S,E,G,Q,W,O,U]
      ·linarith only[A,C,D,F,B,N,I,K,J,M,o,S,E,G,Q,W,O,U]
     ·rcases h.ucM with U|U|U|U|⟨U,YC⟩|U|U|U
      ·linarith only[A,O,U]
      ·linarith only[A,m,U]
      ·linarith only[A,C,D,f,B,I,K,J,un,o,n,S,E,G,Q,W,j,U]
      ·linarith only[A,C,D,F,K,J,M,un,o,l,n,S,hz.hw,E,G,Q,W,U]
      ·linarith only[A,C,D,F,B,I,K,J,M,o,l,S,E,G,Q,W,O,YC]
      ·linarith only[A,C,D,F,B,I,K,J,o,l,S,E,G,Q,W,O,j,U]
      ·linarith only[A,C,D,F,B,I,K,J,M,o,l,S,E,G,Q,W,O,U]
      ·linarith only[A,C,D,F,B,I,K,J,M,o,l,S,E,G,Q,W,O,U]
     ·linarith only[A,C,D,B,N,I,K,J,o,l,S,E,G,Q,W,O,g,j]
     ·rcases h.vCases with U|⟨U,YC,YQ,YP,YO,YN⟩
      ·rcases h.zero67 with P|P|P|⟨P,YF⟩|P|P|P
       ·linarith only[A,O,P]
       ·linarith only[A,m,P]
       ·rcases h.ucM with YA|YA|YA|YA|⟨YA,YL⟩|YA|YA|YA
        ·linarith only[A,O,YA]
        ·linarith only[A,m,YA]
        ·linarith only[A,C,D,F,B,I,K,J,o,S,E,G,Q,W,O,j,P,YA]
        ·linarith only[A,C,D,F,B,N,I,K,J,M,o,S,E,G,Q,W,O,YA]
        ·linarith only[A,C,D,B,N,I,K,J,M,o,l,S,E,G,Q,W,O,YL]
        ·linarith only[A,C,D,F,B,N,I,K,J,o,S,E,G,Q,W,O,j,YA]
        ·linarith only[A,C,D,F,B,N,I,K,J,M,o,S,E,G,Q,W,O,YA]
        ·linarith only[A,C,D,F,B,N,I,K,J,M,o,S,E,G,Q,W,O,YA]
       ·linarith only[A,C,D,I,K,J,M,o,l,S,E,G,Q,W,O,U,P,YF]
       ·linarith only[A,C,D,F,B,N,I,K,J,o,S,E,G,Q,W,O,j,P]
       ·linarith only[A,C,D,I,K,J,M,o,l,S,hz.hw,E,G,Q,W,O,U,P]
       ·linarith only[A,C,D,F,B,N,I,K,J,M,o,S,E,G,Q,W,O,P]
      ·rcases h.zero67 with P|P|P|⟨P,YF⟩|P|P|P
       ·linarith only[A,O,P]
       ·linarith only[A,m,P]
       ·linarith only[A,C,D,F,f,K,J,V,un,n,E,G,Q,W,j,U,YC,P]
       ·linarith only[A,C,D,F,f,K,J,V,un,n,E,G,Q,W,j,U,YC,YF]
       ·linarith only[A,C,D,F,f,K,J,V,un,n,E,G,Q,W,j,U,YC,P]
       ·linarith only[A,C,D,F,f,K,J,V,un,n,E,G,Q,W,j,U,YC,P]
       ·linarith only[A,C,D,F,f,K,J,V,un,n,E,G,Q,W,j,U,YC,P]
     ·rcases h.zero67 with U|U|U|⟨U,YC⟩|U|U|U
      ·linarith only[A,O,U]
      ·linarith only[A,m,U]
      ·rcases h.ucM with P|P|P|P|⟨P,YF⟩|P|P|P
       ·linarith only[A,O,P]
       ·linarith only[A,m,P]
       ·linarith only[A,C,D,F,B,I,K,J,o,S,E,G,Q,W,O,j,U,P]
       ·linarith only[A,C,D,F,K,J,M,un,o,l,n,S,hz.hw,E,G,Q,W,P]
       ·linarith only[A,C,D,F,B,I,K,J,M,o,l,S,E,G,Q,W,O,YF]
       ·linarith only[A,C,D,F,B,I,K,J,o,l,S,E,G,Q,W,O,j,P]
       ·linarith only[A,C,D,F,B,I,K,J,M,o,l,S,E,G,Q,W,O,P]
       ·linarith only[A,C,D,F,B,I,K,J,M,o,l,S,E,G,Q,W,O,P]
      ·rcases h.ucM with P|P|P|P|⟨P,YF⟩|P|P|P
       ·linarith only[A,O,P]
       ·linarith only[A,m,P]
       ·linarith only[A,C,D,I,K,J,re,o,n,S,E,G,Q,W,O,j,YC,P]
       ·linarith only[A,C,D,F,B,I,K,J,M,o,l,S,E,G,Q,W,O,P]
       ·linarith only[A,C,D,B,N,I,K,J,M,o,l,S,E,G,Q,W,O,YF]
       ·linarith only[A,C,D,F,B,N,I,K,J,o,S,E,G,Q,W,O,j,P]
       ·linarith only[A,C,D,F,B,N,I,K,J,M,o,S,E,G,Q,W,O,P]
       ·linarith only[A,C,D,F,B,N,I,K,J,M,o,S,E,G,Q,W,O,P]
      ·linarith only[A,C,D,F,B,N,I,K,J,o,S,E,G,Q,W,O,j,U]
      ·linarith only[A,C,D,F,B,N,I,K,J,M,o,S,E,G,Q,W,O,U]
      ·rcases h.ucM with P|P|P|P|⟨P,YF⟩|P|P|P
       ·linarith only[A,O,P]
       ·linarith only[A,m,P]
       ·linarith only[A,C,D,I,K,J,re,o,n,S,E,G,Q,W,O,j,U,P]
       ·linarith only[A,C,D,F,B,I,K,J,M,o,l,S,E,G,Q,W,O,P]
       ·linarith only[A,C,D,B,N,I,K,J,M,o,l,S,E,G,Q,W,O,YF]
       ·linarith only[A,C,D,F,B,N,I,K,J,o,S,E,G,Q,W,O,j,P]
       ·linarith only[A,C,D,F,B,N,I,K,J,M,o,S,E,G,Q,W,O,P]
       ·linarith only[A,C,D,F,B,N,I,K,J,M,o,S,E,G,Q,W,O,P]
   ·linarith only[A,C,D,B,N,K,h.pay.floor,um,rb,l,n,az,hz.hw,E,G,Q,YH,W]
  ·have W:-1024≤yJ:=by clear * - jet E h;have:=h.cz;omega
   obtain ⟨YD,Q⟩:=ugc (mix) E (by decide)
   rcases h.noGPay with s|⟨s,YG⟩|s
   ·linarith only[A,F,B,N,h.b0,YE,az,hz.hw,E,s]
   ·linarith only[A,C,D,B,I,K,J,h.pay.floor,av,l,n,S,hz.hw,E,G,Q,W,YG]
   ·rcases h.ucJ with ⟨O,m⟩|⟨O,m⟩|⟨O,m,g,j⟩|⟨O,m,g,j⟩|⟨O,m,g,j⟩|⟨O,m,g,j⟩|⟨O,m,g,j⟩
    ·linarith only[A,C,D,B,I,K,J,av,l,n,S,hz.hw,E,G,Q,W,s,m]
    ·linarith only[A,C,D,d,B,K,J,M,un,o,l,n,E,G,Q,W,s,m]
    ·linarith only[A,C,D,F,B,N,I,K,J,M,o,S,E,G,Q,W,O,j]
    ·linarith only[A,C,D,d,f,B,K,J,M,un,o,n,S,E,G,Q,W,j]
    ·linarith only[A,C,D,B,N,I,K,J,o,l,S,E,G,Q,W,O,g,j]
    ·linarith only[A,C,D,d,f,K,J,M,un,o,l,n,E,G,Q,W,s,j]
    ·linarith only[A,C,D,d,f,K,J,M,un,o,l,n,E,G,Q,W,s,j]
  ·have W:-1024≤yJ:=by clear * - jet E h;have:=h.cz;omega
   obtain ⟨YD,Q⟩:=ugT (mix) E (by decide)
   rcases h.noGPay with s|⟨s,YG⟩|s
   ·linarith only[A,F,B,N,h.b0,YE,az,hz.hw,E,s]
   ·linarith only[A,C,D,B,I,K,J,h.pay.floor,av,l,n,S,hz.hw,E,G,Q,W,YG]
   ·linarith only[A,C,D,B,I,K,J,o,av,l,S,az,hz.hw,E,G,Q,W,s]
  ·have W:-1024≤yJ:=by clear * - jet E h;have:=h.cz;omega
   rcases uqo (mix) E (by decide) with ⟨YD,Q,YH⟩|⟨YD,Q,YH⟩|⟨YD,Q⟩
   ·linarith only[A,C,D,f,K,J,R,o,uv,uk,l,kz,YI,E,G,YH,W]
   ·linarith only[A,C,D,f,K,R,o,uv,uk,l,kz,YI,E,G,Q,YH,W]
   ·linarith only[A,C,D,f,K,J,R,o,uv,uk,l,kz,YI,G,YD,Q,W]
 ·intro k r e w a H G c b v i p T u z L xT yT yW yJ h lev hb0 m s hw hf hp cost mix jet
  norm_num[ubJ] at lev
  subst H
  obtain ⟨re,un,um,o,l,j,uk,ur,ue,d,g,ay,f,rb⟩:=h.basics
  have A:=le_max_right (T-2) 0
  have C:=h.pay.pos
  have D:=h.pay.pole.1
  have E:=h.q.hL
  have I:=h.q.hi
  have K:=h.cz
  have M:=h.q.hv.1
  have N:=h.q.he.1
  have O:=h.bi
  have R:=h.so
  have x:=h.q.hv.2
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ef,gr,her,lf⟩:=h.outside m hw hf
  obtain ⟨cost,more⟩:=cost
  simp only[ubq,psiSpec] at mix
  have U:-1024≤yJ:=by norm_num[urn,eSpec] at jet;exact jet
  rcases cost with ⟨B,F⟩|⟨B,F⟩|⟨B,F,W⟩|⟨B,F,W⟩|⟨B,F⟩
  ·rcases ulh (ucN mix hp) B (by decide) with ⟨S,Q⟩|⟨S,Q,P⟩
   ·rcases hf with J|J
    ·linarith only[A,E,x,h.q.hK,O,K,h.pay.floor,o,l,j,uk,f,m,s,lf,F,Q,U,J]
    ·linarith only[A,E,N,I,M,O,R,K,C,D,j,d,g,f,m,B,F,Q,U,J]
   ·rcases hf with J|J
    ·linarith only[A,E,I,O,R,K,C,un,o,l,f,m,s,F,S,P,U,J]
    ·linarith only[A,E,N,I,M,O,R,K,C,D,j,d,g,f,m,B,F,P,U,J]
  ·obtain ⟨S,Q,P⟩:=uet (ucN mix hp) B (by decide)
   rcases hf with J|J
   ·linarith only[A,E,I,O,R,K,C,un,o,l,f,m,s,B,F,P,U,J]
   ·rcases h.far1 m more B with YB|YB
    ·rcases ubS h.q.hp (by decide) (140) with YA|YA
     ·linarith only[A,E,h.q.he.2,M,h.b0,R,K,C,D,j,d,g,f,m,B,F,P,U,J,YA]
     ·rcases h.bucket m with V|⟨V,n⟩|⟨V,n⟩|⟨V,n⟩
      ·linarith only[A,h.q.hc,E,N,I,O,R,K,C,o,j,s,B,F,P,U,J,YA,V]
      ·linarith only[A,E,N,I,M,O,R,K,C,D,j,d,g,B,F,P,U,J,V,n]
      ·linarith only[A,E,N,I,M,O,R,K,C,D,j,d,g,f,B,F,P,U,J,V]
      ·linarith only[A,E,N,I,M,O,R,K,C,D,j,d,g,B,F,P,U,J,V,n]
    ·linarith only[A,E,N,I,M,O,R,K,C,D,j,d,g,f,B,F,P,U,J,YB]
  ·rcases umh (ucN mix hp) B (by decide) with ⟨S,Q,P⟩|⟨S,Q⟩
   ·linarith only[A,I,O,R,K,C,un,o,l,f,s,gr,her,B,W,Q,P,U]
   ·linarith only[A,E,I,x,O,K,h.pay.floor,o,l,j,f,s,hw,gr,her,W,S,Q,U]
  ·obtain ⟨S,Q⟩:=uqh (ucN mix hp) B (by decide)
   linarith only[A,E,I,x,O,K,h.pay.floor,o,l,j,f,s,hw,gr,her,B,W,Q,U]
  ·obtain ⟨S,Q⟩:=uqi (ucN mix hp) B (by decide)
   linarith only[A,E,I,x,O,K,h.pay.floor,o,l,j,f,s,hw,gr,her,B,F,Q,U]
 ·intro k r e w a H G c b v i p T u z L xT yT yW yJ h lev f j hk hs hv hL hX cost mix jet logs
  norm_num[ubJ] at lev
  subst H
  obtain ⟨re,o,um,W,n,m,uk,d,ue,s,x,ay,g,rb⟩:=h.basics
  have A:=le_max_right (T-2) 0
  have B:=h.pay.pos
  have C:=h.pay.pole.1
  have E:=h.q.hi
  have J:=h.q.hc
  have K:=h.q.he.1
  have N:=h.so
  have O:=h.cz
  have P:=h.bi
  have V:=h.q.hv.1
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have rv:2*v≤r:=by have :=h.q.hv;have :=h.q.hr;by_cases t:v=1<;>[have :=hv t;skip]<;>omega
  obtain ⟨M,nu,lmu,xmu,nuq,rest,eqn⟩:=cost
  obtain ⟨R,nu2,lmu2,xmu2,nuq2,rest2,eqn2⟩:=mix
  obtain ⟨U67,nu,lmu,xmu,nuq,um67,ur67⟩:=uq7 nu lmu xmu nuq nu2 lmu2 xmu2 nuq2
  obtain ⟨D,nu3,lmu3,xmu3,nuq3,rest3,eqn3⟩:=jet
  rcases h.step f with I|I
  ·specialize eqn I
   simp only[Mode53.spec,ubL,ubM] at eqn
   specialize eqn2 I
   simp only[ubq,psiSpec] at eqn2
   specialize eqn3 I
   simp only[urn,eSpec] at eqn3
   obtain ⟨U75,nu,lmu,xmu,nuq,lo,ud⟩:=uq7 nu lmu xmu nuq nu3 lmu3 xmu3 nuq3
   rcases align75e1 eqn (lo.trans um67) eqn2 (lo.trans ur67) eqn3 ud (by decide) with ⟨⟨wx0,wx1⟩,⟨wx2,wx3⟩,Q⟩|⟨⟨wx0,wx1,wx2,wx3⟩,⟨wx4,wx5,wx6,wx7⟩,Q⟩|⟨⟨wx0,wx1,wx2,wx3⟩,⟨wx4,wx5,wx6,wx7⟩,Q⟩|⟨⟨wx0,wx1,wx2⟩,⟨wx3,wx4,wx5⟩,Q⟩
   ·rcases nu with F|F
    ·rcases ubS h.q.hp (by decide) (134) with S|S
     ·linarith only[A,J,E,V,P,N,O,B,C,m,s,x,f,hk,hL,wx0,wx1,wx3,Q,F,S]
     ·linarith only[A,J,K,E,P,N,O,B,W,m,j,hk,hL,I,wx0,wx1,wx3,Q,F,S]
    ·linarith only[A,J,E,P,N,O,B,o,W,n,f,j,hk,hL,wx0,wx1,wx3,Q,F]
   ·rcases nu with F|F
    ·linarith only[A,J,K,E,V,P,N,O,B,C,m,s,x,f,hk,wx0,wx1,wx3,wx7,Q,F]
    ·linarith only[A,J,E,P,N,O,B,o,W,n,f,j,hk,wx0,wx1,wx3,wx7,Q,F]
   ·rcases nu with F|F
    ·linarith only[A,J,K,E,V,P,N,O,B,C,m,s,x,f,hk,wx0,wx1,wx3,wx7,Q,F]
    ·linarith only[A,J,E,P,N,O,B,o,W,n,f,j,hk,wx0,wx1,wx3,wx7,Q,F]
   ·rcases nu with F|F
    ·linarith only[A,J,K,E,h.q.hr,P,N,O,B,C,m,d,hk,rv,lmu,I,wx2,wx5,Q,F]
    ·rcases uca nuq with S|⟨S,l⟩
     ·linarith only[A,J,E,P,N,O,B,o,W,n,j,hk,I,wx0,wx2,wx5,Q,F,S]
     ·linarith only[A,J,K,E,h.q.hr,P,N,O,B,C,d,hk,rv,I,wx0,wx2,wx5,Q]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,ubL,ubM] at y
   have y2:=rest2 (by omega)
   simp only[ubq,psiSpec] at y2
   have y71:-768+3*U67≤yT:=by linarith only[y,um67]
   have w71:-512+2*U67≤yW:=by linarith only[y2,ur67]
   have Q:=rest3 (by omega)
   norm_num[urn,eSpec] at Q
   rcases nu with U|U
   ·linarith only[A,K,E,V,P,N,O,B,C,m,s,x,g,hk,hL,lmu,I,y71,w71,Q,U]
   ·rcases uca nuq with F|⟨F,YA⟩
    ·linarith only[A,E,P,N,O,B,o,W,n,g,j,hk,lmu,I,y71,w71,Q,U,F]
    ·linarith only[A,K,E,P,N,O,B,C,W,d,g,hk,rv,I,y71,w71,Q,U,F]
 ·intro k r e w a H G c b v i p T u z L xT yT yW yJ h lev hb0 high cost restY mainY jr jm logs ex
  norm_num[ubJ] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have A:=le_max_right (T-2) 0
  have B:=high.eq
  have C:=h.q.hv.1
  have E:=h.q.hc
  have F:=h.q.hL
  have I:=h.pay.pos
  have K:=h.q.hv.2
  have M:=h.cz
  have N:=h.q.he.1
  have O:=h.q.he.2
  have P:=h.bi
  have R:=high.w2
  have U:=h.q.hi
  have x:=h.so
  have YH:=h.b0
  have YJ:=h.q.ha
  have YQ:=h.pay.pole.1
  have YT:=high.w5
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have hg:=high.hi
  have ie:=high.src
  have hw:r+1≤w:=high.hw
  obtain ⟨lm,la,lb⟩:=h.peak high
  obtain ⟨rest,hb2,hb3,one,se⟩:=cost
  rcases h.bucket hg with J|⟨J,YD⟩|⟨J,YD⟩|⟨J,YD⟩
  ·specialize one J
   simp only[Main,Mode53.spec,ubL,ubM] at one
   have extra:=mainY J
   simp only[Main,ubq,psiSpec] at extra
   specialize jm J
   simp only[Main,urn,eSpec] at jm
   rcases one with ⟨D,S,n,YL⟩|⟨D,S,n⟩|⟨D,S,n⟩|⟨D,S⟩|⟨D,S,n,YL⟩|⟨D,S,n⟩|⟨D,S,n,_⟩|⟨D,S⟩
   ·have o:-1024≤yJ:=by clear * - jm D;omega
    obtain ⟨d,j,s,YA⟩:=compatibleMain67x0 (extra) D (by decide)
    linarith only[A,C,K,YJ,YH,x,hg,hw,B,D]
   ·have o:0≤yJ:=by clear * - jm D;omega
    obtain ⟨d,j,s⟩:=compatibleMain67x1 (extra) D (by decide)
    linarith only[A,C,K,YJ,YH,x,hg,hw,B,D]
   ·have o:-512≤yJ:=by clear * - jm D;omega
    obtain ⟨d,j,s⟩:=uqj (extra) D (by decide)
    linarith only[A,E,C,YH,x,M,I,ut,av,yn,ya,hg,ie,hw,B,D,S,n,s,o]
   ·have o:-512≤yJ:=by clear * - jm D;omega
    obtain ⟨d,j⟩:=uqk (extra) D (by decide)
    rcases ubS h.q.hp (by decide) (115) with f|f
    ·rcases h.vCases with Q|⟨Q,m,YF,g,YM,YW⟩
     ·rcases step53 i (0) with V|V
      ·rcases step53 e (0) with W|W
       ·linarith only[A,C,YJ,YH,x,hg,B,D,f,V,W]
       ·rcases h.cash67 with l|⟨l,YO⟩
        ·rcases ubS h.q.hp (by decide) (114) with YC|YC
         ·linarith only[A,O,C,YJ,YH,hg,B,la,D,V,YC]
         ·linarith only[A,E,F,YH,P,x,M,I,ut,J,D,S,j,o,Q,W,l,YC]
        ·linarith only[A,E,F,C,YH,P,x,M,I,av,hg,B,la,D,S,j,o,W,l]
      ·linarith only[A,E,F,K,x,M,I,ut,av,yn,ya,hg,ie,B,la,D,S,j,o,V]
     ·linarith only[A,O,hg,B,D,f,m,g]
    ·rcases h.cash67 with Q|⟨Q,m⟩
     ·linarith only[A,E,F,N,U,P,x,M,I,ut,ie,J,D,S,j,o,f,Q]
     ·rcases h.uCases with V|⟨V,YV,Yn,Yd,Yx⟩
      ·linarith only[A,E,F,N,U,P,x,M,I,ie,J,D,S,j,o,f,Q,V]
      ·linarith only[A,E,F,N,U,C,P,x,M,I,uv,hg,B,D,S,j,o,Q,Yn]
   ·have o:-1024≤yJ:=by clear * - jm D;omega
    obtain ⟨d,j,s,YA⟩:=uql (extra) D (by decide)
    rcases ubS h.q.hp (by decide) (102) with f|f
    ·rcases step53 i (0) with Q|Q
     ·linarith only[A,E,C,YH,M,I,YQ,av,yn,ya,hg,B,la,D,S,YL,YA,o,f,Q]
     ·rcases h.cash67 with V|⟨V,YV⟩
      ·rcases ubS h.q.hp (by decide) (101) with W|W
       ·linarith only[A,O,C,K,YJ,YH,x,hg,B,D,W]
       ·linarith only[A,E,C,P,x,M,I,ut,ie,J,D,S,YL,YA,o,Q,V,W]
      ·rcases h.uCases with W|⟨W,YE,YK,YG,YP⟩
       ·linarith only[A,E,K,x,M,I,yn,ya,hg,ie,B,la,D,S,YL,YA,o,Q,V,W]
       ·linarith only[A,O,C,K,YH,x,hg,B,D,f,YK]
    ·linarith only[A,E,N,U,P,x,M,I,ut,av,ie,B,J,D,S,YL,YA,o,f]
   ·have o:0≤yJ:=by clear * - jm D;omega
    obtain ⟨d,j,s⟩:=uqm (extra) D (by decide)
    rcases ubS h.q.hp (by decide) (89) with f|f
    ·rcases step53 i (0) with Q|Q
     ·linarith only[A,O,C,YJ,YH,hg,B,la,D,f,Q]
     ·rcases ubS h.q.hp (by decide) (88) with V|V
      ·linarith only[A,O,C,K,YJ,YH,x,hg,B,D,V]
      ·rcases step53 b (0) with W|W
       ·rcases h.cash67 with l|⟨l,YO⟩
        ·rcases step53 k (165) with YC|YC
         ·linarith only[A,C,K,YH,x,ie,D,V,YC]
         ·linarith only[A,E,F,K,M,I,ut,ie,J,n,d,s,o,Q,V,W,l,YC]
        ·linarith only[A,E,F,C,x,M,I,av,ie,B,J,D,n,s,o,Q,V,W,l]
       ·linarith only[A,E,F,C,M,I,ut,av,hg,ie,B,la,D,n,s,o,Q,V,W]
    ·rcases h.vCases with Q|⟨Q,m,YF,g,YM,YW⟩
     ·rcases h.cash67 with V|⟨V,YV⟩
      ·rcases ubS h.q.hp (by decide) (90) with W|W
       ·rcases h.ueM high with ⟨l,YO⟩|l|⟨l,YO,YU,Ym⟩|⟨l,YO,YU,Ym⟩
        ·linarith only[A,V,l]
        ·linarith only[A,E,F,N,U,P,M,I,ut,B,J,D,n,s,o,f,Q,V,l]
        ·rcases ubS (show (a-a%2)%2=0 by omega) (by decide) (0) with YC|YC
         ·linarith only[A,ay,YO,YC]
         ·rcases step53 i (0) with YN|YN
          ·linarith only[A,E,F,YH,P,x,M,I,ut,ya,hg,B,D,n,s,o,Q,V,W,YC]
          ·linarith only[A,E,F,C,P,x,M,I,ut,ie,J,D,n,s,o,f,V,YN]
        ·linarith only[A,O,C,YH,x,hg,B,D,W,YU]
       ·linarith only[A,E,F,N,U,P,x,M,I,ut,J,D,n,s,o,Q,V,W]
      ·rcases h.uCases with W|⟨W,YE,YK,YG,YP⟩
       ·rcases ubS h.modT (by decide) (0) with l|l
        ·linarith only[A,V,W,l]
        ·linarith only[A,E,F,N,U,P,x,M,I,J,D,n,s,o,f,Q,W,l]
       ·linarith only[A,E,F,N,U,P,x,M,I,um,hg,B,D,n,s,o,Q,V,YK]
     ·linarith only[A,E,F,U,P,M,I,YQ,ie,B,J,D,n,s,o,f,Q,m,YW]
   ·have o:-512≤yJ:=by clear * - jm D;omega
    obtain ⟨d,j,s,_⟩:=uiO (extra) D (by decide)
    rcases h.vCases with f|⟨f,YI,Ys,Yo,Yj,Yf⟩
    ·rcases h.ubv high with ⟨Q,m⟩|⟨Q,m,YF,g⟩|⟨Q,m,YF,g⟩|⟨Q,m,YF,g,YM⟩|⟨Q,m,YF,g,YM⟩
     ·linarith only[A,E,C,K,P,M,h.pay.floor,av,ie,B,R,lm,J,D,S,n,s,o,m]
     ·rcases ubS h.q.hp (by decide) (85) with V|V
      ·rcases step53 i (0) with W|W
       ·linarith only[A,E,C,P,M,ut,yn,ya,hg,B,D,S,n,s,o,Q,YF,g,V,W]
       ·rcases ubS h.q.hp (by decide) (84) with l|l
        ·linarith only[A,O,C,K,YJ,hg,lm,l]
        ·rcases step53 p (798) with YC|YC
         ·linarith only[A,O,C,K,B,J,D,m,g,V,YC]
         ·linarith only[A,E,K,P,M,ut,ie,B,J,D,S,n,s,o,Q,m,W,l,YC]
      ·linarith only[A,E,N,U,P,M,ut,B,J,D,S,n,s,o,f,Q,m,g,V]
     ·rcases ubS h.q.hp (by decide) (85) with V|V
      ·rcases ubS h.q.hp (by decide) (84) with W|W
       ·linarith only[A,O,K,YJ,hg,lm,m,W]
       ·rcases ubS (show (a-a%2)%2=0 by omega) (by decide) (0) with l|l
        ·rcases step53 i (0) with YC|YC
         ·rcases step53 e (0) with YN|YN
          ·linarith only[A,U,hg,R,lm,m,YF,V,YN]
          ·linarith only[A,E,P,M,ut,B,lm,J,D,S,n,s,o,f,Q,g,W,YC,YN]
         ·linarith only[A,O,f,m,YC]
        ·linarith only[A,O,ya,hg,lm,f,m,V,l]
      ·linarith only[A,E,U,P,M,ut,B,YT,J,D,S,n,s,o,f,Q,m,g,V]
     ·linarith only[A,E,N,C,P,M,ut,ie,B,lm,J,D,S,n,s,o,Q,m,g]
     ·linarith only[A,E,N,C,P,M,ut,ie,B,lm,J,D,S,n,s,o,Q,m,g]
    ·rcases h.ubv high with ⟨Q,m⟩|⟨Q,m,YF,g⟩|⟨Q,m,YF,g⟩|⟨Q,m,YF,g,YM⟩|⟨Q,m,YF,g,YM⟩
     ·linarith only[A,Yj,Q]
     ·linarith only[A,E,K,P,M,YQ,ie,B,R,J,D,S,n,s,o,f,YI,Yf,g]
     ·linarith only[A,O,U,R,f,YI,YF]
     ·linarith only[A,ie,R,f,YI,m]
     ·linarith only[A,ie,R,f,YI,m]
   ·have o:-1024≤yJ:=by clear * - jm D;omega
    obtain ⟨d,j⟩:=ued (extra) D (by decide)
    rcases se J D with ⟨f,YI⟩|f
    ·simp only at YI
     rcases h.ubv high with ⟨Q,m⟩|⟨Q,m,YF,g⟩|⟨Q,m,YF,g⟩|⟨Q,m,YF,g,YM⟩|⟨Q,m,YF,g,YM⟩
     ·linarith only[A,E,F,C,K,P,M,h.pay.floor,av,ie,B,R,lm,J,D,j,YI,o,m]
     ·linarith only[A,E,F,O,C,K,P,M,ut,B,R,J,D,j,YI,o,Q,m,g]
     ·linarith only[A,E,F,O,K,P,M,ut,B,R,YT,lm,J,D,j,YI,o,Q,g]
     ·linarith only[A,E,F,N,C,P,M,ut,ie,B,lm,J,D,j,YI,o,Q,m,g]
     ·linarith only[A,E,F,N,C,P,M,ut,ie,B,lm,J,D,j,YI,o,Q,m,g]
    ·rcases h.cash67 with Q|⟨Q,m⟩
     ·rcases ubS h.q.hp (by decide) (85) with V|V
      ·rcases h.ubv high with ⟨W,YE⟩|⟨W,YE,YK,YG⟩|⟨W,YE,YK,YG⟩|⟨W,YE,YK,YG,YP⟩|⟨W,YE,YK,YG,YP⟩
       ·linarith only[A,Q,W]
       ·linarith only[A,E,F,O,C,K,P,M,ut,B,R,J,S,j,f,o,Q,YE,YG]
       ·linarith only[A,E,F,O,P,M,ut,B,R,lm,J,S,j,f,o,Q,V,YE,YG]
       ·linarith only[A,C,K,hg,ie,B,lm,V,YE]
       ·linarith only[A,C,K,hg,ie,B,lm,V,YE]
      ·rcases h.ubv high with ⟨W,YE⟩|⟨W,YE,YK,YG⟩|⟨W,YE,YK,YG⟩|⟨W,YE,YK,YG,YP⟩|⟨W,YE,YK,YG,YP⟩
       ·linarith only[A,Q,W]
       ·linarith only[A,E,F,U,P,M,ut,ie,B,J,S,j,f,o,Q,V,YE,YK,YG]
       ·linarith only[A,E,F,O,K,P,M,ut,B,R,YT,J,S,j,f,o,Q,V,YG]
       ·linarith only[A,E,F,N,U,P,M,ut,ie,B,lm,J,S,j,f,o,Q,V,YG]
       ·linarith only[A,E,F,N,U,P,M,ut,ie,B,lm,J,S,j,f,o,Q,V,YG]
     ·linarith only[A,E,F,N,U,P,M,av,ie,B,R,lm,J,S,j,f,o,Q,m]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,ubL,ubM] at y
   have y2:=restY (by omega)
   simp only[ubq,psiSpec] at y2
   have o:=jr (by omega)
   norm_num[urn,eSpec] at o
   rcases hb2 J with YB|⟨YB,YS⟩|YB
   ·linarith only[A,F,N,U,P,x,M,I,un,ut,av,yn,ya,B,J,YD,y,y2,o,YB]
   ·linarith only[A,N,U,P,x,M,I,un,ut,av,yn,ya,B,J,YD,y,y2,o,YB,YS]
   ·rcases h.ubv high with ⟨d,j⟩|⟨d,j,s,YA⟩|⟨d,j,s,YA⟩|⟨d,j,s,YA,YR⟩|⟨d,j,s,YA,YR⟩
    ·linarith only[A,F,C,K,P,M,h.pay.floor,av,ie,B,R,lm,J,YD,y,y2,o,YB,j]
    ·rcases step53 p (373) with f|f
     ·linarith only[A,F,O,C,K,P,M,ut,B,J,YD,y,y2,o,YB,d,j,YA,f]
     ·linarith only[A,F,C,P,M,ut,B,R,lm,J,YD,y,y2,o,YB,d,j,YA,f]
    ·rcases h.vCases with f|⟨f,YI,Ys,Yo,Yj,Yf⟩
     ·linarith only[A,F,O,P,M,ut,yn,ya,B,lm,J,YD,y,y2,o,YB,d,j,YA,f]
     ·linarith only[A,O,U,R,s,f,YI]
    ·linarith only[A,F,N,C,P,M,ut,ie,B,lm,J,YD,y,y2,o,YB,d,j,YA]
    ·linarith only[A,F,N,C,P,M,ut,ie,B,lm,J,YD,y,y2,o,YB,d,j,YA]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,ubL,ubM] at y
   have y2:=restY (by omega)
   simp only[ubq,psiSpec] at y2
   have o:=jr (by omega)
   norm_num[urn,eSpec] at o
   rcases hb3 J with YB|⟨YB,YS,Yg⟩|YB
   ·linarith only[A,F,N,U,P,x,M,I,un,ut,av,yn,ya,cm,B,J,y,y2,o,YB]
   ·linarith only[A,N,U,C,P,M,I,ut,av,yn,ya,cm,R,lm,J,y,y2,o,YB,YS]
   ·rcases h.ubv high with ⟨d,j⟩|⟨d,j,s,YA⟩|⟨d,j,s,YA⟩|⟨d,j,s,YA,YR⟩|⟨d,j,s,YA,YR⟩
    ·linarith only[A,F,C,K,P,M,h.pay.floor,av,cm,ie,B,R,lm,J,y,y2,o,YB,j]
    ·linarith only[A,F,O,C,K,P,M,ut,cm,B,R,J,y,y2,o,YB,d,j,YA]
    ·linarith only[A,F,O,K,P,M,ut,cm,B,R,YT,lm,J,y,y2,o,YB,d,YA]
    ·linarith only[A,F,N,C,P,M,ut,cm,ie,B,lm,J,y,y2,o,YB,d,j,YA]
    ·linarith only[A,F,N,C,P,M,ut,cm,ie,B,lm,J,y,y2,o,YB,d,j,YA]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,ubL,ubM] at y
   have y2:=restY (by omega)
   simp only[ubq,psiSpec] at y2
   have o:=jr (by omega)
   norm_num[urn,eSpec] at o
   linarith only[A,F,N,U,C,P,x,M,I,ut,av,yn,ya,B,R,J,YD,y,y2,o]
end ProximityPrize.SubmissionBinaryLower.ube.ubf
end
namespace ProximityPrize.SubmissionBinaryLower.uga.Frame
open Lean (RArray)
open FQ RationalRows ube.ubf
set_option maxRecDepth 25000
set_option maxHeartbeats 240000000
theorem LF6089 (z:Site74) (J:ℚ) (b:J+1024≤2*(2*(z.x18-z.x19)+(z.x15-2*z.x19))) (pay:∀ (d:Line53) (C E:ℤ),ule .e .psi 256 d C E → 0≤d.total 256 z.db (2*z.dt+z.du) (z.back+z.boost) z.dt z.x14 ((z.x18-z.x19)/2) z.x10 (z.x17+z.x15-z.x19) (z.x15-2*z.x19) (z.x4+z.x5) z.x5 z.x6 (z.x8-z.x27) z.joint z.cr z.xr z.sr+C*z.mix+E*J):F6089 z:=by
 have h:=pay ⟨32423468,25406394,-31503871,5035449,20465570,-25500879,-4074016,0,1695216,25595924,626789,4356860,-11283982,1415708,1091117,0,575820⟩ (54143) (353095) ⟨by decide,by decide,by decide,jet76e298k1⟩
 dsimp only [F6089,holds,coords,R6089,qval,coord]
 norm_num [Line53.total,Line53.offset] at h
 linear_combination (4:ℚ)/2*h + (1412380:ℚ)/2*b
end ProximityPrize.SubmissionBinaryLower.uga.Frame

section
set_option maxHeartbeats 95000000
set_option maxRecDepth 7600
namespace ProximityPrize.SubmissionBinaryLower.ube.ubf
theorem jet76d354k2:JRulesB72 .d .psi 512 ⟨90092675,90092675,-95070155,22822569,54370529,-77192957,-13677972,0,4000000010,161742371,1409826,20346248,-32234047,4000000002,3091147,0,885054⟩ 1982430 4752:=by
 constructor
 ·intro k r e w a H c b v i p T u z L xT yT yW yJ h lev hb0 hz cost mix jet _ _ _
  norm_num[ubJ] at lev
  subst H
  obtain ⟨re,un,um,n,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have A:=le_max_right (T-2) 0
  have C:=h.q.hc
  have D:=h.q.hv.1
  have E:=h.q.hL
  have G:=h.q.hi
  have I:=h.cz
  have J:=h.q.he.2
  have K:=h.q.he.1
  have M:=h.limit
  have O:=h.pay.pos
  have U:=h.q.hr
  have m:=h.pay.pole.1
  have g:=h.q.hv.2
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ez,V,R,kz,YD,az,ar⟩:=h.noG hz
  simp only[Zero,ubq,psiSpec] at mix
  change Zero45 _ _ _ _ _ at cost
  simp only[Zero,urn,dSpec] at jet
  rcases cost with ⟨B,F,YJ,o⟩|⟨B,F⟩|⟨B,F⟩|⟨B,F⟩|⟨B,F⟩
  ·have W:0≤yJ:=by clear * - jet B h;have:=h.cz;omega
   rcases uqn (mix) B (by decide) with ⟨l,P,YC,YB⟩|⟨l,P,YC,YB,YI⟩
   ·rcases h.vCases with S|⟨S,YE,YO,YN,YM,YL⟩
    ·rcases ubS h.q.hp (by decide) (0) with N|N
     ·rcases ubS (show (a-a%2)%2=0 by omega) (by decide) (0) with Q|Q
      ·rcases h.ucJ with ⟨s,d⟩|⟨s,d⟩|⟨s,d,YA,YF⟩|⟨s,d,YA,YF⟩|⟨s,d,YA,YF⟩|⟨s,d,YA,YF⟩|⟨s,d,YA,YF⟩
       ·linarith only[A,C,G,D,h.b0,h.so,I,O,re,V,R,B,F,o,YB,W,s]
       ·linarith only[A,C,G,I,O,re,n,R,YD,B,F,o,YB,W,S,s]
       ·linarith only[A,J,B,N,d,YA]
       ·linarith only[A,J,B,N,d,YA]
       ·linarith only[A,J,B,N,d,YA]
       ·linarith only[A,J,B,N,d,YA]
       ·linarith only[A,J,B,N,d,YA]
      ·rcases step53 e (0) with s|s
       ·linarith only[A,C,I,O,m,ya,V,ar,hz.hw,B,F,o,YB,W,S,N,Q,s]
       ·linarith only[A,C,G,D,I,O,m,re,V,R,B,F,o,YB,W,s]
     ·rcases ubS (show (a-a%2)%2=0 by omega) (by decide) (1) with Q|Q
      ·linarith only[A,C,G,h.b0,h.so,I,O,n,uk,ay,az,B,F,o,YB,W,S,N,Q]
      ·linarith only[A,C,J,G,h.b0,h.so,I,O,um,n,R,F,o,YB,W,S,N]
    ·rcases ubS (show (a-a%2)%2=0 by omega) (by decide) (0) with N|N
     ·linarith only[A,C,G,I,O,m,un,ez,V,kz,B,F,o,YB,W,S]
     ·linarith only[A,ya,YE,N]
   ·linarith only[A,C,G,O,m,un,ue,V,R,YD,B,F,o,YB,YI,W]
  ·have W:-1024≤yJ:=by clear * - jet B h;have:=h.cz;omega
   rcases uhz (mix) B (by decide) with ⟨l,P⟩|⟨l,P,YC⟩
   ·rcases h.noGPay with S|⟨S,YE⟩|S
    ·linarith only[A,K,D,g,h.b0,h.so,az,hz.hw,B,S]
    ·linarith only[A,C,E,K,D,g,U,I,h.pay.floor,av,V,R,B,F,P,W,YE]
    ·rcases h.ucJ with ⟨N,j⟩|⟨N,j⟩|⟨N,j,x,f⟩|⟨N,j,x,f⟩|⟨N,j,x,f⟩|⟨N,j,x,f⟩|⟨N,j,x,f⟩
     ·linarith only[A,C,E,D,U,I,av,ez,V,R,hz.hw,B,F,P,W,S,j]
     ·linarith only[A,C,E,J,G,I,M,un,n,ez,V,B,F,P,W,S,j]
     ·linarith only[A,C,E,K,G,D,U,I,M,n,R,B,F,P,W,N,f]
     ·linarith only[A,C,E,J,G,D,I,M,un,n,V,R,B,F,P,W,f]
     ·linarith only[A,C,E,D,I,un,n,ue,yn,ya,V,R,B,F,P,W,x,f]
     ·rcases h.zero67 with Q|Q|Q|⟨Q,YG⟩|Q|Q|Q
      ·linarith only[A,N,Q]
      ·linarith only[A,j,Q]
      ·linarith only[A,C,E,K,G,D,U,I,M,n,R,B,F,P,W,N,Q]
      ·linarith only[A,C,E,D,U,I,M,re,un,n,ue,R,B,F,P,W,YG]
      ·linarith only[A,C,E,K,G,D,U,I,n,R,B,F,P,W,N,f,Q]
      ·linarith only[A,C,E,D,U,I,M,re,un,n,ue,R,B,F,P,W,Q]
      ·linarith only[A,C,E,K,G,D,I,M,un,n,V,R,B,F,P,W,Q]
     ·rcases h.zero67 with Q|Q|Q|⟨Q,YG⟩|Q|Q|Q
      ·linarith only[A,N,Q]
      ·linarith only[A,j,Q]
      ·linarith only[A,C,E,K,G,D,I,M,un,n,V,R,B,F,P,W,Q]
      ·linarith only[A,C,E,D,U,I,M,re,un,n,ue,R,B,F,P,W,YG]
      ·linarith only[A,C,E,K,G,D,U,I,n,R,B,F,P,W,N,f,Q]
      ·linarith only[A,C,E,D,U,I,M,re,un,n,ue,R,B,F,P,W,Q]
      ·linarith only[A,C,E,K,G,D,I,M,un,n,V,R,B,F,P,W,Q]
   ·linarith only[A,C,E,K,D,g,um,n,rb,V,R,B,F,P,YC,W]
  ·have W:-1024≤yJ:=by clear * - jet B h;have:=h.cz;omega
   obtain ⟨l,P⟩:=ugc (mix) B (by decide)
   rcases h.noGPay with S|⟨S,YE⟩|S
   ·linarith only[A,K,D,g,h.b0,h.so,az,hz.hw,B,S]
   ·linarith only[A,C,E,K,D,g,U,I,h.pay.floor,av,V,R,B,F,P,W,YE]
   ·rcases h.ucJ with ⟨N,j⟩|⟨N,j⟩|⟨N,j,x,f⟩|⟨N,j,x,f⟩|⟨N,j,x,f⟩|⟨N,j,x,f⟩|⟨N,j,x,f⟩
    ·linarith only[A,C,E,D,U,I,av,ez,V,R,hz.hw,B,F,P,W,S,j]
    ·linarith only[A,C,E,J,G,I,M,un,n,ez,V,B,F,P,W,S,j]
    ·linarith only[A,C,E,K,G,D,U,I,M,n,R,B,F,P,W,N,f]
    ·linarith only[A,C,E,J,G,D,I,M,un,n,V,R,B,F,P,W,f]
    ·linarith only[A,C,E,D,I,un,n,ue,yn,ya,V,R,B,F,P,W,x,f]
    ·linarith only[A,C,E,J,G,I,M,un,n,ez,V,B,F,P,W,S,f]
    ·linarith only[A,C,E,J,G,I,M,un,n,ez,V,R,B,F,P,W,f]
  ·have W:-1024≤yJ:=by clear * - jet B h;have:=h.cz;omega
   obtain ⟨l,P⟩:=ugT (mix) B (by decide)
   linarith only[A,C,E,K,D,g,I,um,n,rb,V,R,B,F,P,W]
  ·have W:-1024≤yJ:=by clear * - jet B h;have:=h.cz;omega
   rcases uqo (mix) B (by decide) with ⟨l,P,YC⟩|⟨l,P,YC⟩|⟨l,P⟩
   ·rcases ubS h.q.hp (by decide) (63) with S|S
    ·linarith only[A,D,ez,YD,B,S]
    ·rcases h.vCases with N|⟨N,j,x,f,YK,YH⟩
     ·linarith only[A,C,E,J,G,h.b0,h.so,I,O,n,uk,F,l,YC,W,S,N]
     ·linarith only[A,C,E,G,I,O,m,ez,kz,B,F,YC,W,S,N,YH]
   ·linarith only[A,C,E,J,G,O,n,uk,ez,kz,YD,B,F,P,YC,W]
   ·linarith only[A,C,E,J,G,I,O,n,uk,ez,kz,YD,F,l,P,W]
 ·intro k r e w a H G c b v i p T u z L xT yT yW yJ h lev hb0 R j hw hf hp cost mix jet
  norm_num[ubJ] at lev
  subst H
  obtain ⟨re,l,g,n,uv,f,uk,ur,ue,x,d,ay,U,rb⟩:=h.basics
  have A:=le_max_right (T-2) 0
  have B:=h.pay.pole.1
  have D:=h.pay.pos
  have E:=h.q.hi
  have I:=h.q.hL
  have J:=h.q.he.1
  have N:=h.cz
  have V:=h.so
  have W:=h.b0
  have m:=h.q.hv.1
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ef,gr,her,lf⟩:=h.outside R hw hf
  obtain ⟨cost,more⟩:=cost
  simp only[ubq,psiSpec] at mix
  have S:-1024≤yJ:=by norm_num[urn,dSpec] at jet;exact jet
  rcases cost with ⟨C,F⟩|⟨C,F⟩|⟨C,F,Q⟩|⟨C,F,Q⟩|⟨C,F⟩
  ·rcases ulh (ucN mix hp) C (by decide) with ⟨P,M⟩|⟨P,M,O⟩
   ·rcases hf with K|K
    ·linarith only[A,I,h.q.he.2,E,N,D,B,h.pay.floor,l,f,uk,U,R,j,F,M,S,K]
    ·linarith only[A,I,J,E,m,W,V,N,D,B,f,x,d,U,R,C,F,M,S,K]
   ·rcases hf with K|K
    ·linarith only[A,I,J,E,W,V,N,D,g,n,U,R,j,F,P,O,S,K]
    ·linarith only[A,I,J,E,m,W,V,N,D,B,f,x,d,U,R,C,F,O,S,K]
  ·obtain ⟨P,M,O⟩:=uet (ucN mix hp) C (by decide)
   rcases hf with K|K
   ·linarith only[A,I,J,E,W,V,N,D,g,n,U,R,j,C,F,O,S,K]
   ·rcases h.far1 R more C with s|s
    ·rcases ubS h.q.hp (by decide) (281) with o|o
     ·linarith only[A,I,m,W,V,N,D,B,f,x,d,U,R,j,C,F,O,S,K,o]
     ·linarith only[A,I,J,E,W,V,N,D,n,f,U,R,j,C,F,O,S,K,o]
    ·linarith only[A,I,J,E,m,W,V,N,D,B,f,x,d,U,C,F,O,S,K,s]
  ·rcases umh (ucN mix hp) C (by decide) with ⟨P,M,O⟩|⟨P,M⟩
   ·rcases hf with K|K
    ·linarith only[A,J,E,W,V,N,D,g,n,U,R,j,C,Q,M,O,S,K]
    ·linarith only[A,J,E,W,V,N,D,B,l,f,U,R,gr,Q,P,M,O,S,K]
   ·linarith only[A,I,E,N,B,h.pay.floor,n,f,U,R,j,hw,gr,her,Q,P,M,S]
  ·obtain ⟨P,M⟩:=uqh (ucN mix hp) C (by decide)
   linarith only[A,I,E,N,B,h.pay.floor,n,f,U,R,j,hw,gr,her,C,Q,M,S]
  ·obtain ⟨P,M⟩:=uqi (ucN mix hp) C (by decide)
   linarith only[A,I,E,N,B,h.pay.floor,n,f,U,R,j,hw,gr,her,C,F,M,S]
 ·intro k r e w a H G c b v i p T u z L xT yT yW yJ h lev U f hk hs hv hL hX cost mix jet logs
  norm_num[ubJ] at lev
  subst H
  obtain ⟨re,d,x,o,l,j,uk,s,ue,m,n,ay,g,rb⟩:=h.basics
  have A:=le_max_right (T-2) 0
  have B:=h.pay.pos
  have C:=h.pay.pole.1
  have E:=h.q.he.1
  have F:=h.q.hi
  have J:=h.q.hc
  have N:=h.cz
  have P:=h.q.hv.1
  have Q:=h.so
  have S:=h.b0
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
   simp only[urn,dSpec] at eqn3
   obtain ⟨U75,nu,lmu,xmu,nuq,lo,ud⟩:=uq7 nu lmu xmu nuq nu3 lmu3 xmu3 nuq3
   rcases align75d1 eqn (lo.trans um67) eqn2 (lo.trans ur67) eqn3 ud (by decide) with ⟨⟨wx0,wx1⟩,⟨wx2,wx3⟩,O⟩|⟨⟨wx0,wx1,wx2,wx3⟩,⟨wx4,wx5,wx6,wx7⟩,O⟩|⟨⟨wx0,wx1,wx2,wx3⟩,⟨wx4,wx5,wx6,wx7⟩,O⟩|⟨⟨wx0,wx1,wx2⟩,⟨wx3,wx4,wx5⟩,O⟩
   ·rcases nu with I|I
    ·linarith only[A,J,E,F,P,S,Q,N,B,C,j,m,n,U,hs,hL,wx0,wx1,wx3,O,I]
    ·linarith only[A,J,E,F,S,Q,N,B,x,o,U,f,hs,hL,wx0,wx1,wx3,O,I]
   ·rcases nu with I|I
    ·linarith only[A,J,E,F,P,S,Q,N,B,C,j,m,n,U,hs,wx0,wx1,wx3,wx7,O,I]
    ·linarith only[A,J,E,F,S,Q,N,B,x,o,U,f,hs,wx0,wx1,wx3,wx7,O,I]
   ·rcases nu with I|I
    ·linarith only[A,J,E,F,P,S,Q,N,B,C,j,m,n,U,hs,wx0,wx1,wx3,wx7,O,I]
    ·rcases step53 k (85) with V|V
     ·linarith only[A,J,P,S,Q,N,B,x,o,U,f,hk,wx0,wx1,wx3,wx7,O,I,V]
     ·linarith only[A,J,F,N,B,o,l,U,f,hk,hs,wx0,wx1,wx3,wx7,O,I,V]
   ·rcases nu with I|I
    ·linarith only[A,J,E,F,h.q.hs,S,Q,N,B,C,j,s,hs,rv,lmu,K,wx2,wx5,O,I]
    ·linarith only[A,J,E,F,S,Q,N,B,C,d,s,f,hs,K,wx0,wx2,wx5,O]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,ubL,ubM] at y
   have y2:=rest2 (by omega)
   simp only[ubq,psiSpec] at y2
   have y71:-1536+3*U67≤yT:=by linarith only[y,um67]
   have w71:-1024+2*U67≤yW:=by linarith only[y2,ur67]
   have O:=rest3 (by omega)
   norm_num[urn,dSpec] at O
   rcases nu with W|W
   ·linarith only[A,E,F,P,S,Q,N,B,C,j,m,n,g,hs,hL,lmu,K,y71,w71,O,W]
   ·linarith only[A,E,F,S,Q,N,B,C,d,s,g,f,hs,lmu,K,y71,w71,O,W]
 ·intro k r e w a H G c b v i p T u z L xT yT yW yJ h lev hb0 high cost restY mainY jr jm logs ex
  norm_num[ubJ] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have A:=le_max_right (T-2) 0
  have B:=high.eq
  have D:=h.q.hc
  have E:=h.q.he.1
  have I:=h.q.hv.1
  have K:=h.pay.pos
  have M:=h.q.hL
  have N:=h.cz
  have P:=h.q.hi
  have Q:=high.w2
  have W:=h.pay.pole.1
  have o:=h.b0
  have x:=h.so
  have YC:=h.q.hv.2
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have hg:=high.hi
  have d:=high.src
  have hw:r+1≤w:=high.hw
  obtain ⟨lm,la,lb⟩:=h.peak high
  obtain ⟨rest,hb2,hb3,one,se⟩:=cost
  rcases h.bucket hg with F|⟨F,YD⟩|⟨F,YD⟩|⟨F,YD⟩
  ·specialize one F
   simp only[Main,Mode53.spec,ubL,ubM] at one
   have extra:=mainY F
   simp only[Main,ubq,psiSpec] at extra
   specialize jm F
   simp only[Main,urn,dSpec] at jm
   rcases one with ⟨C,O,U,YE⟩|⟨C,O,U⟩|⟨C,O,U⟩|⟨C,O⟩|⟨C,O,U,YE⟩|⟨C,O,U⟩|⟨C,O,U,_⟩|⟨C,O⟩
   ·have f:1024≤yJ:=by clear * - jm C;omega
    obtain ⟨YB,n,m,YG⟩:=compatibleMain67x0 (extra) C (by decide)
    linarith only[A,I,YC,h.q.ha,o,x,hg,hw,B,C]
   ·have f:0≤yJ:=by clear * - jm C;omega
    obtain ⟨YB,n,m⟩:=compatibleMain67x1 (extra) C (by decide)
    linarith only[A,I,YC,h.q.ha,o,x,hg,hw,B,C]
   ·have f:-1024≤yJ:=by clear * - jm C;omega
    obtain ⟨YB,n,m⟩:=uqj (extra) C (by decide)
    linarith only[A,D,I,o,x,N,K,W,av,yn,ya,hg,d,hw,B,C,O,U,m,f]
   ·have f:2048≤yJ:=by clear * - jm C;omega
    have ineq:=ex rfl rfl F C
    obtain ⟨YB,n⟩:=uqk (extra) C (by decide)
    rcases ubS h.q.hp (by decide) (230) with S|S
    ·rcases step53 i (0) with J|J
     ·linarith only[A,D,M,I,o,N,K,W,un,av,hg,B,la,C,O,f,ineq,S,J]
     ·linarith only[A,D,M,I,o,x,N,K,ut,av,yn,ya,hg,d,B,C,O,f,ineq,J]
    ·linarith only[A,D,M,E,P,o,x,N,K,ut,av,d,B,F,C,O,f,ineq,S]
   ·have f:1024≤yJ:=by clear * - jm C;omega
    obtain ⟨YB,n,m,YG⟩:=uql (extra) C (by decide)
    rcases ubS h.q.hp (by decide) (204) with S|S
    ·linarith only[A,D,I,o,x,N,K,W,av,yn,ya,hg,d,B,C,O,YE,YG,f,S]
    ·linarith only[A,D,E,P,o,x,N,K,ut,av,d,B,F,C,O,YE,YG,f,S]
   ·have f:0≤yJ:=by clear * - jm C;omega
    obtain ⟨YB,n,m⟩:=uqm (extra) C (by decide)
    rcases ubS h.q.hp (by decide) (179) with S|S
    ·rcases step53 e (0) with J|J
     ·linarith only[A,I,h.q.ha,o,x,hg,d,B,C,S,J]
     ·rcases ubS h.q.hp (by decide) (178) with j|j
      ·linarith only[A,h.q.he.2,I,YC,h.q.ha,o,x,hg,B,C,j]
      ·linarith only[A,D,M,P,o,N,K,un,ut,av,hg,B,la,C,U,m,f,J,j]
    ·rcases ubS (show (a-a%2)%2=0 by omega) (by decide) (1) with J|J
     ·rcases step53 k (333) with j|j
      ·linarith only[A,I,o,x,ay,d,B,F,C,S,J,j]
      ·rcases ubS (show (a-a%2)%2=0 by omega) (by decide) (0) with g|g
       ·linarith only[A,D,M,E,P,N,K,ut,av,ay,d,B,F,C,U,m,f,S,g]
       ·linarith only[A,D,M,P,N,K,ut,av,ya,d,B,F,C,U,m,f,S,j,g]
     ·rcases h.vCases with j|⟨j,YH,YN,YM,YL,YK⟩
      ·rcases ubS h.q.hp (by decide) (180) with g|g
       ·linarith only[A,D,M,I,o,x,N,K,um,ut,ya,hg,d,B,C,U,m,f,J,g]
       ·linarith only[A,D,M,E,P,o,x,N,K,um,ut,F,C,U,m,f,j,g]
      ·linarith only[A,ya,J,YH]
   ·have f:-1024≤yJ:=by clear * - jm C;omega
    obtain ⟨YB,n,m,_⟩:=uiO (extra) C (by decide)
    rcases h.vCases with S|⟨S,l,YP,YO,YJ,YI⟩
    ·rcases h.ubv high with ⟨J,R⟩|⟨J,R,s,V⟩|⟨J,R,s,V⟩|⟨J,R,s,V,YA⟩|⟨J,R,s,V,YA⟩
     ·linarith only[A,D,E,N,h.pay.floor,av,d,B,Q,lm,F,C,O,U,m,f,S,R]
     ·rcases ubS h.q.hp (by decide) (170) with j|j
      ·linarith only[A,D,I,YC,N,ut,yn,ya,B,Q,F,C,O,U,m,f,J,V,j]
      ·rcases step53 p (1679) with g|g
       ·linarith only[A,D,N,ut,d,B,F,C,O,U,m,f,S,J,R,V,j,g]
       ·rcases ubS (show (a-a%2)%2=0 by omega) (by decide) (0) with YF|YF
        ·linarith only[A,D,E,P,N,ut,ay,B,F,C,O,U,m,f,S,J,j,g,YF]
        ·linarith only[A,D,E,P,N,ut,ya,B,F,C,O,U,m,f,S,J,R,g,YF]
     ·linarith only[A,D,P,N,ut,yn,ya,B,lm,F,C,O,U,m,f,S,J,R,V]
     ·rcases ubS h.q.hp (by decide) (171) with j|j
      ·linarith only[A,D,I,N,ut,d,B,lm,F,C,O,U,m,f,J,R,V,j]
      ·linarith only[A,D,E,N,ut,d,B,high.w5,F,C,O,U,m,f,S,J,V,j]
     ·linarith only[A,D,E,I,N,ut,d,B,lm,F,C,O,U,m,f,J,R,V]
    ·rcases h.ubv high with ⟨J,R⟩|⟨J,R,s,V⟩|⟨J,R,s,V⟩|⟨J,R,s,V,YA⟩|⟨J,R,s,V,YA⟩
     ·linarith only[A,YJ,J]
     ·rcases step53 p (1699) with j|j
      ·linarith only[A,YC,B,Q,F,C,S,l,V,j]
      ·linarith only[A,D,P,N,W,d,B,Q,F,C,O,U,m,f,S,l,YI,j]
     ·linarith only[A,h.q.he.2,P,Q,S,l,s]
     ·linarith only[A,d,Q,S,l,R]
     ·linarith only[A,d,Q,S,l,R]
   ·have f:-1024≤yJ:=by clear * - jm C;omega
    obtain ⟨YB,n⟩:=ued (extra) C (by decide)
    rcases se F C with ⟨S,l⟩|S
    ·simp only at l
     rcases h.ubv high with ⟨J,R⟩|⟨J,R,s,V⟩|⟨J,R,s,V⟩|⟨J,R,s,V,YA⟩|⟨J,R,s,V,YA⟩
     ·linarith only[A,D,M,E,P,N,h.pay.floor,av,d,B,Q,lm,F,C,n,l,f,R]
     ·linarith only[A,D,M,E,P,I,N,ut,B,Q,F,C,n,l,f,J,R,V]
     ·linarith only[A,D,M,P,N,ut,d,Q,high.w5,lm,F,C,n,l,f,J,R,V]
     ·linarith only[A,D,M,E,I,N,ut,d,B,lm,F,C,n,l,f,J,R,V]
     ·linarith only[A,D,M,E,I,N,ut,d,B,lm,F,C,n,l,f,J,R,V]
    ·rcases h.ubv high with ⟨J,R⟩|⟨J,R,s,V⟩|⟨J,R,s,V⟩|⟨J,R,s,V,YA⟩|⟨J,R,s,V,YA⟩
     ·linarith only[A,D,M,E,P,N,h.pay.floor,av,d,B,Q,lm,F,O,n,S,f,R]
     ·linarith only[A,D,M,E,P,I,N,ut,B,Q,F,O,n,S,f,J,R,V]
     ·linarith only[A,D,M,P,N,ut,d,Q,high.w5,lm,F,O,n,S,f,J,R,V]
     ·linarith only[A,D,M,E,I,N,ut,d,B,lm,F,O,n,S,f,J,R,V]
     ·linarith only[A,D,M,E,I,N,ut,d,B,lm,F,O,n,S,f,J,R,V]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,ubL,ubM] at y
   have y2:=restY (by omega)
   simp only[ubq,psiSpec] at y2
   have f:=jr (by omega)
   norm_num[urn,dSpec] at f
   linarith only[A,M,E,P,o,x,N,K,W,un,av,B,Q,lm,F,YD,y,y2,f]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,ubL,ubM] at y
   have y2:=restY (by omega)
   simp only[ubq,psiSpec] at y2
   have f:=jr (by omega)
   norm_num[urn,dSpec] at f
   linarith only[A,M,E,P,o,x,N,K,W,un,av,cm,B,Q,lm,F,y,y2,f]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,ubL,ubM] at y
   have y2:=restY (by omega)
   simp only[ubq,psiSpec] at y2
   have f:=jr (by omega)
   norm_num[urn,dSpec] at f
   linarith only[A,M,E,P,o,x,N,K,W,un,av,B,Q,lm,F,YD,y,y2,f]
end ProximityPrize.SubmissionBinaryLower.ube.ubf
end
namespace ProximityPrize.SubmissionBinaryLower.uga.Frame
open Lean (RArray)
open FQ RationalRows ube.ubf
set_option maxRecDepth 25000
set_option maxHeartbeats 240000000
theorem LF6113 (z:Site74) (J:ℚ) (b:J+1024≤(2*(z.x18-z.x19)+(z.x15-2*z.x19))) (pay:∀ (d:Line53) (C E:ℤ),ule .d .psi 512 d C E → 0≤d.total 512 z.db (2*z.dt+z.du) (z.back+z.boost) z.dt z.x14 ((z.x18-z.x19)/2) z.x10 (z.x17+z.x15-z.x19) (z.x15-2*z.x19) (z.x4+z.x5) z.x5 z.x6 (z.x8-z.x27) z.joint z.cr z.xr z.sr+C*z.mix+E*J):F6113 z:=by
 have h:=pay ⟨90092675,90092675,-95070155,22822569,54370529,-77192957,-13677972,0,4000000010,161742371,1409826,20346248,-32234047,4000000002,3091147,0,885054⟩ (1982430) (4752) ⟨by decide,by decide,by decide,jet76d354k2⟩
 dsimp only [F6113,holds,coords,R6113,qval,coord]
 norm_num [Line53.total,Line53.offset] at h
 linear_combination (4:ℚ)/2*h + (19008:ℚ)/2*b
end ProximityPrize.SubmissionBinaryLower.uga.Frame

section
set_option maxHeartbeats 95000000
set_option maxRecDepth 7600
namespace ProximityPrize.SubmissionBinaryLower.ube.ubf
theorem cast76xb60k0:EvenRules53 512 ⟨56623203,55122240,-53034930,25072897,18547867,-43620624,-24962600,4793378,4000000010,93483659,0,-9586749,120,0,0,0,0⟩:=by
 constructor
 ·intro k r e w a H c b v i p T u h lev hb0 hz cost
  norm_num[ubJ] at lev
  subst H
  obtain ⟨re,un,um,j,d,av,o,ur,ue,W,ya,S,cm,rb⟩:=h.basics
  have A:=h.q.hc
  have B:=h.q.hv.1
  have C:=h.q.he.2
  have F:=h.q.hi
  have I:=h.b0
  have L:=h.so
  have M:=h.bi
  have V:=h.q.hr
  have n:=h.pay.pole.1
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨s,f,P,kz,g,U,ar⟩:=h.noG hz
  rcases cost with O|O|O
  ·rcases h.neg hz with x|⟨x,l⟩
   ·rcases h.ucJ with ⟨G,N⟩|⟨G,N⟩|⟨G,N,R,m⟩|⟨G,N,R,m⟩|⟨G,N,R,m⟩|⟨G,N,R,m⟩|⟨G,N,R,m⟩
    ·rcases ubS h.modT (by decide) (0) with D|D
     ·rcases ubS (show (a-a%2)%2=0 by omega) (by decide) (1) with E|E
      ·linarith only[A,F,B,M,o,S,f,U,O,G,D,E]
      ·linarith only[A,C,F,I,L,d,o,O,G,D,E]
     ·rcases h.uCases with E|⟨E,YD,YC,YB,YA⟩
      ·rcases ubS h.modT (by decide) (1) with Q|Q
       ·rcases step53 i (0) with K|K
        ·rcases ubS h.q.hp (by decide) (0) with J|J
         ·linarith only[A,B,V,I,M,W,P,O,D,E,J]
         ·linarith only[A,B,I,M,L,S,P,U,O,D,E,J]
        ·rcases step53 k (-1) with J|J
         ·linarith only[A,B,V,I,L,W,s,D,E,K,J]
         ·linarith only[A,h.q.hv.2,M,W,S,s,U,O,D,E,K,J]
       ·rcases step53 i (0) with K|K
        ·rcases ubS h.q.hp (by decide) (0) with J|J
         ·linarith only[A,B,V,I,M,W,P,O,E,Q,J]
         ·linarith only[A,C,B,I,M,L,S,P,U,E,Q,J]
        ·rcases step53 k (-1) with J|J
         ·linarith only[A,B,V,I,L,W,s,E,Q,K,J]
         ·linarith only[A,h.q.hv.2,M,W,S,s,U,O,E,Q,K,J]
      ·rcases ubS h.modT (by decide) (2) with Q|Q
       ·rcases ubS (show (a-a%2)%2=0 by omega) (by decide) (1) with K|K
        ·linarith only[A,F,B,M,o,S,f,U,O,D,E,K]
        ·linarith only[A,C,F,I,L,d,o,O,D,E,K]
       ·rcases ubS (show (a-a%2)%2=0 by omega) (by decide) (1) with K|K
        ·linarith only[A,F,B,M,o,S,f,U,O,E,Q,K]
        ·linarith only[A,C,F,I,L,d,o,O,E,Q,K]
    ·rcases step53 i (0) with D|D
     ·rcases ubS h.q.hp (by decide) (0) with E|E
      ·linarith only[A,B,V,I,M,j,W,P,O,G,E]
      ·linarith only[A,B,I,M,L,j,S,P,O,G,N,E]
     ·rcases step53 k (-1) with E|E
      ·linarith only[A,B,V,I,L,n,o,S,s,N,D,E]
      ·linarith only[A,h.q.hv.2,M,j,W,S,s,O,G,N,D,E]
    ·rcases ubS h.q.hp (by decide) (0) with D|D
     ·linarith only[C,O,N,R,D]
     ·linarith only[A,C,F,B,L,j,S,P,U,O,G,D]
    ·rcases ubS h.q.hp (by decide) (0) with D|D
     ·linarith only[C,O,N,R,D]
     ·linarith only[A,C,F,B,I,L,j,S,P,U,G,D]
    ·rcases ubS h.q.hp (by decide) (0) with D|D
     ·linarith only[C,O,N,R,D]
     ·linarith only[A,F,B,M,L,j,S,P,U,O,G,D]
    ·rcases ubS h.q.hp (by decide) (0) with D|D
     ·linarith only[C,O,N,R,D]
     ·linarith only[A,C,F,B,I,L,j,S,P,U,G,D]
    ·rcases ubS h.q.hp (by decide) (0) with D|D
     ·linarith only[C,O,N,R,D]
     ·linarith only[A,C,F,B,I,L,j,S,P,U,G,D]
   ·linarith only[A,F,M,n,un,ue,W,f,O,x,l]
  ·linarith only[A,F,B,M,j,ur,W,S,f,P,U,O]
  ·linarith only[A,C,I,L,n,un,o,W,s,g,O]
 ·intro k r e w a H G c b v i p T u h lev hb0 C F hw
  norm_num[ubJ] at lev
  subst H
  obtain ⟨Q,M,N,D,L,J,O,E,P,B,K,I,S,R⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  rcases ubV hb0 (by decide) (0) with A|A
  ·linarith only[h.q.hc,h.q.he.1,h.q.hi,h.q.hr,h.b0,h.so,h.pay.pole.1,E,B,C,hw,A]
  ·linarith only[h.q.hc,h.q.he.1,h.q.hi,h.b0,h.so,D,J,B,I,C,F,hw,A]
 ·intro k r e w a H G c b v i p T u h lev hb0 high
  norm_num[ubJ] at lev
  subst H
  obtain ⟨re,un,um,f,uv,av,uk,ur,ue,x,ya,U,M,rb⟩:=h.basics
  have A:=high.eq
  have B:=h.q.he.1
  have C:=h.q.hi
  have F:=h.q.hv.1
  have L:=h.bi
  have P:=h.pay.pole.1
  have V:=h.q.he.2
  have j:=high.w5
  have m:=high.step66
  have n:=h.so
  have o:=h.b0
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have N:=high.hi
  have R:=high.src
  have hw:r+1≤w:=high.hw
  obtain ⟨d,la,lb⟩:=h.peak high.toHigh53
  rcases ubV hb0 (by decide) (2) with Q|Q
  ·rcases ubS h.q.hp (by decide) (204) with K|K
   ·linarith only[V,F,o,f,av,x,M,N,R,A,la,Q,K]
   ·rcases h.cash67 with J|⟨J,O⟩
    ·rcases step53 k (307) with E|E
     ·rcases ubV hb0 (by decide) (1) with D|D
      ·linarith only[F,h.q.ha,o,n,f,x,M,N,R,hw,A,J,D]
      ·linarith only[F,o,n,f,U,M,N,R,A,K,J,E,D]
     ·rcases ubS h.q.hp (by decide) (205) with D|D
      ·rcases h.vCases with I|⟨I,YF,YK,YJ,YI,YE⟩
       ·linarith only[B,C,L,f,x,M,N,Q,J,E,D,I]
       ·linarith only[C,o,n,P,x,M,N,R,A,K,I,YF,YE]
      ·linarith only[B,C,n,f,U,M,N,R,A,Q,J,E,D]
    ·rcases h.uCases with E|⟨E,YB,YA,YH,YG⟩
     ·rcases ubS h.modT (by decide) (0) with D|D
      ·linarith only[J,E,D]
      ·rcases step53 k (307) with I|I
       ·rcases ubV hb0 (by decide) (1) with S|S
        ·linarith only[F,o,n,x,M,N,R,hw,A,la,E,D,S]
        ·linarith only[F,o,n,U,M,N,R,A,K,E,D,I,S]
       ·rcases ubS h.q.hp (by decide) (205) with S|S
        ·rcases h.fix with W|⟨W,l,YD⟩
         ·linarith only[J,W]
         ·linarith only[B,C,L,x,M,N,Q,E,D,I,S,l]
        ·linarith only[B,C,o,n,U,M,N,A,Q,E,D,I,S]
     ·rcases ubS h.q.hp (by decide) (205) with D|D
      ·linarith only[F,o,n,uv,U,M,N,R,A,Q,J,YA,D]
      ·rcases ubS (show (a-a%2)%2=0 by omega) (by decide) (1) with I|I
       ·linarith only[B,C,F,o,n,uv,U,M,N,A,J,D,I]
       ·linarith only[B,C,F,o,n,uv,ya,M,N,A,Q,J,I]
  ·rcases h.cash67 with K|⟨K,YM⟩
   ·rcases h.ubv high.toHigh53 with ⟨J,O⟩|⟨J,O,s,g⟩|⟨J,O,s,g⟩|⟨J,O,s,g,YC⟩|⟨J,O,s,g,YC⟩
    ·linarith only[K,J]
    ·rcases ubS h.q.hp (by decide) (170) with E|E
     ·linarith only[V,F,h.q.ha,L,f,x,M,N,A,high.w2,Q,K,E]
     ·linarith only[B,C,L,f,U,M,N,R,A,Q,K,O,E]
    ·rcases h.vCases with E|⟨E,YB,YA,YH,YG,YL⟩
     ·linarith only[C,L,f,x,U,M,N,A,d,Q,K,O,E]
     ·linarith only[V,C,high.w2,s,E,YB]
    ·rcases m (0) C B P with E|E|E
     ·linarith only[B,F,L,f,U,M,N,R,A,Q,K,O,E]
     ·linarith only[F,R,A,d,O,E]
     ·rcases ubS h.q.hp (by decide) (171) with D|D
      ·linarith only[V,L,f,U,M,N,R,j,d,Q,K,E,D]
      ·rcases m (1) C B P with I|I|I
       ·linarith only[B,C,L,f,U,M,N,R,A,Q,K,D,I]
       ·linarith only[B,C,L,f,U,M,R,A,Q,K,O,D,I]
       ·linarith only[B,C,L,f,U,M,N,R,A,j,Q,K,I]
    ·rcases m (0) C B P with E|E|E
     ·rcases ubS (show (a-a%2)%2=0 by omega) (by decide) (0) with D|D
      ·linarith only[F,U,R,A,d,O,D]
      ·linarith only[B,C,L,f,M,N,R,A,Q,K,O,E,D]
     ·linarith only[F,R,A,d,O,E]
     ·rcases ubS h.q.hp (by decide) (171) with D|D
      ·linarith only[V,L,f,U,M,N,R,j,d,Q,K,E,D]
      ·rcases m (1) C B P with I|I|I
       ·linarith only[B,C,L,f,U,M,N,R,A,Q,K,D,I]
       ·linarith only[B,C,L,f,U,M,R,A,Q,K,O,D,I]
       ·linarith only[B,C,L,f,U,M,N,R,A,j,Q,K,I]
   ·rcases h.uCases with J|⟨J,O,s,g,YC⟩
    ·rcases ubS h.q.hp (by decide) (170) with E|E
     ·rcases ubS h.modT (by decide) (0) with D|D
      ·linarith only[K,J,D]
      ·linarith only[V,h.q.ha,L,x,M,N,R,A,d,Q,J,E,D]
     ·rcases ubS h.modT (by decide) (0) with D|D
      ·linarith only[K,J,D]
      ·rcases ubS (show (a-a%2)%2=0 by omega) (by decide) (0) with I|I
       ·linarith only[B,C,L,U,M,N,R,A,Q,J,E,D,I]
       ·rcases ubS h.q.hp (by decide) (171) with S|S
        ·rcases h.fix with W|⟨W,l,YD⟩
         ·linarith only[K,W]
         ·linarith only[L,ya,M,N,R,A,d,Q,J,D,I,S,l]
        ·rcases ubS (show (a-a%2)%2=0 by omega) (by decide) (2) with W|W
         ·linarith only[B,C,L,U,M,N,R,A,Q,J,D,S,W]
         ·linarith only[B,C,L,ya,M,N,R,A,j,Q,J,D,W]
    ·rcases ubS h.q.hp (by decide) (171) with E|E
     ·linarith only[L,uv,U,M,N,R,A,d,Q,K,J,s,E]
     ·rcases ubS (show (a-a%2)%2=0 by omega) (by decide) (2) with D|D
      ·linarith only[B,C,L,uv,U,M,N,A,Q,K,J,E,D]
      ·linarith only[B,C,L,uv,ya,M,N,A,j,Q,K,J,D]
end ProximityPrize.SubmissionBinaryLower.ube.ubf
end
namespace ProximityPrize.SubmissionBinaryLower.uga.Frame
open Lean (RArray)
open FQ RationalRows ube.ubf
set_option maxRecDepth 25000
set_option maxHeartbeats 240000000
theorem LF6128 (z:Site74) (pay:∀ (d:Line53),ub6 .even 512 d → 0≤T0 512 z d):F6128 z:=by
 have h:=pay ⟨56623203,55122240,-53034930,25072897,18547867,-43620624,-24962600,4793378,4000000010,93483659,0,-9586749,120,0,0,0,0⟩ ⟨by decide,by decide,by decide,⟨by decide,by decide,cast76xb60k0⟩⟩
 dsimp only [F6128,holds,coords,R6128,qval,coord]
 norm_num [Line53.total,Line53.offset] at h
 linear_combination (2:ℚ)/1*h
end ProximityPrize.SubmissionBinaryLower.uga.Frame

section
set_option maxHeartbeats 95000000
set_option maxRecDepth 7600
namespace ProximityPrize.SubmissionBinaryLower.ube.ubf
theorem cast76xb85k4:Rules53 .f 128 ⟨23425142,23425142,-29461597,5323573,18027136,-23350570,-807869,0,8307097,29461627,530494,4780572,-13247008,0,915508,0,319502⟩:=by
 constructor
 ·intro k r e w a H c b v i p T u z L xT yT h lev hb0 hz cost
  norm_num[ubJ] at lev
  subst H
  obtain ⟨re,l,um,m,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have A:=h.q.hc
  have B:=h.q.hL
  have E:=h.q.hi
  have I:=h.pay.pole.1
  have K:=h.limit
  have M:=h.q.he.1
  have N:=h.pay.pos
  have O:=h.q.hr
  have P:=h.q.hv.1
  have R:=h.q.hv.2
  have o:=h.q.he.2
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨s,n,S,kz,YA,az,ar⟩:=h.noG hz
  change udL _ _ _ _ _ at cost
  rcases cost with ⟨D,C,YM,f⟩|⟨D,C⟩|⟨tn71,C⟩
  ·rcases h.vCases with W|⟨W,x,YO,YN,YE,YC⟩
   ·rcases h.ucJ with ⟨F,Q⟩|⟨F,Q⟩|⟨F,Q,j,V⟩|⟨F,Q,j,V⟩|⟨F,Q,j,V⟩|⟨F,Q,j,V⟩|⟨F,Q,j,V⟩
    ·linarith only[A,E,h.b0,h.so,N,l,ue,S,D,C,f,W,F]
    ·rcases step53 i (0) with G|G
     ·linarith only[A,h.q.hK,h.b0,h.bi,N,re,m,S,D,C,f,W,F]
     ·linarith only[A,R,O,h.q.hK,h.q.hs,N,m,s,C,f,F,G]
    ·linarith only[A,o,E,N,m,S,D,C,f,W,F,Q,j]
    ·linarith only[A,o,E,N,m,S,D,C,f,W,F,Q,j]
    ·linarith only[A,o,E,N,m,S,D,C,f,W,F,Q,j]
    ·linarith only[A,o,E,m,S,D,C,f,W,F,Q,j,V]
    ·linarith only[A,E,P,m,s,S,D,C,f,F,Q,j,V]
   ·rcases h.ucJ with ⟨F,Q⟩|⟨F,Q⟩|⟨F,Q,j,V⟩|⟨F,Q,j,V⟩|⟨F,Q,j,V⟩|⟨F,Q,j,V⟩|⟨F,Q,j,V⟩
    ·linarith only[YE,F]
    ·rcases step53 k (3) with G|G
     ·linarith only[A,M,E,N,I,l,n,D,C,f,W,x,Q]
     ·rcases h.noGPay with J|⟨J,g⟩|J
      ·linarith only[M,R,W,x,Q,G,J]
      ·linarith only[YE,J]
      ·linarith only[A,E,R,I,s,n,D,C,f,x,YC,G,J]
    ·rcases h.neg hz with G|⟨G,d⟩
     ·linarith only[A,E,N,I,l,s,n,kz,C,f,W,x,j]
     ·linarith only[A,E,R,I,s,D,C,f,x,YC,Q,V,G]
    ·rcases h.neg hz with G|⟨G,d⟩
     ·linarith only[A,E,N,I,l,s,n,kz,C,f,W,x,j]
     ·linarith only[A,E,R,I,h.pay.floor,s,D,C,f,x,YC,Q,G]
    ·linarith only[A,E,N,I,l,s,n,kz,C,f,W,x,j]
    ·linarith only[A,M,E,I,l,n,kz,C,f,W,x,Q,V]
    ·linarith only[A,M,E,I,l,n,D,C,f,W,x,Q,V]
  ·rcases h.noGPay with W|⟨W,x⟩|W
   ·linarith only[M,P,R,h.b0,h.so,az,hz.hw,D,W]
   ·linarith only[A,B,M,P,R,O,h.pay.floor,av,n,S,D,C,x]
   ·rcases h.ucJ with ⟨F,Q⟩|⟨F,Q⟩|⟨F,Q,j,V⟩|⟨F,Q,j,V⟩|⟨F,Q,j,V⟩|⟨F,Q,j,V⟩|⟨F,Q,j,V⟩
    ·linarith only[A,B,M,P,R,O,av,n,S,D,C,W,Q]
    ·linarith only[A,B,o,P,K,l,m,s,n,D,C,W,Q]
    ·rcases h.ucM with G|G|G|G|⟨G,d⟩|G|G|G
     ·linarith only[F,G]
     ·linarith only[Q,G]
     ·linarith only[A,B,E,P,l,m,n,S,hz.hw,D,C,V,G]
     ·linarith only[A,B,M,P,O,K,m,s,S,D,C,F,G]
     ·linarith only[A,B,P,K,l,m,n,S,hz.hw,D,C,G,d]
     ·linarith only[A,B,M,R,l,m,n,S,hz.hw,D,C,j,G]
     ·linarith only[A,B,P,R,K,l,m,n,S,hz.hw,D,C,G]
     ·linarith only[A,B,P,R,K,l,m,n,S,hz.hw,D,C,G]
    ·rcases h.vCases with G|⟨G,d,YL,YK,YJ,YI⟩
     ·rcases h.zero67 with J|J|J|⟨J,g⟩|J|J|J
      ·linarith only[F,J]
      ·linarith only[Q,J]
      ·linarith only[A,B,M,P,R,O,K,m,S,D,C,F,J]
      ·linarith only[A,B,M,K,re,m,S,D,C,F,V,G,g]
      ·linarith only[A,B,E,re,m,S,hz.hw,D,C,F,V,G,J]
      ·linarith only[A,B,K,re,m,s,S,hz.hw,D,C,F,G,J]
      ·linarith only[A,B,O,K,m,s,S,hz.hw,D,C,F,G,J]
     ·linarith only[A,B,M,E,I,l,n,D,C,j,V,G,d]
    ·linarith only[A,B,P,O,re,m,s,S,D,C,F,j,V]
    ·rcases h.neg hz with G|⟨G,d⟩
     ·rcases h.vCases with J|⟨J,g,YD,YH,YG,YF⟩
      ·rcases h.zero67 with U|U|U|⟨U,YB⟩|U|U|U
       ·linarith only[F,U]
       ·linarith only[Q,U]
       ·linarith only[A,B,M,P,R,O,K,m,S,D,C,F,U]
       ·linarith only[A,B,O,K,re,m,s,S,D,C,F,J,YB]
       ·linarith only[A,B,O,m,s,S,hz.hw,D,C,F,V,J,U]
       ·linarith only[A,B,O,K,re,m,s,S,D,C,F,J,U]
       ·linarith only[A,B,O,K,m,s,S,hz.hw,D,C,F,J,U]
      ·linarith only[A,B,M,E,I,l,n,D,C,V,G,J,g]
     ·rcases h.vCases with J|⟨J,g,YD,YH,YG,YF⟩
      ·rcases h.zero67 with U|U|U|⟨U,YB⟩|U|U|U
       ·linarith only[F,U]
       ·linarith only[Q,U]
       ·linarith only[A,B,E,O,K,re,m,D,C,F,G,J,U]
       ·linarith only[A,B,E,O,K,re,m,D,C,F,G,J,YB]
       ·linarith only[A,B,E,O,l,m,ue,yn,ya,D,C,G,J,U]
       ·linarith only[A,B,E,O,K,re,m,D,C,F,G,J,U]
       ·linarith only[A,B,O,K,re,l,m,ue,D,C,G,J,U]
      ·linarith only[A,B,M,E,I,l,n,D,C,W,V,J,g]
    ·rcases h.vCases with G|⟨G,d,YL,YK,YJ,YI⟩
     ·rcases h.zero67 with J|J|J|⟨J,g⟩|J|J|J
      ·linarith only[F,J]
      ·linarith only[Q,J]
      ·linarith only[A,B,M,P,R,O,K,m,S,D,C,F,J]
      ·linarith only[A,B,O,K,re,m,s,S,D,C,F,G,g]
      ·linarith only[A,B,O,m,s,S,hz.hw,D,C,F,V,G,J]
      ·linarith only[A,B,O,K,re,m,s,S,D,C,F,G,J]
      ·linarith only[A,B,O,K,m,s,S,hz.hw,D,C,F,G,J]
     ·linarith only[A,B,M,E,I,l,n,D,C,W,V,G,d]
  ·have tf:4*(k-r+w)≤ -128:=by omega
   rcases ubS h.q.hp (by decide) (15) with W|W
   ·linarith only[P,s,YA,tf,W]
   ·rcases h.neg hz with F|⟨F,Q⟩
    ·rcases h.cash67 with G|⟨G,d⟩
     ·rcases ubV hb0 (by decide) (-2) with J|J
      ·linarith only[A,B,o,h.q.hK,h.b0,h.so,N,m,s,C,F,G,J]
      ·linarith only[A,B,E,h.b0,h.so,N,m,s,C,W,F,G,J]
     ·rcases h.fix with J|⟨J,g,YD⟩
      ·linarith only[G,J]
      ·linarith only[A,B,o,E,h.q.hK,N,uk,C,W,F,G,g]
    ·rcases h.cash67 with G|⟨G,d⟩
     ·rcases ubS h.q.hp (by decide) (16) with J|J
      ·rcases ubV hb0 (by decide) (-2) with U|U
       ·linarith only[P,s,YA,J,U]
       ·linarith only[A,B,E,N,m,s,C,W,F,Q,G,U]
      ·linarith only[A,B,E,N,m,s,YA,C,F,Q,G,J]
     ·linarith only[A,B,o,E,um,av,YA,C,W,F,Q,G,d]
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hb0 J N hw hf hp cost
  norm_num[ubJ] at lev
  subst H
  obtain ⟨m,U,W,P,O,S,f,V,j,Q,R,o,K,n⟩:=h.basics
  have B:=h.pay.pole.1
  have C:=h.pay.pos
  have F:=h.q.hi
  have I:=h.q.hL
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ef,gr,her,lf⟩:=h.outside J hw hf
  obtain ⟨cost,more⟩:=cost
  rcases cost with ⟨D,A⟩|⟨D,A⟩
  ·rcases hf with M|M
   ·rcases more (by omega) with E|E
    ·linarith only[I,h.q.he.1,F,h.b0,h.so,C,B,U,S,Q,R,K,J,A,M,E]
    ·linarith only[I,F,h.b0,h.so,C,B,P,O,K,J,N,D,A,E]
   ·rcases more (by omega) with E|E
    ·linarith only[I,h.q.he.1,F,h.b0,h.so,C,B,S,Q,R,K,J,N,D,A,E]
    ·linarith only[I,F,h.b0,h.so,C,B,P,O,K,J,N,D,A,E]
  ·linarith only[I,F,h.b0,h.so,C,P,O,K,J,N,gr,her,D,A]
 ·intro k r e w a H G c b v i p T u z L xT yT h lev V S hk hs hv hL hX cost
  norm_num[ubJ] at lev
  subst H
  obtain ⟨re,d,um,W,f,j,uk,ur,ue,s,x,ay,o,rb⟩:=h.basics
  have A:=h.pay.pos
  have B:=h.pay.pole.1
  have C:=h.q.hi
  have E:=h.q.hc
  have J:=h.q.he.1
  have O:=h.so
  have P:=h.b0
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have rv:2*v≤r:=by have :=h.q.hv;have :=h.q.hr;by_cases t:v=1<;>[have :=hv t;skip]<;>omega
  obtain ⟨M,nu,lmu,xmu,nuq,rest,eqn⟩:=cost
  rcases h.step V with I|I
  ·specialize eqn I
   simp only[Mode53.spec,ubL,ubM] at eqn
   rcases eqn with ⟨F,N⟩|⟨F,N,U,Q⟩|⟨F,N,U,Q⟩|⟨F,N,U⟩
   ·rcases nu with D|D
    ·linarith only[E,J,C,P,O,A,B,j,s,x,V,S,hk,hL,F,N,D]
    ·linarith only[E,C,P,O,A,B,W,f,V,S,hk,hL,F,N,D]
   ·rcases nu with D|D
    ·linarith only[E,J,C,P,O,A,B,j,s,x,V,S,hk,F,N,Q,D]
    ·linarith only[E,C,P,O,A,B,W,f,V,S,hk,F,N,Q,D]
   ·rcases nu with D|D
    ·linarith only[E,J,C,P,O,A,B,j,s,x,V,S,hk,F,N,Q,D]
    ·rcases step53 k (21) with K|K
     ·linarith only[E,h.q.hv.2,P,O,A,W,f,V,S,hk,F,N,Q,D,K]
     ·rcases h.cash67 with R|⟨R,n⟩
      ·rcases h.vCases with m|⟨m,YD,YC,YB,YA,g⟩
       ·linarith only[E,J,C,A,W,V,hk,F,N,Q,D,K,R,m]
       ·linarith only[E,C,h.q.hv.2,P,O,A,B,V,S,hk,F,N,Q,D,g]
      ·linarith only[E,C,f,j,V,S,hk,hs,F,N,Q,D,K,R,n]
   ·rcases nu with D|D
    ·linarith only[E,J,C,h.q.hr,P,O,A,d,W,j,hk,rv,lmu,I,U,D]
    ·rcases uca nuq with K|⟨K,YI⟩
     ·linarith only[E,C,P,O,A,B,W,f,S,hk,I,F,U,D,K]
     ·linarith only[E,J,C,P,O,A,B,d,ur,hk,rv,I,F,U]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,ubL,ubM] at y
   rcases nu with F|F
   ·linarith only[J,C,h.q.hr,h.q.hs,P,O,A,B,d,j,o,hs,lmu,I,y,F]
   ·rcases uca nuq with D|⟨D,l⟩
    ·linarith only[C,P,O,A,B,W,f,o,S,hk,lmu,I,y,F,D]
    ·rcases ubS h.q.hp (by decide) (0) with K|K
     ·rcases h.vCases with R|⟨R,n,YH,YG,YF,YE⟩
      ·linarith only[C,h.q.hr,h.q.hK,A,B,ur,o,hs,I,y,F,D,K,R]
      ·linarith only[h.q.he.2,rv,K,R]
     ·linarith only[C,P,O,A,W,f,uk,o,S,hk,I,y,D,l,K]
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hb0 high cost
  norm_num[ubJ] at lev
  subst H
  obtain ⟨re,un,um,x,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have A:=high.eq
  have B:=h.q.hc
  have D:=h.pay.pos
  have F:=h.q.he.1
  have J:=h.q.hi
  have K:=h.q.hv.1
  have N:=h.q.hL
  have Q:=h.pay.pole.1
  have U:=high.w2
  have j:=h.b0
  have o:=h.q.he.2
  have s:=h.so
  have YJ:=h.q.hv.2
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have hg:=high.hi
  have d:=high.src
  have hw:r+1≤w:=high.hw
  obtain ⟨lm,la,lb⟩:=h.peak high
  obtain ⟨rest,hb2,hb3,one,se⟩:=cost
  rcases h.bucket hg with E|⟨E,YD⟩|⟨E,YD⟩|⟨E,YD⟩
  ·specialize one E
   simp only[Main,Mode53.spec,ubL,ubM] at one
   rcases one with ⟨C,O,M,YC⟩|⟨C,O,M⟩|⟨C,O,M⟩|⟨C,O⟩|⟨C,O,M,YC⟩|⟨C,O,M⟩|⟨C,O,M,_⟩|⟨C,O⟩
   ·linarith only[K,YJ,h.q.ha,j,s,hg,hw,A,C]
   ·linarith only[K,YJ,h.q.ha,j,s,hg,hw,A,C]
   ·linarith only[B,K,j,s,D,Q,un,av,hg,d,hw,A,C,O,M]
   ·rcases ubS h.q.hp (by decide) (57) with P|P
    ·linarith only[B,N,K,j,s,D,Q,av,yn,ya,hg,A,la,C,O,P]
    ·linarith only[B,N,F,J,j,s,D,x,av,d,A,E,C,O,P]
   ·rcases ubS h.q.hp (by decide) (51) with P|P
    ·rcases h.vCases with I|⟨I,R,m,f,YH,YM⟩
     ·linarith only[B,K,j,D,x,av,yn,ya,hg,d,A,la,C,O,YC,P]
     ·linarith only[o,hg,A,C,P,R,f]
    ·rcases h.vCases with I|⟨I,R,m,f,YH,YM⟩
     ·linarith only[B,F,J,j,s,D,x,av,A,E,C,O,YC,P,I]
     ·linarith only[B,J,Q,h.pay.floor,d,A,E,C,O,YC,P,I,R,YM]
   ·rcases h.vCases with P|⟨P,n,YS,YR,YN,YI⟩
    ·rcases h.cash67 with I|⟨I,R⟩
     ·rcases ubS h.q.hp (by decide) (44) with S|S
      ·linarith only[B,N,K,j,D,x,yn,ya,hg,d,A,la,C,M,I,S]
      ·rcases step53 k (83) with V|V
       ·linarith only[B,N,K,j,s,D,x,d,E,C,M,I,S,V]
       ·rcases ubS h.q.hp (by decide) (45) with W|W
        ·rcases step53 e (0) with g|g
         ·linarith only[B,N,J,D,x,d,E,C,M,I,S,V,g]
         ·linarith only[B,N,J,D,x,E,C,M,P,I,S,V,g]
        ·rcases ubS (show (a-a%2)%2=0 by omega) (by decide) (1) with g|g
         ·linarith only[B,N,F,J,D,x,ay,A,E,C,M,P,I,W,g]
         ·linarith only[B,N,F,J,D,x,ya,hg,A,C,M,P,I,V,g]
     ·rcases ubS h.q.hp (by decide) (44) with S|S
      ·linarith only[B,N,o,K,j,s,D,av,yn,ya,hg,A,C,M,I,S]
      ·rcases h.uCases with V|⟨V,YA,YF,YE,YP⟩
       ·linarith only[B,N,F,J,j,s,D,E,C,M,P,I,S,V]
       ·linarith only[B,N,F,J,j,s,D,um,hg,A,C,M,P,I,YF]
    ·rcases ubS h.q.hp (by decide) (45) with I|I
     ·linarith only[B,N,J,j,s,D,Q,hg,d,A,C,M,P,n,YI]
     ·linarith only[B,N,J,Q,h.pay.floor,d,A,E,C,M,P,n,YI,I]
   ·rcases h.vCases with P|⟨P,n,YS,YR,YN,YI⟩
    ·rcases h.ubv high with ⟨I,R⟩|⟨I,R,m,f⟩|⟨I,R,m,f⟩|⟨I,R,m,f,YH⟩|⟨I,R,m,f,YH⟩
     ·rcases h.cash67 with S|⟨S,l⟩
      ·linarith only[I,S]
      ·linarith only[B,F,J,av,A,U,lm,E,C,O,M,P,R,l]
     ·rcases ubS h.q.hp (by decide) (42) with S|S
      ·rcases step53 p (373) with V|V
       ·linarith only[o,K,YJ,A,E,C,R,f,S,V]
       ·linarith only[B,o,x,yn,ya,hg,A,lm,C,O,M,P,I,S,V]
      ·rcases step53 p (399) with V|V
       ·rcases h.ueM high with ⟨W,YG⟩|W|⟨W,YG,YO,YK⟩|⟨W,YG,YO,YK⟩
        ·linarith only[o,un,A,E,C,I,R,S,V,YG]
        ·linarith only[B,K,x,d,A,E,C,O,M,I,f,S,V,W]
        ·linarith only[B,x,A,E,C,O,M,P,I,R,m,V,YG,YK]
        ·linarith only[B,x,A,E,C,O,M,P,I,R,m,V,YG,YK]
       ·rcases step53 k (107) with W|W
        ·linarith only[B,F,J,x,A,E,C,O,M,P,I,R,S,V]
        ·linarith only[B,F,J,x,yn,ya,A,E,C,O,M,P,I,f,W]
     ·rcases ubS h.q.hp (by decide) (42) with S|S
      ·linarith only[o,h.q.ha,hg,lm,P,R,S]
      ·rcases h.ueM high with ⟨V,YA⟩|V|⟨V,YA,YF,YE⟩|⟨V,YA,YF,YE⟩
       ·linarith only[I,V]
       ·linarith only[J,A,E,P,R,m,S,V]
       ·rcases ubS h.q.hp (by decide) (43) with W|W
        ·linarith only[B,x,A,E,C,O,M,P,I,R,YA,YF,YE,W]
        ·rcases ubS (show (a-a%2)%2=0 by omega) (by decide) (1) with g|g
         ·linarith only[J,ay,A,E,P,R,m,W,g]
         ·linarith only[B,J,x,A,E,C,O,M,P,I,R,YF,YE,W]
       ·rcases ubS (show (a-a%2)%2=0 by omega) (by decide) (0) with W|W
        ·linarith only[ay,YA,W]
        ·linarith only[B,J,x,A,lm,E,C,O,M,P,I,R,S,YE]
     ·linarith only[B,F,K,x,d,A,lm,E,C,O,M,I,R,f]
     ·linarith only[B,F,K,x,d,A,lm,E,C,O,M,I,R,f]
    ·rcases h.ubv high with ⟨I,R⟩|⟨I,R,m,f⟩|⟨I,R,m,f⟩|⟨I,R,m,f,YH⟩|⟨I,R,m,f,YH⟩
     ·linarith only[YN,I]
     ·linarith only[B,J,Q,d,A,U,E,C,O,M,P,n,YI,f]
     ·linarith only[o,J,U,P,n,m]
     ·linarith only[d,U,P,n,R]
     ·linarith only[d,U,P,n,R]
   ·rcases se E C with ⟨P,n⟩|P
    ·simp only at n
     rcases h.cash67 with I|⟨I,R⟩
     ·rcases h.ubv high with ⟨S,l⟩|⟨S,l,YL,YB⟩|⟨S,l,YL,YB⟩|⟨S,l,YL,YB,YQ⟩|⟨S,l,YL,YB,YQ⟩
      ·linarith only[I,S]
      ·linarith only[B,N,F,K,x,d,A,U,E,C,n,I,l,YB]
      ·linarith only[B,N,YJ,x,d,A,U,high.w5,lm,E,C,n,I,YB]
      ·linarith only[B,N,F,K,x,d,A,lm,E,C,n,I,l,YB]
      ·rcases h.vCases with V|⟨V,YA,YF,YE,YP,YT⟩
       ·linarith only[B,N,F,K,x,d,A,lm,E,C,n,I,l,YB]
       ·linarith only[d,U,l,V,YA]
     ·linarith only[B,N,F,J,av,d,A,U,lm,E,C,n,I,R]
    ·linarith only[B,N,F,K,h.pay.floor,x,av,d,A,U,lm,E,O,P]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,ubL,ubM] at y
   linarith only[N,F,J,j,s,D,Q,av,A,U,lm,la,E,YD,y]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,ubL,ubM] at y
   linarith only[N,F,J,j,s,D,Q,av,cm,A,U,lm,la,E,y]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,ubL,ubM] at y
   linarith only[N,F,J,K,j,s,D,Q,av,yn,ya,A,U,E,YD,y]
end ProximityPrize.SubmissionBinaryLower.ube.ubf
end
namespace ProximityPrize.SubmissionBinaryLower.uga.Frame
open Lean (RArray)
open FQ RationalRows ube.ubf
set_option maxRecDepth 25000
set_option maxHeartbeats 240000000
theorem LF6146 (z:Site74) (pay:∀ (d:Line53),ub6 .f 128 d → 0≤T0 128 z d):F6146 z:=by
 have h:=pay ⟨23425142,23425142,-29461597,5323573,18027136,-23350570,-807869,0,8307097,29461627,530494,4780572,-13247008,0,915508,0,319502⟩ ⟨by decide,by decide,by decide,cast76xb85k4⟩
 dsimp only [F6146,holds,coords,R6146,qval,coord]
 norm_num [Line53.total,Line53.offset] at h
 linear_combination (2:ℚ)/1*h
end ProximityPrize.SubmissionBinaryLower.uga.Frame

section
set_option maxHeartbeats 95000000
set_option maxRecDepth 7600
namespace ProximityPrize.SubmissionBinaryLower.ube.ubf
theorem jet76e214k0:JRulesB72 .e .psi 128 ⟨30501324,26876642,-38137423,5670548,20957227,-26627635,-4417271,0,4000000010,56725253,646768,1182851,-11629951,1908141,1098053,0,616551⟩ 0 422224:=by
 constructor
 ·intro k r e w a H c b v i p T u z L xT yT yW yJ h lev hb0 hz cost mix jet _ _ _
  norm_num[ubJ] at lev
  subst H
  obtain ⟨re,un,um,W,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have A:=le_max_right (T-2) 0
  have B:=h.q.hc
  have C:=h.q.he.1
  have D:=h.q.hL
  have E:=h.q.hv.1
  have G:=h.q.hr
  have J:=h.cz
  have K:=h.bi
  have M:=h.limit
  have N:=h.q.hv.2
  have R:=h.pay.pos
  have m:=h.q.hi
  have d:=h.pay.pole.1
  have YD:=h.q.he.2
  have YG:=h.so
  have YJ:=h.b0
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨x,j,Q,kz,YL,az,ar⟩:=h.noG hz
  simp only[Zero,ubq,psiSpec] at mix
  change Zero45 _ _ _ _ _ at cost
  simp only[Zero,urn,eSpec] at jet
  rcases cost with ⟨F,I,YP,n⟩|⟨F,I⟩|⟨F,I⟩|⟨F,I⟩|⟨F,I⟩
  ·have V:0≤yJ:=by clear * - jet F h;have:=h.cz;omega
   rcases uqn (mix) F (by decide) with ⟨YF,YE,YN,YO⟩|⟨YF,YE,YN,YO,Yj⟩
   ·rcases h.vCases with O|⟨O,YM,Yf,YW,YV,YU⟩
    ·rcases h.ucJ with ⟨f,s⟩|⟨f,s⟩|⟨f,s,YB,YA⟩|⟨f,s,YB,YA⟩|⟨f,s,YB,YA⟩|⟨f,s,YB,YA⟩|⟨f,s,YB,YA⟩
     ·rcases ubS h.modT (by decide) (0) with l|l
      ·linarith only[A,B,YD,m,E,K,YG,J,R,j,F,I,n,V,f,l]
      ·rcases ubS (show (a-a%2)%2=0 by omega) (by decide) (0) with S|S
       ·rcases step53 k (-1) with P|P
        ·linarith only[A,B,E,G,YJ,YG,J,R,uk,x,kz,I,n,V,l,P]
        ·linarith only[A,B,m,K,J,R,un,ue,Q,YL,F,I,n,V,O,l]
       ·linarith only[A,B,m,E,K,J,R,M,un,ya,j,Q,F,I,n,V,l,S]
     ·rcases ubS (show (a-a%2)%2=0 by omega) (by decide) (0) with l|l
      ·rcases step53 i (0) with S|S
       ·linarith only[A,B,h.q.hs,YJ,K,J,R,re,W,Q,F,I,n,V,O,f]
       ·rcases step53 k (-1) with P|P
        ·linarith only[A,B,E,G,YG,J,R,d,uk,ay,x,I,n,V,s,l,S,P]
        ·linarith only[A,B,N,G,K,J,R,W,x,F,I,n,V,f,S,P]
      ·rcases step53 i (0) with S|S
       ·rcases step53 e (0) with P|P
        ·linarith only[A,B,YJ,K,YG,J,R,M,W,ya,F,I,n,V,O,f,l,P]
        ·linarith only[A,B,YJ,K,J,R,re,W,Q,F,I,n,V,O,f,P]
       ·rcases step53 k (-1) with P|P
        ·linarith only[A,B,E,G,YJ,YG,J,R,d,uk,x,I,n,V,S,P]
        ·linarith only[A,B,N,G,K,J,R,W,x,F,I,n,V,f,S,P]
     ·linarith only[A,B,YD,m,K,J,R,W,Q,F,I,n,V,O,f,s,YB]
     ·linarith only[A,B,YD,m,K,J,R,W,Q,F,I,n,V,O,f,s,YB]
     ·linarith only[A,B,YD,m,K,J,R,W,Q,F,I,n,V,O,f,s,YB]
     ·linarith only[A,B,YD,K,J,W,x,Q,F,I,n,V,O,f,s,YB,YA]
     ·rcases ubS (show (a-a%2)%2=0 by omega) (by decide) (1) with l|l
      ·linarith only[A,B,E,K,YG,J,W,x,Q,F,I,n,V,f,s,YB,YA]
      ·linarith only[A,B,E,YJ,YG,J,W,ya,x,Q,F,I,n,V,f,s,YA,l]
    ·rcases h.neg hz with f|⟨f,s⟩
     ·linarith only[A,B,m,K,J,R,d,un,x,j,Q,kz,I,n,V,O]
     ·linarith only[A,B,C,m,K,J,R,d,un,j,F,I,n,V,O,f]
   ·linarith only[A,B,m,K,YG,R,d,un,ue,j,Q,F,I,n,YO,V]
  ·have V:-256≤yJ:=by clear * - jet F h;have:=h.cz;omega
   rcases uhz (mix) F (by decide) with ⟨YF,YE⟩|⟨YF,YE,YN⟩
   ·rcases h.cash67 with O|⟨O,YM⟩
    ·rcases h.noGPay with f|⟨f,s⟩|f
     ·linarith only[A,C,E,N,YJ,YG,az,hz.hw,F,f]
     ·linarith only[A,O,f]
     ·rcases h.ucJ with ⟨l,g⟩|⟨l,g⟩|⟨l,g,YH,o⟩|⟨l,g,YH,o⟩|⟨l,g,YH,o⟩|⟨l,g,YH,o⟩|⟨l,g,YH,o⟩
      ·linarith only[A,O,l]
      ·linarith only[A,B,D,m,K,J,M,un,W,uv,x,j,F,I,V,f,g]
      ·rcases h.ucM with S|S|S|S|⟨S,YK⟩|S|S|S
       ·linarith only[A,O,S]
       ·linarith only[A,g,S]
       ·linarith only[A,B,D,C,E,G,K,J,W,Q,F,I,V,O,YH,o,S]
       ·linarith only[A,B,D,C,E,N,G,K,J,M,W,Q,F,I,V,O,S]
       ·linarith only[A,B,D,C,N,G,K,J,M,un,W,j,Q,F,I,V,S]
       ·linarith only[A,B,D,C,E,N,G,K,J,W,Q,F,I,V,O,YH,S]
       ·rcases ubS (show (a-a%2)%2=0 by omega) (by decide) (0) with P|P
        ·linarith only[A,B,D,C,G,K,J,W,ay,x,j,Q,F,I,V,O,S,P]
        ·linarith only[A,B,D,C,E,G,K,J,M,W,x,Q,F,I,V,O,S]
       ·linarith only[A,B,D,C,E,G,K,J,M,W,x,Q,F,I,V,O,S]
      ·rcases h.ucM with S|S|S|S|⟨S,YK⟩|S|S|S
       ·linarith only[A,O,S]
       ·linarith only[A,g,S]
       ·rcases h.zero67 with P|P|P|⟨P,YC⟩|P|P|P
        ·linarith only[A,O,P]
        ·linarith only[A,g,P]
        ·linarith only[A,B,D,C,E,G,K,J,W,Q,F,I,V,O,o,S,P]
        ·linarith only[A,B,D,C,G,K,J,W,j,Q,F,I,V,O,o,S,YC]
        ·linarith only[A,B,D,G,K,J,re,W,j,Q,F,I,V,O,o,S,P]
        ·linarith only[A,B,D,C,G,K,J,W,j,Q,F,I,V,O,o,S,P]
        ·linarith only[A,B,D,G,K,J,re,W,j,Q,F,I,V,O,o,S,P]
       ·linarith only[A,B,D,C,E,G,K,J,M,W,x,Q,F,I,V,O,S]
       ·linarith only[A,B,D,C,N,G,K,J,M,un,W,j,Q,F,I,V,S]
       ·linarith only[A,B,D,N,G,K,J,re,W,j,Q,F,I,V,O,o,S]
       ·linarith only[A,B,D,C,E,N,G,K,J,M,W,Q,F,I,V,O,S]
       ·linarith only[A,B,D,C,E,G,K,J,M,W,x,Q,F,I,V,O,S]
      ·linarith only[A,B,D,C,E,G,K,J,W,x,Q,F,I,V,O,YH,o]
      ·rcases h.vCases with S|⟨S,YK,YT,YS,YR,YQ⟩
       ·rcases h.zero67 with P|P|P|⟨P,YC⟩|P|P|P
        ·linarith only[A,O,P]
        ·linarith only[A,g,P]
        ·rcases h.ucM with U|U|U|U|⟨U,YI⟩|U|U|U
         ·linarith only[A,O,U]
         ·linarith only[A,g,U]
         ·linarith only[A,B,D,C,E,G,K,J,W,Q,F,I,V,O,o,P,U]
         ·linarith only[A,B,D,C,E,N,G,K,J,M,W,Q,F,I,V,O,U]
         ·linarith only[A,B,D,E,N,G,K,J,M,W,x,Q,F,I,V,O,YI]
         ·linarith only[A,B,D,C,E,N,G,K,J,W,Q,F,I,V,O,o,U]
         ·linarith only[A,B,D,C,E,N,G,K,J,M,W,Q,F,I,V,O,U]
         ·linarith only[A,B,D,C,E,N,G,K,J,M,W,Q,F,I,V,O,U]
        ·rcases h.ucM with U|U|U|U|⟨U,YI⟩|U|U|U
         ·linarith only[A,O,U]
         ·linarith only[A,g,U]
         ·linarith only[A,B,D,G,K,J,re,W,hz.hw,F,I,V,O,S,P,YC,U]
         ·linarith only[A,B,D,C,E,N,G,K,J,M,W,Q,F,I,V,O,U]
         ·linarith only[A,B,D,K,J,M,re,W,x,Q,hz.hw,F,I,V,O,S,U]
         ·linarith only[A,B,D,C,E,N,G,K,J,W,Q,F,I,V,O,o,U]
         ·linarith only[A,B,D,C,E,N,G,K,J,M,W,Q,F,I,V,O,U]
         ·linarith only[A,B,D,C,E,N,G,K,J,M,W,Q,F,I,V,O,U]
        ·linarith only[A,B,D,C,E,N,G,K,J,W,Q,F,I,V,O,o,P]
        ·rcases h.ucM with U|U|U|U|⟨U,YI⟩|U|U|U
         ·linarith only[A,O,U]
         ·linarith only[A,g,U]
         ·linarith only[A,B,D,G,K,J,re,W,Q,F,I,V,O,o,S,P,U]
         ·linarith only[A,B,D,C,E,N,G,K,J,M,W,Q,F,I,V,O,U]
         ·linarith only[A,B,D,E,N,G,K,J,M,W,x,Q,F,I,V,O,YI]
         ·linarith only[A,B,D,C,E,N,G,K,J,W,Q,F,I,V,O,o,U]
         ·linarith only[A,B,D,C,E,N,G,K,J,M,W,Q,F,I,V,O,U]
         ·linarith only[A,B,D,C,E,N,G,K,J,M,W,Q,F,I,V,O,U]
        ·rcases h.ucM with U|U|U|U|⟨U,YI⟩|U|U|U
         ·linarith only[A,O,U]
         ·linarith only[A,g,U]
         ·linarith only[A,B,D,G,K,J,re,W,Q,F,I,V,O,o,S,P,U]
         ·linarith only[A,B,D,C,E,N,G,K,J,M,W,Q,F,I,V,O,U]
         ·linarith only[A,B,D,E,N,G,K,J,M,W,x,Q,F,I,V,O,YI]
         ·linarith only[A,B,D,C,E,N,G,K,J,W,Q,F,I,V,O,o,U]
         ·linarith only[A,B,D,C,E,N,G,K,J,M,W,Q,F,I,V,O,U]
         ·linarith only[A,B,D,C,E,N,G,K,J,M,W,Q,F,I,V,O,U]
       ·linarith only[A,B,D,C,m,K,J,d,un,j,F,I,V,f,o,S,YK]
      ·rcases h.zero67 with S|S|S|⟨S,YK⟩|S|S|S
       ·linarith only[A,O,S]
       ·linarith only[A,g,S]
       ·rcases h.ucM with P|P|P|P|⟨P,YC⟩|P|P|P
        ·linarith only[A,O,P]
        ·linarith only[A,g,P]
        ·linarith only[A,B,D,C,E,G,K,J,W,Q,F,I,V,O,o,S,P]
        ·linarith only[A,B,D,C,N,G,K,J,M,W,Q,hz.hw,F,I,V,O,P]
        ·linarith only[A,B,D,C,K,J,M,un,W,x,j,Q,hz.hw,F,I,V,YC]
        ·linarith only[A,B,D,C,K,J,un,W,x,j,Q,hz.hw,F,I,V,o,P]
        ·linarith only[A,B,D,C,K,J,M,un,W,x,j,Q,hz.hw,F,I,V,P]
        ·linarith only[A,B,D,C,K,J,M,un,W,x,j,Q,hz.hw,F,I,V,P]
       ·rcases h.ucM with P|P|P|P|⟨P,YC⟩|P|P|P
        ·linarith only[A,O,P]
        ·linarith only[A,g,P]
        ·linarith only[A,B,D,C,G,K,J,W,j,Q,F,I,V,O,o,YK,P]
        ·linarith only[A,B,D,C,K,J,M,W,x,j,Q,hz.hw,F,I,V,O,P]
        ·linarith only[A,B,D,C,G,K,J,M,W,x,Q,F,I,V,O,P,YC]
        ·linarith only[A,B,D,C,E,G,K,J,W,x,Q,F,I,V,O,o,P]
        ·linarith only[A,B,D,C,E,G,K,J,M,W,x,Q,F,I,V,O,P]
        ·linarith only[A,B,D,C,E,G,K,J,M,W,x,Q,F,I,V,O,P]
       ·linarith only[A,B,D,C,E,G,K,J,W,x,Q,F,I,V,O,o,S]
       ·rcases h.ucM with P|P|P|P|⟨P,YC⟩|P|P|P
        ·linarith only[A,O,P]
        ·linarith only[A,g,P]
        ·linarith only[A,B,D,C,G,K,J,W,j,Q,F,I,V,O,o,S,P]
        ·linarith only[A,B,D,C,K,J,M,W,x,j,Q,hz.hw,F,I,V,O,P]
        ·linarith only[A,B,D,C,E,G,K,J,M,W,x,Q,F,I,V,O,YC]
        ·linarith only[A,B,D,C,E,G,K,J,W,x,Q,F,I,V,O,o,P]
        ·linarith only[A,B,D,C,E,G,K,J,M,W,x,Q,F,I,V,O,P]
        ·linarith only[A,B,D,C,E,G,K,J,M,W,x,Q,F,I,V,O,P]
       ·rcases h.ucM with P|P|P|P|⟨P,YC⟩|P|P|P
        ·linarith only[A,O,P]
        ·linarith only[A,g,P]
        ·linarith only[A,B,D,C,G,K,J,W,j,Q,F,I,V,O,o,S,P]
        ·linarith only[A,B,D,C,K,J,M,W,x,j,Q,hz.hw,F,I,V,O,P]
        ·linarith only[A,B,D,C,E,G,K,J,M,W,x,Q,F,I,V,O,YC]
        ·linarith only[A,B,D,C,E,G,K,J,W,x,Q,F,I,V,O,o,P]
        ·linarith only[A,B,D,C,E,G,K,J,M,W,x,Q,F,I,V,O,P]
        ·linarith only[A,B,D,C,E,G,K,J,M,W,x,Q,F,I,V,O,P]
    ·linarith only[A,B,D,G,K,J,h.pay.floor,re,x,j,Q,az,hz.hw,F,I,V,YM]
   ·linarith only[A,B,D,N,G,K,h.pay.floor,rb,x,j,Q,az,hz.hw,F,I,YE,V]
  ·have V:-512≤yJ:=by clear * - jet F h;have:=h.cz;omega
   obtain ⟨YF,YE⟩:=ugc (mix) F (by decide)
   rcases h.noGPay with O|⟨O,YM⟩|O
   ·linarith only[A,C,E,N,YJ,YG,az,hz.hw,F,O]
   ·rcases h.cash67 with f|⟨f,s⟩
    ·linarith only[A,O,f]
    ·linarith only[A,B,D,N,K,J,h.pay.floor,re,x,j,Q,az,hz.hw,F,I,V,s]
   ·rcases h.ucJ with ⟨f,s⟩|⟨f,s⟩|⟨f,s,YB,YA⟩|⟨f,s,YB,YA⟩|⟨f,s,YB,YA⟩|⟨f,s,YB,YA⟩|⟨f,s,YB,YA⟩
    ·linarith only[A,B,D,N,K,J,re,x,j,Q,az,hz.hw,F,I,V,O,s]
    ·linarith only[A,B,D,m,K,J,M,un,W,uv,x,j,F,I,V,O,s]
    ·linarith only[A,B,D,C,E,N,G,K,J,M,W,Q,F,I,V,f,YA]
    ·linarith only[A,B,D,YD,E,K,J,M,un,W,x,j,Q,F,I,V,YA]
    ·linarith only[A,B,D,C,E,G,K,J,W,x,Q,F,I,V,f,YB,YA]
    ·linarith only[A,B,D,m,K,J,M,un,W,uv,x,j,F,I,V,O,YA]
    ·linarith only[A,B,D,m,K,J,M,un,W,uv,x,j,F,I,V,O,YA]
  ·have V:-512≤yJ:=by clear * - jet F h;have:=h.cz;omega
   obtain ⟨YF,YE⟩:=ugT (mix) F (by decide)
   rcases h.noGPay with O|⟨O,YM⟩|O
   ·linarith only[A,C,E,N,YJ,YG,az,hz.hw,F,O]
   ·rcases h.cash67 with f|⟨f,s⟩
    ·linarith only[A,O,f]
    ·linarith only[A,B,D,N,K,J,h.pay.floor,re,x,j,Q,az,hz.hw,F,I,V,s]
   ·linarith only[A,B,D,N,G,K,J,d,x,j,Q,az,hz.hw,F,I,V,O]
  ·have V:-512≤yJ:=by clear * - jet F h;have:=h.cz;omega
   rcases uqo (mix) F (by decide) with ⟨YF,YE,YN⟩|⟨YF,YE,YN⟩|⟨YF,YE⟩
   ·rcases ubS h.q.hp (by decide) (15) with O|O
    ·linarith only[A,E,x,YL,F,O]
    ·linarith only[A,B,D,m,K,J,R,W,uv,uk,x,kz,I,YF,V,O]
   ·linarith only[A,B,D,m,K,R,W,uv,uk,x,kz,YL,F,I,YE,V]
   ·linarith only[A,B,D,m,K,J,R,W,uv,uk,x,kz,YL,I,YF,V]
 ·intro k r e w a H G c b v i p T u z L xT yT yW yJ h lev hb0 Q f hw hf hp cost mix jet
  norm_num[ubJ] at lev
  subst H
  obtain ⟨re,un,l,o,uv,n,uk,ur,ue,s,x,ay,S,rb⟩:=h.basics
  have A:=le_max_right (T-2) 0
  have B:=h.q.hL
  have C:=h.pay.pos
  have F:=h.q.he.1
  have I:=h.pay.pole.1
  have J:=h.q.hi
  have K:=h.cz
  have O:=h.bi
  have U:=h.so
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ef,gr,her,lf⟩:=h.outside Q hw hf
  obtain ⟨cost,more⟩:=cost
  simp only[ubq,psiSpec] at mix
  have R:-512≤yJ:=by norm_num[urn,eSpec] at jet;exact jet
  rcases cost with ⟨D,E⟩|⟨D,E⟩|⟨D,E,m⟩|⟨D,E,m⟩|⟨D,E⟩
  ·rcases ulh (ucN mix hp) D (by decide) with ⟨W,j⟩|⟨W,j,YB⟩
   ·rcases hf with M|M
    ·rcases ubV hb0 (by decide) (-49) with V|V
     ·rcases ubS h.q.hp (by decide) (127) with N|N
      ·rcases h.cash67 with P|⟨P,YA⟩
       ·linarith only[A,B,h.q.he.2,h.q.hK,O,K,o,S,Q,f,lf,E,R,M,V,N,P]
       ·linarith only[A,B,h.q.he.2,O,K,h.pay.floor,un,uk,s,x,S,Q,f,E,R,M,V,N,YA]
      ·linarith only[A,B,F,J,h.q.hK,O,K,h.pay.floor,n,uk,S,Q,f,lf,E,R,V,N]
     ·rcases ubS h.q.hp (by decide) (127) with N|N
      ·linarith only[A,B,h.q.hv.2,O,K,I,h.pay.floor,un,uk,s,x,S,Q,f,E,R,M,V,N]
      ·linarith only[A,B,F,J,h.q.hK,O,K,I,h.pay.floor,n,uk,S,Q,f,E,R,V,N]
    ·linarith only[A,B,F,J,h.b0,U,K,C,I,un,n,s,x,S,Q,D,E,R,M]
   ·rcases hf with M|M
    ·linarith only[A,B,F,J,O,U,K,C,l,o,S,Q,f,E,W,R,M]
    ·linarith only[A,B,F,J,h.b0,U,K,C,I,un,n,s,x,S,Q,D,E,R,M]
  ·obtain ⟨W,j,YB⟩:=uet (ucN mix hp) D (by decide)
   rcases hf with M|M
   ·linarith only[A,B,F,J,O,U,K,C,l,o,S,Q,f,D,E,R,M]
   ·rcases h.far1 Q more D with V|V
    ·rcases ubS h.q.hp (by decide) (70) with N|N
     ·rcases step53 i (0) with P|P
      ·linarith only[A,B,h.q.hv.1,h.b0,U,K,C,I,n,s,x,S,Q,D,E,R,M,N,P]
      ·linarith only[A,B,h.q.hv.1,h.b0,U,K,C,I,n,s,x,S,Q,f,D,E,R,M,P]
     ·rcases h.cash67 with P|⟨P,YA⟩
      ·linarith only[A,B,F,J,O,U,K,C,o,S,Q,f,D,E,R,N,P]
      ·rcases h.uCases with g|⟨g,YF,YC,YE,YD⟩
       ·linarith only[A,B,F,J,O,U,K,C,S,Q,f,D,E,R,N,P,g]
       ·rcases ubS h.q.hp (by decide) (71) with d|d
        ·linarith only[A,B,h.q.hv.1,h.b0,U,K,C,uv,S,Q,f,D,E,R,M,P,YC,d]
        ·linarith only[A,B,F,J,O,U,K,C,uv,S,Q,D,E,R,P,g,d]
    ·linarith only[A,B,F,J,h.b0,U,K,C,I,un,n,s,x,S,D,E,R,M,V]
  ·rcases umh (ucN mix hp) D (by decide) with ⟨W,j,YB⟩|⟨W,j⟩
   ·linarith only[A,F,J,O,U,K,C,l,o,S,Q,f,gr,D,m,j,R]
   ·linarith only[A,B,J,O,K,h.pay.floor,l,o,uv,n,S,Q,f,hw,gr,m,W,R]
  ·obtain ⟨W,j⟩:=uqh (ucN mix hp) D (by decide)
   linarith only[A,B,J,O,K,h.pay.floor,l,o,uv,n,S,Q,f,hw,gr,D,m,R]
  ·obtain ⟨W,j⟩:=uqi (ucN mix hp) D (by decide)
   linarith only[A,B,J,O,K,h.pay.floor,l,o,uv,n,S,Q,f,hw,gr,D,E,R]
 ·intro k r e w a H G c b v i p T u z L xT yT yW yJ h lev U S hk hs hv hL hX cost mix jet logs
  norm_num[ubJ] at lev
  subst H
  obtain ⟨re,l,o,n,uv,f,uk,g,ue,j,m,ay,d,rb⟩:=h.basics
  have A:=le_max_right (T-2) 0
  have B:=h.pay.pos
  have C:=h.pay.pole.1
  have E:=h.q.he.1
  have F:=h.q.hi
  have J:=h.q.hc
  have N:=h.so
  have O:=h.cz
  have P:=h.bi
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
   rcases align75e1 eqn (lo.trans um67) eqn2 (lo.trans ur67) eqn3 ud (by decide) with ⟨⟨wx0,wx1⟩,⟨wx2,wx3⟩,Q⟩|⟨⟨wx0,wx1,wx2,wx3⟩,⟨wx4,wx5,wx6,wx7⟩,Q⟩|⟨⟨wx0,wx1,wx2,wx3⟩,⟨wx4,wx5,wx6,wx7⟩,Q⟩|⟨⟨wx0,wx1,wx2⟩,⟨wx3,wx4,wx5⟩,Q⟩
   ·rcases nu with I|I
    ·rcases h.vCases with V|⟨V,x,YC,YB,YA,s⟩
     ·linarith only[A,J,E,F,P,N,O,B,C,f,j,m,U,hs,hL,wx0,wx1,Q,I,V]
     ·linarith only[A,J,F,P,N,O,B,C,U,S,hs,hL,wx0,wx1,Q,I,V,x,s]
    ·linarith only[A,J,E,F,P,N,O,B,o,n,U,S,hs,hL,wx0,wx1,Q,I]
   ·rcases nu with I|I
    ·linarith only[A,J,E,F,P,N,O,B,C,f,j,m,U,S,hs,wx0,wx1,wx3,Q,I]
    ·linarith only[A,J,E,F,P,N,O,B,o,n,U,S,hs,wx0,wx1,wx3,Q,I]
   ·rcases nu with I|I
    ·linarith only[A,J,E,F,P,N,O,B,C,f,j,m,U,S,hs,wx0,wx1,wx3,Q,I]
    ·linarith only[A,J,E,F,P,N,O,B,o,n,U,S,hs,wx0,wx1,wx3,Q,I]
   ·rcases nu with I|I
    ·linarith only[A,J,E,F,h.q.hs,P,N,O,B,C,f,uk,hs,rv,lmu,K,wx2,Q,I]
    ·linarith only[A,J,E,F,h.q.hr,P,N,O,B,C,ue,S,hs,K,wx0,wx2,Q]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,ubL,ubM] at y
   have y2:=rest2 (by omega)
   simp only[ubq,psiSpec] at y2
   have y71:-384+3*U67≤yT:=by linarith only[y,um67]
   have w71:-256+2*U67≤yW:=by linarith only[y2,ur67]
   have Q:=rest3 (by omega)
   norm_num[urn,eSpec] at Q
   rcases nu with W|W
   ·linarith only[A,E,F,h.q.hr,P,N,O,B,C,l,f,j,m,d,hs,lmu,K,y71,Q,W]
   ·linarith only[A,E,F,P,N,O,B,C,g,d,S,hs,rv,lmu,K,y71,Q,W]
 ·intro k r e w a H G c b v i p T u z L xT yT yW yJ h lev hb0 high cost restY mainY jr jm logs ex
  norm_num[ubJ] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have A:=le_max_right (T-2) 0
  have B:=high.eq
  have D:=h.q.hc
  have E:=h.pay.pos
  have F:=h.q.he.1
  have I:=h.q.hv.1
  have M:=h.cz
  have O:=h.q.hi
  have P:=h.q.hL
  have Q:=h.bi
  have f:=high.w2
  have j:=h.pay.pole.1
  have s:=h.b0
  have l:=h.so
  have YJ:=h.q.he.2
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have hg:=high.hi
  have x:=high.src
  have hw:r+1≤w:=high.hw
  obtain ⟨lm,la,lb⟩:=h.peak high
  obtain ⟨rest,hb2,hb3,one,se⟩:=cost
  rcases h.bucket hg with J|⟨J,YK⟩|⟨J,YK⟩|⟨J,YK⟩
  ·specialize one J
   simp only[Main,Mode53.spec,ubL,ubM] at one
   have extra:=mainY J
   simp only[Main,ubq,psiSpec] at extra
   specialize jm J
   simp only[Main,urn,eSpec] at jm
   rcases one with ⟨C,N,U,d⟩|⟨C,N,U⟩|⟨C,N,U⟩|⟨C,N⟩|⟨C,N,U,d⟩|⟨C,N,U⟩|⟨C,N,U,_⟩|⟨C,N⟩
   ·have m:-512≤yJ:=by clear * - jm C;omega
    obtain ⟨YF,YI,YL,Ym⟩:=compatibleMain67x0 (extra) C (by decide)
    linarith only[A,I,h.q.hv.2,h.q.ha,s,l,hg,hw,B,C]
   ·have m:0≤yJ:=by clear * - jm C;omega
    obtain ⟨YF,YI,YL⟩:=compatibleMain67x1 (extra) C (by decide)
    linarith only[A,I,h.q.hv.2,h.q.ha,s,l,hg,hw,B,C]
   ·have m:-256≤yJ:=by clear * - jm C;omega
    obtain ⟨YF,YI,YL⟩:=uqj (extra) C (by decide)
    linarith only[A,D,I,s,l,M,E,j,av,hg,x,hw,B,la,C,N,U,m]
   ·have m:-256≤yJ:=by clear * - jm C;omega
    obtain ⟨YF,YI⟩:=uqk (extra) C (by decide)
    rcases ubS h.q.hp (by decide) (57) with S|S
    ·linarith only[A,D,P,I,s,M,E,j,un,av,hg,x,B,la,C,N,m,S]
    ·rcases h.cash67 with K|⟨K,V⟩
     ·rcases h.ueM high with ⟨R,YD⟩|R|⟨R,YD,YO,YR⟩|⟨R,YD,YO,YR⟩
      ·linarith only[A,K,R]
      ·rcases ubS (show (a-a%2)%2=0 by omega) (by decide) (0) with W|W
       ·linarith only[A,D,P,F,O,Q,M,E,ut,x,B,J,C,N,m,S,K,R]
       ·linarith only[A,ya,R,W]
      ·linarith only[A,D,P,F,O,s,l,M,E,ut,hg,x,B,C,N,m,K,YD]
      ·linarith only[A,YJ,I,h.q.hv.2,s,l,hg,hw,B,C,YO]
     ·rcases h.uCases with R|⟨R,YD,YO,YR,Yd⟩
      ·rcases ubS h.modT (by decide) (0) with W|W
       ·linarith only[A,K,R,W]
       ·linarith only[A,D,P,F,O,Q,l,M,E,x,J,C,N,m,S,R,W]
      ·linarith only[A,D,P,F,O,I,s,l,M,E,uv,hg,B,C,N,m,K,YO]
   ·have m:-512≤yJ:=by clear * - jm C;omega
    obtain ⟨YF,YI,YL,Ym⟩:=uql (extra) C (by decide)
    rcases ubS h.q.hp (by decide) (51) with S|S
    ·rcases step53 i (0) with K|K
     ·rcases step53 e (0) with R|R
      ·linarith only[A,I,h.q.ha,s,hg,B,la,C,S,K,R]
      ·rcases ubS h.q.hp (by decide) (50) with W|W
       ·linarith only[A,YJ,I,h.q.ha,s,hg,B,la,C,K,W]
       ·rcases h.cash67 with o|⟨o,YA⟩
        ·rcases h.vCases with YE|⟨YE,YT,Ys,YS,Yo,Yn⟩
         ·linarith only[A,D,s,Q,l,M,E,ut,J,C,N,d,m,R,W,o,YE]
         ·linarith only[A,YJ,hg,B,C,S,YT,YS]
        ·linarith only[A,D,s,M,E,av,hg,B,la,C,N,d,m,S,K,R,o,YA]
     ·linarith only[A,D,I,s,l,M,E,ut,av,hg,x,B,la,C,N,d,m,K]
    ·rcases ubS (show (a-a%2)%2=0 by omega) (by decide) (1) with K|K
     ·rcases ubS (show (a-a%2)%2=0 by omega) (by decide) (0) with R|R
      ·rcases h.cash67 with W|⟨W,YB⟩
       ·linarith only[A,D,F,O,Q,M,E,ut,ay,x,B,J,C,N,d,m,S,R,W]
       ·linarith only[A,D,F,O,Q,M,E,av,ay,x,B,J,C,N,d,m,S,R,YB]
      ·rcases h.cash67 with W|⟨W,YB⟩
       ·rcases step53 k (77) with o|o
        ·linarith only[A,I,s,l,ay,x,B,J,C,S,K,o]
        ·linarith only[A,D,O,Q,M,E,ut,ya,x,B,J,C,N,d,m,S,R,W,o]
       ·rcases h.uCases with o|⟨o,YA,YP,YN,Yx⟩
        ·rcases ubS h.modT (by decide) (0) with YE|YE
         ·linarith only[A,W,o,YE]
         ·rcases step53 k (77) with YG|YG
          ·linarith only[A,I,s,l,ay,x,B,J,C,S,K,YG]
          ·linarith only[A,D,F,O,Q,M,E,ya,x,J,C,N,d,m,S,R,YB,o,YG]
        ·rcases ubS h.q.hp (by decide) (52) with YE|YE
         ·rcases step53 i (0) with YG|YG
          ·rcases step53 e (0) with YM|YM
           ·linarith only[A,I,s,l,hg,B,C,YP,YE,YG,YM]
           ·linarith only[A,D,s,Q,M,E,uv,ay,B,J,N,d,YF,m,S,K,YB,o,YM]
          ·linarith only[A,D,I,Q,M,E,um,ay,x,B,J,N,d,YF,m,S,K,YB,YG]
         ·linarith only[A,D,F,O,Q,M,h.pay.floor,uv,ay,B,J,C,N,d,m,K,YB,o,YE]
     ·rcases ubS h.q.hp (by decide) (52) with R|R
      ·linarith only[A,D,I,s,l,M,E,um,ut,ya,hg,x,B,C,N,d,m,K,R]
      ·linarith only[A,D,F,O,Q,l,M,E,um,ut,x,J,C,N,d,m,R]
   ·have m:0≤yJ:=by clear * - jm C;omega
    obtain ⟨YF,YI,YL⟩:=uqm (extra) C (by decide)
    rcases ubS h.q.hp (by decide) (44) with S|S
    ·linarith only[A,D,P,I,s,M,E,j,un,av,hg,x,B,la,C,U,m,S]
    ·rcases step53 k (83) with K|K
     ·linarith only[A,D,P,I,s,l,M,E,ut,av,x,B,J,C,U,m,S,K]
     ·rcases h.cash67 with R|⟨R,YD⟩
      ·rcases h.vCases with W|⟨W,YB,YQ,YW,YV,YU⟩
       ·linarith only[A,D,P,F,O,Q,M,E,ut,yn,ya,hg,B,C,U,m,K,R,W]
       ·linarith only[A,D,P,O,Q,M,E,j,x,B,J,C,U,m,S,W,YB,YU]
      ·linarith only[A,D,P,O,Q,M,E,av,yn,ya,x,B,J,C,U,m,S,K,YD]
   ·have m:-256≤yJ:=by clear * - jm C;omega
    obtain ⟨YF,YI,YL,_⟩:=uiO (extra) C (by decide)
    rcases h.vCases with S|⟨S,YC,Yl,Yg,Yj,Yf⟩
    ·rcases h.ubv high with ⟨K,V⟩|⟨K,V,g,n⟩|⟨K,V,g,n⟩|⟨K,V,g,n,YH⟩|⟨K,V,g,n,YH⟩
     ·rcases ubS h.q.hp (by decide) (42) with R|R
      ·rcases h.cash67 with W|⟨W,YB⟩
       ·linarith only[A,K,W]
       ·linarith only[A,D,I,Q,M,h.pay.floor,av,yn,ya,x,f,lm,J,C,N,U,m,R,YB]
      ·rcases h.uCases with W|⟨W,YB,YQ,YW,YV⟩
       ·rcases h.cash67 with o|⟨o,YA⟩
        ·linarith only[A,K,o]
        ·linarith only[A,D,F,Q,M,h.pay.floor,x,B,lm,J,C,N,U,m,S,R,W,YA]
       ·rcases h.cash67 with o|⟨o,YA⟩
        ·linarith only[A,YB,o]
        ·linarith only[A,D,F,Q,M,h.pay.floor,um,x,B,lm,J,C,N,U,m,S,YQ,YA]
     ·rcases ubS h.q.hp (by decide) (42) with R|R
      ·linarith only[A,D,I,Q,M,ut,yn,ya,x,f,lm,J,C,N,U,m,K,n,R]
      ·rcases step53 p (399) with W|W
       ·rcases h.ueM high with ⟨o,YA⟩|o|⟨o,YA,YP,YN⟩|⟨o,YA,YP,YN⟩
        ·linarith only[A,YJ,un,B,J,C,K,V,R,W,YA]
        ·linarith only[A,D,I,Q,M,ut,x,B,J,C,N,U,m,K,n,R,W,o]
        ·linarith only[A,D,Q,M,ut,x,B,J,C,N,U,m,S,K,V,W,YA,YN]
        ·linarith only[A,D,Q,M,ut,B,J,C,N,U,m,S,K,V,g,W,YA,YN]
       ·rcases ubS (show (a-a%2)%2=0 by omega) (by decide) (0) with o|o
        ·linarith only[A,D,F,O,Q,M,ut,ay,B,J,C,N,U,m,S,K,R,W,o]
        ·linarith only[A,D,F,O,Q,M,ut,ya,B,J,C,N,U,m,S,K,V,W,o]
     ·linarith only[A,D,O,Q,M,ut,yn,ya,B,lm,J,C,N,U,m,S,K,V,n]
     ·linarith only[A,D,F,I,Q,M,ut,x,B,lm,J,C,N,U,m,K,V,n]
     ·linarith only[A,D,F,I,Q,M,ut,x,B,lm,J,C,N,U,m,K,V,n]
    ·rcases h.ubv high with ⟨K,V⟩|⟨K,V,g,n⟩|⟨K,V,g,n⟩|⟨K,V,g,n,YH⟩|⟨K,V,g,n,YH⟩
     ·linarith only[A,Yj,K]
     ·linarith only[A,D,O,Q,M,j,x,B,f,J,C,N,U,m,S,YC,Yf,n]
     ·linarith only[A,YJ,O,f,S,YC,g]
     ·linarith only[A,x,f,S,YC,V]
     ·linarith only[A,x,f,S,YC,V]
   ·have m:-512≤yJ:=by clear * - jm C;omega
    obtain ⟨YF,YI⟩:=ued (extra) C (by decide)
    rcases se J C with ⟨S,YC⟩|S
    ·simp only at YC
     rcases h.ubv high with ⟨K,V⟩|⟨K,V,g,n⟩|⟨K,V,g,n⟩|⟨K,V,g,n,YH⟩|⟨K,V,g,n,YH⟩
     ·rcases h.cash67 with R|⟨R,YD⟩
      ·linarith only[A,K,R]
      ·linarith only[A,D,P,F,O,Q,M,h.pay.floor,av,x,B,f,lm,J,C,YC,m,YD]
     ·linarith only[A,D,P,F,I,Q,M,ut,x,B,f,J,C,YC,m,K,V,n]
     ·linarith only[A,D,P,O,Q,M,ut,x,f,high.w5,lm,J,C,YC,m,K,V,n]
     ·linarith only[A,D,P,F,I,Q,M,ut,x,B,lm,J,C,YC,m,K,V,n]
     ·linarith only[A,D,P,F,I,Q,M,ut,x,B,lm,J,C,YC,m,K,V,n]
    ·rcases h.ubv high with ⟨K,V⟩|⟨K,V,g,n⟩|⟨K,V,g,n⟩|⟨K,V,g,n,YH⟩|⟨K,V,g,n,YH⟩
     ·rcases h.cash67 with R|⟨R,YD⟩
      ·linarith only[A,K,R]
      ·linarith only[A,D,P,F,O,Q,M,h.pay.floor,av,x,B,f,lm,J,N,S,m,YD]
     ·linarith only[A,D,P,F,O,Q,M,ut,yn,ya,x,B,lm,J,N,S,m,K,n]
     ·linarith only[A,D,P,O,Q,M,ut,x,f,high.w5,lm,J,N,S,m,K,V,n]
     ·linarith only[A,D,P,F,I,Q,M,ut,x,B,lm,J,N,S,m,K,V,n]
     ·linarith only[A,D,P,F,I,Q,M,ut,x,B,lm,J,N,S,m,K,V,n]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,ubL,ubM] at y
   have y2:=restY (by omega)
   simp only[ubq,psiSpec] at y2
   have m:=jr (by omega)
   norm_num[urn,eSpec] at m
   linarith only[A,P,F,O,s,M,E,j,av,yn,ya,x,f,lm,la,J,YK,y,m]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,ubL,ubM] at y
   have y2:=restY (by omega)
   simp only[ubq,psiSpec] at y2
   have m:=jr (by omega)
   norm_num[urn,eSpec] at m
   linarith only[A,P,F,O,s,M,E,j,av,yn,ya,cm,x,f,lm,la,J,y,m]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,ubL,ubM] at y
   have y2:=restY (by omega)
   simp only[ubq,psiSpec] at y2
   have m:=jr (by omega)
   norm_num[urn,eSpec] at m
   linarith only[A,P,F,O,s,M,E,j,av,yn,ya,x,f,lm,la,J,YK,y,m]
end ProximityPrize.SubmissionBinaryLower.ube.ubf
end
namespace ProximityPrize.SubmissionBinaryLower.uga.Frame
open Lean (RArray)
open FQ RationalRows ube.ubf
set_option maxRecDepth 25000
set_option maxHeartbeats 240000000
theorem LF6175i (z:Site74) (pay:∀ (d:Line53) (C E:ℤ),ule .e .psi 128 d C E → 0≤d.total 128 z.db (2*z.dt+z.du) (z.back+z.boost) z.dt z.x14 ((z.x18-z.x19)/2) z.x10 (z.x17+z.x15-z.x19) (z.x15-2*z.x19) (z.x4+z.x5) z.x5 z.x6 (z.x8-z.x27) z.joint z.cr z.xr z.sr+C*z.mix+E*z.JB):F6175 z:=by
 have h:=pay ⟨30501324,26876642,-38137423,5670548,20957227,-26627635,-4417271,0,4000000010,56725253,646768,1182851,-11629951,1908141,1098053,0,616551⟩ (0) (422224) ⟨by decide,by decide,by decide,jet76e214k0⟩
 dsimp only [F6175,holds,coords,R6175,qval,coord]
 norm_num [Line53.total,Line53.offset] at h
 linear_combination (2:ℚ)/1*h
end ProximityPrize.SubmissionBinaryLower.uga.Frame

section
set_option maxHeartbeats 95000000
set_option maxRecDepth 7600
namespace ProximityPrize.SubmissionBinaryLower.ube.ubf
theorem jet76db183k29:JRulesB72 .d .psi 1024 ⟨1796800322,1796800322,-1743856222,416085459,1000305845,-1416391163,-251009098,0,4000000010,4000000010,25752568,374648342,-589907756,1863738,55588527,122265,16327739⟩ 36706219 0:=by
 constructor
 ·intro k r e w a H c b v i p T u z L xT yT yW yJ h lev hb0 hz cost mix jet _ _ _
  norm_num[ubJ] at lev
  subst H
  obtain ⟨re,s,um,V,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have A:=le_max_right (T-2) 0
  have B:=h.q.hc
  have C:=h.q.hv.1
  have D:=h.q.hi
  have G:=h.q.hL
  have I:=h.q.hX
  have J:=h.cz
  have K:=h.limit
  have O:=h.pay.pos
  have Q:=h.q.he.2
  have o:=h.q.he.1
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ez,S,P,kz,YC,az,ar⟩:=h.noG hz
  simp only[Zero,ubq,psiSpec] at mix
  change Zero45 _ _ _ _ _ at cost
  rcases cost with ⟨E,F,j,f⟩|⟨E,F⟩|⟨E,F⟩|⟨E,F⟩|⟨E,F⟩
  ·rcases uqn (mix) E (by decide) with ⟨l,N,YA,x⟩|⟨l,N,YA,x,YE⟩
   ·rcases h.ucJ with ⟨M,U⟩|⟨M,U⟩|⟨M,U,n,W⟩|⟨M,U,n,W⟩|⟨M,U,n,W⟩|⟨M,U,n,W⟩|⟨M,U,n,W⟩
    ·linarith only[A,B,D,C,h.q.hs,J,O,s,S,P,E,F,j,f,x,M]
    ·rcases ubS h.q.hp (by decide) (0) with R|R
     ·rcases ubS (show (a-a%2)%2=0 by omega) (by decide) (0) with m|m
      ·linarith only[A,B,D,h.q.hs,J,O,re,s,V,S,P,E,F,j,f,x]
      ·linarith only[A,B,D,J,O,K,re,s,V,ya,S,P,E,F,j,f,x,m]
     ·linarith only[A,B,D,h.b0,h.so,J,O,V,ez,kz,E,F,j,f,x,M,R]
    ·linarith only[A,B,Q,D,J,O,V,ez,P,E,F,j,f,x,M,U,n]
    ·linarith only[A,B,Q,D,J,O,V,ez,P,E,F,j,f,x,M,U,n]
    ·linarith only[A,B,Q,D,J,O,V,ez,P,E,F,j,f,x,M,U,n]
    ·linarith only[A,B,Q,D,C,J,V,P,E,F,j,f,x,M,U,n,W]
    ·linarith only[A,B,Q,D,C,J,V,P,E,F,j,f,x,M,U,n,W]
   ·linarith only[A,B,D,C,h.q.hs,O,h.pay.pole.1,s,S,P,E,F,j,f,x,YE]
  ·rcases uhz (mix) E (by decide) with ⟨l,N⟩|⟨l,N,YA⟩
   ·rcases h.ucJ with ⟨M,U⟩|⟨M,U⟩|⟨M,U,n,W⟩|⟨M,U,n,W⟩|⟨M,U,n,W⟩|⟨M,U,n,W⟩|⟨M,U,n,W⟩
    ·linarith only[A,B,G,I,C,J,h.pay.floor,s,yn,ya,ez,S,P,hz.hw,E,F,N,U]
    ·linarith only[A,B,G,I,D,J,K,s,V,uv,rb,ez,S,E,F,N,U]
    ·linarith only[A,B,G,I,D,C,J,K,s,V,S,P,hz.hw,E,F,N,W]
    ·linarith only[A,B,G,I,Q,D,C,J,K,s,V,S,P,E,F,N,W]
    ·linarith only[A,B,G,I,D,C,J,re,V,yn,ya,P,E,F,N,M,n,W]
    ·rcases step53 p (5176) with R|R
     ·rcases h.zero67 with m|m|m|⟨m,YD⟩|m|m|m
      ·linarith only[A,M,m]
      ·linarith only[A,U,m]
      ·linarith only[A,B,G,I,o,D,C,h.q.hr,J,K,V,P,E,F,N,M,m]
      ·linarith only[A,B,G,I,o,D,C,J,K,s,V,S,P,E,F,N,YD]
      ·linarith only[A,B,G,I,D,C,J,s,V,S,P,hz.hw,E,F,N,W,m]
      ·linarith only[A,B,G,I,D,C,J,K,s,V,S,P,hz.hw,E,F,N,m]
      ·linarith only[A,B,G,I,o,D,C,h.q.hr,J,K,V,P,E,F,N,M,m]
     ·linarith only[A,B,G,I,D,C,J,s,V,S,P,hz.hw,E,F,N,R]
    ·rcases h.zero67 with R|R|R|⟨R,d⟩|R|R|R
     ·linarith only[A,M,R]
     ·linarith only[A,U,R]
     ·linarith only[A,B,G,I,o,D,C,h.q.hr,J,K,V,P,E,F,N,M,R]
     ·linarith only[A,B,G,I,D,C,J,K,s,V,S,P,hz.hw,E,F,N,d]
     ·linarith only[A,B,G,I,D,C,J,s,V,S,P,hz.hw,E,F,N,W,R]
     ·linarith only[A,B,G,I,D,C,J,K,s,V,S,P,hz.hw,E,F,N,R]
     ·linarith only[A,B,G,I,o,D,C,h.q.hr,J,K,V,P,E,F,N,M,R]
   ·linarith only[A,B,G,I,C,um,V,rb,ez,S,P,hz.hw,E,F,N,YA]
  ·obtain ⟨l,N⟩:=ugc (mix) E (by decide)
   rcases h.noGPay with M|⟨M,U⟩|M
   ·linarith only[A,o,C,h.q.hv.2,h.b0,h.so,az,hz.hw,E,M]
   ·linarith only[A,B,G,I,C,J,h.pay.floor,s,yn,ya,ez,S,P,hz.hw,E,F,N,U]
   ·rcases h.ucJ with ⟨R,d⟩|⟨R,d⟩|⟨R,d,YB,g⟩|⟨R,d,YB,g⟩|⟨R,d,YB,g⟩|⟨R,d,YB,g⟩|⟨R,d,YB,g⟩
    ·linarith only[A,B,G,I,C,J,s,ez,S,P,az,hz.hw,E,F,N,M,d]
    ·linarith only[A,B,G,I,Q,D,J,K,s,V,ez,S,E,F,N,M,d]
    ·linarith only[A,B,G,I,D,C,J,K,s,V,S,P,hz.hw,E,F,N,g]
    ·linarith only[A,B,G,I,Q,D,C,J,K,s,V,S,P,E,F,N,g]
    ·linarith only[A,B,G,I,C,J,re,s,V,ue,P,hz.hw,E,F,N,YB,g]
    ·linarith only[A,B,G,I,Q,D,J,K,s,V,ez,S,E,F,N,M,g]
    ·linarith only[A,B,G,I,Q,D,J,K,s,V,ez,S,P,E,F,N,g]
  ·obtain ⟨l,N⟩:=ugT (mix) E (by decide)
   linarith only[A,B,G,I,o,C,h.q.hv.2,J,um,V,rb,S,P,E,F,N]
  ·rcases uqo (mix) E (by decide) with ⟨l,N,YA⟩|⟨l,N,YA⟩|⟨l,N⟩
   ·linarith only[A,B,G,Q,D,J,O,V,uk,ez,kz,YC,E,F,N,YA]
   ·linarith only[A,B,G,I,Q,D,O,V,uk,ez,kz,YC,E,F,N,YA]
   ·rcases ubS h.q.hp (by decide) (255) with M|M
    ·linarith only[A,C,ez,YC,l,M]
    ·linarith only[A,B,G,I,D,h.b0,h.so,J,O,V,uk,ez,kz,YC,F,N,M]
 ·intro k r e w a H G c b v i p T u z L xT yT yW yJ h lev hb0 S V hw hf hp cost mix jet
  norm_num[ubJ] at lev
  subst H
  obtain ⟨re,g,l,W,x,f,uk,ur,ue,o,s,ay,U,rb⟩:=h.basics
  have A:=le_max_right (T-2) 0
  have B:=h.q.he.1
  have D:=h.pay.pole.1
  have E:=h.pay.pos
  have I:=h.q.hi
  have J:=h.q.hX
  have K:=h.q.hL
  have O:=h.cz
  have m:=h.so
  have n:=h.b0
  have d:=h.q.hv.1
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ef,gr,her,lf⟩:=h.outside S hw hf
  obtain ⟨cost,more⟩:=cost
  simp only[ubq,psiSpec] at mix
  rcases cost with ⟨C,F⟩|⟨C,F⟩|⟨C,F,R⟩|⟨C,F,R⟩|⟨C,F⟩
  ·rcases ulh (ucN mix hp) C (by decide) with ⟨Q,N⟩|⟨Q,N,P⟩
   ·rcases hf with M|M
    ·linarith only[A,K,J,B,I,O,E,D,h.pay.floor,g,uk,o,s,U,S,V,F,N,M]
    ·linarith only[A,K,J,B,I,d,n,m,O,E,D,f,o,s,U,S,C,F,N,M]
   ·rcases hf with M|M
    ·linarith only[A,K,J,B,I,n,m,O,E,W,x,U,S,V,F,Q,P,M]
    ·linarith only[A,K,J,B,I,n,m,O,E,W,f,o,s,U,S,V,C,F,P,M]
  ·obtain ⟨Q,N,P⟩:=uet (ucN mix hp) C (by decide)
   rcases hf with M|M
   ·linarith only[A,K,J,B,I,n,m,O,E,l,W,U,S,V,C,F,P,M]
   ·rcases h.far1 S more C with j|j
    ·linarith only[A,K,B,I,d,n,m,O,E,D,f,o,s,U,S,C,F,P,M,j]
    ·linarith only[A,K,J,B,I,d,n,m,O,E,D,f,o,s,U,C,F,P,M,j]
  ·rcases umh (ucN mix hp) C (by decide) with ⟨Q,N,P⟩|⟨Q,N⟩
   ·linarith only[A,J,B,I,n,m,O,E,W,x,U,S,V,gr,C,R,N,P]
   ·linarith only[A,K,J,B,I,O,D,h.pay.floor,W,f,U,S,V,hw,gr,R,Q,N]
  ·obtain ⟨Q,N⟩:=uqh (ucN mix hp) C (by decide)
   linarith only[A,K,J,B,I,O,D,h.pay.floor,W,f,U,S,V,hw,gr,C,R,N]
  ·obtain ⟨Q,N⟩:=uqi (ucN mix hp) C (by decide)
   linarith only[A,K,J,B,I,O,D,h.pay.floor,W,f,U,S,V,hw,gr,C,F,N]
 ·intro k r e w a H G c b v i p T u z L xT yT yW yJ h lev S P hk hs hv hL hX cost mix jet logs
  norm_num[ubJ] at lev
  subst H
  obtain ⟨re,l,n,j,g,m,d,s,ue,W,f,ay,x,rb⟩:=h.basics
  have A:=le_max_right (T-2) 0
  have B:=h.pay.pos
  have C:=h.q.he.1
  have D:=h.pay.pole.1
  have E:=h.q.hi
  have I:=h.q.hc
  have K:=h.cz
  have N:=h.so
  have O:=h.b0
  have Q:=h.q.hv.1
  have o:=h.q.hr
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have rv:2*v≤r:=by have :=h.q.hv;have :=o;by_cases t:v=1<;>[have :=hv t;skip]<;>omega
  obtain ⟨M,nu,lmu,xmu,nuq,rest,eqn⟩:=cost
  obtain ⟨R,nu2,lmu2,xmu2,nuq2,rest2,eqn2⟩:=mix
  obtain ⟨U67,nu,lmu,xmu,nuq,um67,ur67⟩:=uq7 nu lmu xmu nuq nu2 lmu2 xmu2 nuq2
  rcases h.step S with J|J
  ·specialize eqn J
   simp only[Mode53.spec,ubL,ubM] at eqn
   specialize eqn2 J
   simp only[ubq,psiSpec] at eqn2
   rcases uz3 eqn eqn2 um67 ur67 (by decide) with ⟨⟨wx0,wx1⟩,⟨wx2,wx3⟩⟩|⟨⟨wx0,wx1,wx2,wx3⟩,⟨wx4,wx5,wx6,wx7⟩⟩|⟨⟨wx0,wx1,wx2,wx3⟩,⟨wx4,wx5,wx6,wx7⟩⟩|⟨⟨wx0,wx1,wx2⟩,⟨wx3,wx4,wx5⟩⟩
   ·rcases nu with F|F
    ·rcases ubS h.q.hp (by decide) (537) with U|U
     ·linarith only[A,I,Q,O,N,K,B,D,m,W,f,S,P,hs,hL,hX,wx0,wx1,wx3,F,U]
     ·linarith only[A,I,C,E,O,N,K,B,j,m,P,hs,hL,hX,J,wx0,wx1,wx3,F,U]
    ·linarith only[A,I,C,E,O,N,K,B,n,j,S,P,hs,hL,hX,wx0,wx1,wx3,F]
   ·rcases nu with F|F
    ·linarith only[A,I,C,E,Q,O,N,K,B,D,m,W,f,S,hs,wx0,wx1,wx2,wx3,wx7,F]
    ·linarith only[A,I,C,E,O,N,K,B,n,j,S,P,hs,wx0,wx1,wx2,wx3,wx7,F]
   ·rcases nu with F|F
    ·linarith only[A,I,C,E,Q,O,N,K,B,D,m,W,f,S,hs,wx0,wx1,wx2,wx3,wx7,F]
    ·linarith only[A,I,C,E,O,N,K,B,n,j,S,P,hs,wx0,wx1,wx2,wx3,wx7,F]
   ·rcases nu with F|F
    ·linarith only[A,I,C,E,o,O,N,K,B,D,s,W,f,P,hk,lmu,xmu,J,wx2,wx5,F]
    ·linarith only[A,I,C,E,o,h.q.hs,K,B,D,s,P,hs,J,wx0,wx1,wx2,wx5]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,ubL,ubM] at y
   have y2:=rest2 (by omega)
   simp only[ubq,psiSpec] at y2
   have y71:-3072+3*U67≤yT:=by linarith only[y,um67]
   have w71:-2048+2*U67≤yW:=by linarith only[y2,ur67]
   rcases nu with V|V
   ·linarith only[A,C,E,Q,O,N,K,B,D,m,W,f,x,hk,hL,hX,lmu,J,y71,w71,V]
   ·linarith only[A,C,E,o,h.q.hK,K,B,j,d,x,P,hs,lmu,xmu,J,y71,w71,V]
 ·intro k r e w a H G c b v i p T u z L xT yT yW yJ h lev hb0 high cost restY mainY jr jm logs ex
  norm_num[ubJ] at lev
  subst H
  obtain ⟨re,un,um,d,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have A:=le_max_right (T-2) 0
  have B:=high.eq
  have C:=h.q.he.1
  have D:=h.q.hX
  have F:=h.q.hc
  have I:=h.q.hv.1
  have J:=h.pay.pos
  have M:=h.q.hi
  have N:=h.q.hL
  have P:=h.cz
  have R:=high.w2
  have W:=h.pay.pole.1
  have o:=h.b0
  have x:=h.so
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have hg:=high.hi
  have s:=high.src
  have hw:r+1≤w:=high.hw
  obtain ⟨lm,la,lb⟩:=h.peak high
  obtain ⟨rest,hb2,hb3,one,se⟩:=cost
  rcases h.bucket hg with K|⟨K,YD⟩|⟨K,YD⟩|⟨K,YD⟩
  ·specialize one K
   simp only[Main,Mode53.spec,ubL,ubM] at one
   have extra:=mainY K
   simp only[Main,ubq,psiSpec] at extra
   rcases one with ⟨E,O,U,YF⟩|⟨E,O,U⟩|⟨E,O,U⟩|⟨E,O⟩|⟨E,O,U,YF⟩|⟨E,O,U⟩|⟨E,O,U,_⟩|⟨E,O⟩
   ·obtain ⟨YB,m,j,YM⟩:=compatibleMain67x0 (extra) E (by decide)
    linarith only[A,I,h.q.hv.2,h.q.ha,o,x,hg,hw,B,E]
   ·obtain ⟨YB,m,j⟩:=compatibleMain67x1 (extra) E (by decide)
    linarith only[A,I,h.q.hv.2,h.q.ha,o,x,hg,hw,B,E]
   ·obtain ⟨YB,m,j⟩:=uqj (extra) E (by decide)
    linarith only[A,F,D,I,o,x,P,J,d,av,hg,s,hw,B,la,E,O,U,j]
   ·have ineq:=ex rfl rfl K E
    obtain ⟨YB,m⟩:=uqk (extra) E (by decide)
    rcases ubS h.q.hp (by decide) (460) with S|S
    ·linarith only[A,F,N,D,I,o,P,J,W,un,av,hg,s,B,la,E,O,ineq,S]
    ·rcases step53 k (563) with Q|Q
     ·linarith only[A,F,N,D,I,o,x,P,J,d,av,s,B,K,E,O,ineq,S,Q]
     ·linarith only[A,F,N,D,C,M,P,J,W,av,yn,ya,hg,s,B,E,O,ineq,Q]
   ·obtain ⟨YB,m,j,YM⟩:=uql (extra) E (by decide)
    rcases ubS h.q.hp (by decide) (409) with S|S
    ·linarith only[A,F,I,o,x,P,J,W,un,av,hg,s,B,E,O,U,YF,YM,S]
    ·linarith only[A,F,C,M,o,x,P,J,d,av,s,B,K,E,O,U,YF,YM,S]
   ·obtain ⟨YB,m,j⟩:=uqm (extra) E (by decide)
    rcases ubS h.q.hp (by decide) (358) with S|S
    ·linarith only[A,F,N,I,o,x,P,J,W,un,av,hg,s,B,E,O,U,j,S]
    ·rcases ubS (show (a-a%2)%2=0 by omega) (by decide) (0) with Q|Q
     ·linarith only[A,F,N,C,M,P,J,d,av,ay,s,B,K,E,O,U,j,S,Q]
     ·linarith only[A,F,N,C,M,o,x,P,J,d,av,ya,hg,s,B,E,O,U,j,Q]
   ·obtain ⟨YB,m,j,_⟩:=uiO (extra) E (by decide)
    rcases h.ubv high with ⟨S,f⟩|⟨S,f,YH,YA⟩|⟨S,f,YH,YA⟩|⟨S,f,YH,YA,YP⟩|⟨S,f,YH,YA,YP⟩
    ·linarith only[A,F,D,C,M,P,h.pay.floor,av,s,B,R,lm,K,E,O,U,j,f]
    ·rcases ubS h.q.hp (by decide) (341) with Q|Q
     ·linarith only[A,F,D,I,P,d,yn,ya,hg,s,B,R,E,O,U,j,S,YA,Q]
     ·rcases h.ueM high with ⟨YE,YL⟩|YE|⟨YE,YL,YO,YK⟩|⟨YE,YL,YO,YK⟩
      ·linarith only[A,S,YE]
      ·linarith only[A,F,D,C,M,P,d,s,B,K,E,O,U,j,S,YA,Q,YE]
      ·rcases ubS (show (a-a%2)%2=0 by omega) (by decide) (0) with YJ|YJ
       ·linarith only[A,ay,YL,YJ]
       ·linarith only[A,F,D,M,P,d,ya,s,B,K,E,O,U,j,S,f,Q,YK,YJ]
      ·linarith only[A,F,D,M,P,d,s,B,K,E,O,U,j,S,f,Q,YO,YK]
    ·rcases h.vCases with Q|⟨Q,V,l,n,YG,YR⟩
     ·linarith only[A,F,D,M,P,d,yn,ya,B,lm,K,E,O,U,j,S,f,YA,Q]
     ·linarith only[A,h.q.he.2,M,R,YH,Q,V]
    ·linarith only[A,F,D,C,I,P,d,s,B,lm,K,E,O,U,j,S,f,YA]
    ·linarith only[A,F,D,C,I,P,d,s,B,lm,K,E,O,U,j,S,f,YA]
   ·obtain ⟨YB,m⟩:=ued (extra) E (by decide)
    rcases se K E with ⟨S,f⟩|S
    ·simp only at f
     rcases h.ubv high with ⟨Q,V⟩|⟨Q,V,l,n⟩|⟨Q,V,l,n⟩|⟨Q,V,l,n,YG⟩|⟨Q,V,l,n,YG⟩
     ·linarith only[A,F,N,D,C,M,P,h.pay.floor,av,s,B,R,lm,K,E,m,f,V]
     ·linarith only[A,F,N,D,C,M,I,P,d,B,R,K,E,m,f,Q,V,n]
     ·linarith only[A,F,N,D,M,P,d,s,R,high.w5,lm,K,E,m,f,Q,V,n]
     ·linarith only[A,F,N,D,C,I,P,d,s,B,lm,K,E,m,f,Q,V,n]
     ·linarith only[A,F,N,D,C,I,P,d,s,B,lm,K,E,m,f,Q,V,n]
    ·rcases h.ubv high with ⟨Q,V⟩|⟨Q,V,l,n⟩|⟨Q,V,l,n⟩|⟨Q,V,l,n,YG⟩|⟨Q,V,l,n,YG⟩
     ·linarith only[A,F,N,D,C,M,P,h.pay.floor,av,s,B,R,lm,K,O,m,S,V]
     ·linarith only[A,F,N,D,C,M,I,P,d,B,R,K,O,m,S,Q,V,n]
     ·linarith only[A,F,N,D,M,P,d,s,R,high.w5,lm,K,O,m,S,Q,V,n]
     ·linarith only[A,F,N,D,C,I,P,d,s,B,lm,K,O,m,S,Q,V,n]
     ·linarith only[A,F,N,D,C,I,P,d,s,B,lm,K,O,m,S,Q,V,n]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,ubL,ubM] at y
   have y2:=restY (by omega)
   simp only[ubq,psiSpec] at y2
   linarith only[A,N,D,C,M,I,o,P,J,W,d,av,B,R,la,K,YD,y,y2]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,ubL,ubM] at y
   have y2:=restY (by omega)
   simp only[ubq,psiSpec] at y2
   rcases h.ubv high with ⟨g,YC⟩|⟨g,YC,YI,YN⟩|⟨g,YC,YI,YN⟩|⟨g,YC,YI,YN,YQ⟩|⟨g,YC,YI,YN,YQ⟩
   ·linarith only[A,N,D,C,M,o,x,P,J,un,av,cm,s,R,lm,K,y,y2,g]
   ·linarith only[A,N,D,C,M,I,o,x,P,J,d,yn,ya,cm,B,R,K,y,y2,g]
   ·linarith only[A,N,D,M,o,x,P,J,d,cm,B,R,la,K,y,y2,g,YC,YI]
   ·linarith only[A,N,D,C,M,o,x,P,J,d,cm,s,B,lm,K,y,y2,g,YC]
   ·linarith only[A,N,D,C,M,o,x,P,J,d,cm,s,B,lm,K,y,y2,g,YC]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,ubL,ubM] at y
   have y2:=restY (by omega)
   simp only[ubq,psiSpec] at y2
   linarith only[A,N,D,C,M,I,o,x,P,J,W,av,yn,ya,B,R,K,YD,y,y2]
end ProximityPrize.SubmissionBinaryLower.ube.ubf
end
namespace ProximityPrize.SubmissionBinaryLower.uga.Frame
open Lean (RArray)
open FQ RationalRows ube.ubf
set_option maxRecDepth 25000
set_option maxHeartbeats 240000000
theorem LF6224 (z:Site74) (J:ℚ) (b:J+2048≤(2*(z.x18-z.x19)+(z.x15-2*z.x19))) (pay:∀ (d:Line53) (C E:ℤ),ule .d .psi 1024 d C E → 0≤d.total 1024 z.db (2*z.dt+z.du) (z.back+z.boost) z.dt z.x14 ((z.x18-z.x19)/2) z.x10 (z.x17+z.x15-z.x19) (z.x15-2*z.x19) (z.x4+z.x5) z.x5 z.x6 (z.x8-z.x27) z.joint z.cr z.xr z.sr+C*z.mix+E*J):F6224 z:=by
 have h:=pay ⟨1796800322,1796800322,-1743856222,416085459,1000305845,-1416391163,-251009098,0,4000000010,4000000010,25752568,374648342,-589907756,1863738,55588527,122265,16327739⟩ (36706219) (0) ⟨by decide,by decide,by decide,jet76db183k29⟩
 dsimp only [F6224,holds,coords,R6224,qval,coord]
 norm_num [Line53.total,Line53.offset] at h
 linear_combination (4:ℚ)/2*h + (0:ℚ)/2*b
end ProximityPrize.SubmissionBinaryLower.uga.Frame

section
set_option maxHeartbeats 95000000
set_option maxRecDepth 7600
namespace ProximityPrize.SubmissionBinaryLower.ube.ubf
theorem cast76xb17k20:Rules53 .a 256 ⟨74042434,74042434,-72919425,20257549,39043530,-44587617,1199557,0,4000000010,158930478,952898,20121512,-36444718,11654292,1978936,0,1901939⟩:=by
 constructor
 ·intro k r e w a H c b v i p T u z L xT yT h lev hb0 hz cost
  norm_num[ubJ] at lev
  subst H
  obtain ⟨re,o,um,U,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have A:=h.q.hc
  have D:=h.q.hi
  have E:=h.pay.pos
  have F:=h.q.hL
  have G:=h.cz
  have I:=h.q.he.1
  have K:=h.q.hv.1
  have N:=h.limit
  have Q:=h.q.hr
  have f:=h.q.hv.2
  have j:=h.q.he.2
  have n:=h.pay.pole.1
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨g,M,J,kz,YB,az,ar⟩:=h.noG hz
  simp only[Mode53.zero,Zero,Mode53.spec] at cost
  rcases cost with ⟨B,C,W,O⟩|⟨B,C,W,O,YD⟩|⟨B,C⟩|⟨B,C,W⟩|⟨B,C⟩|⟨B,C,W⟩|⟨B,C,W⟩|⟨B,C⟩
  ·rcases h.ucJ with ⟨S,V⟩|⟨S,V⟩|⟨S,V,x,l⟩|⟨S,V,x,l⟩|⟨S,V,x,l⟩|⟨S,V,x,l⟩|⟨S,V,x,l⟩
   ·linarith only[A,D,K,G,E,o,uk,M,J,B,C,O,S]
   ·rcases ubS h.q.hp (by decide) (0) with d|d
    ·rcases h.noGPay with R|⟨R,m⟩|R
     ·rcases ubS (show (a-a%2)%2=0 by omega) (by decide) (0) with P|P
      ·rcases step53 i (0) with YC|YC
       ·linarith only[A,Q,h.b0,h.bi,G,E,re,o,U,M,J,B,C,O]
       ·linarith only[A,f,Q,G,E,n,g,M,hz.hw,B,C,O,YC]
      ·linarith only[A,D,G,E,N,re,o,U,ya,M,J,B,C,O,P]
     ·linarith only[S,R]
     ·rcases ubS (show (a-a%2)%2=0 by omega) (by decide) (0) with P|P
      ·linarith only[A,D,h.q.hs,G,E,re,o,U,M,J,B,C,O]
      ·linarith only[A,D,G,E,N,re,o,U,ya,M,J,B,C,O,P]
    ·linarith only[A,D,G,E,o,U,g,M,kz,B,C,O,d]
   ·linarith only[A,D,G,E,o,U,g,M,J,B,C,O,V,x]
   ·linarith only[A,D,G,E,o,U,g,M,J,B,C,O,V,x]
   ·linarith only[A,D,G,E,o,U,g,M,J,B,C,O,V,x]
   ·linarith only[A,D,G,o,U,g,M,J,B,C,O,V,x,l]
   ·linarith only[A,j,D,G,U,g,J,B,C,O,S,V,x,l]
  ·linarith only[A,D,E,n,o,uk,ue,M,J,B,C,O,YD]
  ·rcases ubS (show (a-a%2)%2=0 by omega) (by decide) (128) with S|S
   ·rcases h.noGPay with d|⟨d,YF⟩|d
    ·linarith only[I,K,f,ay,az,hz.hw,B,S,d]
    ·linarith only[A,F,I,K,f,Q,G,av,M,J,B,C,d,YF]
    ·rcases h.ucJ with ⟨R,m⟩|⟨R,m⟩|⟨R,m,YA,s⟩|⟨R,m,YA,s⟩|⟨R,m,YA,s⟩|⟨R,m,YA,s⟩|⟨R,m,YA,s⟩
     ·linarith only[A,F,I,K,f,Q,G,av,M,J,B,C,R,m]
     ·linarith only[A,F,j,D,G,N,o,U,g,M,B,C,d,m]
     ·linarith only[A,F,D,Q,G,N,re,U,J,hz.hw,B,C,R,s]
     ·linarith only[A,F,D,K,Q,G,N,o,U,M,J,B,C,s]
     ·linarith only[A,F,I,D,K,Q,h.q.ha,G,U,J,B,C,R,s]
     ·rcases h.zero67 with P|P|P|⟨P,YE⟩|P|P|P
      ·linarith only[R,P]
      ·linarith only[m,P]
      ·linarith only[A,F,I,D,K,G,N,o,U,M,J,B,C,P]
      ·linarith only[A,F,I,D,K,G,N,o,U,M,J,B,C,YE]
      ·linarith only[A,F,I,D,Q,G,o,U,M,J,B,C,s,P]
      ·linarith only[A,F,I,D,Q,G,N,o,U,M,J,B,C,P]
      ·linarith only[A,F,I,D,Q,G,N,o,U,M,J,B,C,P]
     ·linarith only[A,F,D,G,N,re,o,U,g,M,J,B,C,s]
   ·linarith only[A,F,j,D,G,h.pay.floor,N,U,uv,ya,g,J,B,C,S]
  ·linarith only[A,F,I,K,f,n,U,rb,M,J,B,C,W]
  ·linarith only[A,F,I,K,f,G,n,U,rb,M,J,B,C]
  ·linarith only[A,F,j,D,G,E,U,uk,g,kz,YB,B,W]
  ·linarith only[A,F,j,D,E,U,uk,g,kz,YB,B,C,W]
  ·linarith only[A,F,j,D,G,E,U,uk,g,kz,YB,B,C]
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hb0 K P hw hf hp cost
  norm_num[ubJ] at lev
  subst H
  obtain ⟨o,m,V,O,f,Q,W,j,n,S,U,x,N,s⟩:=h.basics
  have C:=h.q.he.1
  have D:=h.pay.pole.1
  have E:=h.pay.pos
  have J:=h.q.hi
  have M:=h.q.hL
  have R:=h.cz
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ef,gr,her,lf⟩:=h.outside K hw hf
  simp only[Mode53.far,Mode53.spec] at cost
  rcases ucN cost hp with ⟨B,A⟩|⟨B,A,I⟩|⟨B,A,I⟩|⟨B,A⟩
  ·rcases hf with F|F
   ·linarith only[M,C,J,R,E,D,h.pay.floor,O,Q,W,N,K,P,A,F]
   ·linarith only[M,C,J,h.q.hv.1,h.b0,h.so,R,E,D,Q,S,U,N,K,B,A,F]
  ·rcases hf with F|F
   ·linarith only[M,C,J,h.b0,h.so,R,E,V,O,N,K,P,B,I,F]
   ·linarith only[M,C,J,h.q.hv.1,h.b0,h.so,R,E,D,Q,S,U,N,K,A,I,F]
  ·linarith only[C,J,h.b0,h.so,R,E,V,O,N,K,P,gr,B,A,I]
  ·linarith only[M,C,J,R,D,h.pay.floor,O,Q,N,K,P,hw,gr,B,A]
 ·intro k r e w a H G c b v i p T u z L xT yT h lev S U hk hs hv hL hX cost
  norm_num[ubJ] at lev
  subst H
  obtain ⟨re,x,d,j,m,V,g,n,l,W,f,ay,o,rb⟩:=h.basics
  have A:=h.pay.pos
  have B:=h.pay.pole.1
  have C:=h.q.he.1
  have D:=h.q.hi
  have I:=h.q.hc
  have N:=h.cz
  have Q:=h.so
  have R:=h.b0
  have s:=h.q.hv.1
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have rv:2*v≤r:=by have :=h.q.hv;have :=h.q.hr;by_cases t:v=1<;>[have :=hv t;skip]<;>omega
  obtain ⟨M,nu,lmu,xmu,nuq,rest,eqn⟩:=cost
  rcases h.step S with J|J
  ·specialize eqn J
   simp only[Mode53.spec,ubL,ubM] at eqn
   rcases eqn with ⟨F,K⟩|⟨F,K,P,O⟩|⟨F,K,P,O⟩|⟨F,K,P⟩
   ·rcases nu with E|E
    ·linarith only[I,C,D,s,R,Q,N,A,B,V,W,f,S,hs,hL,F,K,E]
    ·linarith only[I,C,D,R,Q,N,A,j,m,S,U,hk,hL,F,K,E]
   ·rcases nu with E|E
    ·linarith only[I,C,D,s,R,Q,N,A,B,V,W,f,S,hs,F,K,O,E]
    ·linarith only[I,C,D,R,Q,N,A,j,m,S,U,hk,F,K,O,E]
   ·rcases nu with E|E
    ·linarith only[I,C,D,s,R,Q,N,A,B,V,W,f,S,hs,F,K,O,E]
    ·linarith only[I,C,D,R,Q,N,A,j,m,S,U,hk,F,K,O,E]
   ·rcases nu with E|E
    ·linarith only[I,C,D,h.q.hK,R,Q,N,A,B,j,V,hs,rv,lmu,J,P,E]
    ·linarith only[I,C,D,h.q.hr,h.q.hK,N,A,B,n,U,hk,J,F,P]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,ubL,ubM] at y
   rcases nu with F|F
   ·linarith only[C,D,R,Q,N,A,B,V,n,W,f,o,U,hs,lmu,J,y,F]
   ·linarith only[C,D,h.q.hr,h.q.hK,N,A,B,n,o,U,hk,lmu,J,y,F]
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hb0 high cost
  norm_num[ubJ] at lev
  subst H
  obtain ⟨re,un,um,j,uv,d,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have A:=high.eq
  have C:=h.q.hc
  have D:=h.q.he.1
  have E:=h.q.hv.1
  have J:=h.q.hi
  have K:=h.pay.pos
  have M:=h.cz
  have P:=h.q.hL
  have R:=h.pay.pole.1
  have U:=h.b0
  have m:=h.so
  have s:=high.w2
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have hg:=high.hi
  have f:=high.src
  have hw:r+1≤w:=high.hw
  obtain ⟨l,la,lb⟩:=h.peak high
  obtain ⟨rest,hb2,hb3,one,se⟩:=cost
  rcases h.bucket hg with F|⟨F,g⟩|⟨F,g⟩|⟨F,g⟩
  ·specialize one F
   simp only[Main,Mode53.spec,ubL,ubM] at one
   rcases one with ⟨B,I,O,YE⟩|⟨B,I,O⟩|⟨B,I,O⟩|⟨B,I⟩|⟨B,I,O,YE⟩|⟨B,I,O⟩|⟨B,I,O,_⟩|⟨B,I⟩
   ·linarith only[E,h.q.hv.2,h.q.ha,U,m,hg,hw,A,B]
   ·linarith only[E,h.q.hv.2,h.q.ha,U,m,hg,hw,A,B]
   ·linarith only[C,E,U,m,M,K,R,d,yn,ya,hg,f,hw,A,B,I,O]
   ·rcases ubS h.q.hp (by decide) (115) with Q|Q
    ·linarith only[C,P,E,U,m,M,K,R,d,yn,ya,hg,f,A,B,I,Q]
    ·linarith only[C,P,D,J,U,m,M,K,j,d,f,A,F,B,I,Q]
   ·linarith only[C,D,J,E,U,M,K,R,j,d,hg,A,la,B,I,YE]
   ·rcases ubS h.q.hp (by decide) (89) with Q|Q
    ·rcases step53 i (0) with N|N
     ·linarith only[h.q.he.2,E,h.q.ha,U,hg,A,la,B,Q,N]
     ·rcases ubS h.q.hp (by decide) (88) with S|S
      ·linarith only[h.q.he.2,E,h.q.hv.2,h.q.ha,U,m,hg,A,B,S]
      ·linarith only[C,P,E,U,m,M,K,j,d,f,A,F,B,O,N,S]
    ·rcases h.ueM high with ⟨N,W⟩|N|⟨N,W,YA,n⟩|⟨N,W,YA,n⟩
     ·linarith only[C,P,D,J,U,m,M,K,d,f,A,F,B,O,Q,N]
     ·rcases ubS (show (a-a%2)%2=0 by omega) (by decide) (0) with S|S
      ·linarith only[C,P,D,J,M,K,j,d,f,A,F,B,O,Q,N]
      ·linarith only[ya,N,S]
     ·rcases ubS h.q.hp (by decide) (90) with S|S
      ·linarith only[C,P,E,U,m,M,K,j,hg,f,A,B,O,N,W,S]
      ·linarith only[C,P,D,J,U,m,M,K,j,f,F,B,O,N,S]
     ·linarith only[C,P,h.q.he.2,J,E,U,m,M,h.pay.floor,j,hg,A,B,O,N,YA]
   ·rcases h.ubv high with ⟨Q,V⟩|⟨Q,V,YD,o⟩|⟨Q,V,YD,o⟩|⟨Q,V,YD,o,YG⟩|⟨Q,V,YD,o,YG⟩
    ·linarith only[C,D,J,M,d,yn,ya,f,A,l,F,B,I,O,Q,V]
    ·rcases ubS h.q.hp (by decide) (85) with N|N
     ·linarith only[C,E,M,j,yn,ya,hg,f,A,s,B,I,O,Q,o,N]
     ·rcases h.ueM high with ⟨S,YC⟩|S|⟨S,YC,YB,x⟩|⟨S,YC,YB,x⟩
      ·linarith only[Q,S]
      ·linarith only[C,D,J,M,j,f,A,F,B,I,O,Q,o,N,S]
      ·linarith only[C,D,J,M,j,f,A,F,B,I,O,Q,V,N,x]
      ·linarith only[C,J,M,j,f,A,F,B,I,O,Q,V,N,YB,x]
    ·rcases ubS h.q.hp (by decide) (85) with N|N
     ·linarith only[C,M,un,j,d,hg,A,s,l,B,I,O,V,o,N]
     ·rcases h.ueM high with ⟨S,YC⟩|S|⟨S,YC,YB,x⟩|⟨S,YC,YB,x⟩
      ·linarith only[Q,S]
      ·linarith only[J,A,s,F,V,YD,N,S]
      ·linarith only[C,J,M,j,f,A,F,B,I,O,Q,V,N,YB,x]
      ·linarith only[C,J,M,j,f,s,high.w5,l,F,B,I,O,Q,V,x]
    ·linarith only[C,D,E,M,j,f,A,l,F,B,I,O,Q,V,o]
    ·linarith only[C,D,E,M,j,f,A,l,F,B,I,O,Q,V,o]
   ·rcases se F B with ⟨Q,V⟩|Q
    ·simp only at V
     rcases h.ubv high with ⟨N,W⟩|⟨N,W,YA,n⟩|⟨N,W,YA,n⟩|⟨N,W,YA,n,YF⟩|⟨N,W,YA,n,YF⟩
     ·linarith only[C,P,D,J,M,d,yn,ya,f,A,l,F,B,I,N,W]
     ·linarith only[C,P,D,J,E,M,j,A,s,F,B,I,N,W,n]
     ·linarith only[C,P,J,M,j,f,s,high.w5,l,F,B,I,N,W,n]
     ·linarith only[C,P,D,E,M,j,f,A,l,F,B,I,N,W,n]
     ·linarith only[C,P,D,E,M,j,f,A,l,F,B,I,N,W,n]
    ·linarith only[C,P,D,J,M,R,h.pay.floor,d,yn,ya,f,A,l,F,I,Q]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,ubL,ubM] at y
   linarith only[P,D,J,U,m,M,K,R,un,d,f,A,l,F,g,y]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,ubL,ubM] at y
   linarith only[P,D,J,U,M,K,R,un,d,cm,f,A,l,la,F,y]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,ubL,ubM] at y
   linarith only[P,D,J,U,M,K,R,d,yn,ya,f,A,l,la,F,g,y]
end ProximityPrize.SubmissionBinaryLower.ube.ubf
end
namespace ProximityPrize.SubmissionBinaryLower.uga.Frame
open Lean (RArray)
open FQ RationalRows ube.ubf
set_option maxRecDepth 25000
set_option maxHeartbeats 240000000
theorem LF6255 (z:Site74) (pay:∀ (d:Line53),ub6 .a 256 d → 0≤T0 256 z d):F6255 z:=by
 have h:=pay ⟨74042434,74042434,-72919425,20257549,39043530,-44587617,1199557,0,4000000010,158930478,952898,20121512,-36444718,11654292,1978936,0,1901939⟩ ⟨by decide,by decide,by decide,cast76xb17k20⟩
 dsimp only [F6255,holds,coords,R6255,qval,coord]
 norm_num [Line53.total,Line53.offset] at h
 linear_combination (2:ℚ)/1*h
end ProximityPrize.SubmissionBinaryLower.uga.Frame
