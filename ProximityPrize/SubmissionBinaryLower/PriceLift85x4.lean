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
theorem uCJv (z:Site74) (pay:∀ (d:Line53),ub6 .p 64 d → 0≤d.total 64 z.db (2*z.dt+z.du) z.back z.dt z.x14 ((z.x18-z.x19)/2) z.x10 (z.x17+z.x15-z.x19) (z.x15-2*z.x19) (z.x4+z.x5) z.x5 z.x6 (z.x8-z.x27) z.joint z.cr z.xr z.sr) (ha:z.x20=z.x8-z.x27):F566 z:=by
 have h:=pay ⟨100000000,66363307,-100000000,23827585,26206548,-49317352,-15482704,19672211,2830843,99351484,0,100000000,-13554156,31332,1167561,179913,1421215⟩ ⟨by decide,by decide,by decide,uDFq⟩
 change 30447503959168+((-5661686)*z.cr+(178688844*z.db+((-178415780)*z.dt+(100068266*z.du+((-198702968)*z.joint+((-2842430)*z.sr+((-23827585)*z.x10+((-30965408)*z.x14+(46221608*z.x15+((-52413096)*z.x17+(29005528*z.x18+((-173861840)*z.x19+((-39344422)*z.x20+((-200000000)*z.x4+((-132726614)*z.x5+(200000000*z.x6+((-359826)*z.xr)))))))))))))))))≤0
 rw[ha]
 norm_num [Line53.total,Line53.offset] at h
 linear_combination (2:ℚ)*h
theorem uCJw (z:Site74) (pay:∀ (d:Line53) (C:ℤ),udV .aux 64 d C → 0≤d.total 64 z.db (2*z.dt+z.du) z.back z.dt z.x14 ((z.x18-z.x19)/2) z.x10 (z.x17+z.x15-z.x19) (z.x15-2*z.x19) (z.x4+z.x5) z.x5 z.x6 (z.x8-z.x27) z.joint z.cr z.xr z.sr+C*z.mix) (ha:z.x20=z.x8-z.x27):F567 z:=by
 have h:=pay ⟨100000000,7384611,-100000000,26439918,24183242,-50582963,-8605240,3089244,11647625,100000000,0,100000000,-20442598,6263253,1004714,0,219058⟩ (1003678) ⟨by decide,by decide,by decide,uBDT⟩
 change 30458994382080+((-23295250)*z.cr+(171336636*z.db+((-166351356)*z.dt+(101246320*z.du+((-200000000)*z.joint+((-2007356)*z.mix+((-438116)*z.sr+((-26439918)*z.x10+((-17210480)*z.x14+(52799442*z.x15+((-48366484)*z.x17+(22784585*z.x18+((-176749953)*z.x19+((-6178488)*z.x20+((-200000000)*z.x4+((-14769222)*z.x5+(200000000*z.x6)))))))))))))))))≤0
 rw[ha]
 norm_num [Line53.total,Line53.offset] at h
 linear_combination (2:ℚ)*h
theorem uCJx (z:Site74) (pay:∀ (d:Line53) (C:ℤ),udV .aux 64 d C → 0≤d.total 64 z.db (2*z.dt+z.du) z.back z.dt z.x14 ((z.x18-z.x19)/2) z.x10 (z.x17+z.x15-z.x19) (z.x15-2*z.x19) (z.x4+z.x5) z.x5 z.x6 (z.x8-z.x27) z.joint z.cr z.xr z.sr+C*z.mix):F568 z:=by
 exact (le_refl (0:ℚ))
theorem uCJy (z:Site74) (pay:∀ (d:Line53) (E:ℤ),0≤d.n → 0≤d.p → 0≤d.l → RulesSp73 .p 32 d E → 0≤d.total 32 z.db (2*z.dt+z.du) z.back z.dt z.x14 ((z.x18-z.x19)/2) z.x10 (z.x17+z.x15-z.x19) (z.x15-2*z.x19) (z.x4+z.x5) z.x5 z.x6 (z.x8-z.x27) z.joint z.cr z.xr z.sr+E*z.x23):F569 z:=by
 exact (le_refl (0:ℚ))
theorem uAfp (z:Site74) (pay:∀ (d:Line53),ub6 .a 128 d → 0≤d.total 128 z.db (2*z.dt+z.du) z.back z.dt z.x14 ((z.x18-z.x19)/2) z.x10 (z.x17+z.x15-z.x19) (z.x15-2*z.x19) (z.x4+z.x5) z.x5 z.x6 (z.x8-z.x27) z.joint z.cr z.xr z.sr):F570 z:=by
 exact (le_refl (0:ℚ))
theorem uAwr (z:Site74) (pay:∀ (d:Line53),ub6 .p 128 d → 0≤d.total 128 z.db (2*z.dt+z.du) z.back z.dt z.x14 ((z.x18-z.x19)/2) z.x10 (z.x17+z.x15-z.x19) (z.x15-2*z.x19) (z.x4+z.x5) z.x5 z.x6 (z.x8-z.x27) z.joint z.cr z.xr z.sr):F571 z:=by
 have h:=pay ⟨100000000,198080,-100000000,25981963,25404597,-50643760,-18580852,0,3461473,99257200,0,100000000,-10588189,2352121,163818,1300620,1054696⟩ ⟨by decide,by decide,by decide,uDC1⟩
 change 30585998273024+((-6922946)*z.cr+(191898750*z.db+((-180806270)*z.dt+(102773120*z.du+((-198514400)*z.joint+((-2109392)*z.sr+((-25981963)*z.x10+((-37161704)*z.x14+(50478326*z.x15+((-50809194)*z.x17+(26816920*z.x18+((-178582766)*z.x19+((-200000000)*z.x4+((-396160)*z.x5+(200000000*z.x6+((-2601240)*z.xr))))))))))))))))≤0
 norm_num [Line53.total,Line53.offset] at h
 linear_combination (2:ℚ)*h
theorem uCJz (z:Site74) (pay:∀ (d:Line53),ub6 .p 128 d → 0≤d.total 128 z.db (2*z.dt+z.du) z.back z.dt z.x14 ((z.x18-z.x19)/2) z.x10 (z.x17+z.x15-z.x19) (z.x15-2*z.x19) (z.x4+z.x5) z.x5 z.x6 (z.x8-z.x27) z.joint z.cr z.xr z.sr) (ha:z.x20=z.x8-z.x27) (hz:2*z.dt+z.du=0):F572 z:=by
 exact (le_refl (0:ℚ))
theorem uCJ0 (z:Site74) (pay:∀ (d:Line53),ub6 .a 64 d → 0≤d.total 64 z.db (2*z.dt+z.du) z.back z.dt z.x14 ((z.x18-z.x19)/2) z.x10 (z.x17+z.x15-z.x19) (z.x15-2*z.x19) (z.x4+z.x5) z.x5 z.x6 (z.x8-z.x27) z.joint z.cr z.xr z.sr) (ha:z.x20=z.x8-z.x27):F573 z:=by
 exact (le_refl (0:ℚ))
theorem uCJ1 (z:Site74) (pay:∀ (d:Line53),ub6 .a 64 d → 0≤d.total 64 z.db (2*z.dt+z.du) z.back z.dt z.x14 ((z.x18-z.x19)/2) z.x10 (z.x17+z.x15-z.x19) (z.x15-2*z.x19) (z.x4+z.x5) z.x5 z.x6 (z.x8-z.x27) z.joint z.cr z.xr z.sr):F574 z:=by
 have h:=pay ⟨100000000,64267001,-100000000,28176309,22133232,-50302258,-9455873,14089766,7422350,91159150,0,100000000,-19739421,4011838,1351735,1507127,661356⟩ ⟨by decide,by decide,by decide,uBDY⟩
 change 30613657623424+((-14844700)*z.cr+(175883446*z.db+((-173407118)*z.dt+(100619082*z.du+((-182318300)*z.joint+((-1322712)*z.sr+((-28176309)*z.x10+((-18911746)*z.x14+(56338052*z.x15+((-44266464)*z.x17+(25183456*z.x18+((-182126024)*z.x19+(28179532*z.x27+((-200000000)*z.x4+((-128534002)*z.x5+(200000000*z.x6+((-28179532)*z.x8+((-3014254)*z.xr))))))))))))))))))≤0
 norm_num [Line53.total,Line53.offset] at h
 linear_combination (2:ℚ)*h
theorem uCJ2 (z:Site74) (pay:∀ (d:Line53),ub6 .f 64 d → 0≤d.total 64 z.db (2*z.dt+z.du) z.back z.dt z.x14 ((z.x18-z.x19)/2) z.x10 (z.x17+z.x15-z.x19) (z.x15-2*z.x19) (z.x4+z.x5) z.x5 z.x6 (z.x8-z.x27) z.joint z.cr z.xr z.sr) (ha:z.x20=z.x8-z.x27):F575 z:=by
 have h:=pay ⟨100000000,67990244,-100000000,22356895,27646912,-50000000,-9952924,15572710,8452131,98709984,0,100000000,-19246287,0,1286210,3799,473475⟩ ⟨by decide,by decide,by decide,uBDZ⟩
 change 30617756508416+((-16904262)*z.cr+(164627252*z.db+((-164596796)*z.dt+(100007614*z.du+((-197419968)*z.joint+((-946950)*z.sr+((-22356895)*z.x10+((-19905848)*z.x14+(44706176*z.x15+((-55293824)*z.x17+(29199211*z.x18+((-173905387)*z.x19+((-31145420)*z.x20+((-200000000)*z.x4+((-135980488)*z.x5+(200000000*z.x6+((-7598)*z.xr)))))))))))))))))≤0
 rw[ha]
 norm_num [Line53.total,Line53.offset] at h
 linear_combination (2:ℚ)*h
theorem uCJ3 (z:Site74) (pay:∀ (d:Line53),ub6 .f 64 d → 0≤d.total 64 z.db (2*z.dt+z.du) z.back z.dt z.x14 ((z.x18-z.x19)/2) z.x10 (z.x17+z.x15-z.x19) (z.x15-2*z.x19) (z.x4+z.x5) z.x5 z.x6 (z.x8-z.x27) z.joint z.cr z.xr z.sr):F576 z:=by
 exact (le_refl (0:ℚ))
theorem uCJ4 (z:Site74) (pay:∀ (d:Line53),ub6 .f 2048 d → 0≤d.total 2048 z.db (2*z.dt+z.du) z.back z.dt z.x14 ((z.x18-z.x19)/2) z.x10 (z.x17+z.x15-z.x19) (z.x15-2*z.x19) (z.x4+z.x5) z.x5 z.x6 (z.x8-z.x27) z.joint z.cr z.xr z.sr) (ha:z.x20=z.x8-z.x27):F577 z:=by
 have h:=pay ⟨100000000,51972,-100000000,23998673,28210141,-52156841,-10988656,25986,7547637,-40540133,0,100000000,-18210116,0,1371322,96748,458195⟩ ⟨by decide,by decide,by decide,uBDM⟩
 change 30622748483584+((-15095274)*z.cr+(174392286*z.db+((-156721774)*z.dt+(104417628*z.du+(81080266*z.joint+((-916390)*z.sr+((-23998673)*z.x10+((-21977312)*z.x14+(47893400*z.x15+((-56420282)*z.x17+(29198772*z.x18+((-181405854)*z.x19+((-51972)*z.x20+((-200000000)*z.x4+((-103944)*z.x5+(200000000*z.x6+((-193496)*z.xr)))))))))))))))))≤0
 rw[ha]
 norm_num [Line53.total,Line53.offset] at h
 linear_combination (2:ℚ)*h
theorem uCJ5 (z:Site74) (pay:∀ (d:Line53),ub6 .f 2048 d → 0≤d.total 2048 z.db (2*z.dt+z.du) z.back z.dt z.x14 ((z.x18-z.x19)/2) z.x10 (z.x17+z.x15-z.x19) (z.x15-2*z.x19) (z.x4+z.x5) z.x5 z.x6 (z.x8-z.x27) z.joint z.cr z.xr z.sr):F578 z:=by
 exact (le_refl (0:ℚ))
theorem uCJ6 (z:Site74) (pay:∀ (d:Line53),ub6 .f 64 d → 0≤d.total 64 z.db (2*z.dt+z.du) z.back z.dt z.x14 ((z.x18-z.x19)/2) z.x10 (z.x17+z.x15-z.x19) (z.x15-2*z.x19) (z.x4+z.x5) z.x5 z.x6 (z.x8-z.x27) z.joint z.cr z.xr z.sr):F579 z:=by
 exact (le_refl (0:ℚ))
theorem uCJ7 (z:Site74) (pay:∀ (d:Line53) (C:ℤ),udV .psi 256 d C → 0≤d.total 256 z.db (2*z.dt+z.du) z.back z.dt z.x14 ((z.x18-z.x19)/2) z.x10 (z.x17+z.x15-z.x19) (z.x15-2*z.x19) (z.x4+z.x5) z.x5 z.x6 (z.x8-z.x27) z.joint z.cr z.xr z.sr+C*z.mix):F580 z:=by
 have h:=pay ⟨65136461,63772822,-61216000,12780727,37219347,-49999925,-9718126,0,100000000,100000000,909092,100000000,-19966694,0,1899237,0,995118⟩ (569171) ⟨by decide,by decide,by decide,uDDz⟩
 change 31127762225664+((-1818184)*z.back+((-200000000)*z.cr+(144997854*z.db+((-144997262)*z.dt+(100000148*z.du+((-200000000)*z.joint+((-1138342)*z.mix+((-1990236)*z.sr+((-12780727)*z.x10+((-19436252)*z.x14+(25561156*z.x15+((-74438694)*z.x17+(29684820*z.x18+((-155245826)*z.x19+((-130272922)*z.x4+((-127545644)*z.x5+(122432000*z.x6)))))))))))))))))≤0
 norm_num [Line53.total,Line53.offset] at h
 linear_combination (2:ℚ)*h
theorem uCJ8 (z:Site74) (pay:∀ (d:Line53) (C:ℤ),udV .skip 32 d C → 0≤d.total 32 z.db (2*z.dt+z.du) z.back z.dt z.x14 ((z.x18-z.x19)/2) z.x10 (z.x17+z.x15-z.x19) (z.x15-2*z.x19) (z.x4+z.x5) z.x5 z.x6 (z.x8-z.x27) z.joint z.cr z.xr z.sr+C*z.mix):F581 z:=by
 exact (le_refl (0:ℚ))
theorem uCJ9 (z:Site74) (pay:∀ (d:Line53) (C:ℤ),udV .skip 32 d C → 0≤d.total 32 z.db (2*z.dt+z.du) z.back z.dt z.x14 ((z.x18-z.x19)/2) z.x10 (z.x17+z.x15-z.x19) (z.x15-2*z.x19) (z.x4+z.x5) z.x5 z.x6 (z.x8-z.x27) z.joint z.cr z.xr z.sr+C*z.mix) (ha:z.x20=z.x8-z.x27) (hz:2*z.dt+z.du=0):F582 z:=by
 exact (le_refl (0:ℚ))
theorem uCKA (z:Site74) (pay:∀ (d:Line53) (C:ℤ),udV .skip 64 d C → 0≤d.total 64 z.db (2*z.dt+z.du) z.back z.dt z.x14 ((z.x18-z.x19)/2) z.x10 (z.x17+z.x15-z.x19) (z.x15-2*z.x19) (z.x4+z.x5) z.x5 z.x6 (z.x8-z.x27) z.joint z.cr z.xr z.sr+C*z.mix):F583 z:=by
 have h:=pay ⟨65139364,63775727,-61212909,13077904,36938096,-50000000,-16088039,0,5399506,66301602,909591,60427028,-13928056,100,0,1513831,1043618⟩ (0) ⟨by decide,by decide,by decide,uCgT⟩
 change 31474156830720+((-1819182)*z.back+((-10799012)*z.cr+(158363886*z.db+(56002*z.dt+(100032000*z.du+((-132603204)*z.joint+((-2087236)*z.sr+((-13077904)*z.x10+((-32176078)*z.x14+(26123808*z.x15+((-73876192)*z.x17+(30015995*z.x18+((-156139803)*z.x19+((-130278728)*z.x4+((-127551454)*z.x5+(122425818*z.x6+((-3027662)*z.xr)))))))))))))))))≤0
 norm_num [Line53.total,Line53.offset] at h
 linear_combination (2:ℚ)*h
theorem uCKB (z:Site74) (pay:∀ (d:Line53) (C E:ℤ),uiA .aux 128 d C E → 0≤d.total 128 z.db (2*z.dt+z.du) z.back z.dt z.x14 ((z.x18-z.x19)/2) z.x10 (z.x17+z.x15-z.x19) (z.x15-2*z.x19) (z.x4+z.x5) z.x5 z.x6 (z.x8-z.x27) z.joint z.cr z.xr z.sr+C*z.mix+E*z.x23):F584 z:=by
 exact (le_refl (0:ℚ))
theorem uCKC (z:Site74) (pay:∀ (d:Line53) (C:ℤ),udV .psi 16 d C → 0≤d.total 16 z.db (2*z.dt+z.du) z.back z.dt z.x14 ((z.x18-z.x19)/2) z.x10 (z.x17+z.x15-z.x19) (z.x15-2*z.x19) (z.x4+z.x5) z.x5 z.x6 (z.x8-z.x27) z.joint z.cr z.xr z.sr+C*z.mix):F585 z:=by
 have h:=pay ⟨100000000,40859986,-100000000,24954745,31661005,-56201932,-15905241,0,496686,0,0,100000000,-14316940,0,1166954,0,479856⟩ (935820) ⟨by decide,by decide,by decide,uDEg⟩
 change 31690291006784+((-993372)*z.cr+(194951472*z.db+((-142025472)*z.dt+(113231500*z.du+((-1871640)*z.mix+((-959712)*z.sr+((-24954745)*z.x10+((-31810482)*z.x14+(49081854*z.x15+((-63322010)*z.x17+(30222181*z.x18+((-191707899)*z.x19+((-200000000)*z.x4+((-81719972)*z.x5+(200000000*z.x6)))))))))))))))≤0
 norm_num [Line53.total,Line53.offset] at h
 linear_combination (2:ℚ)*h
theorem uAfq (z:Site74) (pay:∀ (d:Line53),ub6 .f 128 d → 0≤d.total 128 z.db (2*z.dt+z.du) z.back z.dt z.x14 ((z.x18-z.x19)/2) z.x10 (z.x17+z.x15-z.x19) (z.x15-2*z.x19) (z.x4+z.x5) z.x5 z.x6 (z.x8-z.x27) z.joint z.cr z.xr z.sr):F586 z:=by
 have h:=pay ⟨100000000,100000000,-100000000,6518002,93467957,-99929795,6489920,0,29046041,99943836,3944592,5779356,-68405384,0,4998829,0,1641751⟩ ⟨by decide,by decide,by decide,uDDX⟩
 change 32462174639744+((-3944592)*z.back+((-29046041)*z.cr+(100014041*z.db+(288371083*z.dt+(99985959*z.du+((-99943836)*z.joint+((-1641751)*z.sr+((-3259001)*z.x10+(6489920*z.x14+(6461838*z.x15+((-93467957)*z.x17+(30957732*z.x18+((-137349365)*z.x19+((-100000000)*z.x4+((-100000000)*z.x5+(100000000*z.x6))))))))))))))))≤0
 norm_num [Line53.total,Line53.offset] at h
 linear_combination (1:ℚ)*h
theorem uAfr (z:Site74) (pay:∀ (d:Line53),ub6 .f 32 d → 0≤d.total 32 z.db (2*z.dt+z.du) z.back z.dt z.x14 ((z.x18-z.x19)/2) z.x10 (z.x17+z.x15-z.x19) (z.x15-2*z.x19) (z.x4+z.x5) z.x5 z.x6 (z.x8-z.x27) z.joint z.cr z.xr z.sr):F587 z:=by
 exact (le_refl (0:ℚ))
theorem uCKD (z:Site74) (pay:∀ (d:Line53) (C:ℤ),udV .skip 32 d C → 0≤d.total 32 z.db (2*z.dt+z.du) z.back z.dt z.x14 ((z.x18-z.x19)/2) z.x10 (z.x17+z.x15-z.x19) (z.x15-2*z.x19) (z.x4+z.x5) z.x5 z.x6 (z.x8-z.x27) z.joint z.cr z.xr z.sr+C*z.mix) (ha:z.x20=z.x8-z.x27):F588 z:=by
 have h:=pay ⟨100000000,72391,-100000000,51876138,60228899,-3373106,-42984095,3850827,6428227,-31002930,0,100000000,-19426828,60735,320519,1925413,1446670⟩ (0) ⟨by decide,by decide,by decide,uBDI⟩
 change 32721308254432+((-6428227)*z.cr+(206965270*z.db+(41454878*z.dt+(112105037*z.du+(31002930*z.joint+((-1446670)*z.sr+((-25938069)*z.x10+((-42984095)*z.x14+((-56855793)*z.x15+((-60228899)*z.x17+(31175094*z.x18+(22307593*z.x19+((-3850827)*z.x20+((-100000000)*z.x4+((-72391)*z.x5+(100000000*z.x6+((-1925413)*z.xr)))))))))))))))))≤0
 rw[ha]
 norm_num [Line53.total,Line53.offset] at h
 linear_combination (1:ℚ)*h
theorem uAws (z:Site74) (pay:∀ (d:Line53) (C:ℤ),udV .skip 32 d C → 0≤d.total 32 z.db (2*z.dt+z.du) z.back z.dt z.x14 ((z.x18-z.x19)/2) z.x10 (z.x17+z.x15-z.x19) (z.x15-2*z.x19) (z.x4+z.x5) z.x5 z.x6 (z.x8-z.x27) z.joint z.cr z.xr z.sr+C*z.mix):F589 z:=by
 have h:=pay ⟨100000000,72391,-100000000,51876138,60228899,-3373106,-42984095,3850827,6428227,-31002930,0,100000000,-19426828,60735,320519,1925413,1446670⟩ (0) ⟨by decide,by decide,by decide,uBDI⟩
 change 32721308254432+((-6428227)*z.cr+(206965270*z.db+(41454878*z.dt+(112105037*z.du+(31002930*z.joint+((-1446670)*z.sr+((-25938069)*z.x10+((-42984095)*z.x14+((-56855793)*z.x15+((-60228899)*z.x17+(31175094*z.x18+(22307593*z.x19+(3850827*z.x27+((-100000000)*z.x4+((-72391)*z.x5+(100000000*z.x6+((-3850827)*z.x8+((-1925413)*z.xr))))))))))))))))))≤0
 norm_num [Line53.total,Line53.offset] at h
 linear_combination (1:ℚ)*h
theorem uAwt (z:Site74) (pay:∀ (d:Line53),ub6 .even 128 d → 0≤d.total 128 z.db (2*z.dt+z.du) z.back z.dt z.x14 ((z.x18-z.x19)/2) z.x10 (z.x17+z.x15-z.x19) (z.x15-2*z.x19) (z.x4+z.x5) z.x5 z.x6 (z.x8-z.x27) z.joint z.cr z.xr z.sr):F590 z:=by
 have h:=pay ⟨59791581,55231475,-64445593,22346732,29966911,-52296241,-31522997,1083253,10741052,100000000,1067278,-549563,17402,0,0,0,0⟩ ⟨by decide,by decide,by decide,⟨by decide,by decide,uDDN⟩⟩
 change 33036010782720+((-2134556)*z.back+((-21482104)*z.cr+(212366744*z.db+(208340652*z.dt+(104627286*z.du+((-200000000)*z.joint+((-22346732)*z.x10+((-63045994)*z.x14+(44658660*z.x15+((-59933822)*z.x17+(31505595*z.x18+((-180756737)*z.x19+(2166506*z.x27+((-119583162)*z.x4+((-110462950)*z.x5+(128891186*z.x6+((-2166506)*z.x8)))))))))))))))))≤0
 norm_num [Line53.total,Line53.offset] at h
 linear_combination (2:ℚ)*h
theorem uCKE (z:Site74) (pay:∀ (d:Line53),ub6 .f 32 d → 0≤d.total 32 z.db (2*z.dt+z.du) z.back z.dt z.x14 ((z.x18-z.x19)/2) z.x10 (z.x17+z.x15-z.x19) (z.x15-2*z.x19) (z.x4+z.x5) z.x5 z.x6 (z.x8-z.x27) z.joint z.cr z.xr z.sr):F591 z:=by
 exact (le_refl (0:ℚ))
theorem uCKF (z:Site74) (pay:∀ (d:Line53),ub6 .f 32 d → 0≤d.total 32 z.db (2*z.dt+z.du) z.back z.dt z.x14 ((z.x18-z.x19)/2) z.x10 (z.x17+z.x15-z.x19) (z.x15-2*z.x19) (z.x4+z.x5) z.x5 z.x6 (z.x8-z.x27) z.joint z.cr z.xr z.sr) (ha:z.x20=z.x8-z.x27) (hz:2*z.dt+z.du=0):F592 z:=by
 exact (le_refl (0:ℚ))
theorem uCKG (z:Site74) (pay:∀ (d:Line53) (E:ℤ),0≤d.n → 0≤d.p → 0≤d.l → RulesSp73 .a 128 d E → 0≤d.total 128 z.db (2*z.dt+z.du) z.back z.dt z.x14 ((z.x18-z.x19)/2) z.x10 (z.x17+z.x15-z.x19) (z.x15-2*z.x19) (z.x4+z.x5) z.x5 z.x6 (z.x8-z.x27) z.joint z.cr z.xr z.sr+E*z.x23) (ha:z.x20=z.x8-z.x27):F593 z:=by
 have h:=pay ⟨100000000,100000000,-100000000,25271515,24760803,-50000000,-8088722,1952683,3208911,-100000000,0,100000000,-23498557,1952683,4827088,88436,293978⟩ (74508716) (by decide) (by decide) (by decide) uDDH
 change 33122898399232+((-6417822)*z.cr+(166785110*z.db+((-166526566)*z.dt+(100064636*z.du+(200000000*z.joint+((-587956)*z.sr+((-25271515)*z.x10+((-16177444)*z.x14+(50478394*z.x15+((-49521606)*z.x17+(29634596*z.x18+((-180112990)*z.x19+((-3905366)*z.x20+((-149017432)*z.x23+((-200000000)*z.x4+((-200000000)*z.x5+(200000000*z.x6+((-176872)*z.xr))))))))))))))))))≤0
 rw[ha]
 norm_num [Line53.total,Line53.offset] at h
 linear_combination (2:ℚ)*h
theorem uCKH (z:Site74) (pay:∀ (d:Line53),ub6 .even 32 d → 0≤d.total 32 z.db (2*z.dt+z.du) z.back z.dt z.x14 ((z.x18-z.x19)/2) z.x10 (z.x17+z.x15-z.x19) (z.x15-2*z.x19) (z.x4+z.x5) z.x5 z.x6 (z.x8-z.x27) z.joint z.cr z.xr z.sr):F594 z:=by
 have h:=pay ⟨201320523,140648635,-145932044,65099940,44360373,-14895780,-63257000,10235403,17063686,2000,0,6000,6000,0,0,0,0⟩ ⟨by decide,by decide,by decide,⟨by decide,by decide,uBSj⟩⟩
 change 33161740288000+((-17063686)*z.cr+(237817253*z.db+(200011999*z.dt+(109460313*z.du+((-2000)*z.joint+((-32549970)*z.x10+((-63257000)*z.x14+((-29464593)*z.x15+((-44360373)*z.x17+(31625500*z.x18+((-17056687)*z.x19+(10235403*z.x27+((-201320523)*z.x4+((-140648635)*z.x5+(145932044*z.x6+((-10235403)*z.x8))))))))))))))))≤0
 norm_num [Line53.total,Line53.offset] at h
 linear_combination (1:ℚ)*h
theorem uAwu (z:Site74) (pay:∀ (d:Line53) (C:ℤ),udV .aux 32 d C → 0≤d.total 32 z.db (2*z.dt+z.du) z.back z.dt z.x14 ((z.x18-z.x19)/2) z.x10 (z.x17+z.x15-z.x19) (z.x15-2*z.x19) (z.x4+z.x5) z.x5 z.x6 (z.x8-z.x27) z.joint z.cr z.xr z.sr+C*z.mix):F595 z:=by
 have h:=pay ⟨100000000,0,-100000000,9728234,90553559,-100000000,9446441,33560411,9528499,100000000,8960379,-56114112,-72835593,9451632,8020178,2681967,1752984⟩ (1391934) ⟨by decide,by decide,by decide,uDEZ⟩
 change 33234428369472+((-8960379)*z.back+((-9528499)*z.cr+(100563586*z.db+(412791810*z.dt+(100281793*z.du+((-100000000)*z.joint+((-1391934)*z.mix+((-1752984)*z.sr+((-4864117)*z.x10+(9446441*z.x14+(9446441*z.x15+((-90553559)*z.x17+(26968760*z.x18+((-136415201)*z.x19+(33560411*z.x27+((-100000000)*z.x4+(100000000*z.x6+((-33560411)*z.x8+((-2681967)*z.xr)))))))))))))))))))≤0
 norm_num [Line53.total,Line53.offset] at h
 linear_combination (1:ℚ)*h
theorem uCKI (z:Site74) (pay:∀ (d:Line53) (C:ℤ),udV .skip 16 d C → 0≤d.total 16 z.db (2*z.dt+z.du) z.back z.dt z.x14 ((z.x18-z.x19)/2) z.x10 (z.x17+z.x15-z.x19) (z.x15-2*z.x19) (z.x4+z.x5) z.x5 z.x6 (z.x8-z.x27) z.joint z.cr z.xr z.sr+C*z.mix):F596 z:=by
 have h:=pay ⟨100000000,50743557,-100000000,28678930,31931054,-60521741,-22064627,-44037,3042120,-170,0,100000000,-10204130,0,44032,3474777,0⟩ (0) ⟨by decide,by decide,by decide,uBCw⟩
 change 33836245549056+((-6084240)*z.cr+(222707082*z.db+((-138003358)*z.dt+(121131894*z.du+(340*z.joint+((-28678930)*z.x10+((-44129254)*z.x14+(57181374*z.x15+((-63862108)*z.x17+(32268757*z.x18+((-210493613)*z.x19+((-88074)*z.x27+((-200000000)*z.x4+((-101487114)*z.x5+(200000000*z.x6+(88074*z.x8+((-6949554)*z.xr)))))))))))))))))≤0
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
theorem uCKL (z:Site74) (pay:∀ (d:Line53) (E:ℤ),0≤d.n → 0≤d.p → 0≤d.l → RulesSp73 .f 128 d E → 0≤d.total 128 z.db (2*z.dt+z.du) z.back z.dt z.x14 ((z.x18-z.x19)/2) z.x10 (z.x17+z.x15-z.x19) (z.x15-2*z.x19) (z.x4+z.x5) z.x5 z.x6 (z.x8-z.x27) z.joint z.cr z.xr z.sr+E*z.x23):F599 z:=by
 have h:=pay ⟨100000000,71570432,-100000000,25103369,25308121,-50401808,-9000599,0,4817174,-100000000,0,100000000,-24316458,0,6004310,0,19656⟩ (100000000) (by decide) (by decide) (by decide) uDDh
 change 34937003464192+((-9634348)*z.cr+(169030916*z.db+((-165738996)*z.dt+(100822980*z.du+(200000000*z.joint+((-39312)*z.sr+((-25103369)*z.x10+((-18001198)*z.x14+(50187374*z.x15+((-50616242)*z.x17+(33317057*z.x18+((-184308047)*z.x19+((-200000000)*z.x23+((-200000000)*z.x4+((-143140864)*z.x5+(200000000*z.x6))))))))))))))))≤0
 norm_num [Line53.total,Line53.offset] at h
 linear_combination (2:ℚ)*h
theorem uCKM (z:Site74) (pay:∀ (d:Line53),ub6 .even 32 d → 0≤d.total 32 z.db (2*z.dt+z.du) z.back z.dt z.x14 ((z.x18-z.x19)/2) z.x10 (z.x17+z.x15-z.x19) (z.x15-2*z.x19) (z.x4+z.x5) z.x5 z.x6 (z.x8-z.x27) z.joint z.cr z.xr z.sr):F600 z:=by
 exact (le_refl (0:ℚ))
theorem uCKN (z:Site74) (pay:∀ (d:Line53),ub6 .even 32 d → 0≤d.total 32 z.db (2*z.dt+z.du) z.back z.dt z.x14 ((z.x18-z.x19)/2) z.x10 (z.x17+z.x15-z.x19) (z.x15-2*z.x19) (z.x4+z.x5) z.x5 z.x6 (z.x8-z.x27) z.joint z.cr z.xr z.sr) (ha:z.x20=z.x8-z.x27) (hz:2*z.dt+z.du=0):F601 z:=by
 exact (le_refl (0:ℚ))
theorem uCKO (z:Site74) (pay:∀ (d:Line53) (C E:ℤ),uiA .psi 64 d C E → 0≤d.total 64 z.db (2*z.dt+z.du) z.back z.dt z.x14 ((z.x18-z.x19)/2) z.x10 (z.x17+z.x15-z.x19) (z.x15-2*z.x19) (z.x4+z.x5) z.x5 z.x6 (z.x8-z.x27) z.joint z.cr z.xr z.sr+C*z.mix+E*z.x23):F602 z:=by
 exact (le_refl (0:ℚ))
theorem uAwv (z:Site74) (pay:∀ (d:Line53),ub6 .even 1024 d → 0≤d.total 1024 z.db (2*z.dt+z.du) z.back z.dt z.x14 ((z.x18-z.x19)/2) z.x10 (z.x17+z.x15-z.x19) (z.x15-2*z.x19) (z.x4+z.x5) z.x5 z.x6 (z.x8-z.x27) z.joint z.cr z.xr z.sr):F603 z:=by
 have h:=pay ⟨139334795,64661070,-100789928,33977441,25252598,-22847613,-33781746,-2704093,8341254,50,0,5000000000,50,0,0,0,0⟩ ⟨by decide,by decide,by decide,⟨by decide,by decide,(uBCE (P:=1024) (by decide))⟩⟩
 change 35422675664896+((-16682508)*z.cr+(253978452*z.db+((-19790954512)*z.dt+(113051892*z.du+((-100)*z.joint+((-33977441)*z.x10+((-67563492)*z.x14+((-4809970)*z.x15+((-50505196)*z.x17+(33781696*z.x18+((-74666952)*z.x19+((-5408186)*z.x27+((-278669590)*z.x4+((-129322140)*z.x5+(201579856*z.x6+(5408186*z.x8))))))))))))))))≤0
 norm_num [Line53.total,Line53.offset] at h
 linear_combination (2:ℚ)*h
theorem uAww (z:Site74) (pay:∀ (d:Line53),ub6 .even 2048 d → 0≤d.total 2048 z.db (2*z.dt+z.du) z.back z.dt z.x14 ((z.x18-z.x19)/2) z.x10 (z.x17+z.x15-z.x19) (z.x15-2*z.x19) (z.x4+z.x5) z.x5 z.x6 (z.x8-z.x27) z.joint z.cr z.xr z.sr):F603 z:=by
 have h:=pay ⟨139334795,64661070,-100789928,33977441,25252598,-22847613,-33781746,-2704093,8341254,50,0,5000000000,50,0,0,0,0⟩ ⟨by decide,by decide,by decide,⟨by decide,by decide,(uBCE (P:=2048) (by decide))⟩⟩
 change 35422675664896+((-16682508)*z.cr+(253978452*z.db+((-19790954512)*z.dt+(113051892*z.du+((-100)*z.joint+((-33977441)*z.x10+((-67563492)*z.x14+((-4809970)*z.x15+((-50505196)*z.x17+(33781696*z.x18+((-74666952)*z.x19+((-5408186)*z.x27+((-278669590)*z.x4+((-129322140)*z.x5+(201579856*z.x6+(5408186*z.x8))))))))))))))))≤0
 norm_num [Line53.total,Line53.offset] at h
 linear_combination (2:ℚ)*h
theorem uAwx (z:Site74) (pay:∀ (d:Line53) (C:ℤ),udV .aux 128 d C → 0≤d.total 128 z.db (2*z.dt+z.du) z.back z.dt z.x14 ((z.x18-z.x19)/2) z.x10 (z.x17+z.x15-z.x19) (z.x15-2*z.x19) (z.x4+z.x5) z.x5 z.x6 (z.x8-z.x27) z.joint z.cr z.xr z.sr+C*z.mix):F604 z:=by
 have h:=pay ⟨70752826,60575198,-74220734,21888211,38230070,-60118032,-1922550,0,100000000,100000000,1462541,3338219,-34219065,6107794,2496353,2508664,160212⟩ (1017841) ⟨by decide,by decide,by decide,uDCz⟩
 change 37897869156608+((-2925082)*z.back+((-200000000)*z.cr+(167858084*z.db+(299735288*z.dt+(120236562*z.du+((-200000000)*z.joint+((-2035682)*z.mix+((-320424)*z.sr+((-21888211)*z.x10+((-3845100)*z.x14+(43775924*z.x15+((-76460140)*z.x17+(30033821*z.x18+((-194045809)*z.x19+((-141505652)*z.x4+((-121150396)*z.x5+(148441468*z.x6+((-5017328)*z.xr))))))))))))))))))≤0
 norm_num [Line53.total,Line53.offset] at h
 linear_combination (2:ℚ)*h
theorem uCKP (z:Site74) (pay:∀ (d:Line53) (C:ℤ),udV .psi 16 d C → 0≤d.total 16 z.db (2*z.dt+z.du) z.back z.dt z.x14 ((z.x18-z.x19)/2) z.x10 (z.x17+z.x15-z.x19) (z.x15-2*z.x19) (z.x4+z.x5) z.x5 z.x6 (z.x8-z.x27) z.joint z.cr z.xr z.sr+C*z.mix) (ha:z.x20=z.x8-z.x27) (hz:2*z.dt+z.du=0):F605 z:=by
 exact (le_refl (0:ℚ))
theorem uCKQ (z:Site74) (pay:∀ (d:Line53) (C E:ℤ),ule .z .psi 64 d C E → 0≤d.total 64 z.db (2*z.dt+z.du) (z.back+z.boost) z.dt z.x14 ((z.x18-z.x19)/2) z.x10 (z.x17+z.x15-z.x19) (z.x15-2*z.x19) (z.x4+z.x5) z.x5 z.x6 (z.x8-z.x27) z.joint z.cr z.xr z.sr+C*z.mix+E*z.JB):F606 z:=by
 exact (le_refl (0:ℚ))
theorem uAwy (z:Site74) (pay:∀ (d:Line53),ub6 .f 128 d → 0≤d.total 128 z.db (2*z.dt+z.du) z.back z.dt z.x14 ((z.x18-z.x19)/2) z.x10 (z.x17+z.x15-z.x19) (z.x15-2*z.x19) (z.x4+z.x5) z.x5 z.x6 (z.x8-z.x27) z.joint z.cr z.xr z.sr):F607 z:=by
 have h:=pay ⟨100000000,100000000,-49054287,19142363,42957196,-62088700,-5712806,0,12600125,49043428,967965,100000000,-30998432,0,2200637,311915,714101⟩ ⟨by decide,by decide,by decide,uDDW⟩
 change 38495086460160+((-1935930)*z.back+((-25200250)*z.cr+(173909456*z.db+((-77112984)*z.dt+(124199118*z.du+((-98086856)*z.joint+((-1428202)*z.sr+((-19142363)*z.x10+((-11425612)*z.x14+(38263008*z.x15+((-85914392)*z.x17+(36711238*z.x18+((-199151646)*z.x19+((-200000000)*z.x4+((-200000000)*z.x5+(98108574*z.x6+((-623830)*z.xr)))))))))))))))))≤0
 norm_num [Line53.total,Line53.offset] at h
 linear_combination (2:ℚ)*h
theorem uCKR (z:Site74) (pay:∀ (d:Line53),ub6 .a 128 d → 0≤d.total 128 z.db (2*z.dt+z.du) z.back z.dt z.x14 ((z.x18-z.x19)/2) z.x10 (z.x17+z.x15-z.x19) (z.x15-2*z.x19) (z.x4+z.x5) z.x5 z.x6 (z.x8-z.x27) z.joint z.cr z.xr z.sr):F608 z:=by
 exact (le_refl (0:ℚ))
theorem uAwz (z:Site74) (pay:∀ (d:Line53) (C:ℤ),udV .aux 128 d C → 0≤d.total 128 z.db (2*z.dt+z.du) z.back z.dt z.x14 ((z.x18-z.x19)/2) z.x10 (z.x17+z.x15-z.x19) (z.x15-2*z.x19) (z.x4+z.x5) z.x5 z.x6 (z.x8-z.x27) z.joint z.cr z.xr z.sr+C*z.mix):F609 z:=by
 have h:=pay ⟨100000000,100000000,-50661113,25358173,38378251,-63695879,-2971593,0,16219711,54048235,856917,100000000,-34709934,8672181,2198342,284965,443267⟩ (1425091) ⟨by decide,by decide,by decide,uDCv⟩
 change 39512507631104+((-1713834)*z.back+((-32439422)*z.cr+(184132380*z.db+((-74240988)*z.dt+(127472848*z.du+((-108096470)*z.joint+((-2850182)*z.mix+((-886534)*z.sr+((-25358173)*z.x10+((-5943186)*z.x14+(50635256*z.x15+((-76756502)*z.x17+(29009346*z.x18+((-207036360)*z.x19+((-200000000)*z.x4+((-200000000)*z.x5+(101322226*z.x6+((-569930)*z.xr))))))))))))))))))≤0
 norm_num [Line53.total,Line53.offset] at h
 linear_combination (2:ℚ)*h
theorem uCKS (z:Site74) (pay:∀ (d:Line53) (C:ℤ),udV .psi 16 d C → 0≤d.total 16 z.db (2*z.dt+z.du) z.back z.dt z.x14 ((z.x18-z.x19)/2) z.x10 (z.x17+z.x15-z.x19) (z.x15-2*z.x19) (z.x4+z.x5) z.x5 z.x6 (z.x8-z.x27) z.joint z.cr z.xr z.sr+C*z.mix) (ha:z.x20=z.x8-z.x27):F610 z:=by
 exact (le_refl (0:ℚ))
theorem uAw0 (z:Site74) (pay:∀ (d:Line53),ub6 .a 32 d → 0≤d.total 32 z.db (2*z.dt+z.du) z.back z.dt z.x14 ((z.x18-z.x19)/2) z.x10 (z.x17+z.x15-z.x19) (z.x15-2*z.x19) (z.x4+z.x5) z.x5 z.x6 (z.x8-z.x27) z.joint z.cr z.xr z.sr):F611 z:=by
 have h:=pay ⟨143378272,109703944,-269915584,74603930,64694292,-139298182,-26419073,0,13356907,0,0,5000000000,-49593833,7907488,4217432,4598336,1309219⟩ ⟨by decide,by decide,by decide,uDNV⟩
 change 39852789418752+((-13356907)*z.cr+(240321225*z.db+((-9683128337)*z.dt+(139298222*z.du+((-1309219)*z.sr+((-37301965)*z.x10+((-26419073)*z.x14+(74603890*z.x15+((-64694292)*z.x17+(34052709*z.x18+((-247954781)*z.x19+((-143378272)*z.x4+((-109703944)*z.x5+(269915584*z.x6+((-4598336)*z.xr)))))))))))))))≤0
 norm_num [Line53.total,Line53.offset] at h
 linear_combination (1:ℚ)*h
theorem uAw1 (z:Site74) (pay:∀ (d:Line53),ub6 .p 512 d → 0≤d.total 512 z.db (2*z.dt+z.du) z.back z.dt z.x14 ((z.x18-z.x19)/2) z.x10 (z.x17+z.x15-z.x19) (z.x15-2*z.x19) (z.x4+z.x5) z.x5 z.x6 (z.x8-z.x27) z.joint z.cr z.xr z.sr):F612 z:=by
 have h:=pay ⟨150000450,87223937,-134840195,33166563,34254135,-67420097,-21748435,0,3262315,85906367,0,5000000000,-16583131,3742280,679639,1359277,1631133⟩ ⟨by decide,by decide,by decide,(uAaJ (P:=512) (by decide))⟩
 change 40194256100352+((-6524630)*z.cr+(244671392*z.db+((-19705305808)*z.dt+(134841396*z.du+((-171812734)*z.joint+((-3262266)*z.sr+((-33166563)*z.x10+((-43496870)*z.x14+(66331924*z.x15+((-68508270)*z.x17+(34589286*z.x18+((-235761404)*z.x19+((-300000900)*z.x4+((-174447874)*z.x5+(269680390*z.x6+((-2718554)*z.xr))))))))))))))))≤0
 norm_num [Line53.total,Line53.offset] at h
 linear_combination (2:ℚ)*h
theorem uCKT (z:Site74) (pay:∀ (d:Line53),ub6 .p 1024 d → 0≤d.total 1024 z.db (2*z.dt+z.du) z.back z.dt z.x14 ((z.x18-z.x19)/2) z.x10 (z.x17+z.x15-z.x19) (z.x15-2*z.x19) (z.x4+z.x5) z.x5 z.x6 (z.x8-z.x27) z.joint z.cr z.xr z.sr):F613 z:=by
 have h:=pay ⟨150000450,87223937,-134840195,33166563,34254135,-67420097,-21748435,0,3262315,85906367,0,5000000000,-16583131,3742280,679639,1359277,1631133⟩ ⟨by decide,by decide,by decide,(uAaJ (P:=1024) (by decide))⟩
 change 40194952050688+((-6524630)*z.cr+(244671392*z.db+((-19705305808)*z.dt+(134841396*z.du+((-171812734)*z.joint+((-3262266)*z.sr+((-33166563)*z.x10+((-43496870)*z.x14+(66331924*z.x15+((-68508270)*z.x17+(34589286*z.x18+((-235761404)*z.x19+((-300000900)*z.x4+((-174447874)*z.x5+(269680390*z.x6+((-2718554)*z.xr))))))))))))))))≤0
 norm_num [Line53.total,Line53.offset] at h
 linear_combination (2:ℚ)*h
theorem uAw2 (z:Site74) (pay:∀ (d:Line53),ub6 .p 2048 d → 0≤d.total 2048 z.db (2*z.dt+z.du) z.back z.dt z.x14 ((z.x18-z.x19)/2) z.x10 (z.x17+z.x15-z.x19) (z.x15-2*z.x19) (z.x4+z.x5) z.x5 z.x6 (z.x8-z.x27) z.joint z.cr z.xr z.sr):F614 z:=by
 have h:=pay ⟨150000450,87223937,-134840195,33166563,34254135,-67420097,-21748435,0,3262315,85906367,0,5000000000,-16583131,3742280,679639,1359277,1631133⟩ ⟨by decide,by decide,by decide,(uAaJ (P:=2048) (by decide))⟩
 change 40196343951360+((-6524630)*z.cr+(244671392*z.db+((-19705305808)*z.dt+(134841396*z.du+((-171812734)*z.joint+((-3262266)*z.sr+((-33166563)*z.x10+((-43496870)*z.x14+(66331924*z.x15+((-68508270)*z.x17+(34589286*z.x18+((-235761404)*z.x19+((-300000900)*z.x4+((-174447874)*z.x5+(269680390*z.x6+((-2718554)*z.xr))))))))))))))))≤0
 norm_num [Line53.total,Line53.offset] at h
 linear_combination (2:ℚ)*h
theorem uCKU (z:Site74) (pay:∀ (d:Line53) (C E:ℤ),ule .e .psi 64 d C E → 0≤d.total 64 z.db (2*z.dt+z.du) (z.back+z.boost) z.dt z.x14 ((z.x18-z.x19)/2) z.x10 (z.x17+z.x15-z.x19) (z.x15-2*z.x19) (z.x4+z.x5) z.x5 z.x6 (z.x8-z.x27) z.joint z.cr z.xr z.sr+C*z.mix+E*z.JB):F615 z:=by
 have h:=pay ⟨72478262,66892258,-78029519,14539117,48858384,-63396948,-12254780,0,3375823,100000000,1475878,-14809225,-26161117,0,2412018,0,1478027⟩ (0) (803943) ⟨by decide,by decide,by decide,uDCf⟩
 change 40282296350976+((-1607886)*z.JB+((-2951756)*z.back+((-2951756)*z.boost+((-6751646)*z.cr+(180382796*z.db+(386034112*z.dt+(126795002*z.du+((-200000000)*z.joint+((-2956054)*z.sr+((-14539117)*z.x10+((-24509560)*z.x14+(29077128*z.x15+((-97716768)*z.x17+(38415897*z.x18+((-194286921)*z.x19+((-144956524)*z.x4+((-133784516)*z.x5+(156059038*z.x6))))))))))))))))))≤0
 norm_num [Line53.total,Line53.offset] at h
 linear_combination (2:ℚ)*h
theorem uCKV (z:Site74) (pay:∀ (d:Line53) (C E:ℤ),ule .e .psi 64 d C E → 0≤d.total 64 z.db (2*z.dt+z.du) (z.back+z.boost) z.dt z.x14 ((z.x18-z.x19)/2) z.x10 (z.x17+z.x15-z.x19) (z.x15-2*z.x19) (z.x4+z.x5) z.x5 z.x6 (z.x8-z.x27) z.joint z.cr z.xr z.sr+C*z.mix+E*z.JB):F616 z:=by
 exact (le_refl (0:ℚ))
theorem uCKW (z:Site74) (pay:∀ (d:Line53) (C E:ℤ),ule .d .psi 64 d C E → 0≤d.total 64 z.db (2*z.dt+z.du) (z.back+z.boost) z.dt z.x14 ((z.x18-z.x19)/2) z.x10 (z.x17+z.x15-z.x19) (z.x15-2*z.x19) (z.x4+z.x5) z.x5 z.x6 (z.x8-z.x27) z.joint z.cr z.xr z.sr+C*z.mix+E*z.JB):F617 z:=by
 exact (le_refl (0:ℚ))
theorem uCKX (z:Site74) (pay:∀ (d:Line53),ub6 .a 256 d → 0≤d.total 256 z.db (2*z.dt+z.du) z.back z.dt z.x14 ((z.x18-z.x19)/2) z.x10 (z.x17+z.x15-z.x19) (z.x15-2*z.x19) (z.x4+z.x5) z.x5 z.x6 (z.x8-z.x27) z.joint z.cr z.xr z.sr):F618 z:=by
 exact (le_refl (0:ℚ))
theorem uAw3 (z:Site74) (pay:∀ (d:Line53) (C:ℤ),udV .psi 64 d C → 0≤d.total 64 z.db (2*z.dt+z.du) z.back z.dt z.x14 ((z.x18-z.x19)/2) z.x10 (z.x17+z.x15-z.x19) (z.x15-2*z.x19) (z.x4+z.x5) z.x5 z.x6 (z.x8-z.x27) z.joint z.cr z.xr z.sr+C*z.mix):F619 z:=by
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
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ez,ezr,erz,kz,kwz,az,ar⟩:=h.noG hz
  simp only[Zero,ubq,psiSpec] at mix
  change Zero45 _ _ _ _ _ at cost
  rcases cost with ⟨z0x0,z0x1,z0x2,z0x3⟩|⟨z0x0,z0x1⟩|⟨z0x0,z0x1⟩|⟨z0x0,z0x1⟩|⟨z0x0,z0x1⟩
  ·rcases uqn (mix) z0x0 (by decide) with ⟨Z10,Z11,Z12,Z13⟩|⟨Z10,Z11,Z12,Z13,Z14⟩
   ·rcases ubS h.q.hp (by decide) (0) with Z20|Z20
    ·rcases h.ucJ with ⟨Z30,Z31⟩|⟨Z30,Z31⟩|⟨Z30,Z31,Z32,Z33⟩|⟨Z30,Z31,Z32,Z33⟩|⟨Z30,Z31,Z32,Z33⟩|⟨Z30,Z31,Z32,Z33⟩|⟨Z30,Z31,Z32,Z33⟩
     ·linarith only[le_max_right (T-2) 0,h.q.hc,h.q.hi,h.q.hv.1,h.bi,h.pay.pos,re,ezr,erz,kwz,z0x0,z0x1,z0x3,Z13,Z30]
     ·linarith only[le_max_right (T-2) 0,h.q.hc,h.q.hi,h.bi,h.so,h.pay.pos,re,ut,ezr,erz,z0x0,z0x1,z0x3,Z13,Z30]
     ·linarith only[le_max_right (T-2) 0,h.q.he.2,z0x0,Z20,Z31,Z32]
     ·linarith only[le_max_right (T-2) 0,h.q.he.2,z0x0,Z20,Z31,Z32]
     ·linarith only[le_max_right (T-2) 0,h.q.he.2,z0x0,Z20,Z31,Z32]
     ·linarith only[le_max_right (T-2) 0,h.q.he.2,z0x0,Z20,Z31,Z32]
     ·linarith only[le_max_right (T-2) 0,h.q.he.2,z0x0,Z20,Z31,Z32]
    ·rcases h.cash67 with Z30|⟨Z30,Z31⟩
     ·linarith only[le_max_right (T-2) 0,h.q.hc,h.q.he.1,h.q.hi,h.bi,h.pay.pos,ut,ezr,erz,z0x0,z0x1,z0x3,Z13,Z20,Z30]
     ·linarith only[le_max_right (T-2) 0,h.q.hc,h.q.he.2,h.q.hi,h.bi,h.so,h.pay.pos,ez,ezr,z0x0,z0x1,z0x3,Z13,Z20,Z30]
   ·rcases ubS (show (a-a%2)%2=0 by omega) (by decide) (1) with Z20|Z20
    ·rcases h.ucJ with ⟨Z30,Z31⟩|⟨Z30,Z31⟩|⟨Z30,Z31,Z32,Z33⟩|⟨Z30,Z31,Z32,Z33⟩|⟨Z30,Z31,Z32,Z33⟩|⟨Z30,Z31,Z32,Z33⟩|⟨Z30,Z31,Z32,Z33⟩
     ·linarith only[le_max_right (T-2) 0,h.q.hc,h.q.hi,h.bi,h.pay.pos,un,ue,ezr,erz,kwz,z0x0,z0x1,z0x3,Z14,Z30]
     ·linarith only[le_max_right (T-2) 0,h.q.hc,h.q.hi,h.q.hv.1,h.bi,h.pay.pos,un,ut,ezr,erz,kwz,z0x0,z0x1,z0x3,Z14]
     ·linarith only[le_max_right (T-2) 0,h.q.hc,h.q.he.2,h.q.hi,h.bi,h.pay.pos,ut,ez,erz,z0x0,z0x1,z0x3,Z14,Z30,Z31,Z32]
     ·linarith only[le_max_right (T-2) 0,h.q.hc,h.q.he.2,h.q.hi,h.bi,h.pay.pos,ut,ez,erz,z0x0,z0x1,z0x3,Z14,Z30,Z31,Z32]
     ·linarith only[le_max_right (T-2) 0,h.q.hc,h.q.he.2,h.q.hi,h.bi,h.pay.pos,ut,ez,erz,z0x0,z0x1,z0x3,Z14,Z30,Z31,Z32]
     ·linarith only[le_max_right (T-2) 0,h.q.hc,h.q.he.2,h.q.hv.1,h.bi,ut,ez,erz,z0x0,z0x1,z0x3,Z14,Z30,Z31,Z32,Z33]
     ·linarith only[le_max_right (T-2) 0,h.q.hc,h.q.hv.1,h.bi,h.so,ut,ez,erz,z0x0,z0x1,z0x3,Z14,Z30,Z31,Z32,Z33]
    ·linarith only[le_max_right (T-2) 0,h.q.hc,h.q.he.2,h.q.hi,h.q.hv.1,h.bi,h.pay.pos,h.limit,ut,ya,ezr,erz,z0x0,z0x1,z0x3,Z14,Z20]
  ·rcases uhz (mix) z0x0 (by decide) with ⟨Z10,Z11⟩|⟨Z10,Z11,Z12⟩
   ·rcases h.noGPay with Z20|⟨Z20,Z21⟩|Z20
    ·linarith only[le_max_right (T-2) 0,h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.bi,h.pay.pos,um,ut,ez,erz,az,z0x0,z0x1,Z11,Z20]
    ·rcases h.cash67 with Z30|⟨Z30,Z31⟩
     ·linarith only[le_max_right (T-2) 0,Z20,Z30]
     ·linarith only[le_max_right (T-2) 0,h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.q.hr,h.bi,h.pay.floor,yn,ya,ez,ezr,erz,z0x0,z0x1,Z11,Z31]
    ·rcases h.ucJ with ⟨Z30,Z31⟩|⟨Z30,Z31⟩|⟨Z30,Z31,Z32,Z33⟩|⟨Z30,Z31,Z32,Z33⟩|⟨Z30,Z31,Z32,Z33⟩|⟨Z30,Z31,Z32,Z33⟩|⟨Z30,Z31,Z32,Z33⟩
     ·rcases h.cash67 with Z40|⟨Z40,Z41⟩
      ·linarith only[le_max_right (T-2) 0,Z30,Z40]
      ·linarith only[le_max_right (T-2) 0,h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.q.hr,h.bi,ez,ezr,erz,az,z0x0,z0x1,Z11,Z20,Z41]
     ·linarith only[le_max_right (T-2) 0,h.q.hc,h.q.hL,h.q.he.2,h.q.hi,h.bi,h.limit,un,ut,ez,ezr,z0x0,z0x1,Z11,Z20,Z31]
     ·rcases h.ucM with Z40|Z40|Z40|Z40|⟨Z40,Z41⟩|Z40|Z40|Z40
      ·linarith only[le_max_right (T-2) 0,Z30,Z40]
      ·linarith only[le_max_right (T-2) 0,Z31,Z40]
      ·linarith only[le_max_right (T-2) 0,h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.q.hr,h.bi,ut,erz,z0x0,z0x1,Z11,Z30,Z32,Z33,Z40]
      ·linarith only[le_max_right (T-2) 0,h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.q.hr,h.bi,h.limit,ut,ez,erz,z0x0,z0x1,Z11,Z30,Z40]
      ·linarith only[le_max_right (T-2) 0,h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.bi,h.limit,ut,erz,z0x0,z0x1,Z11,Z30,Z41]
      ·linarith only[le_max_right (T-2) 0,h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.bi,ut,erz,z0x0,z0x1,Z11,Z30,Z32,Z40]
      ·linarith only[le_max_right (T-2) 0,h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.bi,h.limit,ut,erz,z0x0,z0x1,Z11,Z30,Z40]
      ·linarith only[le_max_right (T-2) 0,h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.bi,h.limit,ut,erz,z0x0,z0x1,Z11,Z30,Z40]
     ·rcases h.zero67 with Z40|Z40|Z40|⟨Z40,Z41⟩|Z40|Z40|Z40
      ·linarith only[le_max_right (T-2) 0,Z30,Z40]
      ·linarith only[le_max_right (T-2) 0,Z31,Z40]
      ·linarith only[le_max_right (T-2) 0,h.q.hc,h.q.hL,h.q.hv.1,h.bi,h.limit,un,ut,ez,ezr,erz,z0x0,z0x1,Z11,Z33,Z40]
      ·linarith only[le_max_right (T-2) 0,h.q.hc,h.q.hL,h.q.hv.1,h.q.hv.2,h.q.hr,h.bi,h.limit,ut,erz,z0x0,z0x1,Z11,Z30,Z33,Z41]
      ·linarith only[le_max_right (T-2) 0,h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.bi,ut,erz,z0x0,z0x1,Z11,Z30,Z33,Z40]
      ·linarith only[le_max_right (T-2) 0,h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.bi,h.limit,ut,erz,z0x0,z0x1,Z11,Z30,Z40]
      ·rcases step53 p (281) with Z50|Z50
       ·linarith only[le_max_right (T-2) 0,h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.bi,h.limit,ut,erz,z0x0,z0x1,Z11,Z30,Z40]
       ·linarith only[le_max_right (T-2) 0,h.q.hc,h.q.hL,h.q.hi,h.q.hr,h.bi,un,ut,ue,ezr,erz,z0x0,z0x1,Z11,Z50]
     ·linarith only[le_max_right (T-2) 0,h.q.hc,h.q.hL,h.q.hv.1,h.q.hv.2,h.q.hr,h.bi,ut,ez,erz,z0x0,z0x1,Z11,Z30,Z32,Z33]
     ·rcases h.zero67 with Z40|Z40|Z40|⟨Z40,Z41⟩|Z40|Z40|Z40
      ·linarith only[le_max_right (T-2) 0,Z30,Z40]
      ·linarith only[le_max_right (T-2) 0,Z31,Z40]
      ·linarith only[le_max_right (T-2) 0,h.q.hc,h.q.hL,h.q.he.1,h.bi,h.limit,ut,ez,ezr,erz,hz.hw,z0x0,z0x1,Z11,Z30,Z40]
      ·rcases h.ucM with Z50|Z50|Z50|Z50|⟨Z50,Z51⟩|Z50|Z50|Z50
       ·linarith only[le_max_right (T-2) 0,Z30,Z50]
       ·linarith only[le_max_right (T-2) 0,Z31,Z50]
       ·linarith only[le_max_right (T-2) 0,h.q.hc,h.q.hL,h.q.hr,h.bi,re,ut,ezr,erz,z0x0,z0x1,Z11,Z30,Z40,Z41,Z50]
       ·linarith only[le_max_right (T-2) 0,h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.q.hr,h.bi,h.limit,ut,ez,erz,z0x0,z0x1,Z11,Z30,Z50]
       ·linarith only[le_max_right (T-2) 0,h.q.hc,h.q.hL,h.q.hv.1,h.q.hv.2,h.q.hr,h.bi,h.limit,ut,erz,z0x0,z0x1,Z11,Z30,Z50,Z51]
       ·linarith only[le_max_right (T-2) 0,h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.bi,ut,erz,z0x0,z0x1,Z11,Z30,Z33,Z50]
       ·linarith only[le_max_right (T-2) 0,h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.bi,h.limit,ut,erz,z0x0,z0x1,Z11,Z30,Z50]
       ·linarith only[le_max_right (T-2) 0,h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.bi,h.limit,ut,erz,z0x0,z0x1,Z11,Z30,Z50]
      ·linarith only[le_max_right (T-2) 0,h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.bi,ut,erz,z0x0,z0x1,Z11,Z30,Z33,Z40]
      ·linarith only[le_max_right (T-2) 0,h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.bi,h.limit,ut,erz,z0x0,z0x1,Z11,Z30,Z40]
      ·linarith only[le_max_right (T-2) 0,h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.bi,h.limit,ut,erz,z0x0,z0x1,Z11,Z30,Z40]
     ·rcases h.zero67 with Z40|Z40|Z40|⟨Z40,Z41⟩|Z40|Z40|Z40
      ·linarith only[le_max_right (T-2) 0,Z30,Z40]
      ·linarith only[le_max_right (T-2) 0,Z31,Z40]
      ·linarith only[le_max_right (T-2) 0,h.q.hc,h.q.hL,h.q.he.1,h.bi,h.limit,ut,ez,ezr,erz,hz.hw,z0x0,z0x1,Z11,Z30,Z40]
      ·rcases h.ucM with Z50|Z50|Z50|Z50|⟨Z50,Z51⟩|Z50|Z50|Z50
       ·linarith only[le_max_right (T-2) 0,Z30,Z50]
       ·linarith only[le_max_right (T-2) 0,Z31,Z50]
       ·linarith only[le_max_right (T-2) 0,h.q.hc,h.q.hL,h.q.hr,h.bi,re,ut,ezr,erz,z0x0,z0x1,Z11,Z30,Z33,Z41,Z50]
       ·linarith only[le_max_right (T-2) 0,h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.q.hr,h.bi,h.limit,ut,ez,erz,z0x0,z0x1,Z11,Z30,Z50]
       ·linarith only[le_max_right (T-2) 0,h.q.hc,h.q.hL,h.q.hv.1,h.q.hv.2,h.q.hr,h.bi,h.limit,ut,erz,z0x0,z0x1,Z11,Z30,Z50,Z51]
       ·linarith only[le_max_right (T-2) 0,h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.bi,ut,erz,z0x0,z0x1,Z11,Z30,Z33,Z50]
       ·linarith only[le_max_right (T-2) 0,h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.bi,h.limit,ut,erz,z0x0,z0x1,Z11,Z30,Z50]
       ·linarith only[le_max_right (T-2) 0,h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.q.hr,h.bi,h.limit,ut,ez,erz,z0x0,z0x1,Z11,Z30,Z50]
      ·linarith only[le_max_right (T-2) 0,h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.q.hr,h.bi,ut,ez,erz,z0x0,z0x1,Z11,Z30,Z33,Z40]
      ·linarith only[le_max_right (T-2) 0,h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.q.hr,h.bi,h.limit,ut,ez,erz,z0x0,z0x1,Z11,Z30,Z40]
      ·linarith only[le_max_right (T-2) 0,h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.q.hr,h.bi,h.limit,ut,ez,erz,z0x0,z0x1,Z11,Z30,Z40]
   ·linarith only[le_max_right (T-2) 0,h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.q.hr,h.bi,h.pay.floor,av,rb,ez,ezr,erz,z0x0,z0x1,Z12]
  ·obtain ⟨Z10,Z11⟩:=ugc (mix) z0x0 (by decide)
   rcases h.noGPay with Z20|⟨Z20,Z21⟩|Z20
   ·linarith only[le_max_right (T-2) 0,h.q.he.1,h.q.hv.1,h.q.hv.2,h.b0,h.so,az,hz.hw,z0x0,Z20]
   ·rcases h.cash67 with Z30|⟨Z30,Z31⟩
    ·linarith only[le_max_right (T-2) 0,Z20,Z30]
    ·linarith only[le_max_right (T-2) 0,h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.q.hr,h.bi,h.pay.floor,yn,ya,ez,ezr,erz,z0x0,z0x1,Z11,Z31]
   ·rcases h.ucJ with ⟨Z30,Z31⟩|⟨Z30,Z31⟩|⟨Z30,Z31,Z32,Z33⟩|⟨Z30,Z31,Z32,Z33⟩|⟨Z30,Z31,Z32,Z33⟩|⟨Z30,Z31,Z32,Z33⟩|⟨Z30,Z31,Z32,Z33⟩
    ·linarith only[le_max_right (T-2) 0,h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.bi,av,ez,ezr,erz,az,z0x0,z0x1,Z11,Z20,Z31]
    ·linarith only[le_max_right (T-2) 0,h.q.hc,h.q.hL,h.q.he.2,h.q.hi,h.bi,h.limit,un,ut,ez,ezr,z0x0,z0x1,Z11,Z20,Z31]
    ·linarith only[le_max_right (T-2) 0,h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.bi,h.limit,ut,erz,z0x0,z0x1,Z11,Z30,Z33]
    ·linarith only[le_max_right (T-2) 0,h.q.hc,h.q.hL,h.q.he.2,h.q.hv.1,h.bi,h.limit,un,ut,ez,ezr,erz,z0x0,z0x1,Z11,Z33]
    ·linarith only[le_max_right (T-2) 0,h.q.hc,h.q.hL,h.q.hv.1,h.q.hv.2,h.q.hr,h.bi,ut,ez,erz,z0x0,z0x1,Z11,Z30,Z32,Z33]
    ·linarith only[le_max_right (T-2) 0,h.q.hc,h.q.hL,h.q.he.2,h.q.hi,h.bi,h.limit,un,ut,ez,ezr,z0x0,z0x1,Z11,Z20,Z33]
    ·linarith only[le_max_right (T-2) 0,h.q.hc,h.q.hL,h.q.he.2,h.q.hi,h.bi,h.limit,un,ut,ez,ezr,z0x0,z0x1,Z11,Z20,Z33]
  ·obtain ⟨Z10,Z11⟩:=ugT (mix) z0x0 (by decide)
   linarith only[le_max_right (T-2) 0,h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.q.hr,h.bi,h.pay.floor,av,rb,ez,ezr,erz,z0x0,z0x1,Z11]
  ·rcases uqo (mix) z0x0 (by decide) with ⟨Z10,Z11,Z12⟩|⟨Z10,Z11,Z12⟩|⟨Z10,Z11⟩
   ·rcases ubS h.q.hp (by decide) (7) with Z20|Z20
    ·linarith only[le_max_right (T-2) 0,h.q.hv.1,ez,kwz,z0x0,Z20]
    ·rcases h.ucJ with ⟨Z30,Z31⟩|⟨Z30,Z31⟩|⟨Z30,Z31,Z32,Z33⟩|⟨Z30,Z31,Z32,Z33⟩|⟨Z30,Z31,Z32,Z33⟩|⟨Z30,Z31,Z32,Z33⟩|⟨Z30,Z31,Z32,Z33⟩
     ·linarith only[le_max_right (T-2) 0,h.q.hc,h.q.hL,h.q.hi,h.bi,h.pay.pos,uv,av,uk,ez,kz,z0x0,z0x1,Z12,Z20,Z31]
     ·linarith only[le_max_right (T-2) 0,h.q.hc,h.q.hL,h.q.hi,h.bi,h.so,h.pay.pos,ut,ez,kz,z0x0,z0x1,Z12,Z20,Z30]
     ·linarith only[le_max_right (T-2) 0,h.q.hc,h.q.hL,h.q.he.2,h.b0,h.bi,h.so,h.pay.pos,ut,ez,z0x0,z0x1,Z12,Z30,Z31,Z32]
     ·linarith only[le_max_right (T-2) 0,h.q.hc,h.q.hL,h.q.he.2,h.q.hi,h.bi,h.so,ut,ez,z0x0,z0x1,Z12,Z30,Z31,Z32,Z33]
     ·linarith only[le_max_right (T-2) 0,h.q.hc,h.q.hL,h.q.he.2,h.q.hi,h.bi,h.so,h.pay.pos,ut,ez,z0x0,z0x1,Z12,Z30,Z31,Z32]
     ·linarith only[le_max_right (T-2) 0,h.q.hc,h.q.hL,h.q.he.2,h.q.hi,h.bi,h.so,ut,ez,z0x0,z0x1,Z12,Z30,Z31,Z32,Z33]
     ·linarith only[le_max_right (T-2) 0,h.q.hc,h.q.hL,h.q.he.2,h.q.hi,h.bi,h.so,ut,ez,z0x0,z0x1,Z12,Z30,Z31,Z32,Z33]
   ·rcases ubS h.q.hp (by decide) (7) with Z20|Z20
    ·linarith only[le_max_right (T-2) 0,h.q.hv.1,ez,kwz,z0x0,Z20]
    ·linarith only[le_max_right (T-2) 0,h.q.hc,h.q.hL,h.q.hi,h.bi,h.pay.pos,ut,uv,uk,ez,kz,z0x0,z0x1,Z12,Z20]
   ·rcases ubS h.q.hp (by decide) (15) with Z20|Z20
    ·linarith only[le_max_right (T-2) 0,h.q.hv.1,ez,kwz,Z10,Z20]
    ·rcases ubV hb0 (by decide) (-3) with Z30|Z30
     ·linarith only[le_max_right (T-2) 0,h.q.hc,h.q.hL,h.q.hi,h.bi,h.pay.pos,ut,uv,uk,ez,kz,kwz,z0x1,Z11,Z30]
     ·rcases h.cash67 with Z40|⟨Z40,Z41⟩
      ·linarith only[le_max_right (T-2) 0,h.q.hc,h.q.hL,h.q.hi,h.bi,h.so,h.pay.pos,ut,ez,kz,z0x1,Z11,Z20,Z30,Z40]
      ·rcases h.fix with Z50|⟨Z50,Z51,Z52⟩
       ·linarith only[le_max_right (T-2) 0,Z40,Z50]
       ·linarith only[le_max_right (T-2) 0,h.q.hc,h.q.hL,h.q.he.2,h.q.hi,h.bi,h.pay.pos,av,uk,z0x1,Z11,Z20,Z30,Z40,Z41,Z51]
 ·intro k r e w a H G c b v i p T u z L xT yT yW yJ h lev hb0 hg ie hw hf hp cost mix jet
  norm_num[ubJ] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ef,gr,her,lf⟩:=h.outside hg hw hf
  obtain ⟨cost,more⟩:=cost
  simp only[ubq,psiSpec] at mix
  rcases cost with ⟨z0x0,z0x1⟩|⟨z0x0,z0x1⟩|⟨z0x0,z0x1,z0x2⟩|⟨z0x0,z0x1,z0x2⟩|⟨z0x0,z0x1⟩
  ·rcases ulh (ucN mix hp) z0x0 (by decide) with ⟨Z10,Z11⟩|⟨Z10,Z11,Z12⟩
   ·rcases hf with Z20|Z20
    ·linarith only[le_max_right (T-2) 0,h.q.hL,h.q.he.2,h.q.hi,h.q.hK,h.bi,h.pay.pos,h.pay.pole.1,h.pay.floor,av,uk,cm,hg,ie,z0x1,Z11,Z20]
    ·linarith only[le_max_right (T-2) 0,h.q.hL,h.q.he.2,h.q.hi,h.q.hv.1,h.bi,h.so,h.pay.pos,h.pay.pole.1,av,yn,ya,cm,hg,z0x0,z0x1,Z11,Z20]
   ·rcases hf with Z20|Z20
    ·linarith only[le_max_right (T-2) 0,h.q.hL,h.q.he.2,h.q.hi,h.bi,h.so,h.pay.pos,h.pay.pole.1,un,uv,cm,hg,z0x1,Z10,Z12,Z20]
    ·linarith only[le_max_right (T-2) 0,h.q.hL,h.q.he.2,h.q.hi,h.q.hv.1,h.bi,h.so,h.pay.pos,h.pay.pole.1,av,yn,ya,cm,hg,z0x0,z0x1,Z12,Z20]
  ·obtain ⟨Z10,Z11,Z12⟩:=uet (ucN mix hp) z0x0 (by decide)
   rcases hf with Z20|Z20
   ·linarith only[le_max_right (T-2) 0,h.q.hL,h.q.he.2,h.q.hi,h.bi,h.so,h.pay.pos,h.pay.pole.1,uv,cm,hg,ie,z0x0,z0x1,Z12,Z20]
   ·rcases h.far1 hg more z0x0 with Z30|Z30
    ·rcases ubS h.q.hp (by decide) (34) with Z40|Z40
     ·linarith only[le_max_right (T-2) 0,h.q.he.2,h.q.hv.1,h.q.hv.2,h.q.ha,h.b0,h.so,hg,z0x0,Z20,Z40]
     ·rcases h.vCases with Z50|⟨Z50,Z51,Z52,Z53,Z54,Z55⟩
      ·linarith only[le_max_right (T-2) 0,h.q.hL,h.q.he.2,h.q.hi,h.bi,h.so,h.pay.pos,h.pay.pole.1,av,yn,ya,cm,z0x0,z0x1,Z12,Z20,Z40,Z50]
      ·linarith only[le_max_right (T-2) 0,h.q.hL,h.q.he.2,h.q.hi,h.q.hv.2,h.bi,h.so,h.pay.pos,h.pay.pole.1,cm,hg,z0x0,z0x1,Z12,Z20,Z51,Z55]
    ·linarith only[le_max_right (T-2) 0,h.q.hL,h.q.he.2,h.q.hi,h.q.hv.1,h.bi,h.so,h.pay.pos,h.pay.pole.1,av,yn,ya,cm,z0x0,z0x1,Z12,Z20,Z30]
  ·rcases umh (ucN mix hp) z0x0 (by decide) with ⟨Z10,Z11,Z12⟩|⟨Z10,Z11⟩
   ·rcases hf with Z20|Z20
    ·linarith only[le_max_right (T-2) 0,h.q.he.2,h.q.hi,h.bi,h.so,h.pay.pos,h.pay.pole.1,un,uv,cm,hg,z0x0,z0x2,Z11,Z12,Z20]
    ·rcases h.bucket hg with Z30|⟨Z30,Z31⟩|⟨Z30,Z31⟩|⟨Z30,Z31⟩
     ·rcases h.vCases with Z40|⟨Z40,Z41,Z42,Z43,Z44,Z45⟩
      ·linarith only[le_max_right (T-2) 0,h.q.hc,h.q.hi,h.bi,h.pay.pos,h.pay.pole.1,ut,av,ef,her,z0x0,z0x2,Z11,Z12,Z20,Z30,Z40]
      ·rcases ubS h.q.hp (by decide) (32) with Z50|Z50
       ·linarith only[le_max_right (T-2) 0,h.q.he.2,hg,Z10,Z20,Z41,Z43,Z50]
       ·linarith only[le_max_right (T-2) 0,h.q.hc,h.q.hi,h.q.hv.2,h.bi,h.so,h.pay.pos,h.pay.pole.1,ie,z0x0,z0x2,Z11,Z12,Z30,Z45,Z50]
     ·linarith only[le_max_right (T-2) 0,h.q.he.2,h.q.hi,h.q.hv.1,h.bi,h.so,h.pay.pos,h.pay.pole.1,av,yn,ya,z0x2,Z10,Z11,Z12,Z20,Z30,Z31]
     ·linarith only[le_max_right (T-2) 0,h.q.he.2,h.q.hi,h.q.hv.1,h.bi,h.so,h.pay.pos,h.pay.pole.1,av,yn,ya,cm,z0x2,Z10,Z11,Z12,Z20,Z30]
     ·linarith only[le_max_right (T-2) 0,h.q.he.2,h.q.hi,h.q.hv.1,h.bi,h.so,h.pay.pos,h.pay.pole.1,av,yn,ya,z0x2,Z10,Z11,Z12,Z20,Z30,Z31]
   ·linarith only[le_max_right (T-2) 0,h.q.hL,h.q.he.2,h.q.hi,h.q.hv.2,h.bi,h.pay.pole.1,h.pay.floor,uv,av,cm,hw,gr,her,z0x2,Z10,Z11]
  ·obtain ⟨Z10,Z11⟩:=uqh (ucN mix hp) z0x0 (by decide)
   linarith only[le_max_right (T-2) 0,h.q.hL,h.q.he.2,h.q.hi,h.q.hv.2,h.bi,h.pay.pole.1,h.pay.floor,uv,av,cm,hw,gr,her,z0x0,z0x2,Z11]
  ·obtain ⟨Z10,Z11⟩:=uqi (ucN mix hp) z0x0 (by decide)
   linarith only[le_max_right (T-2) 0,h.q.hL,h.q.he.2,h.q.hi,h.q.hv.2,h.bi,h.pay.pole.1,h.pay.floor,uv,av,cm,hw,gr,her,z0x0,z0x1,Z11]
 ·intro k r e w a H G c b v i p T u z L xT yT yW yJ h lev hg ie hk hs hv hL hX cost mix jet logs
  norm_num[ubJ] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have rv:2*v≤r:=by have :=h.q.hv;have :=h.q.hr;by_cases t:v=1<;>[have :=hv t;skip]<;>omega
  obtain ⟨M,nu,lmu,xmu,nuq,rest,eqn⟩:=cost
  obtain ⟨R,nu2,lmu2,xmu2,nuq2,rest2,eqn2⟩:=mix
  obtain ⟨U67,nu,lmu,xmu,nuq,um67,ur67⟩:=uq7 nu lmu xmu nuq nu2 lmu2 xmu2 nuq2
  rcases h.step hg with g0x0|g0x0
  ·specialize eqn g0x0
   simp only[Mode53.spec,ubL,ubM] at eqn
   specialize eqn2 g0x0
   simp only[ubq,psiSpec] at eqn2
   rcases uz3 eqn eqn2 um67 ur67 (by decide) with ⟨⟨wx0,wx1⟩,⟨wx2,wx3⟩⟩|⟨⟨wx0,wx1,wx2,wx3⟩,⟨wx4,wx5,wx6,wx7⟩⟩|⟨⟨wx0,wx1,wx2,wx3⟩,⟨wx4,wx5,wx6,wx7⟩⟩|⟨⟨wx0,wx1,wx2⟩,⟨wx3,wx4,wx5⟩⟩
   ·rcases nu with Z20|Z20
    ·linarith only[le_max_right (T-2) 0,h.q.hc,h.q.he.2,h.q.hi,h.q.hv.1,h.bi,h.so,h.pay.pos,h.pay.pole.1,av,yn,ya,hg,hs,hL,wx0,wx1,wx3,Z20]
    ·linarith only[le_max_right (T-2) 0,h.q.hc,h.q.he.2,h.q.hi,h.q.hv.2,h.bi,h.so,h.pay.pos,ut,uv,hg,hs,hL,wx0,wx1,wx3,Z20]
   ·rcases nu with Z20|Z20
    ·linarith only[le_max_right (T-2) 0,h.q.hc,h.q.he.2,h.q.hi,h.q.hv.1,h.bi,h.so,h.pay.pos,h.pay.pole.1,av,yn,ya,hg,hs,wx0,wx1,wx3,wx7,Z20]
    ·linarith only[le_max_right (T-2) 0,h.q.hc,h.q.he.2,h.q.hi,h.q.hv.2,h.bi,h.so,h.pay.pos,ut,uv,hg,hs,wx0,wx1,wx3,wx7,Z20]
   ·rcases nu with Z20|Z20
    ·linarith only[le_max_right (T-2) 0,h.q.hc,h.q.he.2,h.q.hi,h.q.hv.1,h.bi,h.so,h.pay.pos,h.pay.pole.1,av,yn,ya,hg,hs,wx0,wx1,wx3,wx7,Z20]
    ·rcases ubS h.q.hp (by decide) (15) with Z30|Z30
     ·linarith only[le_max_right (T-2) 0,h.q.hc,h.q.he.2,h.q.hv.2,h.bi,h.so,h.pay.pos,um,ut,hg,hk,wx0,wx1,wx3,wx7,Z20,Z30]
     ·linarith only[le_max_right (T-2) 0,h.q.hc,h.q.hi,h.bi,h.so,h.pay.pos,um,ut,uv,ie,hs,g0x0,wx1,wx3,wx7,Z30]
   ·rcases nu with Z20|Z20
    ·linarith only[le_max_right (T-2) 0,h.q.hc,h.q.he.2,h.q.hi,h.bi,h.so,h.pay.pos,h.pay.pole.1,un,av,ue,hs,rv,lmu,g0x0,wx2,wx5,Z20]
    ·rcases uca nuq with Z30|⟨Z30,Z31⟩
     ·linarith only[le_max_right (T-2) 0,h.q.hc,h.q.he.2,h.q.hi,h.q.hv.2,h.bi,h.so,h.pay.pos,ut,uv,hs,g0x0,wx0,wx2,wx5,Z20,Z30]
     ·rcases h.vCases with Z40|⟨Z40,Z41,Z42,Z43,Z44,Z45⟩
      ·linarith only[le_max_right (T-2) 0,h.q.hc,h.q.hi,h.bi,h.pay.pos,re,ut,uk,ur,ue,hs,g0x0,wx0,wx2,wx5,Z40]
      ·linarith only[le_max_right (T-2) 0,h.q.hc,h.q.he.2,h.q.hi,h.bi,h.so,h.pay.pos,h.pay.pole.1,hs,rv,g0x0,wx0,wx2,wx5,Z40,Z45]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,ubL,ubM] at y
   have y2:=rest2 (by omega)
   simp only[ubq,psiSpec] at y2
   have y71:-192+3*U67≤yT:=by linarith only[y,um67]
   have w71:-128+2*U67≤yW:=by linarith only[y2,ur67]
   rcases nu with Z10|Z10
   ·linarith only[le_max_right (T-2) 0,h.q.he.2,h.q.hi,h.q.hv.1,h.bi,h.so,h.pay.pos,h.pay.pole.1,av,yn,ya,cm,hs,hL,lmu,g0x0,y71,w71,Z10]
   ·linarith only[le_max_right (T-2) 0,h.q.he.2,h.q.hi,h.bi,h.so,h.pay.pos,ut,uv,ue,cm,hs,rv,lmu,g0x0,y71,w71,Z10]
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
   rcases one with ⟨wax0,wax1,wax2,wax3⟩|⟨wax0,wax1,wax2⟩|⟨wax0,wax1,wax2⟩|⟨wax0,wax1⟩|⟨wax0,wax1,wax2,wax3⟩|⟨wax0,wax1,wax2⟩|⟨wax0,wax1,wax2,_⟩|⟨wax0,wax1⟩
   ·obtain ⟨Z20,Z21,Z22,Z23⟩:=compatibleMain67x0 (extra) wax0 (by decide)
    linarith only[le_max_right (T-2) 0,h.q.hv.1,h.q.hv.2,h.q.ha,h.b0,h.so,hg,hw,high.eq,wax0]
   ·obtain ⟨Z20,Z21,Z22⟩:=compatibleMain67x1 (extra) wax0 (by decide)
    linarith only[le_max_right (T-2) 0,h.q.hv.1,h.q.hv.2,h.q.ha,h.b0,h.so,hg,hw,high.eq,wax0]
   ·obtain ⟨Z20,Z21,Z22⟩:=uqj (extra) wax0 (by decide)
    linarith only[le_max_right (T-2) 0,h.q.hc,h.q.he.2,h.q.hv.1,h.b0,h.so,h.pay.pos,ut,av,hg,hw,high.eq,la,wax0,wax1,wax2,Z22]
   ·have ineq:=ex rfl rfl g0x0 wax0
    obtain ⟨Z20,Z21⟩:=uqk (extra) wax0 (by decide)
    rcases ubS h.q.hp (by decide) (28) with Z30|Z30
    ·linarith only[le_max_right (T-2) 0,h.q.hc,h.q.hL,h.q.he.2,h.q.hv.1,h.b0,h.so,h.pay.pos,h.pay.pole.1,av,yn,ya,hg,high.eq,wax0,wax1,ineq,Z30]
    ·rcases step53 k (35) with Z40|Z40
     ·linarith only[le_max_right (T-2) 0,h.q.hc,h.q.hL,h.q.hv.1,h.b0,h.so,h.pay.pos,ut,av,ie,high.eq,g0x0,wax0,wax1,ineq,Z30,Z40]
     ·rcases h.cash67 with Z50|⟨Z50,Z51⟩
      ·linarith only[le_max_right (T-2) 0,h.q.hc,h.q.hL,h.q.he.2,h.q.hi,h.bi,h.so,h.pay.pos,un,ut,av,hg,high.eq,wax0,wax1,ineq,Z30]
      ·linarith only[le_max_right (T-2) 0,h.q.hc,h.q.hL,h.q.he.2,h.q.hi,h.bi,h.so,h.pay.pos,av,high.eq,g0x0,wax0,wax1,ineq,Z30,Z40,Z51]
   ·obtain ⟨Z20,Z21,Z22,Z23⟩:=uql (extra) wax0 (by decide)
    rcases ubS h.q.hp (by decide) (25) with Z30|Z30
    ·linarith only[le_max_right (T-2) 0,h.q.hc,h.q.he.2,h.q.hv.1,h.b0,h.pay.pos,h.pay.pole.1,av,yn,ya,hg,high.eq,la,wax0,wax1,wax3,Z23,Z30]
    ·linarith only[le_max_right (T-2) 0,h.q.hc,h.q.hi,h.bi,h.so,h.pay.pos,ut,uv,av,ie,high.eq,g0x0,wax0,wax1,wax3,Z23,Z30]
   ·obtain ⟨Z20,Z21,Z22⟩:=uqm (extra) wax0 (by decide)
    rcases ubS h.q.hp (by decide) (22) with Z30|Z30
    ·linarith only[le_max_right (T-2) 0,h.q.hc,h.q.hL,h.q.he.2,h.q.hi,h.q.hv.1,h.b0,h.pay.pos,ut,av,hg,high.eq,la,wax0,wax2,Z22,Z30]
    ·rcases step53 e (0) with Z40|Z40
     ·linarith only[le_max_right (T-2) 0,h.q.hc,h.q.hL,h.q.hi,h.bi,h.so,h.pay.pos,ut,av,ie,high.eq,g0x0,wax0,wax2,Z22,Z30,Z40]
     ·linarith only[le_max_right (T-2) 0,h.q.hc,h.q.hL,h.q.hi,h.q.hv.2,h.bi,h.so,h.pay.pos,h.pay.pole.1,uv,g0x0,wax0,wax2,Z22,Z30,Z40]
   ·obtain ⟨Z20,Z21,Z22,_⟩:=uiO (extra) wax0 (by decide)
    rcases h.ubv high with ⟨Z30,Z31⟩|⟨Z30,Z31,Z32,Z33⟩|⟨Z30,Z31,Z32,Z33⟩|⟨Z30,Z31,Z32,Z33,Z34⟩|⟨Z30,Z31,Z32,Z33,Z34⟩
    ·rcases h.cash67 with Z40|⟨Z40,Z41⟩
     ·linarith only[le_max_right (T-2) 0,Z30,Z40]
     ·linarith only[le_max_right (T-2) 0,h.q.hc,h.q.he.2,h.q.hv.2,h.bi,h.pay.floor,uv,av,high.eq,high.w2,lm,g0x0,wax0,wax1,wax2,Z22,Z41]
    ·rcases ubS h.q.hp (by decide) (21) with Z40|Z40
     ·rcases step53 p (194) with Z50|Z50
      ·rcases ubS h.q.hp (by decide) (20) with Z60|Z60
       ·linarith only[le_max_right (T-2) 0,h.q.he.2,h.q.hv.1,h.q.hv.2,h.q.ha,hg,lm,Z60]
       ·linarith only[le_max_right (T-2) 0,h.q.hc,h.bi,ut,ie,high.eq,high.w2,g0x0,wax0,wax1,wax2,Z22,Z30,Z31,Z32,Z33,Z60]
      ·linarith only[le_max_right (T-2) 0,h.q.hc,h.bi,un,ut,av,high.eq,high.w2,lm,g0x0,wax0,wax1,wax2,Z22,Z32,Z40,Z50]
     ·rcases h.ueM high with ⟨Z50,Z51⟩|Z50|⟨Z50,Z51,Z52,Z53⟩|⟨Z50,Z51,Z52,Z53⟩
      ·linarith only[le_max_right (T-2) 0,Z30,Z50]
      ·linarith only[le_max_right (T-2) 0,h.q.hc,h.q.he.1,h.q.hi,h.bi,ut,ie,high.eq,g0x0,wax0,wax1,wax2,Z22,Z30,Z33,Z40,Z50]
      ·rcases ubS (show (a-a%2)%2=0 by omega) (by decide) (0) with Z60|Z60
       ·linarith only[le_max_right (T-2) 0,ay,Z51,Z60]
       ·linarith only[le_max_right (T-2) 0,h.q.hc,h.q.hi,h.bi,ut,ie,high.eq,g0x0,wax0,wax1,wax2,Z22,Z30,Z31,Z32,Z40,Z53]
      ·linarith only[le_max_right (T-2) 0,h.q.hc,h.q.hi,h.bi,ut,ie,high.eq,g0x0,wax0,wax1,wax2,Z22,Z30,Z31,Z32,Z40,Z53]
    ·rcases h.vCases with Z40|⟨Z40,Z41,Z42,Z43,Z44,Z45⟩
     ·rcases ubS h.q.hp (by decide) (20) with Z50|Z50
      ·linarith only[le_max_right (T-2) 0,h.q.he.2,h.q.hv.2,h.q.ha,hg,lm,Z31,Z50]
      ·rcases step53 i (0) with Z60|Z60
       ·linarith only[le_max_right (T-2) 0,h.q.hc,h.q.he.2,h.bi,ut,high.eq,lm,g0x0,wax0,wax1,wax2,Z22,Z30,Z33,Z40,Z50,Z60]
       ·linarith only[le_max_right (T-2) 0,h.q.he.2,Z31,Z40,Z60]
     ·linarith only[le_max_right (T-2) 0,h.q.he.2,h.q.hi,high.w2,Z32,Z40,Z41]
    ·linarith only[le_max_right (T-2) 0,h.q.hc,h.q.hv.1,h.q.hv.2,h.bi,ut,ie,high.eq,lm,g0x0,wax0,wax1,wax2,Z22,Z30,Z31,Z33]
    ·rcases ubS h.q.hp (by decide) (25) with Z40|Z40
     ·rcases ubS h.q.hp (by decide) (21) with Z50|Z50
      ·linarith only[le_max_right (T-2) 0,h.q.hv.1,h.q.hv.2,hg,ie,high.eq,lm,Z31,Z50]
      ·linarith only[le_max_right (T-2) 0,h.q.hc,h.q.he.1,h.q.hv.1,h.bi,ut,ie,high.eq,lm,g0x0,wax0,wax1,wax2,Z22,Z30,Z33,Z50]
     ·linarith only[le_max_right (T-2) 0,h.q.hc,h.q.he.1,h.q.hv.1,h.bi,ut,ie,high.eq,high.w5,g0x0,wax0,wax1,wax2,Z22,Z30,Z33,Z40]
   ·obtain ⟨Z20,Z21⟩:=ued (extra) wax0 (by decide)
    rcases se g0x0 wax0 with ⟨Z30,Z31⟩|Z30
    ·simp only at Z31
     rcases h.ubv high with ⟨Z40,Z41⟩|⟨Z40,Z41,Z42,Z43⟩|⟨Z40,Z41,Z42,Z43⟩|⟨Z40,Z41,Z42,Z43,Z44⟩|⟨Z40,Z41,Z42,Z43,Z44⟩
     ·rcases h.cash67 with Z50|⟨Z50,Z51⟩
      ·linarith only[le_max_right (T-2) 0,Z40,Z50]
      ·linarith only[le_max_right (T-2) 0,h.q.hc,h.q.hL,h.q.he.2,h.q.hv.2,h.bi,h.pay.floor,uv,av,high.eq,high.w2,lm,g0x0,wax0,Z21,Z31,Z51]
     ·linarith only[le_max_right (T-2) 0,h.q.hc,h.q.hL,h.q.he.2,h.q.hv.1,h.q.hv.2,h.bi,ut,high.eq,high.w2,g0x0,wax0,Z21,Z31,Z40,Z42,Z43]
     ·rcases ubS h.q.hp (by decide) (20) with Z50|Z50
      ·linarith only[le_max_right (T-2) 0,h.q.he.2,h.q.hv.2,h.q.ha,hg,lm,Z41,Z50]
      ·linarith only[le_max_right (T-2) 0,h.q.hc,h.q.hL,h.q.he.2,h.bi,ut,uv,ie,high.eq,high.w2,high.w5,g0x0,wax0,Z21,Z31,Z40,Z43]
     ·linarith only[le_max_right (T-2) 0,h.q.hc,h.q.hL,h.q.hv.1,h.q.hv.2,h.bi,ut,ie,high.eq,lm,g0x0,wax0,Z21,Z31,Z40,Z41,Z43]
     ·linarith only[le_max_right (T-2) 0,h.q.hc,h.q.hL,h.q.he.2,h.q.hv.1,h.bi,ut,ie,high.eq,lm,g0x0,wax0,Z21,Z31,Z40,Z41,Z43]
    ·rcases h.ubv high with ⟨Z40,Z41⟩|⟨Z40,Z41,Z42,Z43⟩|⟨Z40,Z41,Z42,Z43⟩|⟨Z40,Z41,Z42,Z43,Z44⟩|⟨Z40,Z41,Z42,Z43,Z44⟩
     ·linarith only[le_max_right (T-2) 0,h.q.hc,h.q.hL,h.q.he.2,h.q.hv.2,h.bi,h.pay.floor,av,yn,ya,high.eq,high.w2,lm,g0x0,wax1,Z21,Z30,Z41]
     ·linarith only[le_max_right (T-2) 0,h.q.hc,h.q.hL,h.q.he.2,h.q.hv.1,h.q.hv.2,h.bi,ut,high.eq,high.w2,g0x0,wax1,Z21,Z30,Z40,Z42,Z43]
     ·linarith only[le_max_right (T-2) 0,h.q.hc,h.q.hL,h.q.he.2,h.bi,ut,uv,ie,high.eq,high.w2,high.w5,g0x0,wax1,Z21,Z30,Z40,Z43]
     ·linarith only[le_max_right (T-2) 0,h.q.hc,h.q.hL,h.q.hv.1,h.q.hv.2,h.bi,ut,ie,high.eq,lm,g0x0,wax1,Z21,Z30,Z40,Z41,Z43]
     ·linarith only[le_max_right (T-2) 0,h.q.hc,h.q.hL,h.q.hv.1,h.q.hv.2,h.bi,ut,ie,high.eq,lm,g0x0,wax1,Z21,Z30,Z40,Z41,Z43]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,ubL,ubM] at y
   have y2:=restY (by omega)
   simp only[ubq,psiSpec] at y2
   rcases hb2 g0x0 with Z10|⟨Z10,Z11⟩|Z10
   ·linarith only[le_max_right (T-2) 0,h.q.hL,h.q.he.2,h.q.hi,h.q.hv.1,h.b0,h.so,h.pay.pos,ut,av,high.eq,la,g0x0,g0x1,y,y2,Z10]
   ·linarith only[le_max_right (T-2) 0,h.q.he.2,h.q.hi,h.q.hv.1,h.b0,h.so,h.pay.pos,ut,av,high.eq,la,g0x0,g0x1,y,y2,Z10,Z11]
   ·rcases h.ubv high with ⟨Z20,Z21⟩|⟨Z20,Z21,Z22,Z23⟩|⟨Z20,Z21,Z22,Z23⟩|⟨Z20,Z21,Z22,Z23,Z24⟩|⟨Z20,Z21,Z22,Z23,Z24⟩
    ·rcases h.cash67 with Z30|⟨Z30,Z31⟩
     ·linarith only[le_max_right (T-2) 0,Z20,Z30]
     ·linarith only[le_max_right (T-2) 0,h.q.hL,h.q.he.2,h.bi,h.pay.pos,h.pay.floor,uv,av,high.eq,high.w2,lm,g0x0,g0x1,y,y2,Z10,Z31]
    ·rcases step53 p (53) with Z30|Z30
     ·linarith only[le_max_right (T-2) 0,h.q.hL,h.q.hv.1,h.q.hv.2,h.bi,ut,high.eq,g0x0,g0x1,y,y2,Z10,Z20,Z21,Z22,Z23,Z30]
     ·rcases h.vCases with Z40|⟨Z40,Z41,Z42,Z43,Z44,Z45⟩
      ·linarith only[le_max_right (T-2) 0,h.q.hL,h.bi,ut,yn,ya,high.eq,lm,g0x0,g0x1,y,y2,Z10,Z20,Z22,Z23,Z30,Z40]
      ·linarith only[le_max_right (T-2) 0,h.q.hL,h.q.he.2,h.q.hv.2,h.bi,h.pay.pole.1,high.eq,high.w2,g0x0,g0x1,y,y2,Z10,Z23,Z40,Z41,Z45]
    ·rcases h.vCases with Z30|⟨Z30,Z31,Z32,Z33,Z34,Z35⟩
     ·linarith only[le_max_right (T-2) 0,h.q.hL,h.q.he.2,h.bi,ut,yn,ya,high.eq,lm,g0x0,g0x1,y,y2,Z10,Z20,Z21,Z23,Z30]
     ·linarith only[le_max_right (T-2) 0,h.q.he.2,h.q.hi,high.w2,Z22,Z30,Z31]
    ·linarith only[le_max_right (T-2) 0,h.q.hL,h.q.hv.1,h.q.hv.2,h.bi,ut,ie,high.eq,lm,g0x0,g0x1,y,y2,Z10,Z20,Z21,Z23]
    ·linarith only[le_max_right (T-2) 0,h.q.hL,h.q.hv.1,h.q.hv.2,h.bi,ut,ie,high.eq,lm,g0x0,g0x1,y,y2,Z10,Z20,Z21,Z23]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,ubL,ubM] at y
   have y2:=restY (by omega)
   simp only[ubq,psiSpec] at y2
   rcases hb3 g0x0 with Z10|⟨Z10,Z11,Z12⟩|Z10
   ·linarith only[le_max_right (T-2) 0,h.q.hL,h.q.he.2,h.q.hi,h.q.hv.1,h.b0,h.so,h.pay.pos,ut,av,cm,high.eq,la,g0x0,y,y2,Z10]
   ·rcases ubS h.q.hp (by decide) (63) with Z20|Z20
    ·linarith only[le_max_right (T-2) 0,h.q.he.2,h.q.hv.1,h.q.hv.2,h.q.ha,lm,g0x0,Z20]
    ·linarith only[le_max_right (T-2) 0,h.q.he.2,h.q.hi,h.bi,h.so,h.pay.pos,ut,av,cm,high.eq,high.w2,g0x0,y,y2,Z10,Z11,Z20]
   ·rcases h.ubv high with ⟨Z20,Z21⟩|⟨Z20,Z21,Z22,Z23⟩|⟨Z20,Z21,Z22,Z23⟩|⟨Z20,Z21,Z22,Z23,Z24⟩|⟨Z20,Z21,Z22,Z23,Z24⟩
    ·linarith only[le_max_right (T-2) 0,h.q.hL,h.q.he.2,h.q.hv.2,h.bi,h.pay.floor,un,av,cm,high.eq,high.w2,lm,g0x0,y,y2,Z10,Z21]
    ·linarith only[le_max_right (T-2) 0,h.q.hL,h.q.he.2,h.q.hv.1,h.q.hv.2,h.bi,ut,cm,high.eq,high.w2,g0x0,y,y2,Z10,Z20,Z22,Z23]
    ·linarith only[le_max_right (T-2) 0,h.q.hL,h.q.he.2,h.q.hv.2,h.bi,ut,uv,cm,high.eq,high.w2,high.w5,g0x0,y,y2,Z10,Z20,Z23]
    ·linarith only[le_max_right (T-2) 0,h.q.hL,h.q.hv.1,h.q.hv.2,h.bi,ut,cm,ie,high.eq,lm,g0x0,y,y2,Z10,Z20,Z21,Z23]
    ·linarith only[le_max_right (T-2) 0,h.q.hL,h.q.he.2,h.q.hv.1,h.bi,ut,cm,ie,high.eq,lm,g0x0,y,y2,Z10,Z20,Z21,Z23]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,ubL,ubM] at y
   have y2:=restY (by omega)
   simp only[ubq,psiSpec] at y2
   linarith only[le_max_right (T-2) 0,h.q.hL,h.q.he.2,h.q.hi,h.bi,h.so,h.pay.pos,ut,av,high.eq,high.w2,lm,la,g0x0,g0x1,y,y2]
end ProximityPrize.SubmissionBinaryLower.ube.ubf
end
namespace ProximityPrize.SubmissionBinaryLower.uga.Frame
open Lean (RArray)
open FQ RationalRows ube.ubf
set_option maxRecDepth 25000
set_option maxHeartbeats 240000000
theorem LF5088 (z:Site74) (pay:∀ (d:Line53) (C E:ℤ),ule .d .psi 64 d C E → 0≤d.total 64 z.db (2*z.dt+z.du) (z.back+z.boost) z.dt z.x14 ((z.x18-z.x19)/2) z.x10 (z.x17+z.x15-z.x19) (z.x15-2*z.x19) (z.x4+z.x5) z.x5 z.x6 (z.x8-z.x27) z.joint z.cr z.xr z.sr+C*z.mix+E*z.JB):F5088 z:=by
 have h:=pay ⟨26996069,18981227,-22971422,5171360,13451320,-18622540,-3069928,0,448820,8600555,448302,710741,-7970164,0,743398,0,185958⟩ (553843) (0) ⟨by decide,by decide,by decide,jet75dv385k0⟩
 change (5788235331968+((-448302)*z.back+((-448302)*z.boost+((-448820)*z.cr+(26863968*z.db+(46205270*z.dt+(18622680*z.du+((-8600555)*z.joint+((-553843)*z.mix+((-185958)*z.sr+((-2585680)*z.x10+((-3069928)*z.x14+(5171220*z.x15+((-13451320)*z.x17+(5520046*z.x18+((-29313806)*z.x19+((-26996069)*z.x4+((-18981227)*z.x5+22971422*z.x6))))))))))))))))))≤0
 norm_num [Line53.total,Line53.offset] at h
 linear_combination (2:ℚ)/2*h
end ProximityPrize.SubmissionBinaryLower.uga.Frame

section
set_option maxHeartbeats 95000000
set_option maxRecDepth 7600
namespace ProximityPrize.SubmissionBinaryLower.ube.ubf
theorem jet75dk213k6:JRulesB72 .d .psi 128 ⟨25817020,25817020,-31868253,6222845,19580030,-25802735,-4155431,0,4000000010,42215001,631770,3429832,-11398183,4000000002,1063498,6687,387521⟩ 606092 0:=by
 constructor
 ·intro k r e w a H c b v i p T u z L xT yT yW yJ h lev hb0 hz cost mix jet _ _ _
  norm_num[ubJ] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ez,ezr,erz,kz,kwz,az,ar⟩:=h.noG hz
  simp only[Zero,ubq,psiSpec] at mix
  change Zero45 _ _ _ _ _ at cost
  rcases cost with ⟨z0x0,z0x1,z0x2,z0x3⟩|⟨z0x0,z0x1⟩|⟨z0x0,z0x1⟩|⟨z0x0,z0x1⟩|⟨z0x0,z0x1⟩
  ·rcases uqn (mix) z0x0 (by decide) with ⟨Z10,Z11,Z12,Z13⟩|⟨Z10,Z11,Z12,Z13,Z14⟩
   ·rcases h.ucJ with ⟨Z20,Z21⟩|⟨Z20,Z21⟩|⟨Z20,Z21,Z22,Z23⟩|⟨Z20,Z21,Z22,Z23⟩|⟨Z20,Z21,Z22,Z23⟩|⟨Z20,Z21,Z22,Z23⟩|⟨Z20,Z21,Z22,Z23⟩
    ·rcases ubS h.modT (by decide) (0) with Z30|Z30
     ·linarith only[le_max_right (T-2) 0,h.q.hc,h.q.he.2,h.q.hi,h.q.hv.1,h.b0,h.so,h.cz,h.pay.pos,ezr,z0x0,z0x1,z0x2,z0x3,Z13,Z20,Z30]
     ·linarith only[le_max_right (T-2) 0,h.q.hc,h.q.hi,h.q.hv.1,h.b0,h.so,h.cz,h.pay.pos,un,ezr,erz,z0x0,z0x1,z0x2,z0x3,Z13,Z30]
    ·rcases ubS h.q.hp (by decide) (0) with Z30|Z30
     ·rcases step53 i (0) with Z40|Z40
      ·rcases h.noGPay with Z50|⟨Z50,Z51⟩|Z50
       ·linarith only[le_max_right (T-2) 0,h.q.hc,h.q.hr,h.b0,h.bi,h.cz,h.pay.pos,re,un,ut,ezr,erz,z0x0,z0x1,z0x2,z0x3,Z13]
       ·linarith only[le_max_right (T-2) 0,Z20,Z50]
       ·linarith only[le_max_right (T-2) 0,h.q.hc,h.q.hr,h.b0,h.bi,h.cz,h.pay.pos,re,un,ut,ezr,erz,z0x0,z0x1,z0x2,z0x3,Z13]
      ·rcases step53 b (0) with Z50|Z50
       ·linarith only[le_max_right (T-2) 0,h.q.hc,h.q.hv.1,h.q.hr,h.cz,h.pay.pos,h.pay.pole.1,ez,ezr,hz.hw,z0x0,z0x1,z0x2,z0x3,Z13,Z40]
       ·rcases ubS (show (a-a%2)%2=0 by omega) (by decide) (0) with Z60|Z60
        ·rcases step53 k (-1) with Z70|Z70
         ·linarith only[le_max_right (T-2) 0,h.q.hv.1,h.q.hv.2,h.q.hr,h.so,z0x0,Z50,Z70]
         ·linarith only[le_max_right (T-2) 0,h.q.hc,h.q.hv.1,h.q.hr,h.cz,h.pay.pos,h.pay.pole.1,ez,ezr,z0x0,z0x1,z0x2,z0x3,Z13,Z40,Z70]
        ·linarith only[le_max_right (T-2) 0,h.q.hc,h.q.hv.1,h.q.hr,h.so,h.cz,h.pay.pos,h.pay.pole.1,ez,ezr,z0x0,z0x1,z0x2,z0x3,Z13,Z40,Z50]
     ·linarith only[le_max_right (T-2) 0,h.q.hc,h.q.he.1,h.q.hi,h.cz,h.pay.pos,un,ut,ezr,erz,z0x0,z0x1,z0x2,z0x3,Z13,Z30]
    ·linarith only[le_max_right (T-2) 0,h.q.hc,h.q.he.2,h.q.hi,h.cz,h.pay.pos,ut,ez,erz,z0x0,z0x1,z0x2,z0x3,Z13,Z20,Z21,Z22]
    ·linarith only[le_max_right (T-2) 0,h.q.hc,h.q.he.2,h.q.hi,h.cz,h.pay.pos,ut,ez,erz,z0x0,z0x1,z0x2,z0x3,Z13,Z20,Z21,Z22]
    ·linarith only[le_max_right (T-2) 0,h.q.hc,h.q.he.2,h.q.hi,h.cz,h.pay.pos,ut,ez,erz,z0x0,z0x1,z0x2,z0x3,Z13,Z20,Z21,Z22]
    ·linarith only[le_max_right (T-2) 0,h.q.hc,h.q.he.2,h.q.hv.1,h.cz,ut,ez,erz,z0x0,z0x1,z0x2,z0x3,Z13,Z20,Z21,Z22,Z23]
    ·linarith only[le_max_right (T-2) 0,h.q.hc,h.q.hv.1,h.cz,h.pay.pos,ut,ez,erz,z0x0,z0x1,z0x2,z0x3,Z13,Z20,Z21,Z22,Z23]
   ·linarith only[le_max_right (T-2) 0,h.q.hc,h.q.hi,h.q.hv.1,h.pay.pos,h.pay.pole.1,un,ezr,erz,kwz,z0x0,z0x1,z0x2,z0x3,Z13,Z14]
  ·rcases uhz (mix) z0x0 (by decide) with ⟨Z10,Z11⟩|⟨Z10,Z11,Z12⟩
   ·rcases h.ucJ with ⟨Z20,Z21⟩|⟨Z20,Z21⟩|⟨Z20,Z21,Z22,Z23⟩|⟨Z20,Z21,Z22,Z23⟩|⟨Z20,Z21,Z22,Z23⟩|⟨Z20,Z21,Z22,Z23⟩|⟨Z20,Z21,Z22,Z23⟩
    ·rcases h.cash67 with Z30|⟨Z30,Z31⟩
     ·linarith only[le_max_right (T-2) 0,Z20,Z30]
     ·linarith only[le_max_right (T-2) 0,h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hi,h.q.hv.1,h.cz,av,yn,ya,ezr,erz,z0x0,z0x1,Z11,Z21,Z31]
    ·linarith only[le_max_right (T-2) 0,h.q.hc,h.q.hL,h.q.hX,h.q.hv.1,h.q.hv.2,h.cz,h.limit,ut,rb,ez,ezr,z0x0,z0x1,Z11,Z20,Z21]
    ·linarith only[le_max_right (T-2) 0,h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hv.2,h.cz,h.limit,re,ut,erz,z0x0,z0x1,Z11,Z20,Z23]
    ·rcases h.zero67 with Z30|Z30|Z30|⟨Z30,Z31⟩|Z30|Z30|Z30
     ·linarith only[le_max_right (T-2) 0,Z20,Z30]
     ·linarith only[le_max_right (T-2) 0,Z21,Z30]
     ·rcases h.ucM with Z40|Z40|Z40|Z40|⟨Z40,Z41⟩|Z40|Z40|Z40
      ·linarith only[le_max_right (T-2) 0,Z20,Z40]
      ·linarith only[le_max_right (T-2) 0,Z21,Z40]
      ·linarith only[le_max_right (T-2) 0,h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hr,h.cz,ut,erz,z0x0,z0x1,Z11,Z20,Z23,Z30,Z40]
      ·linarith only[le_max_right (T-2) 0,h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hr,h.cz,h.limit,ut,ez,erz,z0x0,z0x1,Z11,Z20,Z40]
      ·linarith only[le_max_right (T-2) 0,h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hr,h.cz,h.limit,ut,ez,erz,z0x0,z0x1,Z11,Z20,Z41]
      ·linarith only[le_max_right (T-2) 0,h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hr,h.cz,ut,ez,erz,z0x0,z0x1,Z11,Z20,Z23,Z40]
      ·linarith only[le_max_right (T-2) 0,h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hr,h.cz,h.limit,ut,ez,erz,z0x0,z0x1,Z11,Z20,Z40]
      ·linarith only[le_max_right (T-2) 0,h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hr,h.cz,h.limit,ut,ez,erz,z0x0,z0x1,Z11,Z20,Z40]
     ·linarith only[le_max_right (T-2) 0,h.q.hc,h.q.hL,h.q.hX,h.q.hv.1,h.cz,h.limit,un,ut,ez,ezr,erz,z0x0,z0x1,Z11,Z23,Z31]
     ·linarith only[le_max_right (T-2) 0,h.q.hc,h.q.hL,h.q.hX,h.q.hv.1,h.q.hv.2,h.q.hr,h.cz,re,ut,erz,z0x0,z0x1,Z11,Z20,Z23,Z30]
     ·linarith only[le_max_right (T-2) 0,h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.cz,h.limit,un,ut,ez,ezr,erz,z0x0,z0x1,Z11,Z30]
     ·linarith only[le_max_right (T-2) 0,h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hr,h.cz,h.limit,ut,ez,erz,z0x0,z0x1,Z11,Z20,Z30]
    ·linarith only[le_max_right (T-2) 0,h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hr,h.cz,ut,ez,erz,z0x0,z0x1,Z11,Z20,Z22,Z23]
    ·rcases h.zero67 with Z30|Z30|Z30|⟨Z30,Z31⟩|Z30|Z30|Z30
     ·linarith only[le_max_right (T-2) 0,Z20,Z30]
     ·linarith only[le_max_right (T-2) 0,Z21,Z30]
     ·rcases h.ucM with Z40|Z40|Z40|Z40|⟨Z40,Z41⟩|Z40|Z40|Z40
      ·linarith only[le_max_right (T-2) 0,Z20,Z40]
      ·linarith only[le_max_right (T-2) 0,Z21,Z40]
      ·linarith only[le_max_right (T-2) 0,h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hr,h.cz,ut,erz,z0x0,z0x1,Z11,Z20,Z23,Z30,Z40]
      ·linarith only[le_max_right (T-2) 0,h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.cz,h.limit,ut,erz,z0x0,z0x1,Z11,Z20,Z40]
      ·linarith only[le_max_right (T-2) 0,h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hr,h.cz,h.limit,ut,ez,erz,z0x0,z0x1,Z11,Z20,Z41]
      ·linarith only[le_max_right (T-2) 0,h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hr,h.cz,ut,ez,erz,z0x0,z0x1,Z11,Z20,Z23,Z40]
      ·linarith only[le_max_right (T-2) 0,h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hr,h.cz,h.limit,ut,ez,erz,z0x0,z0x1,Z11,Z20,Z40]
      ·linarith only[le_max_right (T-2) 0,h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hr,h.cz,h.limit,ut,ez,erz,z0x0,z0x1,Z11,Z20,Z40]
     ·rcases h.ucM with Z40|Z40|Z40|Z40|⟨Z40,Z41⟩|Z40|Z40|Z40
      ·linarith only[le_max_right (T-2) 0,Z20,Z40]
      ·linarith only[le_max_right (T-2) 0,Z21,Z40]
      ·linarith only[le_max_right (T-2) 0,h.q.hc,h.q.hL,h.q.hX,h.q.hv.1,h.q.hr,h.cz,un,ut,ezr,hz.hw,z0x0,z0x1,Z11,Z30,Z31,Z40]
      ·linarith only[le_max_right (T-2) 0,h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hr,h.cz,h.limit,ut,ez,erz,z0x0,z0x1,Z11,Z20,Z40]
      ·linarith only[le_max_right (T-2) 0,h.q.hc,h.q.hL,h.q.hX,h.q.hv.1,h.q.hv.2,h.cz,h.limit,un,ut,ezr,erz,hz.hw,z0x0,z0x1,Z11,Z40]
      ·linarith only[le_max_right (T-2) 0,h.q.hc,h.q.hL,h.q.hX,h.q.hv.2,h.cz,un,ut,ez,ezr,erz,hz.hw,z0x0,z0x1,Z11,Z23,Z40]
      ·linarith only[le_max_right (T-2) 0,h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hr,h.cz,h.limit,ut,ez,erz,z0x0,z0x1,Z11,Z20,Z40]
      ·linarith only[le_max_right (T-2) 0,h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hr,h.cz,h.limit,ut,ez,erz,z0x0,z0x1,Z11,Z20,Z40]
     ·linarith only[le_max_right (T-2) 0,h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.cz,ut,erz,z0x0,z0x1,Z11,Z20,Z23,Z30]
     ·rcases h.ucM with Z40|Z40|Z40|Z40|⟨Z40,Z41⟩|Z40|Z40|Z40
      ·linarith only[le_max_right (T-2) 0,Z20,Z40]
      ·linarith only[le_max_right (T-2) 0,Z21,Z40]
      ·linarith only[le_max_right (T-2) 0,h.q.hc,h.q.hL,h.q.hX,h.q.hr,h.cz,re,ut,ezr,erz,z0x0,z0x1,Z11,Z20,Z23,Z30,Z40]
      ·linarith only[le_max_right (T-2) 0,h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hr,h.cz,h.limit,ut,ez,erz,z0x0,z0x1,Z11,Z20,Z40]
      ·linarith only[le_max_right (T-2) 0,h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hr,h.cz,h.limit,ut,ez,erz,z0x0,z0x1,Z11,Z20,Z41]
      ·linarith only[le_max_right (T-2) 0,h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hr,h.cz,ut,ez,erz,z0x0,z0x1,Z11,Z20,Z23,Z40]
      ·linarith only[le_max_right (T-2) 0,h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hr,h.cz,h.limit,ut,ez,erz,z0x0,z0x1,Z11,Z20,Z40]
      ·linarith only[le_max_right (T-2) 0,h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hr,h.cz,h.limit,ut,ez,erz,z0x0,z0x1,Z11,Z20,Z40]
     ·linarith only[le_max_right (T-2) 0,h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hr,h.cz,h.limit,ut,ez,erz,z0x0,z0x1,Z11,Z20,Z30]
    ·rcases h.zero67 with Z30|Z30|Z30|⟨Z30,Z31⟩|Z30|Z30|Z30
     ·linarith only[le_max_right (T-2) 0,Z20,Z30]
     ·linarith only[le_max_right (T-2) 0,Z21,Z30]
     ·rcases h.ucM with Z40|Z40|Z40|Z40|⟨Z40,Z41⟩|Z40|Z40|Z40
      ·linarith only[le_max_right (T-2) 0,Z20,Z40]
      ·linarith only[le_max_right (T-2) 0,Z21,Z40]
      ·linarith only[le_max_right (T-2) 0,h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hr,h.cz,ut,erz,z0x0,z0x1,Z11,Z20,Z23,Z30,Z40]
      ·linarith only[le_max_right (T-2) 0,h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.cz,h.limit,ut,ez,ezr,erz,hz.hw,z0x0,z0x1,Z11,Z20,Z40]
      ·linarith only[le_max_right (T-2) 0,h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.cz,h.limit,un,ut,ez,ezr,erz,hz.hw,z0x0,z0x1,Z11,Z41]
      ·linarith only[le_max_right (T-2) 0,h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.cz,un,ut,ez,ezr,erz,hz.hw,z0x0,z0x1,Z11,Z23,Z40]
      ·linarith only[le_max_right (T-2) 0,h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.cz,h.limit,un,ut,ez,ezr,erz,hz.hw,z0x0,z0x1,Z11,Z40]
      ·linarith only[le_max_right (T-2) 0,h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.cz,h.limit,un,ut,ez,ezr,erz,hz.hw,z0x0,z0x1,Z11,Z40]
     ·linarith only[le_max_right (T-2) 0,h.q.hc,h.q.hL,h.q.hX,h.q.hv.1,h.q.hv.2,h.q.hr,h.cz,h.limit,un,ut,ezr,erz,z0x0,z0x1,Z11,Z30]
     ·linarith only[le_max_right (T-2) 0,h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.cz,ut,erz,z0x0,z0x1,Z11,Z20,Z23,Z30]
     ·linarith only[le_max_right (T-2) 0,h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hr,h.cz,h.limit,ut,ez,erz,z0x0,z0x1,Z11,Z20,Z30]
     ·linarith only[le_max_right (T-2) 0,h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hr,h.cz,h.limit,ut,ez,erz,z0x0,z0x1,Z11,Z20,Z30]
   ·linarith only[le_max_right (T-2) 0,h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hv.2,h.pay.floor,um,rb,ezr,erz,az,z0x0,z0x1,Z11,Z12]
  ·obtain ⟨Z10,Z11⟩:=ugc (mix) z0x0 (by decide)
   rcases h.noGPay with Z20|⟨Z20,Z21⟩|Z20
   ·linarith only[le_max_right (T-2) 0,h.q.he.1,h.q.hv.1,h.q.hv.2,h.b0,h.so,az,hz.hw,z0x0,Z20]
   ·linarith only[le_max_right (T-2) 0,h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.cz,h.pay.floor,yn,ya,ezr,erz,z0x0,z0x1,Z11,Z21]
   ·rcases h.ucJ with ⟨Z30,Z31⟩|⟨Z30,Z31⟩|⟨Z30,Z31,Z32,Z33⟩|⟨Z30,Z31,Z32,Z33⟩|⟨Z30,Z31,Z32,Z33⟩|⟨Z30,Z31,Z32,Z33⟩|⟨Z30,Z31,Z32,Z33⟩
    ·linarith only[le_max_right (T-2) 0,h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hv.2,h.cz,av,yn,ya,ezr,erz,z0x0,z0x1,Z11,Z20,Z31]
    ·linarith only[le_max_right (T-2) 0,h.q.hc,h.q.hL,h.q.hX,h.q.he.2,h.q.hi,h.cz,h.limit,un,ut,ez,ezr,z0x0,z0x1,Z11,Z20,Z31]
    ·linarith only[le_max_right (T-2) 0,h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hv.2,h.cz,h.limit,ut,ezr,erz,z0x0,z0x1,Z11,Z30,Z33]
    ·linarith only[le_max_right (T-2) 0,h.q.hc,h.q.hL,h.q.hX,h.q.he.2,h.q.hv.1,h.cz,h.limit,un,ut,ez,ezr,erz,z0x0,z0x1,Z11,Z33]
    ·linarith only[le_max_right (T-2) 0,h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hr,h.cz,ut,ez,erz,z0x0,z0x1,Z11,Z30,Z32,Z33]
    ·linarith only[le_max_right (T-2) 0,h.q.hc,h.q.hL,h.q.hX,h.q.he.2,h.q.hi,h.cz,h.limit,un,ut,ez,ezr,z0x0,z0x1,Z11,Z20,Z33]
    ·linarith only[le_max_right (T-2) 0,h.q.hc,h.q.hL,h.q.hX,h.q.he.2,h.q.hi,h.cz,h.limit,un,ut,ez,ezr,z0x0,z0x1,Z11,Z20,Z33]
  ·obtain ⟨Z10,Z11⟩:=ugT (mix) z0x0 (by decide)
   linarith only[le_max_right (T-2) 0,h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hv.2,h.cz,h.pay.floor,um,rb,ezr,erz,az,z0x0,z0x1,Z11]
  ·rcases uqo (mix) z0x0 (by decide) with ⟨Z10,Z11,Z12⟩|⟨Z10,Z11,Z12⟩|⟨Z10,Z11⟩
   ·rcases ubS h.q.hp (by decide) (15) with Z20|Z20
    ·linarith only[le_max_right (T-2) 0,h.q.hv.1,ez,kwz,z0x0,Z20]
    ·linarith only[le_max_right (T-2) 0,h.q.hc,h.q.hL,h.q.hi,h.cz,h.pay.pos,ut,uv,uk,ez,kz,z0x1,Z10,Z11,Z12,Z20]
   ·linarith only[le_max_right (T-2) 0,h.q.hc,h.q.hL,h.q.hX,h.q.hi,h.pay.pos,ut,uv,uk,ez,kz,kwz,z0x0,z0x1,Z11,Z12]
   ·linarith only[le_max_right (T-2) 0,h.q.hc,h.q.hL,h.q.hX,h.q.hi,h.cz,h.pay.pos,ut,uv,uk,ez,kz,kwz,z0x1,Z10,Z11]
 ·intro k r e w a H G c b v i p T u z L xT yT yW yJ h lev hb0 hg ie hw hf hp cost mix jet
  norm_num[ubJ] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ef,gr,her,lf⟩:=h.outside hg hw hf
  obtain ⟨cost,more⟩:=cost
  simp only[ubq,psiSpec] at mix
  rcases cost with ⟨z0x0,z0x1⟩|⟨z0x0,z0x1⟩|⟨z0x0,z0x1,z0x2⟩|⟨z0x0,z0x1,z0x2⟩|⟨z0x0,z0x1⟩
  ·rcases ulh (ucN mix hp) z0x0 (by decide) with ⟨Z10,Z11⟩|⟨Z10,Z11,Z12⟩
   ·rcases hf with Z20|Z20
    ·linarith only[le_max_right (T-2) 0,h.q.hL,h.q.hX,h.q.hi,h.q.hv.2,h.cz,h.pay.pole.1,h.pay.floor,un,av,uk,cm,hg,ie,lf,z0x1,Z11,Z20]
    ·linarith only[le_max_right (T-2) 0,h.q.hL,h.q.hX,h.q.he.1,h.q.hi,h.q.hv.1,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,av,yn,ya,cm,hg,z0x0,z0x1,Z11,Z20]
   ·rcases hf with Z20|Z20
    ·linarith only[le_max_right (T-2) 0,h.q.hL,h.q.hX,h.q.he.1,h.q.hi,h.b0,h.so,h.cz,h.pay.pos,ut,uv,cm,hg,ie,z0x1,Z10,Z12,Z20]
    ·linarith only[le_max_right (T-2) 0,h.q.hL,h.q.hX,h.q.he.1,h.q.hi,h.q.hv.1,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,av,yn,ya,cm,hg,z0x0,z0x1,Z12,Z20]
  ·obtain ⟨Z10,Z11,Z12⟩:=uet (ucN mix hp) z0x0 (by decide)
   rcases hf with Z20|Z20
   ·linarith only[le_max_right (T-2) 0,h.q.hL,h.q.hX,h.q.he.1,h.q.hi,h.b0,h.so,h.cz,h.pay.pos,ut,uv,cm,hg,ie,z0x0,z0x1,Z12,Z20]
   ·rcases h.far1 hg more z0x0 with Z30|Z30
    ·rcases ubS h.q.hp (by decide) (70) with Z40|Z40
     ·rcases step53 e (0) with Z50|Z50
      ·linarith only[le_max_right (T-2) 0,h.q.hv.1,h.q.ha,h.b0,h.so,hg,ie,z0x0,Z20,Z40,Z50]
      ·rcases ubS h.q.hp (by decide) (69) with Z60|Z60
       ·linarith only[le_max_right (T-2) 0,h.q.he.2,h.q.hv.1,h.q.hv.2,h.q.ha,h.b0,h.so,hg,z0x0,Z20,Z60]
       ·rcases h.vCases with Z70|⟨Z70,Z71,Z72,Z73,Z74,Z75⟩
        ·linarith only[le_max_right (T-2) 0,h.q.hL,h.q.hi,h.b0,h.so,h.cz,h.pay.pos,ut,av,cm,hg,z0x0,z0x1,Z12,Z20,Z30,Z50,Z60,Z70]
        ·linarith only[le_max_right (T-2) 0,h.q.he.2,hg,z0x0,Z20,Z40,Z71,Z73]
     ·rcases h.cash67 with Z50|⟨Z50,Z51⟩
      ·linarith only[le_max_right (T-2) 0,h.q.hL,h.q.he.1,h.q.hi,h.b0,h.so,h.cz,h.pay.pos,ut,cm,hg,ie,z0x0,z0x1,Z12,Z30,Z40,Z50]
      ·linarith only[le_max_right (T-2) 0,h.q.hL,h.q.he.1,h.q.hi,h.b0,h.so,h.cz,h.pay.pos,av,cm,hg,ie,z0x0,z0x1,Z12,Z20,Z30,Z40,Z50]
    ·linarith only[le_max_right (T-2) 0,h.q.hL,h.q.hX,h.q.he.1,h.q.hi,h.q.hv.1,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,av,yn,ya,cm,z0x0,z0x1,Z12,Z20,Z30]
  ·rcases umh (ucN mix hp) z0x0 (by decide) with ⟨Z10,Z11,Z12⟩|⟨Z10,Z11⟩
   ·rcases hf with Z20|Z20
    ·linarith only[le_max_right (T-2) 0,h.q.hX,h.q.he.1,h.q.hi,h.b0,h.so,h.cz,h.pay.pos,ut,uv,cm,hg,ie,z0x0,z0x2,Z11,Z12,Z20]
    ·linarith only[le_max_right (T-2) 0,h.q.hX,h.q.he.1,h.q.hi,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,av,cm,hg,ie,gr,z0x0,z0x2,Z11,Z12,Z20]
   ·linarith only[le_max_right (T-2) 0,h.q.hL,h.q.hX,h.q.hi,h.cz,h.pay.floor,ut,uv,av,cm,hg,ie,hw,gr,her,z0x2,Z10,Z11]
  ·obtain ⟨Z10,Z11⟩:=uqh (ucN mix hp) z0x0 (by decide)
   linarith only[le_max_right (T-2) 0,h.q.hL,h.q.hX,h.q.hi,h.cz,h.pay.floor,ut,uv,av,cm,hg,ie,hw,gr,her,z0x0,z0x2,Z11]
  ·obtain ⟨Z10,Z11⟩:=uqi (ucN mix hp) z0x0 (by decide)
   linarith only[le_max_right (T-2) 0,h.q.hL,h.q.hX,h.q.hi,h.cz,h.pay.floor,ut,uv,av,cm,hg,ie,hw,gr,her,z0x0,z0x1,Z11]
 ·intro k r e w a H G c b v i p T u z L xT yT yW yJ h lev hg ie hk hs hv hL hX cost mix jet logs
  norm_num[ubJ] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have rv:2*v≤r:=by have :=h.q.hv;have :=h.q.hr;by_cases t:v=1<;>[have :=hv t;skip]<;>omega
  obtain ⟨M,nu,lmu,xmu,nuq,rest,eqn⟩:=cost
  obtain ⟨R,nu2,lmu2,xmu2,nuq2,rest2,eqn2⟩:=mix
  obtain ⟨U67,nu,lmu,xmu,nuq,um67,ur67⟩:=uq7 nu lmu xmu nuq nu2 lmu2 xmu2 nuq2
  rcases h.step hg with g0x0|g0x0
  ·specialize eqn g0x0
   simp only[Mode53.spec,ubL,ubM] at eqn
   specialize eqn2 g0x0
   simp only[ubq,psiSpec] at eqn2
   rcases uz3 eqn eqn2 um67 ur67 (by decide) with ⟨⟨wx0,wx1⟩,⟨wx2,wx3⟩⟩|⟨⟨wx0,wx1,wx2,wx3⟩,⟨wx4,wx5,wx6,wx7⟩⟩|⟨⟨wx0,wx1,wx2,wx3⟩,⟨wx4,wx5,wx6,wx7⟩⟩|⟨⟨wx0,wx1,wx2⟩,⟨wx3,wx4,wx5⟩⟩
   ·rcases nu with Z20|Z20
    ·linarith only[le_max_right (T-2) 0,h.q.hc,h.q.he.1,h.q.hi,h.q.hv.1,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,av,yn,ya,hg,hs,hL,hX,wx0,wx1,wx3,Z20]
    ·linarith only[le_max_right (T-2) 0,h.q.hc,h.q.he.1,h.q.hi,h.b0,h.so,h.cz,h.pay.pos,ut,uv,hg,ie,hs,hL,hX,wx0,wx1,wx3,Z20]
   ·rcases nu with Z20|Z20
    ·linarith only[le_max_right (T-2) 0,h.q.hc,h.q.he.1,h.q.hi,h.q.hv.1,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,av,yn,ya,hg,hs,wx0,wx1,wx2,wx3,wx7,Z20]
    ·linarith only[le_max_right (T-2) 0,h.q.hc,h.q.he.1,h.q.hi,h.b0,h.so,h.cz,h.pay.pos,ut,uv,hg,ie,hs,wx0,wx1,wx2,wx3,wx7,Z20]
   ·rcases nu with Z20|Z20
    ·linarith only[le_max_right (T-2) 0,h.q.hc,h.q.he.1,h.q.hi,h.q.hv.1,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,av,yn,ya,hg,hs,wx0,wx1,wx2,wx3,wx7,Z20]
    ·rcases step53 k (21) with Z30|Z30
     ·linarith only[le_max_right (T-2) 0,h.q.hc,h.q.hv.1,h.b0,h.so,h.cz,h.pay.pos,um,ut,hg,ie,hk,wx0,wx1,wx2,wx3,wx7,Z20,Z30]
     ·linarith only[le_max_right (T-2) 0,h.q.hc,h.q.hi,h.b0,h.so,h.cz,h.pay.pos,ut,uv,hg,ie,hs,wx0,wx1,wx2,wx3,wx7,Z20,Z30]
   ·rcases nu with Z20|Z20
    ·linarith only[le_max_right (T-2) 0,h.q.hc,h.q.he.1,h.q.hi,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,un,av,ur,ie,hs,lmu,xmu,g0x0,wx2,wx5,Z20]
    ·linarith only[le_max_right (T-2) 0,h.q.hc,h.q.he.1,h.q.hi,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,un,ur,hs,rv,g0x0,wx0,wx1,wx2,wx5]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,ubL,ubM] at y
   have y2:=rest2 (by omega)
   simp only[ubq,psiSpec] at y2
   have y71:-384+3*U67≤yT:=by linarith only[y,um67]
   have w71:-256+2*U67≤yW:=by linarith only[y2,ur67]
   rcases nu with Z10|Z10
   ·linarith only[le_max_right (T-2) 0,h.q.he.1,h.q.hi,h.q.hv.1,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,av,yn,ya,cm,hs,hL,hX,lmu,g0x0,y71,w71,Z10]
   ·linarith only[le_max_right (T-2) 0,h.q.he.1,h.q.hi,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,ur,cm,ie,hk,rv,lmu,xmu,g0x0,y71,w71,Z10]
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
   rcases one with ⟨wax0,wax1,wax2,wax3⟩|⟨wax0,wax1,wax2⟩|⟨wax0,wax1,wax2⟩|⟨wax0,wax1⟩|⟨wax0,wax1,wax2,wax3⟩|⟨wax0,wax1,wax2⟩|⟨wax0,wax1,wax2,_⟩|⟨wax0,wax1⟩
   ·obtain ⟨Z20,Z21,Z22,Z23⟩:=compatibleMain67x0 (extra) wax0 (by decide)
    linarith only[le_max_right (T-2) 0,h.q.hv.1,h.q.hv.2,h.q.ha,h.b0,h.so,hg,hw,high.eq,wax0]
   ·obtain ⟨Z20,Z21,Z22⟩:=compatibleMain67x1 (extra) wax0 (by decide)
    linarith only[le_max_right (T-2) 0,h.q.hv.1,h.q.hv.2,h.q.ha,h.b0,h.so,hg,hw,high.eq,wax0]
   ·obtain ⟨Z20,Z21,Z22⟩:=uqj (extra) wax0 (by decide)
    linarith only[le_max_right (T-2) 0,h.q.hc,h.q.hX,h.q.hv.1,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,un,av,hg,ie,hw,high.eq,wax0,wax1,wax2,Z22]
   ·have ineq:=ex rfl rfl g0x0 wax0
    obtain ⟨Z20,Z21⟩:=uqk (extra) wax0 (by decide)
    rcases ubS h.q.hp (by decide) (57) with Z30|Z30
    ·rcases step53 i (0) with Z40|Z40
     ·linarith only[le_max_right (T-2) 0,h.q.he.2,h.q.hv.1,h.q.ha,h.b0,hg,high.eq,la,wax0,Z30,Z40]
     ·linarith only[le_max_right (T-2) 0,h.q.hc,h.q.hL,h.q.hX,h.q.hv.1,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,av,yn,ya,hg,ie,high.eq,wax0,wax1,ineq,Z40]
    ·rcases h.cash67 with Z40|⟨Z40,Z41⟩
     ·rcases h.ueM high with ⟨Z50,Z51⟩|Z50|⟨Z50,Z51,Z52,Z53⟩|⟨Z50,Z51,Z52,Z53⟩
      ·linarith only[le_max_right (T-2) 0,Z40,Z50]
      ·linarith only[le_max_right (T-2) 0,h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hi,h.cz,h.pay.pos,ut,ie,high.eq,g0x0,wax0,wax1,ineq,Z30,Z40,Z50]
      ·linarith only[le_max_right (T-2) 0,h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hi,h.b0,h.so,h.cz,h.pay.pos,ut,hg,ie,high.eq,wax0,wax1,ineq,Z40,Z51]
      ·linarith only[le_max_right (T-2) 0,h.q.he.2,h.q.hv.1,h.q.hv.2,h.b0,h.so,hg,hw,high.eq,wax0,Z52]
     ·rcases h.uCases with Z50|⟨Z50,Z51,Z52,Z53,Z54⟩
      ·linarith only[le_max_right (T-2) 0,h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hi,h.b0,h.so,h.cz,h.pay.pos,ie,g0x0,wax0,wax1,ineq,Z30,Z40,Z50]
      ·linarith only[le_max_right (T-2) 0,h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hi,h.q.hv.1,h.b0,h.so,h.cz,h.pay.pos,uv,hg,high.eq,wax0,wax1,ineq,Z40,Z52]
   ·obtain ⟨Z20,Z21,Z22,Z23⟩:=uql (extra) wax0 (by decide)
    rcases ubS h.q.hp (by decide) (51) with Z30|Z30
    ·linarith only[le_max_right (T-2) 0,h.q.hc,h.q.hv.1,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,un,av,hg,ie,high.eq,wax0,wax1,wax2,wax3,Z23,Z30]
    ·linarith only[le_max_right (T-2) 0,h.q.hc,h.q.he.1,h.q.hi,h.b0,h.so,h.cz,h.pay.pos,ut,av,ie,high.eq,g0x0,wax0,wax1,wax2,wax3,Z23,Z30]
   ·obtain ⟨Z20,Z21,Z22⟩:=uqm (extra) wax0 (by decide)
    rcases ubS h.q.hp (by decide) (44) with Z30|Z30
    ·linarith only[le_max_right (T-2) 0,h.q.hc,h.q.hL,h.q.hv.1,h.b0,h.cz,h.pay.pos,h.pay.pole.1,un,av,hg,ie,high.eq,la,wax0,wax1,wax2,Z22,Z30]
    ·rcases step53 k (83) with Z40|Z40
     ·rcases ubS (show (a-a%2)%2=0 by omega) (by decide) (0) with Z50|Z50
      ·linarith only[le_max_right (T-2) 0,h.q.hv.1,h.b0,h.so,ay,ie,high.eq,g0x0,wax0,Z30,Z40,Z50]
      ·linarith only[le_max_right (T-2) 0,h.q.hc,h.q.hL,h.q.hv.1,h.b0,h.so,h.cz,h.pay.pos,ut,av,ya,hg,ie,high.eq,wax0,wax1,wax2,Z22,Z40,Z50]
     ·rcases h.cash67 with Z50|⟨Z50,Z51⟩
      ·rcases h.vCases with Z60|⟨Z60,Z61,Z62,Z63,Z64,Z65⟩
       ·linarith only[le_max_right (T-2) 0,h.q.hc,h.q.hL,h.q.he.1,h.q.hi,h.cz,h.pay.pos,ut,g0x0,wax0,wax1,wax2,Z22,Z30,Z40,Z50,Z60]
       ·linarith only[le_max_right (T-2) 0,h.q.hc,h.q.hL,h.q.hi,h.cz,h.pay.pos,h.pay.pole.1,ie,high.eq,g0x0,wax0,wax1,wax2,Z22,Z30,Z60,Z61,Z65]
      ·linarith only[le_max_right (T-2) 0,h.q.hc,h.q.hL,h.q.hi,h.b0,h.so,h.cz,av,ie,high.eq,g0x0,wax0,wax1,wax2,Z22,Z30,Z40,Z50,Z51]
   ·obtain ⟨Z20,Z21,Z22,_⟩:=uiO (extra) wax0 (by decide)
    rcases h.ubv high with ⟨Z30,Z31⟩|⟨Z30,Z31,Z32,Z33⟩|⟨Z30,Z31,Z32,Z33⟩|⟨Z30,Z31,Z32,Z33,Z34⟩|⟨Z30,Z31,Z32,Z33,Z34⟩
    ·rcases h.cash67 with Z40|⟨Z40,Z41⟩
     ·linarith only[le_max_right (T-2) 0,Z30,Z40]
     ·rcases ubS h.q.hp (by decide) (42) with Z50|Z50
      ·linarith only[le_max_right (T-2) 0,h.q.hc,h.q.hX,h.q.he.2,h.q.hv.1,h.cz,un,av,hg,high.eq,high.w2,wax0,wax1,wax2,Z22,Z30,Z41,Z50]
      ·linarith only[le_max_right (T-2) 0,h.q.hc,h.q.hX,h.q.he.1,h.q.hi,h.cz,av,ie,high.eq,lm,g0x0,wax0,wax1,wax2,Z22,Z31,Z41,Z50]
    ·rcases ubS h.q.hp (by decide) (42) with Z40|Z40
     ·rcases step53 p (373) with Z50|Z50
      ·linarith only[le_max_right (T-2) 0,h.q.he.2,h.q.hv.1,h.q.hv.2,high.eq,g0x0,wax0,Z31,Z33,Z40,Z50]
      ·linarith only[le_max_right (T-2) 0,h.q.hc,h.q.hX,h.q.he.2,h.q.hv.1,h.cz,ut,yn,ya,hg,high.eq,high.w2,wax0,wax1,wax2,Z22,Z30,Z40,Z50]
     ·rcases ubS (show (a-a%2)%2=0 by omega) (by decide) (0) with Z50|Z50
      ·rcases step53 p (399) with Z60|Z60
       ·linarith only[le_max_right (T-2) 0,h.q.hc,h.q.hX,h.q.hv.1,h.cz,ut,ay,ie,high.eq,g0x0,wax0,wax1,wax2,Z22,Z30,Z33,Z40,Z50,Z60]
       ·linarith only[le_max_right (T-2) 0,h.q.hc,h.q.hX,h.q.he.1,h.q.hi,h.cz,ut,ay,ie,high.eq,g0x0,wax0,wax1,wax2,Z22,Z30,Z40,Z50,Z60]
      ·linarith only[le_max_right (T-2) 0,h.q.hc,h.q.hX,h.q.hi,h.cz,ut,ya,ie,high.eq,g0x0,wax0,wax1,wax2,Z22,Z30,Z31,Z32,Z33,Z50]
    ·rcases h.vCases with Z40|⟨Z40,Z41,Z42,Z43,Z44,Z45⟩
     ·rcases ubS h.q.hp (by decide) (42) with Z50|Z50
      ·linarith only[le_max_right (T-2) 0,h.q.he.2,h.q.ha,hg,lm,Z31,Z40,Z50]
      ·linarith only[le_max_right (T-2) 0,h.q.hc,h.q.hX,h.q.hi,h.cz,ut,high.eq,lm,g0x0,wax0,wax1,wax2,Z22,Z30,Z31,Z33,Z40,Z50]
     ·linarith only[le_max_right (T-2) 0,h.q.he.2,h.q.hi,high.w2,Z32,Z40,Z41]
    ·rcases ubS h.q.hp (by decide) (43) with Z40|Z40
     ·linarith only[le_max_right (T-2) 0,h.q.hc,h.q.hX,h.q.hv.1,h.cz,ut,ie,high.eq,lm,g0x0,wax0,wax1,wax2,Z22,Z30,Z31,Z33,Z40]
     ·linarith only[le_max_right (T-2) 0,h.q.hc,h.q.hX,h.q.he.1,h.q.hv.1,h.cz,ut,ie,high.eq,high.w5,g0x0,wax0,wax1,wax2,Z22,Z30,Z33,Z40]
    ·linarith only[le_max_right (T-2) 0,h.q.hc,h.q.hX,h.q.he.1,h.q.hv.1,h.cz,ut,ie,high.eq,lm,g0x0,wax0,wax1,wax2,Z22,Z30,Z31,Z33]
   ·obtain ⟨Z20,Z21⟩:=ued (extra) wax0 (by decide)
    rcases se g0x0 wax0 with ⟨Z30,Z31⟩|Z30
    ·simp only at Z31
     rcases h.ubv high with ⟨Z40,Z41⟩|⟨Z40,Z41,Z42,Z43⟩|⟨Z40,Z41,Z42,Z43⟩|⟨Z40,Z41,Z42,Z43,Z44⟩|⟨Z40,Z41,Z42,Z43,Z44⟩
     ·rcases h.cash67 with Z50|⟨Z50,Z51⟩
      ·linarith only[le_max_right (T-2) 0,Z40,Z50]
      ·linarith only[le_max_right (T-2) 0,h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hi,h.cz,av,ie,high.eq,high.w2,lm,g0x0,wax0,Z21,Z31,Z41,Z51]
     ·linarith only[le_max_right (T-2) 0,h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.cz,ut,ie,high.eq,high.w2,g0x0,wax0,Z21,Z31,Z40,Z41,Z43]
     ·linarith only[le_max_right (T-2) 0,h.q.hc,h.q.hL,h.q.hX,h.q.hi,h.cz,ut,ie,high.w2,high.w5,lm,g0x0,wax0,Z21,Z31,Z40,Z41,Z43]
     ·linarith only[le_max_right (T-2) 0,h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.cz,ut,ie,high.eq,lm,g0x0,wax0,Z21,Z31,Z40,Z41,Z43]
     ·linarith only[le_max_right (T-2) 0,h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.cz,ut,ie,high.eq,lm,g0x0,wax0,Z21,Z31,Z40,Z41,Z43]
    ·rcases h.ubv high with ⟨Z40,Z41⟩|⟨Z40,Z41,Z42,Z43⟩|⟨Z40,Z41,Z42,Z43⟩|⟨Z40,Z41,Z42,Z43,Z44⟩|⟨Z40,Z41,Z42,Z43,Z44⟩
     ·linarith only[le_max_right (T-2) 0,h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.cz,h.pay.floor,av,ie,high.eq,high.w2,lm,g0x0,wax1,Z21,Z30,Z41]
     ·linarith only[le_max_right (T-2) 0,h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.cz,ut,ie,high.eq,high.w2,g0x0,wax1,Z21,Z30,Z40,Z41,Z43]
     ·linarith only[le_max_right (T-2) 0,h.q.hc,h.q.hL,h.q.hX,h.q.hi,h.cz,ut,ie,high.w2,high.w5,lm,g0x0,wax1,Z21,Z30,Z40,Z41,Z43]
     ·linarith only[le_max_right (T-2) 0,h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.cz,ut,ie,high.eq,lm,g0x0,wax1,Z21,Z30,Z40,Z41,Z43]
     ·linarith only[le_max_right (T-2) 0,h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.cz,ut,ie,high.eq,lm,g0x0,wax1,Z21,Z30,Z40,Z41,Z43]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,ubL,ubM] at y
   have y2:=restY (by omega)
   simp only[ubq,psiSpec] at y2
   linarith only[le_max_right (T-2) 0,h.q.hL,h.q.hX,h.q.he.1,h.q.hi,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,un,av,high.eq,high.w2,lm,g0x0,g0x1,y,y2]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,ubL,ubM] at y
   have y2:=restY (by omega)
   simp only[ubq,psiSpec] at y2
   linarith only[le_max_right (T-2) 0,h.q.hL,h.q.hX,h.q.he.1,h.q.hi,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,un,av,cm,high.eq,high.w2,lm,g0x0,y,y2]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,ubL,ubM] at y
   have y2:=restY (by omega)
   simp only[ubq,psiSpec] at y2
   linarith only[le_max_right (T-2) 0,h.q.hL,h.q.hX,h.q.he.1,h.q.hi,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,un,av,high.eq,high.w2,lm,g0x0,g0x1,y,y2]
end ProximityPrize.SubmissionBinaryLower.ube.ubf
end
namespace ProximityPrize.SubmissionBinaryLower.uga.Frame
open Lean (RArray)
open FQ RationalRows ube.ubf
set_option maxRecDepth 25000
set_option maxHeartbeats 240000000
theorem LF5188 (z:Site74) (pay:∀ (d:Line53) (C E:ℤ),ule .d .psi 128 d C E → 0≤d.total 128 z.db (2*z.dt+z.du) (z.back+z.boost) z.dt z.x14 ((z.x18-z.x19)/2) z.x10 (z.x17+z.x15-z.x19) (z.x15-2*z.x19) (z.x4+z.x5) z.x5 z.x6 (z.x8-z.x27) z.joint z.cr z.xr z.sr+C*z.mix+E*z.JB):F5188 z:=by
 have h:=pay ⟨25817020,25817020,-31868253,6222845,19580030,-25802735,-4155431,0,4000000010,42215001,631770,3429832,-11398183,4000000002,1063498,6687,387521⟩ (606092) (0) ⟨by decide,by decide,by decide,jet75dk213k6⟩
 change (16309418609152+((-1263540)*z.back+((-1263540)*z.boost+((-8000000020)*z.cr+(72362302*z.db+(120341370*z.dt+(51605750*z.du+((-84430002)*z.joint+((-1212184)*z.mix+((-775042)*z.sr+((-6222845)*z.x10+((-8310862)*z.x14+(12445410*z.x15+((-39160060)*z.x17+((-3984446388)*z.x18+(3920395508*z.x19+((-51634040)*z.x4+((-51634040)*z.x5+(63736506*z.x6+(-13374)*z.xr)))))))))))))))))))≤0
 norm_num [Line53.total,Line53.offset] at h
 linear_combination (2:ℚ)/1*h
end ProximityPrize.SubmissionBinaryLower.uga.Frame

section
set_option maxHeartbeats 95000000
set_option maxRecDepth 7600
namespace ProximityPrize.SubmissionBinaryLower.ube.ubf
theorem cast75xh33k0:Rules53 .a 64 ⟨17686410,17686410,20,4008419,6030880,-10039158,-760316,0,1951307,10,264976,945327,-5105133,835269,405952,618457,108404⟩:=by
 constructor
 ·intro k r e w a H c b v i p T u z L xT yT h lev hb0 hz cost
  norm_num[ubJ] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ez,ezr,erz,kz,kwz,az,ar⟩:=h.noG hz
  simp only[Mode53.zero,Zero,Mode53.spec] at cost
  rcases cost with ⟨z0x0,z0x1,z0x2,z0x3⟩|⟨z0x0,z0x1,z0x2,z0x3,z0x4⟩|⟨z0x0,z0x1⟩|⟨z0x0,z0x1,z0x2⟩|⟨z0x0,z0x1⟩|⟨z0x0,z0x1,z0x2⟩|⟨z0x0,z0x1,z0x2⟩|⟨z0x0,z0x1⟩
  ·rcases ubS (show (a-a%2)%2=0 by omega) (by decide) (0) with Z10|Z10
   ·rcases h.ucJ with ⟨Z20,Z21⟩|⟨Z20,Z21⟩|⟨Z20,Z21,Z22,Z23⟩|⟨Z20,Z21,Z22,Z23⟩|⟨Z20,Z21,Z22,Z23⟩|⟨Z20,Z21,Z22,Z23⟩|⟨Z20,Z21,Z22,Z23⟩
    ·linarith only[h.q.hc,h.q.hi,h.q.hv.1,h.b0,h.so,h.cz,h.pay.pos,un,ue,erz,z0x0,z0x1,z0x2,z0x3,Z20]
    ·rcases h.neg hz with Z30|⟨Z30,Z31⟩
     ·linarith only[h.q.hc,h.q.hi,h.q.hv.1,h.q.hs,h.cz,h.pay.pos,re,ut,erz,z0x0,z0x1,z0x2,z0x3,Z20]
     ·linarith only[h.q.hc,h.q.hi,h.q.hv.1,h.cz,h.pay.pos,un,ut,ue,kwz,z0x0,z0x1,z0x2,z0x3,Z30]
    ·linarith only[h.q.hc,h.q.he.2,h.q.hi,h.q.hv.1,h.cz,h.pay.pos,ut,ay,z0x0,z0x1,z0x2,z0x3,Z10,Z20,Z21,Z22]
    ·linarith only[h.q.hc,h.q.he.2,h.q.hi,h.q.hv.1,h.cz,h.pay.pos,ut,ay,z0x0,z0x1,z0x2,z0x3,Z10,Z20,Z21,Z22]
    ·linarith only[h.q.hc,h.q.he.2,h.q.hi,h.q.hv.1,h.cz,h.pay.pos,ut,ay,z0x0,z0x1,z0x2,z0x3,Z10,Z20,Z21,Z22]
    ·linarith only[h.q.hc,h.q.he.2,h.q.hi,h.q.hv.1,h.cz,ut,ay,z0x0,z0x1,z0x2,z0x3,Z10,Z20,Z21,Z22,Z23]
    ·linarith only[h.q.hc,h.q.he.2,h.q.hi,h.q.hv.1,h.cz,ut,ay,z0x0,z0x1,z0x2,z0x3,Z10,Z20,Z21,Z22,Z23]
   ·linarith only[h.q.hc,h.q.hi,h.q.hv.1,h.cz,h.pay.pos,h.pay.pole.1,h.limit,ut,ue,ya,erz,z0x0,z0x1,z0x2,z0x3,Z10]
  ·rcases h.ucJ with ⟨Z10,Z11⟩|⟨Z10,Z11⟩|⟨Z10,Z11,Z12,Z13⟩|⟨Z10,Z11,Z12,Z13⟩|⟨Z10,Z11,Z12,Z13⟩|⟨Z10,Z11,Z12,Z13⟩|⟨Z10,Z11,Z12,Z13⟩
   ·linarith only[h.q.hc,h.q.hi,h.q.hv.1,h.q.hs,h.pay.pos,ue,erz,kwz,z0x0,z0x1,z0x2,z0x3,z0x4,Z10]
   ·linarith only[h.q.hc,h.q.hi,h.q.hv.1,h.q.hs,h.pay.pos,un,ut,ue,erz,z0x0,z0x1,z0x2,z0x3,z0x4]
   ·linarith only[h.q.hc,h.q.he.2,h.q.hi,h.q.hv.1,h.pay.pos,ut,erz,z0x0,z0x1,z0x2,z0x3,z0x4,Z10,Z11,Z12]
   ·linarith only[h.q.hc,h.q.he.2,h.q.hi,h.q.hv.1,h.pay.pos,ut,erz,z0x0,z0x1,z0x2,z0x3,z0x4,Z10,Z11,Z12]
   ·linarith only[h.q.hc,h.q.he.2,h.q.hi,h.q.hv.1,h.pay.pos,ut,erz,z0x0,z0x1,z0x2,z0x3,z0x4,Z10,Z11,Z12]
   ·linarith only[h.q.hc,h.q.he.2,h.q.hi,h.q.hv.1,ut,erz,z0x0,z0x1,z0x2,z0x3,z0x4,Z10,Z11,Z12,Z13]
   ·linarith only[h.q.hc,h.q.he.2,h.q.hi,h.q.hv.1,ut,erz,z0x0,z0x1,z0x2,z0x3,z0x4,Z10,Z11,Z12,Z13]
  ·rcases h.noGPay with Z10|⟨Z10,Z11⟩|Z10
   ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hv.2,h.cz,h.pay.pos,um,ut,erz,az,z0x0,z0x1,Z10]
   ·rcases h.cash67 with Z20|⟨Z20,Z21⟩
    ·linarith only[Z10,Z20]
    ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hi,h.q.hv.1,h.cz,h.pay.floor,av,ur,yn,ya,erz,z0x0,z0x1,Z21]
   ·rcases h.ucJ with ⟨Z20,Z21⟩|⟨Z20,Z21⟩|⟨Z20,Z21,Z22,Z23⟩|⟨Z20,Z21,Z22,Z23⟩|⟨Z20,Z21,Z22,Z23⟩|⟨Z20,Z21,Z22,Z23⟩|⟨Z20,Z21,Z22,Z23⟩
    ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hv.2,h.cz,av,ezr,erz,az,z0x0,z0x1,Z10,Z21]
    ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.2,h.q.hv.1,h.cz,h.limit,ut,ue,ez,z0x0,z0x1,Z10,Z20,Z21]
    ·rcases h.ucM with Z30|Z30|Z30|Z30|⟨Z30,Z31⟩|Z30|Z30|Z30
     ·linarith only[Z20,Z30]
     ·linarith only[Z21,Z30]
     ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hi,h.q.hv.1,h.cz,re,ut,erz,hz.hw,z0x0,z0x1,Z20,Z23,Z30]
     ·rcases ubS h.q.hp (by decide) (5) with Z40|Z40
      ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hi,h.q.hv.1,h.cz,h.limit,ut,erz,hz.hw,z0x0,z0x1,Z10,Z20,Z30]
      ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hi,h.q.hv.1,h.cz,h.pay.floor,ut,erz,az,hz.hw,z0x0,z0x1,Z20,Z40]
     ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hi,h.q.hv.1,h.cz,h.limit,un,ut,ezr,erz,hz.hw,z0x0,z0x1,Z31]
     ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hi,h.q.hv.1,h.cz,ut,ezr,erz,hz.hw,z0x0,z0x1,Z20,Z22,Z30]
     ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hi,h.q.hv.1,h.cz,h.limit,un,ut,ezr,erz,hz.hw,z0x0,z0x1,Z30]
     ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hi,h.q.hv.1,h.cz,h.limit,re,ut,erz,hz.hw,z0x0,z0x1,Z20,Z30]
    ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.2,h.q.hi,h.q.hv.1,h.cz,h.limit,un,ut,ue,erz,z0x0,z0x1,Z23]
    ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hi,h.q.hv.1,h.q.ha,h.cz,ut,ue,erz,z0x0,z0x1,Z20,Z22,Z23]
    ·rcases h.neg hz with Z30|⟨Z30,Z31⟩
     ·rcases h.zero67 with Z40|Z40|Z40|⟨Z40,Z41⟩|Z40|Z40|Z40
      ·linarith only[Z20,Z40]
      ·linarith only[Z21,Z40]
      ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hi,h.q.hv.1,h.cz,h.limit,ut,erz,z0x0,z0x1,Z20,Z23,Z40]
      ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hi,h.q.hv.1,h.cz,h.limit,re,ut,erz,hz.hw,z0x0,z0x1,Z20,Z41]
      ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hi,h.q.hv.1,h.cz,ut,ue,erz,hz.hw,z0x0,z0x1,Z20,Z23,Z40]
      ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hi,h.q.hv.1,h.cz,h.limit,re,ut,erz,hz.hw,z0x0,z0x1,Z20,Z40]
      ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hi,h.q.hv.1,h.cz,h.limit,re,ut,erz,hz.hw,z0x0,z0x1,Z20,Z40]
     ·rcases h.zero67 with Z40|Z40|Z40|⟨Z40,Z41⟩|Z40|Z40|Z40
      ·linarith only[Z20,Z40]
      ·linarith only[Z21,Z40]
      ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hi,h.q.hv.1,h.q.hr,h.cz,h.limit,un,ut,ezr,z0x0,z0x1,Z30,Z40]
      ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hi,h.q.hv.1,h.q.hr,h.cz,h.limit,re,ut,z0x0,z0x1,Z20,Z30,Z41]
      ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hi,h.q.hv.1,h.q.hr,h.q.ha,h.cz,re,ut,z0x0,z0x1,Z20,Z30,Z40]
      ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hi,h.q.hv.1,h.q.hr,h.cz,h.limit,un,ut,ue,z0x0,z0x1,Z30,Z40]
      ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hi,h.q.hv.1,h.q.hr,h.cz,h.limit,un,ut,ue,z0x0,z0x1,Z30,Z40]
    ·rcases h.zero67 with Z30|Z30|Z30|⟨Z30,Z31⟩|Z30|Z30|Z30
     ·linarith only[Z20,Z30]
     ·linarith only[Z21,Z30]
     ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hi,h.q.hv.1,h.cz,h.limit,ut,erz,hz.hw,z0x0,z0x1,Z20,Z23,Z30]
     ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hi,h.q.hv.1,h.q.hr,h.cz,h.limit,ut,erz,z0x0,z0x1,Z20,Z31]
     ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hi,h.q.hv.1,h.q.hr,h.cz,ut,erz,z0x0,z0x1,Z20,Z23,Z30]
     ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hi,h.q.hv.1,h.q.hr,h.cz,h.limit,ut,erz,z0x0,z0x1,Z20,Z30]
     ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hi,h.q.hv.1,h.q.hr,h.cz,h.limit,ut,erz,z0x0,z0x1,Z20,Z30]
  ·rcases h.noGPay with Z10|⟨Z10,Z11⟩|Z10
   ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hv.2,h.pay.pos,um,ut,erz,az,z0x0,z0x1,z0x2,Z10]
   ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hr,h.pay.floor,av,ur,ezr,erz,z0x0,z0x1,z0x2,Z11]
   ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hv.2,h.pay.pole.1,ut,av,erz,az,z0x0,z0x1,z0x2,Z10]
  ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hv.2,h.cz,h.pay.floor,um,rb,ezr,erz,az,z0x0,z0x1]
  ·rcases ubS h.q.hp (by decide) (7) with Z10|Z10
   ·linarith only[h.q.hv.1,ez,kwz,z0x0,Z10]
   ·rcases h.cash67 with Z20|⟨Z20,Z21⟩
    ·rcases h.ucJ with ⟨Z30,Z31⟩|⟨Z30,Z31⟩|⟨Z30,Z31,Z32,Z33⟩|⟨Z30,Z31,Z32,Z33⟩|⟨Z30,Z31,Z32,Z33⟩|⟨Z30,Z31,Z32,Z33⟩|⟨Z30,Z31,Z32,Z33⟩
     ·linarith only[Z20,Z30]
     ·linarith only[h.q.hc,h.q.hL,h.q.he.2,h.q.hi,h.q.hv.1,h.b0,h.so,h.cz,h.pay.pos,ut,z0x0,z0x1,z0x2,Z10,Z20]
     ·linarith only[h.q.hc,h.q.hL,h.q.he.2,h.q.hi,h.q.hv.1,h.b0,h.so,h.cz,h.pay.pos,ut,z0x0,z0x1,z0x2,Z20,Z31,Z32]
     ·linarith only[h.q.hc,h.q.hL,h.q.he.2,h.q.hi,h.q.hv.1,h.b0,h.so,h.cz,ut,z0x0,z0x1,z0x2,Z20,Z31,Z32,Z33]
     ·linarith only[h.q.hc,h.q.hL,h.q.he.2,h.q.hi,h.q.hv.1,h.b0,h.so,h.cz,h.pay.pos,ut,z0x0,z0x1,z0x2,Z20,Z31,Z32]
     ·linarith only[h.q.hc,h.q.hL,h.q.he.2,h.q.hi,h.q.hv.1,h.b0,h.so,h.cz,ut,z0x0,z0x1,z0x2,Z20,Z31,Z32,Z33]
     ·linarith only[h.q.hc,h.q.hL,h.q.he.2,h.q.hi,h.q.hv.1,h.b0,h.so,h.cz,ut,z0x0,z0x1,z0x2,Z20,Z31,Z32,Z33]
    ·linarith only[h.q.hc,h.q.hL,h.q.he.2,h.q.hi,h.q.hv.1,h.cz,h.pay.pos,av,uk,z0x0,z0x1,z0x2,Z10,Z20,Z21]
  ·rcases ubS h.q.hp (by decide) (7) with Z10|Z10
   ·linarith only[h.q.hv.1,ez,kwz,z0x0,Z10]
   ·rcases h.cash67 with Z20|⟨Z20,Z21⟩
    ·rcases h.ucJ with ⟨Z30,Z31⟩|⟨Z30,Z31⟩|⟨Z30,Z31,Z32,Z33⟩|⟨Z30,Z31,Z32,Z33⟩|⟨Z30,Z31,Z32,Z33⟩|⟨Z30,Z31,Z32,Z33⟩|⟨Z30,Z31,Z32,Z33⟩
     ·linarith only[Z20,Z30]
     ·rcases ubS (show (a-a%2)%2=0 by omega) (by decide) (0) with Z40|Z40
      ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hi,h.q.hv.1,h.b0,h.so,h.pay.pos,ut,ay,z0x0,z0x1,z0x2,Z10,Z20,Z31,Z40]
      ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.2,h.q.hi,h.q.hv.1,h.b0,h.so,h.pay.pos,ut,z0x0,z0x1,z0x2,Z10,Z20]
     ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.2,h.q.hi,h.q.hv.1,h.b0,h.so,h.pay.pos,ut,z0x0,z0x1,z0x2,Z20,Z31,Z32]
     ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.2,h.q.hi,h.q.hv.1,h.b0,h.so,ut,z0x0,z0x1,z0x2,Z20,Z31,Z32,Z33]
     ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.2,h.q.hi,h.q.hv.1,h.b0,h.so,h.pay.pos,ut,z0x0,z0x1,z0x2,Z20,Z31,Z32]
     ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.2,h.q.hi,h.q.hv.1,h.b0,h.so,ut,z0x0,z0x1,z0x2,Z20,Z31,Z32,Z33]
     ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.2,h.q.hi,h.q.hv.1,h.b0,h.so,ut,z0x0,z0x1,z0x2,Z20,Z31,Z32,Z33]
    ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.2,h.q.hi,h.q.hv.1,h.pay.pos,av,uk,z0x0,z0x1,z0x2,Z10,Z20,Z21]
  ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.2,h.q.hi,h.q.hv.1,h.cz,h.pay.pos,h.pay.pole.1,ut,uk,kwz,z0x0,z0x1]
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hb0 hg ie hw hf hp cost
  norm_num[ubJ] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ef,gr,her,lf⟩:=h.outside hg hw hf
  simp only[Mode53.far,Mode53.spec] at cost
  rcases ucN cost hp with ⟨z0x0,z0x1⟩|⟨z0x0,z0x1,z0x2⟩|⟨z0x0,z0x1,z0x2⟩|⟨z0x0,z0x1⟩
  ·rcases hf with Z10|Z10
   ·linarith only[h.q.hL,h.q.hX,h.q.he.2,h.q.hi,h.q.hv.1,h.b0,h.so,h.cz,h.pay.pos,um,ut,uk,cm,hg,z0x1,Z10]
   ·linarith only[h.q.hL,h.q.hX,h.q.he.2,h.q.hi,h.q.hv.1,h.b0,h.so,h.cz,h.pay.pos,ut,av,yn,ya,cm,hg,z0x0,z0x1,Z10]
  ·rcases hf with Z10|Z10
   ·linarith only[h.q.hL,h.q.hX,h.q.he.2,h.q.hi,h.q.hv.1,h.b0,h.so,h.cz,h.pay.pos,um,ut,cm,hg,z0x0,z0x2,Z10]
   ·linarith only[h.q.hL,h.q.hX,h.q.he.2,h.q.hi,h.q.hv.1,h.b0,h.so,h.cz,h.pay.pos,ut,av,yn,ya,cm,hg,z0x1,z0x2,Z10]
  ·rcases hf with Z10|Z10
   ·linarith only[h.q.hX,h.q.he.2,h.q.hi,h.q.hv.1,h.b0,h.so,h.cz,h.pay.pos,um,ut,cm,hg,z0x0,z0x1,z0x2,Z10]
   ·rcases h.bucket hg with Z20|⟨Z20,Z21⟩|⟨Z20,Z21⟩|⟨Z20,Z21⟩
    ·linarith only[h.q.hc,h.q.hX,h.q.he.2,h.q.hi,h.q.hv.1,h.b0,h.cz,h.pay.pos,ut,av,ef,her,z0x0,z0x1,z0x2,Z10,Z20]
    ·linarith only[h.q.hX,h.q.he.2,h.q.hi,h.q.hv.1,h.b0,h.so,h.cz,h.pay.pos,ut,av,yn,ya,z0x0,z0x1,z0x2,Z10,Z20,Z21]
    ·linarith only[h.q.hX,h.q.he.2,h.q.hi,h.q.hv.1,h.b0,h.so,h.cz,h.pay.pos,ut,av,yn,ya,cm,z0x0,z0x1,z0x2,Z10,Z20]
    ·linarith only[h.q.hX,h.q.he.2,h.q.hi,h.q.hv.1,h.b0,h.so,h.cz,h.pay.pos,ut,av,yn,ya,z0x0,z0x1,z0x2,Z10,Z20,Z21]
  ·linarith only[h.q.hL,h.q.hX,h.q.he.2,h.q.hi,h.q.hv.1,h.cz,h.pay.floor,um,ut,av,cm,hw,gr,her,z0x0,z0x1]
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
    ·linarith only[h.q.hc,h.q.he.2,h.q.hi,h.q.hv.1,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,av,yn,ya,hg,hk,hL,hX,Z10,Z11,Z20]
    ·linarith only[h.q.hc,h.q.he.2,h.q.hi,h.q.hv.1,h.b0,h.so,h.cz,h.pay.pos,um,ut,hg,hk,hL,hX,Z10,Z11,Z20]
   ·rcases nu with Z20|Z20
    ·linarith only[h.q.hc,h.q.he.2,h.q.hi,h.q.hv.1,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,av,yn,ya,hg,hk,Z10,Z11,Z12,Z13,Z20]
    ·linarith only[h.q.hc,h.q.he.2,h.q.hi,h.q.hv.1,h.b0,h.so,h.cz,h.pay.pos,um,ut,hg,hk,Z10,Z11,Z12,Z13,Z20]
   ·rcases nu with Z20|Z20
    ·linarith only[h.q.hc,h.q.he.2,h.q.hi,h.q.hv.1,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,av,yn,ya,hg,hk,Z10,Z11,Z12,Z13,Z20]
    ·rcases h.cash67 with Z30|⟨Z30,Z31⟩
     ·linarith only[h.q.hc,h.q.he.2,h.q.hi,h.q.hv.1,h.b0,h.so,h.cz,h.pay.pos,ut,hg,hk,Z10,Z11,Z12,Z13,Z20,Z30]
     ·linarith only[h.q.hc,h.q.he.2,h.q.hi,h.q.hv.1,h.b0,h.so,h.cz,h.pay.pos,um,hg,hk,Z10,Z11,Z12,Z13,Z20,Z30]
   ·rcases nu with Z20|Z20
    ·linarith only[h.q.hc,h.q.he.2,h.q.hi,h.q.hv.1,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,av,ue,yn,ya,hg,hk,lmu,xmu,Z12,Z20]
    ·rcases uca nuq with Z30|⟨Z30,Z31⟩
     ·linarith only[h.q.hc,h.q.he.2,h.q.hi,h.q.hv.1,h.b0,h.so,h.cz,h.pay.pos,um,ut,hk,g0x0,Z10,Z11,Z12,Z20,Z30]
     ·rcases step53 e (0) with Z40|Z40
      ·linarith only[h.q.hc,h.q.hi,h.q.hv.1,h.q.hr,h.q.hK,h.cz,h.pay.pos,ut,uk,hs,g0x0,Z10,Z11,Z12,Z40]
      ·rcases step53 k (0) with Z50|Z50
       ·linarith only[h.q.hc,h.q.hv.1,h.b0,h.so,h.cz,h.pay.pos,re,ut,uk,hk,g0x0,Z10,Z11,Z12,Z40,Z50]
       ·linarith only[h.q.hc,h.q.he.2,h.q.hi,h.q.hv.1,h.cz,h.pay.pos,h.pay.pole.1,ue,hk,g0x0,Z10,Z11,Z12,Z50]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,ubL,ubM] at y
   rcases nu with Z10|Z10
   ·linarith only[h.q.he.2,h.q.hi,h.q.hv.1,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,av,yn,ya,cm,hk,hL,lmu,xmu,g0x0,y,Z10]
   ·rcases uca nuq with Z20|⟨Z20,Z21⟩
    ·linarith only[h.q.he.2,h.q.hi,h.q.hv.1,h.b0,h.so,h.cz,h.pay.pos,um,ut,cm,hk,lmu,xmu,g0x0,y,Z10,Z20]
    ·rcases step53 k (0) with Z30|Z30
     ·linarith only[h.q.hv.1,h.b0,h.so,h.cz,h.pay.pos,re,un,ut,ue,cm,hk,xmu,g0x0,y,Z20,Z21,Z30]
     ·linarith only[h.q.he.2,h.q.hi,h.q.hv.1,h.cz,h.pay.pos,h.pay.pole.1,ue,cm,hk,xmu,g0x0,y,Z20,Z21,Z30]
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
   ·linarith only[h.q.hc,h.q.hX,h.q.he.2,h.q.hv.1,h.b0,h.so,h.cz,h.pay.pos,ut,av,hg,hw,high.eq,la,wax0,wax1,wax2]
   ·rcases ubS h.q.hp (by decide) (28) with Z20|Z20
    ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.2,h.q.hv.1,h.b0,h.cz,h.pay.pos,ut,av,yn,ya,hg,high.eq,la,wax0,wax1,Z20]
    ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.2,h.q.hi,h.q.hv.1,h.b0,h.so,h.cz,h.pay.pos,ut,av,high.eq,g0x0,wax0,wax1,Z20]
   ·rcases ubS h.q.hp (by decide) (25) with Z20|Z20
    ·linarith only[h.q.hc,h.q.he.2,h.q.hv.1,h.b0,h.cz,h.pay.pos,ut,av,yn,ya,hg,high.eq,la,wax0,wax1,wax2,wax3,Z20]
    ·linarith only[h.q.hc,h.q.he.2,h.q.hi,h.q.hv.1,h.b0,h.so,h.cz,h.pay.pos,um,ut,g0x0,wax0,wax1,wax2,wax3,Z20]
   ·rcases ubS h.q.hp (by decide) (22) with Z20|Z20
    ·linarith only[h.q.hc,h.q.hL,h.q.he.2,h.q.hi,h.q.hv.1,h.b0,h.cz,h.pay.pos,ut,av,yn,ya,hg,high.eq,la,wax0,wax1,wax2]
    ·linarith only[h.q.hc,h.q.hL,h.q.he.2,h.q.hi,h.q.hv.1,h.b0,h.so,h.cz,h.pay.pos,um,ut,g0x0,wax0,wax1,wax2,Z20]
   ·rcases h.ubv high with ⟨Z20,Z21⟩|⟨Z20,Z21,Z22,Z23⟩|⟨Z20,Z21,Z22,Z23⟩|⟨Z20,Z21,Z22,Z23,Z24⟩|⟨Z20,Z21,Z22,Z23,Z24⟩
    ·rcases h.cash67 with Z30|⟨Z30,Z31⟩
     ·linarith only[Z20,Z30]
     ·linarith only[h.q.hc,h.q.hX,h.q.he.2,h.q.hi,h.q.hv.1,h.cz,h.pay.floor,av,yn,ya,high.eq,lm,g0x0,wax0,wax1,wax2,Z31]
    ·rcases h.ueM high with ⟨Z30,Z31⟩|Z30|⟨Z30,Z31,Z32,Z33⟩|⟨Z30,Z31,Z32,Z33⟩
     ·linarith only[Z20,Z30]
     ·rcases ubS h.q.hp (by decide) (21) with Z40|Z40
      ·rcases step53 p (194) with Z50|Z50
       ·linarith only[h.q.hc,h.q.hX,h.q.hv.1,h.q.ha,h.cz,ut,high.eq,high.w2,lm,g0x0,wax0,wax1,wax2,Z20,Z22,Z23]
       ·linarith only[h.q.hc,h.q.hX,h.q.he.2,h.q.hi,h.q.hv.1,h.q.ha,h.cz,ut,high.eq,g0x0,wax0,wax1,wax2,Z20,Z22,Z50]
      ·linarith only[h.q.hc,h.q.hX,h.q.he.1,h.q.hi,h.q.hv.1,h.cz,ut,high.eq,g0x0,wax0,wax1,wax2,Z20,Z23,Z30,Z40]
     ·linarith only[h.q.hc,h.q.hX,h.q.hi,h.q.hv.1,h.cz,ut,high.eq,g0x0,wax0,wax1,wax2,Z20,Z21,Z22,Z31,Z33]
     ·linarith only[h.q.hc,h.q.hX,h.q.hi,h.q.hv.1,h.cz,ut,high.eq,g0x0,wax0,wax1,wax2,Z20,Z21,Z22,Z31,Z33]
    ·rcases h.ueM high with ⟨Z30,Z31⟩|Z30|⟨Z30,Z31,Z32,Z33⟩|⟨Z30,Z31,Z32,Z33⟩
     ·linarith only[Z20,Z30]
     ·rcases ubS h.q.hp (by decide) (21) with Z40|Z40
      ·linarith only[h.q.hc,h.q.hX,h.q.he.2,h.q.hi,h.cz,ut,high.eq,high.w2,lm,g0x0,wax0,wax1,wax2,Z20,Z23,Z40]
      ·linarith only[h.q.hi,high.eq,high.w2,g0x0,Z21,Z22,Z30,Z40]
     ·linarith only[h.q.hc,h.q.hX,h.q.hi,h.q.hv.1,h.cz,ut,high.eq,g0x0,wax0,wax1,wax2,Z20,Z21,Z31,Z32,Z33]
     ·rcases ubS h.q.hp (by decide) (25) with Z40|Z40
      ·rcases ubS h.q.hp (by decide) (21) with Z50|Z50
       ·linarith only[h.q.he.2,h.q.hv.2,hg,lm,Z21,Z31,Z50]
       ·linarith only[h.q.hc,h.q.hX,h.q.he.2,h.q.hi,h.cz,ut,high.eq,high.w2,high.w5,g0x0,wax0,wax1,wax2,Z20,Z33,Z50]
      ·linarith only[h.q.hc,h.q.hX,h.q.he.2,h.q.hi,h.q.hv.1,h.cz,h.pay.floor,ut,high.eq,high.w5,g0x0,wax0,wax1,wax2,Z20,Z40]
    ·linarith only[h.q.hc,h.q.hX,h.q.hv.1,h.q.hv.2,h.cz,ut,ie,high.eq,lm,g0x0,wax0,wax1,wax2,Z20,Z21,Z23]
    ·linarith only[h.q.hc,h.q.hX,h.q.hv.1,h.q.hv.2,h.cz,ut,ie,high.eq,lm,g0x0,wax0,wax1,wax2,Z20,Z21,Z23]
   ·rcases se g0x0 wax0 with ⟨Z20,Z21⟩|Z20
    ·simp only at Z21
     linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.2,h.q.hv.1,h.cz,h.pay.floor,ut,av,yn,ya,high.eq,high.w2,lm,g0x0,wax0,wax1]
    ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.2,h.q.hv.1,h.cz,h.pay.floor,ut,av,yn,ya,high.eq,high.w2,lm,g0x0,wax1,Z20]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,ubL,ubM] at y
   rcases hb2 g0x0 with Z10|⟨Z10,Z11⟩|Z10
   ·linarith only[h.q.hL,h.q.hX,h.q.he.2,h.q.hi,h.q.hv.1,h.b0,h.cz,h.pay.pos,ut,av,yn,ya,high.eq,la,g0x0,g0x1,y,Z10]
   ·linarith only[h.q.hX,h.q.he.2,h.q.hi,h.q.hv.1,h.b0,h.cz,h.pay.pos,ut,av,yn,ya,high.eq,la,g0x0,g0x1,y,Z10,Z11]
   ·linarith only[h.q.hL,h.q.hX,h.q.he.2,h.q.hv.1,h.cz,h.pay.pos,h.pay.floor,ut,av,yn,ya,high.eq,lm,g0x0,g0x1,y,Z10]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,ubL,ubM] at y
   rcases hb3 g0x0 with Z10|⟨Z10,Z11,Z12⟩|Z10
   ·linarith only[h.q.hL,h.q.hX,h.q.he.2,h.q.hi,h.q.hv.1,h.b0,h.cz,h.pay.pos,ut,av,yn,ya,cm,high.eq,la,g0x0,y,Z10]
   ·linarith only[h.q.he.2,h.q.hi,h.q.hv.1,h.b0,h.cz,h.pay.pos,h.pay.pole.1,ut,av,cm,high.eq,la,g0x0,y,Z10,Z11,Z12]
   ·linarith only[h.q.hL,h.q.hX,h.q.he.2,h.q.hv.1,h.cz,h.pay.floor,ut,av,yn,ya,cm,high.eq,high.w2,lm,g0x0,y,Z10]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,ubL,ubM] at y
   linarith only[h.q.hL,h.q.hX,h.q.he.2,h.q.hi,h.q.hv.1,h.b0,h.cz,h.pay.pos,ut,av,yn,ya,high.eq,lm,la,g0x0,g0x1,y]
end ProximityPrize.SubmissionBinaryLower.ube.ubf
end
namespace ProximityPrize.SubmissionBinaryLower.uga.Frame
open Lean (RArray)
open FQ RationalRows ube.ubf
set_option maxRecDepth 25000
set_option maxHeartbeats 240000000
theorem LF5260 (z:Site74) (pay:∀ (d:Line53),ub6 .a 64 d → 0≤d.total 64 z.db (2*z.dt+z.du) z.back z.dt z.x14 ((z.x18-z.x19)/2) z.x10 (z.x17+z.x15-z.x19) (z.x15-2*z.x19) (z.x4+z.x5) z.x5 z.x6 (z.x8-z.x27) z.joint z.cr z.xr z.sr):F5260 z:=by
 have h:=pay ⟨17686410,17686410,20,4008419,6030880,-10039158,-760316,0,1951307,10,264976,945327,-5105133,835269,405952,618457,108404⟩ ⟨by decide,by decide,by decide,cast75xh33k0⟩
 change (6150421012480+((-529952)*z.back+((-3902614)*z.cr+(29616068*z.db+(46917016*z.dt+(20078598*z.du+((-20)*z.joint+((-216808)*z.sr+((-4008419)*z.x10+((-1520632)*z.x14+(8016556*z.x15+((-12061760)*z.x17+(5030180*z.x18+((-33125052)*z.x19+((-35372820)*z.x4+((-35372820)*z.x5+((-40)*z.x6+(-1236914)*z.xr)))))))))))))))))≤0
 norm_num [Line53.total,Line53.offset] at h
 linear_combination (2:ℚ)/1*h
end ProximityPrize.SubmissionBinaryLower.uga.Frame

section
set_option maxHeartbeats 95000000
set_option maxRecDepth 7600
namespace ProximityPrize.SubmissionBinaryLower.ube.ubf
theorem cast75xbig271k0:MixRules62 .psi 2048 ⟨18634892,15617016,-22356506,4711866,12361245,-17072971,-3440298,0,862944,23476774,271738,1832332,-6601110,456817,641892,122477,393311⟩ 21071:=by
 constructor
 ·intro k r e w a H c b v i p T u z L xT yT yW h lev hb0 hz cost mix
  norm_num[ubJ] at lev
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ez,ezr,erz,kz,kwz,az,ar⟩:=h.noG hz
  simp only[Zero,ubq,psiSpec] at mix
  change Zero45 _ _ _ _ _ at cost
  rcases cost with ⟨z0x0,z0x1,z0x2,z0x3⟩|⟨z0x0,z0x1⟩|⟨z0x0,z0x1⟩|⟨z0x0,z0x1⟩|⟨z0x0,z0x1⟩
  ·rcases uqn (mix) z0x0 (by omega) with ⟨Z10,Z11,Z12,Z13⟩|⟨Z10,Z11,Z12,Z13,Z14⟩
   ·rcases h.cash67 with Z20|⟨Z20,Z21⟩
    ·rcases h.ucJ with ⟨Z30,Z31⟩|⟨Z30,Z31⟩|⟨Z30,Z31,Z32,Z33⟩|⟨Z30,Z31,Z32,Z33⟩|⟨Z30,Z31,Z32,Z33⟩|⟨Z30,Z31,Z32,Z33⟩|⟨Z30,Z31,Z32,Z33⟩
     ·linarith only[lev,Z20,Z30]
     ·rcases ubS h.q.hp (by omega) (0) with Z40|Z40
      ·rcases step53 i (0) with Z50|Z50
       ·linarith only[lev,h.q.hc,h.q.hr,h.b0,h.bi,h.cz,h.pay.pos,re,un,ut,ezr,erz,z0x0,z0x1,z0x2,z0x3,Z13]
       ·rcases step53 k (-1) with Z60|Z60
        ·linarith only[lev,h.q.hc,h.q.hv.1,h.q.hr,h.so,h.cz,h.pay.pos,h.pay.pole.1,uk,ez,z0x1,z0x2,z0x3,Z10,Z13,Z50,Z60]
        ·linarith only[lev,h.q.hc,h.q.hv.2,h.q.hr,h.bi,h.cz,h.pay.pos,h.pay.pole.1,ez,ezr,z0x0,z0x1,z0x2,z0x3,Z13,Z50,Z60]
      ·linarith only[lev,h.q.hc,h.q.hi,h.bi,h.cz,h.pay.pos,ut,uv,ez,erz,kz,z0x1,z0x2,z0x3,Z13,Z20,Z40]
     ·linarith only[lev,h.q.hc,h.q.he.2,h.q.hi,h.bi,h.cz,h.pay.pos,ut,ez,erz,z0x0,z0x1,z0x2,z0x3,Z13,Z20,Z31,Z32]
     ·linarith only[lev,h.q.hc,h.q.he.2,h.q.hi,h.bi,h.cz,h.pay.pos,ut,ez,erz,z0x0,z0x1,z0x2,z0x3,Z13,Z20,Z31,Z32]
     ·linarith only[lev,h.q.hc,h.q.he.2,h.q.hi,h.bi,h.cz,h.pay.pos,ut,ez,erz,z0x0,z0x1,z0x2,z0x3,Z13,Z20,Z31,Z32]
     ·linarith only[lev,h.q.hc,h.q.he.2,h.q.hv.1,h.bi,h.cz,ut,ez,erz,z0x0,z0x1,z0x2,z0x3,Z13,Z20,Z31,Z32,Z33]
     ·linarith only[lev,h.q.hc,h.q.he.2,h.q.hv.1,h.bi,h.cz,ut,ez,erz,z0x0,z0x1,z0x2,z0x3,Z13,Z20,Z31,Z32,Z33]
    ·rcases ubS h.q.hp (by omega) (0) with Z30|Z30
     ·rcases ubS h.modT (by omega) (0) with Z40|Z40
      ·linarith only[lev,h.q.hv.1,ezr,Z20,Z30,Z40]
      ·linarith only[lev,h.q.hc,h.q.hi,h.bi,h.cz,h.pay.pos,re,un,ezr,erz,kwz,z0x0,z0x1,z0x2,z0x3,Z13,Z40]
     ·linarith only[lev,h.q.hc,h.q.he.2,h.q.hi,h.bi,h.so,h.cz,h.pay.pos,ez,ezr,z0x0,z0x1,z0x2,z0x3,Z13,Z20,Z30]
   ·linarith only[lev,h.q.hc,h.q.hi,h.bi,h.so,h.pay.pos,h.pay.pole.1,un,ue,ezr,erz,z0x0,z0x1,z0x2,z0x3,Z13,Z14,lev]
  ·rcases uhz (mix) z0x0 (by omega) with ⟨Z10,Z11⟩|⟨Z10,Z11,Z12⟩
   ·rcases h.noGPay with Z20|⟨Z20,Z21⟩|Z20
    ·linarith only[lev,h.q.he.1,h.q.hv.1,h.q.hv.2,h.b0,h.so,az,hz.hw,z0x0,lev,Z20]
    ·linarith only[lev,h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.bi,h.cz,h.pay.floor,av,ezr,erz,z0x0,z0x1,Z11,lev,Z21]
    ·rcases h.ucJ with ⟨Z30,Z31⟩|⟨Z30,Z31⟩|⟨Z30,Z31,Z32,Z33⟩|⟨Z30,Z31,Z32,Z33⟩|⟨Z30,Z31,Z32,Z33⟩|⟨Z30,Z31,Z32,Z33⟩|⟨Z30,Z31,Z32,Z33⟩
     ·linarith only[lev,h.q.hc,h.q.hL,h.q.hX,h.q.hv.1,h.q.hr,h.bi,h.cz,av,ez,ezr,erz,hz.hw,z0x0,z0x1,Z11,lev,Z20,Z31]
     ·linarith only[lev,h.q.hc,h.q.hL,h.q.hX,h.q.he.2,h.q.hi,h.bi,h.cz,h.limit,un,ut,ez,ezr,z0x0,z0x1,Z11,lev,Z20,Z31]
     ·linarith only[lev,h.q.hc,h.q.hL,h.q.hX,h.q.hv.1,h.q.hv.2,h.q.hr,h.bi,h.cz,h.limit,ut,ezr,erz,z0x0,z0x1,Z11,lev,Z30,Z33]
     ·linarith only[lev,h.q.hc,h.q.hL,h.q.hX,h.q.he.2,h.q.hv.1,h.bi,h.cz,h.limit,un,ut,ue,ezr,erz,z0x0,z0x1,Z11,lev,Z33]
     ·linarith only[lev,h.q.hc,h.q.hL,h.q.hX,h.q.hv.1,h.q.hv.2,h.bi,h.cz,re,ut,erz,hz.hw,z0x0,z0x1,Z11,lev,Z30,Z32,Z33]
     ·linarith only[lev,h.q.hc,h.q.hL,h.q.hX,h.q.he.2,h.q.hi,h.bi,h.cz,h.limit,un,ut,ez,ezr,erz,z0x0,z0x1,Z11,lev,Z33]
     ·rcases h.zero67 with Z40|Z40|Z40|⟨Z40,Z41⟩|Z40|Z40|Z40
      ·linarith only[lev,Z30,Z40]
      ·linarith only[lev,Z31,Z40]
      ·linarith only[lev,h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.bi,h.cz,h.limit,ut,erz,z0x0,z0x1,Z11,lev,Z30,Z40]
      ·linarith only[lev,h.q.hc,h.q.hL,h.q.hX,h.q.hv.1,h.q.hv.2,h.q.hr,h.bi,h.cz,h.limit,ut,ez,erz,z0x0,z0x1,Z11,lev,Z30,Z41]
      ·linarith only[lev,h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.bi,h.cz,ut,erz,z0x0,z0x1,Z11,lev,Z30,Z33,Z40]
      ·linarith only[lev,h.q.hc,h.q.hL,h.q.hX,h.q.hv.1,h.q.hv.2,h.q.hr,h.bi,h.cz,h.limit,ut,ez,erz,z0x0,z0x1,Z11,lev,Z30,Z40]
      ·linarith only[lev,h.q.hc,h.q.hL,h.q.hX,h.q.hv.1,h.q.hv.2,h.q.hr,h.bi,h.cz,h.limit,ut,ez,erz,z0x0,z0x1,Z11,lev,Z30,Z40]
   ·linarith only[lev,h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hv.2,h.bi,h.pay.floor,um,rb,ezr,erz,az,z0x0,z0x1,Z11,Z12,lev]
  ·obtain ⟨Z10,Z11⟩:=ugc (mix) z0x0 (by omega)
   rcases h.noGPay with Z20|⟨Z20,Z21⟩|Z20
   ·linarith only[lev,h.q.he.1,h.q.hv.1,h.q.hv.2,h.b0,h.so,az,hz.hw,z0x0,lev,Z20]
   ·linarith only[lev,h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.bi,h.cz,h.pay.floor,av,ezr,erz,z0x0,z0x1,Z11,lev,Z21]
   ·linarith only[lev,h.q.hc,h.q.hL,h.q.hX,h.q.hv.1,h.q.hv.2,h.q.hr,h.bi,h.cz,h.pay.pole.1,un,av,ezr,erz,z0x0,z0x1,Z11,lev,Z20]
  ·obtain ⟨Z10,Z11⟩:=ugT (mix) z0x0 (by omega)
   linarith only[lev,h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hv.2,h.bi,h.cz,h.pay.floor,um,rb,ezr,erz,az,z0x0,z0x1,Z11,lev]
  ·rcases uqo (mix) z0x0 (by omega) with ⟨Z10,Z11,Z12⟩|⟨Z10,Z11,Z12⟩|⟨Z10,Z11⟩
   ·linarith only[lev,h.q.hc,h.q.hL,h.q.hi,h.bi,h.so,h.cz,h.pay.pos,ut,uk,ez,kz,kwz,z0x0,z0x1,Z11,Z12,lev]
   ·linarith only[lev,h.q.hc,h.q.hL,h.q.hX,h.q.hi,h.bi,h.so,h.pay.pos,ut,uk,ez,kz,kwz,z0x0,z0x1,Z11,Z12,lev]
   ·linarith only[lev,h.q.hc,h.q.hL,h.q.hX,h.q.hi,h.bi,h.so,h.cz,h.pay.pos,ut,uk,ez,kz,kwz,z0x1,Z10,Z11,lev]
 ·intro k r e w a H G c b v i p T u z L xT yT yW h lev hb0 hg ie hw hf hp cost mix
  norm_num[ubJ] at lev
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ef,gr,her,lf⟩:=h.outside hg hw hf
  obtain ⟨cost,more⟩:=cost
  simp only[ubq,psiSpec] at mix
  rcases cost with ⟨z0x0,z0x1⟩|⟨z0x0,z0x1⟩|⟨z0x0,z0x1,z0x2⟩|⟨z0x0,z0x1,z0x2⟩|⟨z0x0,z0x1⟩
  ·rcases ulh (ucN mix hp) z0x0 (by omega) with ⟨Z10,Z11⟩|⟨Z10,Z11,Z12⟩
   ·rcases hf with Z20|Z20
    ·linarith only[lev,h.q.hc,h.q.hL,h.q.hX,h.q.hi,h.q.hv.2,h.bi,h.cz,h.pay.pole.1,h.pay.floor,un,av,uk,hg,ie,lf,z0x1,Z11,lev,Z20]
    ·linarith only[lev,h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hi,h.q.hv.1,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,av,yn,ya,hg,z0x0,z0x1,Z11,lev,Z20]
   ·rcases hf with Z20|Z20
    ·linarith only[lev,h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hi,h.bi,h.so,h.cz,h.pay.pos,ut,uv,hg,ie,z0x1,Z10,Z12,lev,Z20]
    ·linarith only[lev,h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hi,h.q.hv.1,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,av,yn,ya,hg,z0x0,z0x1,Z12,lev,Z20]
  ·obtain ⟨Z10,Z11,Z12⟩:=uet (ucN mix hp) z0x0 (by omega)
   rcases hf with Z20|Z20
   ·linarith only[lev,h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hi,h.bi,h.so,h.cz,h.pay.pos,ut,uv,hg,ie,z0x0,z0x1,Z12,lev,Z20]
   ·linarith only[lev,h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.b0,h.bi,h.so,h.cz,h.pay.pos,h.pay.pole.1,av,yn,ya,hg,z0x0,z0x1,Z12,lev,Z20]
  ·rcases umh (ucN mix hp) z0x0 (by omega) with ⟨Z10,Z11,Z12⟩|⟨Z10,Z11⟩
   ·linarith only[lev,h.q.hc,h.q.hX,h.q.he.1,h.q.hi,h.bi,h.so,h.cz,h.pay.pos,ut,uv,ie,gr,her,z0x0,z0x2,Z11,Z12,lev]
   ·linarith only[lev,h.q.hL,h.q.hX,h.q.hi,h.q.hv.2,h.bi,h.cz,h.pay.pole.1,h.pay.floor,uv,av,cm,ie,hw,gr,her,z0x2,Z10,Z11,lev]
  ·obtain ⟨Z10,Z11⟩:=uqh (ucN mix hp) z0x0 (by omega)
   linarith only[lev,h.q.hL,h.q.hX,h.q.hv.2,h.b0,h.bi,h.cz,h.pay.pole.1,h.pay.floor,uv,av,cm,ie,hw,gr,her,z0x0,z0x2,Z11,lev]
  ·obtain ⟨Z10,Z11⟩:=uqi (ucN mix hp) z0x0 (by omega)
   linarith only[lev,h.q.hL,h.q.hX,h.q.hi,h.q.hv.2,h.bi,h.cz,h.pay.pole.1,h.pay.floor,uv,av,cm,ie,hw,gr,her,z0x0,z0x1,Z11,lev]
 ·intro k r e w a H G c b v i p T u z L xT yT yW h lev hg ie hk hs hv hL hX cost mix
  norm_num[ubJ] at lev
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have rv:2*v≤r:=by have :=h.q.hv;have :=h.q.hr;by_cases t:v=1<;>[have :=hv t;skip]<;>omega
  obtain ⟨M,nu,lmu,xmu,nuq,rest,eqn⟩:=cost
  obtain ⟨R,nu2,lmu2,xmu2,nuq2,rest2,eqn2⟩:=mix
  obtain ⟨U67,nu,lmu,xmu,nuq,um67,ur67⟩:=uq7 nu lmu xmu nuq nu2 lmu2 xmu2 nuq2
  rcases h.step hg with g0x0|g0x0
  ·specialize eqn g0x0
   simp only[Mode53.spec,ubL,ubM] at eqn
   specialize eqn2 g0x0
   simp only[ubq,psiSpec] at eqn2
   rcases uz3 eqn eqn2 um67 ur67 (by omega) with ⟨⟨wx0,wx1⟩,⟨wx2,wx3⟩⟩|⟨⟨wx0,wx1,wx2,wx3⟩,⟨wx4,wx5,wx6,wx7⟩⟩|⟨⟨wx0,wx1,wx2,wx3⟩,⟨wx4,wx5,wx6,wx7⟩⟩|⟨⟨wx0,wx1,wx2⟩,⟨wx3,wx4,wx5⟩⟩
   ·rcases nu with Z20|Z20
    ·linarith only[lev,h.q.hc,h.q.he.1,h.q.hi,h.q.hv.1,h.bi,h.so,h.cz,h.pay.pos,h.pay.pole.1,av,yn,ya,hg,hs,lmu,xmu,wx0,wx1,wx3,lev,Z20]
    ·linarith only[lev,h.q.hc,h.q.he.1,h.q.hi,h.bi,h.so,h.cz,h.pay.pos,ut,uv,hg,ie,hs,hX,lmu,wx0,wx1,wx3,lev,Z20]
   ·rcases nu with Z20|Z20
    ·linarith only[lev,h.q.hc,h.q.he.1,h.q.hi,h.q.hv.1,h.bi,h.so,h.cz,h.pay.pos,h.pay.pole.1,av,yn,ya,hg,hs,xmu,wx0,wx1,wx3,wx7,lev,Z20]
    ·linarith only[lev,h.q.hc,h.q.he.1,h.q.hi,h.bi,h.so,h.cz,h.pay.pos,ut,uv,hg,ie,hs,wx0,wx1,wx2,wx3,wx7,lev,Z20]
   ·rcases nu with Z20|Z20
    ·linarith only[lev,h.q.hc,h.q.he.1,h.q.hi,h.q.hv.1,h.bi,h.so,h.cz,h.pay.pos,h.pay.pole.1,av,yn,ya,hg,hs,lmu,xmu,wx0,wx3,wx7,lev,Z20]
    ·linarith only[lev,h.q.hc,h.q.he.1,h.q.hi,h.bi,h.so,h.cz,h.pay.pos,ut,uv,hg,ie,hs,lmu,wx0,wx2,wx3,wx7,lev,Z20]
   ·rcases nu with Z20|Z20
    ·linarith only[lev,h.q.hc,h.q.hi,h.q.hr,h.bi,h.so,h.cz,h.pay.pos,h.pay.pole.1,ur,ue,yn,ya,ie,hs,lmu,xmu,g0x0,wx2,wx5,lev,Z20]
    ·linarith only[lev,h.q.hc,h.q.he.1,h.q.hi,h.q.hr,h.bi,h.so,h.cz,h.pay.pos,h.pay.pole.1,ur,hs,rv,g0x0,wx0,wx1,wx2,wx5,lev]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,ubL,ubM] at y
   have y2:=rest2 (by omega)
   simp only[ubq,psiSpec] at y2
   have y71:(-3*H)+3*U67≤yT:=by linarith only[lev,y,um67]
   have w71:(-2*H)+2*U67≤yW:=by linarith only[lev,y2,ur67]
   rcases nu with Z10|Z10
   ·linarith only[lev,h.q.he.1,h.q.hi,h.q.hv.1,h.so,h.cz,h.pay.pos,h.pay.pole.1,av,yn,ya,cm,hk,hs,hL,hX,lmu,g0x0,y71,w71,lev,Z10]
   ·linarith only[lev,h.q.he.1,h.q.hi,h.bi,h.so,h.cz,h.pay.pos,ut,ur,cm,ie,hs,rv,lmu,xmu,g0x0,y71,w71,lev,Z10]
 ·intro k r e w a H G c b v i p T u z L xT yT yW h lev hb0 high cost restY mainY _
  norm_num[ubJ] at lev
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
   rcases one with ⟨wax0,wax1,wax2,wax3⟩|⟨wax0,wax1,wax2⟩|⟨wax0,wax1,wax2⟩|⟨wax0,wax1⟩|⟨wax0,wax1,wax2,wax3⟩|⟨wax0,wax1,wax2⟩|⟨wax0,wax1,wax2,_⟩|⟨wax0,wax1⟩
   ·obtain ⟨Z20,Z21,Z22,Z23⟩:=compatibleMain67x0 (extra) wax0 (by omega)
    linarith only[lev,h.q.hv.1,h.q.hv.2,h.q.ha,h.b0,h.so,hg,hw,high.eq,wax0,lev]
   ·obtain ⟨Z20,Z21,Z22⟩:=compatibleMain67x1 (extra) wax0 (by omega)
    linarith only[lev,h.q.hv.1,h.q.hv.2,h.q.ha,h.b0,h.so,hg,hw,high.eq,wax0,lev]
   ·obtain ⟨Z20,Z21,Z22⟩:=uqj (extra) wax0 (by omega)
    linarith only[lev,h.q.hc,h.q.hX,h.q.hv.1,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,av,yn,ya,hg,ie,hw,high.eq,wax0,wax1,wax2,Z22,lev]
   ·obtain ⟨Z20,Z21⟩:=uqk (extra) wax0 (by omega)
    linarith only[lev,h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hi,h.q.hv.1,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,av,yn,ya,hg,high.eq,wax0,wax1,Z21,lev]
   ·obtain ⟨Z20,Z21,Z22,Z23⟩:=uql (extra) wax0 (by omega)
    linarith only[lev,h.q.hc,h.q.he.1,h.q.hi,h.q.hv.1,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,av,yn,ya,hg,high.eq,wax0,wax1,wax2,wax3,Z23,lev]
   ·obtain ⟨Z20,Z21,Z22⟩:=uqm (extra) wax0 (by omega)
    rcases ubS h.q.hp (by omega) (716) with Z30|Z30
    ·linarith only[lev,h.q.hc,h.q.hL,h.q.hv.1,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,av,yn,ya,hg,ie,high.eq,wax0,wax1,wax2,Z22,lev,Z30]
    ·linarith only[lev,h.q.hc,h.q.hL,h.q.he.1,h.q.hi,h.q.hv.1,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,av,yn,ya,hg,high.eq,wax0,wax1,wax2,Z22,Z30]
   ·obtain ⟨Z20,Z21,Z22,_⟩:=uiO (extra) wax0 (by omega)
    rcases h.ubv high with ⟨Z30,Z31⟩|⟨Z30,Z31,Z32,Z33⟩|⟨Z30,Z31,Z32,Z33⟩|⟨Z30,Z31,Z32,Z33,Z34⟩|⟨Z30,Z31,Z32,Z33,Z34⟩
    ·linarith only[lev,h.q.hc,h.q.hX,h.q.he.1,h.q.hi,h.bi,h.cz,h.pay.floor,av,ie,high.eq,high.w2,lm,g0x0,wax0,wax1,wax2,Z22,lev,Z31]
    ·linarith only[lev,h.q.hc,h.q.hX,h.q.he.1,h.q.hi,h.q.hv.1,h.bi,h.cz,ut,high.eq,high.w2,g0x0,wax0,wax1,wax2,Z22,lev,Z30,Z31,Z33]
    ·linarith only[lev,h.q.hc,h.q.hX,h.q.hi,h.bi,h.cz,ut,ie,high.w2,high.w5,lm,g0x0,wax0,wax1,wax2,Z22,lev,Z30,Z31,Z33]
    ·linarith only[lev,h.q.hc,h.q.hX,h.q.he.1,h.q.hv.1,h.bi,h.cz,ut,ie,high.eq,lm,g0x0,wax0,wax1,wax2,Z22,lev,Z30,Z31,Z33]
    ·linarith only[lev,h.q.hc,h.q.hX,h.q.he.1,h.q.hv.1,h.bi,h.cz,ut,ie,high.eq,lm,g0x0,wax0,wax1,wax2,Z22,lev,Z30,Z31,Z33]
   ·obtain ⟨Z20,Z21⟩:=ued (extra) wax0 (by omega)
    rcases se g0x0 wax0 with ⟨Z30,Z31⟩|Z30
    ·simp only at Z31
     rcases h.ubv high with ⟨Z40,Z41⟩|⟨Z40,Z41,Z42,Z43⟩|⟨Z40,Z41,Z42,Z43⟩|⟨Z40,Z41,Z42,Z43,Z44⟩|⟨Z40,Z41,Z42,Z43,Z44⟩
     ·rcases h.cash67 with Z50|⟨Z50,Z51⟩
      ·linarith only[lev,Z40,Z50]
      ·linarith only[lev,h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hi,h.bi,h.cz,av,ie,high.eq,high.w2,lm,g0x0,wax0,Z21,Z31,lev,Z40,Z51]
     ·linarith only[lev,h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hi,h.q.hv.1,h.bi,h.cz,ut,high.eq,high.w2,g0x0,wax0,Z21,Z31,lev,Z40,Z41,Z43]
     ·linarith only[lev,h.q.hc,h.q.hL,h.q.hX,h.q.hi,h.bi,h.cz,ut,ie,high.w2,high.w5,lm,g0x0,wax0,Z21,Z31,lev,Z40,Z41,Z43]
     ·linarith only[lev,h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.bi,h.cz,ut,ie,high.eq,lm,g0x0,wax0,Z21,Z31,lev,Z40,Z41,Z43]
     ·linarith only[lev,h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.bi,h.cz,ut,ie,high.eq,lm,g0x0,wax0,Z21,Z31,lev,Z40,Z41,Z43]
    ·rcases h.ubv high with ⟨Z40,Z41⟩|⟨Z40,Z41,Z42,Z43⟩|⟨Z40,Z41,Z42,Z43⟩|⟨Z40,Z41,Z42,Z43,Z44⟩|⟨Z40,Z41,Z42,Z43,Z44⟩
     ·linarith only[lev,h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hi,h.bi,h.cz,h.pay.floor,av,ie,high.eq,high.w2,lm,g0x0,wax1,Z21,Z30,lev,Z41]
     ·linarith only[lev,h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hi,h.q.hv.1,h.bi,h.cz,ut,high.eq,high.w2,g0x0,wax1,Z21,Z30,lev,Z40,Z41,Z43]
     ·linarith only[lev,h.q.hc,h.q.hL,h.q.hX,h.q.hi,h.bi,h.cz,ut,ie,high.w2,high.w5,lm,g0x0,wax1,Z21,Z30,lev,Z40,Z41,Z43]
     ·linarith only[lev,h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.bi,h.cz,ut,ie,high.eq,lm,g0x0,wax1,Z21,Z30,lev,Z40,Z41,Z43]
     ·linarith only[lev,h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.bi,h.cz,ut,ie,high.eq,lm,g0x0,wax1,Z21,Z30,lev,Z40,Z41,Z43]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,ubL,ubM] at y
   have y2:=restY (by omega)
   simp only[ubq,psiSpec] at y2
   linarith only[lev,h.q.hL,h.q.hX,h.q.he.1,h.q.hi,h.q.hv.1,h.bi,h.so,h.cz,h.pay.pos,h.pay.pole.1,av,yn,ya,high.eq,high.w2,g0x0,g0x1,y,y2,lev]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,ubL,ubM] at y
   have y2:=restY (by omega)
   simp only[ubq,psiSpec] at y2
   linarith only[lev,h.q.hL,h.q.hX,h.q.he.1,h.q.hi,h.q.hv.1,h.bi,h.so,h.cz,h.pay.pos,h.pay.pole.1,av,yn,ya,cm,high.eq,high.w2,g0x0,y,y2,lev]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,ubL,ubM] at y
   have y2:=restY (by omega)
   simp only[ubq,psiSpec] at y2
   linarith only[lev,h.q.hL,h.q.hX,h.q.he.1,h.q.hi,h.bi,h.so,h.cz,h.pay.pos,h.pay.pole.1,av,yn,ya,high.eq,high.w2,lm,g0x0,g0x1,y,y2,lev]
end ProximityPrize.SubmissionBinaryLower.ube.ubf
end
namespace ProximityPrize.SubmissionBinaryLower.uga.Frame
open Lean (RArray)
open FQ RationalRows ube.ubf
set_option maxRecDepth 25000
set_option maxHeartbeats 240000000
theorem LF5191 (z:Site74) (pay:∀ (d:Line53) (C:ℤ),udV .psi 2048 d C → 0≤d.total 2048 z.db (2*z.dt+z.du) z.back z.dt z.x14 ((z.x18-z.x19)/2) z.x10 (z.x17+z.x15-z.x19) (z.x15-2*z.x19) (z.x4+z.x5) z.x5 z.x6 (z.x8-z.x27) z.joint z.cr z.xr z.sr+C*z.mix):F5191 z:=by
 have h:=pay ⟨18634892,15617016,-22356506,4711866,12361245,-17072971,-3440298,0,862944,23476774,271738,1832332,-6601110,456817,641892,122477,393311⟩ (21071) ⟨by decide,by decide,by decide,cast75xbig271k0⟩
 change (10531808624640+((-543476)*z.back+((-1725888)*z.cr+(50450550*z.db+(78805010*z.dt+(34146222*z.du+((-46953548)*z.joint+((-42142)*z.mix+((-786622)*z.sr+((-4711866)*z.x10+((-6880596)*z.x14+(9423452*z.x15+((-24722490)*z.x17+(9584591*z.x18+((-53153985)*z.x19+((-37269784)*z.x4+((-31234032)*z.x5+(44713012*z.x6+(-244954)*z.xr))))))))))))))))))≤0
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
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ez,ezr,erz,kz,kwz,az,ar⟩:=h.noG hz
  simp only[Zero,ubq,auxSpec] at mix
  change Zero45 _ _ _ _ _ at cost
  rcases cost with ⟨z0x0,z0x1,z0x2,z0x3⟩|⟨z0x0,z0x1⟩|⟨z0x0,z0x1⟩|⟨z0x0,z0x1⟩|⟨z0x0,z0x1⟩
  ·rcases uqn (mix) z0x0 (by decide) with ⟨Z10,Z11,Z12,Z13⟩|⟨Z10,Z11,Z12,Z13,Z14⟩
   ·rcases h.vCases with Z20|⟨Z20,Z21,Z22,Z23,Z24,Z25⟩
    ·rcases h.ucJ with ⟨Z30,Z31⟩|⟨Z30,Z31⟩|⟨Z30,Z31,Z32,Z33⟩|⟨Z30,Z31,Z32,Z33⟩|⟨Z30,Z31,Z32,Z33⟩|⟨Z30,Z31,Z32,Z33⟩|⟨Z30,Z31,Z32,Z33⟩
     ·linarith only[h.q.hc,h.q.hi,h.q.hs,h.bi,h.cz,un,ue,erz,z0x0,z0x1,z0x3,Z13,Z20,Z30]
     ·rcases step53 i (0) with Z40|Z40
      ·linarith only[h.q.hc,h.q.hK,h.b0,h.bi,h.cz,re,un,ut,erz,z0x0,z0x1,z0x3,Z13,Z20]
      ·linarith only[h.q.hc,h.q.hv.2,h.q.hr,h.q.hK,h.so,h.cz,un,ut,ez,z0x0,z0x1,z0x3,Z13,Z40]
     ·linarith only[h.q.hc,h.q.he.2,h.q.hi,h.bi,h.cz,un,ut,erz,z0x0,z0x1,z0x3,Z13,Z20,Z31,Z32]
     ·linarith only[h.q.hc,h.q.he.2,h.q.hi,h.bi,h.cz,un,ut,erz,z0x0,z0x1,z0x3,Z13,Z20,Z31,Z32]
     ·linarith only[h.q.hc,h.q.he.2,h.q.hi,h.bi,h.cz,un,ut,erz,z0x0,z0x1,z0x3,Z13,Z20,Z31,Z32]
     ·linarith only[h.q.hc,h.q.he.2,h.q.hi,h.bi,h.cz,un,ut,erz,z0x0,z0x1,z0x3,Z13,Z20,Z31,Z32]
     ·linarith only[h.q.hc,h.q.he.2,h.q.hi,h.bi,h.cz,un,ut,erz,z0x0,z0x1,z0x3,Z13,Z20,Z31,Z32]
    ·linarith only[h.q.hc,h.q.hi,h.bi,h.cz,h.pay.pole.1,un,ez,ezr,kz,z0x0,z0x1,z0x3,Z13,Z20]
   ·linarith only[h.q.hc,h.q.hi,h.bi,h.pay.pole.1,un,ezr,erz,kz,kwz,z0x0,z0x1,z0x3,Z13,Z14]
  ·rcases uhz (mix) z0x0 (by decide) with ⟨Z10,Z11⟩|⟨Z10,Z11,Z12⟩
   ·rcases h.noGPay with Z20|⟨Z20,Z21⟩|Z20
    ·linarith only[h.q.he.1,h.q.hv.1,h.q.hv.2,h.b0,h.so,az,hz.hw,z0x0,Z20]
    ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hi,h.q.hr,h.bi,h.cz,un,ezr,erz,z0x0,z0x1,Z11,Z20]
    ·rcases h.ucJ with ⟨Z30,Z31⟩|⟨Z30,Z31⟩|⟨Z30,Z31,Z32,Z33⟩|⟨Z30,Z31,Z32,Z33⟩|⟨Z30,Z31,Z32,Z33⟩|⟨Z30,Z31,Z32,Z33⟩|⟨Z30,Z31,Z32,Z33⟩
     ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hi,h.q.hr,h.bi,h.cz,un,ezr,erz,z0x0,z0x1,Z11,Z30]
     ·linarith only[h.q.hc,h.q.hL,h.q.hi,h.bi,h.cz,h.limit,un,ut,uv,ez,ezr,z0x0,z0x1,Z11,Z31]
     ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hi,h.q.hr,h.bi,h.cz,un,ut,ezr,erz,z0x0,z0x1,Z11]
     ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hi,h.q.hr,h.bi,h.cz,un,ut,ezr,erz,z0x0,z0x1,Z11]
     ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hi,h.q.hr,h.bi,h.cz,un,ut,ezr,erz,z0x0,z0x1,Z11]
     ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hi,h.bi,h.cz,un,ut,ue,ezr,erz,z0x0,z0x1,Z11]
     ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hi,h.q.hr,h.bi,h.cz,un,ut,ezr,erz,z0x0,z0x1,Z11]
   ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hi,h.q.hr,h.bi,h.pay.pole.1,un,ezr,erz,z0x0,z0x1,Z11,Z12]
  ·obtain ⟨Z10,Z11⟩:=ugc (mix) z0x0 (by decide)
   rcases h.noGPay with Z20|⟨Z20,Z21⟩|Z20
   ·linarith only[h.q.he.1,h.q.hv.1,h.q.hv.2,h.b0,h.so,az,hz.hw,z0x0,Z20]
   ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hi,h.q.hr,h.bi,h.cz,un,ezr,erz,z0x0,z0x1,Z11,Z20]
   ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hi,h.q.hr,h.bi,h.cz,h.pay.pole.1,un,ezr,erz,z0x0,z0x1,Z11]
  ·obtain ⟨Z10,Z11⟩:=ugT (mix) z0x0 (by decide)
   linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hi,h.q.hr,h.bi,h.cz,h.pay.pole.1,un,ezr,erz,z0x0,z0x1,Z11]
  ·rcases uqo (mix) z0x0 (by decide) with ⟨Z10,Z11,Z12⟩|⟨Z10,Z11,Z12⟩|⟨Z10,Z11⟩
   ·linarith only[h.q.hc,h.q.hL,h.q.hi,h.b0,h.so,h.cz,h.pay.pole.1,ut,ez,kz,kwz,z0x0,z0x1,Z12]
   ·linarith only[h.q.hc,h.q.hL,h.q.hi,h.b0,h.so,h.pay.pole.1,ut,ez,kz,kwz,z0x0,z0x1,Z11,Z12]
   ·linarith only[h.q.hc,h.q.hL,h.q.hi,h.b0,h.so,h.cz,h.pay.pole.1,ut,ez,kz,kwz,z0x1,Z10,Z11]
 ·intro k r e w a H G c b v i p T u z L xT yT yW h lev hb0 hg ie hw hf hp cost mix
  norm_num[ubJ] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ef,gr,her,lf⟩:=h.outside hg hw hf
  obtain ⟨cost,more⟩:=cost
  simp only[ubq,auxSpec] at mix
  rcases cost with ⟨z0x0,z0x1⟩|⟨z0x0,z0x1⟩|⟨z0x0,z0x1,z0x2⟩|⟨z0x0,z0x1,z0x2⟩|⟨z0x0,z0x1⟩
  ·rcases ulh (ucN mix hp) z0x0 (by decide) with ⟨Z10,Z11⟩|⟨Z10,Z11,Z12⟩
   ·rcases hf with Z20|Z20
    ·linarith only[h.q.hL,h.q.he.2,h.q.hi,h.bi,h.so,h.cz,h.pay.pole.1,un,uk,cm,hg,ie,z0x1,Z11,Z20]
    ·linarith only[h.q.hL,h.q.he.1,h.q.hi,h.b0,h.so,h.cz,h.pay.pole.1,av,yn,ya,cm,hg,ie,z0x0,z0x1,Z11,Z20]
   ·rcases hf with Z20|Z20
    ·linarith only[h.q.hL,h.q.he.1,h.q.hi,h.b0,h.so,h.cz,h.pay.pole.1,ut,cm,hg,ie,z0x1,Z10,Z12,Z20]
    ·linarith only[h.q.hL,h.q.he.1,h.q.hi,h.b0,h.so,h.cz,h.pay.pole.1,av,yn,ya,cm,hg,ie,z0x0,z0x1,Z12,Z20]
  ·obtain ⟨Z10,Z11,Z12⟩:=uet (ucN mix hp) z0x0 (by decide)
   rcases hf with Z20|Z20
   ·linarith only[h.q.hL,h.q.he.1,h.q.hi,h.b0,h.so,h.cz,h.pay.pole.1,ut,cm,hg,ie,z0x0,z0x1,Z12,Z20]
   ·linarith only[h.q.hL,h.q.he.1,h.q.hi,h.b0,h.so,h.cz,h.pay.pole.1,av,yn,ya,cm,hg,ie,z0x0,z0x1,Z12,Z20]
  ·rcases umh (ucN mix hp) z0x0 (by decide) with ⟨Z10,Z11,Z12⟩|⟨Z10,Z11⟩
   ·rcases hf with Z20|Z20
    ·linarith only[h.q.he.1,h.q.hi,h.b0,h.so,h.cz,h.pay.pole.1,ut,cm,hg,ie,z0x0,z0x2,Z11,Z12,Z20]
    ·linarith only[h.q.he.1,h.q.hi,h.b0,h.so,h.cz,h.pay.pole.1,av,yn,ya,cm,hg,ie,her,z0x2,Z11,Z12,Z20]
   ·linarith only[h.q.hL,h.q.hi,h.q.hv.2,h.bi,h.cz,h.pay.pole.1,ut,cm,ie,hw,gr,her,z0x2,Z10,Z11]
  ·obtain ⟨Z10,Z11⟩:=uqh (ucN mix hp) z0x0 (by decide)
   linarith only[h.q.hL,h.q.hi,h.q.hv.2,h.bi,h.cz,h.pay.pole.1,uv,cm,ie,hw,gr,her,z0x0,z0x2,Z11]
  ·obtain ⟨Z10,Z11⟩:=uqi (ucN mix hp) z0x0 (by decide)
   linarith only[h.q.hL,h.q.hi,h.q.hv.2,h.bi,h.cz,h.pay.pole.1,uv,cm,ie,hw,gr,her,z0x0,z0x1,Z11]
 ·intro k r e w a H G c b v i p T u z L xT yT yW h lev hg ie hk hs hv hL hX cost mix
  norm_num[ubJ] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have rv:2*v≤r:=by have :=h.q.hv;have :=h.q.hr;by_cases t:v=1<;>[have :=hv t;skip]<;>omega
  obtain ⟨M,nu,lmu,xmu,nuq,rest,eqn⟩:=cost
  obtain ⟨R,nu2,lmu2,xmu2,nuq2,rest2,eqn2⟩:=mix
  obtain ⟨U67,nu,lmu,xmu,nuq,um67,ur67⟩:=uq7 nu lmu xmu nuq nu2 lmu2 xmu2 nuq2
  rcases h.step hg with g0x0|g0x0
  ·specialize eqn g0x0
   simp only[Mode53.spec,ubL,ubM] at eqn
   specialize eqn2 g0x0
   simp only[ubq,auxSpec] at eqn2
   rcases u1e eqn eqn2 um67 ur67 (by decide) with ⟨⟨wx0,wx1⟩,⟨wx2,wx3⟩⟩|⟨⟨wx0,wx1,wx2,wx3⟩,⟨wx4,wx5,wx6,wx7⟩⟩|⟨⟨wx0,wx1,wx2,wx3⟩,⟨wx4,wx5,wx6,wx7⟩⟩|⟨⟨wx0,wx1,wx2⟩,⟨wx3,wx4,wx5⟩⟩
   ·rcases nu with Z20|Z20
    ·linarith only[h.q.hc,h.q.he.1,h.q.hi,h.b0,h.so,h.cz,h.pay.pole.1,ut,yn,ya,hg,ie,hk,hL,wx0,wx1,wx3,Z20]
    ·linarith only[h.q.hc,h.q.he.1,h.q.hi,h.b0,h.so,h.cz,h.pay.pole.1,ut,hg,ie,hk,hL,wx0,wx1,wx3,Z20]
   ·rcases nu with Z20|Z20
    ·linarith only[h.q.hc,h.q.he.1,h.q.hi,h.b0,h.so,h.cz,h.pay.pole.1,ut,yn,ya,hg,ie,hk,wx0,wx1,wx3,wx7,Z20]
    ·linarith only[h.q.hc,h.q.he.1,h.q.hi,h.b0,h.so,h.cz,h.pay.pole.1,ut,hg,ie,hk,wx0,wx1,wx3,wx7,Z20]
   ·rcases nu with Z20|Z20
    ·linarith only[h.q.hc,h.q.he.1,h.q.hi,h.b0,h.so,h.cz,h.pay.pole.1,ut,yn,ya,hg,ie,hk,wx0,wx1,wx3,wx7,Z20]
    ·rcases h.vCases with Z30|⟨Z30,Z31,Z32,Z33,Z34,Z35⟩
     ·linarith only[h.q.hc,h.q.he.1,h.q.hi,h.b0,h.so,h.cz,h.pay.pole.1,ut,hg,hk,wx0,wx1,wx3,wx7,Z20,Z30]
     ·linarith only[h.q.hc,h.q.hi,h.b0,h.so,h.cz,h.pay.pole.1,hg,ie,hk,wx0,wx1,wx3,wx7,Z20,Z30,Z35]
   ·rcases nu with Z20|Z20
    ·linarith only[h.q.hc,h.q.he.1,h.q.hi,h.q.hr,h.b0,h.so,h.cz,h.pay.pole.1,av,ur,ie,hk,lmu,g0x0,wx2,wx5,Z20]
    ·linarith only[h.q.hc,h.q.he.1,h.q.hi,h.q.hr,h.b0,h.so,h.cz,h.pay.pole.1,ur,ie,hk,g0x0,wx0,wx2,wx5]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,ubL,ubM] at y
   have y2:=rest2 (by omega)
   simp only[ubq,auxSpec] at y2
   have y71:-3072+3*U67≤yT:=by linarith only[y,um67]
   have w71:-4096+2*U67≤yW:=by linarith only[y2,ur67]
   rcases nu with Z10|Z10
   ·linarith only[h.q.he.1,h.q.hi,h.b0,h.so,h.cz,h.pay.pole.1,un,av,cm,ie,hs,rv,lmu,g0x0,y71,w71,Z10]
   ·linarith only[h.q.he.1,h.q.hi,h.b0,h.so,h.cz,h.pay.pole.1,ur,cm,ie,hk,rv,lmu,g0x0,y71,w71,Z10]
 ·intro k r e w a H G c b v i p T u z L xT yT yW h lev hb0 high cost restY mainY _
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
   simp only[Main,ubq,auxSpec] at extra
   rcases one with ⟨wax0,wax1,wax2,wax3⟩|⟨wax0,wax1,wax2⟩|⟨wax0,wax1,wax2⟩|⟨wax0,wax1⟩|⟨wax0,wax1,wax2,wax3⟩|⟨wax0,wax1,wax2⟩|⟨wax0,wax1,wax2,_⟩|⟨wax0,wax1⟩
   ·obtain ⟨Z20,Z21,Z22,Z23⟩:=compatibleMain67x0 (extra) wax0 (by decide)
    linarith only[h.q.hv.1,h.q.hv.2,h.q.ha,h.b0,h.so,hg,hw,high.eq,wax0]
   ·obtain ⟨Z20,Z21,Z22⟩:=compatibleMain67x1 (extra) wax0 (by decide)
    linarith only[h.q.hv.1,h.q.hv.2,h.q.ha,h.b0,h.so,hg,hw,high.eq,wax0]
   ·obtain ⟨Z20,Z21,Z22⟩:=uqj (extra) wax0 (by decide)
    linarith only[h.q.hc,h.q.hv.1,h.b0,h.so,h.cz,h.pay.pole.1,un,av,hg,ie,hw,high.eq,wax0,wax1,wax2,Z22]
   ·obtain ⟨Z20,Z21⟩:=uqk (extra) wax0 (by decide)
    linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hi,h.b0,h.so,h.cz,h.pay.pole.1,un,av,hg,ie,high.eq,wax0,wax1,Z21]
   ·obtain ⟨Z20,Z21,Z22,Z23⟩:=uql (extra) wax0 (by decide)
    linarith only[h.q.hc,h.q.he.1,h.q.hi,h.b0,h.so,h.cz,h.pay.pole.1,un,av,hg,ie,high.eq,wax0,wax1,wax3,Z23]
   ·obtain ⟨Z20,Z21,Z22⟩:=uqm (extra) wax0 (by decide)
    rcases ubS h.q.hp (by decide) (358) with Z30|Z30
    ·rcases step53 i (0) with Z40|Z40
     ·linarith only[h.q.hc,h.q.hL,h.q.hv.1,h.b0,h.cz,h.pay.pole.1,un,av,hg,high.eq,la,wax0,wax2,Z22,Z30,Z40]
     ·linarith only[h.q.hc,h.q.hL,h.q.hv.1,h.b0,h.so,h.cz,h.pay.pole.1,ut,yn,ya,hg,ie,high.eq,wax0,wax2,Z22,Z40]
    ·rcases ubS (show (a-a%2)%2=0 by omega) (by decide) (0) with Z40|Z40
     ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hi,h.bi,h.cz,h.pay.pole.1,ut,ay,ie,high.eq,g0x0,wax0,wax2,Z22,Z30,Z40]
     ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hi,h.b0,h.so,h.cz,h.pay.pole.1,ut,ya,hg,ie,high.eq,wax0,wax2,Z22,Z40]
   ·obtain ⟨Z20,Z21,Z22,_⟩:=uiO (extra) wax0 (by decide)
    rcases h.vCases with Z30|⟨Z30,Z31,Z32,Z33,Z34,Z35⟩
    ·rcases h.ubv high with ⟨Z40,Z41⟩|⟨Z40,Z41,Z42,Z43⟩|⟨Z40,Z41,Z42,Z43⟩|⟨Z40,Z41,Z42,Z43,Z44⟩|⟨Z40,Z41,Z42,Z43,Z44⟩
     ·linarith only[h.q.hc,h.q.he.1,h.q.hi,h.bi,h.cz,av,high.eq,high.w2,lm,g0x0,wax0,wax1,wax2,Z22,Z30,Z40]
     ·rcases ubS h.q.hp (by decide) (341) with Z50|Z50
      ·linarith only[h.q.hc,h.bi,h.cz,un,ut,yn,ya,hg,high.eq,high.w2,lm,wax0,wax1,wax2,Z22,Z30,Z50]
      ·linarith only[h.q.hc,h.q.he.1,h.q.hi,h.bi,h.cz,un,ut,high.eq,g0x0,wax0,wax1,wax2,Z22,Z30,Z41,Z50]
     ·rcases ubS h.q.hp (by decide) (341) with Z50|Z50
      ·linarith only[h.q.hc,h.bi,h.cz,un,ut,yn,ya,hg,high.eq,lm,wax0,wax1,wax2,Z22,Z30,Z41,Z50]
      ·linarith only[h.q.hc,h.q.hi,h.bi,h.cz,un,ut,high.w5,g0x0,wax0,wax1,wax2,Z22,Z30,Z41,Z50]
     ·rcases ubS h.q.hp (by decide) (341) with Z50|Z50
      ·linarith only[h.q.hv.1,h.q.hv.2,hg,ie,high.eq,lm,Z41,Z50]
      ·linarith only[h.q.hc,h.q.he.1,h.q.hi,h.bi,h.cz,un,ut,high.eq,lm,g0x0,wax0,wax1,wax2,Z22,Z30,Z50]
     ·rcases ubS h.q.hp (by decide) (341) with Z50|Z50
      ·linarith only[h.q.hv.1,h.q.hv.2,hg,ie,high.eq,lm,Z41,Z50]
      ·linarith only[h.q.hc,h.q.he.1,h.q.hi,h.bi,h.cz,un,ut,high.eq,lm,g0x0,wax0,wax1,wax2,Z22,Z30,Z50]
    ·linarith only[h.q.hc,h.q.hi,h.bi,h.cz,h.pay.pole.1,ie,high.eq,high.w2,g0x0,wax0,wax1,wax2,Z22,Z30,Z31,Z35]
   ·obtain ⟨Z20,Z21⟩:=ued (extra) wax0 (by decide)
    rcases se g0x0 wax0 with ⟨Z30,Z31⟩|Z30
    ·simp only at Z31
     linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hi,h.bi,h.cz,h.pay.pole.1,ut,ie,high.eq,high.w2,lm,g0x0,wax0,Z21,Z31]
    ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hi,h.bi,h.cz,h.pay.pole.1,ut,ie,high.eq,high.w2,lm,g0x0,wax1,Z21,Z30]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,ubL,ubM] at y
   have y2:=restY (by omega)
   simp only[ubq,auxSpec] at y2
   linarith only[h.q.hL,h.q.he.1,h.q.hi,h.b0,h.so,h.cz,h.pay.pole.1,av,yn,ya,ie,high.eq,high.w2,g0x0,g0x1,y,y2]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,ubL,ubM] at y
   have y2:=restY (by omega)
   simp only[ubq,auxSpec] at y2
   linarith only[h.q.hL,h.q.he.1,h.q.hi,h.b0,h.so,h.cz,h.pay.pole.1,av,yn,ya,cm,ie,high.eq,high.w2,g0x0,y,y2]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,ubL,ubM] at y
   have y2:=restY (by omega)
   simp only[ubq,auxSpec] at y2
   linarith only[h.q.hL,h.q.he.1,h.q.hi,h.b0,h.so,h.cz,h.pay.pole.1,av,yn,ya,ie,high.eq,high.w2,g0x0,g0x1,y,y2]
end ProximityPrize.SubmissionBinaryLower.ube.ubf
end
namespace ProximityPrize.SubmissionBinaryLower.uga.Frame
open Lean (RArray)
open FQ RationalRows ube.ubf
set_option maxRecDepth 25000
set_option maxHeartbeats 240000000
theorem LF5208 (z:Site74) (pay:∀ (d:Line53) (C:ℤ),udV .aux 1024 d C → 0≤d.total 1024 z.db (2*z.dt+z.du) z.back z.dt z.x14 ((z.x18-z.x19)/2) z.x10 (z.x17+z.x15-z.x19) (z.x15-2*z.x19) (z.x4+z.x5) z.x5 z.x6 (z.x8-z.x27) z.joint z.cr z.xr z.sr+C*z.mix):F5208 z:=by
 have h:=pay ⟨81305358,75313000,-114999980,29242082,28258033,-57499975,-6949228,0,20996832,124244993,0,14205828,-25967050,6866215,1567203,0,306506⟩ (1129319) ⟨by decide,by decide,by decide,cast75xp821k0⟩
 change (34518428751872+((-41993664)*z.cr+(187382850*z.db+(215794758*z.dt+(115000230*z.du+((-248489986)*z.joint+((-2258638)*z.mix+((-613012)*z.sr+((-29242082)*z.x10+((-13898456)*z.x14+(58483884*z.x15+((-56516066)*z.x17+(26050063*z.x18+((-199533897)*z.x19+((-162610716)*z.x4+((-150626000)*z.x5+229999960*z.x6))))))))))))))))≤0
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
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ez,ezr,erz,kz,kwz,az,ar⟩:=h.noG hz
  simp only[Mode53.zero,Zero,Mode53.spec] at cost
  rcases cost with ⟨z0x0,z0x1,z0x2,z0x3⟩|⟨z0x0,z0x1,z0x2,z0x3,z0x4⟩|⟨z0x0,z0x1⟩|⟨z0x0,z0x1,z0x2⟩|⟨z0x0,z0x1⟩|⟨z0x0,z0x1,z0x2⟩|⟨z0x0,z0x1,z0x2⟩|⟨z0x0,z0x1⟩
  ·rcases h.ucJ with ⟨Z10,Z11⟩|⟨Z10,Z11⟩|⟨Z10,Z11,Z12,Z13⟩|⟨Z10,Z11,Z12,Z13⟩|⟨Z10,Z11,Z12,Z13⟩|⟨Z10,Z11,Z12,Z13⟩|⟨Z10,Z11,Z12,Z13⟩
   ·linarith only[h.q.hc,h.q.hi,h.q.hv.1,h.q.hs,h.cz,un,ue,erz,z0x0,z0x1,z0x3,Z10]
   ·rcases ubS (show (a-a%2)%2=0 by omega) (by decide) (0) with Z20|Z20
    ·linarith only[h.q.hc,h.q.hi,h.q.hv.1,h.q.hs,h.cz,un,ut,ue,erz,z0x0,z0x1,z0x3]
    ·linarith only[h.q.hc,h.q.hi,h.q.hv.1,h.cz,h.limit,un,ut,ue,ya,erz,z0x0,z0x1,z0x3,Z20]
   ·linarith only[h.q.hc,h.q.he.2,h.q.hi,h.q.hv.1,h.cz,un,ut,erz,z0x0,z0x1,z0x3,Z11,Z12]
   ·linarith only[h.q.hc,h.q.he.2,h.q.hi,h.q.hv.1,h.cz,un,ut,erz,z0x0,z0x1,z0x3,Z11,Z12]
   ·linarith only[h.q.hc,h.q.he.2,h.q.hi,h.q.hv.1,h.cz,un,ut,erz,z0x0,z0x1,z0x3,Z11,Z12]
   ·linarith only[h.q.hc,h.q.he.2,h.q.hi,h.q.hv.1,h.cz,un,ut,erz,z0x0,z0x1,z0x3,Z11,Z12]
   ·linarith only[h.q.hc,h.q.he.2,h.q.hi,h.q.hv.1,h.cz,un,ut,erz,z0x0,z0x1,z0x3,Z11,Z12]
  ·rcases h.ucJ with ⟨Z10,Z11⟩|⟨Z10,Z11⟩|⟨Z10,Z11,Z12,Z13⟩|⟨Z10,Z11,Z12,Z13⟩|⟨Z10,Z11,Z12,Z13⟩|⟨Z10,Z11,Z12,Z13⟩|⟨Z10,Z11,Z12,Z13⟩
   ·linarith only[h.q.hc,h.q.hi,h.q.hv.1,h.q.hs,un,ue,erz,z0x0,z0x1,z0x3,z0x4,Z10]
   ·linarith only[h.q.hc,h.q.hi,h.q.hv.1,h.q.hs,un,ut,ue,erz,z0x0,z0x1,z0x3,z0x4]
   ·linarith only[h.q.hc,h.q.he.2,h.q.hi,h.q.hv.1,un,ut,erz,z0x0,z0x1,z0x3,z0x4,Z11,Z12]
   ·linarith only[h.q.hc,h.q.he.2,h.q.hi,h.q.hv.1,un,ut,erz,z0x0,z0x1,z0x3,z0x4,Z11,Z12]
   ·linarith only[h.q.hc,h.q.he.2,h.q.hi,h.q.hv.1,un,ut,erz,z0x0,z0x1,z0x3,z0x4,Z11,Z12]
   ·linarith only[h.q.hc,h.q.he.2,h.q.hi,h.q.hv.1,un,ut,erz,z0x0,z0x1,z0x3,z0x4,Z11,Z12]
   ·linarith only[h.q.hc,h.q.he.2,h.q.hi,h.q.hv.1,un,ut,erz,z0x0,z0x1,z0x3,z0x4,Z11,Z12]
  ·rcases h.noGPay with Z10|⟨Z10,Z11⟩|Z10
   ·linarith only[h.q.he.1,h.q.hv.1,h.q.hv.2,h.b0,h.so,az,hz.hw,z0x0,Z10]
   ·linarith only[h.q.hc,h.q.hL,h.q.hi,h.q.hv.1,h.q.hr,h.cz,ur,ue,erz,z0x0,z0x1,Z10]
   ·rcases h.ucJ with ⟨Z20,Z21⟩|⟨Z20,Z21⟩|⟨Z20,Z21,Z22,Z23⟩|⟨Z20,Z21,Z22,Z23⟩|⟨Z20,Z21,Z22,Z23⟩|⟨Z20,Z21,Z22,Z23⟩|⟨Z20,Z21,Z22,Z23⟩
    ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hi,h.q.hv.1,h.cz,ue,erz,z0x0,z0x1,Z20]
    ·linarith only[h.q.hc,h.q.hL,h.q.he.2,h.q.hi,h.q.hv.1,h.cz,h.limit,un,ut,ue,z0x0,z0x1,Z21]
    ·linarith only[h.q.hc,h.q.hL,h.q.hi,h.q.hv.1,h.cz,un,ut,ezr,erz,hz.hw,z0x0,z0x1]
    ·linarith only[h.q.hc,h.q.hL,h.q.hi,h.q.hv.1,h.q.hr,h.cz,un,ut,ue,erz,z0x0,z0x1]
    ·linarith only[h.q.hc,h.q.hL,h.q.hi,h.q.hv.1,h.q.hr,h.cz,un,ut,ue,erz,z0x0,z0x1]
    ·linarith only[h.q.hc,h.q.hL,h.q.hi,h.q.hv.1,h.q.hr,h.cz,un,ut,ue,erz,z0x0,z0x1]
    ·linarith only[h.q.hc,h.q.hL,h.q.hi,h.q.hv.1,h.q.hr,h.cz,un,ut,ue,erz,z0x0,z0x1]
  ·linarith only[h.q.hc,h.q.hL,h.q.hi,h.q.hv.1,h.q.hr,h.pay.pole.1,ur,ue,erz,z0x0,z0x1,z0x2]
  ·linarith only[h.q.hc,h.q.hL,h.q.hi,h.q.hv.1,h.q.hr,h.cz,h.pay.pole.1,ur,ue,erz,z0x0,z0x1]
  ·linarith only[h.q.hc,h.q.hL,h.q.he.2,h.q.hi,h.q.hv.1,h.b0,h.so,h.cz,h.pay.pole.1,ut,kwz,z0x0,z0x2]
  ·linarith only[h.q.hc,h.q.hL,h.q.he.2,h.q.hi,h.q.hv.1,h.b0,h.so,h.pay.pole.1,ut,kwz,z0x0,z0x1,z0x2]
  ·linarith only[h.q.hc,h.q.hL,h.q.he.2,h.q.hi,h.q.hv.1,h.b0,h.so,h.cz,h.pay.pole.1,ut,kwz,z0x0,z0x1]
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hb0 hg ie hw hf hp cost
  norm_num[ubJ] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ef,gr,her,lf⟩:=h.outside hg hw hf
  simp only[Mode53.far,Mode53.spec] at cost
  rcases ucN cost hp with ⟨z0x0,z0x1⟩|⟨z0x0,z0x1,z0x2⟩|⟨z0x0,z0x1,z0x2⟩|⟨z0x0,z0x1⟩
  ·rcases hf with Z10|Z10
   ·linarith only[h.q.hL,h.q.he.2,h.q.hi,h.q.hv.1,h.q.hK,h.b0,h.so,h.cz,h.pay.pole.1,ut,cm,hg,z0x1,Z10]
   ·linarith only[h.q.hL,h.q.he.2,h.q.hi,h.q.hv.1,h.b0,h.so,h.cz,h.pay.pole.1,ut,yn,ya,cm,hg,z0x0,z0x1,Z10]
  ·linarith only[h.q.hL,h.q.hi,h.q.hv.1,h.b0,h.so,h.cz,h.pay.pole.1,ut,cm,hg,gr,her,z0x0,z0x2]
  ·linarith only[h.q.hi,h.q.hv.1,h.b0,h.so,h.cz,h.pay.pole.1,ut,cm,hg,gr,her,z0x0,z0x1,z0x2]
  ·linarith only[h.q.hL,h.q.he.2,h.q.hi,h.q.hv.1,h.cz,h.pay.pole.1,ut,cm,hw,gr,her,z0x0,z0x1]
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
    ·linarith only[h.q.hc,h.q.he.2,h.q.hi,h.q.hv.1,h.b0,h.so,h.cz,h.pay.pole.1,av,yn,ya,hg,hk,hL,Z10,Z11,Z20]
    ·linarith only[h.q.hc,h.q.he.2,h.q.hi,h.q.hv.1,h.b0,h.so,h.cz,h.pay.pole.1,ut,hg,hk,hL,Z10,Z11,Z20]
   ·rcases nu with Z20|Z20
    ·linarith only[h.q.hc,h.q.he.2,h.q.hi,h.q.hv.1,h.b0,h.so,h.cz,h.pay.pole.1,av,yn,ya,hg,hk,Z10,Z11,Z13,Z20]
    ·linarith only[h.q.hc,h.q.he.2,h.q.hi,h.q.hv.1,h.b0,h.so,h.cz,h.pay.pole.1,ut,hg,hk,Z10,Z11,Z13,Z20]
   ·rcases nu with Z20|Z20
    ·linarith only[h.q.hc,h.q.he.2,h.q.hi,h.q.hv.1,h.b0,h.so,h.cz,h.pay.pole.1,av,yn,ya,hg,hk,Z10,Z11,Z13,Z20]
    ·linarith only[h.q.hc,h.q.he.2,h.q.hi,h.q.hv.1,h.b0,h.so,h.cz,h.pay.pole.1,ut,hg,hk,Z10,Z11,Z13,Z20]
   ·rcases nu with Z20|Z20
    ·linarith only[h.q.hc,h.q.hi,h.q.hv.1,h.q.hs,h.b0,h.so,h.cz,h.pay.pole.1,av,ue,yn,ya,hk,lmu,g0x0,Z12,Z20]
    ·linarith only[h.q.hc,h.q.hi,h.q.hv.1,h.q.hs,h.cz,h.pay.pole.1,re,ut,ur,hk,g0x0,Z10,Z12]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,ubL,ubM] at y
   rcases nu with Z10|Z10
   ·linarith only[h.q.he.2,h.q.hi,h.q.hv.1,h.b0,h.so,h.cz,h.pay.pole.1,ut,ue,yn,ya,cm,hs,lmu,g0x0,y,Z10]
   ·rcases uca nuq with Z20|⟨Z20,Z21⟩
    ·linarith only[h.q.he.2,h.q.hi,h.q.hv.1,h.b0,h.so,h.cz,h.pay.pole.1,ut,cm,hk,lmu,g0x0,y,Z10,Z20]
    ·linarith only[h.q.hi,h.q.hv.1,h.q.hr,h.q.hs,h.cz,h.pay.pole.1,ur,ue,cm,hk,g0x0,y,Z10,Z20]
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
   ·linarith only[h.q.hc,h.q.hv.1,h.b0,h.so,h.cz,h.pay.pole.1,ut,hg,ie,hw,high.eq,la,wax0,wax1,wax2]
   ·rcases ubS h.q.hp (by decide) (57) with Z20|Z20
    ·linarith only[h.q.hc,h.q.hL,h.q.he.2,h.q.hv.1,h.b0,h.cz,h.pay.pole.1,ut,yn,ya,hg,high.eq,la,wax0,wax1,Z20]
    ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hi,h.q.hv.1,h.b0,h.so,h.cz,h.pay.pole.1,ut,g0x0,wax0,wax1,Z20]
   ·rcases ubS h.q.hp (by decide) (50) with Z20|Z20
    ·linarith only[h.q.he.2,h.q.hv.1,h.q.hv.2,h.q.ha,h.b0,h.so,hg,high.eq,wax0,Z20]
    ·linarith only[h.q.hc,h.q.hi,h.q.hv.1,h.b0,h.cz,h.pay.pole.1,ut,yn,ya,hg,high.eq,la,wax0,wax1,wax3,Z20]
   ·rcases ubS h.q.hp (by decide) (44) with Z20|Z20
    ·linarith only[h.q.hc,h.q.hL,h.q.he.2,h.q.hv.1,h.b0,h.cz,h.pay.pole.1,ut,yn,ya,hg,high.eq,la,wax0,wax2,Z20]
    ·rcases step53 k (83) with Z30|Z30
     ·linarith only[h.q.hc,h.q.hL,h.q.hv.1,h.b0,h.so,h.cz,un,ut,ie,g0x0,wax0,wax2,Z20,Z30]
     ·rcases ubS (show (a-a%2)%2=0 by omega) (by decide) (0) with Z40|Z40
      ·rcases step53 e (0) with Z50|Z50
       ·linarith only[h.q.hc,h.q.hL,h.q.hi,h.q.hv.1,h.cz,h.pay.pole.1,ut,ie,g0x0,wax0,wax2,Z20,Z30]
       ·linarith only[h.q.hc,h.q.hL,h.q.hi,h.q.hv.1,h.cz,h.pay.pole.1,ut,ay,high.eq,g0x0,wax0,wax2,Z20,Z40,Z50]
      ·linarith only[h.q.hc,h.q.hL,h.q.he.2,h.q.hi,h.q.hv.1,h.cz,h.pay.pole.1,ut,ya,high.eq,g0x0,wax0,wax2,Z30,Z40]
   ·rcases h.ubv high with ⟨Z20,Z21⟩|⟨Z20,Z21,Z22,Z23⟩|⟨Z20,Z21,Z22,Z23⟩|⟨Z20,Z21,Z22,Z23,Z24⟩|⟨Z20,Z21,Z22,Z23,Z24⟩
    ·linarith only[h.q.hc,h.q.he.2,h.q.hi,h.q.hv.1,h.cz,av,yn,ya,high.eq,lm,g0x0,wax0,wax1,wax2,Z20]
    ·rcases ubS h.q.hp (by decide) (42) with Z30|Z30
     ·linarith only[h.q.hc,h.q.he.2,h.q.hv.1,h.q.ha,h.cz,un,ut,hg,high.eq,lm,wax0,wax1,wax2,Z30]
     ·linarith only[h.q.hc,h.q.he.1,h.q.hi,h.q.hv.1,h.cz,un,ut,high.eq,g0x0,wax0,wax1,wax2,Z21,Z30]
    ·rcases ubS h.q.hp (by decide) (42) with Z30|Z30
     ·linarith only[h.q.he.2,h.q.ha,hg,high.eq,high.w2,lm,Z21,Z30]
     ·linarith only[h.q.hc,h.q.hi,h.cz,un,ut,high.eq,high.w2,lm,g0x0,wax0,wax1,wax2,Z21,Z30]
    ·linarith only[h.q.hc,h.q.he.1,h.q.hi,h.q.hv.1,h.cz,un,ut,high.eq,lm,g0x0,wax0,wax1,wax2,Z21]
    ·linarith only[h.q.hc,h.q.he.1,h.q.hi,h.q.hv.1,h.cz,un,ut,high.eq,lm,g0x0,wax0,wax1,wax2,Z21]
   ·rcases se g0x0 wax0 with ⟨Z20,Z21⟩|Z20
    ·simp only at Z21
     rcases h.ubv high with ⟨Z30,Z31⟩|⟨Z30,Z31,Z32,Z33⟩|⟨Z30,Z31,Z32,Z33⟩|⟨Z30,Z31,Z32,Z33,Z34⟩|⟨Z30,Z31,Z32,Z33,Z34⟩
     ·linarith only[h.q.hc,h.q.hL,h.q.he.2,h.q.hi,h.q.hv.1,h.cz,av,yn,ya,high.eq,lm,g0x0,wax0,wax1,Z30]
     ·linarith only[h.q.hc,h.q.hL,h.q.hi,h.q.hv.1,h.q.ha,h.cz,un,ut,high.eq,lm,g0x0,wax0,wax1,Z32]
     ·linarith only[h.q.hc,h.q.hL,h.q.he.2,h.q.hi,h.q.hv.1,h.cz,un,ut,yn,ya,high.eq,lm,g0x0,wax0,wax1]
     ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hi,h.q.hv.1,h.cz,un,ut,high.eq,lm,g0x0,wax0,wax1,Z31]
     ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hi,h.q.hv.1,h.cz,un,ut,high.eq,lm,g0x0,wax0,wax1,Z31]
    ·linarith only[h.q.hc,h.q.hL,h.q.he.2,h.q.hi,h.q.hv.1,h.cz,h.pay.pole.1,ut,yn,ya,high.eq,lm,g0x0,wax1,Z20]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,ubL,ubM] at y
   linarith only[h.q.hL,h.q.he.2,h.q.hi,h.q.hv.1,h.b0,h.cz,h.pay.pole.1,ut,yn,ya,high.eq,lm,la,g0x0,g0x1,y]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,ubL,ubM] at y
   linarith only[h.q.hL,h.q.he.2,h.q.hi,h.q.hv.1,h.b0,h.cz,h.pay.pole.1,ut,yn,ya,cm,high.eq,lm,la,g0x0,y]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,ubL,ubM] at y
   rcases ubV hb0 (by decide) (26) with Z10|Z10
   ·linarith only[h.q.hL,h.q.he.2,h.q.hi,h.q.hv.1,h.b0,h.cz,h.pay.pole.1,ut,yn,ya,high.eq,lm,la,g0x0,g0x1,y]
   ·linarith only[h.q.hL,h.q.he.2,h.q.hi,h.q.hv.1,h.b0,h.cz,h.pay.pole.1,ut,yn,ya,cm,high.eq,lm,la,y,Z10]
end ProximityPrize.SubmissionBinaryLower.ube.ubf
end
namespace ProximityPrize.SubmissionBinaryLower.uga.Frame
open Lean (RArray)
open FQ RationalRows ube.ubf
set_option maxRecDepth 25000
set_option maxHeartbeats 240000000
theorem LF5248 (z:Site74) (pay:∀ (d:Line53),ub6 .a 128 d → 0≤d.total 128 z.db (2*z.dt+z.du) z.back z.dt z.x14 ((z.x18-z.x19)/2) z.x10 (z.x17+z.x15-z.x19) (z.x15-2*z.x19) (z.x4+z.x5) z.x5 z.x6 (z.x8-z.x27) z.joint z.cr z.xr z.sr):F5248 z:=by
 have h:=pay ⟨5073772,5073772,20,1181276,1355475,-2536611,-324398,0,1014237,1505637,0,660338,-1124765,338078,69925,0,56345⟩ ⟨by decide,by decide,by decide,cast75xh7k133⟩
 change (1519575442688+((-2028474)*z.cr+(8084850*z.db+(9567806*z.dt+(5073502*z.du+((-3011274)*z.joint+((-112690)*z.sr+((-1181276)*z.x10+((-648796)*z.x14+(2362272*z.x15+((-2710950)*z.x17+(1111085*z.x18+((-8546579)*z.x19+((-10147544)*z.x4+((-10147544)*z.x5+(-40)*z.x6)))))))))))))))≤0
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
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ez,ezr,erz,kz,kwz,az,ar⟩:=h.noG hz
  simp only[Zero,ubq,auxSpec] at mix
  change Zero45 _ _ _ _ _ at cost
  rcases cost with ⟨z0x0,z0x1,z0x2,z0x3⟩|⟨z0x0,z0x1⟩|⟨z0x0,z0x1⟩|⟨z0x0,z0x1⟩|⟨z0x0,z0x1⟩
  ·rcases uqn (mix) z0x0 (by decide) with ⟨Z10,Z11,Z12,Z13⟩|⟨Z10,Z11,Z12,Z13,Z14⟩
   ·linarith only[h.q.hc,h.q.he.1,h.q.hi,h.q.hv.1,h.q.hr,h.q.hs,ur,kwz]
   ·linarith only[h.q.hc,h.q.he.1,h.q.hi,h.q.hv.1,h.q.hr,h.q.hs,ur,kwz]
  ·rcases uhz (mix) z0x0 (by decide) with ⟨Z10,Z11⟩|⟨Z10,Z11,Z12⟩
   ·linarith only[h.q.hc,h.q.he.1,h.q.hi,h.q.hv.1,h.q.hr,ur,erz,z0x0]
   ·linarith only[h.q.hc,h.q.he.1,h.q.hi,h.q.hv.1,h.q.hr,ur,erz,z0x0]
  ·obtain ⟨Z10,Z11⟩:=ugc (mix) z0x0 (by decide)
   linarith only[h.q.hc,h.q.he.1,h.q.hi,h.q.hv.1,h.q.hr,ur,erz,z0x0]
  ·obtain ⟨Z10,Z11⟩:=ugT (mix) z0x0 (by decide)
   linarith only[h.q.hc,h.q.he.1,h.q.hi,h.q.hv.1,h.q.hr,ur,erz,z0x0]
  ·rcases uqo (mix) z0x0 (by decide) with ⟨Z10,Z11,Z12⟩|⟨Z10,Z11,Z12⟩|⟨Z10,Z11⟩
   ·linarith only[h.q.hc,h.q.he.1,h.q.hi,h.q.hv.1,um,uk,kwz,z0x0]
   ·linarith only[h.q.hc,h.q.he.1,h.q.hi,h.q.hv.1,um,uk,kwz,z0x0]
   ·linarith only[h.q.hc,h.q.he.1,h.q.hi,h.q.hv.1,um,uk,kwz,Z10]
 ·intro k r e w a H G c b v i p T u z L xT yT yW h lev hb0 hg ie hw hf hp cost mix
  norm_num[ubJ] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ef,gr,her,lf⟩:=h.outside hg hw hf
  obtain ⟨cost,more⟩:=cost
  simp only[ubq,auxSpec] at mix
  rcases cost with ⟨z0x0,z0x1⟩|⟨z0x0,z0x1⟩|⟨z0x0,z0x1,z0x2⟩|⟨z0x0,z0x1,z0x2⟩|⟨z0x0,z0x1⟩
  ·rcases ulh (ucN mix hp) z0x0 (by decide) with ⟨Z10,Z11⟩|⟨Z10,Z11,Z12⟩
   ·linarith only[h.q.hc,h.q.he.2,h.q.hi,h.q.hv.1,h.b0,h.so,um,uk,hg,her]
   ·linarith only[h.q.hc,h.q.he.2,h.q.hi,h.q.hv.1,h.b0,h.so,um,hg,her,Z10]
  ·obtain ⟨Z10,Z11,Z12⟩:=uet (ucN mix hp) z0x0 (by decide)
   linarith only[h.q.hc,h.q.he.2,h.q.hi,h.q.hv.1,h.b0,h.so,um,hg,her,z0x0]
  ·rcases umh (ucN mix hp) z0x0 (by decide) with ⟨Z10,Z11,Z12⟩|⟨Z10,Z11⟩
   ·linarith only[h.q.hc,h.q.he.2,h.q.hi,h.q.hv.1,h.b0,um,hg,ef,her,z0x0]
   ·linarith only[h.q.hc,h.q.he.2,h.q.hi,h.q.hv.1,um,hg,hw,her,Z10]
  ·obtain ⟨Z10,Z11⟩:=uqh (ucN mix hp) z0x0 (by decide)
   linarith only[h.q.hc,h.q.he.2,h.q.hi,h.q.hv.1,um,hg,hw,her,z0x0]
  ·obtain ⟨Z10,Z11⟩:=uqi (ucN mix hp) z0x0 (by decide)
   linarith only[h.q.hc,h.q.he.2,h.q.hi,h.q.hv.1,um,hg,hw,her,z0x0]
 ·intro k r e w a H G c b v i p T u z L xT yT yW h lev hg ie hk hs hv hL hX cost mix
  norm_num[ubJ] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have rv:2*v≤r:=by have :=h.q.hv;have :=h.q.hr;by_cases t:v=1<;>[have :=hv t;skip]<;>omega
  obtain ⟨M,nu,lmu,xmu,nuq,rest,eqn⟩:=cost
  obtain ⟨R,nu2,lmu2,xmu2,nuq2,rest2,eqn2⟩:=mix
  obtain ⟨U67,nu,lmu,xmu,nuq,um67,ur67⟩:=uq7 nu lmu xmu nuq nu2 lmu2 xmu2 nuq2
  rcases h.step hg with g0x0|g0x0
  ·specialize eqn g0x0
   simp only[Mode53.spec,ubL,ubM] at eqn
   specialize eqn2 g0x0
   simp only[ubq,auxSpec] at eqn2
   rcases u1e eqn eqn2 um67 ur67 (by decide) with ⟨⟨wx0,wx1⟩,⟨wx2,wx3⟩⟩|⟨⟨wx0,wx1,wx2,wx3⟩,⟨wx4,wx5,wx6,wx7⟩⟩|⟨⟨wx0,wx1,wx2,wx3⟩,⟨wx4,wx5,wx6,wx7⟩⟩|⟨⟨wx0,wx1,wx2⟩,⟨wx3,wx4,wx5⟩⟩
   ·linarith only[h.q.hc,h.q.he.2,h.q.hi,h.q.hv.1,un,ue,hg,hk,hs]
   ·linarith only[h.q.hc,h.q.he.2,h.q.hi,h.q.hv.1,un,ue,hg,hk,hs]
   ·linarith only[h.q.hc,h.q.he.2,h.q.hi,h.q.hv.1,un,ue,hg,hk,hs]
   ·linarith only[h.q.hc,h.q.he.2,h.q.hi,h.q.hv.1,un,ue,hg,hk,hs]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,ubL,ubM] at y
   have y2:=rest2 (by omega)
   simp only[ubq,auxSpec] at y2
   have y71:-3072+3*U67≤yT:=by linarith only[y,um67]
   have w71:-4096+2*U67≤yW:=by linarith only[y2,ur67]
   linarith only[h.q.he.2,h.q.hi,h.q.hv.1,un,ue,cm,hk,hs,g0x0]
 ·intro k r e w a H G c b v i p T u z L xT yT yW h lev hb0 high cost restY mainY _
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
   simp only[Main,ubq,auxSpec] at extra
   rcases one with ⟨wax0,wax1,wax2,wax3⟩|⟨wax0,wax1,wax2⟩|⟨wax0,wax1,wax2⟩|⟨wax0,wax1⟩|⟨wax0,wax1,wax2,wax3⟩|⟨wax0,wax1,wax2⟩|⟨wax0,wax1,wax2,_⟩|⟨wax0,wax1⟩
   ·obtain ⟨Z20,Z21,Z22,Z23⟩:=compatibleMain67x0 (extra) wax0 (by decide)
    linarith only[h.q.hv.1,h.q.hv.2,h.q.ha,h.b0,h.so,hg,hw,high.eq,wax0]
   ·obtain ⟨Z20,Z21,Z22⟩:=compatibleMain67x1 (extra) wax0 (by decide)
    linarith only[h.q.hv.1,h.q.hv.2,h.q.ha,h.b0,h.so,hg,hw,high.eq,wax0]
   ·obtain ⟨Z20,Z21,Z22⟩:=uqj (extra) wax0 (by decide)
    linarith only[h.q.hc,h.q.he.2,h.q.hv.1,h.b0,h.so,av,hg,hw,high.eq,la,wax0]
   ·obtain ⟨Z20,Z21⟩:=uqk (extra) wax0 (by decide)
    linarith only[h.q.hc,h.q.he.2,h.q.hi,h.q.hv.1,h.b0,h.so,av,hg,high.eq,la,wax0]
   ·obtain ⟨Z20,Z21,Z22,Z23⟩:=uql (extra) wax0 (by decide)
    linarith only[h.q.hc,h.q.he.2,h.q.hi,h.q.hv.1,h.b0,h.so,av,hg,high.eq,la,wax0]
   ·obtain ⟨Z20,Z21,Z22⟩:=uqm (extra) wax0 (by decide)
    linarith only[h.q.hc,h.q.he.2,h.q.hi,h.q.hv.1,h.b0,h.so,av,hg,high.eq,la,wax0]
   ·obtain ⟨Z20,Z21,Z22,_⟩:=uiO (extra) wax0 (by decide)
    linarith only[h.q.hc,h.q.he.2,h.q.hi,h.q.hv.1,av,yn,ya,hg,high.eq,lm,wax0]
   ·obtain ⟨Z20,Z21⟩:=ued (extra) wax0 (by decide)
    rcases se g0x0 wax0 with ⟨Z30,Z31⟩|Z30
    ·simp only at Z31
     linarith only[h.q.hc,h.q.he.2,h.q.hi,h.q.hv.1,av,yn,ya,hg,high.eq,lm,wax0]
    ·linarith only[h.q.hc,h.q.he.2,h.q.hi,h.q.hv.1,av,yn,ya,hg,high.eq,lm,Z30]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,ubL,ubM] at y
   have y2:=restY (by omega)
   simp only[ubq,auxSpec] at y2
   linarith only[h.q.he.2,h.q.hi,h.q.hv.1,h.b0,av,yn,ya,high.eq,lm,la,g0x0,g0x1]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,ubL,ubM] at y
   have y2:=restY (by omega)
   simp only[ubq,auxSpec] at y2
   linarith only[h.q.he.2,h.q.hi,h.q.hv.1,h.b0,av,yn,ya,cm,high.eq,lm,la,g0x0]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,ubL,ubM] at y
   have y2:=restY (by omega)
   simp only[ubq,auxSpec] at y2
   linarith only[h.q.he.2,h.q.hi,h.q.hv.1,h.b0,av,yn,ya,high.eq,lm,la,g0x0,g0x1]
end ProximityPrize.SubmissionBinaryLower.ube.ubf
end
namespace ProximityPrize.SubmissionBinaryLower.uga.Frame
open Lean (RArray)
open FQ RationalRows ube.ubf
set_option maxRecDepth 25000
set_option maxHeartbeats 240000000
theorem LF5209 (z:Site74) (pay:∀ (d:Line53) (C:ℤ),udV .aux 1024 d C → 0≤d.total 1024 z.db (2*z.dt+z.du) z.back z.dt z.x14 ((z.x18-z.x19)/2) z.x10 (z.x17+z.x15-z.x19) (z.x15-2*z.x19) (z.x4+z.x5) z.x5 z.x6 (z.x8-z.x27) z.joint z.cr z.xr z.sr+C*z.mix):F5209 z:=by
 have h:=pay ⟨500,500,20,45,70,25,-2,0,10,-124244944,0,0,121453,0,0,0,0⟩ (0) ⟨by decide,by decide,by decide,cast75xs821k0⟩
 change ((-127350603776)+((-20)*z.cr+(324*z.db+(596*z.dt+(230*z.du+(248489888*z.joint+((-45)*z.x10+((-4)*z.x14+((-190)*z.x15+((-140)*z.x17+((-121451)*z.x18+(121691*z.x19+((-1000)*z.x4+((-1000)*z.x5+(-40)*z.x6))))))))))))))≤0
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
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ez,ezr,erz,kz,kwz,az,ar⟩:=h.noG hz
  rcases cost with Z0|Z0|Z0
  ·rcases ubS h.q.hp (by decide) (1) with Z10|Z10
   ·rcases h.ucJ with ⟨Z20,Z21⟩|⟨Z20,Z21⟩|⟨Z20,Z21,Z22,Z23⟩|⟨Z20,Z21,Z22,Z23⟩|⟨Z20,Z21,Z22,Z23⟩|⟨Z20,Z21,Z22,Z23⟩|⟨Z20,Z21,Z22,Z23⟩
    ·linarith only[h.q.hc,h.q.hi,h.q.hv.1,h.bi,h.so,un,erz,kz,Z0]
    ·rcases ubS h.q.hp (by decide) (0) with Z30|Z30
     ·rcases ubS (show (a-a%2)%2=0 by omega) (by decide) (0) with Z40|Z40
      ·linarith only[h.q.hc,h.q.hi,h.q.hv.1,h.bi,h.so,re,un,erz,Z0]
      ·linarith only[h.q.hc,h.q.hv.1,h.bi,h.so,h.limit,un,ya,erz,Z0,Z30,Z40]
     ·linarith only[h.q.hc,h.q.he.2,h.q.hi,h.q.hv.1,h.bi,h.so,un,erz,Z30]
    ·rcases ubS (show (a-a%2)%2=0 by omega) (by decide) (1) with Z30|Z30
     ·linarith only[h.q.hc,h.q.hv.1,h.bi,h.so,un,ay,erz,az,Z0,Z21,Z30]
     ·linarith only[h.q.hc,h.q.he.2,h.q.hv.1,h.b0,h.bi,h.so,un,ya,Z0,Z21,Z30]
    ·rcases ubS (show (a-a%2)%2=0 by omega) (by decide) (1) with Z30|Z30
     ·linarith only[h.q.hc,h.q.hv.1,h.bi,h.so,un,ay,erz,az,Z0,Z21,Z30]
     ·linarith only[h.q.hc,h.q.hi,h.q.hv.1,h.bi,h.so,un,ya,erz,Z0,Z21,Z30]
    ·linarith only[h.q.hc,h.q.hi,h.q.hv.1,h.bi,h.so,un,erz,az,Z0,Z21]
    ·linarith only[h.q.hc,h.q.hi,h.q.hv.1,h.bi,h.so,un,erz,az,Z0,Z21]
    ·linarith only[h.q.hc,h.q.hi,h.q.hv.1,h.bi,h.so,un,erz,az,Z0,Z21]
   ·linarith only[h.q.hc,h.q.he.2,h.q.hi,h.q.hv.1,h.bi,h.so,un,Z0,Z10]
  ·linarith only[h.q.hc,h.q.he.1,h.q.hi,h.q.hv.1,h.bi,h.so,un,erz,Z0]
  ·linarith only[h.q.hc,h.q.he.2,h.q.hi,h.q.hv.1,h.bi,h.so,un,kz,Z0]
 ·intro k r e w a H G c b v i p T u h lev hb0 hg ie hw
  norm_num[ubJ] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  rcases ubV hb0 (by decide) (0) with Z0|Z0
  ·rcases step53 i (0) with Z10|Z10
   ·rcases step53 k (0) with Z20|Z20
    ·rcases ubV hb0 (by decide) (-1) with Z30|Z30
     ·linarith only[h.q.hc,h.q.he.2,h.q.hv.2,h.q.hK,h.bi,h.so,un,hg,Z20,Z30]
     ·linarith only[h.q.hc,h.q.hv.1,h.q.hr,h.b0,h.so,un,ue,hg,Z10,Z20]
    ·linarith only[h.q.hc,h.q.he.2,h.b0,h.bi,h.so,un,ue,hg,Z0,Z20]
   ·rcases step53 k (-1) with Z20|Z20
    ·linarith only[h.q.hc,h.q.hv.1,h.q.hv.2,h.b0,h.so,re,un,hg,ie,Z20]
    ·linarith only[h.q.hc,h.q.he.2,h.q.hv.2,h.bi,h.so,un,hg,Z0,Z10,Z20]
  ·linarith only[h.q.hc,h.q.he.2,h.q.hi,h.q.hv.2,h.bi,h.so,un,hg,hw,Z0]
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
   ·linarith only[h.q.he.2,h.q.hv.1,h.b0,h.so,un,cm,hg,high.eq,la,Z0,Z10]
   ·rcases ubS (show (a-a%2)%2=0 by omega) (by decide) (0) with Z20|Z20
    ·linarith only[h.q.he.2,h.q.hi,h.q.hv.1,h.bi,h.so,un,ay,cm,high.eq,Z0,Z10,Z20]
    ·rcases step53 k (19) with Z30|Z30
     ·linarith only[h.q.hv.1,h.b0,h.so,un,ya,cm,hg,high.eq,Z0,Z10,Z20,Z30]
     ·linarith only[h.q.he.2,h.q.hi,h.bi,h.so,un,cm,hg,Z0,Z10,Z30]
  ·rcases h.bucket hg with Z10|⟨Z10,Z11⟩|⟨Z10,Z11⟩|⟨Z10,Z11⟩
   ·rcases ubS h.q.hp (by decide) (11) with Z20|Z20
    ·rcases h.vCases with Z30|⟨Z30,Z31,Z32,Z33,Z34,Z35⟩
     ·rcases ubS (show (a-a%2)%2=0 by omega) (by decide) (1) with Z40|Z40
      ·linarith only[h.q.hc,h.q.hi,h.bi,un,high.eq,high.w5,lm,Z0,Z10,Z20,Z30]
      ·linarith only[h.q.hc,h.bi,un,ya,ie,high.w5,lm,Z0,Z10,Z20,Z30,Z40]
     ·linarith only[h.q.hc,h.q.he.2,h.q.hi,h.bi,un,hg,high.w2,Z0,Z20,Z30]
    ·rcases h.vCases with Z30|⟨Z30,Z31,Z32,Z33,Z34,Z35⟩
     ·linarith only[h.q.hc,h.q.he.1,h.q.hi,h.bi,un,high.w5,Z0,Z10,Z20,Z30]
     ·linarith only[h.q.hc,h.q.hi,h.bi,un,ie,high.eq,Z0,Z10,Z20,Z30,Z31]
   ·linarith only[h.q.he.2,h.q.hi,h.bi,h.so,un,high.eq,high.w2,lm,la,Z10,Z11]
   ·rcases ubV hb0 (by decide) (7) with Z20|Z20
    ·linarith only[h.q.he.2,h.q.hi,h.q.hv.1,h.b0,h.so,un,cm,high.eq,la,Z10,Z20]
    ·rcases ubS (show (a-a%2)%2=0 by omega) (by decide) (0) with Z30|Z30
     ·linarith only[h.q.he.2,h.q.hi,h.b0,un,ay,cm,high.eq,high.w2,lm,la,Z10,Z30]
     ·rcases ubV hb0 (by decide) (8) with Z40|Z40
      ·linarith only[h.q.he.2,h.q.hi,h.q.hv.1,h.bi,h.so,un,ya,cm,high.eq,Z10,Z30,Z40]
      ·linarith only[h.q.hi,h.q.hv.2,h.bi,un,cm,ie,high.w2,high.w5,Z10,Z40]
   ·linarith only[h.q.he.2,h.q.hi,h.bi,h.so,un,cm,high.eq,high.w2,lm,la,Z11]
end ProximityPrize.SubmissionBinaryLower.ube.ubf
end
namespace ProximityPrize.SubmissionBinaryLower.uga.Frame
open Lean (RArray)
open FQ RationalRows ube.ubf
set_option maxRecDepth 25000
set_option maxHeartbeats 240000000
theorem LF5054 (z:Site74) (pay:∀ (d:Line53),ub6 .even 32 d → 0≤d.total 32 z.db (2*z.dt+z.du) z.back z.dt z.x14 ((z.x18-z.x19)/2) z.x10 (z.x17+z.x15-z.x19) (z.x15-2*z.x19) (z.x4+z.x5) z.x5 z.x6 (z.x8-z.x27) z.joint z.cr z.xr z.sr):F5054 z:=by
 have h:=pay ⟨408799647,284989442,-328773433,145296068,100200302,-166510857,-139692921,0,34130860,70020417,0,0,480775,0,0,0,0⟩ ⟨by decide,by decide,by decide,⟨by decide,by decide,cast75xp629k35⟩⟩
 change (72987257602048+((-34130860)*z.cr+(530485359*z.db+(451500121*z.dt+(245496370*z.du+((-70020417)*z.joint+((-72648034)*z.x10+((-139692921)*z.x14+(66310555*z.x15+((-100200302)*z.x17+(69606073*z.x18+((-302427485)*z.x19+((-408799647)*z.x4+((-284989442)*z.x5+328773433*z.x6))))))))))))))≤0
 norm_num [Line53.total,Line53.offset] at h
 linear_combination (2:ℚ)/2*h
end ProximityPrize.SubmissionBinaryLower.uga.Frame
