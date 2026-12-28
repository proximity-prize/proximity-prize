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
theorem uCJv (z:Site74) (pay:∀ (d:Line53),ub6 .p 64 d -> 0≤d.total 64 z.db (2*z.dt+z.du) z.back z.dt z.x14 ((z.x18-z.x19)/2) z.x10 (z.x17+z.x15-z.x19) (z.x15-2*z.x19) (z.x4+z.x5) z.x5 z.x6 (z.x8-z.x27) z.joint z.cr z.xr z.sr) (ha:z.x20=z.x8-z.x27):F566 z:=by
 have h:=pay ⟨100000000,66363307,-100000000,23827585,26206548,-49317352,-15482704,19672211,2830843,99351484,0,100000000,-13554156,31332,1167561,179913,1421215⟩ ⟨by decide,by decide,by decide,uDFq⟩
 change 30447503959168+((-5661686)*z.cr+(178688844*z.db+((-178415780)*z.dt+(100068266*z.du+((-198702968)*z.joint+((-2842430)*z.sr+((-23827585)*z.x10+((-30965408)*z.x14+(46221608*z.x15+((-52413096)*z.x17+(29005528*z.x18+((-173861840)*z.x19+((-39344422)*z.x20+((-200000000)*z.x4+((-132726614)*z.x5+(200000000*z.x6+((-359826)*z.xr)))))))))))))))))<=0
 rw[ha]
 norm_num [Line53.total,Line53.offset] at h
 linear_combination (2:ℚ)*h
theorem uCJw (z:Site74) (pay:∀ (d:Line53) (C:ℤ),udV .aux 64 d C -> 0≤d.total 64 z.db (2*z.dt+z.du) z.back z.dt z.x14 ((z.x18-z.x19)/2) z.x10 (z.x17+z.x15-z.x19) (z.x15-2*z.x19) (z.x4+z.x5) z.x5 z.x6 (z.x8-z.x27) z.joint z.cr z.xr z.sr+C*z.mix) (ha:z.x20=z.x8-z.x27):F567 z:=by
 have h:=pay ⟨100000000,7384611,-100000000,26439918,24183242,-50582963,-8605240,3089244,11647625,100000000,0,100000000,-20442598,6263253,1004714,0,219058⟩ (1003678) ⟨by decide,by decide,by decide,uBDT⟩
 change 30458994382080+((-23295250)*z.cr+(171336636*z.db+((-166351356)*z.dt+(101246320*z.du+((-200000000)*z.joint+((-2007356)*z.mix+((-438116)*z.sr+((-26439918)*z.x10+((-17210480)*z.x14+(52799442*z.x15+((-48366484)*z.x17+(22784585*z.x18+((-176749953)*z.x19+((-6178488)*z.x20+((-200000000)*z.x4+((-14769222)*z.x5+(200000000*z.x6)))))))))))))))))<=0
 rw[ha]
 norm_num [Line53.total,Line53.offset] at h
 linear_combination (2:ℚ)*h
theorem uCJx (z:Site74) (pay:∀ (d:Line53) (C:ℤ),udV .aux 64 d C -> 0≤d.total 64 z.db (2*z.dt+z.du) z.back z.dt z.x14 ((z.x18-z.x19)/2) z.x10 (z.x17+z.x15-z.x19) (z.x15-2*z.x19) (z.x4+z.x5) z.x5 z.x6 (z.x8-z.x27) z.joint z.cr z.xr z.sr+C*z.mix):F568 z:=by
 have h:=pay ⟨100000000,7384611,-100000000,26439918,24183242,-50582963,-8605240,3089244,11647625,100000000,0,100000000,-20442598,6263253,1004714,0,219058⟩ (1003678) ⟨by decide,by decide,by decide,uBDT⟩
 change 30458994382080+((-23295250)*z.cr+(171336636*z.db+((-166351356)*z.dt+(101246320*z.du+((-200000000)*z.joint+((-2007356)*z.mix+((-438116)*z.sr+((-26439918)*z.x10+((-17210480)*z.x14+(52799442*z.x15+((-48366484)*z.x17+(22784585*z.x18+((-176749953)*z.x19+(6178488*z.x27+((-200000000)*z.x4+((-14769222)*z.x5+(200000000*z.x6+((-6178488)*z.x8))))))))))))))))))<=0
 norm_num [Line53.total,Line53.offset] at h
 linear_combination (2:ℚ)*h
theorem uCJy (z:Site74) (pay:∀ (d:Line53) (E:ℤ),0≤d.n -> 0≤d.p -> 0≤d.l -> RulesSp73 .p 32 d E -> 0≤d.total 32 z.db (2*z.dt+z.du) z.back z.dt z.x14 ((z.x18-z.x19)/2) z.x10 (z.x17+z.x15-z.x19) (z.x15-2*z.x19) (z.x4+z.x5) z.x5 z.x6 (z.x8-z.x27) z.joint z.cr z.xr z.sr+E*z.x23):F569 z:=by
 have h:=pay ⟨100000000,65765593,-100000000,26724574,23751849,-23843027,-16562122,0,3295330,0,0,100000000,-12546561,2030244,445585,1550657,1029918⟩ (7040766) (by decide) (by decide) (by decide) uDFQ
 change 30522694902848+((-6590660)*z.cr+(187526238*z.db+((-183714854)*z.dt+(100952846*z.du+((-2059836)*z.sr+((-26724574)*z.x10+((-33124244)*z.x14+(182356*z.x15+((-47503698)*z.x17+(27078439*z.x18+((-74946849)*z.x19+((-14081532)*z.x23+((-200000000)*z.x4+((-131531186)*z.x5+(200000000*z.x6+((-3101314)*z.xr))))))))))))))))<=0
 norm_num [Line53.total,Line53.offset] at h
 linear_combination (2:ℚ)*h
theorem uAfp (z:Site74) (pay:∀ (d:Line53),ub6 .a 128 d -> 0≤d.total 128 z.db (2*z.dt+z.du) z.back z.dt z.x14 ((z.x18-z.x19)/2) z.x10 (z.x17+z.x15-z.x19) (z.x15-2*z.x19) (z.x4+z.x5) z.x5 z.x6 (z.x8-z.x27) z.joint z.cr z.xr z.sr):F570 z:=by
 have h:=pay ⟨100000000,93084925,-100000000,15137024,79415858,100000000,15066148,0,47503413,-12148001,3455523,5036262,-73354686,72620548,4114373,0,3864022⟩ ⟨by decide,by decide,by decide,uDDB⟩
 change 30560507650688+((-3455523)*z.back+((-47503413)*z.cr+(94623758*z.db+(273515246*z.dt+(94552882*z.du+(12148001*z.joint+((-3864022)*z.sr+((-7568512)*z.x10+(15066148*z.x14+((-179415858)*z.x15+((-79415858)*z.x17+((-7166005)*z.x18+(286581863*z.x19+((-100000000)*z.x4+((-93084925)*z.x5+(100000000*z.x6))))))))))))))))<=0
 norm_num [Line53.total,Line53.offset] at h
 linear_combination (1:ℚ)*h
theorem uAwr (z:Site74) (pay:∀ (d:Line53),ub6 .p 128 d -> 0≤d.total 128 z.db (2*z.dt+z.du) z.back z.dt z.x14 ((z.x18-z.x19)/2) z.x10 (z.x17+z.x15-z.x19) (z.x15-2*z.x19) (z.x4+z.x5) z.x5 z.x6 (z.x8-z.x27) z.joint z.cr z.xr z.sr):F571 z:=by
 have h:=pay ⟨100000000,198080,-100000000,25981963,25404597,-50643760,-18580852,0,3461473,99257200,0,100000000,-10588189,2352121,163818,1300620,1054696⟩ ⟨by decide,by decide,by decide,uDC1⟩
 change 30585998273024+((-6922946)*z.cr+(191898750*z.db+((-180806270)*z.dt+(102773120*z.du+((-198514400)*z.joint+((-2109392)*z.sr+((-25981963)*z.x10+((-37161704)*z.x14+(50478326*z.x15+((-50809194)*z.x17+(26816920*z.x18+((-178582766)*z.x19+((-200000000)*z.x4+((-396160)*z.x5+(200000000*z.x6+((-2601240)*z.xr))))))))))))))))<=0
 norm_num [Line53.total,Line53.offset] at h
 linear_combination (2:ℚ)*h
theorem uCJz (z:Site74) (pay:∀ (d:Line53),ub6 .p 128 d -> 0≤d.total 128 z.db (2*z.dt+z.du) z.back z.dt z.x14 ((z.x18-z.x19)/2) z.x10 (z.x17+z.x15-z.x19) (z.x15-2*z.x19) (z.x4+z.x5) z.x5 z.x6 (z.x8-z.x27) z.joint z.cr z.xr z.sr) (ha:z.x20=z.x8-z.x27) (hz:2*z.dt+z.du=0):F572 z:=by
 have h:=pay ⟨100000000,59708598,-100000000,23484001,28844223,74404859,-19792440,-4894131,3011162,-63769683,0,100000000,-9395584,6759406,231380,1474866,757395⟩ ⟨by decide,by decide,by decide,uDDI⟩
 change 30605920687104+((-6022324)*z.cr+(191209330*z.db+((-172583538)*z.dt+(104656448*z.du+(127539366*z.joint+((-1514790)*z.sr+((-23484001)*z.x10+((-39584880)*z.x14+((-206498164)*z.x15+((-57688446)*z.x17+(22428618*z.x18+(332879264*z.x19+(9788262*z.x20+((-200000000)*z.x4+((-119417196)*z.x5+(200000000*z.x6+((-2949732)*z.xr)))))))))))))))))<=0
 rw[ha]
 rw[hz] at h
 norm_num [Line53.total,Line53.offset] at h
 linear_combination (2:ℚ)*h + (104656448:ℚ)*hz
theorem uCJ0 (z:Site74) (pay:∀ (d:Line53),ub6 .a 64 d -> 0≤d.total 64 z.db (2*z.dt+z.du) z.back z.dt z.x14 ((z.x18-z.x19)/2) z.x10 (z.x17+z.x15-z.x19) (z.x15-2*z.x19) (z.x4+z.x5) z.x5 z.x6 (z.x8-z.x27) z.joint z.cr z.xr z.sr) (ha:z.x20=z.x8-z.x27):F573 z:=by
 have h:=pay ⟨100000000,64267001,-100000000,28176309,22133232,-50302258,-9455873,14089766,7422350,91159150,0,100000000,-19739421,4011838,1351735,1507127,661356⟩ ⟨by decide,by decide,by decide,uBDY⟩
 change 30613657623424+((-14844700)*z.cr+(175883446*z.db+((-173407118)*z.dt+(100619082*z.du+((-182318300)*z.joint+((-1322712)*z.sr+((-28176309)*z.x10+((-18911746)*z.x14+(56338052*z.x15+((-44266464)*z.x17+(25183456*z.x18+((-182126024)*z.x19+((-28179532)*z.x20+((-200000000)*z.x4+((-128534002)*z.x5+(200000000*z.x6+((-3014254)*z.xr)))))))))))))))))<=0
 rw[ha]
 norm_num [Line53.total,Line53.offset] at h
 linear_combination (2:ℚ)*h
theorem uCJ1 (z:Site74) (pay:∀ (d:Line53),ub6 .a 64 d -> 0≤d.total 64 z.db (2*z.dt+z.du) z.back z.dt z.x14 ((z.x18-z.x19)/2) z.x10 (z.x17+z.x15-z.x19) (z.x15-2*z.x19) (z.x4+z.x5) z.x5 z.x6 (z.x8-z.x27) z.joint z.cr z.xr z.sr):F574 z:=by
 have h:=pay ⟨100000000,64267001,-100000000,28176309,22133232,-50302258,-9455873,14089766,7422350,91159150,0,100000000,-19739421,4011838,1351735,1507127,661356⟩ ⟨by decide,by decide,by decide,uBDY⟩
 change 30613657623424+((-14844700)*z.cr+(175883446*z.db+((-173407118)*z.dt+(100619082*z.du+((-182318300)*z.joint+((-1322712)*z.sr+((-28176309)*z.x10+((-18911746)*z.x14+(56338052*z.x15+((-44266464)*z.x17+(25183456*z.x18+((-182126024)*z.x19+(28179532*z.x27+((-200000000)*z.x4+((-128534002)*z.x5+(200000000*z.x6+((-28179532)*z.x8+((-3014254)*z.xr))))))))))))))))))<=0
 norm_num [Line53.total,Line53.offset] at h
 linear_combination (2:ℚ)*h
theorem uCJ2 (z:Site74) (pay:∀ (d:Line53),ub6 .f 64 d -> 0≤d.total 64 z.db (2*z.dt+z.du) z.back z.dt z.x14 ((z.x18-z.x19)/2) z.x10 (z.x17+z.x15-z.x19) (z.x15-2*z.x19) (z.x4+z.x5) z.x5 z.x6 (z.x8-z.x27) z.joint z.cr z.xr z.sr) (ha:z.x20=z.x8-z.x27):F575 z:=by
 have h:=pay ⟨100000000,67990244,-100000000,22356895,27646912,-50000000,-9952924,15572710,8452131,98709984,0,100000000,-19246287,0,1286210,3799,473475⟩ ⟨by decide,by decide,by decide,uBDZ⟩
 change 30617756508416+((-16904262)*z.cr+(164627252*z.db+((-164596796)*z.dt+(100007614*z.du+((-197419968)*z.joint+((-946950)*z.sr+((-22356895)*z.x10+((-19905848)*z.x14+(44706176*z.x15+((-55293824)*z.x17+(29199211*z.x18+((-173905387)*z.x19+((-31145420)*z.x20+((-200000000)*z.x4+((-135980488)*z.x5+(200000000*z.x6+((-7598)*z.xr)))))))))))))))))<=0
 rw[ha]
 norm_num [Line53.total,Line53.offset] at h
 linear_combination (2:ℚ)*h
theorem uCJ3 (z:Site74) (pay:∀ (d:Line53),ub6 .f 64 d -> 0≤d.total 64 z.db (2*z.dt+z.du) z.back z.dt z.x14 ((z.x18-z.x19)/2) z.x10 (z.x17+z.x15-z.x19) (z.x15-2*z.x19) (z.x4+z.x5) z.x5 z.x6 (z.x8-z.x27) z.joint z.cr z.xr z.sr):F576 z:=by
 have h:=pay ⟨100000000,67990244,-100000000,22356895,27646912,-50000000,-9952924,15572710,8452131,98709984,0,100000000,-19246287,0,1286210,3799,473475⟩ ⟨by decide,by decide,by decide,uBDZ⟩
 change 30617756508416+((-16904262)*z.cr+(164627252*z.db+((-164596796)*z.dt+(100007614*z.du+((-197419968)*z.joint+((-946950)*z.sr+((-22356895)*z.x10+((-19905848)*z.x14+(44706176*z.x15+((-55293824)*z.x17+(29199211*z.x18+((-173905387)*z.x19+(31145420*z.x27+((-200000000)*z.x4+((-135980488)*z.x5+(200000000*z.x6+((-31145420)*z.x8+((-7598)*z.xr))))))))))))))))))<=0
 norm_num [Line53.total,Line53.offset] at h
 linear_combination (2:ℚ)*h
theorem uCJ4 (z:Site74) (pay:∀ (d:Line53),ub6 .f 2048 d -> 0≤d.total 2048 z.db (2*z.dt+z.du) z.back z.dt z.x14 ((z.x18-z.x19)/2) z.x10 (z.x17+z.x15-z.x19) (z.x15-2*z.x19) (z.x4+z.x5) z.x5 z.x6 (z.x8-z.x27) z.joint z.cr z.xr z.sr) (ha:z.x20=z.x8-z.x27):F577 z:=by
 have h:=pay ⟨100000000,51972,-100000000,23998673,28210141,-52156841,-10988656,25986,7547637,-40540133,0,100000000,-18210116,0,1371322,96748,458195⟩ ⟨by decide,by decide,by decide,uBDM⟩
 change 30622748483584+((-15095274)*z.cr+(174392286*z.db+((-156721774)*z.dt+(104417628*z.du+(81080266*z.joint+((-916390)*z.sr+((-23998673)*z.x10+((-21977312)*z.x14+(47893400*z.x15+((-56420282)*z.x17+(29198772*z.x18+((-181405854)*z.x19+((-51972)*z.x20+((-200000000)*z.x4+((-103944)*z.x5+(200000000*z.x6+((-193496)*z.xr)))))))))))))))))<=0
 rw[ha]
 norm_num [Line53.total,Line53.offset] at h
 linear_combination (2:ℚ)*h
theorem uCJ5 (z:Site74) (pay:∀ (d:Line53),ub6 .f 2048 d -> 0≤d.total 2048 z.db (2*z.dt+z.du) z.back z.dt z.x14 ((z.x18-z.x19)/2) z.x10 (z.x17+z.x15-z.x19) (z.x15-2*z.x19) (z.x4+z.x5) z.x5 z.x6 (z.x8-z.x27) z.joint z.cr z.xr z.sr):F578 z:=by
 have h:=pay ⟨100000000,51972,-100000000,23998673,28210141,-52156841,-10988656,25986,7547637,-40540133,0,100000000,-18210116,0,1371322,96748,458195⟩ ⟨by decide,by decide,by decide,uBDM⟩
 change 30622748483584+((-15095274)*z.cr+(174392286*z.db+((-156721774)*z.dt+(104417628*z.du+(81080266*z.joint+((-916390)*z.sr+((-23998673)*z.x10+((-21977312)*z.x14+(47893400*z.x15+((-56420282)*z.x17+(29198772*z.x18+((-181405854)*z.x19+(51972*z.x27+((-200000000)*z.x4+((-103944)*z.x5+(200000000*z.x6+((-51972)*z.x8+((-193496)*z.xr))))))))))))))))))<=0
 norm_num [Line53.total,Line53.offset] at h
 linear_combination (2:ℚ)*h
theorem uCJ6 (z:Site74) (pay:∀ (d:Line53),ub6 .f 64 d -> 0≤d.total 64 z.db (2*z.dt+z.du) z.back z.dt z.x14 ((z.x18-z.x19)/2) z.x10 (z.x17+z.x15-z.x19) (z.x15-2*z.x19) (z.x4+z.x5) z.x5 z.x6 (z.x8-z.x27) z.joint z.cr z.xr z.sr):F579 z:=by
 have h:=pay ⟨55578122,92946,-100000000,21684721,30515944,-50399703,-12293752,4460395,6814927,100000000,428365,-8329804,-16943310,0,1350662,47596,472875⟩ ⟨by decide,by decide,by decide,uDFo⟩
 change 30657454408448+((-856730)*z.back+((-13629854)*z.cr+(172358276*z.db+(278566260*z.dt+(104401330*z.du+((-200000000)*z.joint+((-945750)*z.sr+((-21684721)*z.x10+((-24587504)*z.x14+(39767518*z.x15+((-61031888)*z.x17+(29237062*z.x18+((-169803986)*z.x19+(8920790*z.x27+((-111156244)*z.x4+((-185892)*z.x5+(200000000*z.x6+((-8920790)*z.x8+((-95192)*z.xr)))))))))))))))))))<=0
 norm_num [Line53.total,Line53.offset] at h
 linear_combination (2:ℚ)*h
theorem uCJ7 (z:Site74) (pay:∀ (d:Line53) (C:ℤ),udV .psi 256 d C -> 0≤d.total 256 z.db (2*z.dt+z.du) z.back z.dt z.x14 ((z.x18-z.x19)/2) z.x10 (z.x17+z.x15-z.x19) (z.x15-2*z.x19) (z.x4+z.x5) z.x5 z.x6 (z.x8-z.x27) z.joint z.cr z.xr z.sr+C*z.mix):F580 z:=by
 have h:=pay ⟨65136461,63772822,-61216000,12780727,37219347,-49999925,-9718126,0,100000000,100000000,909092,100000000,-19966694,0,1899237,0,995118⟩ (569171) ⟨by decide,by decide,by decide,uDDz⟩
 change 31127762225664+((-1818184)*z.back+((-200000000)*z.cr+(144997854*z.db+((-144997262)*z.dt+(100000148*z.du+((-200000000)*z.joint+((-1138342)*z.mix+((-1990236)*z.sr+((-12780727)*z.x10+((-19436252)*z.x14+(25561156*z.x15+((-74438694)*z.x17+(29684820*z.x18+((-155245826)*z.x19+((-130272922)*z.x4+((-127545644)*z.x5+(122432000*z.x6)))))))))))))))))<=0
 norm_num [Line53.total,Line53.offset] at h
 linear_combination (2:ℚ)*h
theorem uCJ8 (z:Site74) (pay:∀ (d:Line53) (C:ℤ),udV .skip 32 d C -> 0≤d.total 32 z.db (2*z.dt+z.du) z.back z.dt z.x14 ((z.x18-z.x19)/2) z.x10 (z.x17+z.x15-z.x19) (z.x15-2*z.x19) (z.x4+z.x5) z.x5 z.x6 (z.x8-z.x27) z.joint z.cr z.xr z.sr+C*z.mix):F581 z:=by
 have h:=pay ⟨100000000,53335470,-100000000,23775440,29560029,27930864,-20035204,-4762413,3107444,-44866429,0,100000000,-9661785,142756,205327,1284661,673179⟩ (0) ⟨by decide,by decide,by decide,uBDR⟩
 change 31139563078592+((-6214888)*z.cr+(194292226*z.db+((-186658126)*z.dt+(97146112*z.du+(89732858*z.joint+((-1346358)*z.sr+((-23775440)*z.x10+((-40070408)*z.x14+((-114981786)*z.x15+((-59120058)*z.x17+(29554233*z.x18+(141289281*z.x19+((-9524826)*z.x27+((-200000000)*z.x4+((-106670940)*z.x5+(200000000*z.x6+(9524826*z.x8+((-2569322)*z.xr))))))))))))))))))<=0
 norm_num [Line53.total,Line53.offset] at h
 linear_combination (2:ℚ)*h
theorem uCJ9 (z:Site74) (pay:∀ (d:Line53) (C:ℤ),udV .skip 32 d C -> 0≤d.total 32 z.db (2*z.dt+z.du) z.back z.dt z.x14 ((z.x18-z.x19)/2) z.x10 (z.x17+z.x15-z.x19) (z.x15-2*z.x19) (z.x4+z.x5) z.x5 z.x6 (z.x8-z.x27) z.joint z.cr z.xr z.sr+C*z.mix) (ha:z.x20=z.x8-z.x27) (hz:2*z.dt+z.du=0):F582 z:=by
 have h:=pay ⟨100000000,53335470,-100000000,23775440,29560029,27930864,-20035204,-4762413,3107444,-44866429,0,100000000,-9661785,142756,205327,1284661,673179⟩ (0) ⟨by decide,by decide,by decide,uBDR⟩
 change 31139563078592+((-6214888)*z.cr+(194292226*z.db+((-167608474)*z.dt+(106670938*z.du+(89732858*z.joint+((-1346358)*z.sr+((-23775440)*z.x10+((-40070408)*z.x14+((-114981786)*z.x15+((-59120058)*z.x17+(29554233*z.x18+(141289281*z.x19+(9524826*z.x20+((-200000000)*z.x4+((-106670940)*z.x5+(200000000*z.x6+((-2569322)*z.xr)))))))))))))))))<=0
 rw[ha]
 rw[hz] at h
 norm_num [Line53.total,Line53.offset] at h
 linear_combination (2:ℚ)*h + (106670938:ℚ)*hz
theorem uCKA (z:Site74) (pay:∀ (d:Line53) (C:ℤ),udV .skip 64 d C -> 0≤d.total 64 z.db (2*z.dt+z.du) z.back z.dt z.x14 ((z.x18-z.x19)/2) z.x10 (z.x17+z.x15-z.x19) (z.x15-2*z.x19) (z.x4+z.x5) z.x5 z.x6 (z.x8-z.x27) z.joint z.cr z.xr z.sr+C*z.mix):F583 z:=by
 have h:=pay ⟨65139364,63775727,-61212909,13077904,36938096,-50000000,-16088039,0,5399506,66301602,909591,60427028,-13928056,100,0,1513831,1043618⟩ (0) ⟨by decide,by decide,by decide,uCgT⟩
 change 31474156830720+((-1819182)*z.back+((-10799012)*z.cr+(158363886*z.db+(56002*z.dt+(100032000*z.du+((-132603204)*z.joint+((-2087236)*z.sr+((-13077904)*z.x10+((-32176078)*z.x14+(26123808*z.x15+((-73876192)*z.x17+(30015995*z.x18+((-156139803)*z.x19+((-130278728)*z.x4+((-127551454)*z.x5+(122425818*z.x6+((-3027662)*z.xr)))))))))))))))))<=0
 norm_num [Line53.total,Line53.offset] at h
 linear_combination (2:ℚ)*h
theorem uCKB (z:Site74) (pay:∀ (d:Line53) (C E:ℤ),uiA .aux 128 d C E -> 0≤d.total 128 z.db (2*z.dt+z.du) z.back z.dt z.x14 ((z.x18-z.x19)/2) z.x10 (z.x17+z.x15-z.x19) (z.x15-2*z.x19) (z.x4+z.x5) z.x5 z.x6 (z.x8-z.x27) z.joint z.cr z.xr z.sr+C*z.mix+E*z.x23):F584 z:=by
 have h:=pay ⟨100000000,66813183,-100000000,28959362,23111084,-30630103,-11476904,0,876820,0,0,100000000,-18660330,134299,1704928,0,1327770⟩ (0) (6968741) ⟨by decide,by decide,by decide,uDC6⟩
 change 31601616740352+((-1753640)*z.cr+(185013424*z.db+((-168449856)*z.dt+(104140892*z.du+((-2655540)*z.sr+((-28959362)*z.x10+((-22953808)*z.x14+(15038038*z.x15+((-46222168)*z.x17+(30002935*z.x18+((-106301179)*z.x19+((-13937482)*z.x23+((-200000000)*z.x4+((-133626366)*z.x5+(200000000*z.x6)))))))))))))))<=0
 norm_num [Line53.total,Line53.offset] at h
 linear_combination (2:ℚ)*h
theorem uCKC (z:Site74) (pay:∀ (d:Line53) (C:ℤ),udV .psi 16 d C -> 0≤d.total 16 z.db (2*z.dt+z.du) z.back z.dt z.x14 ((z.x18-z.x19)/2) z.x10 (z.x17+z.x15-z.x19) (z.x15-2*z.x19) (z.x4+z.x5) z.x5 z.x6 (z.x8-z.x27) z.joint z.cr z.xr z.sr+C*z.mix):F585 z:=by
 have h:=pay ⟨100000000,40859986,-100000000,24954745,31661005,-56201932,-15905241,0,496686,0,0,100000000,-14316940,0,1166954,0,479856⟩ (935820) ⟨by decide,by decide,by decide,uDEg⟩
 change 31690291006784+((-993372)*z.cr+(194951472*z.db+((-142025472)*z.dt+(113231500*z.du+((-1871640)*z.mix+((-959712)*z.sr+((-24954745)*z.x10+((-31810482)*z.x14+(49081854*z.x15+((-63322010)*z.x17+(30222181*z.x18+((-191707899)*z.x19+((-200000000)*z.x4+((-81719972)*z.x5+(200000000*z.x6)))))))))))))))<=0
 norm_num [Line53.total,Line53.offset] at h
 linear_combination (2:ℚ)*h
theorem uAfq (z:Site74) (pay:∀ (d:Line53),ub6 .f 128 d -> 0≤d.total 128 z.db (2*z.dt+z.du) z.back z.dt z.x14 ((z.x18-z.x19)/2) z.x10 (z.x17+z.x15-z.x19) (z.x15-2*z.x19) (z.x4+z.x5) z.x5 z.x6 (z.x8-z.x27) z.joint z.cr z.xr z.sr):F586 z:=by
 have h:=pay ⟨100000000,100000000,-100000000,6518002,93467957,-99929795,6489920,0,29046041,99943836,3944592,5779356,-68405384,0,4998829,0,1641751⟩ ⟨by decide,by decide,by decide,uDDX⟩
 change 32462174639744+((-3944592)*z.back+((-29046041)*z.cr+(100014041*z.db+(288371083*z.dt+(99985959*z.du+((-99943836)*z.joint+((-1641751)*z.sr+((-3259001)*z.x10+(6489920*z.x14+(6461838*z.x15+((-93467957)*z.x17+(30957732*z.x18+((-137349365)*z.x19+((-100000000)*z.x4+((-100000000)*z.x5+(100000000*z.x6))))))))))))))))<=0
 norm_num [Line53.total,Line53.offset] at h
 linear_combination (1:ℚ)*h
theorem uAfr (z:Site74) (pay:∀ (d:Line53),ub6 .f 32 d -> 0≤d.total 32 z.db (2*z.dt+z.du) z.back z.dt z.x14 ((z.x18-z.x19)/2) z.x10 (z.x17+z.x15-z.x19) (z.x15-2*z.x19) (z.x4+z.x5) z.x5 z.x6 (z.x8-z.x27) z.joint z.cr z.xr z.sr):F587 z:=by
 have h:=pay ⟨71046173,35513756,-62895223,13098325,36930819,-49970856,-4745431,0,10356297,100000000,1539966,2904717,-26311235,0,2262685,0,604494⟩ ⟨by decide,by decide,by decide,uDFE⟩
 change 32565419419456+((-3079932)*z.back+((-20712594)*z.cr+(135745800*z.db+(252868484*z.dt+(100058288*z.du+((-200000000)*z.joint+((-1208988)*z.sr+((-13098325)*z.x10+((-9490862)*z.x14+(26080074*z.x15+((-73861638)*z.x17+(31056666*z.x18+((-157078452)*z.x19+((-142092346)*z.x4+((-71027512)*z.x5+(125790446*z.x6))))))))))))))))<=0
 norm_num [Line53.total,Line53.offset] at h
 linear_combination (2:ℚ)*h
theorem uCKD (z:Site74) (pay:∀ (d:Line53) (C:ℤ),udV .skip 32 d C -> 0≤d.total 32 z.db (2*z.dt+z.du) z.back z.dt z.x14 ((z.x18-z.x19)/2) z.x10 (z.x17+z.x15-z.x19) (z.x15-2*z.x19) (z.x4+z.x5) z.x5 z.x6 (z.x8-z.x27) z.joint z.cr z.xr z.sr+C*z.mix) (ha:z.x20=z.x8-z.x27):F588 z:=by
 have h:=pay ⟨100000000,72391,-100000000,51876138,60228899,-3373106,-42984095,3850827,6428227,-31002930,0,100000000,-19426828,60735,320519,1925413,1446670⟩ (0) ⟨by decide,by decide,by decide,uBDI⟩
 change 32721308254432+((-6428227)*z.cr+(206965270*z.db+(41454878*z.dt+(112105037*z.du+(31002930*z.joint+((-1446670)*z.sr+((-25938069)*z.x10+((-42984095)*z.x14+((-56855793)*z.x15+((-60228899)*z.x17+(31175094*z.x18+(22307593*z.x19+((-3850827)*z.x20+((-100000000)*z.x4+((-72391)*z.x5+(100000000*z.x6+((-1925413)*z.xr)))))))))))))))))<=0
 rw[ha]
 norm_num [Line53.total,Line53.offset] at h
 linear_combination (1:ℚ)*h
theorem uAws (z:Site74) (pay:∀ (d:Line53) (C:ℤ),udV .skip 32 d C -> 0≤d.total 32 z.db (2*z.dt+z.du) z.back z.dt z.x14 ((z.x18-z.x19)/2) z.x10 (z.x17+z.x15-z.x19) (z.x15-2*z.x19) (z.x4+z.x5) z.x5 z.x6 (z.x8-z.x27) z.joint z.cr z.xr z.sr+C*z.mix):F589 z:=by
 have h:=pay ⟨100000000,72391,-100000000,51876138,60228899,-3373106,-42984095,3850827,6428227,-31002930,0,100000000,-19426828,60735,320519,1925413,1446670⟩ (0) ⟨by decide,by decide,by decide,uBDI⟩
 change 32721308254432+((-6428227)*z.cr+(206965270*z.db+(41454878*z.dt+(112105037*z.du+(31002930*z.joint+((-1446670)*z.sr+((-25938069)*z.x10+((-42984095)*z.x14+((-56855793)*z.x15+((-60228899)*z.x17+(31175094*z.x18+(22307593*z.x19+(3850827*z.x27+((-100000000)*z.x4+((-72391)*z.x5+(100000000*z.x6+((-3850827)*z.x8+((-1925413)*z.xr))))))))))))))))))<=0
 norm_num [Line53.total,Line53.offset] at h
 linear_combination (1:ℚ)*h
theorem uAwt (z:Site74) (pay:∀ (d:Line53),ub6 .even 128 d -> 0≤d.total 128 z.db (2*z.dt+z.du) z.back z.dt z.x14 ((z.x18-z.x19)/2) z.x10 (z.x17+z.x15-z.x19) (z.x15-2*z.x19) (z.x4+z.x5) z.x5 z.x6 (z.x8-z.x27) z.joint z.cr z.xr z.sr):F590 z:=by
 have h:=pay ⟨59791581,55231475,-64445593,22346732,29966911,-52296241,-31522997,1083253,10741052,100000000,1067278,-549563,17402,0,0,0,0⟩ ⟨by decide,by decide,by decide,⟨by decide,by decide,uDDN⟩⟩
 change 33036010782720+((-2134556)*z.back+((-21482104)*z.cr+(212366744*z.db+(208340652*z.dt+(104627286*z.du+((-200000000)*z.joint+((-22346732)*z.x10+((-63045994)*z.x14+(44658660*z.x15+((-59933822)*z.x17+(31505595*z.x18+((-180756737)*z.x19+(2166506*z.x27+((-119583162)*z.x4+((-110462950)*z.x5+(128891186*z.x6+((-2166506)*z.x8)))))))))))))))))<=0
 norm_num [Line53.total,Line53.offset] at h
 linear_combination (2:ℚ)*h
theorem uCKE (z:Site74) (pay:∀ (d:Line53),ub6 .f 32 d -> 0≤d.total 32 z.db (2*z.dt+z.du) z.back z.dt z.x14 ((z.x18-z.x19)/2) z.x10 (z.x17+z.x15-z.x19) (z.x15-2*z.x19) (z.x4+z.x5) z.x5 z.x6 (z.x8-z.x27) z.joint z.cr z.xr z.sr):F591 z:=by
 have h:=pay ⟨100000000,61262782,-67349680,18889363,38189967,-6960213,-19847855,-9023230,1487591,0,0,100000000,-11718683,0,1388380,961524,133060⟩ ⟨by decide,by decide,by decide,uBDO⟩
 change 33100003006208+((-2975182)*z.cr+(191633096*z.db+((-171091376)*z.dt+(96112200*z.du+((-266120)*z.sr+((-18889363)*z.x10+((-39695710)*z.x14+((-62459508)*z.x15+((-76379934)*z.x17+(31566538*z.x18+(16972544*z.x19+((-18046460)*z.x27+((-200000000)*z.x4+((-122525564)*z.x5+(134699360*z.x6+(18046460*z.x8+((-1923048)*z.xr)))))))))))))))))<=0
 norm_num [Line53.total,Line53.offset] at h
 linear_combination (2:ℚ)*h
theorem uCKF (z:Site74) (pay:∀ (d:Line53),ub6 .f 32 d -> 0≤d.total 32 z.db (2*z.dt+z.du) z.back z.dt z.x14 ((z.x18-z.x19)/2) z.x10 (z.x17+z.x15-z.x19) (z.x15-2*z.x19) (z.x4+z.x5) z.x5 z.x6 (z.x8-z.x27) z.joint z.cr z.xr z.sr) (ha:z.x20=z.x8-z.x27) (hz:2*z.dt+z.du=0):F592 z:=by
 have h:=pay ⟨100000000,61262782,-67349680,18889363,38189967,-6960213,-19847855,-9023230,1487591,0,0,100000000,-11718683,0,1388380,961524,133060⟩ ⟨by decide,by decide,by decide,uBDO⟩
 change 33100003006208+((-2975182)*z.cr+(191633096*z.db+((-134998456)*z.dt+(114158660*z.du+((-266120)*z.sr+((-18889363)*z.x10+((-39695710)*z.x14+((-62459508)*z.x15+((-76379934)*z.x17+(31566538*z.x18+(16972544*z.x19+(18046460*z.x20+((-200000000)*z.x4+((-122525564)*z.x5+(134699360*z.x6+((-1923048)*z.xr))))))))))))))))<=0
 rw[ha]
 rw[hz] at h
 norm_num [Line53.total,Line53.offset] at h
 linear_combination (2:ℚ)*h + (114158660:ℚ)*hz
theorem uCKG (z:Site74) (pay:∀ (d:Line53) (E:ℤ),0≤d.n -> 0≤d.p -> 0≤d.l -> RulesSp73 .a 128 d E -> 0≤d.total 128 z.db (2*z.dt+z.du) z.back z.dt z.x14 ((z.x18-z.x19)/2) z.x10 (z.x17+z.x15-z.x19) (z.x15-2*z.x19) (z.x4+z.x5) z.x5 z.x6 (z.x8-z.x27) z.joint z.cr z.xr z.sr+E*z.x23) (ha:z.x20=z.x8-z.x27):F593 z:=by
 have h:=pay ⟨100000000,100000000,-100000000,25271515,24760803,-50000000,-8088722,1952683,3208911,-100000000,0,100000000,-23498557,1952683,4827088,88436,293978⟩ (74508716) (by decide) (by decide) (by decide) uDDH
 change 33122898399232+((-6417822)*z.cr+(166785110*z.db+((-166526566)*z.dt+(100064636*z.du+(200000000*z.joint+((-587956)*z.sr+((-25271515)*z.x10+((-16177444)*z.x14+(50478394*z.x15+((-49521606)*z.x17+(29634596*z.x18+((-180112990)*z.x19+((-3905366)*z.x20+((-149017432)*z.x23+((-200000000)*z.x4+((-200000000)*z.x5+(200000000*z.x6+((-176872)*z.xr))))))))))))))))))<=0
 rw[ha]
 norm_num [Line53.total,Line53.offset] at h
 linear_combination (2:ℚ)*h
theorem uCKH (z:Site74) (pay:∀ (d:Line53),ub6 .even 32 d -> 0≤d.total 32 z.db (2*z.dt+z.du) z.back z.dt z.x14 ((z.x18-z.x19)/2) z.x10 (z.x17+z.x15-z.x19) (z.x15-2*z.x19) (z.x4+z.x5) z.x5 z.x6 (z.x8-z.x27) z.joint z.cr z.xr z.sr):F594 z:=by
 have h:=pay ⟨201320523,140648635,-145932044,65099940,44360373,-14895780,-63257000,10235403,17063686,2000,0,6000,6000,0,0,0,0⟩ ⟨by decide,by decide,by decide,⟨by decide,by decide,uBSj⟩⟩
 change 33161740288000+((-17063686)*z.cr+(237817253*z.db+(200011999*z.dt+(109460313*z.du+((-2000)*z.joint+((-32549970)*z.x10+((-63257000)*z.x14+((-29464593)*z.x15+((-44360373)*z.x17+(31625500*z.x18+((-17056687)*z.x19+(10235403*z.x27+((-201320523)*z.x4+((-140648635)*z.x5+(145932044*z.x6+((-10235403)*z.x8))))))))))))))))<=0
 norm_num [Line53.total,Line53.offset] at h
 linear_combination (1:ℚ)*h
theorem uAwu (z:Site74) (pay:∀ (d:Line53) (C:ℤ),udV .aux 32 d C -> 0≤d.total 32 z.db (2*z.dt+z.du) z.back z.dt z.x14 ((z.x18-z.x19)/2) z.x10 (z.x17+z.x15-z.x19) (z.x15-2*z.x19) (z.x4+z.x5) z.x5 z.x6 (z.x8-z.x27) z.joint z.cr z.xr z.sr+C*z.mix):F595 z:=by
 have h:=pay ⟨100000000,0,-100000000,9728234,90553559,-100000000,9446441,33560411,9528499,100000000,8960379,-56114112,-72835593,9451632,8020178,2681967,1752984⟩ (1391934) ⟨by decide,by decide,by decide,uDEZ⟩
 change 33234428369472+((-8960379)*z.back+((-9528499)*z.cr+(100563586*z.db+(412791810*z.dt+(100281793*z.du+((-100000000)*z.joint+((-1391934)*z.mix+((-1752984)*z.sr+((-4864117)*z.x10+(9446441*z.x14+(9446441*z.x15+((-90553559)*z.x17+(26968760*z.x18+((-136415201)*z.x19+(33560411*z.x27+((-100000000)*z.x4+(100000000*z.x6+((-33560411)*z.x8+((-2681967)*z.xr)))))))))))))))))))<=0
 norm_num [Line53.total,Line53.offset] at h
 linear_combination (1:ℚ)*h
theorem uCKI (z:Site74) (pay:∀ (d:Line53) (C:ℤ),udV .skip 16 d C -> 0≤d.total 16 z.db (2*z.dt+z.du) z.back z.dt z.x14 ((z.x18-z.x19)/2) z.x10 (z.x17+z.x15-z.x19) (z.x15-2*z.x19) (z.x4+z.x5) z.x5 z.x6 (z.x8-z.x27) z.joint z.cr z.xr z.sr+C*z.mix):F596 z:=by
 have h:=pay ⟨100000000,50743557,-100000000,28678930,31931054,-60521741,-22064627,-44037,3042120,-170,0,100000000,-10204130,0,44032,3474777,0⟩ (0) ⟨by decide,by decide,by decide,uBCw⟩
 change 33836245549056+((-6084240)*z.cr+(222707082*z.db+((-138003358)*z.dt+(121131894*z.du+(340*z.joint+((-28678930)*z.x10+((-44129254)*z.x14+(57181374*z.x15+((-63862108)*z.x17+(32268757*z.x18+((-210493613)*z.x19+((-88074)*z.x27+((-200000000)*z.x4+((-101487114)*z.x5+(200000000*z.x6+(88074*z.x8+((-6949554)*z.xr)))))))))))))))))<=0
 norm_num [Line53.total,Line53.offset] at h
 linear_combination (2:ℚ)*h
theorem uCKJ (z:Site74) (pay:∀ (d:Line53) (C:ℤ),udV .skip 16 d C -> 0≤d.total 16 z.db (2*z.dt+z.du) z.back z.dt z.x14 ((z.x18-z.x19)/2) z.x10 (z.x17+z.x15-z.x19) (z.x15-2*z.x19) (z.x4+z.x5) z.x5 z.x6 (z.x8-z.x27) z.joint z.cr z.xr z.sr+C*z.mix) (ha:z.x20=z.x8-z.x27) (hz:2*z.dt+z.du=0):F597 z:=by
 have h:=pay ⟨100000000,50743557,-100000000,28678930,31931054,-60521741,-22064627,-44037,3042120,-170,0,100000000,-10204130,0,44032,3474777,0⟩ (0) ⟨by decide,by decide,by decide,uBCw⟩
 change 33836245549056+((-6084240)*z.cr+(222707082*z.db+((-137827210)*z.dt+(121219968*z.du+(340*z.joint+((-28678930)*z.x10+((-44129254)*z.x14+(57181374*z.x15+((-63862108)*z.x17+(32268757*z.x18+((-210493613)*z.x19+(88074*z.x20+((-200000000)*z.x4+((-101487114)*z.x5+(200000000*z.x6+((-6949554)*z.xr))))))))))))))))<=0
 rw[ha]
 rw[hz] at h
 norm_num [Line53.total,Line53.offset] at h
 linear_combination (2:ℚ)*h + (121219968:ℚ)*hz
theorem uCKK (z:Site74) (pay:∀ (d:Line53) (C E:ℤ),uiA .psi 512 d C E -> 0≤d.total 512 z.db (2*z.dt+z.du) z.back z.dt z.x14 ((z.x18-z.x19)/2) z.x10 (z.x17+z.x15-z.x19) (z.x15-2*z.x19) (z.x4+z.x5) z.x5 z.x6 (z.x8-z.x27) z.joint z.cr z.xr z.sr+C*z.mix+E*z.x23) (ha:z.x20=z.x8-z.x27):F598 z:=by
 have h:=pay ⟨100000000,100000000,-100000000,27158631,22933396,-50000000,-11723413,477490,100000000,-100000000,0,100000000,-20672424,7638224,4866922,35370,0⟩ (321145) (73429136) ⟨by decide,by decide,by decide,uDD9⟩
 change 33974480906240+((-200000000)*z.cr+(177948142*z.db+((-177211926)*z.dt+(100184054*z.du+(200000000*z.joint+((-642290)*z.mix+((-27158631)*z.x10+((-23446826)*z.x14+(54133208*z.x15+((-45866792)*z.x17+(24757613*z.x18+((-178890821)*z.x19+((-954980)*z.x20+((-146858272)*z.x23+((-200000000)*z.x4+((-200000000)*z.x5+(200000000*z.x6+((-70740)*z.xr))))))))))))))))))<=0
 rw[ha]
 norm_num [Line53.total,Line53.offset] at h
 linear_combination (2:ℚ)*h
theorem uCKL (z:Site74) (pay:∀ (d:Line53) (E:ℤ),0≤d.n -> 0≤d.p -> 0≤d.l -> RulesSp73 .f 128 d E -> 0≤d.total 128 z.db (2*z.dt+z.du) z.back z.dt z.x14 ((z.x18-z.x19)/2) z.x10 (z.x17+z.x15-z.x19) (z.x15-2*z.x19) (z.x4+z.x5) z.x5 z.x6 (z.x8-z.x27) z.joint z.cr z.xr z.sr+E*z.x23):F599 z:=by
 have h:=pay ⟨100000000,71570432,-100000000,25103369,25308121,-50401808,-9000599,0,4817174,-100000000,0,100000000,-24316458,0,6004310,0,19656⟩ (100000000) (by decide) (by decide) (by decide) uDDh
 change 34937003464192+((-9634348)*z.cr+(169030916*z.db+((-165738996)*z.dt+(100822980*z.du+(200000000*z.joint+((-39312)*z.sr+((-25103369)*z.x10+((-18001198)*z.x14+(50187374*z.x15+((-50616242)*z.x17+(33317057*z.x18+((-184308047)*z.x19+((-200000000)*z.x23+((-200000000)*z.x4+((-143140864)*z.x5+(200000000*z.x6))))))))))))))))<=0
 norm_num [Line53.total,Line53.offset] at h
 linear_combination (2:ℚ)*h
theorem uCKM (z:Site74) (pay:∀ (d:Line53),ub6 .even 32 d -> 0≤d.total 32 z.db (2*z.dt+z.du) z.back z.dt z.x14 ((z.x18-z.x19)/2) z.x10 (z.x17+z.x15-z.x19) (z.x15-2*z.x19) (z.x4+z.x5) z.x5 z.x6 (z.x8-z.x27) z.joint z.cr z.xr z.sr):F600 z:=by
 have h:=pay ⟨100000000,62874263,-88616083,36421098,22937475,-24831436,-33439586,-1927218,7520857,0,0,100000000,517,0,0,0,0⟩ ⟨by decide,by decide,by decide,⟨by decide,by decide,uBDU⟩⟩
 change 35063405215744+((-15041714)*z.cr+(258438514*z.db+((-191278802)*z.dt+(114862710*z.du+((-36421098)*z.x10+((-66879172)*z.x14+(3787922*z.x15+((-45874950)*z.x17+(33439069*z.x18+((-86889863)*z.x19+((-3854436)*z.x27+((-200000000)*z.x4+((-125748526)*z.x5+(177232166*z.x6+(3854436*z.x8)))))))))))))))<=0
 norm_num [Line53.total,Line53.offset] at h
 linear_combination (2:ℚ)*h
theorem uCKN (z:Site74) (pay:∀ (d:Line53),ub6 .even 32 d -> 0≤d.total 32 z.db (2*z.dt+z.du) z.back z.dt z.x14 ((z.x18-z.x19)/2) z.x10 (z.x17+z.x15-z.x19) (z.x15-2*z.x19) (z.x4+z.x5) z.x5 z.x6 (z.x8-z.x27) z.joint z.cr z.xr z.sr) (ha:z.x20=z.x8-z.x27) (hz:2*z.dt+z.du=0):F601 z:=by
 have h:=pay ⟨100000000,62874263,-88616083,36421098,22937475,-24831436,-33439586,-1927218,7520857,0,0,100000000,517,0,0,0,0⟩ ⟨by decide,by decide,by decide,⟨by decide,by decide,uBDU⟩⟩
 change 35063405215744+((-15041714)*z.cr+(258438514*z.db+((-183569930)*z.dt+(118717146*z.du+((-36421098)*z.x10+((-66879172)*z.x14+(3787922*z.x15+((-45874950)*z.x17+(33439069*z.x18+((-86889863)*z.x19+(3854436*z.x20+((-200000000)*z.x4+((-125748526)*z.x5+(177232166*z.x6))))))))))))))<=0
 rw[ha]
 rw[hz] at h
 norm_num [Line53.total,Line53.offset] at h
 linear_combination (2:ℚ)*h + (118717146:ℚ)*hz
theorem uCKO (z:Site74) (pay:∀ (d:Line53) (C E:ℤ),uiA .psi 64 d C E -> 0≤d.total 64 z.db (2*z.dt+z.du) z.back z.dt z.x14 ((z.x18-z.x19)/2) z.x10 (z.x17+z.x15-z.x19) (z.x15-2*z.x19) (z.x4+z.x5) z.x5 z.x6 (z.x8-z.x27) z.joint z.cr z.xr z.sr+C*z.mix+E*z.x23):F602 z:=by
 have h:=pay ⟨100000000,82816890,-100000000,31240776,21442046,-52284240,-20438124,0,8500704,100000000,0,100000000,-13071817,360982,4164764,0,0⟩ (0) (71362555) ⟨by decide,by decide,by decide,uDFd⟩
 change 35138252983808+((-17001408)*z.cr+(208723444*z.db+((-187260868)*z.dt+(105365644*z.du+((-200000000)*z.joint+((-31240776)*z.x10+((-40876248)*z.x14+(61684388*z.x15+((-42884092)*z.x17+(33148959*z.x18+((-199401827)*z.x19+((-142725110)*z.x23+((-200000000)*z.x4+((-165633780)*z.x5+(200000000*z.x6)))))))))))))))<=0
 norm_num [Line53.total,Line53.offset] at h
 linear_combination (2:ℚ)*h
theorem uAwv (z:Site74) (pay:∀ (d:Line53),ub6 .even 1024 d -> 0≤d.total 1024 z.db (2*z.dt+z.du) z.back z.dt z.x14 ((z.x18-z.x19)/2) z.x10 (z.x17+z.x15-z.x19) (z.x15-2*z.x19) (z.x4+z.x5) z.x5 z.x6 (z.x8-z.x27) z.joint z.cr z.xr z.sr):F603 z:=by
 have h:=pay ⟨139334795,64661070,-100789928,33977441,25252598,-22847613,-33781746,-2704093,8341254,50,0,5000000000,50,0,0,0,0⟩ ⟨by decide,by decide,by decide,⟨by decide,by decide,(uBCE (P:=1024) (by decide))⟩⟩
 change 35422675664896+((-16682508)*z.cr+(253978452*z.db+((-19790954512)*z.dt+(113051892*z.du+((-100)*z.joint+((-33977441)*z.x10+((-67563492)*z.x14+((-4809970)*z.x15+((-50505196)*z.x17+(33781696*z.x18+((-74666952)*z.x19+((-5408186)*z.x27+((-278669590)*z.x4+((-129322140)*z.x5+(201579856*z.x6+(5408186*z.x8))))))))))))))))<=0
 norm_num [Line53.total,Line53.offset] at h
 linear_combination (2:ℚ)*h
theorem uAww (z:Site74) (pay:∀ (d:Line53),ub6 .even 2048 d -> 0≤d.total 2048 z.db (2*z.dt+z.du) z.back z.dt z.x14 ((z.x18-z.x19)/2) z.x10 (z.x17+z.x15-z.x19) (z.x15-2*z.x19) (z.x4+z.x5) z.x5 z.x6 (z.x8-z.x27) z.joint z.cr z.xr z.sr):F603 z:=by
 have h:=pay ⟨139334795,64661070,-100789928,33977441,25252598,-22847613,-33781746,-2704093,8341254,50,0,5000000000,50,0,0,0,0⟩ ⟨by decide,by decide,by decide,⟨by decide,by decide,(uBCE (P:=2048) (by decide))⟩⟩
 change 35422675664896+((-16682508)*z.cr+(253978452*z.db+((-19790954512)*z.dt+(113051892*z.du+((-100)*z.joint+((-33977441)*z.x10+((-67563492)*z.x14+((-4809970)*z.x15+((-50505196)*z.x17+(33781696*z.x18+((-74666952)*z.x19+((-5408186)*z.x27+((-278669590)*z.x4+((-129322140)*z.x5+(201579856*z.x6+(5408186*z.x8))))))))))))))))<=0
 norm_num [Line53.total,Line53.offset] at h
 linear_combination (2:ℚ)*h
theorem uAwx (z:Site74) (pay:∀ (d:Line53) (C:ℤ),udV .aux 128 d C -> 0≤d.total 128 z.db (2*z.dt+z.du) z.back z.dt z.x14 ((z.x18-z.x19)/2) z.x10 (z.x17+z.x15-z.x19) (z.x15-2*z.x19) (z.x4+z.x5) z.x5 z.x6 (z.x8-z.x27) z.joint z.cr z.xr z.sr+C*z.mix):F604 z:=by
 have h:=pay ⟨70752826,60575198,-74220734,21888211,38230070,-60118032,-1922550,0,100000000,100000000,1462541,3338219,-34219065,6107794,2496353,2508664,160212⟩ (1017841) ⟨by decide,by decide,by decide,uDCz⟩
 change 37897869156608+((-2925082)*z.back+((-200000000)*z.cr+(167858084*z.db+(299735288*z.dt+(120236562*z.du+((-200000000)*z.joint+((-2035682)*z.mix+((-320424)*z.sr+((-21888211)*z.x10+((-3845100)*z.x14+(43775924*z.x15+((-76460140)*z.x17+(30033821*z.x18+((-194045809)*z.x19+((-141505652)*z.x4+((-121150396)*z.x5+(148441468*z.x6+((-5017328)*z.xr))))))))))))))))))<=0
 norm_num [Line53.total,Line53.offset] at h
 linear_combination (2:ℚ)*h
theorem uCKP (z:Site74) (pay:∀ (d:Line53) (C:ℤ),udV .psi 16 d C -> 0≤d.total 16 z.db (2*z.dt+z.du) z.back z.dt z.x14 ((z.x18-z.x19)/2) z.x10 (z.x17+z.x15-z.x19) (z.x15-2*z.x19) (z.x4+z.x5) z.x5 z.x6 (z.x8-z.x27) z.joint z.cr z.xr z.sr+C*z.mix) (ha:z.x20=z.x8-z.x27) (hz:2*z.dt+z.du=0):F605 z:=by
 have h:=pay ⟨100000000,60234740,-100000000,28810005,34562045,20118256,-23807074,-6853866,4921883,-16980946,0,100000000,-12661929,0,1577479,121172,468855⟩ (553928) ⟨by decide,by decide,by decide,uDC3⟩
 change 38240571769056+((-9843766)*z.cr+(231978258*z.db+((-125001858)*z.dt+(126744100*z.du+(33961892*z.joint+((-1107856)*z.mix+((-937710)*z.sr+((-28810005)*z.x10+((-47614148)*z.x14+((-109360602)*z.x15+((-69124090)*z.x17+(36469003*z.x18+(113128111*z.x19+(13707732*z.x20+((-200000000)*z.x4+((-120469480)*z.x5+(200000000*z.x6+((-242344)*z.xr))))))))))))))))))<=0
 rw[ha]
 rw[hz] at h
 norm_num [Line53.total,Line53.offset] at h
 linear_combination (2:ℚ)*h + (126744100:ℚ)*hz
theorem uCKQ (z:Site74) (pay:∀ (d:Line53) (C E:ℤ),ule .z .psi 64 d C E -> 0≤d.total 64 z.db (2*z.dt+z.du) (z.back+z.boost) z.dt z.x14 ((z.x18-z.x19)/2) z.x10 (z.x17+z.x15-z.x19) (z.x15-2*z.x19) (z.x4+z.x5) z.x5 z.x6 (z.x8-z.x27) z.joint z.cr z.xr z.sr+C*z.mix+E*z.JB):F606 z:=by
 have h:=pay ⟨100000000,100000000,-100000000,17392368,100000000,-78354044,7185539,0,19237113,100000000,4733856,100000000,-80499311,14257940,10257514,2951973,435139⟩ (1754832) (0) ⟨by decide,by decide,by decide,uDCc⟩
 change 38438187375232+((-4733856)*z.back+((-4733856)*z.boost+((-19237113)*z.cr+(127599197*z.db+(141970275*z.dt+(117392368*z.du+((-100000000)*z.joint+((-1754832)*z.mix+((-435139)*z.sr+((-8696184)*z.x10+(7185539*z.x14+((-21645956)*z.x15+((-100000000)*z.x17+(29527916*z.x18+((-86236004)*z.x19+((-100000000)*z.x4+((-100000000)*z.x5+(100000000*z.x6+((-2951973)*z.xr)))))))))))))))))))<=0
 norm_num [Line53.total,Line53.offset] at h
 linear_combination (1:ℚ)*h
theorem uAwy (z:Site74) (pay:∀ (d:Line53),ub6 .f 128 d -> 0≤d.total 128 z.db (2*z.dt+z.du) z.back z.dt z.x14 ((z.x18-z.x19)/2) z.x10 (z.x17+z.x15-z.x19) (z.x15-2*z.x19) (z.x4+z.x5) z.x5 z.x6 (z.x8-z.x27) z.joint z.cr z.xr z.sr):F607 z:=by
 have h:=pay ⟨100000000,100000000,-49054287,19142363,42957196,-62088700,-5712806,0,12600125,49043428,967965,100000000,-30998432,0,2200637,311915,714101⟩ ⟨by decide,by decide,by decide,uDDW⟩
 change 38495086460160+((-1935930)*z.back+((-25200250)*z.cr+(173909456*z.db+((-77112984)*z.dt+(124199118*z.du+((-98086856)*z.joint+((-1428202)*z.sr+((-19142363)*z.x10+((-11425612)*z.x14+(38263008*z.x15+((-85914392)*z.x17+(36711238*z.x18+((-199151646)*z.x19+((-200000000)*z.x4+((-200000000)*z.x5+(98108574*z.x6+((-623830)*z.xr)))))))))))))))))<=0
 norm_num [Line53.total,Line53.offset] at h
 linear_combination (2:ℚ)*h
theorem uCKR (z:Site74) (pay:∀ (d:Line53),ub6 .a 128 d -> 0≤d.total 128 z.db (2*z.dt+z.du) z.back z.dt z.x14 ((z.x18-z.x19)/2) z.x10 (z.x17+z.x15-z.x19) (z.x15-2*z.x19) (z.x4+z.x5) z.x5 z.x6 (z.x8-z.x27) z.joint z.cr z.xr z.sr):F608 z:=by
 have h:=pay ⟨70445541,62240006,-76109653,21101026,40553861,-61654360,0,0,100000000,100000000,1497337,3755866,-37078777,8328436,2507060,2079115,1387809⟩ ⟨by decide,by decide,by decide,uDDC⟩
 change 38880557478912+((-2994674)*z.back+((-200000000)*z.cr+(165511826*z.db+(312703806*z.dt+(123309774*z.du+((-200000000)*z.joint+((-2775618)*z.sr+((-21101026)*z.x10+(42200998*z.x15+((-81107722)*z.x17+(28750341*z.x18+((-194260059)*z.x19+((-140891082)*z.x4+((-124480012)*z.x5+(152219306*z.x6+((-4158230)*z.xr))))))))))))))))<=0
 norm_num [Line53.total,Line53.offset] at h
 linear_combination (2:ℚ)*h
theorem uAwz (z:Site74) (pay:∀ (d:Line53) (C:ℤ),udV .aux 128 d C -> 0≤d.total 128 z.db (2*z.dt+z.du) z.back z.dt z.x14 ((z.x18-z.x19)/2) z.x10 (z.x17+z.x15-z.x19) (z.x15-2*z.x19) (z.x4+z.x5) z.x5 z.x6 (z.x8-z.x27) z.joint z.cr z.xr z.sr+C*z.mix):F609 z:=by
 have h:=pay ⟨100000000,100000000,-50661113,25358173,38378251,-63695879,-2971593,0,16219711,54048235,856917,100000000,-34709934,8672181,2198342,284965,443267⟩ (1425091) ⟨by decide,by decide,by decide,uDCv⟩
 change 39512507631104+((-1713834)*z.back+((-32439422)*z.cr+(184132380*z.db+((-74240988)*z.dt+(127472848*z.du+((-108096470)*z.joint+((-2850182)*z.mix+((-886534)*z.sr+((-25358173)*z.x10+((-5943186)*z.x14+(50635256*z.x15+((-76756502)*z.x17+(29009346*z.x18+((-207036360)*z.x19+((-200000000)*z.x4+((-200000000)*z.x5+(101322226*z.x6+((-569930)*z.xr))))))))))))))))))<=0
 norm_num [Line53.total,Line53.offset] at h
 linear_combination (2:ℚ)*h
theorem uCKS (z:Site74) (pay:∀ (d:Line53) (C:ℤ),udV .psi 16 d C -> 0≤d.total 16 z.db (2*z.dt+z.du) z.back z.dt z.x14 ((z.x18-z.x19)/2) z.x10 (z.x17+z.x15-z.x19) (z.x15-2*z.x19) (z.x4+z.x5) z.x5 z.x6 (z.x8-z.x27) z.joint z.cr z.xr z.sr+C*z.mix) (ha:z.x20=z.x8-z.x27):F610 z:=by
 have h:=pay ⟨100000000,47684265,-100000000,27080307,36251865,-54162041,-20259898,21504,5712636,69809949,0,100000000,-17699019,0,1505186,0,1294719⟩ (17203) ⟨by decide,by decide,by decide,uDDS⟩
 change 39802857518144+((-11425272)*z.cr+(221344754*z.db+((-114687378)*z.dt+(126664344*z.du+((-139619898)*z.joint+((-34406)*z.mix+((-2589438)*z.sr+((-27080307)*z.x10+((-40519796)*z.x14+(35820352*z.x15+((-72503730)*z.x17+(37958917*z.x18+((-182103351)*z.x19+((-43008)*z.x20+((-200000000)*z.x4+((-95368530)*z.x5+(200000000*z.x6)))))))))))))))))<=0
 rw[ha]
 norm_num [Line53.total,Line53.offset] at h
 linear_combination (2:ℚ)*h
theorem uAw0 (z:Site74) (pay:∀ (d:Line53),ub6 .a 32 d -> 0≤d.total 32 z.db (2*z.dt+z.du) z.back z.dt z.x14 ((z.x18-z.x19)/2) z.x10 (z.x17+z.x15-z.x19) (z.x15-2*z.x19) (z.x4+z.x5) z.x5 z.x6 (z.x8-z.x27) z.joint z.cr z.xr z.sr):F611 z:=by
 have h:=pay ⟨143378272,109703944,-269915584,74603930,64694292,-139298182,-26419073,0,13356907,0,0,5000000000,-49593833,7907488,4217432,4598336,1309219⟩ ⟨by decide,by decide,by decide,uDNV⟩
 change 39852789418752+((-13356907)*z.cr+(240321225*z.db+((-9683128337)*z.dt+(139298222*z.du+((-1309219)*z.sr+((-37301965)*z.x10+((-26419073)*z.x14+(74603890*z.x15+((-64694292)*z.x17+(34052709*z.x18+((-247954781)*z.x19+((-143378272)*z.x4+((-109703944)*z.x5+(269915584*z.x6+((-4598336)*z.xr)))))))))))))))<=0
 norm_num [Line53.total,Line53.offset] at h
 linear_combination (1:ℚ)*h
theorem uAw1 (z:Site74) (pay:∀ (d:Line53),ub6 .p 512 d -> 0≤d.total 512 z.db (2*z.dt+z.du) z.back z.dt z.x14 ((z.x18-z.x19)/2) z.x10 (z.x17+z.x15-z.x19) (z.x15-2*z.x19) (z.x4+z.x5) z.x5 z.x6 (z.x8-z.x27) z.joint z.cr z.xr z.sr):F612 z:=by
 have h:=pay ⟨150000450,87223937,-134840195,33166563,34254135,-67420097,-21748435,0,3262315,85906367,0,5000000000,-16583131,3742280,679639,1359277,1631133⟩ ⟨by decide,by decide,by decide,(uAaJ (P:=512) (by decide))⟩
 change 40194256100352+((-6524630)*z.cr+(244671392*z.db+((-19705305808)*z.dt+(134841396*z.du+((-171812734)*z.joint+((-3262266)*z.sr+((-33166563)*z.x10+((-43496870)*z.x14+(66331924*z.x15+((-68508270)*z.x17+(34589286*z.x18+((-235761404)*z.x19+((-300000900)*z.x4+((-174447874)*z.x5+(269680390*z.x6+((-2718554)*z.xr))))))))))))))))<=0
 norm_num [Line53.total,Line53.offset] at h
 linear_combination (2:ℚ)*h
theorem uCKT (z:Site74) (pay:∀ (d:Line53),ub6 .p 1024 d -> 0≤d.total 1024 z.db (2*z.dt+z.du) z.back z.dt z.x14 ((z.x18-z.x19)/2) z.x10 (z.x17+z.x15-z.x19) (z.x15-2*z.x19) (z.x4+z.x5) z.x5 z.x6 (z.x8-z.x27) z.joint z.cr z.xr z.sr):F613 z:=by
 have h:=pay ⟨150000450,87223937,-134840195,33166563,34254135,-67420097,-21748435,0,3262315,85906367,0,5000000000,-16583131,3742280,679639,1359277,1631133⟩ ⟨by decide,by decide,by decide,(uAaJ (P:=1024) (by decide))⟩
 change 40194952050688+((-6524630)*z.cr+(244671392*z.db+((-19705305808)*z.dt+(134841396*z.du+((-171812734)*z.joint+((-3262266)*z.sr+((-33166563)*z.x10+((-43496870)*z.x14+(66331924*z.x15+((-68508270)*z.x17+(34589286*z.x18+((-235761404)*z.x19+((-300000900)*z.x4+((-174447874)*z.x5+(269680390*z.x6+((-2718554)*z.xr))))))))))))))))<=0
 norm_num [Line53.total,Line53.offset] at h
 linear_combination (2:ℚ)*h
theorem uAw2 (z:Site74) (pay:∀ (d:Line53),ub6 .p 2048 d -> 0≤d.total 2048 z.db (2*z.dt+z.du) z.back z.dt z.x14 ((z.x18-z.x19)/2) z.x10 (z.x17+z.x15-z.x19) (z.x15-2*z.x19) (z.x4+z.x5) z.x5 z.x6 (z.x8-z.x27) z.joint z.cr z.xr z.sr):F614 z:=by
 have h:=pay ⟨150000450,87223937,-134840195,33166563,34254135,-67420097,-21748435,0,3262315,85906367,0,5000000000,-16583131,3742280,679639,1359277,1631133⟩ ⟨by decide,by decide,by decide,(uAaJ (P:=2048) (by decide))⟩
 change 40196343951360+((-6524630)*z.cr+(244671392*z.db+((-19705305808)*z.dt+(134841396*z.du+((-171812734)*z.joint+((-3262266)*z.sr+((-33166563)*z.x10+((-43496870)*z.x14+(66331924*z.x15+((-68508270)*z.x17+(34589286*z.x18+((-235761404)*z.x19+((-300000900)*z.x4+((-174447874)*z.x5+(269680390*z.x6+((-2718554)*z.xr))))))))))))))))<=0
 norm_num [Line53.total,Line53.offset] at h
 linear_combination (2:ℚ)*h
theorem uCKU (z:Site74) (pay:∀ (d:Line53) (C E:ℤ),ule .e .psi 64 d C E -> 0≤d.total 64 z.db (2*z.dt+z.du) (z.back+z.boost) z.dt z.x14 ((z.x18-z.x19)/2) z.x10 (z.x17+z.x15-z.x19) (z.x15-2*z.x19) (z.x4+z.x5) z.x5 z.x6 (z.x8-z.x27) z.joint z.cr z.xr z.sr+C*z.mix+E*z.JB):F615 z:=by
 have h:=pay ⟨72478262,66892258,-78029519,14539117,48858384,-63396948,-12254780,0,3375823,100000000,1475878,-14809225,-26161117,0,2412018,0,1478027⟩ (0) (803943) ⟨by decide,by decide,by decide,uDCf⟩
 change 40282296350976+((-1607886)*z.JB+((-2951756)*z.back+((-2951756)*z.boost+((-6751646)*z.cr+(180382796*z.db+(386034112*z.dt+(126795002*z.du+((-200000000)*z.joint+((-2956054)*z.sr+((-14539117)*z.x10+((-24509560)*z.x14+(29077128*z.x15+((-97716768)*z.x17+(38415897*z.x18+((-194286921)*z.x19+((-144956524)*z.x4+((-133784516)*z.x5+(156059038*z.x6))))))))))))))))))<=0
 norm_num [Line53.total,Line53.offset] at h
 linear_combination (2:ℚ)*h
theorem uCKV (z:Site74) (pay:∀ (d:Line53) (C E:ℤ),ule .e .psi 64 d C E -> 0≤d.total 64 z.db (2*z.dt+z.du) (z.back+z.boost) z.dt z.x14 ((z.x18-z.x19)/2) z.x10 (z.x17+z.x15-z.x19) (z.x15-2*z.x19) (z.x4+z.x5) z.x5 z.x6 (z.x8-z.x27) z.joint z.cr z.xr z.sr+C*z.mix+E*z.JB):F616 z:=by
 have h:=pay ⟨72548211,68415507,-79667273,16635921,48098857,-64732044,-12828168,0,3137177,100000000,1504523,-17266983,-26155129,0,2492690,0,115018⟩ (1975247) (830583) ⟨by decide,by decide,by decide,uDCk⟩
 change 40877268699392+((-1661166)*z.JB+((-3009046)*z.back+((-3009046)*z.boost+((-6274354)*z.cr+(188397734*z.db+(398548422*z.dt+(129469556*z.du+((-200000000)*z.joint+((-3950494)*z.mix+((-230036)*z.sr+((-16635921)*z.x10+((-25656336)*z.x14+(33266374*z.x15+((-96197714)*z.x17+(38983297*z.x18+((-201713759)*z.x19+((-145096422)*z.x4+((-136831014)*z.x5+(159334546*z.x6)))))))))))))))))))<=0
 norm_num [Line53.total,Line53.offset] at h
 linear_combination (2:ℚ)*h
theorem uCKW (z:Site74) (pay:∀ (d:Line53) (C E:ℤ),ule .d .psi 64 d C E -> 0≤d.total 64 z.db (2*z.dt+z.du) (z.back+z.boost) z.dt z.x14 ((z.x18-z.x19)/2) z.x10 (z.x17+z.x15-z.x19) (z.x15-2*z.x19) (z.x4+z.x5) z.x5 z.x6 (z.x8-z.x27) z.joint z.cr z.xr z.sr+C*z.mix+E*z.JB):F617 z:=by
 have h:=pay ⟨72666559,68221457,-79479617,16615683,47964736,-64548699,-12284346,0,3022513,100000000,1501619,-16713271,-26771354,0,2459990,0,1051652⟩ (1266380) (5495) ⟨by decide,by decide,by decide,uDCb⟩
 change 40953184561920+((-10990)*z.JB+((-3003238)*z.back+((-3003238)*z.boost+((-6045026)*z.cr+(186960896*z.db+(396535540*z.dt+(129160838*z.du+((-200000000)*z.joint+((-2532760)*z.mix+((-2103304)*z.sr+((-16615683)*z.x10+((-24568692)*z.x14+(33167926*z.x15+((-95929472)*z.x17+(39055700*z.x18+((-201321024)*z.x19+((-145333118)*z.x4+((-136442914)*z.x5+(158959234*z.x6)))))))))))))))))))<=0
 norm_num [Line53.total,Line53.offset] at h
 linear_combination (2:ℚ)*h
theorem uCKX (z:Site74) (pay:∀ (d:Line53),ub6 .a 256 d -> 0≤d.total 256 z.db (2*z.dt+z.du) z.back z.dt z.x14 ((z.x18-z.x19)/2) z.x10 (z.x17+z.x15-z.x19) (z.x15-2*z.x19) (z.x4+z.x5) z.x5 z.x6 (z.x8-z.x27) z.joint z.cr z.xr z.sr):F618 z:=by
 have h:=pay ⟨100000000,95032651,-83077903,19311800,45655824,-64917016,0,0,100000000,100000000,2294187,3349980,-39625100,6280015,3181002,4463715,925967⟩ ⟨by decide,by decide,by decide,uDDo⟩
 change 41551557530624+((-4588374)*z.back+((-200000000)*z.cr+(168558848*z.db+(337782224*z.dt+(129935248*z.du+((-200000000)*z.joint+((-1851934)*z.sr+((-19311800)*z.x10+(38522384*z.x15+((-91311648)*z.x17+(33345085*z.x18+((-201701501)*z.x19+((-200000000)*z.x4+((-190065302)*z.x5+(166155806*z.x6+((-8927430)*z.xr))))))))))))))))<=0
 norm_num [Line53.total,Line53.offset] at h
 linear_combination (2:ℚ)*h
theorem uAw3 (z:Site74) (pay:∀ (d:Line53) (C:ℤ),udV .psi 64 d C -> 0≤d.total 64 z.db (2*z.dt+z.du) z.back z.dt z.x14 ((z.x18-z.x19)/2) z.x10 (z.x17+z.x15-z.x19) (z.x15-2*z.x19) (z.x4+z.x5) z.x5 z.x6 (z.x8-z.x27) z.joint z.cr z.xr z.sr+C*z.mix):F619 z:=by
 have h:=pay ⟨87903612,86063341,-82612833,17765320,49711284,-67476043,-14596121,0,3163354,100000000,1226847,100000000,-25816710,0,2373143,0,1577761⟩ (354889) ⟨by decide,by decide,by decide,uDCe⟩
 change 42376228440960+((-2453694)*z.back+((-6326708)*z.cr+(199676090*z.db+((-59863258)*z.dt+(134953208*z.du+((-200000000)*z.joint+((-709778)*z.mix+((-3155522)*z.sr+((-17765320)*z.x10+((-29192242)*z.x14+(35529518*z.x15+((-99422568)*z.x17+(40412831*z.x18+((-210894435)*z.x19+((-175807224)*z.x4+((-172126682)*z.x5+(165225666*z.x6)))))))))))))))))<=0
 norm_num [Line53.total,Line53.offset] at h
 linear_combination (2:ℚ)*h
end ProximityPrize.SubmissionBinaryLower.uga.Frame
