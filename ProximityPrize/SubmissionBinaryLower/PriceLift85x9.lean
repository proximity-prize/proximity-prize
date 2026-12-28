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
theorem uAgK (z:Site74) (pay:∀ (d:Line53),ub6 .f 256 d -> 0≤d.total 256 z.db (2*z.dt+z.du) z.back z.dt z.x14 ((z.x18-z.x19)/2) z.x10 (z.x17+z.x15-z.x19) (z.x15-2*z.x19) (z.x4+z.x5) z.x5 z.x6 (z.x8-z.x27) z.joint z.cr z.xr z.sr):F836 z:=by
 have h:=pay ⟨5377524355,4688302098,-4494790355,1685645624,2000109753,-1225241017,-628599599,0,642997997,120,0,200,-1471312558,10,99912358,0,35722111⟩ ⟨by decide,by decide,by decide,(uAjm (P:=256) (by decide))⟩
 change 2201968645065728+((-1285995994)*z.cr+(12000001200*z.db+(17486041016*z.dt+(7371510754*z.du+((-240)*z.joint+((-71444222)*z.sr+((-1685645624)*z.x10+((-1257199198)*z.x14+((-1549737472)*z.x15+((-4000219506)*z.x17+(2099912147*z.x18+((-3000656709)*z.x19+((-10755048710)*z.x4+((-9376604196)*z.x5+(8989580710*z.x6)))))))))))))))<=0
 norm_num [Line53.total,Line53.offset] at h
 linear_combination (2:ℚ)*h
theorem uAyY (z:Site74) (pay:∀ (d:Line53),ub6 .f 512 d -> 0≤d.total 512 z.db (2*z.dt+z.du) z.back z.dt z.x14 ((z.x18-z.x19)/2) z.x10 (z.x17+z.x15-z.x19) (z.x15-2*z.x19) (z.x4+z.x5) z.x5 z.x6 (z.x8-z.x27) z.joint z.cr z.xr z.sr):F837 z:=by
 have h:=pay ⟨5377524355,4688302098,-4494790355,1685645624,2000109753,-1225241017,-628599599,0,642997997,120,0,200,-1471312558,10,99912358,0,35722111⟩ ⟨by decide,by decide,by decide,(uAjm (P:=512) (by decide))⟩
 change 2202019800193024+((-1285995994)*z.cr+(12000001200*z.db+(17486041016*z.dt+(7371510754*z.du+((-240)*z.joint+((-71444222)*z.sr+((-1685645624)*z.x10+((-1257199198)*z.x14+((-1549737472)*z.x15+((-4000219506)*z.x17+(2099912147*z.x18+((-3000656709)*z.x19+((-10755048710)*z.x4+((-9376604196)*z.x5+(8989580710*z.x6)))))))))))))))<=0
 norm_num [Line53.total,Line53.offset] at h
 linear_combination (2:ℚ)*h
theorem uCLr (z:Site74) (pay:∀ (d:Line53),ub6 .a 32 d -> 0≤d.total 32 z.db (2*z.dt+z.du) z.back z.dt z.x14 ((z.x18-z.x19)/2) z.x10 (z.x17+z.x15-z.x19) (z.x15-2*z.x19) (z.x4+z.x5) z.x5 z.x6 (z.x8-z.x27) z.joint z.cr z.xr z.sr):F838 z:=by
 have h:=pay ⟨5548128364,4773474819,-4592918645,1879380069,1879380069,-1586109066,-361883794,161005149,1206736997,5000,0,6000,-1782827109,579233858,83687178,0,96538960⟩ ⟨by decide,by decide,by decide,uCgW⟩
 change 2248897735803520+((-2413473994)*z.cr+(12000048002*z.db+(18070009102*z.dt+(7517520276*z.du+((-10000)*z.joint+((-193077920)*z.sr+((-1879380069)*z.x10+((-723767588)*z.x14+((-586542006)*z.x15+((-3758760138)*z.x17+(1565477045*z.x18+((-4151153171)*z.x19+(322010298*z.x27+((-11096256728)*z.x4+((-9546949638)*z.x5+(9185837290*z.x6+((-322010298)*z.x8)))))))))))))))))<=0
 norm_num [Line53.total,Line53.offset] at h
 linear_combination (2:ℚ)*h
theorem uCLs (z:Site74) (pay:∀ (d:Line53),ub6 .even 128 d -> 0≤d.total 128 z.db (2*z.dt+z.du) z.back z.dt z.x14 ((z.x18-z.x19)/2) z.x10 (z.x17+z.x15-z.x19) (z.x15-2*z.x19) (z.x4+z.x5) z.x5 z.x6 (z.x8-z.x27) z.joint z.cr z.xr z.sr):F839 z:=by
 have h:=pay ⟨9170945234,4130241303,-6155168893,2475753207,1788544950,-584855471,-2430304100,-181801621,596326042,5000,0,1800000006000,6000,0,0,0,0⟩ ⟨by decide,by decide,by decide,⟨by decide,by decide,uCRF⟩⟩
 change 2548352260505600+((-1192652084)*z.cr+(18340710928*z.db+((-7184953556156)*z.dt+(8164993072*z.du+((-10000)*z.joint+((-2475753207)*z.x10+((-4860608200)*z.x14+((-2407378958)*z.x15+((-3577089900)*z.x17+(2430298100*z.x18+((-1192630084)*z.x19+((-363603242)*z.x27+((-18341890468)*z.x4+((-8260482606)*z.x5+(12310337786*z.x6+(363603242*z.x8))))))))))))))))<=0
 norm_num [Line53.total,Line53.offset] at h
 linear_combination (2:ℚ)*h
theorem uCLt (z:Site74) (pay:∀ (d:Line53),ub6 .even 256 d -> 0≤d.total 256 z.db (2*z.dt+z.du) z.back z.dt z.x14 ((z.x18-z.x19)/2) z.x10 (z.x17+z.x15-z.x19) (z.x15-2*z.x19) (z.x4+z.x5) z.x5 z.x6 (z.x8-z.x27) z.joint z.cr z.xr z.sr):F839 z:=by
 have h:=pay ⟨9170945234,4130241303,-6155168893,2475753207,1788544950,-584855471,-2430304100,-181801621,596326042,5000,0,1800000006000,6000,0,0,0,0⟩ ⟨by decide,by decide,by decide,⟨by decide,by decide,uCRG⟩⟩
 change 2548352260505600+((-1192652084)*z.cr+(18340710928*z.db+((-7184953556156)*z.dt+(8164993072*z.du+((-10000)*z.joint+((-2475753207)*z.x10+((-4860608200)*z.x14+((-2407378958)*z.x15+((-3577089900)*z.x17+(2430298100*z.x18+((-1192630084)*z.x19+((-363603242)*z.x27+((-18341890468)*z.x4+((-8260482606)*z.x5+(12310337786*z.x6+(363603242*z.x8))))))))))))))))<=0
 norm_num [Line53.total,Line53.offset] at h
 linear_combination (2:ℚ)*h
theorem uCLu (z:Site74) (pay:∀ (d:Line53),ub6 .even 512 d -> 0≤d.total 512 z.db (2*z.dt+z.du) z.back z.dt z.x14 ((z.x18-z.x19)/2) z.x10 (z.x17+z.x15-z.x19) (z.x15-2*z.x19) (z.x4+z.x5) z.x5 z.x6 (z.x8-z.x27) z.joint z.cr z.xr z.sr):F839 z:=by
 have h:=pay ⟨9170945234,4130241303,-6155168893,2475753207,1788544950,-584855471,-2430304100,-181801621,596326042,5000,0,1800000006000,6000,0,0,0,0⟩ ⟨by decide,by decide,by decide,⟨by decide,by decide,uCRH⟩⟩
 change 2548352260505600+((-1192652084)*z.cr+(18340710928*z.db+((-7184953556156)*z.dt+(8164993072*z.du+((-10000)*z.joint+((-2475753207)*z.x10+((-4860608200)*z.x14+((-2407378958)*z.x15+((-3577089900)*z.x17+(2430298100*z.x18+((-1192630084)*z.x19+((-363603242)*z.x27+((-18341890468)*z.x4+((-8260482606)*z.x5+(12310337786*z.x6+(363603242*z.x8))))))))))))))))<=0
 norm_num [Line53.total,Line53.offset] at h
 linear_combination (2:ℚ)*h
theorem uAyZ (z:Site74) (pay:∀ (d:Line53),ub6 .even 1024 d -> 0≤d.total 1024 z.db (2*z.dt+z.du) z.back z.dt z.x14 ((z.x18-z.x19)/2) z.x10 (z.x17+z.x15-z.x19) (z.x15-2*z.x19) (z.x4+z.x5) z.x5 z.x6 (z.x8-z.x27) z.joint z.cr z.xr z.sr):F840 z:=by
 have h:=pay ⟨7114500519,5556563966,-5346388494,2499867070,1875515905,-3127882890,-2499249947,0,623132920,5000,0,6000,6000,0,0,0,0⟩ ⟨by decide,by decide,by decide,⟨by decide,by decide,uCgd⟩⟩
 change 2620647220969472+((-1246265840)*z.cr+(18748999984*z.db+(16254039816*z.dt+(8750765950*z.du+((-10000)*z.joint+((-2499867070)*z.x10+((-4998499894)*z.x14+(2504733970*z.x15+((-3751031810)*z.x17+(2499243947*z.x18+((-11259743697)*z.x19+((-14229001038)*z.x4+((-11113127932)*z.x5+(10692776988*z.x6))))))))))))))<=0
 norm_num [Line53.total,Line53.offset] at h
 linear_combination (2:ℚ)*h
theorem uAya (z:Site74) (pay:∀ (d:Line53),ub6 .even 256 d -> 0≤d.total 256 z.db (2*z.dt+z.du) z.back z.dt z.x14 ((z.x18-z.x19)/2) z.x10 (z.x17+z.x15-z.x19) (z.x15-2*z.x19) (z.x4+z.x5) z.x5 z.x6 (z.x8-z.x27) z.joint z.cr z.xr z.sr):F841 z:=by
 have h:=pay ⟨7133957697,5566291351,-5355747953,2519177770,1863849177,-642340097,-2506189075,0,629351603,120,0,200,200,0,0,0,0⟩ ⟨by decide,by decide,by decide,⟨by decide,by decide,uCgc⟩⟩
 change 2627929505792000+((-1258703206)*z.cr+(18816787584*z.db+(16247427192*z.dt+(8766053894*z.du+((-240)*z.joint+((-2519177770)*z.x10+((-5012378150)*z.x14+((-2443018160)*z.x15+((-3727698354)*z.x17+(2506188875*z.x18+((-1347850909)*z.x19+((-14267915394)*z.x4+((-11132582702)*z.x5+(10711495906*z.x6))))))))))))))<=0
 norm_num [Line53.total,Line53.offset] at h
 linear_combination (2:ℚ)*h
theorem uAyb (z:Site74) (pay:∀ (d:Line53),ub6 .p 16 d -> 0≤d.total 16 z.db (2*z.dt+z.du) z.back z.dt z.x14 ((z.x18-z.x19)/2) z.x10 (z.x17+z.x15-z.x19) (z.x15-2*z.x19) (z.x4+z.x5) z.x5 z.x6 (z.x8-z.x27) z.joint z.cr z.xr z.sr):F842 z:=by
 have h:=pay ⟨5944339829,5944339829,-5395520094,1905129942,2625802761,-1413420126,-1290702487,227329968,333246026,5000,36952774,252056128,-1431196006,100,153868385,0,135954744⟩ ⟨by decide,by decide,by decide,uCgO⟩
 change 2854122357984288+((-73905548)*z.back+((-666492052)*z.cr+(15453530264*z.db+(19785706848*z.dt+(9061865406*z.du+((-10000)*z.joint+((-271909488)*z.sr+((-1905129942)*z.x10+((-2581404974)*z.x14+((-2424765270)*z.x15+((-5251605522)*z.x17+(2721898393*z.x18+((-3123973375)*z.x19+(454659936*z.x27+((-11888679658)*z.x4+((-11888679658)*z.x5+(10791040188*z.x6+((-454659936)*z.x8))))))))))))))))))<=0
 norm_num [Line53.total,Line53.offset] at h
 linear_combination (2:ℚ)*h
theorem uAgL (z:Site74) (pay:∀ (d:Line53),ub6 .p 64 d -> 0≤d.total 64 z.db (2*z.dt+z.du) z.back z.dt z.x14 ((z.x18-z.x19)/2) z.x10 (z.x17+z.x15-z.x19) (z.x15-2*z.x19) (z.x4+z.x5) z.x5 z.x6 (z.x8-z.x27) z.joint z.cr z.xr z.sr):F843 z:=by
 have h:=pay ⟨11569623253,784813127,-10210967464,2498004044,2607481588,-5105485232,-1797455892,0,316535647,7402002839,0,50000000200,-1103804826,101663167,18848923,73186942,134808085⟩ ⟨by decide,by decide,by decide,uCRf⟩
 change 3042194771299712+((-633071294)*z.cr+(18801891136*z.db+((-177958006880)*z.dt+(10210971264*z.du+((-14804005678)*z.joint+((-269616170)*z.sr+((-2498004044)*z.x10+((-3594911784)*z.x14+(4996007288*z.x15+((-5214963176)*z.x17+(2799597551*z.x18+((-18006575303)*z.x19+((-23139246506)*z.x4+((-1569626254)*z.x5+(20421934928*z.x6+((-146373884)*z.xr))))))))))))))))<=0
 norm_num [Line53.total,Line53.offset] at h
 linear_combination (2:ℚ)*h
theorem uCLv (z:Site74) (pay:∀ (d:Line53),ub6 .f 64 d -> 0≤d.total 64 z.db (2*z.dt+z.du) z.back z.dt z.x14 ((z.x18-z.x19)/2) z.x10 (z.x17+z.x15-z.x19) (z.x15-2*z.x19) (z.x4+z.x5) z.x5 z.x6 (z.x8-z.x27) z.joint z.cr z.xr z.sr):F844 z:=by
 have h:=pay ⟨11569623253,784813127,-10210967464,2379629865,2725855767,-5105485232,-986428309,0,884747110,6667260352,0,50000000200,-1923385771,10,112201864,0,49152617⟩ ⟨by decide,by decide,by decide,uCRe⟩
 change 3051175570588672+((-1769494220)*z.cr+(16943087612*z.db+((-176099203356)*z.dt+(10210971264*z.du+((-13334520704)*z.joint+((-98305234)*z.sr+((-2379629865)*z.x10+((-1972856618)*z.x14+(4759258930*z.x15+((-5451711534)*z.x17+(2909814070*z.x18+((-17880043464)*z.x19+((-23139246506)*z.x4+((-1569626254)*z.x5+(20421934928*z.x6)))))))))))))))<=0
 norm_num [Line53.total,Line53.offset] at h
 linear_combination (2:ℚ)*h
theorem uAgM (z:Site74) (pay:∀ (d:Line53),ub6 .p 32 d -> 0≤d.total 32 z.db (2*z.dt+z.du) z.back z.dt z.x14 ((z.x18-z.x19)/2) z.x10 (z.x17+z.x15-z.x19) (z.x15-2*z.x19) (z.x4+z.x5) z.x5 z.x6 (z.x8-z.x27) z.joint z.cr z.xr z.sr):F845 z:=by
 have h:=pay ⟨11603378527,801690764,-10210967464,2589478744,2516006888,-5105485232,-1718838845,0,318592034,6996732661,0,20000000200,-1225842646,316709592,85007750,19747575,137761520⟩ ⟨by decide,by decide,by decide,uCgp⟩
 change 3087727779602816+((-637184068)*z.cr+(18827606442*z.db+((-57983722186)*z.dt+(10210971264*z.du+((-13993465322)*z.joint+((-275523040)*z.sr+((-2589478744)*z.x10+((-3437677690)*z.x14+(5178956688*z.x15+((-5032013776)*z.x17+(2627971899*z.x18+((-18017899051)*z.x19+((-23206757054)*z.x4+((-1603381528)*z.x5+(20421934928*z.x6+((-39495150)*z.xr))))))))))))))))<=0
 norm_num [Line53.total,Line53.offset] at h
 linear_combination (2:ℚ)*h
theorem uAyc (z:Site74) (pay:∀ (d:Line53),ub6 .even 512 d -> 0≤d.total 512 z.db (2*z.dt+z.du) z.back z.dt z.x14 ((z.x18-z.x19)/2) z.x10 (z.x17+z.x15-z.x19) (z.x15-2*z.x19) (z.x4+z.x5) z.x5 z.x6 (z.x8-z.x27) z.joint z.cr z.xr z.sr):F846 z:=by
 have h:=pay ⟨5366206415,3000,-6332539600,1392582201,3482726670,-4875308471,-3024158158,0,1173007845,40000000120,205723773,213138988,200,0,0,0,0⟩ ⟨by decide,by decide,by decide,⟨by decide,by decide,uCgz⟩⟩
 change 3171059454967808+((-411447546)*z.back+((-2346015690)*z.cr+(18584098460*z.db+(19565816556*z.dt+(9750617742*z.du+((-80000000240)*z.joint+((-1392582201)*z.x10+((-6048316316)*z.x14+(2785163602*z.x15+((-6965453340)*z.x17+(3024157958*z.x18+((-15559938502)*z.x19+((-10732412830)*z.x4+((-6000)*z.x5+(12665079200*z.x6)))))))))))))))<=0
 norm_num [Line53.total,Line53.offset] at h
 linear_combination (2:ℚ)*h
theorem uAT1 (z:Site74) (pay:∀ (d:Line53),ub6 .f 32 d -> 0≤d.total 32 z.db (2*z.dt+z.du) z.back z.dt z.x14 ((z.x18-z.x19)/2) z.x10 (z.x17+z.x15-z.x19) (z.x15-2*z.x19) (z.x4+z.x5) z.x5 z.x6 (z.x8-z.x27) z.joint z.cr z.xr z.sr):F847 z:=by
 have h:=pay ⟨11601606892,799835369,-10142051567,2499618374,2571409309,6642918915,-1117701023,785945816,682660580,120,0,200,-1919878594,10,195527790,0,37925588⟩ ⟨by decide,by decide,by decide,uCgn⟩
 change 3185145598253952+((-1365321160)*z.cr+(17376694160*z.db+(23191526504*z.dt+(10142055366*z.du+((-240)*z.joint+((-75851176)*z.sr+((-2499618374)*z.x10+((-2235402046)*z.x14+((-18428656448)*z.x15+((-5142818618)*z.x17+(3037579607*z.x18+(28676914671*z.x19+(1571891632*z.x27+((-23203213784)*z.x4+((-1599670738)*z.x5+(20284103134*z.x6+((-1571891632)*z.x8)))))))))))))))))<=0
 norm_num [Line53.total,Line53.offset] at h
 linear_combination (2:ℚ)*h
theorem uAT2 (z:Site74) (pay:∀ (d:Line53) (C:ℤ),udV .aux 16 d C -> 0≤d.total 16 z.db (2*z.dt+z.du) z.back z.dt z.x14 ((z.x18-z.x19)/2) z.x10 (z.x17+z.x15-z.x19) (z.x15-2*z.x19) (z.x4+z.x5) z.x5 z.x6 (z.x8-z.x27) z.joint z.cr z.xr z.sr+C*z.mix):F848 z:=by
 have h:=pay ⟨3592193596,3592193596,-9999999700,2576237525,2886862715,-5025968972,-1015955791,0,1238394327,6896875887,0,0,-2279354613,633772968,112256041,0,27322006⟩ (105628828) ⟨by decide,by decide,by decide,uB7s⟩
 change 3455386994378016+((-2476788654)*z.cr+(18110587112*z.db+(25594214808*z.dt+(10926200480*z.du+((-13793751774)*z.joint+((-211257656)*z.mix+((-54644012)*z.sr+((-2576237525)*z.x10+((-2031911582)*z.x14+(4278212514*z.x15+((-5773725430)*z.x17+(2661537436*z.x18+((-16991687894)*z.x19+((-7184387192)*z.x4+((-7184387192)*z.x5+(19999999400*z.x6))))))))))))))))<=0
 norm_num [Line53.total,Line53.offset] at h
 linear_combination (2:ℚ)*h
theorem uAyd (z:Site74) (pay:∀ (d:Line53),ub6 .even 256 d -> 0≤d.total 256 z.db (2*z.dt+z.du) z.back z.dt z.x14 ((z.x18-z.x19)/2) z.x10 (z.x17+z.x15-z.x19) (z.x15-2*z.x19) (z.x4+z.x5) z.x5 z.x6 (z.x8-z.x27) z.joint z.cr z.xr z.sr):F849 z:=by
 have h:=pay ⟨13178993633,9279409746,-23098862985,6264242074,5285194778,-1845690659,-6709631641,193488184,1701811832,0,38243561,960,118381417,0,0,0,0⟩ ⟨by decide,by decide,by decide,⟨by decide,by decide,(uDCA (P:=256) (by decide))⟩⟩
 change 3455713397440512+((-38243561)*z.back+((-1701811832)*z.cr+(24523310567*z.db+(21674434921*z.dt+(11549436852*z.du+((-3132121037)*z.x10+((-6709631641)*z.x14+((-3439504119)*z.x15+((-5285194778)*z.x17+(3295625112*z.x18+((-1701811652)*z.x19+(193488184*z.x27+((-13178993633)*z.x4+((-9279409746)*z.x5+(23098862985*z.x6+((-193488184)*z.x8))))))))))))))))<=0
 norm_num [Line53.total,Line53.offset] at h
 linear_combination (1:ℚ)*h
theorem uAgN (z:Site74) (pay:∀ (d:Line53),ub6 .f 16 d -> 0≤d.total 16 z.db (2*z.dt+z.du) z.back z.dt z.x14 ((z.x18-z.x19)/2) z.x10 (z.x17+z.x15-z.x19) (z.x15-2*z.x19) (z.x4+z.x5) z.x5 z.x6 (z.x8-z.x27) z.joint z.cr z.xr z.sr):F850 z:=by
 have h:=pay ⟨8665986809,7729226918,-7259613170,2234746599,3763566188,-5998296786,-1233505709,0,988963578,3848003699,109129969,865469566,-2368878315,100,180152921,0,54942421⟩ ⟨by decide,by decide,by decide,uChV⟩
 change 3777379195243296+((-218259938)*z.back+((-1977927156)*z.cr+(18933130190*z.db+(25591493842*z.dt+(11996625574*z.du+((-7696007398)*z.joint+((-109884842)*z.sr+((-2234746599)*z.x10+((-2467011418)*z.x14+(4469461196*z.x15+((-7527132376)*z.x17+(3602383924*z.x18+((-20068438692)*z.x19+((-17331973618)*z.x4+((-15458453836)*z.x5+(14519226340*z.x6))))))))))))))))<=0
 norm_num [Line53.total,Line53.offset] at h
 linear_combination (2:ℚ)*h
theorem uCLw (z:Site74) (pay:∀ (d:Line53),ub6 .p 64 d -> 0≤d.total 64 z.db (2*z.dt+z.du) z.back z.dt z.x14 ((z.x18-z.x19)/2) z.x10 (z.x17+z.x15-z.x19) (z.x15-2*z.x19) (z.x4+z.x5) z.x5 z.x6 (z.x8-z.x27) z.joint z.cr z.xr z.sr):F851 z:=by
 have h:=pay ⟨7284744809,3000,-13145795054,2862786722,3876555665,-6739341987,-2124628569,169855725,230870481,120,52013241,200,-1620938111,19207723139,44860150,66241922,220116717⟩ ⟨by decide,by decide,by decide,uD1j⟩
 change 3927517069146880+((-104026482)*z.back+((-461740962)*z.cr+(23453515356*z.db+(30461222940*z.dt+(13478684774*z.du+((-240)*z.joint+((-440233434)*z.sr+((-2862786722)*z.x10+((-4249257138)*z.x14+(5725572644*z.x15+((-7753111330)*z.x17+((-15462156459)*z.x18+((-3742100159)*z.x19+(339711450*z.x27+((-14569489618)*z.x4+((-6000)*z.x5+(26291590108*z.x6+((-339711450)*z.x8+((-132483844)*z.xr)))))))))))))))))))<=0
 norm_num [Line53.total,Line53.offset] at h
 linear_combination (2:ℚ)*h
theorem uAye (z:Site74) (pay:∀ (d:Line53),ub6 .g 128 d -> 0≤d.total 128 z.db (2*z.dt+z.du) z.back z.dt z.x14 ((z.x18-z.x19)/2) z.x10 (z.x17+z.x15-z.x19) (z.x15-2*z.x19) (z.x4+z.x5) z.x5 z.x6 (z.x8-z.x27) z.joint z.cr z.xr z.sr):F852 z:=by
 have h:=pay ⟨27444720445,8722361722,-13484026484,2997079796,3744950946,-6742014742,-1794504737,0,77465158,5000,0,100000006000,-1987180700,100,180212364,9358548,137584622⟩ ⟨by decide,by decide,by decide,uDBJ⟩
 change 3965430723152896+((-154930316)*z.cr+(23067230550*z.db+((-369131008614)*z.dt+(13484061484*z.du+((-10000)*z.joint+((-275169244)*z.sr+((-2997079796)*z.x10+((-3589009474)*z.x14+(5994127592*z.x15+((-7489901892)*z.x17+(3781685337*z.x18+((-23259842413)*z.x19+((-54889440890)*z.x4+((-17444723444)*z.x5+(26968052968*z.x6+((-18717096)*z.xr))))))))))))))))<=0
 norm_num [Line53.total,Line53.offset] at h
 linear_combination (2:ℚ)*h
theorem uCLx (z:Site74) (pay:∀ (d:Line53),ub6 .g 128 d -> 0≤d.total 128 z.db (2*z.dt+z.du) z.back z.dt z.x14 ((z.x18-z.x19)/2) z.x10 (z.x17+z.x15-z.x19) (z.x15-2*z.x19) (z.x4+z.x5) z.x5 z.x6 (z.x8-z.x27) z.joint z.cr z.xr z.sr):F853 z:=by
 have h:=pay ⟨27444720445,8722361722,-13484026484,3006147007,3735883735,-6742014742,-1820156420,0,99685925,5143361072,0,100000006000,-1993128635,100,180754846,9426358,137981797⟩ ⟨by decide,by decide,by decide,uDBI⟩
 change 3998565463072256+((-199371850)*z.cr+(23136668338*z.db+((-369200446402)*z.dt+(13484061484*z.du+((-10286722144)*z.joint+((-275963594)*z.sr+((-3006147007)*z.x10+((-3640312840)*z.x14+(6012262014*z.x15+((-7471767470)*z.x17+(3813284955*z.x18+((-23309576453)*z.x19+((-54889440890)*z.x4+((-17444723444)*z.x5+(26968052968*z.x6+((-18852716)*z.xr))))))))))))))))<=0
 norm_num [Line53.total,Line53.offset] at h
 linear_combination (2:ℚ)*h
theorem uAgO (z:Site74) (pay:∀ (d:Line53),ub6 .f 128 d -> 0≤d.total 128 z.db (2*z.dt+z.du) z.back z.dt z.x14 ((z.x18-z.x19)/2) z.x10 (z.x17+z.x15-z.x19) (z.x15-2*z.x19) (z.x4+z.x5) z.x5 z.x6 (z.x8-z.x27) z.joint z.cr z.xr z.sr):F854 z:=by
 have h:=pay ⟨4233361094,8692877693,-13484026484,3083557330,3658457812,-6742014742,-1149800964,0,1175932804,9093880470,0,418109641,-2691579329,10,182922881,0,65329600⟩ ⟨by decide,by decide,by decide,(uAjo (P:=128) (by decide))⟩
 change 4028026010370304+((-2351865608)*z.cr+(21950746872*z.db+(30312935700*z.dt+(13484030284*z.du+((-18187760940)*z.joint+((-130659200)*z.sr+((-3083557330)*z.x10+((-2299601928)*z.x14+(6167113860*z.x15+((-7316915624)*z.x17+(3841380283*z.x18+((-23492523627)*z.x19+((-8466722188)*z.x4+((-17385755386)*z.x5+(26968052968*z.x6)))))))))))))))<=0
 norm_num [Line53.total,Line53.offset] at h
 linear_combination (2:ℚ)*h
theorem uAgP (z:Site74) (pay:∀ (d:Line53),ub6 .f 256 d -> 0≤d.total 256 z.db (2*z.dt+z.du) z.back z.dt z.x14 ((z.x18-z.x19)/2) z.x10 (z.x17+z.x15-z.x19) (z.x15-2*z.x19) (z.x4+z.x5) z.x5 z.x6 (z.x8-z.x27) z.joint z.cr z.xr z.sr):F855 z:=by
 have h:=pay ⟨4233361094,8692877693,-13484026484,3083557330,3658457812,-6742014742,-1149800964,0,1175932804,9093880470,0,418109641,-2691579329,10,182922881,0,65329600⟩ ⟨by decide,by decide,by decide,(uAjo (P:=256) (by decide))⟩
 change 4028072838627840+((-2351865608)*z.cr+(21950746872*z.db+(30312935700*z.dt+(13484030284*z.du+((-18187760940)*z.joint+((-130659200)*z.sr+((-3083557330)*z.x10+((-2299601928)*z.x14+(6167113860*z.x15+((-7316915624)*z.x17+(3841380283*z.x18+((-23492523627)*z.x19+((-8466722188)*z.x4+((-17385755386)*z.x5+(26968052968*z.x6)))))))))))))))<=0
 norm_num [Line53.total,Line53.offset] at h
 linear_combination (2:ℚ)*h
theorem uAgQ (z:Site74) (pay:∀ (d:Line53),ub6 .f 1024 d -> 0≤d.total 1024 z.db (2*z.dt+z.du) z.back z.dt z.x14 ((z.x18-z.x19)/2) z.x10 (z.x17+z.x15-z.x19) (z.x15-2*z.x19) (z.x4+z.x5) z.x5 z.x6 (z.x8-z.x27) z.joint z.cr z.xr z.sr):F856 z:=by
 have h:=pay ⟨4233361094,8692877693,-13484026484,3083557330,3658457812,-6742014742,-1149800964,0,1175932804,9093880470,0,418109641,-2691579329,10,182922881,0,65329600⟩ ⟨by decide,by decide,by decide,(uAjo (P:=1024) (by decide))⟩
 change 4028353808173056+((-2351865608)*z.cr+(21950746872*z.db+(30312935700*z.dt+(13484030284*z.du+((-18187760940)*z.joint+((-130659200)*z.sr+((-3083557330)*z.x10+((-2299601928)*z.x14+(6167113860*z.x15+((-7316915624)*z.x17+(3841380283*z.x18+((-23492523627)*z.x19+((-8466722188)*z.x4+((-17385755386)*z.x5+(26968052968*z.x6)))))))))))))))<=0
 norm_num [Line53.total,Line53.offset] at h
 linear_combination (2:ℚ)*h
theorem uCLy (z:Site74) (pay:∀ (d:Line53),ub6 .even 64 d -> 0≤d.total 64 z.db (2*z.dt+z.du) z.back z.dt z.x14 ((z.x18-z.x19)/2) z.x10 (z.x17+z.x15-z.x19) (z.x15-2*z.x19) (z.x4+z.x5) z.x5 z.x6 (z.x8-z.x27) z.joint z.cr z.xr z.sr):F857 z:=by
 have h:=pay ⟨43166142909,15793429186,-21165737236,7905994172,5950377656,-9982261912,-7887432214,0,1918493000,1498204654,0,50000000200,200,0,0,0,0⟩ ⟨by decide,by decide,by decide,⟨by decide,by decide,uCRd⟩⟩
 change 4135285955756032+((-1918493000)*z.cr+(29649798214*z.db+((-74224311302)*z.dt+(13856371828*z.du+((-1498204654)*z.joint+((-3952997086)*z.x10+((-7887432214)*z.x14+(4031884256*z.x15+((-5950377656)*z.x17+(3943716007*z.x18+((-17957862175)*z.x19+((-43166142909)*z.x4+((-15793429186)*z.x5+(21165737236*z.x6))))))))))))))<=0
 norm_num [Line53.total,Line53.offset] at h
 linear_combination (1:ℚ)*h
theorem uCLz (z:Site74) (pay:∀ (d:Line53),ub6 .even 32 d -> 0≤d.total 32 z.db (2*z.dt+z.du) z.back z.dt z.x14 ((z.x18-z.x19)/2) z.x10 (z.x17+z.x15-z.x19) (z.x15-2*z.x19) (z.x4+z.x5) z.x5 z.x6 (z.x8-z.x27) z.joint z.cr z.xr z.sr):F858 z:=by
 have h:=pay ⟨10442324946,844254363,-13936585837,4285009282,3111238354,-985119457,-4195692889,662329053,937701534,120,47853748,200,38291538,0,0,0,0⟩ ⟨by decide,by decide,by decide,⟨by decide,by decide,uD1i⟩⟩
 change 4359351279026176+((-95707496)*z.back+((-1875403068)*z.cr+(31753899614*z.db+(27416080674*z.dt+(14792495272*z.du+((-240)*z.joint+((-4285009282)*z.x10+((-8391385778)*z.x14+((-4252237794)*z.x15+((-6222476708)*z.x17+(4157401351*z.x18+((-1875402471)*z.x19+(1324658106*z.x27+((-20884649892)*z.x4+((-1688508726)*z.x5+(27873171674*z.x6+((-1324658106)*z.x8)))))))))))))))))<=0
 norm_num [Line53.total,Line53.offset] at h
 linear_combination (2:ℚ)*h
theorem uAgR (z:Site74) (pay:∀ (d:Line53),ub6 .f 128 d -> 0≤d.total 128 z.db (2*z.dt+z.du) z.back z.dt z.x14 ((z.x18-z.x19)/2) z.x10 (z.x17+z.x15-z.x19) (z.x15-2*z.x19) (z.x4+z.x5) z.x5 z.x6 (z.x8-z.x27) z.joint z.cr z.xr z.sr):F859 z:=by
 have h:=pay ⟨6303629368,4733421882,-15039093880,3383300220,4147641493,-5840605311,-1327324355,0,1289531002,3312955932,0,2960,-2927359912,2120,191274374,0,72727795⟩ ⟨by decide,by decide,by decide,(uAHW (P:=128) (by decide))⟩
 change 4461408776193536+((-2579062004)*z.cr+(24483132576*z.db+(35764389288*z.dt+(15061883426*z.du+((-6625911864)*z.joint+((-145455590)*z.sr+((-3383300220)*z.x10+((-2654648710)*z.x14+(3385927636*z.x15+((-8295282986)*z.x17+(4254682147*z.x18+((-19321820405)*z.x19+((-12607258736)*z.x4+((-9466843764)*z.x5+(30078187760*z.x6)))))))))))))))<=0
 norm_num [Line53.total,Line53.offset] at h
 linear_combination (2:ℚ)*h
theorem uAyf (z:Site74) (pay:∀ (d:Line53),ub6 .f 256 d -> 0≤d.total 256 z.db (2*z.dt+z.du) z.back z.dt z.x14 ((z.x18-z.x19)/2) z.x10 (z.x17+z.x15-z.x19) (z.x15-2*z.x19) (z.x4+z.x5) z.x5 z.x6 (z.x8-z.x27) z.joint z.cr z.xr z.sr):F860 z:=by
 have h:=pay ⟨6303629368,4733421882,-15039093880,3383300220,4147641493,-5840605311,-1327324355,0,1289531002,3312955932,0,2960,-2927359912,2120,191274374,0,72727795⟩ ⟨by decide,by decide,by decide,(uAHW (P:=256) (by decide))⟩
 change 4461457742433280+((-2579062004)*z.cr+(24483132576*z.db+(35764389288*z.dt+(15061883426*z.du+((-6625911864)*z.joint+((-145455590)*z.sr+((-3383300220)*z.x10+((-2654648710)*z.x14+(3385927636*z.x15+((-8295282986)*z.x17+(4254682147*z.x18+((-19321820405)*z.x19+((-12607258736)*z.x4+((-9466843764)*z.x5+(30078187760*z.x6)))))))))))))))<=0
 norm_num [Line53.total,Line53.offset] at h
 linear_combination (2:ℚ)*h
theorem uAgS (z:Site74) (pay:∀ (d:Line53),ub6 .f 512 d -> 0≤d.total 512 z.db (2*z.dt+z.du) z.back z.dt z.x14 ((z.x18-z.x19)/2) z.x10 (z.x17+z.x15-z.x19) (z.x15-2*z.x19) (z.x4+z.x5) z.x5 z.x6 (z.x8-z.x27) z.joint z.cr z.xr z.sr):F861 z:=by
 have h:=pay ⟨6303629368,4733421882,-15039093880,3383300220,4147641493,-5840605311,-1327324355,0,1289531002,3312955932,0,2960,-2927359912,2120,191274374,0,72727795⟩ ⟨by decide,by decide,by decide,(uAHW (P:=512) (by decide))⟩
 change 4461555674912768+((-2579062004)*z.cr+(24483132576*z.db+(35764389288*z.dt+(15061883426*z.du+((-6625911864)*z.joint+((-145455590)*z.sr+((-3383300220)*z.x10+((-2654648710)*z.x14+(3385927636*z.x15+((-8295282986)*z.x17+(4254682147*z.x18+((-19321820405)*z.x19+((-12607258736)*z.x4+((-9466843764)*z.x5+(30078187760*z.x6)))))))))))))))<=0
 norm_num [Line53.total,Line53.offset] at h
 linear_combination (2:ℚ)*h
theorem uAgT (z:Site74) (pay:∀ (d:Line53),ub6 .f 1024 d -> 0≤d.total 1024 z.db (2*z.dt+z.du) z.back z.dt z.x14 ((z.x18-z.x19)/2) z.x10 (z.x17+z.x15-z.x19) (z.x15-2*z.x19) (z.x4+z.x5) z.x5 z.x6 (z.x8-z.x27) z.joint z.cr z.xr z.sr):F862 z:=by
 have h:=pay ⟨6303629368,4733421882,-15039093880,3383300220,4147641493,-5840605311,-1327324355,0,1289531002,3312955932,0,2960,-2927359912,2120,191274374,0,72727795⟩ ⟨by decide,by decide,by decide,(uAHW (P:=1024) (by decide))⟩
 change 4461751539871744+((-2579062004)*z.cr+(24483132576*z.db+(35764389288*z.dt+(15061883426*z.du+((-6625911864)*z.joint+((-145455590)*z.sr+((-3383300220)*z.x10+((-2654648710)*z.x14+(3385927636*z.x15+((-8295282986)*z.x17+(4254682147*z.x18+((-19321820405)*z.x19+((-12607258736)*z.x4+((-9466843764)*z.x5+(30078187760*z.x6)))))))))))))))<=0
 norm_num [Line53.total,Line53.offset] at h
 linear_combination (2:ℚ)*h
theorem uAT3 (z:Site74) (pay:∀ (d:Line53),ub6 .f 2048 d -> 0≤d.total 2048 z.db (2*z.dt+z.du) z.back z.dt z.x14 ((z.x18-z.x19)/2) z.x10 (z.x17+z.x15-z.x19) (z.x15-2*z.x19) (z.x4+z.x5) z.x5 z.x6 (z.x8-z.x27) z.joint z.cr z.xr z.sr):F863 z:=by
 have h:=pay ⟨6303629368,4733421882,-15039093880,3383300220,4147641493,-5840605311,-1327324355,0,1289531002,3312955932,0,2960,-2927359912,2120,191274374,0,72727795⟩ ⟨by decide,by decide,by decide,(uAHW (P:=2048) (by decide))⟩
 change 4462143269789696+((-2579062004)*z.cr+(24483132576*z.db+(35764389288*z.dt+(15061883426*z.du+((-6625911864)*z.joint+((-145455590)*z.sr+((-3383300220)*z.x10+((-2654648710)*z.x14+(3385927636*z.x15+((-8295282986)*z.x17+(4254682147*z.x18+((-19321820405)*z.x19+((-12607258736)*z.x4+((-9466843764)*z.x5+(30078187760*z.x6)))))))))))))))<=0
 norm_num [Line53.total,Line53.offset] at h
 linear_combination (2:ℚ)*h
theorem uCL0 (z:Site74) (pay:∀ (d:Line53),ub6 .a 2048 d -> 0≤d.total 2048 z.db (2*z.dt+z.du) z.back z.dt z.x14 ((z.x18-z.x19)/2) z.x10 (z.x17+z.x15-z.x19) (z.x15-2*z.x19) (z.x4+z.x5) z.x5 z.x6 (z.x8-z.x27) z.joint z.cr z.xr z.sr):F864 z:=by
 have h:=pay ⟨9274189124,8877626426,-9208833394,3741669314,3925624404,-3127236532,-797185610,0,2299136591,0,0,312698181,-3557734147,1103587684,199693090,0,183930928⟩ ⟨by decide,by decide,by decide,(uDB8 (P:=2048) (by decide))⟩
 change 4567282282012672+((-4598273182)*z.cr+(24412297284*z.db+(35675259736*z.dt+(15334587436*z.du+((-367861856)*z.sr+((-3741669314)*z.x10+((-1594371220)*z.x14+((-1596775744)*z.x15+((-7851248808)*z.x17+(3251332073*z.x18+((-7909029393)*z.x19+((-18548378248)*z.x4+((-17755252852)*z.x5+(18417666788*z.x6))))))))))))))<=0
 norm_num [Line53.total,Line53.offset] at h
 linear_combination (2:ℚ)*h
theorem uAyg (z:Site74) (pay:∀ (d:Line53),ub6 .f 64 d -> 0≤d.total 64 z.db (2*z.dt+z.du) z.back z.dt z.x14 ((z.x18-z.x19)/2) z.x10 (z.x17+z.x15-z.x19) (z.x15-2*z.x19) (z.x4+z.x5) z.x5 z.x6 (z.x8-z.x27) z.joint z.cr z.xr z.sr):F865 z:=by
 have h:=pay ⟨8186985563,5639395749,-15499543981,3424335887,4325441463,-5608355842,-1454629231,0,1277209468,3028553444,0,279847852,-2944849275,2120,197324002,0,73195494⟩ ⟨by decide,by decide,by decide,uDCC⟩
 change 4613212831379712+((-2554418936)*z.cr+(25257484936*z.db+(35621342456*z.dt+(15499554700*z.du+((-6057106888)*z.joint+((-146390988)*z.sr+((-3424335887)*z.x10+((-2909258462)*z.x14+(2565828758*z.x15+((-8650882926)*z.x17+(4399476386*z.x18+((-18182016828)*z.x19+((-16373971126)*z.x4+((-11278791498)*z.x5+(30999087962*z.x6)))))))))))))))<=0
 norm_num [Line53.total,Line53.offset] at h
 linear_combination (2:ℚ)*h
theorem uAyh (z:Site74) (pay:∀ (d:Line53),ub6 .f 128 d -> 0≤d.total 128 z.db (2*z.dt+z.du) z.back z.dt z.x14 ((z.x18-z.x19)/2) z.x10 (z.x17+z.x15-z.x19) (z.x15-2*z.x19) (z.x4+z.x5) z.x5 z.x6 (z.x8-z.x27) z.joint z.cr z.xr z.sr):F866 z:=by
 have h:=pay ⟨5811179299,3000,-9467915623,3613606071,4211120463,-7824726135,-1401172256,0,1320990659,5282444377,0,50000000200,-3016563635,10,203728184,0,73388370⟩ ⟨by decide,by decide,by decide,(uBFd (P:=128) (by decide))⟩
 change 4632383984056320+((-2641981318)*z.cr+(25679009722*z.db+((-163081198250)*z.dt+(15649453068*z.du+((-10564888754)*z.joint+((-146776740)*z.sr+((-3613606071)*z.x10+((-2802344512)*z.x14+(7227211344*z.x15+((-8422240926)*z.x17+(4417735881*z.x18+((-27294399495)*z.x19+((-11622358598)*z.x4+((-6000)*z.x5+(18935831246*z.x6)))))))))))))))<=0
 norm_num [Line53.total,Line53.offset] at h
 linear_combination (2:ℚ)*h
theorem uAyi (z:Site74) (pay:∀ (d:Line53),ub6 .f 256 d -> 0≤d.total 256 z.db (2*z.dt+z.du) z.back z.dt z.x14 ((z.x18-z.x19)/2) z.x10 (z.x17+z.x15-z.x19) (z.x15-2*z.x19) (z.x4+z.x5) z.x5 z.x6 (z.x8-z.x27) z.joint z.cr z.xr z.sr):F867 z:=by
 have h:=pay ⟨5811179299,3000,-9467915623,3613606071,4211120463,-7824726135,-1401172256,0,1320990659,5282444377,0,50000000200,-3016563635,10,203728184,0,73388370⟩ ⟨by decide,by decide,by decide,(uBFd (P:=256) (by decide))⟩
 change 4632436138471424+((-2641981318)*z.cr+(25679009722*z.db+((-163081198250)*z.dt+(15649453068*z.du+((-10564888754)*z.joint+((-146776740)*z.sr+((-3613606071)*z.x10+((-2802344512)*z.x14+(7227211344*z.x15+((-8422240926)*z.x17+(4417735881*z.x18+((-27294399495)*z.x19+((-11622358598)*z.x4+((-6000)*z.x5+(18935831246*z.x6)))))))))))))))<=0
 norm_num [Line53.total,Line53.offset] at h
 linear_combination (2:ℚ)*h
theorem uAAu (z:Site74) (pay:∀ (d:Line53),ub6 .g 128 d -> 0≤d.total 128 z.db (2*z.dt+z.du) z.back z.dt z.x14 ((z.x18-z.x19)/2) z.x10 (z.x17+z.x15-z.x19) (z.x15-2*z.x19) (z.x4+z.x5) z.x5 z.x6 (z.x8-z.x27) z.joint z.cr z.xr z.sr):F868 z:=by
 have h:=pay ⟨10427575525,10087392561,-9405006453,3485367945,4345259858,-4117635542,-2119341383,0,144008652,1322255451,0,51463855,-2329001262,2120,219669277,10624086,157606003⟩ ⟨by decide,by decide,by decide,uDCD⟩
 change 4664481572658432+((-288017304)*z.cr+(26870674262*z.db+(35568492742*z.dt+(15661255606*z.du+((-2644510902)*z.joint+((-315212006)*z.sr+((-3485367945)*z.x10+((-4238682766)*z.x14+((-455248632)*z.x15+((-8690519716)*z.x17+(4448340525*z.x18+((-12228362977)*z.x19+((-20855151050)*z.x4+((-20174785122)*z.x5+(18810012906*z.x6+((-21248172)*z.xr))))))))))))))))<=0
 norm_num [Line53.total,Line53.offset] at h
 linear_combination (2:ℚ)*h
theorem uAyj (z:Site74) (pay:∀ (d:Line53),ub6 .even 512 d -> 0≤d.total 512 z.db (2*z.dt+z.du) z.back z.dt z.x14 ((z.x18-z.x19)/2) z.x10 (z.x17+z.x15-z.x19) (z.x15-2*z.x19) (z.x4+z.x5) z.x5 z.x6 (z.x8-z.x27) z.joint z.cr z.xr z.sr):F869 z:=by
 have h:=pay ⟨10000003000,9790651988,-9398112841,3384421588,4291782581,-7171101552,-4544333489,0,1409638232,120,139567346,158883565,1883518,0,0,0,0⟩ ⟨by decide,by decide,by decide,⟨by decide,by decide,uCgw⟩⟩
 change 4763104020791296+((-279134692)*z.back+((-2819276464)*z.cr+(31209918492*z.db+(29564180600*z.dt+(15352408338*z.du+((-240)*z.joint+((-3384421588)*z.x10+((-9088666978)*z.x14+(5758637942*z.x15+((-8583565162)*z.x17+(4542449971*z.x18+((-24643291017)*z.x19+((-20000006000)*z.x4+((-19581303976)*z.x5+(18796225682*z.x6)))))))))))))))<=0
 norm_num [Line53.total,Line53.offset] at h
 linear_combination (2:ℚ)*h
theorem uAyk (z:Site74) (pay:∀ (d:Line53),ub6 .even 64 d -> 0≤d.total 64 z.db (2*z.dt+z.du) z.back z.dt z.x14 ((z.x18-z.x19)/2) z.x10 (z.x17+z.x15-z.x19) (z.x15-2*z.x19) (z.x4+z.x5) z.x5 z.x6 (z.x8-z.x27) z.joint z.cr z.xr z.sr):F870 z:=by
 have h:=pay ⟨8298956808,9790651988,-15352404537,3747763439,3928440730,-6430703689,-4551190569,0,1426177371,8893077176,139567346,470900256,200,0,0,0,0⟩ ⟨by decide,by decide,by decide,⟨by decide,by decide,uCgZ⟩⟩
 change 4772268992364544+((-279134692)*z.back+((-2852354742)*z.cr+(31950316354*z.db+(27575715974*z.dt+(15352408338*z.du+((-17786154352)*z.joint+((-3747763439)*z.x10+((-9102381138)*z.x14+(5004525918*z.x15+((-7856881460)*z.x17+(4551190369*z.x18+((-22417123665)*z.x19+((-16597913616)*z.x4+((-19581303976)*z.x5+(30704809074*z.x6)))))))))))))))<=0
 norm_num [Line53.total,Line53.offset] at h
 linear_combination (2:ℚ)*h
theorem uCL1 (z:Site74) (pay:∀ (d:Line53) (C:ℤ),udV .psi 256 d C -> 0≤d.total 256 z.db (2*z.dt+z.du) z.back z.dt z.x14 ((z.x18-z.x19)/2) z.x10 (z.x17+z.x15-z.x19) (z.x15-2*z.x19) (z.x4+z.x5) z.x5 z.x6 (z.x8-z.x27) z.joint z.cr z.xr z.sr+C*z.mix):F871 z:=by
 have h:=pay ⟨8658779960,9789476684,-12777894290,2058638848,5660659798,-7719298246,-1524769892,0,197588616,9194488871,140982461,40000000200,-3040205477,10,299493573,0,49435939⟩ (232884655) ⟨by decide,by decide,by decide,uChR⟩
 change 4786876953233920+((-281964922)*z.back+((-395177232)*z.cr+(22605414772*z.db+((-120851026404)*z.dt+(15438597292*z.du+((-18388977742)*z.joint+((-465769310)*z.mix+((-98871878)*z.sr+((-2058638848)*z.x10+((-3049539784)*z.x14+(4117276896*z.x15+((-11321319596)*z.x17+(4564975359*z.x18+((-24120848747)*z.x19+((-17317559920)*z.x4+((-19578953368)*z.x5+(25555788580*z.x6)))))))))))))))))<=0
 norm_num [Line53.total,Line53.offset] at h
 linear_combination (2:ℚ)*h
theorem uAgU (z:Site74) (pay:∀ (d:Line53),ub6 .p 64 d -> 0≤d.total 64 z.db (2*z.dt+z.du) z.back z.dt z.x14 ((z.x18-z.x19)/2) z.x10 (z.x17+z.x15-z.x19) (z.x15-2*z.x19) (z.x4+z.x5) z.x5 z.x6 (z.x8-z.x27) z.joint z.cr z.xr z.sr):F872 z:=by
 have h:=pay ⟨10895346435,9051134202,-9721303252,3979864386,4114112771,-4730348332,-2603886901,0,383192151,2694401046,0,2960,-1994534161,500994875,82253805,159902462,197635614⟩ ⟨by decide,by decide,by decide,(uAWd (P:=64) (by decide))⟩
 change 4821804491994752+((-766384302)*z.cr+(29355456888*z.db+(35396348528*z.dt+(16187954314*z.du+((-5388802092)*z.joint+((-395271228)*z.sr+((-3979864386)*z.x10+((-5207773802)*z.x14+(1232471122*z.x15+((-8228225542)*z.x17+(4097426187*z.x18+((-14790593973)*z.x19+((-21790692870)*z.x4+((-18102268404)*z.x5+(19442606504*z.x6+((-319804924)*z.xr))))))))))))))))<=0
 norm_num [Line53.total,Line53.offset] at h
 linear_combination (2:ℚ)*h
theorem uAyl (z:Site74) (pay:∀ (d:Line53),ub6 .p 128 d -> 0≤d.total 128 z.db (2*z.dt+z.du) z.back z.dt z.x14 ((z.x18-z.x19)/2) z.x10 (z.x17+z.x15-z.x19) (z.x15-2*z.x19) (z.x4+z.x5) z.x5 z.x6 (z.x8-z.x27) z.joint z.cr z.xr z.sr):F873 z:=by
 have h:=pay ⟨10895346435,9051134202,-9721303252,3979864386,4114112771,-4730348332,-2603886901,0,383192151,2694401046,0,2960,-1994534161,500994875,82253805,159902462,197635614⟩ ⟨by decide,by decide,by decide,(uAWd (P:=128) (by decide))⟩
 change 4821815020481792+((-766384302)*z.cr+(29355456888*z.db+(35396348528*z.dt+(16187954314*z.du+((-5388802092)*z.joint+((-395271228)*z.sr+((-3979864386)*z.x10+((-5207773802)*z.x14+(1232471122*z.x15+((-8228225542)*z.x17+(4097426187*z.x18+((-14790593973)*z.x19+((-21790692870)*z.x4+((-18102268404)*z.x5+(19442606504*z.x6+((-319804924)*z.xr))))))))))))))))<=0
 norm_num [Line53.total,Line53.offset] at h
 linear_combination (2:ℚ)*h
theorem uAym (z:Site74) (pay:∀ (d:Line53),ub6 .p 512 d -> 0≤d.total 512 z.db (2*z.dt+z.du) z.back z.dt z.x14 ((z.x18-z.x19)/2) z.x10 (z.x17+z.x15-z.x19) (z.x15-2*z.x19) (z.x4+z.x5) z.x5 z.x6 (z.x8-z.x27) z.joint z.cr z.xr z.sr):F874 z:=by
 have h:=pay ⟨10895346435,9051134202,-9721303252,3979864386,4114112771,-4730348332,-2603886901,0,383192151,2694401046,0,2960,-1994534161,500994875,82253805,159902462,197635614⟩ ⟨by decide,by decide,by decide,(uAWd (P:=512) (by decide))⟩
 change 4821878191404032+((-766384302)*z.cr+(29355456888*z.db+(35396348528*z.dt+(16187954314*z.du+((-5388802092)*z.joint+((-395271228)*z.sr+((-3979864386)*z.x10+((-5207773802)*z.x14+(1232471122*z.x15+((-8228225542)*z.x17+(4097426187*z.x18+((-14790593973)*z.x19+((-21790692870)*z.x4+((-18102268404)*z.x5+(19442606504*z.x6+((-319804924)*z.xr))))))))))))))))<=0
 norm_num [Line53.total,Line53.offset] at h
 linear_combination (2:ℚ)*h
theorem uAyn (z:Site74) (pay:∀ (d:Line53),ub6 .p 1024 d -> 0≤d.total 1024 z.db (2*z.dt+z.du) z.back z.dt z.x14 ((z.x18-z.x19)/2) z.x10 (z.x17+z.x15-z.x19) (z.x15-2*z.x19) (z.x4+z.x5) z.x5 z.x6 (z.x8-z.x27) z.joint z.cr z.xr z.sr):F875 z:=by
 have h:=pay ⟨10895346435,9051134202,-9721303252,3979864386,4114112771,-4730348332,-2603886901,0,383192151,2694401046,0,2960,-1994534161,500994875,82253805,159902462,197635614⟩ ⟨by decide,by decide,by decide,(uAWd (P:=1024) (by decide))⟩
 change 4821962419300352+((-766384302)*z.cr+(29355456888*z.db+(35396348528*z.dt+(16187954314*z.du+((-5388802092)*z.joint+((-395271228)*z.sr+((-3979864386)*z.x10+((-5207773802)*z.x14+(1232471122*z.x15+((-8228225542)*z.x17+(4097426187*z.x18+((-14790593973)*z.x19+((-21790692870)*z.x4+((-18102268404)*z.x5+(19442606504*z.x6+((-319804924)*z.xr))))))))))))))))<=0
 norm_num [Line53.total,Line53.offset] at h
 linear_combination (2:ℚ)*h
theorem uAAv (z:Site74) (pay:∀ (d:Line53),ub6 .g 32 d -> 0≤d.total 32 z.db (2*z.dt+z.du) z.back z.dt z.x14 ((z.x18-z.x19)/2) z.x10 (z.x17+z.x15-z.x19) (z.x15-2*z.x19) (z.x4+z.x5) z.x5 z.x6 (z.x8-z.x27) z.joint z.cr z.xr z.sr):F876 z:=by
 have h:=pay ⟨10000003000,8267581509,-9398112841,2296733890,5379470278,-7676203768,-1644257240,0,432558877,12326803876,139567346,200628253,-3026097363,10,334871661,0,187401213⟩ ⟨by decide,by decide,by decide,uChL⟩
 change 4897243179981632+((-279134692)*z.back+((-865117754)*z.cr+(23234390596*z.db+(37372729736*z.dt+(15352408336*z.du+((-24653607752)*z.joint+((-374802426)*z.sr+((-2296733890)*z.x10+((-3288514480)*z.x14+(4593466980*z.x15+((-10758940556)*z.x17+(4670354593*z.x18+((-24616229109)*z.x19+((-20000006000)*z.x4+((-16535163018)*z.x5+(18796225682*z.x6))))))))))))))))<=0
 norm_num [Line53.total,Line53.offset] at h
 linear_combination (2:ℚ)*h
theorem uAgV (z:Site74) (pay:∀ (d:Line53),ub6 .even 512 d -> 0≤d.total 512 z.db (2*z.dt+z.du) z.back z.dt z.x14 ((z.x18-z.x19)/2) z.x10 (z.x17+z.x15-z.x19) (z.x15-2*z.x19) (z.x4+z.x5) z.x5 z.x6 (z.x8-z.x27) z.joint z.cr z.xr z.sr):F877 z:=by
 have h:=pay ⟨20000003000,3000,-19999997000,4598155032,10551917396,-15150072028,-9341250206,444348993,20000000000,20000000120,632476585,200,200,0,0,0,0⟩ ⟨by decide,by decide,by decide,⟨by decide,by decide,uCgb⟩⟩
 change 4897505283145728+((-632476585)*z.back+((-20000000000)*z.cr+(29089477666*z.db+(31510811646*z.dt+(15150072428*z.du+((-20000000120)*z.joint+((-2299077516)*z.x10+((-9341250206)*z.x14+(4598154632*z.x15+((-10551917396)*z.x17+(4670625003*z.x18+((-24418851663)*z.x19+(444348993*z.x27+((-20000003000)*z.x4+((-3000)*z.x5+(19999997000*z.x6+((-444348993)*z.x8)))))))))))))))))<=0
 norm_num [Line53.total,Line53.offset] at h
 linear_combination (1:ℚ)*h
theorem uAyo (z:Site74) (pay:∀ (d:Line53),ub6 .even 2048 d -> 0≤d.total 2048 z.db (2*z.dt+z.du) z.back z.dt z.x14 ((z.x18-z.x19)/2) z.x10 (z.x17+z.x15-z.x19) (z.x15-2*z.x19) (z.x4+z.x5) z.x5 z.x6 (z.x8-z.x27) z.joint z.cr z.xr z.sr):F878 z:=by
 have h:=pay ⟨10897593541,10688242529,-9743450159,3496721552,4697488593,-8194209745,-4877720829,172668659,1562201826,120,139567346,200,668662,0,0,0,0⟩ ⟨by decide,by decide,by decide,⟨by decide,by decide,(uCga (P:=2048) (by decide))⟩⟩
 change 5113959853064192+((-279134692)*z.back+((-3124403652)*z.cr+(33137305052*z.db+(32416375308*z.dt+(16388420290*z.du+((-240)*z.joint+((-3496721552)*z.x10+((-9755441658)*z.x14+(6993442304*z.x15+((-9394977186)*z.x17+(4877052167*z.x18+((-28258913961)*z.x19+(345337318*z.x27+((-21795187082)*z.x4+((-21376485058)*z.x5+(19486900318*z.x6+((-345337318)*z.x8)))))))))))))))))<=0
 norm_num [Line53.total,Line53.offset] at h
 linear_combination (2:ℚ)*h
theorem uAyp (z:Site74) (pay:∀ (d:Line53) (C:ℤ),udV .skip 128 d C -> 0≤d.total 128 z.db (2*z.dt+z.du) z.back z.dt z.x14 ((z.x18-z.x19)/2) z.x10 (z.x17+z.x15-z.x19) (z.x15-2*z.x19) (z.x4+z.x5) z.x5 z.x6 (z.x8-z.x27) z.joint z.cr z.xr z.sr+C*z.mix):F879 z:=by
 have h:=pay ⟨10000003000,3000,-9999997000,1196261098,7112256204,-8308501302,-2186744297,0,731049730,3280605709,246275695,599480154,-2827338280,100,70067017,238762956,203509702⟩ (0) ⟨by decide,by decide,by decide,uCBM⟩
 change 5257664589416704+((-492551390)*z.back+((-1462099460)*z.cr+(23383045394*z.db+(40687172406*z.dt+(16617034604*z.du+((-6561211418)*z.joint+((-407019404)*z.sr+((-1196261098)*z.x10+((-4373488594)*z.x14+(2392490196*z.x15+((-14224512408)*z.x17+(5014082477*z.x18+((-24023575277)*z.x19+((-20000006000)*z.x4+((-6000)*z.x5+(19999994000*z.x6+((-477525912)*z.xr)))))))))))))))))<=0
 norm_num [Line53.total,Line53.offset] at h
 linear_combination (2:ℚ)*h
theorem uCL2 (z:Site74) (pay:∀ (d:Line53),ub6 .even 32 d -> 0≤d.total 32 z.db (2*z.dt+z.du) z.back z.dt z.x14 ((z.x18-z.x19)/2) z.x10 (z.x17+z.x15-z.x19) (z.x15-2*z.x19) (z.x4+z.x5) z.x5 z.x6 (z.x8-z.x27) z.joint z.cr z.xr z.sr):F880 z:=by
 have h:=pay ⟨33329659264,10980515155,-21632463749,6114180757,4702073118,-6131975375,-6149775033,-298143942,1483303212,6102309341,0,676682936,8000,0,0,0,0⟩ ⟨by decide,by decide,by decide,⟨by decide,by decide,uCRE⟩⟩
 change 6448498116395008+((-2966606424)*z.cr+(46160419330*z.db+(36470304158*z.dt+(21036219866*z.du+((-12204618682)*z.joint+((-6114180757)*z.x10+((-12299550066)*z.x14+(2859804514*z.x15+((-9404146236)*z.x17+(6149767033*z.x18+((-21273522297)*z.x19+((-596287884)*z.x27+((-66659318528)*z.x4+((-21961030310)*z.x5+(43264927498*z.x6+(596287884*z.x8))))))))))))))))<=0
 norm_num [Line53.total,Line53.offset] at h
 linear_combination (2:ℚ)*h
theorem u2E (z:Site74) (pay:∀ (d:Line53),ub6 .g 32 d -> 0≤d.total 32 z.db (2*z.dt+z.du) z.back z.dt z.x14 ((z.x18-z.x19)/2) z.x10 (z.x17+z.x15-z.x19) (z.x15-2*z.x19) (z.x4+z.x5) z.x5 z.x6 (z.x8-z.x27) z.joint z.cr z.xr z.sr):F881 z:=by
 have h:=pay ⟨12274767480,8158260031,-23060216746,5091863207,6438250526,-5137679725,-3066378344,94070585,195221372,1152035274,0,960,-3459533873,2120,360315922,23459155,216432761⟩ ⟨by decide,by decide,by decide,uDCE⟩
 change 6842937989072000+((-390442744)*z.cr+(39376710568*z.db+(52864195456*z.dt+(23060227466*z.du+((-2304070548)*z.joint+((-432865522)*z.sr+((-5091863207)*z.x10+((-6132756688)*z.x14+((-2601141602)*z.x15+((-12876501052)*z.x17+(6525910097*z.x18+((-14200127945)*z.x19+(188141170*z.x27+((-24549534960)*z.x4+((-16316520062)*z.x5+(46120433492*z.x6+((-188141170)*z.x8+((-46918310)*z.xr))))))))))))))))))<=0
 norm_num [Line53.total,Line53.offset] at h
 linear_combination (2:ℚ)*h
theorem uAgW (z:Site74) (pay:∀ (d:Line53),ub6 .f 32 d -> 0≤d.total 32 z.db (2*z.dt+z.du) z.back z.dt z.x14 ((z.x18-z.x19)/2) z.x10 (z.x17+z.x15-z.x19) (z.x15-2*z.x19) (z.x4+z.x5) z.x5 z.x6 (z.x8-z.x27) z.joint z.cr z.xr z.sr):F882 z:=by
 have h:=pay ⟨12044541781,7950727979,-23277198969,5035204393,6675265067,-7004502759,-2195712229,0,1790188599,3171521661,0,746595080,-4438470620,2120,363706269,0,99454923⟩ ⟨by decide,by decide,by decide,uDCB⟩
 change 6956468192274240+((-3580377198)*z.cr+(37882772164*z.db+(52814603196*z.dt+(23420938920*z.du+((-6343043322)*z.joint+((-198909846)*z.sr+((-5035204393)*z.x10+((-4391424458)*z.x14+(658475384*z.x15+((-13350530134)*z.x17+(6634180729*z.x18+((-21301661631)*z.x19+((-24089083562)*z.x4+((-15901455958)*z.x5+(46554397938*z.x6)))))))))))))))<=0
 norm_num [Line53.total,Line53.offset] at h
 linear_combination (2:ℚ)*h
theorem uAgX (z:Site74) (pay:∀ (d:Line53),ub6 .p 128 d -> 0≤d.total 128 z.db (2*z.dt+z.du) z.back z.dt z.x14 ((z.x18-z.x19)/2) z.x10 (z.x17+z.x15-z.x19) (z.x15-2*z.x19) (z.x4+z.x5) z.x5 z.x6 (z.x8-z.x27) z.joint z.cr z.xr z.sr):F883 z:=by
 have h:=pay ⟨30000003000,17654439558,-27686573758,6678901266,15995940347,-22674825613,-5658032266,0,1346192221,5000,476659045,706405376,-7752431604,100,323664057,532872265,809860763⟩ ⟨by decide,by decide,by decide,uCgP⟩
 change 7030986710473856+((-476659045)*z.back+((-1346192221)*z.cr+(35011775145*z.db+(54274780555*z.dt+(22674841613*z.du+((-5000)*z.joint+((-809860763)*z.sr+((-3339450633)*z.x10+((-5658032266)*z.x14+(6678885266*z.x15+((-15995940347)*z.x17+(6705231885*z.x18+((-36058942764)*z.x19+((-30000003000)*z.x4+((-17654439558)*z.x5+(27686573758*z.x6+((-532872265)*z.xr)))))))))))))))))<=0
 norm_num [Line53.total,Line53.offset] at h
 linear_combination (1:ℚ)*h
theorem uAyq (z:Site74) (pay:∀ (d:Line53),ub6 .p 32 d -> 0≤d.total 32 z.db (2*z.dt+z.du) z.back z.dt z.x14 ((z.x18-z.x19)/2) z.x10 (z.x17+z.x15-z.x19) (z.x15-2*z.x19) (z.x4+z.x5) z.x5 z.x6 (z.x8-z.x27) z.joint z.cr z.xr z.sr):F884 z:=by
 have h:=pay ⟨14072809312,9990687148,-23887214711,5840446282,6378281561,-3434276745,-3599992132,0,364867523,213579947,0,463051179,-3330401495,2120,261139767,112097999,324925093⟩ ⟨by decide,by decide,by decide,uDCI⟩
 change 7267061140770240+((-729735046)*z.cr+(43318332514*z.db+(52579285514*z.dt+(24437455686*z.du+((-427159894)*z.joint+((-649850186)*z.sr+((-5840446282)*z.x10+((-7199984264)*z.x14+((-5888009632)*z.x15+((-12756563122)*z.x17+(6930391507*z.x18+((-7910935365)*z.x19+((-28145618624)*z.x4+((-19981374296)*z.x5+(47774429422*z.x6+((-224195998)*z.xr))))))))))))))))<=0
 norm_num [Line53.total,Line53.offset] at h
 linear_combination (2:ℚ)*h
theorem uAgY (z:Site74) (pay:∀ (d:Line53),ub6 .p 32 d -> 0≤d.total 32 z.db (2*z.dt+z.du) z.back z.dt z.x14 ((z.x18-z.x19)/2) z.x10 (z.x17+z.x15-z.x19) (z.x15-2*z.x19) (z.x4+z.x5) z.x5 z.x6 (z.x8-z.x27) z.joint z.cr z.xr z.sr):F885 z:=by
 have h:=pay ⟨21154794155,5577398577,-24570021570,6091435566,6193592719,-3125109000,-3668396288,0,321572142,5000,0,6000,-3268964386,1482053253,267738187,50818005,340927270⟩ ⟨by decide,by decide,by decide,uCgo⟩
 change 7274367041344192+((-643144284)*z.cr+(44089720278*z.db+(54190482002*z.dt+(24570056570*z.du+((-10000)*z.joint+((-681854540)*z.sr+((-6091435566)*z.x10+((-7336792576)*z.x14+((-6136967438)*z.x15+((-12387185438)*z.x17+(5455307421*z.x18+((-5568557983)*z.x19+((-42309588310)*z.x4+((-11154797154)*z.x5+(49140043140*z.x6+((-101636010)*z.xr))))))))))))))))<=0
 norm_num [Line53.total,Line53.offset] at h
 linear_combination (2:ℚ)*h
theorem uAT4 (z:Site74) (pay:∀ (d:Line53),ub6 .g 256 d -> 0≤d.total 256 z.db (2*z.dt+z.du) z.back z.dt z.x14 ((z.x18-z.x19)/2) z.x10 (z.x17+z.x15-z.x19) (z.x15-2*z.x19) (z.x4+z.x5) z.x5 z.x6 (z.x8-z.x27) z.joint z.cr z.xr z.sr):F886 z:=by
 have h:=pay ⟨31203934204,15601968602,-24570021570,5381490481,6903537804,-12285012285,-3338924790,0,230528927,8084015582,0,100000006000,-3639736110,16012,350090408,0,248820053⟩ ⟨by decide,by decide,by decide,uDBH⟩
 change 7317835578167296+((-461057854)*z.cr+(42010887112*z.db+((-343730684832)*z.dt+(24570056570*z.du+((-16168031164)*z.joint+((-497640106)*z.sr+((-5381490481)*z.x10+((-6677849580)*z.x14+(10762948962*z.x15+((-13807075608)*z.x17+(6978644888*z.x18+((-42311618420)*z.x19+((-62407868408)*z.x4+((-31203937204)*z.x5+(49140043140*z.x6)))))))))))))))<=0
 norm_num [Line53.total,Line53.offset] at h
 linear_combination (2:ℚ)*h
theorem uCL3 (z:Site74) (pay:∀ (d:Line53),ub6 .g 128 d -> 0≤d.total 128 z.db (2*z.dt+z.du) z.back z.dt z.x14 ((z.x18-z.x19)/2) z.x10 (z.x17+z.x15-z.x19) (z.x15-2*z.x19) (z.x4+z.x5) z.x5 z.x6 (z.x8-z.x27) z.joint z.cr z.xr z.sr):F887 z:=by
 have h:=pay ⟨31203934204,15601968602,-24570021570,5432177391,6852850894,-4430800756,-3337834626,0,300611302,16715818041,0,100000006000,-3691263584,100,363242458,0,248699972⟩ ⟨by decide,by decide,by decide,uDBG⟩
 change 7370636674718208+((-601222604)*z.cr+(42110080604*z.db+((-343829878324)*z.dt+(24570056570*z.du+((-33431636082)*z.joint+((-497399944)*z.sr+((-5432177391)*z.x10+((-6675669252)*z.x14+((-4844100276)*z.x15+((-13705701788)*z.x17+(7029098110*z.x18+((-11046599346)*z.x19+((-62407868408)*z.x4+((-31203937204)*z.x5+(49140043140*z.x6)))))))))))))))<=0
 norm_num [Line53.total,Line53.offset] at h
 linear_combination (2:ℚ)*h
theorem uAgZ (z:Site74) (pay:∀ (d:Line53),ub6 .g 128 d -> 0≤d.total 128 z.db (2*z.dt+z.du) z.back z.dt z.x14 ((z.x18-z.x19)/2) z.x10 (z.x17+z.x15-z.x19) (z.x15-2*z.x19) (z.x4+z.x5) z.x5 z.x6 (z.x8-z.x27) z.joint z.cr z.xr z.sr):F888 z:=by
 have h:=pay ⟨21875003000,5937503000,-24999997000,5541254825,6958745575,-12500000000,-3429088624,0,242732653,16411862820,0,200,-3669129847,10,345992010,0,253906890⟩ ⟨by decide,by decide,by decide,(uA2k (P:=128) (by decide))⟩
 change 7443110105401856+((-485465306)*z.cr+(42940687698*z.db+(57059314702*z.dt+(25000000800*z.du+((-32823725640)*z.joint+((-507813780)*z.sr+((-5541254825)*z.x10+((-6858177248)*z.x14+(11082508850*z.x15+((-13917491150)*z.x17+(7098218461*z.x18+((-43180727311)*z.x19+((-43750006000)*z.x4+((-11875006000)*z.x5+(49999994000*z.x6)))))))))))))))<=0
 norm_num [Line53.total,Line53.offset] at h
 linear_combination (2:ℚ)*h
end ProximityPrize.SubmissionBinaryLower.uga.Frame
