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
theorem uAgK (z:Site74) (pay:∀ (d:Line53),ub6 .f 256 d → 0≤d.total 256 z.db (2*z.dt+z.du) z.back z.dt z.x14 ((z.x18-z.x19)/2) z.x10 (z.x17+z.x15-z.x19) (z.x15-2*z.x19) (z.x4+z.x5) z.x5 z.x6 (z.x8-z.x27) z.joint z.cr z.xr z.sr):F836 z:=by
 have h:=pay ⟨5377524355,4688302098,-4494790355,1685645624,2000109753,-1225241017,-628599599,0,642997997,120,0,200,-1471312558,10,99912358,0,35722111⟩ ⟨by decide,by decide,by decide,(uAjm (P:=256) (by decide))⟩
 change 2201968645065728+((-1285995994)*z.cr+(12000001200*z.db+(17486041016*z.dt+(7371510754*z.du+((-240)*z.joint+((-71444222)*z.sr+((-1685645624)*z.x10+((-1257199198)*z.x14+((-1549737472)*z.x15+((-4000219506)*z.x17+(2099912147*z.x18+((-3000656709)*z.x19+((-10755048710)*z.x4+((-9376604196)*z.x5+(8989580710*z.x6)))))))))))))))≤0
 norm_num [Line53.total,Line53.offset] at h
 linear_combination (2:ℚ)*h
theorem uAyY (z:Site74) (pay:∀ (d:Line53),ub6 .f 512 d → 0≤d.total 512 z.db (2*z.dt+z.du) z.back z.dt z.x14 ((z.x18-z.x19)/2) z.x10 (z.x17+z.x15-z.x19) (z.x15-2*z.x19) (z.x4+z.x5) z.x5 z.x6 (z.x8-z.x27) z.joint z.cr z.xr z.sr):F837 z:=by
 have h:=pay ⟨5377524355,4688302098,-4494790355,1685645624,2000109753,-1225241017,-628599599,0,642997997,120,0,200,-1471312558,10,99912358,0,35722111⟩ ⟨by decide,by decide,by decide,(uAjm (P:=512) (by decide))⟩
 change 2202019800193024+((-1285995994)*z.cr+(12000001200*z.db+(17486041016*z.dt+(7371510754*z.du+((-240)*z.joint+((-71444222)*z.sr+((-1685645624)*z.x10+((-1257199198)*z.x14+((-1549737472)*z.x15+((-4000219506)*z.x17+(2099912147*z.x18+((-3000656709)*z.x19+((-10755048710)*z.x4+((-9376604196)*z.x5+(8989580710*z.x6)))))))))))))))≤0
 norm_num [Line53.total,Line53.offset] at h
 linear_combination (2:ℚ)*h
theorem uCLr (z:Site74) (pay:∀ (d:Line53),ub6 .a 32 d → 0≤d.total 32 z.db (2*z.dt+z.du) z.back z.dt z.x14 ((z.x18-z.x19)/2) z.x10 (z.x17+z.x15-z.x19) (z.x15-2*z.x19) (z.x4+z.x5) z.x5 z.x6 (z.x8-z.x27) z.joint z.cr z.xr z.sr):F838 z:=by
 have h:=pay ⟨5548128364,4773474819,-4592918645,1879380069,1879380069,-1586109066,-361883794,161005149,1206736997,5000,0,6000,-1782827109,579233858,83687178,0,96538960⟩ ⟨by decide,by decide,by decide,uCgW⟩
 change 2248897735803520+((-2413473994)*z.cr+(12000048002*z.db+(18070009102*z.dt+(7517520276*z.du+((-10000)*z.joint+((-193077920)*z.sr+((-1879380069)*z.x10+((-723767588)*z.x14+((-586542006)*z.x15+((-3758760138)*z.x17+(1565477045*z.x18+((-4151153171)*z.x19+(322010298*z.x27+((-11096256728)*z.x4+((-9546949638)*z.x5+(9185837290*z.x6+((-322010298)*z.x8)))))))))))))))))≤0
 norm_num [Line53.total,Line53.offset] at h
 linear_combination (2:ℚ)*h
theorem uCLs (z:Site74) (pay:∀ (d:Line53),ub6 .even 128 d → 0≤d.total 128 z.db (2*z.dt+z.du) z.back z.dt z.x14 ((z.x18-z.x19)/2) z.x10 (z.x17+z.x15-z.x19) (z.x15-2*z.x19) (z.x4+z.x5) z.x5 z.x6 (z.x8-z.x27) z.joint z.cr z.xr z.sr):F839 z:=by
 have h:=pay ⟨9170945234,4130241303,-6155168893,2475753207,1788544950,-584855471,-2430304100,-181801621,596326042,5000,0,1800000006000,6000,0,0,0,0⟩ ⟨by decide,by decide,by decide,⟨by decide,by decide,uCRF⟩⟩
 change 2548352260505600+((-1192652084)*z.cr+(18340710928*z.db+((-7184953556156)*z.dt+(8164993072*z.du+((-10000)*z.joint+((-2475753207)*z.x10+((-4860608200)*z.x14+((-2407378958)*z.x15+((-3577089900)*z.x17+(2430298100*z.x18+((-1192630084)*z.x19+((-363603242)*z.x27+((-18341890468)*z.x4+((-8260482606)*z.x5+(12310337786*z.x6+(363603242*z.x8))))))))))))))))≤0
 norm_num [Line53.total,Line53.offset] at h
 linear_combination (2:ℚ)*h
theorem uCLt (z:Site74) (pay:∀ (d:Line53),ub6 .even 256 d → 0≤d.total 256 z.db (2*z.dt+z.du) z.back z.dt z.x14 ((z.x18-z.x19)/2) z.x10 (z.x17+z.x15-z.x19) (z.x15-2*z.x19) (z.x4+z.x5) z.x5 z.x6 (z.x8-z.x27) z.joint z.cr z.xr z.sr):F839 z:=by
 have h:=pay ⟨9170945234,4130241303,-6155168893,2475753207,1788544950,-584855471,-2430304100,-181801621,596326042,5000,0,1800000006000,6000,0,0,0,0⟩ ⟨by decide,by decide,by decide,⟨by decide,by decide,uCRG⟩⟩
 change 2548352260505600+((-1192652084)*z.cr+(18340710928*z.db+((-7184953556156)*z.dt+(8164993072*z.du+((-10000)*z.joint+((-2475753207)*z.x10+((-4860608200)*z.x14+((-2407378958)*z.x15+((-3577089900)*z.x17+(2430298100*z.x18+((-1192630084)*z.x19+((-363603242)*z.x27+((-18341890468)*z.x4+((-8260482606)*z.x5+(12310337786*z.x6+(363603242*z.x8))))))))))))))))≤0
 norm_num [Line53.total,Line53.offset] at h
 linear_combination (2:ℚ)*h
theorem uCLu (z:Site74) (pay:∀ (d:Line53),ub6 .even 512 d → 0≤d.total 512 z.db (2*z.dt+z.du) z.back z.dt z.x14 ((z.x18-z.x19)/2) z.x10 (z.x17+z.x15-z.x19) (z.x15-2*z.x19) (z.x4+z.x5) z.x5 z.x6 (z.x8-z.x27) z.joint z.cr z.xr z.sr):F839 z:=by
 have h:=pay ⟨9170945234,4130241303,-6155168893,2475753207,1788544950,-584855471,-2430304100,-181801621,596326042,5000,0,1800000006000,6000,0,0,0,0⟩ ⟨by decide,by decide,by decide,⟨by decide,by decide,uCRH⟩⟩
 change 2548352260505600+((-1192652084)*z.cr+(18340710928*z.db+((-7184953556156)*z.dt+(8164993072*z.du+((-10000)*z.joint+((-2475753207)*z.x10+((-4860608200)*z.x14+((-2407378958)*z.x15+((-3577089900)*z.x17+(2430298100*z.x18+((-1192630084)*z.x19+((-363603242)*z.x27+((-18341890468)*z.x4+((-8260482606)*z.x5+(12310337786*z.x6+(363603242*z.x8))))))))))))))))≤0
 norm_num [Line53.total,Line53.offset] at h
 linear_combination (2:ℚ)*h
theorem uAyZ (z:Site74) (pay:∀ (d:Line53),ub6 .even 1024 d → 0≤d.total 1024 z.db (2*z.dt+z.du) z.back z.dt z.x14 ((z.x18-z.x19)/2) z.x10 (z.x17+z.x15-z.x19) (z.x15-2*z.x19) (z.x4+z.x5) z.x5 z.x6 (z.x8-z.x27) z.joint z.cr z.xr z.sr):F840 z:=by
 have h:=pay ⟨7114500519,5556563966,-5346388494,2499867070,1875515905,-3127882890,-2499249947,0,623132920,5000,0,6000,6000,0,0,0,0⟩ ⟨by decide,by decide,by decide,⟨by decide,by decide,uCgd⟩⟩
 change 2620647220969472+((-1246265840)*z.cr+(18748999984*z.db+(16254039816*z.dt+(8750765950*z.du+((-10000)*z.joint+((-2499867070)*z.x10+((-4998499894)*z.x14+(2504733970*z.x15+((-3751031810)*z.x17+(2499243947*z.x18+((-11259743697)*z.x19+((-14229001038)*z.x4+((-11113127932)*z.x5+(10692776988*z.x6))))))))))))))≤0
 norm_num [Line53.total,Line53.offset] at h
 linear_combination (2:ℚ)*h
theorem uAya (z:Site74) (pay:∀ (d:Line53),ub6 .even 256 d → 0≤d.total 256 z.db (2*z.dt+z.du) z.back z.dt z.x14 ((z.x18-z.x19)/2) z.x10 (z.x17+z.x15-z.x19) (z.x15-2*z.x19) (z.x4+z.x5) z.x5 z.x6 (z.x8-z.x27) z.joint z.cr z.xr z.sr):F841 z:=by
 have h:=pay ⟨7133957697,5566291351,-5355747953,2519177770,1863849177,-642340097,-2506189075,0,629351603,120,0,200,200,0,0,0,0⟩ ⟨by decide,by decide,by decide,⟨by decide,by decide,uCgc⟩⟩
 change 2627929505792000+((-1258703206)*z.cr+(18816787584*z.db+(16247427192*z.dt+(8766053894*z.du+((-240)*z.joint+((-2519177770)*z.x10+((-5012378150)*z.x14+((-2443018160)*z.x15+((-3727698354)*z.x17+(2506188875*z.x18+((-1347850909)*z.x19+((-14267915394)*z.x4+((-11132582702)*z.x5+(10711495906*z.x6))))))))))))))≤0
 norm_num [Line53.total,Line53.offset] at h
 linear_combination (2:ℚ)*h
theorem uAyb (z:Site74) (pay:∀ (d:Line53),ub6 .p 16 d → 0≤d.total 16 z.db (2*z.dt+z.du) z.back z.dt z.x14 ((z.x18-z.x19)/2) z.x10 (z.x17+z.x15-z.x19) (z.x15-2*z.x19) (z.x4+z.x5) z.x5 z.x6 (z.x8-z.x27) z.joint z.cr z.xr z.sr):F842 z:=by
 have h:=pay ⟨5944339829,5944339829,-5395520094,1905129942,2625802761,-1413420126,-1290702487,227329968,333246026,5000,36952774,252056128,-1431196006,100,153868385,0,135954744⟩ ⟨by decide,by decide,by decide,uCgO⟩
 change 2854122357984288+((-73905548)*z.back+((-666492052)*z.cr+(15453530264*z.db+(19785706848*z.dt+(9061865406*z.du+((-10000)*z.joint+((-271909488)*z.sr+((-1905129942)*z.x10+((-2581404974)*z.x14+((-2424765270)*z.x15+((-5251605522)*z.x17+(2721898393*z.x18+((-3123973375)*z.x19+(454659936*z.x27+((-11888679658)*z.x4+((-11888679658)*z.x5+(10791040188*z.x6+((-454659936)*z.x8))))))))))))))))))≤0
 norm_num [Line53.total,Line53.offset] at h
 linear_combination (2:ℚ)*h
theorem uAgL (z:Site74) (pay:∀ (d:Line53),ub6 .p 64 d → 0≤d.total 64 z.db (2*z.dt+z.du) z.back z.dt z.x14 ((z.x18-z.x19)/2) z.x10 (z.x17+z.x15-z.x19) (z.x15-2*z.x19) (z.x4+z.x5) z.x5 z.x6 (z.x8-z.x27) z.joint z.cr z.xr z.sr):F843 z:=by
 have h:=pay ⟨11569623253,784813127,-10210967464,2498004044,2607481588,-5105485232,-1797455892,0,316535647,7402002839,0,50000000200,-1103804826,101663167,18848923,73186942,134808085⟩ ⟨by decide,by decide,by decide,uCRf⟩
 change 3042194771299712+((-633071294)*z.cr+(18801891136*z.db+((-177958006880)*z.dt+(10210971264*z.du+((-14804005678)*z.joint+((-269616170)*z.sr+((-2498004044)*z.x10+((-3594911784)*z.x14+(4996007288*z.x15+((-5214963176)*z.x17+(2799597551*z.x18+((-18006575303)*z.x19+((-23139246506)*z.x4+((-1569626254)*z.x5+(20421934928*z.x6+((-146373884)*z.xr))))))))))))))))≤0
 norm_num [Line53.total,Line53.offset] at h
 linear_combination (2:ℚ)*h
theorem uCLv (z:Site74) (pay:∀ (d:Line53),ub6 .f 64 d → 0≤d.total 64 z.db (2*z.dt+z.du) z.back z.dt z.x14 ((z.x18-z.x19)/2) z.x10 (z.x17+z.x15-z.x19) (z.x15-2*z.x19) (z.x4+z.x5) z.x5 z.x6 (z.x8-z.x27) z.joint z.cr z.xr z.sr):F844 z:=by
 have h:=pay ⟨11569623253,784813127,-10210967464,2379629865,2725855767,-5105485232,-986428309,0,884747110,6667260352,0,50000000200,-1923385771,10,112201864,0,49152617⟩ ⟨by decide,by decide,by decide,uCRe⟩
 change 3051175570588672+((-1769494220)*z.cr+(16943087612*z.db+((-176099203356)*z.dt+(10210971264*z.du+((-13334520704)*z.joint+((-98305234)*z.sr+((-2379629865)*z.x10+((-1972856618)*z.x14+(4759258930*z.x15+((-5451711534)*z.x17+(2909814070*z.x18+((-17880043464)*z.x19+((-23139246506)*z.x4+((-1569626254)*z.x5+(20421934928*z.x6)))))))))))))))≤0
 norm_num [Line53.total,Line53.offset] at h
 linear_combination (2:ℚ)*h
theorem uAgM (z:Site74) (pay:∀ (d:Line53),ub6 .p 32 d → 0≤d.total 32 z.db (2*z.dt+z.du) z.back z.dt z.x14 ((z.x18-z.x19)/2) z.x10 (z.x17+z.x15-z.x19) (z.x15-2*z.x19) (z.x4+z.x5) z.x5 z.x6 (z.x8-z.x27) z.joint z.cr z.xr z.sr):F845 z:=by
 have h:=pay ⟨11603378527,801690764,-10210967464,2589478744,2516006888,-5105485232,-1718838845,0,318592034,6996732661,0,20000000200,-1225842646,316709592,85007750,19747575,137761520⟩ ⟨by decide,by decide,by decide,uCgp⟩
 change 3087727779602816+((-637184068)*z.cr+(18827606442*z.db+((-57983722186)*z.dt+(10210971264*z.du+((-13993465322)*z.joint+((-275523040)*z.sr+((-2589478744)*z.x10+((-3437677690)*z.x14+(5178956688*z.x15+((-5032013776)*z.x17+(2627971899*z.x18+((-18017899051)*z.x19+((-23206757054)*z.x4+((-1603381528)*z.x5+(20421934928*z.x6+((-39495150)*z.xr))))))))))))))))≤0
 norm_num [Line53.total,Line53.offset] at h
 linear_combination (2:ℚ)*h
theorem uAyc (z:Site74) (pay:∀ (d:Line53),ub6 .even 512 d → 0≤d.total 512 z.db (2*z.dt+z.du) z.back z.dt z.x14 ((z.x18-z.x19)/2) z.x10 (z.x17+z.x15-z.x19) (z.x15-2*z.x19) (z.x4+z.x5) z.x5 z.x6 (z.x8-z.x27) z.joint z.cr z.xr z.sr):F846 z:=by
 have h:=pay ⟨5366206415,3000,-6332539600,1392582201,3482726670,-4875308471,-3024158158,0,1173007845,40000000120,205723773,213138988,200,0,0,0,0⟩ ⟨by decide,by decide,by decide,⟨by decide,by decide,uCgz⟩⟩
 change 3171059454967808+((-411447546)*z.back+((-2346015690)*z.cr+(18584098460*z.db+(19565816556*z.dt+(9750617742*z.du+((-80000000240)*z.joint+((-1392582201)*z.x10+((-6048316316)*z.x14+(2785163602*z.x15+((-6965453340)*z.x17+(3024157958*z.x18+((-15559938502)*z.x19+((-10732412830)*z.x4+((-6000)*z.x5+(12665079200*z.x6)))))))))))))))≤0
 norm_num [Line53.total,Line53.offset] at h
 linear_combination (2:ℚ)*h
theorem uAT1 (z:Site74) (pay:∀ (d:Line53),ub6 .f 32 d → 0≤d.total 32 z.db (2*z.dt+z.du) z.back z.dt z.x14 ((z.x18-z.x19)/2) z.x10 (z.x17+z.x15-z.x19) (z.x15-2*z.x19) (z.x4+z.x5) z.x5 z.x6 (z.x8-z.x27) z.joint z.cr z.xr z.sr):F847 z:=by
 have h:=pay ⟨11601606892,799835369,-10142051567,2499618374,2571409309,6642918915,-1117701023,785945816,682660580,120,0,200,-1919878594,10,195527790,0,37925588⟩ ⟨by decide,by decide,by decide,uCgn⟩
 change 3185145598253952+((-1365321160)*z.cr+(17376694160*z.db+(23191526504*z.dt+(10142055366*z.du+((-240)*z.joint+((-75851176)*z.sr+((-2499618374)*z.x10+((-2235402046)*z.x14+((-18428656448)*z.x15+((-5142818618)*z.x17+(3037579607*z.x18+(28676914671*z.x19+(1571891632*z.x27+((-23203213784)*z.x4+((-1599670738)*z.x5+(20284103134*z.x6+((-1571891632)*z.x8)))))))))))))))))≤0
 norm_num [Line53.total,Line53.offset] at h
 linear_combination (2:ℚ)*h
theorem uAT2 (z:Site74) (pay:∀ (d:Line53) (C:ℤ),udV .aux 16 d C → 0≤d.total 16 z.db (2*z.dt+z.du) z.back z.dt z.x14 ((z.x18-z.x19)/2) z.x10 (z.x17+z.x15-z.x19) (z.x15-2*z.x19) (z.x4+z.x5) z.x5 z.x6 (z.x8-z.x27) z.joint z.cr z.xr z.sr+C*z.mix):F848 z:=by
 have h:=pay ⟨3592193596,3592193596,-9999999700,2576237525,2886862715,-5025968972,-1015955791,0,1238394327,6896875887,0,0,-2279354613,633772968,112256041,0,27322006⟩ (105628828) ⟨by decide,by decide,by decide,uB7s⟩
 change 3455386994378016+((-2476788654)*z.cr+(18110587112*z.db+(25594214808*z.dt+(10926200480*z.du+((-13793751774)*z.joint+((-211257656)*z.mix+((-54644012)*z.sr+((-2576237525)*z.x10+((-2031911582)*z.x14+(4278212514*z.x15+((-5773725430)*z.x17+(2661537436*z.x18+((-16991687894)*z.x19+((-7184387192)*z.x4+((-7184387192)*z.x5+(19999999400*z.x6))))))))))))))))≤0
 norm_num [Line53.total,Line53.offset] at h
 linear_combination (2:ℚ)*h
theorem uAyd (z:Site74) (pay:∀ (d:Line53),ub6 .even 256 d → 0≤d.total 256 z.db (2*z.dt+z.du) z.back z.dt z.x14 ((z.x18-z.x19)/2) z.x10 (z.x17+z.x15-z.x19) (z.x15-2*z.x19) (z.x4+z.x5) z.x5 z.x6 (z.x8-z.x27) z.joint z.cr z.xr z.sr):F849 z:=by
 have h:=pay ⟨13178993633,9279409746,-23098862985,6264242074,5285194778,-1845690659,-6709631641,193488184,1701811832,0,38243561,960,118381417,0,0,0,0⟩ ⟨by decide,by decide,by decide,⟨by decide,by decide,(uDCA (P:=256) (by decide))⟩⟩
 change 3455713397440512+((-38243561)*z.back+((-1701811832)*z.cr+(24523310567*z.db+(21674434921*z.dt+(11549436852*z.du+((-3132121037)*z.x10+((-6709631641)*z.x14+((-3439504119)*z.x15+((-5285194778)*z.x17+(3295625112*z.x18+((-1701811652)*z.x19+(193488184*z.x27+((-13178993633)*z.x4+((-9279409746)*z.x5+(23098862985*z.x6+((-193488184)*z.x8))))))))))))))))≤0
 norm_num [Line53.total,Line53.offset] at h
 linear_combination (1:ℚ)*h
theorem uAgN (z:Site74) (pay:∀ (d:Line53),ub6 .f 16 d → 0≤d.total 16 z.db (2*z.dt+z.du) z.back z.dt z.x14 ((z.x18-z.x19)/2) z.x10 (z.x17+z.x15-z.x19) (z.x15-2*z.x19) (z.x4+z.x5) z.x5 z.x6 (z.x8-z.x27) z.joint z.cr z.xr z.sr):F850 z:=by
 have h:=pay ⟨8665986809,7729226918,-7259613170,2234746599,3763566188,-5998296786,-1233505709,0,988963578,3848003699,109129969,865469566,-2368878315,100,180152921,0,54942421⟩ ⟨by decide,by decide,by decide,uChV⟩
 change 3777379195243296+((-218259938)*z.back+((-1977927156)*z.cr+(18933130190*z.db+(25591493842*z.dt+(11996625574*z.du+((-7696007398)*z.joint+((-109884842)*z.sr+((-2234746599)*z.x10+((-2467011418)*z.x14+(4469461196*z.x15+((-7527132376)*z.x17+(3602383924*z.x18+((-20068438692)*z.x19+((-17331973618)*z.x4+((-15458453836)*z.x5+(14519226340*z.x6))))))))))))))))≤0
 norm_num [Line53.total,Line53.offset] at h
 linear_combination (2:ℚ)*h
theorem uCLw (z:Site74) (pay:∀ (d:Line53),ub6 .p 64 d → 0≤d.total 64 z.db (2*z.dt+z.du) z.back z.dt z.x14 ((z.x18-z.x19)/2) z.x10 (z.x17+z.x15-z.x19) (z.x15-2*z.x19) (z.x4+z.x5) z.x5 z.x6 (z.x8-z.x27) z.joint z.cr z.xr z.sr):F851 z:=by
 have h:=pay ⟨7284744809,3000,-13145795054,2862786722,3876555665,-6739341987,-2124628569,169855725,230870481,120,52013241,200,-1620938111,19207723139,44860150,66241922,220116717⟩ ⟨by decide,by decide,by decide,uD1j⟩
 change 3927517069146880+((-104026482)*z.back+((-461740962)*z.cr+(23453515356*z.db+(30461222940*z.dt+(13478684774*z.du+((-240)*z.joint+((-440233434)*z.sr+((-2862786722)*z.x10+((-4249257138)*z.x14+(5725572644*z.x15+((-7753111330)*z.x17+((-15462156459)*z.x18+((-3742100159)*z.x19+(339711450*z.x27+((-14569489618)*z.x4+((-6000)*z.x5+(26291590108*z.x6+((-339711450)*z.x8+((-132483844)*z.xr)))))))))))))))))))≤0
 norm_num [Line53.total,Line53.offset] at h
 linear_combination (2:ℚ)*h
theorem uAye (z:Site74) (pay:∀ (d:Line53),ub6 .g 128 d → 0≤d.total 128 z.db (2*z.dt+z.du) z.back z.dt z.x14 ((z.x18-z.x19)/2) z.x10 (z.x17+z.x15-z.x19) (z.x15-2*z.x19) (z.x4+z.x5) z.x5 z.x6 (z.x8-z.x27) z.joint z.cr z.xr z.sr):F852 z:=by
 have h:=pay ⟨27444720445,8722361722,-13484026484,2997079796,3744950946,-6742014742,-1794504737,0,77465158,5000,0,100000006000,-1987180700,100,180212364,9358548,137584622⟩ ⟨by decide,by decide,by decide,uDBJ⟩
 change 3965430723152896+((-154930316)*z.cr+(23067230550*z.db+((-369131008614)*z.dt+(13484061484*z.du+((-10000)*z.joint+((-275169244)*z.sr+((-2997079796)*z.x10+((-3589009474)*z.x14+(5994127592*z.x15+((-7489901892)*z.x17+(3781685337*z.x18+((-23259842413)*z.x19+((-54889440890)*z.x4+((-17444723444)*z.x5+(26968052968*z.x6+((-18717096)*z.xr))))))))))))))))≤0
 norm_num [Line53.total,Line53.offset] at h
 linear_combination (2:ℚ)*h
theorem uCLx (z:Site74) (pay:∀ (d:Line53),ub6 .g 128 d → 0≤d.total 128 z.db (2*z.dt+z.du) z.back z.dt z.x14 ((z.x18-z.x19)/2) z.x10 (z.x17+z.x15-z.x19) (z.x15-2*z.x19) (z.x4+z.x5) z.x5 z.x6 (z.x8-z.x27) z.joint z.cr z.xr z.sr):F853 z:=by
 have h:=pay ⟨27444720445,8722361722,-13484026484,3006147007,3735883735,-6742014742,-1820156420,0,99685925,5143361072,0,100000006000,-1993128635,100,180754846,9426358,137981797⟩ ⟨by decide,by decide,by decide,uDBI⟩
 change 3998565463072256+((-199371850)*z.cr+(23136668338*z.db+((-369200446402)*z.dt+(13484061484*z.du+((-10286722144)*z.joint+((-275963594)*z.sr+((-3006147007)*z.x10+((-3640312840)*z.x14+(6012262014*z.x15+((-7471767470)*z.x17+(3813284955*z.x18+((-23309576453)*z.x19+((-54889440890)*z.x4+((-17444723444)*z.x5+(26968052968*z.x6+((-18852716)*z.xr))))))))))))))))≤0
 norm_num [Line53.total,Line53.offset] at h
 linear_combination (2:ℚ)*h
theorem uAgO (z:Site74) (pay:∀ (d:Line53),ub6 .f 128 d → 0≤d.total 128 z.db (2*z.dt+z.du) z.back z.dt z.x14 ((z.x18-z.x19)/2) z.x10 (z.x17+z.x15-z.x19) (z.x15-2*z.x19) (z.x4+z.x5) z.x5 z.x6 (z.x8-z.x27) z.joint z.cr z.xr z.sr):F854 z:=by
 have h:=pay ⟨4233361094,8692877693,-13484026484,3083557330,3658457812,-6742014742,-1149800964,0,1175932804,9093880470,0,418109641,-2691579329,10,182922881,0,65329600⟩ ⟨by decide,by decide,by decide,(uAjo (P:=128) (by decide))⟩
 change 4028026010370304+((-2351865608)*z.cr+(21950746872*z.db+(30312935700*z.dt+(13484030284*z.du+((-18187760940)*z.joint+((-130659200)*z.sr+((-3083557330)*z.x10+((-2299601928)*z.x14+(6167113860*z.x15+((-7316915624)*z.x17+(3841380283*z.x18+((-23492523627)*z.x19+((-8466722188)*z.x4+((-17385755386)*z.x5+(26968052968*z.x6)))))))))))))))≤0
 norm_num [Line53.total,Line53.offset] at h
 linear_combination (2:ℚ)*h
theorem uAgP (z:Site74) (pay:∀ (d:Line53),ub6 .f 256 d → 0≤d.total 256 z.db (2*z.dt+z.du) z.back z.dt z.x14 ((z.x18-z.x19)/2) z.x10 (z.x17+z.x15-z.x19) (z.x15-2*z.x19) (z.x4+z.x5) z.x5 z.x6 (z.x8-z.x27) z.joint z.cr z.xr z.sr):F855 z:=by
 have h:=pay ⟨4233361094,8692877693,-13484026484,3083557330,3658457812,-6742014742,-1149800964,0,1175932804,9093880470,0,418109641,-2691579329,10,182922881,0,65329600⟩ ⟨by decide,by decide,by decide,(uAjo (P:=256) (by decide))⟩
 change 4028072838627840+((-2351865608)*z.cr+(21950746872*z.db+(30312935700*z.dt+(13484030284*z.du+((-18187760940)*z.joint+((-130659200)*z.sr+((-3083557330)*z.x10+((-2299601928)*z.x14+(6167113860*z.x15+((-7316915624)*z.x17+(3841380283*z.x18+((-23492523627)*z.x19+((-8466722188)*z.x4+((-17385755386)*z.x5+(26968052968*z.x6)))))))))))))))≤0
 norm_num [Line53.total,Line53.offset] at h
 linear_combination (2:ℚ)*h
theorem uAgQ (z:Site74) (pay:∀ (d:Line53),ub6 .f 1024 d → 0≤d.total 1024 z.db (2*z.dt+z.du) z.back z.dt z.x14 ((z.x18-z.x19)/2) z.x10 (z.x17+z.x15-z.x19) (z.x15-2*z.x19) (z.x4+z.x5) z.x5 z.x6 (z.x8-z.x27) z.joint z.cr z.xr z.sr):F856 z:=by
 have h:=pay ⟨4233361094,8692877693,-13484026484,3083557330,3658457812,-6742014742,-1149800964,0,1175932804,9093880470,0,418109641,-2691579329,10,182922881,0,65329600⟩ ⟨by decide,by decide,by decide,(uAjo (P:=1024) (by decide))⟩
 change 4028353808173056+((-2351865608)*z.cr+(21950746872*z.db+(30312935700*z.dt+(13484030284*z.du+((-18187760940)*z.joint+((-130659200)*z.sr+((-3083557330)*z.x10+((-2299601928)*z.x14+(6167113860*z.x15+((-7316915624)*z.x17+(3841380283*z.x18+((-23492523627)*z.x19+((-8466722188)*z.x4+((-17385755386)*z.x5+(26968052968*z.x6)))))))))))))))≤0
 norm_num [Line53.total,Line53.offset] at h
 linear_combination (2:ℚ)*h
theorem uCLy (z:Site74) (pay:∀ (d:Line53),ub6 .even 64 d → 0≤d.total 64 z.db (2*z.dt+z.du) z.back z.dt z.x14 ((z.x18-z.x19)/2) z.x10 (z.x17+z.x15-z.x19) (z.x15-2*z.x19) (z.x4+z.x5) z.x5 z.x6 (z.x8-z.x27) z.joint z.cr z.xr z.sr):F857 z:=by
 have h:=pay ⟨43166142909,15793429186,-21165737236,7905994172,5950377656,-9982261912,-7887432214,0,1918493000,1498204654,0,50000000200,200,0,0,0,0⟩ ⟨by decide,by decide,by decide,⟨by decide,by decide,uCRd⟩⟩
 change 4135285955756032+((-1918493000)*z.cr+(29649798214*z.db+((-74224311302)*z.dt+(13856371828*z.du+((-1498204654)*z.joint+((-3952997086)*z.x10+((-7887432214)*z.x14+(4031884256*z.x15+((-5950377656)*z.x17+(3943716007*z.x18+((-17957862175)*z.x19+((-43166142909)*z.x4+((-15793429186)*z.x5+(21165737236*z.x6))))))))))))))≤0
 norm_num [Line53.total,Line53.offset] at h
 linear_combination (1:ℚ)*h
theorem uCLz (z:Site74) (pay:∀ (d:Line53),ub6 .even 32 d → 0≤d.total 32 z.db (2*z.dt+z.du) z.back z.dt z.x14 ((z.x18-z.x19)/2) z.x10 (z.x17+z.x15-z.x19) (z.x15-2*z.x19) (z.x4+z.x5) z.x5 z.x6 (z.x8-z.x27) z.joint z.cr z.xr z.sr):F858 z:=by
 have h:=pay ⟨10442324946,844254363,-13936585837,4285009282,3111238354,-985119457,-4195692889,662329053,937701534,120,47853748,200,38291538,0,0,0,0⟩ ⟨by decide,by decide,by decide,⟨by decide,by decide,uD1i⟩⟩
 change 4359351279026176+((-95707496)*z.back+((-1875403068)*z.cr+(31753899614*z.db+(27416080674*z.dt+(14792495272*z.du+((-240)*z.joint+((-4285009282)*z.x10+((-8391385778)*z.x14+((-4252237794)*z.x15+((-6222476708)*z.x17+(4157401351*z.x18+((-1875402471)*z.x19+(1324658106*z.x27+((-20884649892)*z.x4+((-1688508726)*z.x5+(27873171674*z.x6+((-1324658106)*z.x8)))))))))))))))))≤0
 norm_num [Line53.total,Line53.offset] at h
 linear_combination (2:ℚ)*h
theorem uAgR (z:Site74) (pay:∀ (d:Line53),ub6 .f 128 d → 0≤d.total 128 z.db (2*z.dt+z.du) z.back z.dt z.x14 ((z.x18-z.x19)/2) z.x10 (z.x17+z.x15-z.x19) (z.x15-2*z.x19) (z.x4+z.x5) z.x5 z.x6 (z.x8-z.x27) z.joint z.cr z.xr z.sr):F859 z:=by
 have h:=pay ⟨6303629368,4733421882,-15039093880,3383300220,4147641493,-5840605311,-1327324355,0,1289531002,3312955932,0,2960,-2927359912,2120,191274374,0,72727795⟩ ⟨by decide,by decide,by decide,(uAHW (P:=128) (by decide))⟩
 change 4461408776193536+((-2579062004)*z.cr+(24483132576*z.db+(35764389288*z.dt+(15061883426*z.du+((-6625911864)*z.joint+((-145455590)*z.sr+((-3383300220)*z.x10+((-2654648710)*z.x14+(3385927636*z.x15+((-8295282986)*z.x17+(4254682147*z.x18+((-19321820405)*z.x19+((-12607258736)*z.x4+((-9466843764)*z.x5+(30078187760*z.x6)))))))))))))))≤0
 norm_num [Line53.total,Line53.offset] at h
 linear_combination (2:ℚ)*h
theorem uAyf (z:Site74) (pay:∀ (d:Line53),ub6 .f 256 d → 0≤d.total 256 z.db (2*z.dt+z.du) z.back z.dt z.x14 ((z.x18-z.x19)/2) z.x10 (z.x17+z.x15-z.x19) (z.x15-2*z.x19) (z.x4+z.x5) z.x5 z.x6 (z.x8-z.x27) z.joint z.cr z.xr z.sr):F860 z:=by
 have h:=pay ⟨6303629368,4733421882,-15039093880,3383300220,4147641493,-5840605311,-1327324355,0,1289531002,3312955932,0,2960,-2927359912,2120,191274374,0,72727795⟩ ⟨by decide,by decide,by decide,(uAHW (P:=256) (by decide))⟩
 change 4461457742433280+((-2579062004)*z.cr+(24483132576*z.db+(35764389288*z.dt+(15061883426*z.du+((-6625911864)*z.joint+((-145455590)*z.sr+((-3383300220)*z.x10+((-2654648710)*z.x14+(3385927636*z.x15+((-8295282986)*z.x17+(4254682147*z.x18+((-19321820405)*z.x19+((-12607258736)*z.x4+((-9466843764)*z.x5+(30078187760*z.x6)))))))))))))))≤0
 norm_num [Line53.total,Line53.offset] at h
 linear_combination (2:ℚ)*h
theorem uAgS (z:Site74) (pay:∀ (d:Line53),ub6 .f 512 d → 0≤d.total 512 z.db (2*z.dt+z.du) z.back z.dt z.x14 ((z.x18-z.x19)/2) z.x10 (z.x17+z.x15-z.x19) (z.x15-2*z.x19) (z.x4+z.x5) z.x5 z.x6 (z.x8-z.x27) z.joint z.cr z.xr z.sr):F861 z:=by
 have h:=pay ⟨6303629368,4733421882,-15039093880,3383300220,4147641493,-5840605311,-1327324355,0,1289531002,3312955932,0,2960,-2927359912,2120,191274374,0,72727795⟩ ⟨by decide,by decide,by decide,(uAHW (P:=512) (by decide))⟩
 change 4461555674912768+((-2579062004)*z.cr+(24483132576*z.db+(35764389288*z.dt+(15061883426*z.du+((-6625911864)*z.joint+((-145455590)*z.sr+((-3383300220)*z.x10+((-2654648710)*z.x14+(3385927636*z.x15+((-8295282986)*z.x17+(4254682147*z.x18+((-19321820405)*z.x19+((-12607258736)*z.x4+((-9466843764)*z.x5+(30078187760*z.x6)))))))))))))))≤0
 norm_num [Line53.total,Line53.offset] at h
 linear_combination (2:ℚ)*h
theorem uAgT (z:Site74) (pay:∀ (d:Line53),ub6 .f 1024 d → 0≤d.total 1024 z.db (2*z.dt+z.du) z.back z.dt z.x14 ((z.x18-z.x19)/2) z.x10 (z.x17+z.x15-z.x19) (z.x15-2*z.x19) (z.x4+z.x5) z.x5 z.x6 (z.x8-z.x27) z.joint z.cr z.xr z.sr):F862 z:=by
 have h:=pay ⟨6303629368,4733421882,-15039093880,3383300220,4147641493,-5840605311,-1327324355,0,1289531002,3312955932,0,2960,-2927359912,2120,191274374,0,72727795⟩ ⟨by decide,by decide,by decide,(uAHW (P:=1024) (by decide))⟩
 change 4461751539871744+((-2579062004)*z.cr+(24483132576*z.db+(35764389288*z.dt+(15061883426*z.du+((-6625911864)*z.joint+((-145455590)*z.sr+((-3383300220)*z.x10+((-2654648710)*z.x14+(3385927636*z.x15+((-8295282986)*z.x17+(4254682147*z.x18+((-19321820405)*z.x19+((-12607258736)*z.x4+((-9466843764)*z.x5+(30078187760*z.x6)))))))))))))))≤0
 norm_num [Line53.total,Line53.offset] at h
 linear_combination (2:ℚ)*h
theorem uAT3 (z:Site74) (pay:∀ (d:Line53),ub6 .f 2048 d → 0≤d.total 2048 z.db (2*z.dt+z.du) z.back z.dt z.x14 ((z.x18-z.x19)/2) z.x10 (z.x17+z.x15-z.x19) (z.x15-2*z.x19) (z.x4+z.x5) z.x5 z.x6 (z.x8-z.x27) z.joint z.cr z.xr z.sr):F863 z:=by
 have h:=pay ⟨6303629368,4733421882,-15039093880,3383300220,4147641493,-5840605311,-1327324355,0,1289531002,3312955932,0,2960,-2927359912,2120,191274374,0,72727795⟩ ⟨by decide,by decide,by decide,(uAHW (P:=2048) (by decide))⟩
 change 4462143269789696+((-2579062004)*z.cr+(24483132576*z.db+(35764389288*z.dt+(15061883426*z.du+((-6625911864)*z.joint+((-145455590)*z.sr+((-3383300220)*z.x10+((-2654648710)*z.x14+(3385927636*z.x15+((-8295282986)*z.x17+(4254682147*z.x18+((-19321820405)*z.x19+((-12607258736)*z.x4+((-9466843764)*z.x5+(30078187760*z.x6)))))))))))))))≤0
 norm_num [Line53.total,Line53.offset] at h
 linear_combination (2:ℚ)*h
theorem uCL0 (z:Site74) (pay:∀ (d:Line53),ub6 .a 2048 d → 0≤d.total 2048 z.db (2*z.dt+z.du) z.back z.dt z.x14 ((z.x18-z.x19)/2) z.x10 (z.x17+z.x15-z.x19) (z.x15-2*z.x19) (z.x4+z.x5) z.x5 z.x6 (z.x8-z.x27) z.joint z.cr z.xr z.sr):F864 z:=by
 have h:=pay ⟨9274189124,8877626426,-9208833394,3741669314,3925624404,-3127236532,-797185610,0,2299136591,0,0,312698181,-3557734147,1103587684,199693090,0,183930928⟩ ⟨by decide,by decide,by decide,(uDB8 (P:=2048) (by decide))⟩
 change 4567282282012672+((-4598273182)*z.cr+(24412297284*z.db+(35675259736*z.dt+(15334587436*z.du+((-367861856)*z.sr+((-3741669314)*z.x10+((-1594371220)*z.x14+((-1596775744)*z.x15+((-7851248808)*z.x17+(3251332073*z.x18+((-7909029393)*z.x19+((-18548378248)*z.x4+((-17755252852)*z.x5+(18417666788*z.x6))))))))))))))≤0
 norm_num [Line53.total,Line53.offset] at h
 linear_combination (2:ℚ)*h
theorem uAyg (z:Site74) (pay:∀ (d:Line53),ub6 .f 64 d → 0≤d.total 64 z.db (2*z.dt+z.du) z.back z.dt z.x14 ((z.x18-z.x19)/2) z.x10 (z.x17+z.x15-z.x19) (z.x15-2*z.x19) (z.x4+z.x5) z.x5 z.x6 (z.x8-z.x27) z.joint z.cr z.xr z.sr):F865 z:=by
 have h:=pay ⟨8186985563,5639395749,-15499543981,3424335887,4325441463,-5608355842,-1454629231,0,1277209468,3028553444,0,279847852,-2944849275,2120,197324002,0,73195494⟩ ⟨by decide,by decide,by decide,uDCC⟩
 change 4613212831379712+((-2554418936)*z.cr+(25257484936*z.db+(35621342456*z.dt+(15499554700*z.du+((-6057106888)*z.joint+((-146390988)*z.sr+((-3424335887)*z.x10+((-2909258462)*z.x14+(2565828758*z.x15+((-8650882926)*z.x17+(4399476386*z.x18+((-18182016828)*z.x19+((-16373971126)*z.x4+((-11278791498)*z.x5+(30999087962*z.x6)))))))))))))))≤0
 norm_num [Line53.total,Line53.offset] at h
 linear_combination (2:ℚ)*h
theorem uAyh (z:Site74) (pay:∀ (d:Line53),ub6 .f 128 d → 0≤d.total 128 z.db (2*z.dt+z.du) z.back z.dt z.x14 ((z.x18-z.x19)/2) z.x10 (z.x17+z.x15-z.x19) (z.x15-2*z.x19) (z.x4+z.x5) z.x5 z.x6 (z.x8-z.x27) z.joint z.cr z.xr z.sr):F866 z:=by
 have h:=pay ⟨5811179299,3000,-9467915623,3613606071,4211120463,-7824726135,-1401172256,0,1320990659,5282444377,0,50000000200,-3016563635,10,203728184,0,73388370⟩ ⟨by decide,by decide,by decide,(uBFd (P:=128) (by decide))⟩
 change 4632383984056320+((-2641981318)*z.cr+(25679009722*z.db+((-163081198250)*z.dt+(15649453068*z.du+((-10564888754)*z.joint+((-146776740)*z.sr+((-3613606071)*z.x10+((-2802344512)*z.x14+(7227211344*z.x15+((-8422240926)*z.x17+(4417735881*z.x18+((-27294399495)*z.x19+((-11622358598)*z.x4+((-6000)*z.x5+(18935831246*z.x6)))))))))))))))≤0
 norm_num [Line53.total,Line53.offset] at h
 linear_combination (2:ℚ)*h
theorem uAyi (z:Site74) (pay:∀ (d:Line53),ub6 .f 256 d → 0≤d.total 256 z.db (2*z.dt+z.du) z.back z.dt z.x14 ((z.x18-z.x19)/2) z.x10 (z.x17+z.x15-z.x19) (z.x15-2*z.x19) (z.x4+z.x5) z.x5 z.x6 (z.x8-z.x27) z.joint z.cr z.xr z.sr):F867 z:=by
 have h:=pay ⟨5811179299,3000,-9467915623,3613606071,4211120463,-7824726135,-1401172256,0,1320990659,5282444377,0,50000000200,-3016563635,10,203728184,0,73388370⟩ ⟨by decide,by decide,by decide,(uBFd (P:=256) (by decide))⟩
 change 4632436138471424+((-2641981318)*z.cr+(25679009722*z.db+((-163081198250)*z.dt+(15649453068*z.du+((-10564888754)*z.joint+((-146776740)*z.sr+((-3613606071)*z.x10+((-2802344512)*z.x14+(7227211344*z.x15+((-8422240926)*z.x17+(4417735881*z.x18+((-27294399495)*z.x19+((-11622358598)*z.x4+((-6000)*z.x5+(18935831246*z.x6)))))))))))))))≤0
 norm_num [Line53.total,Line53.offset] at h
 linear_combination (2:ℚ)*h
theorem uAAu (z:Site74) (pay:∀ (d:Line53),ub6 .g 128 d → 0≤d.total 128 z.db (2*z.dt+z.du) z.back z.dt z.x14 ((z.x18-z.x19)/2) z.x10 (z.x17+z.x15-z.x19) (z.x15-2*z.x19) (z.x4+z.x5) z.x5 z.x6 (z.x8-z.x27) z.joint z.cr z.xr z.sr):F868 z:=by
 have h:=pay ⟨10427575525,10087392561,-9405006453,3485367945,4345259858,-4117635542,-2119341383,0,144008652,1322255451,0,51463855,-2329001262,2120,219669277,10624086,157606003⟩ ⟨by decide,by decide,by decide,uDCD⟩
 change 4664481572658432+((-288017304)*z.cr+(26870674262*z.db+(35568492742*z.dt+(15661255606*z.du+((-2644510902)*z.joint+((-315212006)*z.sr+((-3485367945)*z.x10+((-4238682766)*z.x14+((-455248632)*z.x15+((-8690519716)*z.x17+(4448340525*z.x18+((-12228362977)*z.x19+((-20855151050)*z.x4+((-20174785122)*z.x5+(18810012906*z.x6+((-21248172)*z.xr))))))))))))))))≤0
 norm_num [Line53.total,Line53.offset] at h
 linear_combination (2:ℚ)*h
theorem uAyj (z:Site74) (pay:∀ (d:Line53),ub6 .even 512 d → 0≤d.total 512 z.db (2*z.dt+z.du) z.back z.dt z.x14 ((z.x18-z.x19)/2) z.x10 (z.x17+z.x15-z.x19) (z.x15-2*z.x19) (z.x4+z.x5) z.x5 z.x6 (z.x8-z.x27) z.joint z.cr z.xr z.sr):F869 z:=by
 have h:=pay ⟨10000003000,9790651988,-9398112841,3384421588,4291782581,-7171101552,-4544333489,0,1409638232,120,139567346,158883565,1883518,0,0,0,0⟩ ⟨by decide,by decide,by decide,⟨by decide,by decide,uCgw⟩⟩
 change 4763104020791296+((-279134692)*z.back+((-2819276464)*z.cr+(31209918492*z.db+(29564180600*z.dt+(15352408338*z.du+((-240)*z.joint+((-3384421588)*z.x10+((-9088666978)*z.x14+(5758637942*z.x15+((-8583565162)*z.x17+(4542449971*z.x18+((-24643291017)*z.x19+((-20000006000)*z.x4+((-19581303976)*z.x5+(18796225682*z.x6)))))))))))))))≤0
 norm_num [Line53.total,Line53.offset] at h
 linear_combination (2:ℚ)*h
theorem uAyk (z:Site74) (pay:∀ (d:Line53),ub6 .even 64 d → 0≤d.total 64 z.db (2*z.dt+z.du) z.back z.dt z.x14 ((z.x18-z.x19)/2) z.x10 (z.x17+z.x15-z.x19) (z.x15-2*z.x19) (z.x4+z.x5) z.x5 z.x6 (z.x8-z.x27) z.joint z.cr z.xr z.sr):F870 z:=by
 have h:=pay ⟨8298956808,9790651988,-15352404537,3747763439,3928440730,-6430703689,-4551190569,0,1426177371,8893077176,139567346,470900256,200,0,0,0,0⟩ ⟨by decide,by decide,by decide,⟨by decide,by decide,uCgZ⟩⟩
 change 4772268992364544+((-279134692)*z.back+((-2852354742)*z.cr+(31950316354*z.db+(27575715974*z.dt+(15352408338*z.du+((-17786154352)*z.joint+((-3747763439)*z.x10+((-9102381138)*z.x14+(5004525918*z.x15+((-7856881460)*z.x17+(4551190369*z.x18+((-22417123665)*z.x19+((-16597913616)*z.x4+((-19581303976)*z.x5+(30704809074*z.x6)))))))))))))))≤0
 norm_num [Line53.total,Line53.offset] at h
 linear_combination (2:ℚ)*h
theorem uCL1 (z:Site74) (pay:∀ (d:Line53) (C:ℤ),udV .psi 256 d C → 0≤d.total 256 z.db (2*z.dt+z.du) z.back z.dt z.x14 ((z.x18-z.x19)/2) z.x10 (z.x17+z.x15-z.x19) (z.x15-2*z.x19) (z.x4+z.x5) z.x5 z.x6 (z.x8-z.x27) z.joint z.cr z.xr z.sr+C*z.mix):F871 z:=by
 have h:=pay ⟨8658779960,9789476684,-12777894290,2058638848,5660659798,-7719298246,-1524769892,0,197588616,9194488871,140982461,40000000200,-3040205477,10,299493573,0,49435939⟩ (232884655) ⟨by decide,by decide,by decide,uChR⟩
 change 4786876953233920+((-281964922)*z.back+((-395177232)*z.cr+(22605414772*z.db+((-120851026404)*z.dt+(15438597292*z.du+((-18388977742)*z.joint+((-465769310)*z.mix+((-98871878)*z.sr+((-2058638848)*z.x10+((-3049539784)*z.x14+(4117276896*z.x15+((-11321319596)*z.x17+(4564975359*z.x18+((-24120848747)*z.x19+((-17317559920)*z.x4+((-19578953368)*z.x5+(25555788580*z.x6)))))))))))))))))≤0
 norm_num [Line53.total,Line53.offset] at h
 linear_combination (2:ℚ)*h
theorem uAgU (z:Site74) (pay:∀ (d:Line53),ub6 .p 64 d → 0≤d.total 64 z.db (2*z.dt+z.du) z.back z.dt z.x14 ((z.x18-z.x19)/2) z.x10 (z.x17+z.x15-z.x19) (z.x15-2*z.x19) (z.x4+z.x5) z.x5 z.x6 (z.x8-z.x27) z.joint z.cr z.xr z.sr):F872 z:=by
 have h:=pay ⟨10895346435,9051134202,-9721303252,3979864386,4114112771,-4730348332,-2603886901,0,383192151,2694401046,0,2960,-1994534161,500994875,82253805,159902462,197635614⟩ ⟨by decide,by decide,by decide,(uAWd (P:=64) (by decide))⟩
 change 4821804491994752+((-766384302)*z.cr+(29355456888*z.db+(35396348528*z.dt+(16187954314*z.du+((-5388802092)*z.joint+((-395271228)*z.sr+((-3979864386)*z.x10+((-5207773802)*z.x14+(1232471122*z.x15+((-8228225542)*z.x17+(4097426187*z.x18+((-14790593973)*z.x19+((-21790692870)*z.x4+((-18102268404)*z.x5+(19442606504*z.x6+((-319804924)*z.xr))))))))))))))))≤0
 norm_num [Line53.total,Line53.offset] at h
 linear_combination (2:ℚ)*h
theorem uAyl (z:Site74) (pay:∀ (d:Line53),ub6 .p 128 d → 0≤d.total 128 z.db (2*z.dt+z.du) z.back z.dt z.x14 ((z.x18-z.x19)/2) z.x10 (z.x17+z.x15-z.x19) (z.x15-2*z.x19) (z.x4+z.x5) z.x5 z.x6 (z.x8-z.x27) z.joint z.cr z.xr z.sr):F873 z:=by
 have h:=pay ⟨10895346435,9051134202,-9721303252,3979864386,4114112771,-4730348332,-2603886901,0,383192151,2694401046,0,2960,-1994534161,500994875,82253805,159902462,197635614⟩ ⟨by decide,by decide,by decide,(uAWd (P:=128) (by decide))⟩
 change 4821815020481792+((-766384302)*z.cr+(29355456888*z.db+(35396348528*z.dt+(16187954314*z.du+((-5388802092)*z.joint+((-395271228)*z.sr+((-3979864386)*z.x10+((-5207773802)*z.x14+(1232471122*z.x15+((-8228225542)*z.x17+(4097426187*z.x18+((-14790593973)*z.x19+((-21790692870)*z.x4+((-18102268404)*z.x5+(19442606504*z.x6+((-319804924)*z.xr))))))))))))))))≤0
 norm_num [Line53.total,Line53.offset] at h
 linear_combination (2:ℚ)*h
theorem uAym (z:Site74) (pay:∀ (d:Line53),ub6 .p 512 d → 0≤d.total 512 z.db (2*z.dt+z.du) z.back z.dt z.x14 ((z.x18-z.x19)/2) z.x10 (z.x17+z.x15-z.x19) (z.x15-2*z.x19) (z.x4+z.x5) z.x5 z.x6 (z.x8-z.x27) z.joint z.cr z.xr z.sr):F874 z:=by
 have h:=pay ⟨10895346435,9051134202,-9721303252,3979864386,4114112771,-4730348332,-2603886901,0,383192151,2694401046,0,2960,-1994534161,500994875,82253805,159902462,197635614⟩ ⟨by decide,by decide,by decide,(uAWd (P:=512) (by decide))⟩
 change 4821878191404032+((-766384302)*z.cr+(29355456888*z.db+(35396348528*z.dt+(16187954314*z.du+((-5388802092)*z.joint+((-395271228)*z.sr+((-3979864386)*z.x10+((-5207773802)*z.x14+(1232471122*z.x15+((-8228225542)*z.x17+(4097426187*z.x18+((-14790593973)*z.x19+((-21790692870)*z.x4+((-18102268404)*z.x5+(19442606504*z.x6+((-319804924)*z.xr))))))))))))))))≤0
 norm_num [Line53.total,Line53.offset] at h
 linear_combination (2:ℚ)*h
theorem uAyn (z:Site74) (pay:∀ (d:Line53),ub6 .p 1024 d → 0≤d.total 1024 z.db (2*z.dt+z.du) z.back z.dt z.x14 ((z.x18-z.x19)/2) z.x10 (z.x17+z.x15-z.x19) (z.x15-2*z.x19) (z.x4+z.x5) z.x5 z.x6 (z.x8-z.x27) z.joint z.cr z.xr z.sr):F875 z:=by
 have h:=pay ⟨10895346435,9051134202,-9721303252,3979864386,4114112771,-4730348332,-2603886901,0,383192151,2694401046,0,2960,-1994534161,500994875,82253805,159902462,197635614⟩ ⟨by decide,by decide,by decide,(uAWd (P:=1024) (by decide))⟩
 change 4821962419300352+((-766384302)*z.cr+(29355456888*z.db+(35396348528*z.dt+(16187954314*z.du+((-5388802092)*z.joint+((-395271228)*z.sr+((-3979864386)*z.x10+((-5207773802)*z.x14+(1232471122*z.x15+((-8228225542)*z.x17+(4097426187*z.x18+((-14790593973)*z.x19+((-21790692870)*z.x4+((-18102268404)*z.x5+(19442606504*z.x6+((-319804924)*z.xr))))))))))))))))≤0
 norm_num [Line53.total,Line53.offset] at h
 linear_combination (2:ℚ)*h
theorem uAAv (z:Site74) (pay:∀ (d:Line53),ub6 .g 32 d → 0≤d.total 32 z.db (2*z.dt+z.du) z.back z.dt z.x14 ((z.x18-z.x19)/2) z.x10 (z.x17+z.x15-z.x19) (z.x15-2*z.x19) (z.x4+z.x5) z.x5 z.x6 (z.x8-z.x27) z.joint z.cr z.xr z.sr):F876 z:=by
 have h:=pay ⟨10000003000,8267581509,-9398112841,2296733890,5379470278,-7676203768,-1644257240,0,432558877,12326803876,139567346,200628253,-3026097363,10,334871661,0,187401213⟩ ⟨by decide,by decide,by decide,uChL⟩
 change 4897243179981632+((-279134692)*z.back+((-865117754)*z.cr+(23234390596*z.db+(37372729736*z.dt+(15352408336*z.du+((-24653607752)*z.joint+((-374802426)*z.sr+((-2296733890)*z.x10+((-3288514480)*z.x14+(4593466980*z.x15+((-10758940556)*z.x17+(4670354593*z.x18+((-24616229109)*z.x19+((-20000006000)*z.x4+((-16535163018)*z.x5+(18796225682*z.x6))))))))))))))))≤0
 norm_num [Line53.total,Line53.offset] at h
 linear_combination (2:ℚ)*h
theorem uAgV (z:Site74) (pay:∀ (d:Line53),ub6 .even 512 d → 0≤d.total 512 z.db (2*z.dt+z.du) z.back z.dt z.x14 ((z.x18-z.x19)/2) z.x10 (z.x17+z.x15-z.x19) (z.x15-2*z.x19) (z.x4+z.x5) z.x5 z.x6 (z.x8-z.x27) z.joint z.cr z.xr z.sr):F877 z:=by
 have h:=pay ⟨20000003000,3000,-19999997000,4598155032,10551917396,-15150072028,-9341250206,444348993,20000000000,20000000120,632476585,200,200,0,0,0,0⟩ ⟨by decide,by decide,by decide,⟨by decide,by decide,uCgb⟩⟩
 change 4897505283145728+((-632476585)*z.back+((-20000000000)*z.cr+(29089477666*z.db+(31510811646*z.dt+(15150072428*z.du+((-20000000120)*z.joint+((-2299077516)*z.x10+((-9341250206)*z.x14+(4598154632*z.x15+((-10551917396)*z.x17+(4670625003*z.x18+((-24418851663)*z.x19+(444348993*z.x27+((-20000003000)*z.x4+((-3000)*z.x5+(19999997000*z.x6+((-444348993)*z.x8)))))))))))))))))≤0
 norm_num [Line53.total,Line53.offset] at h
 linear_combination (1:ℚ)*h
theorem uAyo (z:Site74) (pay:∀ (d:Line53),ub6 .even 2048 d → 0≤d.total 2048 z.db (2*z.dt+z.du) z.back z.dt z.x14 ((z.x18-z.x19)/2) z.x10 (z.x17+z.x15-z.x19) (z.x15-2*z.x19) (z.x4+z.x5) z.x5 z.x6 (z.x8-z.x27) z.joint z.cr z.xr z.sr):F878 z:=by
 have h:=pay ⟨10897593541,10688242529,-9743450159,3496721552,4697488593,-8194209745,-4877720829,172668659,1562201826,120,139567346,200,668662,0,0,0,0⟩ ⟨by decide,by decide,by decide,⟨by decide,by decide,(uCga (P:=2048) (by decide))⟩⟩
 change 5113959853064192+((-279134692)*z.back+((-3124403652)*z.cr+(33137305052*z.db+(32416375308*z.dt+(16388420290*z.du+((-240)*z.joint+((-3496721552)*z.x10+((-9755441658)*z.x14+(6993442304*z.x15+((-9394977186)*z.x17+(4877052167*z.x18+((-28258913961)*z.x19+(345337318*z.x27+((-21795187082)*z.x4+((-21376485058)*z.x5+(19486900318*z.x6+((-345337318)*z.x8)))))))))))))))))≤0
 norm_num [Line53.total,Line53.offset] at h
 linear_combination (2:ℚ)*h
theorem uAyp (z:Site74) (pay:∀ (d:Line53) (C:ℤ),udV .skip 128 d C → 0≤d.total 128 z.db (2*z.dt+z.du) z.back z.dt z.x14 ((z.x18-z.x19)/2) z.x10 (z.x17+z.x15-z.x19) (z.x15-2*z.x19) (z.x4+z.x5) z.x5 z.x6 (z.x8-z.x27) z.joint z.cr z.xr z.sr+C*z.mix):F879 z:=by
 have h:=pay ⟨10000003000,3000,-9999997000,1196261098,7112256204,-8308501302,-2186744297,0,731049730,3280605709,246275695,599480154,-2827338280,100,70067017,238762956,203509702⟩ (0) ⟨by decide,by decide,by decide,uCBM⟩
 change 5257664589416704+((-492551390)*z.back+((-1462099460)*z.cr+(23383045394*z.db+(40687172406*z.dt+(16617034604*z.du+((-6561211418)*z.joint+((-407019404)*z.sr+((-1196261098)*z.x10+((-4373488594)*z.x14+(2392490196*z.x15+((-14224512408)*z.x17+(5014082477*z.x18+((-24023575277)*z.x19+((-20000006000)*z.x4+((-6000)*z.x5+(19999994000*z.x6+((-477525912)*z.xr)))))))))))))))))≤0
 norm_num [Line53.total,Line53.offset] at h
 linear_combination (2:ℚ)*h
theorem uCL2 (z:Site74) (pay:∀ (d:Line53),ub6 .even 32 d → 0≤d.total 32 z.db (2*z.dt+z.du) z.back z.dt z.x14 ((z.x18-z.x19)/2) z.x10 (z.x17+z.x15-z.x19) (z.x15-2*z.x19) (z.x4+z.x5) z.x5 z.x6 (z.x8-z.x27) z.joint z.cr z.xr z.sr):F880 z:=by
 have h:=pay ⟨33329659264,10980515155,-21632463749,6114180757,4702073118,-6131975375,-6149775033,-298143942,1483303212,6102309341,0,676682936,8000,0,0,0,0⟩ ⟨by decide,by decide,by decide,⟨by decide,by decide,uCRE⟩⟩
 change 6448498116395008+((-2966606424)*z.cr+(46160419330*z.db+(36470304158*z.dt+(21036219866*z.du+((-12204618682)*z.joint+((-6114180757)*z.x10+((-12299550066)*z.x14+(2859804514*z.x15+((-9404146236)*z.x17+(6149767033*z.x18+((-21273522297)*z.x19+((-596287884)*z.x27+((-66659318528)*z.x4+((-21961030310)*z.x5+(43264927498*z.x6+(596287884*z.x8))))))))))))))))≤0
 norm_num [Line53.total,Line53.offset] at h
 linear_combination (2:ℚ)*h
theorem u2E (z:Site74) (pay:∀ (d:Line53),ub6 .g 32 d → 0≤d.total 32 z.db (2*z.dt+z.du) z.back z.dt z.x14 ((z.x18-z.x19)/2) z.x10 (z.x17+z.x15-z.x19) (z.x15-2*z.x19) (z.x4+z.x5) z.x5 z.x6 (z.x8-z.x27) z.joint z.cr z.xr z.sr):F881 z:=by
 have h:=pay ⟨12274767480,8158260031,-23060216746,5091863207,6438250526,-5137679725,-3066378344,94070585,195221372,1152035274,0,960,-3459533873,2120,360315922,23459155,216432761⟩ ⟨by decide,by decide,by decide,uDCE⟩
 change 6842937989072000+((-390442744)*z.cr+(39376710568*z.db+(52864195456*z.dt+(23060227466*z.du+((-2304070548)*z.joint+((-432865522)*z.sr+((-5091863207)*z.x10+((-6132756688)*z.x14+((-2601141602)*z.x15+((-12876501052)*z.x17+(6525910097*z.x18+((-14200127945)*z.x19+(188141170*z.x27+((-24549534960)*z.x4+((-16316520062)*z.x5+(46120433492*z.x6+((-188141170)*z.x8+((-46918310)*z.xr))))))))))))))))))≤0
 norm_num [Line53.total,Line53.offset] at h
 linear_combination (2:ℚ)*h
theorem uAgW (z:Site74) (pay:∀ (d:Line53),ub6 .f 32 d → 0≤d.total 32 z.db (2*z.dt+z.du) z.back z.dt z.x14 ((z.x18-z.x19)/2) z.x10 (z.x17+z.x15-z.x19) (z.x15-2*z.x19) (z.x4+z.x5) z.x5 z.x6 (z.x8-z.x27) z.joint z.cr z.xr z.sr):F882 z:=by
 have h:=pay ⟨12044541781,7950727979,-23277198969,5035204393,6675265067,-7004502759,-2195712229,0,1790188599,3171521661,0,746595080,-4438470620,2120,363706269,0,99454923⟩ ⟨by decide,by decide,by decide,uDCB⟩
 change 6956468192274240+((-3580377198)*z.cr+(37882772164*z.db+(52814603196*z.dt+(23420938920*z.du+((-6343043322)*z.joint+((-198909846)*z.sr+((-5035204393)*z.x10+((-4391424458)*z.x14+(658475384*z.x15+((-13350530134)*z.x17+(6634180729*z.x18+((-21301661631)*z.x19+((-24089083562)*z.x4+((-15901455958)*z.x5+(46554397938*z.x6)))))))))))))))≤0
 norm_num [Line53.total,Line53.offset] at h
 linear_combination (2:ℚ)*h
theorem uAgX (z:Site74) (pay:∀ (d:Line53),ub6 .p 128 d → 0≤d.total 128 z.db (2*z.dt+z.du) z.back z.dt z.x14 ((z.x18-z.x19)/2) z.x10 (z.x17+z.x15-z.x19) (z.x15-2*z.x19) (z.x4+z.x5) z.x5 z.x6 (z.x8-z.x27) z.joint z.cr z.xr z.sr):F883 z:=by
 have h:=pay ⟨30000003000,17654439558,-27686573758,6678901266,15995940347,-22674825613,-5658032266,0,1346192221,5000,476659045,706405376,-7752431604,100,323664057,532872265,809860763⟩ ⟨by decide,by decide,by decide,uCgP⟩
 change 7030986710473856+((-476659045)*z.back+((-1346192221)*z.cr+(35011775145*z.db+(54274780555*z.dt+(22674841613*z.du+((-5000)*z.joint+((-809860763)*z.sr+((-3339450633)*z.x10+((-5658032266)*z.x14+(6678885266*z.x15+((-15995940347)*z.x17+(6705231885*z.x18+((-36058942764)*z.x19+((-30000003000)*z.x4+((-17654439558)*z.x5+(27686573758*z.x6+((-532872265)*z.xr)))))))))))))))))≤0
 norm_num [Line53.total,Line53.offset] at h
 linear_combination (1:ℚ)*h
theorem uAyq (z:Site74) (pay:∀ (d:Line53),ub6 .p 32 d → 0≤d.total 32 z.db (2*z.dt+z.du) z.back z.dt z.x14 ((z.x18-z.x19)/2) z.x10 (z.x17+z.x15-z.x19) (z.x15-2*z.x19) (z.x4+z.x5) z.x5 z.x6 (z.x8-z.x27) z.joint z.cr z.xr z.sr):F884 z:=by
 have h:=pay ⟨14072809312,9990687148,-23887214711,5840446282,6378281561,-3434276745,-3599992132,0,364867523,213579947,0,463051179,-3330401495,2120,261139767,112097999,324925093⟩ ⟨by decide,by decide,by decide,uDCI⟩
 change 7267061140770240+((-729735046)*z.cr+(43318332514*z.db+(52579285514*z.dt+(24437455686*z.du+((-427159894)*z.joint+((-649850186)*z.sr+((-5840446282)*z.x10+((-7199984264)*z.x14+((-5888009632)*z.x15+((-12756563122)*z.x17+(6930391507*z.x18+((-7910935365)*z.x19+((-28145618624)*z.x4+((-19981374296)*z.x5+(47774429422*z.x6+((-224195998)*z.xr))))))))))))))))≤0
 norm_num [Line53.total,Line53.offset] at h
 linear_combination (2:ℚ)*h
theorem uAgY (z:Site74) (pay:∀ (d:Line53),ub6 .p 32 d → 0≤d.total 32 z.db (2*z.dt+z.du) z.back z.dt z.x14 ((z.x18-z.x19)/2) z.x10 (z.x17+z.x15-z.x19) (z.x15-2*z.x19) (z.x4+z.x5) z.x5 z.x6 (z.x8-z.x27) z.joint z.cr z.xr z.sr):F885 z:=by
 have h:=pay ⟨21154794155,5577398577,-24570021570,6091435566,6193592719,-3125109000,-3668396288,0,321572142,5000,0,6000,-3268964386,1482053253,267738187,50818005,340927270⟩ ⟨by decide,by decide,by decide,uCgo⟩
 change 7274367041344192+((-643144284)*z.cr+(44089720278*z.db+(54190482002*z.dt+(24570056570*z.du+((-10000)*z.joint+((-681854540)*z.sr+((-6091435566)*z.x10+((-7336792576)*z.x14+((-6136967438)*z.x15+((-12387185438)*z.x17+(5455307421*z.x18+((-5568557983)*z.x19+((-42309588310)*z.x4+((-11154797154)*z.x5+(49140043140*z.x6+((-101636010)*z.xr))))))))))))))))≤0
 norm_num [Line53.total,Line53.offset] at h
 linear_combination (2:ℚ)*h
theorem uAT4 (z:Site74) (pay:∀ (d:Line53),ub6 .g 256 d → 0≤d.total 256 z.db (2*z.dt+z.du) z.back z.dt z.x14 ((z.x18-z.x19)/2) z.x10 (z.x17+z.x15-z.x19) (z.x15-2*z.x19) (z.x4+z.x5) z.x5 z.x6 (z.x8-z.x27) z.joint z.cr z.xr z.sr):F886 z:=by
 have h:=pay ⟨31203934204,15601968602,-24570021570,5381490481,6903537804,-12285012285,-3338924790,0,230528927,8084015582,0,100000006000,-3639736110,16012,350090408,0,248820053⟩ ⟨by decide,by decide,by decide,uDBH⟩
 change 7317835578167296+((-461057854)*z.cr+(42010887112*z.db+((-343730684832)*z.dt+(24570056570*z.du+((-16168031164)*z.joint+((-497640106)*z.sr+((-5381490481)*z.x10+((-6677849580)*z.x14+(10762948962*z.x15+((-13807075608)*z.x17+(6978644888*z.x18+((-42311618420)*z.x19+((-62407868408)*z.x4+((-31203937204)*z.x5+(49140043140*z.x6)))))))))))))))≤0
 norm_num [Line53.total,Line53.offset] at h
 linear_combination (2:ℚ)*h
theorem uCL3 (z:Site74) (pay:∀ (d:Line53),ub6 .g 128 d → 0≤d.total 128 z.db (2*z.dt+z.du) z.back z.dt z.x14 ((z.x18-z.x19)/2) z.x10 (z.x17+z.x15-z.x19) (z.x15-2*z.x19) (z.x4+z.x5) z.x5 z.x6 (z.x8-z.x27) z.joint z.cr z.xr z.sr):F887 z:=by
 have h:=pay ⟨31203934204,15601968602,-24570021570,5432177391,6852850894,-4430800756,-3337834626,0,300611302,16715818041,0,100000006000,-3691263584,100,363242458,0,248699972⟩ ⟨by decide,by decide,by decide,uDBG⟩
 change 7370636674718208+((-601222604)*z.cr+(42110080604*z.db+((-343829878324)*z.dt+(24570056570*z.du+((-33431636082)*z.joint+((-497399944)*z.sr+((-5432177391)*z.x10+((-6675669252)*z.x14+((-4844100276)*z.x15+((-13705701788)*z.x17+(7029098110*z.x18+((-11046599346)*z.x19+((-62407868408)*z.x4+((-31203937204)*z.x5+(49140043140*z.x6)))))))))))))))≤0
 norm_num [Line53.total,Line53.offset] at h
 linear_combination (2:ℚ)*h
theorem uAgZ (z:Site74) (pay:∀ (d:Line53),ub6 .g 128 d → 0≤d.total 128 z.db (2*z.dt+z.du) z.back z.dt z.x14 ((z.x18-z.x19)/2) z.x10 (z.x17+z.x15-z.x19) (z.x15-2*z.x19) (z.x4+z.x5) z.x5 z.x6 (z.x8-z.x27) z.joint z.cr z.xr z.sr):F888 z:=by
 have h:=pay ⟨21875003000,5937503000,-24999997000,5541254825,6958745575,-12500000000,-3429088624,0,242732653,16411862820,0,200,-3669129847,10,345992010,0,253906890⟩ ⟨by decide,by decide,by decide,(uA2k (P:=128) (by decide))⟩
 change 7443110105401856+((-485465306)*z.cr+(42940687698*z.db+(57059314702*z.dt+(25000000800*z.du+((-32823725640)*z.joint+((-507813780)*z.sr+((-5541254825)*z.x10+((-6858177248)*z.x14+(11082508850*z.x15+((-13917491150)*z.x17+(7098218461*z.x18+((-43180727311)*z.x19+((-43750006000)*z.x4+((-11875006000)*z.x5+(49999994000*z.x6)))))))))))))))≤0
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
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ez,ezr,erz,kz,kwz,az,ar⟩:=h.noG hz
  change udL _ _ _ _ _ at cost
  rcases cost with ⟨z0x0,z0x1,z0x2,z0x3⟩|⟨z0x0,z0x1⟩|⟨tn71,z0x1⟩
  ·rcases h.vCases with Z10|⟨Z10,Z11,Z12,Z13,Z14,Z15⟩
   ·rcases h.cash67 with Z20|⟨Z20,Z21⟩
    ·rcases h.ucJ with ⟨Z30,Z31⟩|⟨Z30,Z31⟩|⟨Z30,Z31,Z32,Z33⟩|⟨Z30,Z31,Z32,Z33⟩|⟨Z30,Z31,Z32,Z33⟩|⟨Z30,Z31,Z32,Z33⟩|⟨Z30,Z31,Z32,Z33⟩
     ·linarith only[Z20,Z30]
     ·rcases step53 i (0) with Z40|Z40
      ·linarith only[h.q.hc,h.q.hK,h.b0,h.bi,h.pay.pos,re,ut,erz,z0x0,z0x1,z0x3,Z10,Z20]
      ·linarith only[h.q.hc,h.q.hv.2,h.q.hr,h.q.hK,h.q.hs,h.pay.pos,ut,ez,z0x1,z0x3,Z20,Z40]
     ·linarith only[h.q.hc,h.q.he.2,h.q.hi,h.pay.pos,ut,erz,z0x0,z0x1,z0x3,Z10,Z20,Z31,Z32]
     ·linarith only[h.q.hc,h.q.he.2,h.q.hi,h.pay.pos,ut,erz,z0x0,z0x1,z0x3,Z10,Z20,Z31,Z32]
     ·linarith only[h.q.hc,h.q.he.2,h.q.hi,h.pay.pos,ut,erz,z0x0,z0x1,z0x3,Z10,Z20,Z31,Z32]
     ·linarith only[h.q.hc,h.q.he.2,ut,ez,erz,z0x0,z0x1,z0x3,Z10,Z20,Z31,Z32,Z33]
     ·linarith only[h.q.hc,h.q.he.2,h.q.hv.1,ut,ez,erz,z0x0,z0x1,z0x3,Z20,Z31,Z32,Z33]
    ·linarith only[h.q.hc,h.q.hr,h.pay.pos,re,ue,ezr,erz,z0x0,z0x1,z0x3,Z10,Z20]
   ·linarith only[h.q.hc,h.q.hi,h.pay.pos,h.pay.pole.1,un,ez,ezr,kz,z0x0,z0x1,z0x3,Z10]
  ·rcases h.noGPay with Z10|⟨Z10,Z11⟩|Z10
   ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.pay.pos,um,ut,ez,erz,az,z0x0,z0x1,Z10]
   ·rcases h.cash67 with Z20|⟨Z20,Z21⟩
    ·linarith only[Z10,Z20]
    ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.pay.floor,av,ezr,erz,z0x0,z0x1,Z21]
   ·rcases h.ucJ with ⟨Z20,Z21⟩|⟨Z20,Z21⟩|⟨Z20,Z21,Z22,Z23⟩|⟨Z20,Z21,Z22,Z23⟩|⟨Z20,Z21,Z22,Z23⟩|⟨Z20,Z21,Z22,Z23⟩|⟨Z20,Z21,Z22,Z23⟩
    ·rcases h.cash67 with Z30|⟨Z30,Z31⟩
     ·linarith only[Z20,Z30]
     ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,av,ezr,erz,z0x0,z0x1,Z10,Z31]
    ·linarith only[h.q.hc,h.q.hL,h.q.hv.1,h.q.hv.2,h.limit,un,ut,ez,ezr,z0x0,z0x1,Z10,Z21]
    ·rcases h.ucM with Z30|Z30|Z30|Z30|⟨Z30,Z31⟩|Z30|Z30|Z30
     ·linarith only[Z20,Z30]
     ·linarith only[Z21,Z30]
     ·linarith only[h.q.hc,h.q.hL,h.q.hv.1,h.q.hr,ut,ez,erz,z0x0,z0x1,Z20,Z22,Z23,Z30]
     ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.q.hr,h.limit,ut,ez,erz,z0x0,z0x1,Z20,Z30]
     ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hr,h.limit,un,ut,ezr,hz.hw,z0x0,z0x1,Z30,Z31]
     ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.2,ut,ezr,erz,hz.hw,z0x0,z0x1,Z20,Z22,Z30]
     ·linarith only[h.q.hc,h.q.hL,h.q.hv.1,h.q.hv.2,h.limit,un,ut,ezr,erz,hz.hw,z0x0,z0x1,Z30]
     ·linarith only[h.q.hc,h.q.hL,h.q.hv.1,h.q.hv.2,h.limit,un,ut,ezr,erz,hz.hw,z0x0,z0x1,Z30]
    ·rcases h.zero67 with Z30|Z30|Z30|⟨Z30,Z31⟩|Z30|Z30|Z30
     ·linarith only[Z20,Z30]
     ·linarith only[Z21,Z30]
     ·rcases h.ucM with Z40|Z40|Z40|Z40|⟨Z40,Z41⟩|Z40|Z40|Z40
      ·linarith only[Z20,Z40]
      ·linarith only[Z21,Z40]
      ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.q.hr,ut,erz,z0x0,z0x1,Z20,Z23,Z30,Z40]
      ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.limit,ut,ez,ezr,erz,z0x0,z0x1,Z20,Z40]
      ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.limit,un,ut,ez,ezr,erz,z0x0,z0x1,Z41]
      ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hr,ut,ez,ezr,erz,z0x0,z0x1,Z20,Z23,Z40]
      ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.limit,un,ut,ez,ezr,erz,z0x0,z0x1,Z40]
      ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.limit,un,ut,ez,ezr,erz,z0x0,z0x1,Z40]
     ·rcases h.ucM with Z40|Z40|Z40|Z40|⟨Z40,Z41⟩|Z40|Z40|Z40
      ·linarith only[Z20,Z40]
      ·linarith only[Z21,Z40]
      ·linarith only[h.q.hc,h.q.hL,h.q.hv.1,h.q.hr,un,ut,ezr,hz.hw,z0x0,z0x1,Z23,Z31,Z40]
      ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.limit,ut,ez,ezr,erz,z0x0,z0x1,Z20,Z40]
      ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.limit,un,ut,ez,ezr,erz,z0x0,z0x1,Z41]
      ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,un,ut,ez,ezr,hz.hw,z0x0,z0x1,Z23,Z40]
      ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.limit,un,ut,ez,ezr,erz,z0x0,z0x1,Z40]
      ·linarith only[h.q.hc,h.q.hL,h.q.hv.1,h.q.hv.2,h.limit,un,ut,ezr,erz,hz.hw,z0x0,z0x1,Z40]
     ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,un,ut,ez,ezr,hz.hw,z0x0,z0x1,Z23,Z30]
     ·rcases h.ucM with Z40|Z40|Z40|Z40|⟨Z40,Z41⟩|Z40|Z40|Z40
      ·linarith only[Z20,Z40]
      ·linarith only[Z21,Z40]
      ·linarith only[h.q.hc,h.q.hL,h.q.hv.1,h.q.hr,un,ut,ezr,hz.hw,z0x0,z0x1,Z23,Z30,Z40]
      ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.limit,ut,ez,ezr,erz,z0x0,z0x1,Z20,Z40]
      ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.limit,un,ut,ez,ezr,erz,z0x0,z0x1,Z41]
      ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,un,ut,ez,ezr,hz.hw,z0x0,z0x1,Z23,Z40]
      ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.limit,un,ut,ez,ezr,erz,z0x0,z0x1,Z40]
      ·linarith only[h.q.hc,h.q.hL,h.q.hv.1,h.q.hv.2,h.limit,un,ut,ezr,erz,hz.hw,z0x0,z0x1,Z40]
     ·rcases h.ucM with Z40|Z40|Z40|Z40|⟨Z40,Z41⟩|Z40|Z40|Z40
      ·linarith only[Z20,Z40]
      ·linarith only[Z21,Z40]
      ·linarith only[h.q.hc,h.q.hL,h.q.hv.1,h.q.hr,un,ut,ezr,hz.hw,z0x0,z0x1,Z23,Z30,Z40]
      ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.limit,ut,ez,ezr,erz,z0x0,z0x1,Z20,Z40]
      ·linarith only[h.q.hc,h.q.hL,h.q.hv.1,h.q.hv.2,h.limit,un,ut,ezr,erz,hz.hw,z0x0,z0x1,Z41]
      ·linarith only[h.q.hc,h.q.hL,h.q.hv.1,h.q.hv.2,un,ut,ezr,erz,hz.hw,z0x0,z0x1,Z23,Z40]
      ·linarith only[h.q.hc,h.q.hL,h.q.hv.1,h.q.hv.2,h.limit,un,ut,ezr,erz,hz.hw,z0x0,z0x1,Z40]
      ·linarith only[h.q.hc,h.q.hL,h.q.hv.1,h.q.hv.2,h.limit,un,ut,ezr,erz,hz.hw,z0x0,z0x1,Z40]
    ·linarith only[h.q.hc,h.q.hL,h.q.hv.1,h.q.hr,re,ut,ez,erz,z0x0,z0x1,Z20,Z22,Z23]
    ·rcases h.vCases with Z30|⟨Z30,Z31,Z32,Z33,Z34,Z35⟩
     ·rcases h.neg hz with Z40|⟨Z40,Z41⟩
      ·rcases h.zero67 with Z50|Z50|Z50|⟨Z50,Z51⟩|Z50|Z50|Z50
       ·linarith only[Z20,Z50]
       ·linarith only[Z21,Z50]
       ·rcases h.ucM with Z60|Z60|Z60|Z60|⟨Z60,Z61⟩|Z60|Z60|Z60
        ·linarith only[Z20,Z60]
        ·linarith only[Z21,Z60]
        ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.q.hr,ut,erz,z0x0,z0x1,Z20,Z23,Z50,Z60]
        ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.limit,ut,erz,z0x0,z0x1,Z20,Z60]
        ·linarith only[h.q.hc,h.q.hL,h.q.hv.1,h.q.hv.2,h.q.hr,h.limit,re,ut,erz,z0x0,z0x1,Z20,Z61]
        ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,ut,erz,z0x0,z0x1,Z20,Z23,Z60]
        ·linarith only[h.q.hc,h.q.hL,h.q.hv.1,h.q.hv.2,h.q.hr,h.limit,re,ut,erz,z0x0,z0x1,Z20,Z60]
        ·linarith only[h.q.hc,h.q.hL,h.q.hv.2,h.limit,re,ut,ez,hz.hw,z0x0,z0x1,Z20,Z30,Z60]
       ·rcases h.ucM with Z60|Z60|Z60|Z60|⟨Z60,Z61⟩|Z60|Z60|Z60
        ·linarith only[Z20,Z60]
        ·linarith only[Z21,Z60]
        ·linarith only[h.q.hc,h.q.hL,h.q.hr,re,ut,erz,z0x0,z0x1,Z20,Z30,Z50,Z51,Z60]
        ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.limit,ut,erz,z0x0,z0x1,Z20,Z60]
        ·linarith only[h.q.hc,h.q.hL,h.q.hr,h.limit,ut,ez,erz,z0x0,z0x1,Z20,Z30,Z60,Z61]
        ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.q.hr,ut,ez,erz,z0x0,z0x1,Z20,Z23,Z60]
        ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.q.hr,h.limit,ut,ez,erz,z0x0,z0x1,Z20,Z60]
        ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.q.hr,h.limit,ut,ez,erz,z0x0,z0x1,Z20,Z60]
       ·linarith only[h.q.hc,h.q.hL,h.q.hr,ut,ez,erz,hz.hw,z0x0,z0x1,Z20,Z23,Z30,Z50]
       ·rcases h.ucM with Z60|Z60|Z60|Z60|⟨Z60,Z61⟩|Z60|Z60|Z60
        ·linarith only[Z20,Z60]
        ·linarith only[Z21,Z60]
        ·linarith only[h.q.hc,h.q.hL,h.q.hr,re,ut,erz,z0x0,z0x1,Z20,Z23,Z30,Z50,Z60]
        ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.limit,ut,erz,z0x0,z0x1,Z20,Z60]
        ·linarith only[h.q.hc,h.q.hL,h.q.hr,h.limit,ut,ez,erz,z0x0,z0x1,Z20,Z30,Z60,Z61]
        ·linarith only[h.q.hc,h.q.hL,h.q.hr,ut,ez,erz,hz.hw,z0x0,z0x1,Z20,Z23,Z30,Z60]
        ·linarith only[h.q.hc,h.q.hL,h.q.hr,h.limit,ut,ez,erz,hz.hw,z0x0,z0x1,Z20,Z30,Z60]
        ·linarith only[h.q.hc,h.q.hL,h.q.hr,h.limit,ut,ez,erz,hz.hw,z0x0,z0x1,Z20,Z30,Z60]
       ·rcases h.ucM with Z60|Z60|Z60|Z60|⟨Z60,Z61⟩|Z60|Z60|Z60
        ·linarith only[Z20,Z60]
        ·linarith only[Z21,Z60]
        ·linarith only[h.q.hc,h.q.hL,h.q.hr,re,ut,erz,z0x0,z0x1,Z20,Z23,Z30,Z50,Z60]
        ·linarith only[h.q.hc,h.q.hL,h.q.hv.2,h.limit,re,ut,ez,hz.hw,z0x0,z0x1,Z20,Z30,Z60]
        ·linarith only[h.q.hc,h.q.hL,h.q.hr,h.limit,ut,ez,erz,z0x0,z0x1,Z20,Z30,Z60,Z61]
        ·linarith only[h.q.hc,h.q.hL,h.q.hr,ut,ez,erz,hz.hw,z0x0,z0x1,Z20,Z23,Z30,Z60]
        ·linarith only[h.q.hc,h.q.hL,h.q.hr,h.limit,ut,ez,erz,hz.hw,z0x0,z0x1,Z20,Z30,Z60]
        ·linarith only[h.q.hc,h.q.hL,h.q.hr,h.limit,ut,ez,erz,hz.hw,z0x0,z0x1,Z20,Z30,Z60]
      ·rcases h.zero67 with Z50|Z50|Z50|⟨Z50,Z51⟩|Z50|Z50|Z50
       ·linarith only[Z20,Z50]
       ·linarith only[Z21,Z50]
       ·linarith only[h.q.hc,h.q.hL,h.q.hi,h.q.hr,h.limit,re,ut,z0x0,z0x1,Z20,Z30,Z40,Z50]
       ·linarith only[h.q.hc,h.q.hL,h.q.hi,h.q.hr,h.limit,re,ut,z0x0,z0x1,Z20,Z30,Z40,Z51]
       ·linarith only[h.q.hc,h.q.hL,h.q.hi,h.q.hr,ut,ue,yn,ya,z0x0,z0x1,Z20,Z30,Z40,Z50]
       ·linarith only[h.q.hc,h.q.hL,h.q.hi,h.q.hr,h.limit,re,ut,z0x0,z0x1,Z20,Z30,Z40,Z50]
       ·linarith only[h.q.hc,h.q.hL,h.q.hr,h.limit,re,ut,ue,z0x0,z0x1,Z20,Z30,Z40,Z50]
     ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hi,h.pay.pole.1,un,ezr,z0x0,z0x1,Z10,Z23,Z30,Z31]
    ·rcases h.neg hz with Z30|⟨Z30,Z31⟩
     ·rcases h.vCases with Z40|⟨Z40,Z41,Z42,Z43,Z44,Z45⟩
      ·rcases h.zero67 with Z50|Z50|Z50|⟨Z50,Z51⟩|Z50|Z50|Z50
       ·linarith only[Z20,Z50]
       ·linarith only[Z21,Z50]
       ·rcases h.ucM with Z60|Z60|Z60|Z60|⟨Z60,Z61⟩|Z60|Z60|Z60
        ·linarith only[Z20,Z60]
        ·linarith only[Z21,Z60]
        ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.q.hr,ut,erz,z0x0,z0x1,Z20,Z23,Z50,Z60]
        ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.limit,ut,erz,z0x0,z0x1,Z20,Z60]
        ·linarith only[h.q.hc,h.q.hL,h.q.hv.1,h.q.hv.2,h.q.hr,h.limit,re,ut,erz,z0x0,z0x1,Z20,Z61]
        ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,ut,erz,z0x0,z0x1,Z20,Z23,Z60]
        ·linarith only[h.q.hc,h.q.hL,h.q.hv.1,h.q.hv.2,h.q.hr,h.limit,re,ut,erz,z0x0,z0x1,Z20,Z60]
        ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.limit,ut,erz,z0x0,z0x1,Z20,Z60]
       ·rcases h.ucM with Z60|Z60|Z60|Z60|⟨Z60,Z61⟩|Z60|Z60|Z60
        ·linarith only[Z20,Z60]
        ·linarith only[Z21,Z60]
        ·linarith only[h.q.hc,h.q.hL,h.q.hr,re,ut,erz,z0x0,z0x1,Z20,Z23,Z40,Z51,Z60]
        ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.limit,ut,erz,z0x0,z0x1,Z20,Z60]
        ·linarith only[h.q.hc,h.q.hL,h.q.hr,h.limit,ut,ez,erz,z0x0,z0x1,Z20,Z40,Z60,Z61]
        ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.q.hr,ut,ez,erz,z0x0,z0x1,Z20,Z23,Z60]
        ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.q.hr,h.limit,ut,ez,erz,z0x0,z0x1,Z20,Z60]
        ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.q.hr,h.limit,ut,ez,erz,z0x0,z0x1,Z20,Z60]
       ·linarith only[h.q.hc,h.q.hL,h.q.hr,ut,ez,erz,hz.hw,z0x0,z0x1,Z20,Z23,Z40,Z50]
       ·rcases h.ucM with Z60|Z60|Z60|Z60|⟨Z60,Z61⟩|Z60|Z60|Z60
        ·linarith only[Z20,Z60]
        ·linarith only[Z21,Z60]
        ·linarith only[h.q.hc,h.q.hL,h.q.hr,re,ut,erz,z0x0,z0x1,Z20,Z23,Z40,Z50,Z60]
        ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.limit,ut,erz,z0x0,z0x1,Z20,Z60]
        ·linarith only[h.q.hc,h.q.hL,h.q.hr,h.limit,ut,ez,erz,z0x0,z0x1,Z20,Z40,Z60,Z61]
        ·linarith only[h.q.hc,h.q.hL,h.q.hr,ut,ez,erz,hz.hw,z0x0,z0x1,Z20,Z23,Z40,Z60]
        ·linarith only[h.q.hc,h.q.hL,h.q.hr,h.limit,ut,ez,erz,hz.hw,z0x0,z0x1,Z20,Z40,Z60]
        ·linarith only[h.q.hc,h.q.hL,h.q.hr,h.limit,ut,ez,erz,hz.hw,z0x0,z0x1,Z20,Z40,Z60]
       ·rcases h.ucM with Z60|Z60|Z60|Z60|⟨Z60,Z61⟩|Z60|Z60|Z60
        ·linarith only[Z20,Z60]
        ·linarith only[Z21,Z60]
        ·linarith only[h.q.hc,h.q.hL,h.q.hr,re,ut,erz,z0x0,z0x1,Z20,Z23,Z40,Z50,Z60]
        ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.limit,ut,erz,z0x0,z0x1,Z20,Z60]
        ·linarith only[h.q.hc,h.q.hL,h.q.hr,h.limit,ut,ez,erz,z0x0,z0x1,Z20,Z40,Z60,Z61]
        ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,ut,erz,z0x0,z0x1,Z20,Z23,Z60]
        ·linarith only[h.q.hc,h.q.hL,h.q.hr,h.limit,ut,ez,erz,hz.hw,z0x0,z0x1,Z20,Z40,Z60]
        ·linarith only[h.q.hc,h.q.hL,h.q.hr,h.limit,ut,ez,erz,hz.hw,z0x0,z0x1,Z20,Z40,Z60]
      ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hi,h.pay.pole.1,un,ezr,z0x0,z0x1,Z23,Z30,Z40,Z41]
     ·rcases h.vCases with Z40|⟨Z40,Z41,Z42,Z43,Z44,Z45⟩
      ·rcases h.zero67 with Z50|Z50|Z50|⟨Z50,Z51⟩|Z50|Z50|Z50
       ·linarith only[Z20,Z50]
       ·linarith only[Z21,Z50]
       ·linarith only[h.q.hc,h.q.hL,h.q.hi,h.q.hr,h.limit,re,ut,z0x0,z0x1,Z20,Z30,Z40,Z50]
       ·linarith only[h.q.hc,h.q.hL,h.q.hi,h.q.hr,h.limit,re,ut,z0x0,z0x1,Z20,Z30,Z40,Z51]
       ·linarith only[h.q.hc,h.q.hL,h.q.hi,h.q.hr,re,ut,yn,ya,z0x0,z0x1,Z20,Z30,Z40,Z50]
       ·linarith only[h.q.hc,h.q.hL,h.q.hi,h.q.hr,h.limit,re,ut,z0x0,z0x1,Z20,Z30,Z40,Z50]
       ·linarith only[h.q.hc,h.q.hL,h.q.hr,h.limit,re,ut,ue,z0x0,z0x1,Z20,Z30,Z40,Z50]
      ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hi,h.pay.pole.1,un,ezr,z0x0,z0x1,Z10,Z23,Z40,Z41]
  ·have tf:4*(k-r+w)≤ -64:=by omega
   rcases h.vCases with Z10|⟨Z10,Z11,Z12,Z13,Z14,Z15⟩
   ·rcases ubS h.q.hp (by decide) (7) with Z20|Z20
    ·linarith only[h.q.hv.1,ez,kwz,tf,Z20]
    ·rcases h.neg hz with Z30|⟨Z30,Z31⟩
     ·rcases ubV hb0 (by decide) (-2) with Z40|Z40
      ·linarith only[h.q.hc,h.q.hL,h.q.he.2,h.q.hK,h.pay.pos,h.pay.pole.1,uk,ez,z0x1,Z10,Z30,Z40]
      ·rcases h.cash67 with Z50|⟨Z50,Z51⟩
       ·linarith only[h.q.hc,h.q.hL,h.q.he.2,h.q.hi,h.b0,h.so,h.pay.pos,ut,z0x1,Z10,Z20,Z40,Z50]
       ·linarith only[h.q.hc,h.q.hL,h.q.he.2,h.q.hi,h.pay.pos,av,uk,z0x1,Z10,Z20,Z40,Z50,Z51]
     ·rcases h.cash67 with Z40|⟨Z40,Z41⟩
      ·rcases ubV hb0 (by decide) (-2) with Z50|Z50
       ·linarith only[h.q.hc,h.q.hL,h.q.he.2,h.pay.pos,ut,ez,kwz,z0x1,Z10,Z30,Z40,Z50]
       ·linarith only[h.q.hc,h.q.hL,h.q.hi,h.pay.pos,ut,kwz,z0x1,Z10,Z20,Z30,Z40,Z50]
      ·rcases ubV hb0 (by decide) (-2) with Z50|Z50
       ·linarith only[h.q.hc,h.q.hL,h.q.he.2,h.q.hi,h.pay.pos,um,av,kwz,z0x1,Z10,Z30,Z41,Z50]
       ·linarith only[h.q.hc,h.q.hL,h.q.hi,h.pay.pos,um,av,kwz,z0x1,Z10,Z20,Z30,Z41,Z50]
   ·rcases h.neg hz with Z20|⟨Z20,Z21⟩
    ·linarith only[h.q.hc,h.q.hL,h.q.hi,h.pay.pos,h.pay.pole.1,ez,kz,z0x1,tf,Z10,Z15,Z20]
    ·rcases ubS h.q.hp (by decide) (8) with Z30|Z30
     ·linarith only[h.q.hi,ez,tf,Z10,Z21,Z30]
     ·linarith only[h.q.hc,h.q.hL,h.q.hi,h.pay.pos,h.pay.pole.1,ez,kz,z0x1,Z10,Z15,Z21,Z30]
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hb0 hg ie hw hf hp cost
  norm_num[ubJ] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ef,gr,her,lf⟩:=h.outside hg hw hf
  obtain ⟨cost,more⟩:=cost
  rcases cost with ⟨z0x0,z0x1⟩|⟨z0x0,z0x1⟩
  ·rcases hf with Z10|Z10
   ·rcases more (by omega) with Z20|Z20
    ·linarith only[h.q.hL,h.q.he.1,h.q.hi,h.b0,h.so,h.pay.pos,h.pay.pole.1,av,yn,ya,cm,hg,ie,z0x1,Z10,Z20]
    ·linarith only[h.q.hL,h.q.hi,h.b0,h.so,h.pay.pos,um,ut,uv,cm,hg,ie,z0x0,z0x1,Z20]
   ·rcases more (by omega) with Z20|Z20
    ·linarith only[h.q.hL,h.q.he.1,h.q.hi,h.q.hv.1,h.b0,h.so,h.pay.pos,h.pay.pole.1,av,yn,ya,cm,hg,z0x0,z0x1,Z20]
    ·linarith only[h.q.hL,h.q.hi,h.b0,h.so,h.pay.pos,um,ut,uv,cm,hg,ie,z0x0,z0x1,Z20]
  ·rcases h.vCases with Z10|⟨Z10,Z11,Z12,Z13,Z14,Z15⟩
   ·rcases hf with Z20|Z20
    ·linarith only[h.q.hL,h.q.he.1,h.b0,h.so,h.pay.pos,um,ut,cm,hg,ie,z0x0,z0x1,Z10,Z20]
    ·linarith only[h.q.hL,h.q.he.1,h.q.hi,h.b0,h.so,h.pay.pos,h.pay.pole.1,av,yn,ya,cm,hg,hw,z0x1,Z10,Z20]
   ·linarith only[h.q.hL,h.q.hi,h.b0,h.so,h.pay.pos,h.pay.pole.1,cm,ie,gr,her,z0x0,z0x1,Z10,Z15]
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
    ·linarith only[h.q.hc,h.q.he.1,h.q.hi,h.q.hv.1,h.b0,h.so,h.pay.pos,h.pay.pole.1,av,yn,ya,hg,hk,hL,Z10,Z11,Z20]
    ·linarith only[h.q.hc,h.q.he.1,h.q.hi,h.b0,h.so,h.pay.pos,ut,uv,hg,ie,hk,hL,Z10,Z11,Z20]
   ·rcases nu with Z20|Z20
    ·linarith only[h.q.hc,h.q.he.1,h.q.hi,h.q.hv.1,h.b0,h.so,h.pay.pos,h.pay.pole.1,av,yn,ya,hg,hk,Z10,Z11,Z13,Z20]
    ·linarith only[h.q.hc,h.q.he.1,h.q.hi,h.b0,h.so,h.pay.pos,ut,uv,hg,ie,hk,Z10,Z11,Z13,Z20]
   ·rcases nu with Z20|Z20
    ·linarith only[h.q.hc,h.q.he.1,h.q.hi,h.q.hv.1,h.b0,h.so,h.pay.pos,h.pay.pole.1,av,yn,ya,hg,hk,Z10,Z11,Z13,Z20]
    ·rcases step53 k (10) with Z30|Z30
     ·rcases ubS h.q.hp (by decide) (15) with Z40|Z40
      ·rcases h.cash67 with Z50|⟨Z50,Z51⟩
       ·linarith only[h.q.hc,h.q.he.2,h.b0,h.so,h.pay.pos,ut,hg,ie,hk,Z10,Z11,Z13,Z20,Z40,Z50]
       ·rcases ubS h.modT (by decide) (0) with Z60|Z60
        ·rcases step53 k (9) with Z70|Z70
         ·linarith only[h.q.hv.1,h.q.hv.2,h.b0,h.so,hg,hk,Z10,Z20,Z70]
         ·linarith only[h.q.hc,h.q.he.2,uv,av,hg,hk,Z10,Z11,Z13,Z20,Z40,Z50,Z51,Z60,Z70]
        ·linarith only[h.q.hc,h.b0,h.so,h.pay.pos,um,uv,hg,ie,hk,Z10,Z11,Z13,Z20,Z40,Z60]
      ·linarith only[h.q.hc,h.q.hv.1,h.b0,h.so,h.pay.pos,um,ut,ie,hk,g0x0,Z11,Z13,Z30,Z40]
     ·rcases ubS h.q.hp (by decide) (15) with Z40|Z40
      ·rcases h.cash67 with Z50|⟨Z50,Z51⟩
       ·linarith only[h.q.hc,h.q.he.2,h.pay.pos,ut,hg,ie,hk,Z10,Z11,Z13,Z20,Z30,Z40,Z50]
       ·linarith only[h.q.hc,h.q.he.2,h.pay.pos,um,av,hg,ie,hk,Z10,Z11,Z13,Z20,Z30,Z40,Z51]
      ·rcases h.cash67 with Z50|⟨Z50,Z51⟩
       ·linarith only[h.q.hc,h.q.he.1,h.q.hi,h.pay.pos,ut,ie,hk,g0x0,Z11,Z13,Z30,Z40,Z50]
       ·linarith only[h.q.hc,h.q.he.1,h.q.hi,h.pay.pos,um,av,ie,hk,g0x0,Z11,Z13,Z30,Z40,Z51]
   ·rcases nu with Z20|Z20
    ·linarith only[h.q.hc,h.q.he.1,h.q.hi,h.b0,h.so,h.pay.pos,h.pay.pole.1,un,ur,yn,ya,ie,hk,lmu,g0x0,Z12,Z20]
    ·linarith only[h.q.hc,h.q.he.1,h.q.hi,h.q.hr,h.q.hs,h.pay.pos,h.pay.pole.1,ue,ie,hk,g0x0,Z10,Z12]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,ubL,ubM] at y
   rcases nu with Z10|Z10
   ·linarith only[h.q.he.1,h.q.hi,h.b0,h.so,h.pay.pos,h.pay.pole.1,av,ur,yn,ya,cm,ie,hs,lmu,g0x0,y,Z10]
   ·rcases uca nuq with Z20|⟨Z20,Z21⟩
    ·linarith only[h.q.he.1,h.q.hi,h.b0,h.so,h.pay.pos,ut,uv,cm,ie,hk,lmu,g0x0,y,Z10,Z20]
    ·linarith only[h.q.hi,h.q.hr,h.q.hs,h.pay.pos,h.pay.pole.1,ur,cm,ie,hk,rv,g0x0,y,Z10,Z20]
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
   ·linarith only[h.q.hc,h.q.hv.1,h.b0,h.so,h.pay.pos,ut,av,hg,ie,hw,high.eq,la,wax0,wax1,wax2]
   ·rcases ubS h.q.hp (by decide) (28) with Z20|Z20
    ·linarith only[h.q.hc,h.q.hL,h.q.hv.1,h.b0,h.pay.pos,h.pay.pole.1,un,av,hg,ie,high.eq,la,wax0,wax1,Z20]
    ·rcases h.cash67 with Z30|⟨Z30,Z31⟩
     ·rcases ubS (show (a-a%2)%2=0 by omega) (by decide) (0) with Z40|Z40
      ·rcases step53 k (35) with Z50|Z50
       ·linarith only[h.q.hv.1,h.b0,h.so,ay,ie,high.eq,g0x0,wax0,Z20,Z40,Z50]
       ·linarith only[h.q.hc,h.q.hL,h.q.hi,h.pay.pos,un,ut,av,ie,high.eq,g0x0,wax0,wax1,Z20,Z50]
      ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hi,h.b0,h.so,h.pay.pos,ut,ya,hg,ie,high.eq,wax0,wax1,Z30,Z40]
     ·rcases h.uCases with Z40|⟨Z40,Z41,Z42,Z43,Z44⟩
      ·rcases ubS h.modT (by decide) (0) with Z50|Z50
       ·linarith only[Z30,Z40,Z50]
       ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hi,h.b0,h.so,h.pay.pos,ie,g0x0,wax0,wax1,Z20,Z40,Z50]
      ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hi,h.q.hv.1,h.b0,h.so,h.pay.pos,uv,hg,high.eq,wax0,wax1,Z30,Z42]
   ·rcases ubS h.q.hp (by decide) (25) with Z20|Z20
    ·linarith only[h.q.hc,h.q.hv.1,h.b0,h.pay.pos,h.pay.pole.1,un,av,hg,ie,high.eq,la,wax0,wax1,wax3,Z20]
    ·linarith only[h.q.hc,h.q.he.1,h.q.hi,h.b0,h.so,h.pay.pos,ut,av,ie,high.eq,g0x0,wax0,wax1,wax3,Z20]
   ·rcases ubS h.q.hp (by decide) (22) with Z20|Z20
    ·rcases h.vCases with Z30|⟨Z30,Z31,Z32,Z33,Z34,Z35⟩
     ·rcases step53 i (0) with Z40|Z40
      ·linarith only[h.q.hc,h.q.hL,h.q.hv.1,h.b0,h.pay.pos,ut,av,yn,ya,hg,high.eq,la,wax0,wax2,Z20,Z40]
      ·rcases h.cash67 with Z50|⟨Z50,Z51⟩
       ·rcases ubS h.q.hp (by decide) (21) with Z60|Z60
        ·linarith only[h.q.he.2,h.q.hv.1,h.q.hv.2,h.q.ha,h.b0,h.so,hg,high.eq,wax0,Z60]
        ·linarith only[h.q.hc,h.q.hL,h.q.hv.1,h.b0,h.so,h.pay.pos,ut,ie,g0x0,wax0,wax2,Z40,Z50,Z60]
       ·rcases ubS h.q.hp (by decide) (21) with Z60|Z60
        ·linarith only[h.q.he.2,h.q.hv.1,h.q.hv.2,h.q.ha,h.b0,h.so,hg,high.eq,wax0,Z60]
        ·rcases h.uCases with Z70|⟨Z70,Z71,Z72,Z73,Z74⟩
         ·linarith only[h.q.hc,h.q.hL,h.q.hv.1,h.b0,h.so,h.pay.pos,ie,g0x0,wax0,wax2,Z40,Z50,Z60,Z70]
         ·linarith only[h.q.he.2,h.q.hv.1,h.q.hv.2,h.b0,h.so,hg,high.eq,wax0,Z20,Z72]
     ·linarith only[h.q.he.2,hg,high.eq,wax0,Z20,Z31,Z33]
    ·rcases ubS (show (a-a%2)%2=0 by omega) (by decide) (1) with Z30|Z30
     ·rcases h.cash67 with Z40|⟨Z40,Z41⟩
      ·rcases ubS (show (a-a%2)%2=0 by omega) (by decide) (0) with Z50|Z50
       ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hi,h.pay.pos,ut,ay,ie,high.eq,g0x0,wax0,wax2,Z20,Z40,Z50]
       ·rcases h.vCases with Z60|⟨Z60,Z61,Z62,Z63,Z64,Z65⟩
        ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hi,h.b0,h.so,h.pay.pos,ut,g0x0,wax0,wax2,Z20,Z40,Z60]
        ·linarith only[ya,Z50,Z61]
      ·rcases h.uCases with Z50|⟨Z50,Z51,Z52,Z53,Z54⟩
       ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hi,h.b0,h.so,h.pay.pos,ie,g0x0,wax0,wax2,Z20,Z40,Z50]
       ·rcases ubS h.q.hp (by decide) (23) with Z60|Z60
        ·linarith only[h.q.hc,h.q.hL,h.q.hv.1,h.b0,h.so,h.pay.pos,uv,hg,ie,high.eq,wax0,wax2,Z40,Z52,Z60]
        ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hi,h.pay.pos,uv,ay,high.eq,g0x0,wax0,wax2,Z30,Z41,Z50,Z60]
     ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hi,h.b0,h.so,h.pay.pos,um,ut,ya,hg,ie,high.eq,wax0,wax2,Z30]
   ·rcases h.vCases with Z20|⟨Z20,Z21,Z22,Z23,Z24,Z25⟩
    ·rcases h.ubv high with ⟨Z30,Z31⟩|⟨Z30,Z31,Z32,Z33⟩|⟨Z30,Z31,Z32,Z33⟩|⟨Z30,Z31,Z32,Z33,Z34⟩|⟨Z30,Z31,Z32,Z33,Z34⟩
     ·rcases ubS h.q.hp (by decide) (21) with Z40|Z40
      ·rcases h.cash67 with Z50|⟨Z50,Z51⟩
       ·linarith only[Z30,Z50]
       ·rcases ubS h.modT (by decide) (23) with Z60|Z60
        ·rcases step53 i (0) with Z70|Z70
         ·linarith only[h.q.hc,h.pay.floor,av,yn,ya,high.eq,lm,g0x0,wax0,wax1,wax2,Z20,Z40,Z51,Z70]
         ·linarith only[h.q.hc,h.q.hv.1,av,ie,high.eq,high.w2,lm,g0x0,wax0,wax1,wax2,Z51,Z60,Z70]
        ·rcases ubS h.q.hp (by decide) (20) with Z70|Z70
         ·linarith only[h.q.he.2,h.q.hv.1,h.q.hv.2,h.q.ha,hg,lm,Z70]
         ·rcases h.uCases with Z80|⟨Z80,Z81,Z82,Z83,Z84⟩
          ·rcases step53 i (0) with Z90|Z90
           ·linarith only[h.q.hc,h.pay.floor,yn,ya,hg,high.eq,lm,wax0,wax1,wax2,Z20,Z40,Z60,Z80,Z90]
           ·linarith only[h.q.hc,h.q.hv.1,h.pay.floor,ie,high.eq,lm,g0x0,wax0,wax1,wax2,Z51,Z70,Z80,Z90]
          ·linarith only[h.q.he.2,h.q.hv.1,h.q.hv.2,hg,lm,Z40,Z82]
      ·rcases h.cash67 with Z50|⟨Z50,Z51⟩
       ·linarith only[Z30,Z50]
       ·rcases h.uCases with Z60|⟨Z60,Z61,Z62,Z63,Z64⟩
        ·linarith only[h.q.hc,h.q.he.1,h.q.hi,h.pay.floor,high.eq,lm,g0x0,wax0,wax1,wax2,Z20,Z40,Z51,Z60]
        ·linarith only[h.q.hc,h.q.he.1,h.pay.floor,um,ie,high.eq,lm,g0x0,wax0,wax1,wax2,Z20,Z51,Z62]
     ·rcases ubS h.q.hp (by decide) (21) with Z40|Z40
      ·rcases step53 i (0) with Z50|Z50
       ·rcases step53 p (194) with Z60|Z60
        ·linarith only[h.q.hv.1,h.q.ha,wax0,Z32,Z33,Z40,Z50,Z60]
        ·linarith only[h.q.hc,h.q.hv.1,ut,yn,ya,hg,high.eq,wax0,wax1,wax2,Z30,Z32,Z40,Z50,Z60]
       ·rcases ubS h.q.hp (by decide) (20) with Z60|Z60
        ·linarith only[h.q.he.2,h.q.hv.1,h.q.hv.2,h.q.ha,hg,lm,Z60]
        ·rcases ubS (show (a-a%2)%2=0 by omega) (by decide) (0) with Z70|Z70
         ·rcases step53 p (158) with Z80|Z80
          ·linarith only[h.q.he.2,h.q.hv.1,h.q.hv.2,ay,high.eq,g0x0,wax0,Z31,Z33,Z70,Z80]
          ·linarith only[h.q.hc,h.q.hv.1,ut,ay,ie,high.eq,g0x0,wax0,wax1,wax2,Z30,Z50,Z60,Z70,Z80]
         ·linarith only[h.q.he.2,ya,hg,high.eq,Z31,Z40,Z70]
      ·rcases h.ueM high with ⟨Z50,Z51⟩|Z50|⟨Z50,Z51,Z52,Z53⟩|⟨Z50,Z51,Z52,Z53⟩
       ·linarith only[Z30,Z50]
       ·linarith only[h.q.hc,h.q.he.1,h.q.hi,ut,high.eq,g0x0,wax0,wax1,wax2,Z20,Z30,Z33,Z40,Z50]
       ·linarith only[h.q.hc,h.q.he.1,h.q.hi,ut,high.eq,g0x0,wax0,wax1,wax2,Z20,Z30,Z31,Z51,Z53]
       ·linarith only[h.q.hc,h.q.hi,ut,high.eq,g0x0,wax0,wax1,wax2,Z20,Z30,Z31,Z40,Z52,Z53]
     ·rcases ubS h.q.hp (by decide) (20) with Z40|Z40
      ·linarith only[h.q.he.2,h.q.hv.2,h.q.ha,hg,lm,Z31,Z40]
      ·rcases step53 i (0) with Z50|Z50
       ·rcases ubS h.q.hp (by decide) (21) with Z60|Z60
        ·rcases step53 e (0) with Z70|Z70
         ·linarith only[h.q.hi,hg,high.w2,lm,Z31,Z32,Z60,Z70]
         ·rcases step53 k (53) with Z80|Z80
          ·linarith only[high.eq,lm,g0x0,wax0,Z50,Z70,Z80]
          ·linarith only[h.q.hc,h.b0,h.bi,ut,high.eq,g0x0,wax0,wax1,wax2,Z20,Z30,Z33,Z40,Z70,Z80]
        ·linarith only[h.q.hc,h.b0,h.bi,ut,high.eq,high.w5,g0x0,wax0,wax1,wax2,Z20,Z30,Z31,Z33,Z60]
       ·linarith only[h.q.he.2,Z20,Z31,Z50]
     ·linarith only[h.q.hc,h.q.he.1,h.q.hv.1,ut,ie,high.eq,lm,g0x0,wax0,wax1,wax2,Z30,Z31,Z33]
     ·linarith only[h.q.hc,h.q.he.1,h.q.hv.1,ut,ie,high.eq,lm,g0x0,wax0,wax1,wax2,Z30,Z31,Z33]
    ·rcases h.ubv high with ⟨Z30,Z31⟩|⟨Z30,Z31,Z32,Z33⟩|⟨Z30,Z31,Z32,Z33⟩|⟨Z30,Z31,Z32,Z33,Z34⟩|⟨Z30,Z31,Z32,Z33,Z34⟩
     ·linarith only[Z24,Z30]
     ·linarith only[h.q.hc,h.q.hi,h.pay.pole.1,ie,high.eq,high.w2,g0x0,wax0,wax1,wax2,Z20,Z21,Z25,Z33]
     ·linarith only[h.q.he.2,h.q.hi,high.w2,Z20,Z21,Z32]
     ·linarith only[ie,high.w2,Z20,Z21,Z31]
     ·linarith only[ie,high.w2,Z20,Z21,Z31]
   ·rcases se g0x0 wax0 with ⟨Z20,Z21⟩|Z20
    ·simp only at Z21
     rcases h.ubv high with ⟨Z30,Z31⟩|⟨Z30,Z31,Z32,Z33⟩|⟨Z30,Z31,Z32,Z33⟩|⟨Z30,Z31,Z32,Z33,Z34⟩|⟨Z30,Z31,Z32,Z33,Z34⟩
     ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.pay.floor,av,ie,high.eq,high.w2,lm,g0x0,wax0,Z21,Z31]
     ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,ut,ie,high.eq,high.w2,g0x0,wax0,Z21,Z30,Z31,Z33]
     ·linarith only[h.q.hc,h.q.hL,h.q.hi,ut,ie,high.w2,high.w5,lm,g0x0,wax0,Z21,Z30,Z31,Z33]
     ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,ut,ie,high.eq,lm,g0x0,wax0,Z21,Z30,Z31,Z33]
     ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,ut,ie,high.eq,lm,g0x0,wax0,Z21,Z30,Z31,Z33]
    ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.pay.floor,ut,av,ie,high.eq,high.w2,lm,g0x0,wax1,Z20]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,ubL,ubM] at y
   linarith only[h.q.hL,h.q.he.1,h.q.hi,h.b0,h.pay.pos,h.pay.pole.1,un,av,ie,high.eq,lm,la,g0x0,g0x1,y]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,ubL,ubM] at y
   rcases hb3 g0x0 with Z10|⟨Z10,Z11,Z12⟩|Z10
   ·linarith only[h.q.hL,h.q.he.1,h.q.hv.1,h.b0,h.pay.pos,h.pay.pole.1,ut,av,cm,ie,high.eq,la,g0x0,y,Z10]
   ·linarith only[h.q.he.1,h.q.hi,h.q.hv.1,h.b0,h.so,h.pay.pos,h.pay.pole.1,av,cm,high.w2,lm,g0x0,y,Z10,Z11]
   ·linarith only[h.q.hL,h.q.he.1,h.q.hv.1,h.pay.floor,ut,av,cm,ie,high.eq,high.w2,lm,g0x0,y,Z10]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,ubL,ubM] at y
   linarith only[h.q.hL,h.q.he.1,h.q.hi,h.b0,h.pay.pos,h.pay.pole.1,un,av,ie,high.eq,lm,la,g0x0,g0x1,y]
end ProximityPrize.SubmissionBinaryLower.ube.ubf
end
namespace ProximityPrize.SubmissionBinaryLower.uga.Frame
open Lean (RArray)
open FQ RationalRows ube.ubf
set_option maxRecDepth 25000
set_option maxHeartbeats 240000000
theorem LF5240 (z:Site74) (pay:∀ (d:Line53),ub6 .f 64 d → 0≤d.total 64 z.db (2*z.dt+z.du) z.back z.dt z.x14 ((z.x18-z.x19)/2) z.x10 (z.x17+z.x15-z.x19) (z.x15-2*z.x19) (z.x4+z.x5) z.x5 z.x6 (z.x8-z.x27) z.joint z.cr z.xr z.sr):F5240 z:=by
 have h:=pay ⟨11234468,11234468,-14822845,2503150,9397309,-11900318,-565019,0,4292385,20732576,305411,597584,-6718484,0,441467,0,165090⟩ ⟨by decide,by decide,by decide,cast75xj165k0⟩
 change (7637362949504+((-610822)*z.back+((-8584770)*z.cr+(29937256*z.db+(62876080*z.dt+(23800918*z.du+((-41465152)*z.joint+((-330180)*z.sr+((-2503150)*z.x10+((-1130038)*z.x14+(5006018*z.x15+((-18794618)*z.x17+(7283503*z.x18+((-36090157)*z.x19+((-22468936)*z.x4+((-22468936)*z.x5+29645690*z.x6))))))))))))))))≤0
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
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ez,ezr,erz,kz,kwz,az,ar⟩:=h.noG hz
  simp only[Zero,ubq,psiSpec] at mix
  change Zero45 _ _ _ _ _ at cost
  simp only[Zero,urn,eSpec] at jet
  rcases cost with ⟨z0x0,z0x1,z0x2,z0x3⟩|⟨z0x0,z0x1⟩|⟨z0x0,z0x1⟩|⟨z0x0,z0x1⟩|⟨z0x0,z0x1⟩
  ·have yj:0≤yJ:=by clear * - jet z0x0 h;have:=h.cz;omega
   rcases uqn (mix) z0x0 (by decide) with ⟨Z10,Z11,Z12,Z13⟩|⟨Z10,Z11,Z12,Z13,Z14⟩
   ·rcases h.ucJ with ⟨Z20,Z21⟩|⟨Z20,Z21⟩|⟨Z20,Z21,Z22,Z23⟩|⟨Z20,Z21,Z22,Z23⟩|⟨Z20,Z21,Z22,Z23⟩|⟨Z20,Z21,Z22,Z23⟩|⟨Z20,Z21,Z22,Z23⟩
    ·rcases h.fix with Z30|⟨Z30,Z31,Z32⟩
     ·linarith only[le_max_right (T-2) 0,Z20,Z30]
     ·rcases ubS h.modT (by decide) (0) with Z40|Z40
      ·linarith only[le_max_right (T-2) 0,h.q.hc,h.q.he.2,h.q.hi,h.q.hv.1,h.bi,h.so,h.cz,h.pay.pos,ezr,z0x0,z0x1,z0x3,Z13,yj,Z20,Z40]
      ·linarith only[le_max_right (T-2) 0,h.q.hc,h.q.hr,h.bi,h.cz,h.pay.pos,re,un,ue,erz,z0x0,z0x1,z0x3,Z13,yj,Z31,Z40]
    ·rcases ubS h.q.hp (by decide) (0) with Z30|Z30
     ·rcases step53 i (0) with Z40|Z40
      ·rcases ubS (show (a-a%2)%2=0 by omega) (by decide) (0) with Z50|Z50
       ·linarith only[le_max_right (T-2) 0,h.q.hc,h.q.hr,h.b0,h.bi,h.cz,h.pay.pos,re,un,ut,ezr,erz,z0x0,z0x1,z0x3,Z13,yj]
       ·linarith only[le_max_right (T-2) 0,h.q.hc,h.b0,h.bi,h.cz,h.pay.pos,h.limit,re,un,ut,ya,ezr,erz,z0x0,z0x1,z0x3,Z13,yj,Z50]
      ·rcases step53 k (-1) with Z50|Z50
       ·linarith only[le_max_right (T-2) 0,h.q.hc,h.q.hv.1,h.q.hr,h.so,h.cz,h.pay.pos,h.pay.pole.1,uk,ez,z0x1,z0x3,Z10,Z13,yj,Z40,Z50]
       ·linarith only[le_max_right (T-2) 0,h.q.hc,h.q.hv.1,h.q.hr,h.bi,h.cz,h.pay.pos,h.pay.pole.1,ez,ezr,z0x0,z0x1,z0x3,Z13,yj,Z40,Z50]
     ·rcases h.vCases with Z40|⟨Z40,Z41,Z42,Z43,Z44,Z45⟩
      ·linarith only[le_max_right (T-2) 0,h.q.hc,h.q.he.2,h.q.hi,h.bi,h.so,h.cz,h.pay.pos,ut,z0x0,z0x1,z0x3,Z13,yj,Z20,Z30,Z40]
      ·linarith only[le_max_right (T-2) 0,h.q.hc,h.q.he.1,h.q.hi,h.q.hv.2,h.bi,h.cz,h.pay.pos,h.pay.pole.1,z0x0,z0x1,z0x3,Z13,yj,Z21,Z30,Z41,Z45]
    ·linarith only[le_max_right (T-2) 0,h.q.hc,h.q.he.2,h.q.hi,h.bi,h.cz,h.pay.pos,ut,ez,erz,z0x0,z0x1,z0x3,Z13,yj,Z20,Z21,Z22]
    ·linarith only[le_max_right (T-2) 0,h.q.hc,h.q.he.2,h.q.hi,h.bi,h.cz,h.pay.pos,ut,ez,erz,z0x0,z0x1,z0x3,Z13,yj,Z20,Z21,Z22]
    ·rcases ubS (show (a-a%2)%2=0 by omega) (by decide) (0) with Z30|Z30
     ·linarith only[le_max_right (T-2) 0,h.q.hc,h.q.hi,h.bi,h.cz,h.pay.pos,ut,ay,ez,erz,z0x0,z0x1,z0x3,Z13,yj,Z20,Z21,Z22,Z30]
     ·linarith only[le_max_right (T-2) 0,h.q.hc,h.q.he.2,h.q.hi,h.q.hv.1,h.bi,h.cz,h.pay.pos,ut,ya,erz,z0x0,z0x1,z0x3,Z13,yj,Z20,Z21,Z30]
    ·linarith only[le_max_right (T-2) 0,h.q.hc,h.q.he.2,h.q.hv.1,h.bi,h.cz,ut,ez,erz,z0x0,z0x1,z0x3,Z13,yj,Z20,Z21,Z22,Z23]
    ·linarith only[le_max_right (T-2) 0,h.q.hc,h.q.hv.1,h.bi,h.so,h.cz,ut,ez,erz,z0x0,z0x1,z0x3,Z13,yj,Z20,Z21,Z22,Z23]
   ·linarith only[le_max_right (T-2) 0,h.q.hc,h.q.hi,h.bi,h.so,h.pay.pos,h.pay.pole.1,un,ue,ezr,erz,z0x0,z0x1,z0x3,Z13,Z14,yj]
  ·have yj:-512≤yJ:=by clear * - jet z0x0 h;have:=h.cz;omega
   rcases uhz (mix) z0x0 (by decide) with ⟨Z10,Z11⟩|⟨Z10,Z11,Z12⟩
   ·rcases h.cash67 with Z20|⟨Z20,Z21⟩
    ·rcases ubS h.q.hp (by decide) (42) with Z30|Z30
     ·rcases h.noGPay with Z40|⟨Z40,Z41⟩|Z40
      ·linarith only[le_max_right (T-2) 0,h.q.hv.1,h.q.hv.2,ez,az,hz.hw,z0x0,Z30,Z40]
      ·linarith only[le_max_right (T-2) 0,Z20,Z40]
      ·rcases h.ucJ with ⟨Z50,Z51⟩|⟨Z50,Z51⟩|⟨Z50,Z51,Z52,Z53⟩|⟨Z50,Z51,Z52,Z53⟩|⟨Z50,Z51,Z52,Z53⟩|⟨Z50,Z51,Z52,Z53⟩|⟨Z50,Z51,Z52,Z53⟩
       ·linarith only[le_max_right (T-2) 0,Z20,Z50]
       ·linarith only[le_max_right (T-2) 0,h.q.hc,h.q.hL,h.q.he.2,h.q.hv.1,h.bi,h.cz,h.limit,un,ut,ez,ezr,z0x0,z0x1,Z11,yj,Z40,Z51]
       ·linarith only[le_max_right (T-2) 0,h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.bi,h.cz,h.limit,ut,erz,z0x0,z0x1,Z11,yj,Z20,Z53]
       ·rcases h.zero67 with Z60|Z60|Z60|⟨Z60,Z61⟩|Z60|Z60|Z60
        ·linarith only[le_max_right (T-2) 0,Z20,Z60]
        ·linarith only[le_max_right (T-2) 0,Z51,Z60]
        ·linarith only[le_max_right (T-2) 0,h.q.hc,h.q.hL,h.q.he.1,h.q.hr,h.bi,h.cz,h.limit,ut,ez,erz,z0x0,z0x1,Z11,yj,Z20,Z53,Z60]
        ·linarith only[le_max_right (T-2) 0,h.q.hc,h.q.hL,h.q.hv.1,h.bi,h.cz,h.limit,un,ut,ez,ezr,erz,z0x0,z0x1,Z11,yj,Z53,Z61]
        ·linarith only[le_max_right (T-2) 0,h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.q.hr,h.bi,h.cz,ut,ez,erz,z0x0,z0x1,Z11,yj,Z20,Z53,Z60]
        ·linarith only[le_max_right (T-2) 0,h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.q.hr,h.bi,h.cz,h.limit,ut,ez,erz,z0x0,z0x1,Z11,yj,Z20,Z60]
        ·linarith only[le_max_right (T-2) 0,h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.q.hr,h.bi,h.cz,h.limit,ut,ez,erz,z0x0,z0x1,Z11,yj,Z20,Z60]
       ·linarith only[le_max_right (T-2) 0,h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.q.hr,h.bi,h.cz,ut,ez,erz,z0x0,z0x1,Z11,yj,Z20,Z52,Z53]
       ·rcases h.zero67 with Z60|Z60|Z60|⟨Z60,Z61⟩|Z60|Z60|Z60
        ·linarith only[le_max_right (T-2) 0,Z20,Z60]
        ·linarith only[le_max_right (T-2) 0,Z51,Z60]
        ·linarith only[le_max_right (T-2) 0,h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.q.hr,h.bi,h.cz,h.limit,ut,ez,erz,z0x0,z0x1,Z11,yj,Z20,Z60]
        ·linarith only[le_max_right (T-2) 0,h.q.hc,h.q.hL,h.q.hv.1,h.q.hv.2,h.q.hr,h.bi,h.cz,h.limit,un,ut,ezr,hz.hw,z0x0,z0x1,Z11,yj,Z60]
        ·linarith only[le_max_right (T-2) 0,h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.q.hr,h.bi,h.cz,ut,ez,erz,z0x0,z0x1,Z11,yj,Z20,Z53,Z60]
        ·linarith only[le_max_right (T-2) 0,h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.q.hr,h.bi,h.cz,h.limit,ut,ez,erz,z0x0,z0x1,Z11,yj,Z20,Z60]
        ·linarith only[le_max_right (T-2) 0,h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.q.hr,h.bi,h.cz,h.limit,ut,ez,erz,z0x0,z0x1,Z11,yj,Z20,Z60]
       ·rcases h.zero67 with Z60|Z60|Z60|⟨Z60,Z61⟩|Z60|Z60|Z60
        ·linarith only[le_max_right (T-2) 0,Z20,Z60]
        ·linarith only[le_max_right (T-2) 0,Z51,Z60]
        ·rcases h.ucM with Z70|Z70|Z70|Z70|⟨Z70,Z71⟩|Z70|Z70|Z70
         ·linarith only[le_max_right (T-2) 0,Z20,Z70]
         ·linarith only[le_max_right (T-2) 0,Z51,Z70]
         ·linarith only[le_max_right (T-2) 0,h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.q.hr,h.bi,h.cz,ut,erz,z0x0,z0x1,Z11,yj,Z20,Z53,Z60,Z70]
         ·linarith only[le_max_right (T-2) 0,h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.bi,h.cz,h.limit,un,ut,ez,ezr,erz,z0x0,z0x1,Z11,yj,Z70]
         ·linarith only[le_max_right (T-2) 0,h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.bi,h.cz,h.limit,un,ut,ez,ezr,erz,z0x0,z0x1,Z11,yj,Z71]
         ·linarith only[le_max_right (T-2) 0,h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.bi,h.cz,un,ut,ez,ezr,erz,z0x0,z0x1,Z11,yj,Z53,Z70]
         ·linarith only[le_max_right (T-2) 0,h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.bi,h.cz,h.limit,un,ut,ez,ezr,erz,z0x0,z0x1,Z11,yj,Z70]
         ·linarith only[le_max_right (T-2) 0,h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.bi,h.cz,h.limit,un,ut,ez,ezr,erz,z0x0,z0x1,Z11,yj,Z70]
        ·linarith only[le_max_right (T-2) 0,h.q.hc,h.q.hL,h.q.he.1,h.q.hr,h.bi,h.cz,h.limit,ut,ez,erz,z0x0,z0x1,Z11,yj,Z20,Z60,Z61]
        ·linarith only[le_max_right (T-2) 0,h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.q.hr,h.bi,h.cz,ut,ez,erz,z0x0,z0x1,Z11,yj,Z20,Z53,Z60]
        ·linarith only[le_max_right (T-2) 0,h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.q.hr,h.bi,h.cz,h.limit,ut,ez,erz,z0x0,z0x1,Z11,yj,Z20,Z60]
        ·linarith only[le_max_right (T-2) 0,h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.q.hr,h.bi,h.cz,h.limit,ut,ez,erz,z0x0,z0x1,Z11,yj,Z20,Z60]
     ·linarith only[le_max_right (T-2) 0,h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.bi,h.cz,h.pay.floor,ut,ez,erz,az,z0x0,z0x1,Z11,yj,Z20,Z30]
    ·linarith only[le_max_right (T-2) 0,h.q.hc,h.q.hL,h.q.hi,h.q.hr,h.bi,h.cz,ur,ue,erz,az,hz.hw,z0x0,z0x1,Z11,yj,Z20,Z21]
   ·linarith only[le_max_right (T-2) 0,h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.bi,um,ut,rb,ez,ezr,hz.hw,z0x0,z0x1,Z11,Z12,yj]
  ·have yj:-1024≤yJ:=by clear * - jet z0x0 h;have:=h.cz;omega
   obtain ⟨Z10,Z11⟩:=ugc (mix) z0x0 (by decide)
   rcases h.noGPay with Z20|⟨Z20,Z21⟩|Z20
   ·linarith only[le_max_right (T-2) 0,h.q.he.1,h.q.hv.1,h.q.hv.2,h.b0,h.so,az,hz.hw,z0x0,Z20]
   ·linarith only[le_max_right (T-2) 0,h.q.hc,h.q.hL,h.q.he.1,h.q.hr,h.bi,h.cz,h.pay.floor,ez,ezr,erz,az,hz.hw,z0x0,z0x1,Z11,yj,Z21]
   ·rcases h.ucJ with ⟨Z30,Z31⟩|⟨Z30,Z31⟩|⟨Z30,Z31,Z32,Z33⟩|⟨Z30,Z31,Z32,Z33⟩|⟨Z30,Z31,Z32,Z33⟩|⟨Z30,Z31,Z32,Z33⟩|⟨Z30,Z31,Z32,Z33⟩
    ·linarith only[le_max_right (T-2) 0,h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.q.hr,h.bi,h.cz,ez,ezr,az,hz.hw,z0x0,z0x1,Z11,yj,Z20,Z31]
    ·linarith only[le_max_right (T-2) 0,h.q.hc,h.q.hL,h.q.he.2,h.q.hv.1,h.bi,h.cz,h.limit,un,ut,ez,ezr,z0x0,z0x1,Z11,yj,Z20,Z31]
    ·linarith only[le_max_right (T-2) 0,h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.bi,h.cz,h.limit,ut,erz,z0x0,z0x1,Z11,yj,Z30,Z33]
    ·linarith only[le_max_right (T-2) 0,h.q.hc,h.q.hL,h.q.he.2,h.q.hv.1,h.bi,h.cz,h.limit,un,ut,ez,ezr,erz,z0x0,z0x1,Z11,yj,Z33]
    ·linarith only[le_max_right (T-2) 0,h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.q.hr,h.bi,h.cz,ut,ez,erz,z0x0,z0x1,Z11,yj,Z30,Z32,Z33]
    ·linarith only[le_max_right (T-2) 0,h.q.hc,h.q.hL,h.q.he.2,h.q.hi,h.bi,h.cz,h.limit,un,ut,ez,ezr,z0x0,z0x1,Z11,yj,Z20,Z33]
    ·linarith only[le_max_right (T-2) 0,h.q.hc,h.q.hL,h.q.he.2,h.q.hi,h.bi,h.cz,h.limit,un,ut,ez,ezr,z0x0,z0x1,Z11,yj,Z20,Z33]
  ·have yj:-1024≤yJ:=by clear * - jet z0x0 h;have:=h.cz;omega
   obtain ⟨Z10,Z11⟩:=ugT (mix) z0x0 (by decide)
   linarith only[le_max_right (T-2) 0,h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.bi,h.cz,um,ut,rb,ez,ezr,erz,z0x0,z0x1,Z11,yj]
  ·have yj:-1024≤yJ:=by clear * - jet z0x0 h;have:=h.cz;omega
   rcases uqo (mix) z0x0 (by decide) with ⟨Z10,Z11,Z12⟩|⟨Z10,Z11,Z12⟩|⟨Z10,Z11⟩
   ·linarith only[le_max_right (T-2) 0,h.q.hc,h.q.hL,h.q.he.2,h.q.hi,h.bi,h.cz,h.pay.pos,ut,uk,ez,kz,kwz,z0x0,z0x1,Z12,yj]
   ·linarith only[le_max_right (T-2) 0,h.q.hc,h.q.hL,h.q.he.2,h.q.hi,h.bi,h.pay.pos,ut,uk,ez,kz,kwz,z0x0,z0x1,Z11,Z12,yj]
   ·linarith only[le_max_right (T-2) 0,h.q.hc,h.q.hL,h.q.he.2,h.q.hi,h.bi,h.cz,h.pay.pos,ut,uk,ez,kz,kwz,z0x1,Z10,Z11,yj]
 ·intro k r e w a H G c b v i p T u z L xT yT yW yJ h lev hb0 hg ie hw hf hp cost mix jet
  norm_num[ubJ] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ef,gr,her,lf⟩:=h.outside hg hw hf
  obtain ⟨cost,more⟩:=cost
  simp only[ubq,psiSpec] at mix
  have yj:-1024≤yJ:=by norm_num[urn,eSpec] at jet;exact jet
  rcases cost with ⟨z0x0,z0x1⟩|⟨z0x0,z0x1⟩|⟨z0x0,z0x1,z0x2⟩|⟨z0x0,z0x1,z0x2⟩|⟨z0x0,z0x1⟩
  ·rcases ulh (ucN mix hp) z0x0 (by decide) with ⟨Z10,Z11⟩|⟨Z10,Z11,Z12⟩
   ·rcases hf with Z20|Z20
    ·linarith only[le_max_right (T-2) 0,h.q.hL,h.q.hi,h.q.hv.2,h.q.hK,h.bi,h.cz,h.pay.floor,ut,av,uk,cm,hg,ie,lf,z0x1,Z11,yj,Z20]
    ·linarith only[le_max_right (T-2) 0,h.q.hL,h.q.he.1,h.q.hi,h.q.hv.1,h.bi,h.so,h.cz,h.pay.pos,h.pay.pole.1,av,yn,ya,cm,hg,z0x0,z0x1,Z11,yj,Z20]
   ·rcases hf with Z20|Z20
    ·linarith only[le_max_right (T-2) 0,h.q.hL,h.q.hi,h.bi,h.so,h.cz,h.pay.pos,un,ut,uv,cm,hg,ie,z0x1,Z10,Z12,yj,Z20]
    ·linarith only[le_max_right (T-2) 0,h.q.hL,h.q.he.1,h.q.hi,h.q.hv.1,h.bi,h.so,h.cz,h.pay.pos,h.pay.pole.1,av,yn,ya,cm,hg,z0x0,z0x1,Z12,yj,Z20]
  ·obtain ⟨Z10,Z11,Z12⟩:=uet (ucN mix hp) z0x0 (by decide)
   rcases hf with Z20|Z20
   ·linarith only[le_max_right (T-2) 0,h.q.hL,h.q.hi,h.bi,h.so,h.cz,h.pay.pos,un,ut,uv,cm,hg,ie,z0x0,z0x1,Z12,yj,Z20]
   ·rcases h.far1 hg more z0x0 with Z30|Z30
    ·rcases ubS h.q.hp (by decide) (140) with Z40|Z40
     ·linarith only[le_max_right (T-2) 0,h.q.hL,h.q.he.2,h.q.hv.1,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,av,yn,ya,cm,hg,z0x0,z0x1,Z12,yj,Z20,Z40]
     ·rcases h.bucket hg with Z50|⟨Z50,Z51⟩|⟨Z50,Z51⟩|⟨Z50,Z51⟩
      ·linarith only[le_max_right (T-2) 0,h.q.hc,h.q.hL,h.q.he.1,h.q.hi,h.bi,h.so,h.cz,h.pay.pos,ut,av,ie,z0x0,z0x1,Z12,yj,Z20,Z40,Z50]
      ·linarith only[le_max_right (T-2) 0,h.q.hL,h.q.he.1,h.q.hi,h.q.hv.1,h.bi,h.so,h.cz,h.pay.pos,h.pay.pole.1,av,yn,ya,z0x0,z0x1,Z12,yj,Z20,Z50,Z51]
      ·linarith only[le_max_right (T-2) 0,h.q.hL,h.q.he.1,h.q.hi,h.bi,h.so,h.cz,h.pay.pos,h.pay.pole.1,ut,av,yn,ya,cm,z0x0,z0x1,Z12,yj,Z20,Z50]
      ·linarith only[le_max_right (T-2) 0,h.q.hL,h.q.he.1,h.q.hi,h.bi,h.so,h.cz,h.pay.pos,h.pay.pole.1,ut,av,yn,ya,z0x0,z0x1,Z12,yj,Z20,Z50,Z51]
    ·linarith only[le_max_right (T-2) 0,h.q.hL,h.q.he.1,h.q.hi,h.bi,h.so,h.cz,h.pay.pos,h.pay.pole.1,ut,av,yn,ya,cm,z0x0,z0x1,Z12,yj,Z20,Z30]
  ·rcases umh (ucN mix hp) z0x0 (by decide) with ⟨Z10,Z11,Z12⟩|⟨Z10,Z11⟩
   ·linarith only[le_max_right (T-2) 0,h.q.hi,h.q.hv.2,h.bi,h.so,h.cz,h.pay.pos,ut,uv,cm,ie,gr,her,z0x0,z0x2,Z11,Z12,yj]
   ·linarith only[le_max_right (T-2) 0,h.q.hL,h.q.hi,h.q.hv.2,h.bi,h.cz,h.pay.floor,ut,uv,av,cm,ie,hw,gr,her,z0x2,Z10,Z11,yj]
  ·obtain ⟨Z10,Z11⟩:=uqh (ucN mix hp) z0x0 (by decide)
   linarith only[le_max_right (T-2) 0,h.q.hL,h.q.hv.2,h.b0,h.bi,h.cz,h.pay.floor,ut,uv,av,cm,ie,hw,gr,her,z0x0,z0x2,Z11,yj]
  ·obtain ⟨Z10,Z11⟩:=uqi (ucN mix hp) z0x0 (by decide)
   linarith only[le_max_right (T-2) 0,h.q.hL,h.q.hv.2,h.b0,h.bi,h.cz,h.pay.floor,ut,uv,av,cm,ie,hw,gr,her,z0x0,z0x1,Z11,yj]
 ·intro k r e w a H G c b v i p T u z L xT yT yW yJ h lev hg ie hk hs hv hL hX cost mix jet logs
  norm_num[ubJ] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have rv:2*v≤r:=by have :=h.q.hv;have :=h.q.hr;by_cases t:v=1<;>[have :=hv t;skip]<;>omega
  obtain ⟨M,nu,lmu,xmu,nuq,rest,eqn⟩:=cost
  obtain ⟨R,nu2,lmu2,xmu2,nuq2,rest2,eqn2⟩:=mix
  obtain ⟨U67,nu,lmu,xmu,nuq,um67,ur67⟩:=uq7 nu lmu xmu nuq nu2 lmu2 xmu2 nuq2
  obtain ⟨D,nu3,lmu3,xmu3,nuq3,rest3,eqn3⟩:=jet
  rcases h.step hg with g0x0|g0x0
  ·specialize eqn g0x0
   simp only[Mode53.spec,ubL,ubM] at eqn
   specialize eqn2 g0x0
   simp only[ubq,psiSpec] at eqn2
   specialize eqn3 g0x0
   simp only[urn,eSpec] at eqn3
   obtain ⟨U75,nu,lmu,xmu,nuq,lo,ud⟩:=uq7 nu lmu xmu nuq nu3 lmu3 xmu3 nuq3
   rcases align75e1 eqn (lo.trans um67) eqn2 (lo.trans ur67) eqn3 ud (by decide) with ⟨⟨wx0,wx1⟩,⟨wx2,wx3⟩,yj⟩|⟨⟨wx0,wx1,wx2,wx3⟩,⟨wx4,wx5,wx6,wx7⟩,yj⟩|⟨⟨wx0,wx1,wx2,wx3⟩,⟨wx4,wx5,wx6,wx7⟩,yj⟩|⟨⟨wx0,wx1,wx2⟩,⟨wx3,wx4,wx5⟩,yj⟩
   ·rcases nu with Z20|Z20
    ·linarith only[le_max_right (T-2) 0,h.q.hc,h.q.he.1,h.q.hi,h.q.hv.1,h.bi,h.so,h.cz,h.pay.pos,h.pay.pole.1,av,yn,ya,hg,hs,hL,wx0,wx1,wx3,yj,Z20]
    ·linarith only[le_max_right (T-2) 0,h.q.hc,h.q.hi,h.q.hv.2,h.bi,h.so,h.cz,h.pay.pos,h.pay.pole.1,uv,hg,ie,hs,hL,wx0,wx1,wx3,yj,Z20]
   ·rcases nu with Z20|Z20
    ·linarith only[le_max_right (T-2) 0,h.q.hc,h.q.he.1,h.q.hi,h.q.hv.1,h.bi,h.so,h.cz,h.pay.pos,h.pay.pole.1,av,yn,ya,hg,hs,wx0,wx1,wx3,wx7,yj,Z20]
    ·linarith only[le_max_right (T-2) 0,h.q.hc,h.q.hi,h.q.hv.2,h.bi,h.so,h.cz,h.pay.pos,h.pay.pole.1,uv,hg,ie,hs,wx0,wx1,wx3,wx7,yj,Z20]
   ·rcases nu with Z20|Z20
    ·linarith only[le_max_right (T-2) 0,h.q.hc,h.q.he.1,h.q.hi,h.q.hv.1,h.bi,h.so,h.cz,h.pay.pos,h.pay.pole.1,av,yn,ya,hg,hs,wx0,wx1,wx3,wx7,yj,Z20]
    ·linarith only[le_max_right (T-2) 0,h.q.hc,h.q.hi,h.q.hv.2,h.bi,h.so,h.cz,h.pay.pos,h.pay.pole.1,uv,hg,ie,hs,wx0,wx1,wx3,wx7,yj,Z20]
   ·rcases nu with Z20|Z20
    ·linarith only[le_max_right (T-2) 0,h.q.hc,h.q.he.1,h.q.hi,h.bi,h.so,h.cz,h.pay.pos,h.pay.pole.1,av,ur,yn,ya,hs,rv,lmu,g0x0,wx2,wx5,yj,Z20]
    ·linarith only[le_max_right (T-2) 0,h.q.hc,h.q.he.1,h.q.hi,h.bi,h.so,h.cz,h.pay.pos,h.pay.pole.1,un,ur,hs,rv,g0x0,wx0,wx2,wx5,yj]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,ubL,ubM] at y
   have y2:=rest2 (by omega)
   simp only[ubq,psiSpec] at y2
   have y71:-768+3*U67≤yT:=by linarith only[y,um67]
   have w71:-512+2*U67≤yW:=by linarith only[y2,ur67]
   have yj:=rest3 (by omega)
   norm_num[urn,eSpec] at yj
   rcases nu with Z10|Z10
   ·linarith only[le_max_right (T-2) 0,h.q.he.1,h.q.hi,h.q.hv.1,h.bi,h.so,h.cz,h.pay.pos,h.pay.pole.1,av,yn,ya,cm,hs,hL,lmu,g0x0,y71,w71,yj,Z10]
   ·rcases uca nuq with Z20|⟨Z20,Z21⟩
    ·linarith only[le_max_right (T-2) 0,h.q.hi,h.q.hv.2,h.bi,h.so,h.cz,h.pay.pos,h.pay.pole.1,uv,cm,ie,hs,lmu,g0x0,y71,w71,yj,Z10,Z20]
    ·rcases ubS (show (a-a%2)%2=0 by omega) (by decide) (0) with Z30|Z30
     ·linarith only[le_max_right (T-2) 0,h.q.he.1,h.q.hi,h.bi,h.so,h.cz,h.pay.pos,h.pay.pole.1,ut,ur,cm,hs,rv,g0x0,y71,w71,yj,Z10,Z20]
     ·linarith only[le_max_right (T-2) 0,h.q.hi,h.bi,h.so,h.cz,h.pay.pos,h.limit,ut,ur,ya,cm,ie,hs,rv,g0x0,y71,w71,yj,Z20,Z21,Z30]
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
   specialize jm g0x0
   simp only[Main,urn,eSpec] at jm
   rcases one with ⟨wax0,wax1,wax2,wax3⟩|⟨wax0,wax1,wax2⟩|⟨wax0,wax1,wax2⟩|⟨wax0,wax1⟩|⟨wax0,wax1,wax2,wax3⟩|⟨wax0,wax1,wax2⟩|⟨wax0,wax1,wax2,_⟩|⟨wax0,wax1⟩
   ·have yj:-1024≤yJ:=by clear * - jm wax0;omega
    obtain ⟨Z20,Z21,Z22,Z23⟩:=compatibleMain67x0 (extra) wax0 (by decide)
    linarith only[le_max_right (T-2) 0,h.q.hv.1,h.q.hv.2,h.q.ha,h.b0,h.so,hg,hw,high.eq,wax0]
   ·have yj:0≤yJ:=by clear * - jm wax0;omega
    obtain ⟨Z20,Z21,Z22⟩:=compatibleMain67x1 (extra) wax0 (by decide)
    linarith only[le_max_right (T-2) 0,h.q.hv.1,h.q.hv.2,h.q.ha,h.b0,h.so,hg,hw,high.eq,wax0]
   ·have yj:-512≤yJ:=by clear * - jm wax0;omega
    obtain ⟨Z20,Z21,Z22⟩:=uqj (extra) wax0 (by decide)
    linarith only[le_max_right (T-2) 0,h.q.hc,h.q.hv.1,h.b0,h.so,h.cz,h.pay.pos,ut,av,yn,ya,hg,ie,hw,high.eq,wax0,wax1,wax2,Z22,yj]
   ·have yj:-512≤yJ:=by clear * - jm wax0;omega
    obtain ⟨Z20,Z21⟩:=uqk (extra) wax0 (by decide)
    rcases ubS h.q.hp (by decide) (115) with Z30|Z30
    ·rcases step53 i (0) with Z40|Z40
     ·rcases step53 e (0) with Z50|Z50
      ·linarith only[le_max_right (T-2) 0,h.q.hv.1,h.q.ha,h.b0,h.so,hg,high.eq,wax0,Z30,Z40,Z50]
      ·rcases ubS h.q.hp (by decide) (114) with Z60|Z60
       ·linarith only[le_max_right (T-2) 0,h.q.he.2,h.q.hv.1,h.q.ha,h.b0,hg,high.eq,la,wax0,Z40,Z60]
       ·rcases h.vCases with Z70|⟨Z70,Z71,Z72,Z73,Z74,Z75⟩
        ·linarith only[le_max_right (T-2) 0,h.q.hc,h.q.hL,h.b0,h.bi,h.cz,h.pay.pos,ut,av,hg,high.eq,la,wax0,wax1,Z21,yj,Z50,Z60,Z70]
        ·linarith only[le_max_right (T-2) 0,h.q.he.2,hg,high.eq,wax0,Z30,Z71,Z73]
     ·linarith only[le_max_right (T-2) 0,h.q.hc,h.q.hL,h.q.hv.1,h.b0,h.cz,h.pay.pos,ut,av,yn,ya,hg,ie,high.eq,la,wax0,wax1,Z21,yj,Z40]
    ·linarith only[le_max_right (T-2) 0,h.q.hc,h.q.hL,h.q.he.1,h.q.hi,h.bi,h.so,h.cz,h.pay.pos,ut,av,ie,high.eq,g0x0,wax0,wax1,Z21,yj,Z30]
   ·have yj:-1024≤yJ:=by clear * - jm wax0;omega
    obtain ⟨Z20,Z21,Z22,Z23⟩:=uql (extra) wax0 (by decide)
    rcases ubS h.q.hp (by decide) (102) with Z30|Z30
    ·rcases step53 i (0) with Z40|Z40
     ·linarith only[le_max_right (T-2) 0,h.q.hc,h.q.hv.1,h.b0,h.bi,h.cz,h.pay.pos,h.pay.pole.1,av,yn,ya,hg,high.eq,la,wax0,wax1,wax3,Z23,yj,Z30]
     ·linarith only[le_max_right (T-2) 0,h.q.hc,h.q.hv.1,h.b0,h.cz,h.pay.pos,ut,av,yn,ya,hg,ie,high.eq,la,wax0,wax1,wax3,Z23,yj,Z40]
    ·linarith only[le_max_right (T-2) 0,h.q.hc,h.q.he.1,h.q.hi,h.bi,h.so,h.cz,h.pay.pos,ut,av,ie,high.eq,g0x0,wax0,wax1,wax3,Z23,yj,Z30]
   ·have yj:0≤yJ:=by clear * - jm wax0;omega
    obtain ⟨Z20,Z21,Z22⟩:=uqm (extra) wax0 (by decide)
    rcases ubS h.q.hp (by decide) (89) with Z30|Z30
    ·rcases step53 i (0) with Z40|Z40
     ·linarith only[le_max_right (T-2) 0,h.q.he.2,h.q.hv.1,h.q.ha,h.b0,hg,high.eq,la,wax0,Z30,Z40]
     ·rcases ubS h.q.hp (by decide) (88) with Z50|Z50
      ·linarith only[le_max_right (T-2) 0,h.q.he.2,h.q.hv.1,h.q.hv.2,h.q.ha,h.b0,h.so,hg,high.eq,wax0,Z50]
      ·linarith only[le_max_right (T-2) 0,h.q.hc,h.q.hL,h.q.hv.1,h.so,h.cz,h.pay.pos,ut,av,hg,ie,high.eq,la,wax0,wax2,Z22,yj,Z40,Z50]
    ·rcases h.ueM high with ⟨Z40,Z41⟩|Z40|⟨Z40,Z41,Z42,Z43⟩|⟨Z40,Z41,Z42,Z43⟩
     ·rcases h.uCases with Z50|⟨Z50,Z51,Z52,Z53,Z54⟩
      ·linarith only[le_max_right (T-2) 0,h.q.hc,h.q.hL,h.q.he.1,h.q.hi,h.bi,h.so,h.cz,h.pay.pos,ie,g0x0,wax0,wax2,Z22,yj,Z30,Z40,Z50]
      ·linarith only[le_max_right (T-2) 0,h.q.hc,h.q.hL,h.q.he.1,h.q.hi,h.q.hv.1,h.bi,h.so,h.cz,h.pay.pos,uv,hg,high.eq,wax0,wax2,Z22,yj,Z40,Z52]
     ·rcases ubS (show (a-a%2)%2=0 by omega) (by decide) (0) with Z50|Z50
      ·rcases h.cash67 with Z60|⟨Z60,Z61⟩
       ·linarith only[le_max_right (T-2) 0,h.q.hc,h.q.hL,h.q.he.1,h.q.hi,h.bi,h.cz,h.pay.pos,ut,ie,high.eq,g0x0,wax0,wax2,Z22,yj,Z30,Z40,Z60]
       ·linarith only[le_max_right (T-2) 0,h.q.hc,h.q.hL,h.q.he.1,h.q.hi,h.bi,h.cz,h.pay.pos,av,ie,high.eq,g0x0,wax0,wax2,Z22,yj,Z30,Z40,Z60]
      ·linarith only[le_max_right (T-2) 0,ya,Z40,Z50]
     ·rcases h.vCases with Z50|⟨Z50,Z51,Z52,Z53,Z54,Z55⟩
      ·linarith only[le_max_right (T-2) 0,h.q.hc,h.q.hL,h.q.he.1,h.q.hi,h.bi,h.so,h.cz,h.pay.pos,ut,hg,high.eq,wax0,wax2,Z22,yj,Z40,Z41,Z50]
      ·linarith only[le_max_right (T-2) 0,Z41,Z51]
     ·linarith only[le_max_right (T-2) 0,h.q.hc,h.q.hL,h.q.he.2,h.q.hi,h.q.hv.1,h.b0,h.so,h.cz,h.pay.floor,ut,hg,high.eq,wax0,wax2,Z22,yj,Z40,Z42]
   ·have yj:-512≤yJ:=by clear * - jm wax0;omega
    obtain ⟨Z20,Z21,Z22,_⟩:=uiO (extra) wax0 (by decide)
    rcases h.vCases with Z30|⟨Z30,Z31,Z32,Z33,Z34,Z35⟩
    ·rcases h.ubv high with ⟨Z40,Z41⟩|⟨Z40,Z41,Z42,Z43⟩|⟨Z40,Z41,Z42,Z43⟩|⟨Z40,Z41,Z42,Z43,Z44⟩|⟨Z40,Z41,Z42,Z43,Z44⟩
     ·rcases h.cash67 with Z50|⟨Z50,Z51⟩
      ·linarith only[le_max_right (T-2) 0,Z40,Z50]
      ·linarith only[le_max_right (T-2) 0,h.q.hc,h.q.he.1,h.bi,h.cz,av,high.eq,high.w2,lm,g0x0,wax0,wax1,wax2,Z22,yj,Z30,Z40,Z41,Z51]
     ·rcases ubS h.q.hp (by decide) (85) with Z50|Z50
      ·rcases step53 i (0) with Z60|Z60
       ·linarith only[le_max_right (T-2) 0,h.q.hc,h.q.hv.1,h.bi,h.cz,ut,yn,ya,hg,high.eq,wax0,wax1,wax2,Z22,yj,Z40,Z42,Z43,Z50,Z60]
       ·rcases ubS h.q.hp (by decide) (84) with Z70|Z70
        ·linarith only[le_max_right (T-2) 0,h.q.he.2,h.q.hv.1,h.q.hv.2,h.q.ha,hg,lm,Z70]
        ·linarith only[le_max_right (T-2) 0,h.q.hc,h.q.hv.2,h.bi,h.cz,ut,ie,high.eq,g0x0,wax0,wax1,wax2,Z22,yj,Z40,Z41,Z43,Z60,Z70]
      ·linarith only[le_max_right (T-2) 0,h.q.hc,h.q.he.1,h.q.hi,h.bi,h.cz,ut,high.eq,g0x0,wax0,wax1,wax2,Z22,yj,Z30,Z40,Z41,Z43,Z50]
     ·rcases h.ueM high with ⟨Z50,Z51⟩|Z50|⟨Z50,Z51,Z52,Z53⟩|⟨Z50,Z51,Z52,Z53⟩
      ·linarith only[le_max_right (T-2) 0,Z40,Z50]
      ·rcases ubS h.q.hp (by decide) (85) with Z60|Z60
       ·rcases ubS h.q.hp (by decide) (84) with Z70|Z70
        ·linarith only[le_max_right (T-2) 0,h.q.he.2,h.q.hv.2,h.q.ha,hg,lm,Z41,Z70]
        ·linarith only[le_max_right (T-2) 0,h.q.hc,h.q.he.2,h.bi,h.cz,ut,high.eq,lm,g0x0,wax0,wax1,wax2,Z22,yj,Z30,Z40,Z41,Z43,Z70]
       ·linarith only[le_max_right (T-2) 0,h.q.hi,high.eq,g0x0,Z30,Z41,Z42,Z50,Z60]
      ·linarith only[le_max_right (T-2) 0,h.q.hc,h.q.hi,h.bi,h.cz,ut,high.eq,g0x0,wax0,wax1,wax2,Z22,yj,Z30,Z40,Z41,Z51,Z52,Z53]
      ·linarith only[le_max_right (T-2) 0,h.q.hc,h.q.he.2,h.bi,h.cz,ut,high.eq,lm,g0x0,wax0,wax1,wax2,Z22,yj,Z30,Z40,Z41,Z51,Z53]
     ·linarith only[le_max_right (T-2) 0,h.q.hc,h.q.he.1,h.q.hv.1,h.bi,h.cz,ut,ie,high.eq,lm,g0x0,wax0,wax1,wax2,Z22,yj,Z40,Z41,Z43]
     ·rcases ubS h.q.hp (by decide) (85) with Z50|Z50
      ·linarith only[le_max_right (T-2) 0,h.q.hv.1,h.q.hv.2,hg,ie,high.eq,lm,Z41,Z50]
      ·linarith only[le_max_right (T-2) 0,h.q.hc,h.q.he.1,h.bi,h.cz,ut,ie,high.eq,lm,g0x0,wax0,wax1,wax2,Z22,yj,Z30,Z40,Z43,Z50]
    ·rcases h.ubv high with ⟨Z40,Z41⟩|⟨Z40,Z41,Z42,Z43⟩|⟨Z40,Z41,Z42,Z43⟩|⟨Z40,Z41,Z42,Z43,Z44⟩|⟨Z40,Z41,Z42,Z43,Z44⟩
     ·linarith only[le_max_right (T-2) 0,Z34,Z40]
     ·linarith only[le_max_right (T-2) 0,h.q.hc,h.q.hv.2,h.bi,h.cz,h.pay.pole.1,ie,high.eq,high.w2,g0x0,wax0,wax1,wax2,Z22,yj,Z30,Z31,Z35,Z43]
     ·linarith only[le_max_right (T-2) 0,h.q.he.2,h.q.hi,high.w2,Z30,Z31,Z42]
     ·linarith only[le_max_right (T-2) 0,ie,high.w2,Z30,Z31,Z41]
     ·linarith only[le_max_right (T-2) 0,ie,high.w2,Z30,Z31,Z41]
   ·have yj:-1024≤yJ:=by clear * - jm wax0;omega
    obtain ⟨Z20,Z21⟩:=ued (extra) wax0 (by decide)
    rcases se g0x0 wax0 with ⟨Z30,Z31⟩|Z30
    ·simp only at Z31
     rcases h.ubv high with ⟨Z40,Z41⟩|⟨Z40,Z41,Z42,Z43⟩|⟨Z40,Z41,Z42,Z43⟩|⟨Z40,Z41,Z42,Z43,Z44⟩|⟨Z40,Z41,Z42,Z43,Z44⟩
     ·linarith only[le_max_right (T-2) 0,h.q.hc,h.q.hL,h.q.hv.1,h.q.hv.2,h.bi,h.cz,h.pay.floor,av,ie,high.eq,high.w2,lm,g0x0,wax0,Z21,Z31,yj,Z41]
     ·linarith only[le_max_right (T-2) 0,h.q.hc,h.q.hL,h.q.hv.1,h.q.hv.2,h.bi,h.cz,ut,high.eq,high.w2,g0x0,wax0,Z21,Z31,yj,Z40,Z41,Z42,Z43]
     ·linarith only[le_max_right (T-2) 0,h.q.hc,h.q.hL,h.q.he.2,h.q.hv.2,h.bi,h.cz,ut,high.eq,high.w2,high.w5,lm,g0x0,wax0,Z21,Z31,yj,Z40,Z43]
     ·linarith only[le_max_right (T-2) 0,h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.bi,h.cz,ut,ie,high.eq,lm,g0x0,wax0,Z21,Z31,yj,Z40,Z41,Z43]
     ·linarith only[le_max_right (T-2) 0,h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.bi,h.cz,ut,ie,high.eq,lm,g0x0,wax0,Z21,Z31,yj,Z40,Z41,Z43]
    ·rcases h.ubv high with ⟨Z40,Z41⟩|⟨Z40,Z41,Z42,Z43⟩|⟨Z40,Z41,Z42,Z43⟩|⟨Z40,Z41,Z42,Z43,Z44⟩|⟨Z40,Z41,Z42,Z43,Z44⟩
     ·linarith only[le_max_right (T-2) 0,h.q.hc,h.q.hL,h.q.hv.1,h.q.hv.2,h.bi,h.cz,h.pay.floor,av,ie,high.eq,high.w2,lm,g0x0,wax1,Z21,Z30,yj,Z41]
     ·linarith only[le_max_right (T-2) 0,h.q.hc,h.q.hL,h.q.hv.1,h.q.hv.2,h.bi,h.cz,ut,high.eq,high.w2,g0x0,wax1,Z21,Z30,yj,Z40,Z41,Z42,Z43]
     ·linarith only[le_max_right (T-2) 0,h.q.hc,h.q.hL,h.q.he.2,h.q.hv.2,h.bi,h.cz,ut,high.eq,high.w2,high.w5,lm,g0x0,wax1,Z21,Z30,yj,Z40,Z43]
     ·linarith only[le_max_right (T-2) 0,h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.bi,h.cz,ut,ie,high.eq,lm,g0x0,wax1,Z21,Z30,yj,Z40,Z41,Z43]
     ·linarith only[le_max_right (T-2) 0,h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.bi,h.cz,ut,ie,high.eq,lm,g0x0,wax1,Z21,Z30,yj,Z40,Z41,Z43]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,ubL,ubM] at y
   have y2:=restY (by omega)
   simp only[ubq,psiSpec] at y2
   have yj:=jr (by omega)
   norm_num[urn,eSpec] at yj
   rcases hb2 g0x0 with Z10|⟨Z10,Z11⟩|Z10
   ·linarith only[le_max_right (T-2) 0,h.q.hL,h.q.he.1,h.q.hi,h.bi,h.so,h.cz,h.pay.pos,un,ut,av,yn,ya,high.eq,g0x0,g0x1,y,y2,yj,Z10]
   ·linarith only[le_max_right (T-2) 0,h.q.he.1,h.q.hi,h.bi,h.so,h.cz,h.pay.pos,un,ut,av,yn,ya,high.eq,g0x0,g0x1,y,y2,yj,Z10,Z11]
   ·rcases h.ubv high with ⟨Z20,Z21⟩|⟨Z20,Z21,Z22,Z23⟩|⟨Z20,Z21,Z22,Z23⟩|⟨Z20,Z21,Z22,Z23,Z24⟩|⟨Z20,Z21,Z22,Z23,Z24⟩
    ·linarith only[le_max_right (T-2) 0,h.q.hL,h.q.hv.1,h.q.hv.2,h.bi,h.cz,h.pay.floor,av,ie,high.eq,high.w2,lm,g0x0,g0x1,y,y2,yj,Z10,Z21]
    ·linarith only[le_max_right (T-2) 0,h.q.hL,h.q.hv.1,h.q.hv.2,h.bi,h.cz,ut,high.eq,high.w2,g0x0,g0x1,y,y2,yj,Z10,Z20,Z21,Z22,Z23]
    ·linarith only[le_max_right (T-2) 0,h.q.hL,h.q.he.2,h.q.hv.2,h.bi,h.cz,ut,high.eq,high.w2,high.w5,lm,g0x0,g0x1,y,y2,yj,Z10,Z20,Z23]
    ·linarith only[le_max_right (T-2) 0,h.q.hL,h.q.he.1,h.q.hv.1,h.bi,h.cz,ut,ie,high.eq,lm,g0x0,g0x1,y,y2,yj,Z10,Z20,Z21,Z23]
    ·linarith only[le_max_right (T-2) 0,h.q.hL,h.q.he.1,h.q.hv.1,h.bi,h.cz,ut,ie,high.eq,lm,g0x0,g0x1,y,y2,yj,Z10,Z20,Z21,Z23]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,ubL,ubM] at y
   have y2:=restY (by omega)
   simp only[ubq,psiSpec] at y2
   have yj:=jr (by omega)
   norm_num[urn,eSpec] at yj
   rcases hb3 g0x0 with Z10|⟨Z10,Z11,Z12⟩|Z10
   ·linarith only[le_max_right (T-2) 0,h.q.hL,h.q.he.1,h.q.hi,h.bi,h.so,h.cz,h.pay.pos,un,ut,av,yn,ya,cm,high.eq,g0x0,y,y2,yj,Z10]
   ·linarith only[le_max_right (T-2) 0,h.q.he.1,h.q.hi,h.q.hv.1,h.bi,h.cz,h.pay.pos,h.pay.pole.1,ut,av,cm,high.eq,high.w2,g0x0,y,y2,yj,Z10,Z11]
   ·linarith only[le_max_right (T-2) 0,h.q.hL,h.q.hv.1,h.q.hv.2,h.bi,h.cz,h.pay.floor,ut,av,cm,ie,high.eq,high.w2,lm,g0x0,y,y2,yj,Z10]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,ubL,ubM] at y
   have y2:=restY (by omega)
   simp only[ubq,psiSpec] at y2
   have yj:=jr (by omega)
   norm_num[urn,eSpec] at yj
   linarith only[le_max_right (T-2) 0,h.q.hL,h.q.he.1,h.q.hi,h.q.hv.1,h.bi,h.so,h.cz,h.pay.pos,h.pay.pole.1,av,yn,ya,high.eq,high.w2,g0x0,g0x1,y,y2,yj]
end ProximityPrize.SubmissionBinaryLower.ube.ubf
end
namespace ProximityPrize.SubmissionBinaryLower.uga.Frame
open Lean (RArray)
open FQ RationalRows ube.ubf
set_option maxRecDepth 25000
set_option maxHeartbeats 240000000
theorem LF5198j (z:Site74) (J:ℚ) (b:J+1024≤2*(2*(z.x18-z.x19)+(z.x15-2*z.x19))) (pay:∀ (d:Line53) (C E:ℤ),ule .e .psi 256 d C E → 0≤d.total 256 z.db (2*z.dt+z.du) (z.back+z.boost) z.dt z.x14 ((z.x18-z.x19)/2) z.x10 (z.x17+z.x15-z.x19) (z.x15-2*z.x19) (z.x4+z.x5) z.x5 z.x6 (z.x8-z.x27) z.joint z.cr z.xr z.sr+C*z.mix+E*J):F5198 z:=by
 have h:=pay ⟨35754973,25124495,-31213099,4979577,20284177,-25263614,-4017997,0,1717909,25403293,621968,5683633,-11196715,4000000002,1087263,0,570758⟩ (49835) (352984) ⟨by decide,by decide,by decide,jet75ej298k0⟩
 change (15955061440000+((-1243936)*z.back+((-1243936)*z.boost+((-3435818)*z.cr+(68522656*z.db+(110852844*z.dt+(50527508*z.du+((-50806586)*z.joint+((-99670)*z.mix+((-1141516)*z.sr+((-4979577)*z.x10+((-8035994)*z.x14+(8546938*z.x15+((-40568354)*z.x17+((-3987609162)*z.x18+(3929946932*z.x19+((-71509946)*z.x4+((-50248990)*z.x5+62426198*z.x6))))))))))))))))))≤0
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
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ez,ezr,erz,kz,kwz,az,ar⟩:=h.noG hz
  simp only[Zero,ubq,psiSpec] at mix
  change Zero45 _ _ _ _ _ at cost
  simp only[Zero,urn,eSpec] at jet
  rcases cost with ⟨z0x0,z0x1,z0x2,z0x3⟩|⟨z0x0,z0x1⟩|⟨z0x0,z0x1⟩|⟨z0x0,z0x1⟩|⟨z0x0,z0x1⟩
  ·have yj:0≤yJ:=by clear * - jet z0x0 h;have:=h.cz;omega
   rcases uqn (mix) z0x0 (by decide) with ⟨Z10,Z11,Z12,Z13⟩|⟨Z10,Z11,Z12,Z13,Z14⟩
   ·rcases h.ucJ with ⟨Z20,Z21⟩|⟨Z20,Z21⟩|⟨Z20,Z21,Z22,Z23⟩|⟨Z20,Z21,Z22,Z23⟩|⟨Z20,Z21,Z22,Z23⟩|⟨Z20,Z21,Z22,Z23⟩|⟨Z20,Z21,Z22,Z23⟩
    ·linarith only[le_max_right (T-2) 0,h.q.hc,h.q.hi,h.cz,h.pay.pos,un,ue,ezr,erz,kwz,z0x0,z0x1,z0x3,yj,Z20]
    ·rcases ubS h.q.hp (by decide) (0) with Z30|Z30
     ·rcases ubS (show (a-a%2)%2=0 by omega) (by decide) (0) with Z40|Z40
      ·linarith only[le_max_right (T-2) 0,h.q.hc,h.q.hi,h.cz,h.pay.pos,re,un,ut,ezr,erz,kwz,z0x0,z0x1,z0x3,yj]
      ·linarith only[le_max_right (T-2) 0,h.q.hc,h.q.hi,h.cz,h.pay.pos,h.limit,re,un,ut,ya,ezr,erz,z0x0,z0x1,z0x3,yj,Z40]
     ·linarith only[le_max_right (T-2) 0,h.q.hc,h.q.hi,h.cz,h.pay.pos,un,ut,ez,ezr,erz,kz,z0x1,z0x3,yj,Z30]
    ·linarith only[le_max_right (T-2) 0,h.q.hc,h.q.he.2,h.q.hi,h.cz,h.pay.pos,ut,ez,erz,z0x0,z0x1,z0x3,yj,Z20,Z21,Z22]
    ·rcases ubS h.q.hp (by decide) (1) with Z30|Z30
     ·linarith only[le_max_right (T-2) 0,h.q.hc,h.q.he.2,h.q.hi,h.cz,h.pay.pos,ut,ez,erz,z0x0,z0x1,z0x3,yj,Z20,Z21,Z22]
     ·linarith only[le_max_right (T-2) 0,h.q.hc,h.q.hi,h.b0,h.so,h.cz,h.pay.pos,un,ut,uv,ez,z0x0,z0x1,z0x3,yj,Z30]
    ·linarith only[le_max_right (T-2) 0,h.q.hc,h.q.he.2,h.q.hi,h.cz,h.pay.pos,ut,ez,erz,z0x0,z0x1,z0x3,yj,Z20,Z21,Z22]
    ·linarith only[le_max_right (T-2) 0,h.q.hc,h.q.he.2,h.q.hi,h.q.hv.1,h.cz,ut,erz,z0x0,z0x1,z0x3,yj,Z20,Z21,Z22,Z23]
    ·linarith only[le_max_right (T-2) 0,h.q.hc,h.q.he.2,h.q.hi,h.q.hv.1,h.cz,ut,erz,z0x0,z0x1,z0x3,yj,Z20,Z21,Z22,Z23]
   ·linarith only[le_max_right (T-2) 0,h.q.hc,h.q.hi,h.pay.pos,h.pay.pole.1,un,ue,ezr,erz,kwz,z0x0,z0x1,z0x3,Z13,yj]
  ·have yj:-2048≤yJ:=by clear * - jet z0x0 h;have:=h.cz;omega
   rcases uhz (mix) z0x0 (by decide) with ⟨Z10,Z11⟩|⟨Z10,Z11,Z12⟩
   ·rcases h.noGPay with Z20|⟨Z20,Z21⟩|Z20
    ·linarith only[le_max_right (T-2) 0,h.q.he.1,h.q.hv.1,h.q.hv.2,h.b0,h.so,az,hz.hw,z0x0,Z20]
    ·linarith only[le_max_right (T-2) 0,h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.cz,h.pay.floor,av,ezr,erz,z0x0,z0x1,yj,Z21]
    ·rcases h.ucJ with ⟨Z30,Z31⟩|⟨Z30,Z31⟩|⟨Z30,Z31,Z32,Z33⟩|⟨Z30,Z31,Z32,Z33⟩|⟨Z30,Z31,Z32,Z33⟩|⟨Z30,Z31,Z32,Z33⟩|⟨Z30,Z31,Z32,Z33⟩
     ·linarith only[le_max_right (T-2) 0,h.q.hc,h.q.hL,h.q.hv.1,h.q.hr,h.cz,av,ez,ezr,erz,hz.hw,z0x0,z0x1,yj,Z20,Z31]
     ·linarith only[le_max_right (T-2) 0,h.q.hc,h.q.hL,h.q.he.2,h.q.hi,h.cz,h.limit,un,ut,ez,ezr,z0x0,z0x1,yj,Z20,Z31]
     ·linarith only[le_max_right (T-2) 0,h.q.hc,h.q.hL,h.q.he.1,h.q.hi,h.q.hv.1,h.q.hr,h.cz,h.limit,ut,erz,z0x0,z0x1,yj,Z30,Z33]
     ·rcases h.zero67 with Z40|Z40|Z40|⟨Z40,Z41⟩|Z40|Z40|Z40
      ·linarith only[le_max_right (T-2) 0,Z30,Z40]
      ·linarith only[le_max_right (T-2) 0,Z31,Z40]
      ·linarith only[le_max_right (T-2) 0,h.q.hc,h.q.hL,h.q.he.1,h.q.hi,h.q.hv.1,h.q.hr,h.cz,h.limit,ut,erz,z0x0,z0x1,yj,Z30,Z40]
      ·linarith only[le_max_right (T-2) 0,h.q.hc,h.q.hL,h.q.hi,h.q.hv.1,h.q.hr,h.cz,h.limit,un,ut,ue,erz,z0x0,z0x1,yj,Z41]
      ·linarith only[le_max_right (T-2) 0,h.q.hc,h.q.hL,h.q.hi,h.q.hv.1,h.q.hr,h.cz,ut,yn,ya,erz,z0x0,z0x1,yj,Z30,Z33,Z40]
      ·linarith only[le_max_right (T-2) 0,h.q.hc,h.q.hL,h.q.hi,h.q.hv.1,h.q.hr,h.cz,h.limit,un,ut,ue,erz,z0x0,z0x1,yj,Z40]
      ·linarith only[le_max_right (T-2) 0,h.q.hc,h.q.hL,h.q.he.1,h.q.hi,h.q.hv.1,h.q.hr,h.cz,h.limit,ut,erz,z0x0,z0x1,yj,Z30,Z40]
     ·linarith only[le_max_right (T-2) 0,h.q.hc,h.q.hL,h.q.hv.1,h.cz,un,ut,ue,yn,ya,ezr,erz,z0x0,z0x1,yj,Z32,Z33]
     ·linarith only[le_max_right (T-2) 0,h.q.hc,h.q.hL,h.q.he.2,h.q.hi,h.cz,h.limit,un,ut,ez,ezr,z0x0,z0x1,yj,Z20,Z33]
     ·linarith only[le_max_right (T-2) 0,h.q.hc,h.q.hL,h.q.he.2,h.q.hi,h.cz,h.limit,un,ut,ez,ezr,erz,z0x0,z0x1,yj,Z33]
   ·linarith only[le_max_right (T-2) 0,h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.q.hv.2,um,ut,rb,ezr,erz,z0x0,z0x1,Z11,yj]
  ·have yj:-4096≤yJ:=by clear * - jet z0x0 h;have:=h.cz;omega
   obtain ⟨Z10,Z11⟩:=ugc (mix) z0x0 (by decide)
   rcases h.noGPay with Z20|⟨Z20,Z21⟩|Z20
   ·linarith only[le_max_right (T-2) 0,h.q.he.1,h.q.hv.1,h.q.hv.2,h.b0,h.so,az,hz.hw,z0x0,Z20]
   ·linarith only[le_max_right (T-2) 0,h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.cz,h.pay.floor,av,ezr,erz,z0x0,z0x1,yj,Z21]
   ·rcases h.ucJ with ⟨Z30,Z31⟩|⟨Z30,Z31⟩|⟨Z30,Z31,Z32,Z33⟩|⟨Z30,Z31,Z32,Z33⟩|⟨Z30,Z31,Z32,Z33⟩|⟨Z30,Z31,Z32,Z33⟩|⟨Z30,Z31,Z32,Z33⟩
    ·linarith only[le_max_right (T-2) 0,h.q.hc,h.q.hL,h.q.hv.1,h.q.hr,h.cz,av,ez,ezr,erz,hz.hw,z0x0,z0x1,yj,Z20,Z31]
    ·linarith only[le_max_right (T-2) 0,h.q.hc,h.q.hL,h.q.he.2,h.q.hi,h.cz,h.limit,un,ut,ez,ezr,z0x0,z0x1,yj,Z20,Z31]
    ·linarith only[le_max_right (T-2) 0,h.q.hc,h.q.hL,h.q.he.1,h.q.hi,h.q.hv.1,h.q.hr,h.cz,h.limit,ut,erz,z0x0,z0x1,yj,Z30,Z33]
    ·linarith only[le_max_right (T-2) 0,h.q.hc,h.q.hL,h.q.he.2,h.q.hi,h.q.hv.1,h.cz,h.limit,un,ut,ezr,erz,z0x0,z0x1,yj,Z33]
    ·linarith only[le_max_right (T-2) 0,h.q.hc,h.q.hL,h.q.hv.1,h.cz,un,ut,ue,yn,ya,ezr,erz,z0x0,z0x1,yj,Z32,Z33]
    ·linarith only[le_max_right (T-2) 0,h.q.hc,h.q.hL,h.q.he.2,h.q.hi,h.cz,h.limit,un,ut,ez,ezr,z0x0,z0x1,yj,Z20,Z33]
    ·linarith only[le_max_right (T-2) 0,h.q.hc,h.q.hL,h.q.he.2,h.q.hi,h.cz,h.limit,un,ut,ez,ezr,erz,z0x0,z0x1,yj,Z33]
  ·have yj:-4096≤yJ:=by clear * - jet z0x0 h;have:=h.cz;omega
   obtain ⟨Z10,Z11⟩:=ugT (mix) z0x0 (by decide)
   linarith only[le_max_right (T-2) 0,h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.q.hv.2,h.cz,um,ut,rb,ezr,erz,z0x0,z0x1,yj]
  ·have yj:-4096≤yJ:=by clear * - jet z0x0 h;have:=h.cz;omega
   rcases uqo (mix) z0x0 (by decide) with ⟨Z10,Z11,Z12⟩|⟨Z10,Z11,Z12⟩|⟨Z10,Z11⟩
   ·linarith only[le_max_right (T-2) 0,h.q.hc,h.q.hL,h.q.he.2,h.q.hi,h.cz,h.pay.pos,ut,uk,ez,kz,kwz,z0x0,z0x1,yj]
   ·linarith only[le_max_right (T-2) 0,h.q.hc,h.q.hL,h.q.he.2,h.q.hi,h.pay.pos,ut,uk,ez,kz,kwz,z0x0,z0x1,Z11,yj]
   ·linarith only[le_max_right (T-2) 0,h.q.hc,h.q.hL,h.q.he.2,h.q.hi,h.cz,h.pay.pos,ut,uk,ez,kz,kwz,z0x1,Z10,yj]
 ·intro k r e w a H G c b v i p T u z L xT yT yW yJ h lev hb0 hg ie hw hf hp cost mix jet
  norm_num[ubJ] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ef,gr,her,lf⟩:=h.outside hg hw hf
  obtain ⟨cost,more⟩:=cost
  simp only[ubq,psiSpec] at mix
  have yj:-4096≤yJ:=by norm_num[urn,eSpec] at jet;exact jet
  rcases cost with ⟨z0x0,z0x1⟩|⟨z0x0,z0x1⟩|⟨z0x0,z0x1,z0x2⟩|⟨z0x0,z0x1,z0x2⟩|⟨z0x0,z0x1⟩
  ·rcases ulh (ucN mix hp) z0x0 (by decide) with ⟨Z10,Z11⟩|⟨Z10,Z11,Z12⟩
   ·rcases hf with Z20|Z20
    ·linarith only[le_max_right (T-2) 0,h.q.hL,h.q.he.1,h.q.hi,h.q.hK,h.cz,h.pay.pole.1,h.pay.floor,av,uk,cm,hg,ie,lf,z0x1,yj,Z20]
    ·linarith only[le_max_right (T-2) 0,h.q.hL,h.q.he.1,h.q.hi,h.q.hv.1,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,av,yn,ya,cm,hg,z0x0,z0x1,yj,Z20]
   ·rcases hf with Z20|Z20
    ·linarith only[le_max_right (T-2) 0,h.q.hL,h.q.he.1,h.q.hi,h.b0,h.so,h.cz,h.pay.pos,ut,uv,cm,hg,ie,z0x1,Z10,yj,Z20]
    ·linarith only[le_max_right (T-2) 0,h.q.hL,h.q.he.1,h.q.hi,h.q.hv.1,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,av,yn,ya,cm,hg,z0x0,z0x1,yj,Z20]
  ·obtain ⟨Z10,Z11,Z12⟩:=uet (ucN mix hp) z0x0 (by decide)
   rcases hf with Z20|Z20
   ·linarith only[le_max_right (T-2) 0,h.q.hL,h.q.he.1,h.q.hi,h.b0,h.so,h.cz,h.pay.pos,ut,uv,cm,hg,ie,z0x0,z0x1,yj,Z20]
   ·linarith only[le_max_right (T-2) 0,h.q.hL,h.q.he.1,h.q.hi,h.q.hv.1,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,av,yn,ya,cm,hg,z0x0,z0x1,yj,Z20]
  ·rcases umh (ucN mix hp) z0x0 (by decide) with ⟨Z10,Z11,Z12⟩|⟨Z10,Z11⟩
   ·linarith only[le_max_right (T-2) 0,h.q.he.1,h.q.hi,h.b0,h.cz,h.pay.pos,ut,uv,cm,hg,ie,ef,gr,z0x0,z0x2,Z11,yj]
   ·linarith only[le_max_right (T-2) 0,h.q.hL,h.q.he.1,h.q.hi,h.cz,h.pay.pole.1,h.pay.floor,ut,av,cm,hg,ie,hw,gr,z0x2,Z10,yj]
  ·obtain ⟨Z10,Z11⟩:=uqh (ucN mix hp) z0x0 (by decide)
   linarith only[le_max_right (T-2) 0,h.q.hL,h.q.he.1,h.q.hi,h.cz,h.pay.pole.1,h.pay.floor,ut,av,cm,hg,ie,hw,gr,z0x0,z0x2,yj]
  ·obtain ⟨Z10,Z11⟩:=uqi (ucN mix hp) z0x0 (by decide)
   linarith only[le_max_right (T-2) 0,h.q.hL,h.q.he.1,h.q.hi,h.cz,h.pay.pole.1,h.pay.floor,ut,av,cm,hg,ie,hw,gr,z0x0,z0x1,yj]
 ·intro k r e w a H G c b v i p T u z L xT yT yW yJ h lev hg ie hk hs hv hL hX cost mix jet logs
  norm_num[ubJ] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have rv:2*v≤r:=by have :=h.q.hv;have :=h.q.hr;by_cases t:v=1<;>[have :=hv t;skip]<;>omega
  obtain ⟨M,nu,lmu,xmu,nuq,rest,eqn⟩:=cost
  obtain ⟨R,nu2,lmu2,xmu2,nuq2,rest2,eqn2⟩:=mix
  obtain ⟨U67,nu,lmu,xmu,nuq,um67,ur67⟩:=uq7 nu lmu xmu nuq nu2 lmu2 xmu2 nuq2
  obtain ⟨D,nu3,lmu3,xmu3,nuq3,rest3,eqn3⟩:=jet
  rcases h.step hg with g0x0|g0x0
  ·specialize eqn g0x0
   simp only[Mode53.spec,ubL,ubM] at eqn
   specialize eqn2 g0x0
   simp only[ubq,psiSpec] at eqn2
   specialize eqn3 g0x0
   simp only[urn,eSpec] at eqn3
   obtain ⟨U75,nu,lmu,xmu,nuq,lo,ud⟩:=uq7 nu lmu xmu nuq nu3 lmu3 xmu3 nuq3
   rcases align75e1 eqn (lo.trans um67) eqn2 (lo.trans ur67) eqn3 ud (by decide) with ⟨⟨wx0,wx1⟩,⟨wx2,wx3⟩,yj⟩|⟨⟨wx0,wx1,wx2,wx3⟩,⟨wx4,wx5,wx6,wx7⟩,yj⟩|⟨⟨wx0,wx1,wx2,wx3⟩,⟨wx4,wx5,wx6,wx7⟩,yj⟩|⟨⟨wx0,wx1,wx2⟩,⟨wx3,wx4,wx5⟩,yj⟩
   ·rcases nu with Z20|Z20
    ·linarith only[le_max_right (T-2) 0,h.q.hc,h.q.he.1,h.q.hi,h.q.hv.1,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,av,yn,ya,hg,hs,hL,wx0,wx1,yj,Z20]
    ·linarith only[le_max_right (T-2) 0,h.q.hc,h.q.he.1,h.q.hi,h.b0,h.so,h.cz,h.pay.pos,um,ut,hg,ie,hs,hL,wx0,wx1,yj,Z20]
   ·rcases nu with Z20|Z20
    ·linarith only[le_max_right (T-2) 0,h.q.hc,h.q.he.1,h.q.hi,h.q.hv.1,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,av,yn,ya,hg,hs,wx0,wx1,wx3,yj,Z20]
    ·linarith only[le_max_right (T-2) 0,h.q.hc,h.q.he.1,h.q.hi,h.b0,h.so,h.cz,h.pay.pos,um,ut,hg,ie,hs,wx0,wx1,wx3,yj,Z20]
   ·rcases nu with Z20|Z20
    ·linarith only[le_max_right (T-2) 0,h.q.hc,h.q.he.1,h.q.hi,h.q.hv.1,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,av,yn,ya,hg,hs,wx0,wx1,wx3,yj,Z20]
    ·rcases step53 k (170) with Z30|Z30
     ·linarith only[le_max_right (T-2) 0,h.q.hc,h.q.hv.1,h.b0,h.so,h.cz,h.pay.pos,um,ut,hg,ie,hk,wx0,wx1,wx3,yj,Z20,Z30]
     ·linarith only[le_max_right (T-2) 0,h.q.hc,h.q.he.1,h.q.hi,h.cz,h.pay.pos,um,ut,hg,ie,hk,wx0,wx1,wx3,yj,Z20,Z30]
   ·rcases nu with Z20|Z20
    ·linarith only[le_max_right (T-2) 0,h.q.hc,h.q.he.1,h.q.hi,h.q.hs,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,av,ur,hs,rv,lmu,g0x0,wx2,yj,Z20]
    ·rcases uca nuq with Z30|⟨Z30,Z31⟩
     ·linarith only[le_max_right (T-2) 0,h.q.hc,h.q.he.1,h.q.hi,h.b0,h.so,h.cz,h.pay.pos,um,ut,ie,hs,g0x0,wx0,wx2,yj,Z20,Z30]
     ·linarith only[le_max_right (T-2) 0,h.q.hc,h.q.he.1,h.q.hi,h.q.hr,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,ur,ie,hs,g0x0,wx0,wx2,yj]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,ubL,ubM] at y
   have y2:=rest2 (by omega)
   simp only[ubq,psiSpec] at y2
   have y71:-3072+3*U67≤yT:=by linarith only[y,um67]
   have w71:-2048+2*U67≤yW:=by linarith only[y2,ur67]
   have yj:=rest3 (by omega)
   norm_num[urn,eSpec] at yj
   rcases nu with Z10|Z10
   ·linarith only[le_max_right (T-2) 0,h.q.he.1,h.q.hi,h.q.hv.1,h.q.hs,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,av,yn,ya,cm,hs,lmu,g0x0,y71,yj,Z10]
   ·linarith only[le_max_right (T-2) 0,h.q.he.1,h.q.hi,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,un,ur,cm,ie,hs,lmu,g0x0,y71,yj,Z10]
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
   specialize jm g0x0
   simp only[Main,urn,eSpec] at jm
   rcases one with ⟨wax0,wax1,wax2,wax3⟩|⟨wax0,wax1,wax2⟩|⟨wax0,wax1,wax2⟩|⟨wax0,wax1⟩|⟨wax0,wax1,wax2,wax3⟩|⟨wax0,wax1,wax2⟩|⟨wax0,wax1,wax2,_⟩|⟨wax0,wax1⟩
   ·have yj:-4096≤yJ:=by clear * - jm wax0;omega
    obtain ⟨Z20,Z21,Z22,Z23⟩:=compatibleMain67x0 (extra) wax0 (by decide)
    linarith only[le_max_right (T-2) 0,h.q.hv.1,h.q.hv.2,h.q.ha,h.b0,h.so,hg,hw,high.eq,wax0]
   ·have yj:0≤yJ:=by clear * - jm wax0;omega
    obtain ⟨Z20,Z21,Z22⟩:=compatibleMain67x1 (extra) wax0 (by decide)
    linarith only[le_max_right (T-2) 0,h.q.hv.1,h.q.hv.2,h.q.ha,h.b0,h.so,hg,hw,high.eq,wax0]
   ·have yj:-2048≤yJ:=by clear * - jm wax0;omega
    obtain ⟨Z20,Z21,Z22⟩:=uqj (extra) wax0 (by decide)
    linarith only[le_max_right (T-2) 0,h.q.hc,h.q.hv.1,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,av,yn,ya,hg,ie,hw,high.eq,wax0,wax1,wax2,yj]
   ·have yj:-2048≤yJ:=by clear * - jm wax0;omega
    obtain ⟨Z20,Z21⟩:=uqk (extra) wax0 (by decide)
    rcases ubS h.q.hp (by decide) (460) with Z30|Z30
    ·linarith only[le_max_right (T-2) 0,h.q.hc,h.q.hL,h.q.hv.1,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,av,yn,ya,hg,ie,high.eq,wax0,wax1,yj,Z30]
    ·linarith only[le_max_right (T-2) 0,h.q.hc,h.q.hL,h.q.he.1,h.q.hi,h.b0,h.so,h.cz,h.pay.pos,ut,av,ie,high.eq,g0x0,wax0,wax1,yj,Z30]
   ·have yj:-4096≤yJ:=by clear * - jm wax0;omega
    obtain ⟨Z20,Z21,Z22,Z23⟩:=uql (extra) wax0 (by decide)
    rcases ubS h.q.hp (by decide) (410) with Z30|Z30
    ·rcases ubS h.q.hp (by decide) (409) with Z40|Z40
     ·linarith only[le_max_right (T-2) 0,h.q.hc,h.q.hv.1,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,av,yn,ya,hg,ie,high.eq,wax0,wax1,wax3,yj,Z40]
     ·linarith only[le_max_right (T-2) 0,h.q.hc,h.q.he.1,h.q.hi,h.b0,h.so,h.cz,h.pay.pos,ut,av,ie,high.eq,g0x0,wax0,wax1,wax3,yj,Z40]
    ·linarith only[le_max_right (T-2) 0,h.q.hc,h.q.he.1,h.q.hi,h.b0,h.so,h.cz,h.pay.pos,um,ut,ie,g0x0,wax0,wax1,wax3,yj,Z30]
   ·have yj:0≤yJ:=by clear * - jm wax0;omega
    obtain ⟨Z20,Z21,Z22⟩:=uqm (extra) wax0 (by decide)
    rcases ubS h.q.hp (by decide) (358) with Z30|Z30
    ·linarith only[le_max_right (T-2) 0,h.q.hc,h.q.hL,h.q.hv.1,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,av,yn,ya,hg,ie,high.eq,wax0,wax2,yj,Z30]
    ·rcases ubS (show (a-a%2)%2=0 by omega) (by decide) (0) with Z40|Z40
     ·linarith only[le_max_right (T-2) 0,h.q.hc,h.q.hL,h.q.he.1,h.q.hi,h.cz,h.pay.pos,ut,av,ay,ie,high.eq,g0x0,wax0,wax2,yj,Z30,Z40]
     ·rcases ubS h.q.hp (by decide) (359) with Z50|Z50
      ·linarith only[le_max_right (T-2) 0,h.q.hc,h.q.hL,h.q.he.1,h.q.hi,h.b0,h.so,h.cz,h.pay.pos,ut,av,ya,hg,high.eq,wax0,wax2,yj,Z40,Z50]
      ·linarith only[le_max_right (T-2) 0,h.q.hc,h.q.hL,h.q.he.1,h.q.hi,h.b0,h.so,h.cz,h.pay.pos,um,ut,ie,g0x0,wax0,wax2,yj,Z50]
   ·have yj:-2048≤yJ:=by clear * - jm wax0;omega
    obtain ⟨Z20,Z21,Z22,_⟩:=uiO (extra) wax0 (by decide)
    rcases h.ubv high with ⟨Z30,Z31⟩|⟨Z30,Z31,Z32,Z33⟩|⟨Z30,Z31,Z32,Z33⟩|⟨Z30,Z31,Z32,Z33,Z34⟩|⟨Z30,Z31,Z32,Z33,Z34⟩
    ·linarith only[le_max_right (T-2) 0,h.q.hc,h.q.he.1,h.q.hi,h.cz,h.pay.floor,av,ie,high.eq,high.w2,lm,g0x0,wax0,wax1,wax2,yj,Z31]
    ·rcases ubS h.q.hp (by decide) (341) with Z40|Z40
     ·linarith only[le_max_right (T-2) 0,h.q.hc,h.q.hv.1,h.cz,ut,yn,ya,hg,ie,high.eq,high.w2,wax0,wax1,wax2,yj,Z30,Z33,Z40]
     ·rcases step53 p (3399) with Z50|Z50
      ·rcases h.ueM high with ⟨Z60,Z61⟩|Z60|⟨Z60,Z61,Z62,Z63⟩|⟨Z60,Z61,Z62,Z63⟩
       ·linarith only[le_max_right (T-2) 0,h.q.he.2,un,high.eq,g0x0,wax0,Z30,Z31,Z40,Z50,Z61]
       ·linarith only[le_max_right (T-2) 0,h.q.hc,h.q.hv.1,h.cz,ut,ie,high.eq,g0x0,wax0,wax1,wax2,yj,Z30,Z33,Z40,Z50,Z60]
       ·linarith only[le_max_right (T-2) 0,h.q.hc,h.q.he.1,h.q.hi,h.cz,ut,ie,high.eq,g0x0,wax0,wax1,wax2,yj,Z30,Z31,Z40,Z63]
       ·linarith only[le_max_right (T-2) 0,h.q.hc,h.q.hi,h.cz,ut,ie,high.eq,g0x0,wax0,wax1,wax2,yj,Z30,Z31,Z40,Z62,Z63]
      ·linarith only[le_max_right (T-2) 0,h.q.hc,h.q.he.1,h.q.hi,h.cz,ut,ie,high.eq,g0x0,wax0,wax1,wax2,yj,Z30,Z31,Z40,Z50]
    ·linarith only[le_max_right (T-2) 0,h.q.hc,h.q.hi,h.cz,ut,ie,high.w2,high.w5,lm,g0x0,wax0,wax1,wax2,yj,Z30,Z31,Z33]
    ·linarith only[le_max_right (T-2) 0,h.q.hc,h.q.he.1,h.q.hv.1,h.cz,ut,ie,high.eq,lm,g0x0,wax0,wax1,wax2,yj,Z30,Z31,Z33]
    ·rcases ubS h.q.hp (by decide) (343) with Z40|Z40
     ·linarith only[le_max_right (T-2) 0,h.q.hc,h.q.he.1,h.q.hv.1,h.cz,ut,ie,high.eq,lm,g0x0,wax0,wax1,wax2,yj,Z30,Z31,Z33]
     ·linarith only[le_max_right (T-2) 0,h.q.hc,h.q.he.1,h.q.hi,h.cz,ut,ie,high.eq,high.w5,g0x0,wax0,wax1,wax2,yj,Z30,Z33,Z40]
   ·have yj:-4096≤yJ:=by clear * - jm wax0;omega
    obtain ⟨Z20,Z21⟩:=ued (extra) wax0 (by decide)
    rcases se g0x0 wax0 with ⟨Z30,Z31⟩|Z30
    ·simp only at Z31
     rcases h.ubv high with ⟨Z40,Z41⟩|⟨Z40,Z41,Z42,Z43⟩|⟨Z40,Z41,Z42,Z43⟩|⟨Z40,Z41,Z42,Z43,Z44⟩|⟨Z40,Z41,Z42,Z43,Z44⟩
     ·linarith only[le_max_right (T-2) 0,h.q.hc,h.q.hL,h.q.he.1,h.q.hi,h.cz,h.pay.floor,av,ie,high.eq,high.w2,lm,g0x0,wax0,Z31,yj,Z41]
     ·linarith only[le_max_right (T-2) 0,h.q.hc,h.q.hL,h.q.he.1,h.q.hi,h.q.hv.1,h.cz,ut,high.eq,high.w2,g0x0,wax0,Z31,yj,Z40,Z41,Z43]
     ·linarith only[le_max_right (T-2) 0,h.q.hc,h.q.hL,h.q.hi,h.cz,ut,ie,high.w2,high.w5,lm,g0x0,wax0,Z31,yj,Z40,Z41,Z43]
     ·linarith only[le_max_right (T-2) 0,h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.cz,ut,ie,high.eq,lm,g0x0,wax0,Z31,yj,Z40,Z41,Z43]
     ·linarith only[le_max_right (T-2) 0,h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.cz,ut,ie,high.eq,lm,g0x0,wax0,Z31,yj,Z40,Z41,Z43]
    ·rcases h.ubv high with ⟨Z40,Z41⟩|⟨Z40,Z41,Z42,Z43⟩|⟨Z40,Z41,Z42,Z43⟩|⟨Z40,Z41,Z42,Z43,Z44⟩|⟨Z40,Z41,Z42,Z43,Z44⟩
     ·linarith only[le_max_right (T-2) 0,h.q.hc,h.q.hL,h.q.he.1,h.q.hi,h.cz,h.pay.floor,av,ie,high.eq,high.w2,lm,g0x0,wax1,Z30,yj,Z41]
     ·linarith only[le_max_right (T-2) 0,h.q.hc,h.q.hL,h.q.he.1,h.q.hi,h.q.hv.1,h.cz,ut,high.eq,high.w2,g0x0,wax1,Z30,yj,Z40,Z41,Z43]
     ·linarith only[le_max_right (T-2) 0,h.q.hc,h.q.hL,h.q.hi,h.cz,ut,ie,high.w2,high.w5,lm,g0x0,wax1,Z30,yj,Z40,Z41,Z43]
     ·linarith only[le_max_right (T-2) 0,h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.cz,ut,ie,high.eq,lm,g0x0,wax1,Z30,yj,Z40,Z41,Z43]
     ·linarith only[le_max_right (T-2) 0,h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.cz,ut,ie,high.eq,lm,g0x0,wax1,Z30,yj,Z40,Z41,Z43]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,ubL,ubM] at y
   have y2:=restY (by omega)
   simp only[ubq,psiSpec] at y2
   have yj:=jr (by omega)
   norm_num[urn,eSpec] at yj
   linarith only[le_max_right (T-2) 0,h.q.hL,h.q.he.1,h.q.hi,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,un,av,high.eq,high.w2,lm,g0x0,g0x1,y,yj]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,ubL,ubM] at y
   have y2:=restY (by omega)
   simp only[ubq,psiSpec] at y2
   have yj:=jr (by omega)
   norm_num[urn,eSpec] at yj
   linarith only[le_max_right (T-2) 0,h.q.hL,h.q.he.1,h.q.hi,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,un,av,cm,high.eq,high.w2,lm,g0x0,y,yj]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,ubL,ubM] at y
   have y2:=restY (by omega)
   simp only[ubq,psiSpec] at y2
   have yj:=jr (by omega)
   norm_num[urn,eSpec] at yj
   linarith only[le_max_right (T-2) 0,h.q.hL,h.q.he.1,h.q.hi,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,un,av,high.eq,high.w2,lm,g0x0,g0x1,y,yj]
end ProximityPrize.SubmissionBinaryLower.ube.ubf
end
namespace ProximityPrize.SubmissionBinaryLower.uga.Frame
open Lean (RArray)
open FQ RationalRows ube.ubf
set_option maxRecDepth 25000
set_option maxHeartbeats 240000000
theorem LF5244j (z:Site74) (J:ℚ) (b:J+4096≤2*(2*(z.x18-z.x19)+(z.x15-2*z.x19))) (pay:∀ (d:Line53) (C E:ℤ),ule .e .psi 1024 d C E → 0≤d.total 1024 z.db (2*z.dt+z.du) (z.back+z.boost) z.dt z.x14 ((z.x18-z.x19)/2) z.x10 (z.x17+z.x15-z.x19) (z.x15-2*z.x19) (z.x4+z.x5) z.x5 z.x6 (z.x8-z.x27) z.joint z.cr z.xr z.sr+C*z.mix+E*J):F5244 z:=by
 have h:=pay ⟨97895237,97895237,-95070155,20159908,57033189,-77192957,-14852571,0,4000000010,270831893,1409826,21090278,-30912384,2197354,2869359,0,1734361⟩ (0) (956452) ⟨by decide,by decide,by decide,jet75e183k20⟩
 change (48001745156096+((-2819652)*z.back+((-2819652)*z.boost+((-8000000020)*z.cr+(224411152*z.db+(308772512*z.dt+(154386194*z.du+((-541663786)*z.joint+((-3468722)*z.sr+((-20159908)*z.x10+((-29705142)*z.x14+(36493728*z.x15+((-114066378)*z.x17+(35915985*z.x18+((-222969819)*z.x19+((-195790474)*z.x4+((-195790474)*z.x5+190140310*z.x6)))))))))))))))))≤0
 norm_num [Line53.total,Line53.offset] at h
 linear_combination (4:ℚ)/2*h + (3825808:ℚ)/2*b
end ProximityPrize.SubmissionBinaryLower.uga.Frame

section
set_option maxHeartbeats 95000000
set_option maxRecDepth 7600
namespace ProximityPrize.SubmissionBinaryLower.ube.ubf
theorem cast75xh488k0:Rules53 .p 512 ⟨35376671,24256594,-30923016,6203205,18777543,-24980607,-5967945,0,4000000010,87385248,627998,4057037,-9095315,2456761,391081,715444,897464⟩:=by
 constructor
 ·intro k r e w a H c b v i p T u z L xT yT h lev hb0 hz cost
  norm_num[ubJ] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ez,ezr,erz,kz,kwz,az,ar⟩:=h.noG hz
  simp only[Mode53.zero,Zero,Mode53.spec] at cost
  rcases cost with ⟨z0x0,z0x1,z0x2,z0x3⟩|⟨z0x0,z0x1,z0x2,z0x3,z0x4⟩|⟨z0x0,z0x1⟩|⟨z0x0,z0x1,z0x2⟩|⟨z0x0,z0x1⟩|⟨z0x0,z0x1,z0x2⟩|⟨z0x0,z0x1,z0x2⟩|⟨z0x0,z0x1⟩
  ·rcases h.vCases with Z10|⟨Z10,Z11,Z12,Z13,Z14,Z15⟩
   ·rcases h.neg hz with Z20|⟨Z20,Z21⟩
    ·rcases h.ucJ with ⟨Z30,Z31⟩|⟨Z30,Z31⟩|⟨Z30,Z31,Z32,Z33⟩|⟨Z30,Z31,Z32,Z33⟩|⟨Z30,Z31,Z32,Z33⟩|⟨Z30,Z31,Z32,Z33⟩|⟨Z30,Z31,Z32,Z33⟩
     ·linarith only[h.q.hc,h.q.hr,h.bi,h.cz,h.pay.pos,re,ue,ezr,erz,z0x0,z0x1,z0x2,z0x3,Z10,Z30]
     ·rcases ubS (show (a-a%2)%2=0 by omega) (by decide) (0) with Z40|Z40
      ·linarith only[h.q.hc,h.q.hi,h.q.hs,h.bi,h.cz,h.pay.pos,re,ut,erz,z0x0,z0x1,z0x2,z0x3,Z10,Z30]
      ·linarith only[h.q.hc,h.bi,h.cz,h.pay.pos,h.limit,re,un,ut,ue,ya,erz,z0x0,z0x1,z0x2,z0x3,Z10,Z40]
     ·linarith only[h.q.hc,h.q.he.2,h.q.hi,h.bi,h.cz,h.pay.pos,ut,erz,z0x0,z0x1,z0x2,z0x3,Z10,Z30,Z31,Z32]
     ·rcases ubS h.q.hp (by decide) (0) with Z40|Z40
      ·linarith only[h.q.he.2,z0x0,Z31,Z32,Z40]
      ·linarith only[h.q.hc,h.q.he.2,h.q.hi,h.bi,h.so,h.cz,h.pay.pos,ut,erz,z0x1,z0x2,z0x3,Z10,Z30,Z40]
     ·linarith only[h.q.hc,h.q.he.2,h.q.hi,h.bi,h.cz,h.pay.pos,ut,erz,z0x0,z0x1,z0x2,z0x3,Z10,Z30,Z31,Z32]
     ·linarith only[h.q.hc,h.q.hv.1,h.bi,h.cz,h.pay.pos,ut,ez,erz,z0x0,z0x1,z0x2,z0x3,Z30,Z31,Z32,Z33]
     ·linarith only[h.q.hc,h.q.hv.1,h.bi,h.so,h.cz,ut,ez,erz,z0x0,z0x1,z0x2,z0x3,Z30,Z31,Z32,Z33]
    ·linarith only[h.q.hc,h.q.hi,h.q.hv.1,h.bi,h.cz,h.pay.pos,h.pay.pole.1,un,ezr,kwz,z0x0,z0x1,z0x2,z0x3,Z20]
   ·rcases step53 k (3) with Z20|Z20
    ·linarith only[h.q.hc,h.q.hi,h.bi,h.cz,h.pay.pos,h.pay.pole.1,un,ez,ezr,kz,z0x0,z0x1,z0x2,z0x3,Z10]
    ·linarith only[h.q.hc,h.q.hi,h.bi,h.cz,h.pay.pole.1,h.pay.floor,un,ez,ezr,z0x0,z0x1,z0x2,z0x3,Z10,Z11,Z20]
  ·linarith only[h.q.hc,h.q.hi,h.bi,h.pay.pos,h.pay.pole.1,un,ue,ezr,erz,kz,z0x0,z0x1,z0x2,z0x3,z0x4]
  ·rcases h.noGPay with Z10|⟨Z10,Z11⟩|Z10
   ·linarith only[h.q.he.1,h.q.hv.1,h.q.hv.2,h.b0,h.so,az,hz.hw,z0x0,Z10]
   ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hr,h.bi,h.cz,h.pay.floor,yn,ya,ez,ezr,erz,z0x0,z0x1,Z11]
   ·rcases h.ucJ with ⟨Z20,Z21⟩|⟨Z20,Z21⟩|⟨Z20,Z21,Z22,Z23⟩|⟨Z20,Z21,Z22,Z23⟩|⟨Z20,Z21,Z22,Z23⟩|⟨Z20,Z21,Z22,Z23⟩|⟨Z20,Z21,Z22,Z23⟩
    ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.bi,h.cz,av,ez,ezr,erz,az,z0x0,z0x1,Z10,Z21]
    ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hi,h.bi,h.cz,h.limit,un,ut,uv,ez,ezr,z0x0,z0x1,Z10,Z21]
    ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hv.1,h.q.hv.2,h.bi,h.cz,h.limit,ut,ezr,erz,hz.hw,z0x0,z0x1,Z20,Z23]
    ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.2,h.q.hv.1,h.bi,h.cz,h.limit,un,ut,ez,ezr,erz,z0x0,z0x1,Z23]
    ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hr,h.bi,h.cz,ut,ez,erz,z0x0,z0x1,Z20,Z22,Z23]
    ·rcases h.vCases with Z30|⟨Z30,Z31,Z32,Z33,Z34,Z35⟩
     ·rcases h.zero67 with Z40|Z40|Z40|⟨Z40,Z41⟩|Z40|Z40|Z40
      ·linarith only[Z20,Z40]
      ·linarith only[Z21,Z40]
      ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hr,h.bi,h.cz,h.limit,ut,ez,erz,z0x0,z0x1,Z20,Z40]
      ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.bi,h.cz,h.limit,ut,erz,z0x0,z0x1,Z20,Z41]
      ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.bi,h.cz,ut,erz,z0x0,z0x1,Z20,Z23,Z40]
      ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.bi,h.cz,h.limit,ut,erz,z0x0,z0x1,Z20,Z40]
      ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.bi,h.cz,h.limit,ut,erz,z0x0,z0x1,Z20,Z40]
     ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hi,h.bi,h.cz,h.pay.pole.1,un,ezr,z0x0,z0x1,Z10,Z23,Z30,Z31]
    ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hi,h.bi,h.cz,h.limit,un,ut,uv,ez,ezr,z0x0,z0x1,Z10,Z23]
  ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.bi,h.pay.floor,um,rb,ez,ezr,erz,az,z0x0,z0x1,z0x2]
  ·rcases h.noGPay with Z10|⟨Z10,Z11⟩|Z10
   ·linarith only[h.q.he.1,h.q.hv.1,h.q.hv.2,h.b0,h.so,az,hz.hw,z0x0,Z10]
   ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hr,h.bi,h.cz,h.pay.floor,av,ez,ezr,erz,z0x0,z0x1,Z11]
   ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.bi,h.cz,h.pay.pole.1,ut,av,ez,ezr,erz,z0x0,z0x1,Z10]
  ·linarith only[h.q.hc,h.q.hL,h.q.he.2,h.q.hi,h.bi,h.cz,h.pay.pos,ut,uk,ez,kz,kwz,z0x0,z0x1,z0x2]
  ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.2,h.q.hi,h.bi,h.pay.pos,ut,uk,ez,kz,kwz,z0x0,z0x1,z0x2]
  ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.2,h.q.hi,h.bi,h.cz,h.pay.pos,ut,uk,ez,kz,kwz,z0x0,z0x1]
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hb0 hg ie hw hf hp cost
  norm_num[ubJ] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ef,gr,her,lf⟩:=h.outside hg hw hf
  simp only[Mode53.far,Mode53.spec] at cost
  rcases ucN cost hp with ⟨z0x0,z0x1⟩|⟨z0x0,z0x1,z0x2⟩|⟨z0x0,z0x1,z0x2⟩|⟨z0x0,z0x1⟩
  ·rcases hf with Z10|Z10
   ·linarith only[h.q.hL,h.q.hX,h.q.he.1,h.q.hi,h.bi,h.so,h.cz,h.pay.pos,h.pay.pole.1,ut,uk,cm,hg,ie,z0x1,Z10]
   ·linarith only[h.q.hL,h.q.hX,h.q.he.1,h.q.hi,h.q.hv.1,h.bi,h.so,h.cz,h.pay.pos,h.pay.pole.1,av,yn,ya,cm,hg,z0x0,z0x1,Z10]
  ·linarith only[h.q.hL,h.q.hX,h.q.he.1,h.q.hi,h.bi,h.so,h.cz,h.pay.pos,um,ut,cm,hg,ie,gr,z0x1,z0x2]
  ·rcases hf with Z10|Z10
   ·linarith only[h.q.hX,h.q.he.1,h.q.hi,h.bi,h.so,h.cz,h.pay.pos,um,ut,cm,hg,ie,z0x0,z0x1,z0x2,Z10]
   ·linarith only[h.q.hX,h.q.he.1,h.q.hi,h.bi,h.cz,h.pay.pos,h.pay.pole.1,av,cm,hg,ie,ef,gr,z0x0,z0x1,z0x2,Z10]
  ·linarith only[h.q.hL,h.q.hX,h.q.he.1,h.q.hi,h.bi,h.cz,h.pay.floor,um,ut,av,cm,hg,ie,hw,gr,z0x0,z0x1]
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
    ·linarith only[h.q.hc,h.q.he.1,h.q.hi,h.q.hv.1,h.bi,h.so,h.cz,h.pay.pos,h.pay.pole.1,av,yn,ya,hg,hs,hL,hX,Z10,Z11,Z20]
    ·linarith only[h.q.hc,h.q.he.1,h.q.hi,h.bi,h.so,h.cz,h.pay.pos,um,ut,hg,ie,hs,hL,hX,Z10,Z11,Z20]
   ·rcases nu with Z20|Z20
    ·linarith only[h.q.hc,h.q.he.1,h.q.hi,h.q.hv.1,h.bi,h.so,h.cz,h.pay.pos,h.pay.pole.1,av,yn,ya,hg,hs,Z10,Z11,Z12,Z13,Z20]
    ·linarith only[h.q.hc,h.q.he.1,h.q.hi,h.bi,h.so,h.cz,h.pay.pos,um,ut,hg,ie,hs,Z10,Z11,Z12,Z13,Z20]
   ·rcases nu with Z20|Z20
    ·linarith only[h.q.hc,h.q.he.1,h.q.hi,h.q.hv.1,h.bi,h.so,h.cz,h.pay.pos,h.pay.pole.1,av,yn,ya,hg,hs,Z10,Z11,Z12,Z13,Z20]
    ·linarith only[h.q.hc,h.q.he.1,h.q.hi,h.bi,h.so,h.cz,h.pay.pos,um,ut,hg,ie,hs,Z10,Z11,Z12,Z13,Z20]
   ·rcases nu with Z20|Z20
    ·linarith only[h.q.hc,h.q.he.1,h.q.hi,h.q.hs,h.bi,h.so,h.cz,h.pay.pos,h.pay.pole.1,av,yn,ya,hs,rv,lmu,xmu,g0x0,Z12,Z20]
    ·linarith only[h.q.hc,h.q.he.1,h.q.hi,h.q.hr,h.q.hs,h.bi,h.cz,h.pay.pos,h.pay.pole.1,ur,ie,hs,g0x0,Z10,Z11,Z12]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,ubL,ubM] at y
   rcases nu with Z10|Z10
   ·linarith only[h.q.he.1,h.q.hi,h.q.hv.1,h.bi,h.so,h.cz,h.pay.pos,h.pay.pole.1,av,yn,ya,cm,hs,hX,lmu,xmu,g0x0,y,Z10]
   ·linarith only[h.q.he.1,h.q.hi,h.bi,h.so,h.cz,h.pay.pos,h.pay.pole.1,ut,ur,cm,hs,rv,lmu,xmu,g0x0,y,Z10]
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
   ·linarith only[h.q.hc,h.q.hX,h.q.hv.1,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,av,yn,ya,hg,ie,hw,high.eq,wax0,wax1,wax2]
   ·rcases ubS h.q.hp (by decide) (230) with Z20|Z20
    ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hv.1,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,av,yn,ya,hg,ie,high.eq,wax0,wax1,Z20]
    ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hi,h.bi,h.so,h.cz,h.pay.pos,ut,av,ie,high.eq,g0x0,wax0,wax1,Z20]
   ·rcases h.vCases with Z20|⟨Z20,Z21,Z22,Z23,Z24,Z25⟩
    ·rcases ubS h.q.hp (by decide) (204) with Z30|Z30
     ·linarith only[h.q.hc,h.q.hv.1,h.q.hv.2,h.b0,h.so,h.cz,h.pay.pos,ut,av,yn,ya,hg,high.eq,wax0,wax1,wax2,wax3,Z30]
     ·rcases h.cash67 with Z40|⟨Z40,Z41⟩
      ·rcases ubS (show (a-a%2)%2=0 by omega) (by decide) (0) with Z50|Z50
       ·rcases step53 k (307) with Z60|Z60
        ·linarith only[h.q.hv.1,h.b0,h.so,ay,ie,high.eq,g0x0,wax0,Z30,Z50,Z60]
        ·linarith only[h.q.hc,h.q.he.1,h.q.hi,h.q.ha,h.bi,h.cz,h.pay.pos,ut,hg,high.eq,wax0,wax1,wax2,wax3,Z20,Z40,Z60]
       ·linarith only[h.q.hc,h.q.he.1,h.q.hi,h.bi,h.so,h.cz,h.pay.pos,ut,ya,hg,high.eq,wax0,wax1,wax2,wax3,Z20,Z40,Z50]
      ·linarith only[h.q.hc,h.q.he.1,h.q.hi,h.bi,h.so,h.cz,h.pay.pos,av,high.eq,g0x0,wax0,wax1,wax2,wax3,Z20,Z30,Z40]
    ·linarith only[h.q.hc,h.q.hi,h.bi,h.so,h.cz,h.pay.pos,h.pay.pole.1,hg,ie,high.eq,wax0,wax1,wax2,wax3,Z20,Z21,Z25]
   ·rcases ubS h.q.hp (by decide) (179) with Z20|Z20
    ·rcases step53 e (0) with Z30|Z30
     ·linarith only[h.q.hv.1,h.q.ha,h.b0,h.so,hg,ie,high.eq,wax0,Z20,Z30]
     ·linarith only[h.q.hc,h.q.hL,h.q.hi,h.q.hv.1,h.b0,h.cz,h.pay.pos,h.pay.pole.1,ut,av,hg,high.eq,la,wax0,wax1,wax2,Z30]
    ·rcases h.cash67 with Z30|⟨Z30,Z31⟩
     ·rcases ubS (show (a-a%2)%2=0 by omega) (by decide) (1) with Z40|Z40
      ·rcases ubS (show (a-a%2)%2=0 by omega) (by decide) (0) with Z50|Z50
       ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hi,h.bi,h.cz,h.pay.pos,ut,ay,ie,high.eq,g0x0,wax0,wax1,wax2,Z20,Z30,Z50]
       ·rcases step53 k (333) with Z60|Z60
        ·linarith only[h.q.hv.1,h.b0,h.so,ay,ie,high.eq,g0x0,wax0,Z20,Z40,Z60]
        ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hi,h.bi,h.cz,h.pay.pos,ut,ya,hg,ie,high.eq,wax0,wax1,wax2,Z30,Z50,Z60]
      ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hi,h.bi,h.so,h.cz,h.pay.pos,ut,ya,hg,ie,high.eq,wax0,wax1,wax2,Z30,Z40]
     ·rcases h.uCases with Z40|⟨Z40,Z41,Z42,Z43,Z44⟩
      ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hi,h.bi,h.so,h.cz,h.pay.pos,ie,g0x0,wax0,wax1,wax2,Z20,Z30,Z40]
      ·rcases ubS h.q.hp (by decide) (180) with Z50|Z50
       ·linarith only[h.q.hc,h.q.hL,h.q.hv.1,h.b0,h.so,h.cz,h.pay.pos,uv,hg,ie,high.eq,wax0,wax1,wax2,Z30,Z42,Z50]
       ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hi,h.q.hv.1,h.b0,h.so,h.cz,uv,high.eq,g0x0,wax0,wax1,wax2,Z30,Z31,Z50]
   ·rcases h.ubv high with ⟨Z20,Z21⟩|⟨Z20,Z21,Z22,Z23⟩|⟨Z20,Z21,Z22,Z23⟩|⟨Z20,Z21,Z22,Z23,Z24⟩|⟨Z20,Z21,Z22,Z23,Z24⟩
    ·linarith only[h.q.hc,h.q.hX,h.q.he.1,h.bi,h.cz,h.pay.floor,av,yn,ya,ie,high.eq,high.w2,lm,g0x0,wax0,wax1,wax2,Z21]
    ·rcases h.vCases with Z30|⟨Z30,Z31,Z32,Z33,Z34,Z35⟩
     ·linarith only[h.q.hc,h.q.hX,h.q.he.1,h.q.hv.1,h.bi,h.cz,ut,ie,high.eq,high.w2,g0x0,wax0,wax1,wax2,Z20,Z21,Z23]
     ·linarith only[h.q.hc,h.q.hX,h.q.hi,h.bi,h.cz,h.pay.pole.1,ie,high.eq,high.w2,g0x0,wax0,wax1,wax2,Z23,Z30,Z31,Z35]
    ·linarith only[h.q.hc,h.q.hX,h.q.hi,h.bi,h.cz,ut,ie,high.w2,high.w5,lm,g0x0,wax0,wax1,wax2,Z20,Z21,Z23]
    ·rcases ubS h.q.hp (by decide) (171) with Z30|Z30
     ·linarith only[h.q.hc,h.q.hX,h.q.hv.1,h.bi,h.cz,ut,ie,high.eq,lm,g0x0,wax0,wax1,wax2,Z20,Z21,Z23,Z30]
     ·linarith only[h.q.hc,h.q.hX,h.q.he.1,h.q.hv.1,h.bi,h.cz,ut,ie,high.eq,high.w5,g0x0,wax0,wax1,wax2,Z20,Z23,Z30]
    ·linarith only[h.q.hc,h.q.hX,h.q.he.1,h.q.hv.1,h.bi,h.cz,ut,ie,high.eq,lm,g0x0,wax0,wax1,wax2,Z20,Z21,Z23]
   ·rcases se g0x0 wax0 with ⟨Z20,Z21⟩|Z20
    ·simp only at Z21
     rcases h.ubv high with ⟨Z30,Z31⟩|⟨Z30,Z31,Z32,Z33⟩|⟨Z30,Z31,Z32,Z33⟩|⟨Z30,Z31,Z32,Z33,Z34⟩|⟨Z30,Z31,Z32,Z33,Z34⟩
     ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.bi,h.cz,h.pay.floor,av,yn,ya,ie,high.eq,high.w2,lm,g0x0,wax0,wax1,Z31]
     ·rcases ubS h.q.hp (by decide) (170) with Z40|Z40
      ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hv.1,h.bi,h.cz,ut,yn,ya,hg,ie,high.w2,lm,wax0,wax1,Z30,Z33,Z40]
      ·rcases step53 p (4239) with Z50|Z50
       ·rcases h.vCases with Z60|⟨Z60,Z61,Z62,Z63,Z64,Z65⟩
        ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hv.1,h.bi,h.cz,ut,ie,high.eq,g0x0,wax0,wax1,Z30,Z31,Z33,Z40,Z50]
        ·linarith only[h.q.hv.2,high.eq,high.w2,g0x0,wax0,Z33,Z50,Z60,Z61]
       ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hi,h.bi,h.cz,ut,ie,high.eq,g0x0,wax0,wax1,Z30,Z31,Z40,Z50]
     ·rcases h.vCases with Z40|⟨Z40,Z41,Z42,Z43,Z44,Z45⟩
      ·rcases ubS h.q.hp (by decide) (170) with Z50|Z50
       ·linarith only[h.q.he.2,h.q.ha,hg,lm,Z31,Z40,Z50]
       ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hi,h.bi,h.cz,ut,high.eq,lm,g0x0,wax0,wax1,Z30,Z31,Z33,Z40,Z50]
      ·linarith only[h.q.he.2,h.q.hi,high.w2,Z32,Z40,Z41]
     ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.bi,h.cz,ut,ie,high.eq,lm,g0x0,wax0,wax1,Z30,Z31,Z33]
     ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.bi,h.cz,ut,ie,high.eq,lm,g0x0,wax0,wax1,Z30,Z31,Z33]
    ·rcases h.ubv high with ⟨Z30,Z31⟩|⟨Z30,Z31,Z32,Z33⟩|⟨Z30,Z31,Z32,Z33⟩|⟨Z30,Z31,Z32,Z33,Z34⟩|⟨Z30,Z31,Z32,Z33,Z34⟩
     ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.bi,h.cz,h.pay.floor,av,yn,ya,ie,high.eq,high.w2,lm,g0x0,wax1,Z20,Z31]
     ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.bi,h.cz,ut,ie,high.eq,high.w2,g0x0,wax1,Z20,Z30,Z31,Z33]
     ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hi,h.bi,h.cz,ut,ie,high.w2,high.w5,lm,g0x0,wax1,Z20,Z30,Z31,Z33]
     ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.bi,h.cz,ut,ie,high.eq,lm,g0x0,wax1,Z20,Z30,Z31,Z33]
     ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.bi,h.cz,ut,ie,high.eq,lm,g0x0,wax1,Z20,Z30,Z31,Z33]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,ubL,ubM] at y
   linarith only[h.q.hL,h.q.hX,h.q.he.1,h.q.hi,h.bi,h.so,h.cz,h.pay.pos,h.pay.pole.1,un,av,high.eq,high.w2,lm,g0x0,g0x1,y]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,ubL,ubM] at y
   linarith only[h.q.hL,h.q.hX,h.q.he.1,h.q.hi,h.bi,h.so,h.cz,h.pay.pos,h.pay.pole.1,un,av,cm,high.eq,high.w2,lm,g0x0,y]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,ubL,ubM] at y
   linarith only[h.q.hL,h.q.hX,h.q.he.1,h.q.hi,h.bi,h.so,h.cz,h.pay.pos,h.pay.pole.1,un,av,cm,high.eq,high.w2,lm,g0x1,y]
end ProximityPrize.SubmissionBinaryLower.ube.ubf
end
namespace ProximityPrize.SubmissionBinaryLower.uga.Frame
open Lean (RArray)
open FQ RationalRows ube.ubf
set_option maxRecDepth 25000
set_option maxHeartbeats 240000000
theorem LF5150 (z:Site74) (pay:∀ (d:Line53),ub6 .p 512 d → 0≤d.total 512 z.db (2*z.dt+z.du) z.back z.dt z.x14 ((z.x18-z.x19)/2) z.x10 (z.x17+z.x15-z.x19) (z.x15-2*z.x19) (z.x4+z.x5) z.x5 z.x6 (z.x8-z.x27) z.joint z.cr z.xr z.sr):F5150 z:=by
 have h:=pay ⟨35376671,24256594,-30923016,6203205,18777543,-24980607,-5967945,0,4000000010,87385248,627998,4057037,-9095315,2456761,391081,715444,897464⟩ ⟨by decide,by decide,by decide,cast75xh488k0⟩
 change (15795373384704+((-1255996)*z.back+((-8000000020)*z.cr+(74303796*z.db+(109314040*z.dt+(49961496*z.du+((-174770496)*z.joint+((-1794928)*z.sr+((-6203205)*z.x10+((-11935890)*z.x14+(12406128*z.x15+((-37555086)*z.x17+(12606499*z.x18+((-74973841)*z.x19+((-70753342)*z.x4+((-48513188)*z.x5+(61846032*z.x6+(-1430888)*z.xr)))))))))))))))))≤0
 norm_num [Line53.total,Line53.offset] at h
 linear_combination (2:ℚ)/1*h
end ProximityPrize.SubmissionBinaryLower.uga.Frame

section
set_option maxHeartbeats 95000000
set_option maxRecDepth 7600
namespace ProximityPrize.SubmissionBinaryLower.ube.ubf
theorem cast75xi404k0:Rules53 .p 1024 ⟨30819732,24687675,-30191526,6072822,18363788,-24436470,-6335716,0,1891228,4,600510,1512318,-8290366,0,258327,779315,822329⟩:=by
 constructor
 ·intro k r e w a H c b v i p T u z L xT yT h lev hb0 hz cost
  norm_num[ubJ] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ez,ezr,erz,kz,kwz,az,ar⟩:=h.noG hz
  simp only[Mode53.zero,Zero,Mode53.spec] at cost
  rcases cost with ⟨z0x0,z0x1,z0x2,z0x3⟩|⟨z0x0,z0x1,z0x2,z0x3,z0x4⟩|⟨z0x0,z0x1⟩|⟨z0x0,z0x1,z0x2⟩|⟨z0x0,z0x1⟩|⟨z0x0,z0x1,z0x2⟩|⟨z0x0,z0x1,z0x2⟩|⟨z0x0,z0x1⟩
  ·rcases h.neg hz with Z10|⟨Z10,Z11⟩
   ·rcases h.vCases with Z20|⟨Z20,Z21,Z22,Z23,Z24,Z25⟩
    ·rcases h.ucJ with ⟨Z30,Z31⟩|⟨Z30,Z31⟩|⟨Z30,Z31,Z32,Z33⟩|⟨Z30,Z31,Z32,Z33⟩|⟨Z30,Z31,Z32,Z33⟩|⟨Z30,Z31,Z32,Z33⟩|⟨Z30,Z31,Z32,Z33⟩
     ·linarith only[h.q.hc,h.q.hi,h.q.hs,h.bi,h.pay.pos,un,ue,erz,z0x0,z0x1,z0x2,z0x3,Z20,Z30]
     ·linarith only[h.q.hc,h.q.hi,h.q.hs,h.bi,h.pay.pos,un,ut,ue,erz,z0x0,z0x1,z0x2,z0x3,Z20]
     ·linarith only[h.q.hc,h.q.he.2,h.q.hi,h.bi,h.pay.pos,ut,erz,z0x0,z0x1,z0x2,z0x3,Z20,Z30,Z31,Z32]
     ·linarith only[h.q.hc,h.q.he.2,h.q.hi,h.bi,h.pay.pos,ut,erz,z0x0,z0x1,z0x2,z0x3,Z20,Z30,Z31,Z32]
     ·linarith only[h.q.hc,h.q.he.2,h.q.hi,h.bi,h.pay.pos,ut,erz,z0x0,z0x1,z0x2,z0x3,Z20,Z30,Z31,Z32]
     ·linarith only[h.q.hc,h.q.hv.1,h.bi,h.pay.pos,ut,ez,erz,z0x0,z0x1,z0x2,z0x3,Z30,Z31,Z32,Z33]
     ·linarith only[h.q.hc,h.q.hv.1,h.bi,h.so,ut,ez,erz,z0x0,z0x1,z0x2,z0x3,Z30,Z31,Z32,Z33]
    ·linarith only[h.q.hc,h.q.hi,h.bi,h.pay.pos,h.pay.pole.1,un,ez,ezr,erz,kz,z0x1,z0x2,z0x3,Z20]
   ·rcases h.vCases with Z20|⟨Z20,Z21,Z22,Z23,Z24,Z25⟩
    ·linarith only[h.q.hc,h.q.hi,h.bi,h.pay.pos,h.pay.pole.1,re,ur,ezr,z0x0,z0x1,z0x2,z0x3,Z10,Z20]
    ·linarith only[h.q.hc,h.q.he.1,h.q.hi,h.bi,h.pay.pos,h.pay.pole.1,un,ezr,z0x0,z0x1,z0x2,z0x3,Z10,Z20]
  ·rcases h.noGPay with Z10|⟨Z10,Z11⟩|Z10
   ·linarith only[h.q.hc,h.q.hi,h.bi,h.so,h.pay.pos,h.pay.pole.1,un,ue,ezr,erz,z0x0,z0x1,z0x2,z0x4]
   ·linarith only[h.q.hc,h.q.he.1,h.q.hi,h.bi,h.pay.pos,un,ue,ezr,erz,z0x0,z0x1,z0x2,z0x4,Z10]
   ·linarith only[h.q.hc,h.q.hi,h.bi,h.so,h.pay.pos,h.pay.pole.1,un,ue,ezr,erz,z0x0,z0x1,z0x2,z0x4]
  ·rcases h.noGPay with Z10|⟨Z10,Z11⟩|Z10
   ·linarith only[h.q.he.1,h.q.hv.1,h.q.hv.2,h.b0,h.so,az,hz.hw,z0x0,Z10]
   ·rcases h.cash67 with Z20|⟨Z20,Z21⟩
    ·linarith only[Z10,Z20]
    ·rcases ubS h.modT (by decide) (512) with Z30|Z30
     ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hv.1,h.q.hr,h.bi,ur,ue,erz,az,hz.hw,z0x0,z0x1,Z21,Z30]
     ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hv.1,h.q.hr,h.bi,h.pay.floor,ez,ezr,erz,az,hz.hw,z0x0,z0x1,Z21]
   ·rcases h.cash67 with Z20|⟨Z20,Z21⟩
    ·rcases h.ucJ with ⟨Z30,Z31⟩|⟨Z30,Z31⟩|⟨Z30,Z31,Z32,Z33⟩|⟨Z30,Z31,Z32,Z33⟩|⟨Z30,Z31,Z32,Z33⟩|⟨Z30,Z31,Z32,Z33⟩|⟨Z30,Z31,Z32,Z33⟩
     ·linarith only[Z20,Z30]
     ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hi,h.bi,h.limit,un,ut,uv,ez,ezr,z0x0,z0x1,Z10,Z31]
     ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.bi,h.limit,ut,erz,z0x0,z0x1,Z20,Z33]
     ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.2,h.q.hv.1,h.bi,h.limit,un,ut,ez,ezr,erz,z0x0,z0x1,Z33]
     ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hv.1,h.q.hv.2,h.q.hr,h.bi,ut,ez,erz,z0x0,z0x1,Z20,Z32,Z33]
     ·rcases h.vCases with Z40|⟨Z40,Z41,Z42,Z43,Z44,Z45⟩
      ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.2,h.bi,h.limit,ut,ue,ez,z0x0,z0x1,Z10,Z20,Z33,Z40]
      ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hi,h.bi,h.pay.pole.1,un,ezr,z0x0,z0x1,Z10,Z33,Z40,Z41]
     ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hi,h.bi,h.limit,un,ut,uv,ez,ezr,erz,z0x0,z0x1,Z33]
    ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hv.1,h.q.hv.2,h.q.hr,h.bi,ezr,erz,az,hz.hw,z0x0,z0x1,Z10,Z21]
  ·rcases h.noGPay with Z10|⟨Z10,Z11⟩|Z10
   ·linarith only[h.q.he.1,h.q.hv.1,h.q.hv.2,h.b0,h.so,az,hz.hw,z0x0,Z10]
   ·rcases h.cash67 with Z20|⟨Z20,Z21⟩
    ·linarith only[Z10,Z20]
    ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hv.1,h.q.hr,h.bi,h.pay.floor,ez,ezr,erz,az,hz.hw,z0x0,z0x2,Z21]
   ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hr,h.bi,h.pay.pole.1,ez,ezr,erz,az,z0x0,z0x2,Z10]
  ·rcases h.noGPay with Z10|⟨Z10,Z11⟩|Z10
   ·linarith only[h.q.he.1,h.q.hv.1,h.q.hv.2,h.b0,h.so,az,hz.hw,z0x0,Z10]
   ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hv.1,h.q.hr,h.bi,h.pay.floor,av,ez,ezr,erz,hz.hw,z0x0,z0x1,Z11]
   ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hr,h.bi,h.pay.pole.1,ez,ezr,erz,az,z0x0,z0x1,Z10]
  ·linarith only[h.q.hc,h.q.hL,h.q.hi,h.bi,h.so,h.pay.pos,ut,uk,ez,kz,kwz,z0x0,z0x1,z0x2]
  ·rcases h.neg hz with Z10|⟨Z10,Z11⟩
   ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.2,h.q.hi,h.bi,h.pay.pos,h.pay.pole.1,ut,uk,kz,z0x0,z0x2,Z10]
   ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.2,h.q.hi,h.bi,h.pay.pos,um,ut,ez,z0x0,z0x2,Z10,Z11]
  ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hi,h.bi,h.so,h.pay.pos,ut,uk,ez,kz,kwz,z0x0,z0x1]
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hb0 hg ie hw hf hp cost
  norm_num[ubJ] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ef,gr,her,lf⟩:=h.outside hg hw hf
  simp only[Mode53.far,Mode53.spec] at cost
  rcases ucN cost hp with ⟨z0x0,z0x1⟩|⟨z0x0,z0x1,z0x2⟩|⟨z0x0,z0x1,z0x2⟩|⟨z0x0,z0x1⟩
  ·linarith only[h.q.hL,h.q.hX,h.q.he.2,h.q.hi,h.q.hv.2,h.bi,h.so,h.pay.pos,ut,uv,uk,cm,gr,her,z0x1]
  ·linarith only[h.q.hL,h.q.hX,h.q.he.2,h.q.hi,h.q.hv.2,h.bi,h.so,h.pay.pos,ut,uv,cm,gr,her,z0x1,z0x2]
  ·linarith only[h.q.hX,h.q.he.2,h.q.hi,h.q.hv.2,h.bi,h.so,h.pay.pos,ut,uv,cm,gr,her,z0x0,z0x1,z0x2]
  ·linarith only[h.q.hL,h.q.hX,h.q.he.2,h.q.hv.2,h.b0,h.bi,h.pay.floor,ut,uv,av,cm,hw,gr,her,z0x0,z0x1]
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
    ·linarith only[h.q.hc,h.q.he.2,h.q.hi,h.q.hv.1,h.bi,h.so,h.pay.pos,h.pay.pole.1,av,yn,ya,hg,hs,hL,hX,Z10,Z11,Z20]
    ·linarith only[h.q.hc,h.q.he.2,h.q.hi,h.q.hv.2,h.bi,h.so,h.pay.pos,h.pay.pole.1,uv,hg,hs,hL,hX,Z10,Z11,Z20]
   ·rcases nu with Z20|Z20
    ·linarith only[h.q.hc,h.q.he.2,h.q.hi,h.q.hv.1,h.bi,h.so,h.pay.pos,h.pay.pole.1,av,yn,ya,hg,hs,Z10,Z11,Z12,Z13,Z20]
    ·linarith only[h.q.hc,h.q.he.2,h.q.hi,h.q.hv.2,h.bi,h.so,h.pay.pos,h.pay.pole.1,uv,hg,hs,Z10,Z11,Z12,Z13,Z20]
   ·rcases nu with Z20|Z20
    ·linarith only[h.q.hc,h.q.he.2,h.q.hi,h.q.hv.1,h.bi,h.so,h.pay.pos,h.pay.pole.1,av,yn,ya,hg,hs,Z10,Z11,Z12,Z13,Z20]
    ·linarith only[h.q.hc,h.q.he.2,h.q.hi,h.q.hv.2,h.bi,h.so,h.pay.pos,h.pay.pole.1,uv,hg,hs,Z10,Z11,Z12,Z13,Z20]
   ·rcases nu with Z20|Z20
    ·linarith only[h.q.hc,h.q.he.2,h.q.hi,h.bi,h.so,h.pay.pos,h.pay.pole.1,un,av,ue,hg,hs,rv,lmu,xmu,Z12,Z20]
    ·rcases uca nuq with Z30|⟨Z30,Z31⟩
     ·linarith only[h.q.hc,h.q.he.2,h.q.hi,h.q.hv.2,h.bi,h.so,h.pay.pos,h.pay.pole.1,uv,hs,g0x0,Z10,Z11,Z12,Z20,Z30]
     ·rcases h.cash67 with Z40|⟨Z40,Z41⟩
      ·linarith only[h.q.hc,h.q.he.2,h.q.hi,h.bi,h.so,h.pay.pos,un,ut,ue,hs,rv,g0x0,Z10,Z11,Z12]
      ·linarith only[h.q.hc,h.q.he.2,h.q.hi,h.b0,h.so,h.pay.pos,un,av,ue,hs,g0x0,Z10,Z11,Z12,Z40,Z41]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,ubL,ubM] at y
   rcases nu with Z10|Z10
   ·linarith only[h.q.he.2,h.q.hi,h.q.hv.1,h.bi,h.so,h.pay.pos,h.pay.pole.1,av,yn,ya,cm,hs,hX,lmu,xmu,g0x0,y,Z10]
   ·rcases uca nuq with Z20|⟨Z20,Z21⟩
    ·linarith only[h.q.he.2,h.q.hi,h.bi,h.so,h.pay.pos,h.pay.pole.1,uv,cm,ie,hs,lmu,xmu,g0x0,y,Z10,Z20]
    ·linarith only[h.q.he.2,h.q.hi,h.bi,h.so,h.pay.pos,h.pay.pole.1,ut,ue,cm,hs,rv,xmu,g0x0,y,Z20,Z21]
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
   ·linarith only[h.q.hc,h.q.hX,h.q.he.2,h.q.hv.1,h.b0,h.so,h.pay.pos,ut,av,hg,hw,high.eq,la,wax0,wax1,wax2]
   ·rcases ubS (show (a-a%2)%2=0 by omega) (by decide) (0) with Z20|Z20
    ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.2,h.q.hi,h.q.hv.1,h.b0,h.pay.pos,ut,av,ay,hg,high.eq,la,wax0,wax1,Z20]
    ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.2,h.q.hi,h.q.hv.1,h.b0,h.so,h.pay.pos,ut,av,ya,hg,high.eq,wax0,wax1,Z20]
   ·linarith only[h.q.hc,h.q.he.2,h.q.hi,h.q.hv.1,h.b0,h.so,h.pay.pos,ut,av,hg,high.eq,la,wax0,wax1,wax2,wax3]
   ·rcases ubS h.q.hp (by decide) (358) with Z20|Z20
    ·linarith only[h.q.hc,h.q.hL,h.q.he.2,h.q.hi,h.q.hv.1,h.b0,h.pay.pos,ut,av,hg,high.eq,la,wax0,wax1,wax2,Z20]
    ·linarith only[h.q.hc,h.q.hL,h.q.he.2,h.q.hi,h.q.hv.2,h.bi,h.so,h.pay.pos,h.pay.pole.1,uv,g0x0,wax0,wax1,wax2,Z20]
   ·rcases h.ubv high with ⟨Z20,Z21⟩|⟨Z20,Z21,Z22,Z23⟩|⟨Z20,Z21,Z22,Z23⟩|⟨Z20,Z21,Z22,Z23,Z24⟩|⟨Z20,Z21,Z22,Z23,Z24⟩
    ·rcases h.cash67 with Z30|⟨Z30,Z31⟩
     ·linarith only[Z20,Z30]
     ·linarith only[h.q.hc,h.q.hX,h.q.he.2,h.q.hv.2,h.bi,h.pay.floor,uv,av,high.eq,high.w2,lm,g0x0,wax0,wax1,wax2,Z31]
    ·linarith only[h.q.hc,h.q.hX,h.q.he.2,h.q.hv.1,h.q.hv.2,h.bi,ut,high.eq,high.w2,g0x0,wax0,wax1,wax2,Z20,Z22,Z23]
    ·linarith only[h.q.hc,h.q.hX,h.q.he.2,h.bi,ut,uv,ie,high.eq,high.w2,high.w5,g0x0,wax0,wax1,wax2,Z20,Z23]
    ·linarith only[h.q.hc,h.q.hX,h.q.hv.1,h.q.hv.2,h.bi,ut,ie,high.eq,lm,g0x0,wax0,wax1,wax2,Z20,Z21,Z23]
    ·linarith only[h.q.hc,h.q.hX,h.q.hv.1,h.q.hv.2,h.bi,ut,ie,high.eq,lm,g0x0,wax0,wax1,wax2,Z20,Z21,Z23]
   ·rcases se g0x0 wax0 with ⟨Z20,Z21⟩|Z20
    ·simp only at Z21
     rcases h.cash67 with Z30|⟨Z30,Z31⟩
     ·rcases h.vCases with Z40|⟨Z40,Z41,Z42,Z43,Z44,Z45⟩
      ·rcases h.ubv high with ⟨Z50,Z51⟩|⟨Z50,Z51,Z52,Z53⟩|⟨Z50,Z51,Z52,Z53⟩|⟨Z50,Z51,Z52,Z53,Z54⟩|⟨Z50,Z51,Z52,Z53,Z54⟩
       ·linarith only[Z30,Z50]
       ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.2,h.q.hv.1,h.q.hv.2,h.bi,ut,high.eq,high.w2,g0x0,wax0,wax1,Z30,Z52,Z53]
       ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.2,h.bi,ut,yn,ya,high.eq,lm,g0x0,wax0,wax1,Z30,Z40,Z51,Z53]
       ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hv.1,h.q.hv.2,h.bi,ut,ie,high.eq,lm,g0x0,wax0,wax1,Z30,Z51,Z53]
       ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hv.1,h.q.hv.2,h.bi,ut,ie,high.eq,lm,g0x0,wax0,wax1,Z30,Z51,Z53]
      ·rcases h.ubv high with ⟨Z50,Z51⟩|⟨Z50,Z51,Z52,Z53⟩|⟨Z50,Z51,Z52,Z53⟩|⟨Z50,Z51,Z52,Z53,Z54⟩|⟨Z50,Z51,Z52,Z53,Z54⟩
       ·linarith only[Z30,Z50]
       ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.2,h.q.hv.2,h.bi,h.pay.pole.1,high.eq,high.w2,g0x0,wax0,wax1,Z40,Z41,Z45,Z53]
       ·linarith only[h.q.he.2,h.q.hi,high.w2,Z40,Z41,Z52]
       ·linarith only[ie,high.w2,Z40,Z41,Z51]
       ·linarith only[ie,high.w2,Z40,Z41,Z51]
     ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.2,h.q.hv.2,h.bi,h.pay.floor,uv,av,high.eq,high.w2,lm,g0x0,wax0,wax1,Z31]
    ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.2,h.q.hv.1,h.q.hv.2,h.bi,h.pay.pole.1,h.pay.floor,av,high.eq,high.w2,lm,g0x0,wax1,Z20]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,ubL,ubM] at y
   rcases hb2 g0x0 with Z10|⟨Z10,Z11⟩|Z10
   ·linarith only[h.q.hL,h.q.hX,h.q.he.2,h.q.hi,h.q.hv.1,h.b0,h.so,h.pay.pos,ut,av,high.eq,la,g0x0,g0x1,y,Z10]
   ·linarith only[h.q.hX,h.q.he.2,h.q.hi,h.q.hv.1,h.b0,h.so,h.pay.pos,ut,av,high.eq,la,g0x0,g0x1,y,Z10,Z11]
   ·rcases h.vCases with Z20|⟨Z20,Z21,Z22,Z23,Z24,Z25⟩
    ·linarith only[h.q.hL,h.q.hX,h.q.he.2,h.q.hv.1,h.q.hv.2,h.bi,h.pay.floor,ut,av,high.eq,high.w2,lm,g0x0,g0x1,y,Z10]
    ·linarith only[h.q.hL,h.q.hX,h.q.he.2,h.q.hv.2,h.bi,h.pay.pole.1,h.pay.floor,high.eq,high.w2,g0x0,g0x1,y,Z10,Z20,Z21,Z25]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,ubL,ubM] at y
   rcases hb3 g0x0 with Z10|⟨Z10,Z11,Z12⟩|Z10
   ·linarith only[h.q.hL,h.q.hX,h.q.he.2,h.q.hi,h.q.hv.1,h.b0,h.so,h.pay.pos,ut,av,cm,high.eq,la,g0x0,y,Z10]
   ·linarith only[h.q.he.2,h.q.hi,h.b0,h.so,h.pay.pos,ut,av,cm,high.eq,lm,la,g0x0,y,Z10,Z11,Z12]
   ·linarith only[h.q.hL,h.q.hX,h.q.he.2,h.q.hv.1,h.q.hv.2,h.bi,h.pay.pole.1,h.pay.floor,av,cm,high.eq,high.w2,lm,g0x0,y,Z10]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,ubL,ubM] at y
   linarith only[h.q.hL,h.q.hX,h.q.he.2,h.q.hi,h.bi,h.so,h.pay.pos,ut,av,cm,high.eq,high.w2,lm,la,g0x1,y]
end ProximityPrize.SubmissionBinaryLower.ube.ubf
end
namespace ProximityPrize.SubmissionBinaryLower.uga.Frame
open Lean (RArray)
open FQ RationalRows ube.ubf
set_option maxRecDepth 25000
set_option maxHeartbeats 240000000
theorem LF5133 (z:Site74) (pay:∀ (d:Line53),ub6 .p 1024 d → 0≤d.total 1024 z.db (2*z.dt+z.du) z.back z.dt z.x14 ((z.x18-z.x19)/2) z.x10 (z.x17+z.x15-z.x19) (z.x15-2*z.x19) (z.x4+z.x5) z.x5 z.x6 (z.x8-z.x27) z.joint z.cr z.xr z.sr):F5133 z:=by
 have h:=pay ⟨30819732,24687675,-30191526,6072822,18363788,-24436470,-6335716,0,1891228,4,600510,1512318,-8290366,0,258327,779315,822329⟩ ⟨by decide,by decide,by decide,cast75xi404k0⟩
 change (7668543806464+((-600510)*z.back+((-1891228)*z.cr+(36845148*z.db+(57876656*z.dt+(24436610*z.du+((-4)*z.joint+((-822329)*z.sr+((-3036411)*z.x10+((-6335716)*z.x14+(6072682*z.x15+((-18363788)*z.x17+(7313041*z.x18+((-37822193)*z.x19+((-30819732)*z.x4+((-24687675)*z.x5+(30191526*z.x6+(-779315)*z.xr)))))))))))))))))≤0
 norm_num [Line53.total,Line53.offset] at h
 linear_combination (2:ℚ)/2*h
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
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ez,ezr,erz,kz,kwz,az,ar⟩:=h.noG hz
  simp only[Mode53.zero,Zero,Mode53.spec] at cost
  rcases cost with ⟨z0x0,z0x1,z0x2,z0x3⟩|⟨z0x0,z0x1,z0x2,z0x3,z0x4⟩|⟨z0x0,z0x1⟩|⟨z0x0,z0x1,z0x2⟩|⟨z0x0,z0x1⟩|⟨z0x0,z0x1,z0x2⟩|⟨z0x0,z0x1,z0x2⟩|⟨z0x0,z0x1⟩
  ·rcases h.vCases with Z10|⟨Z10,Z11,Z12,Z13,Z14,Z15⟩
   ·rcases h.ucJ with ⟨Z20,Z21⟩|⟨Z20,Z21⟩|⟨Z20,Z21,Z22,Z23⟩|⟨Z20,Z21,Z22,Z23⟩|⟨Z20,Z21,Z22,Z23⟩|⟨Z20,Z21,Z22,Z23⟩|⟨Z20,Z21,Z22,Z23⟩
    ·linarith only[h.q.hc,h.q.hi,h.q.hs,h.bi,h.cz,ue,yn,ezr,erz,z0x0,z0x1,Z10,Z20]
    ·rcases ubS h.q.hp (by decide) (0) with Z30|Z30
     ·linarith only[h.q.hc,h.q.hi,h.q.hK,h.bi,h.cz,re,ut,yn,erz,z0x0,z0x1,Z10,Z20]
     ·linarith only[h.q.hc,h.q.he.2,h.q.hi,h.bi,h.so,h.cz,ut,ay,z0x0,z0x1,Z10,Z20,Z21,Z30]
    ·linarith only[h.q.hc,h.q.he.2,h.q.hi,h.bi,h.cz,ut,ay,erz,z0x0,z0x1,Z10,Z20,Z21,Z22]
    ·linarith only[h.q.hc,h.q.he.2,h.q.hi,h.bi,h.cz,ut,ay,erz,z0x0,z0x1,Z10,Z20,Z21,Z22]
    ·linarith only[h.q.hc,h.q.he.2,h.q.hi,h.bi,h.cz,ut,ay,erz,z0x0,z0x1,Z10,Z20,Z21,Z22]
    ·linarith only[h.q.hc,h.q.he.2,h.q.hi,h.bi,h.cz,ut,ay,erz,z0x0,z0x1,Z10,Z20,Z21,Z22]
    ·linarith only[h.q.hc,h.q.he.2,h.q.hi,h.bi,h.cz,ut,ay,erz,z0x0,z0x1,Z10,Z20,Z21,Z22]
   ·linarith only[h.q.hc,h.q.hi,h.bi,h.cz,h.pay.pole.1,un,yn,ez,ezr,kz,z0x0,z0x1,Z10]
  ·rcases h.ucJ with ⟨Z10,Z11⟩|⟨Z10,Z11⟩|⟨Z10,Z11,Z12,Z13⟩|⟨Z10,Z11,Z12,Z13⟩|⟨Z10,Z11,Z12,Z13⟩|⟨Z10,Z11,Z12,Z13⟩|⟨Z10,Z11,Z12,Z13⟩
   ·linarith only[h.q.hc,h.q.hi,h.bi,un,yn,ezr,erz,kz,kwz,z0x0,z0x1,z0x3,Z10]
   ·linarith only[h.q.hc,h.q.hi,h.bi,h.so,un,ut,yn,ezr,erz,kwz,z0x0,z0x1,z0x3]
   ·linarith only[h.q.hc,h.q.hi,h.bi,h.so,un,ut,yn,ezr,erz,z0x0,z0x1,z0x3,Z11,Z12]
   ·linarith only[h.q.hc,h.q.hi,h.bi,un,ut,uv,av,yn,ez,erz,z0x1,z0x3,Z11,Z12]
   ·linarith only[h.q.hc,h.q.he.1,h.q.hi,h.bi,un,ut,av,yn,ez,erz,z0x1,z0x3,Z11,Z12]
   ·linarith only[h.q.hc,h.q.hi,h.bi,un,ut,av,yn,ez,erz,kz,z0x1,z0x3,Z11,Z12]
   ·linarith only[h.q.hc,h.q.hi,h.bi,un,ut,av,yn,ez,erz,kz,z0x1,z0x3,Z11,Z12]
  ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hi,h.q.hr,h.bi,h.cz,h.pay.pole.1,un,yn,ezr,erz,z0x0]
  ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hi,h.q.hr,h.bi,h.pay.pole.1,un,yn,ezr,erz,z0x0,z0x1]
  ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hi,h.q.hr,h.bi,h.cz,h.pay.pole.1,un,yn,ezr,erz,z0x0]
  ·rcases ubS h.q.hp (by decide) (7) with Z10|Z10
   ·linarith only[h.q.hv.1,ez,kwz,z0x0,Z10]
   ·rcases h.neg hz with Z20|⟨Z20,Z21⟩
    ·linarith only[h.q.hc,h.q.hL,h.q.hi,h.bi,h.so,h.cz,ut,av,yn,ay,ez,z0x0,Z10,Z20]
    ·linarith only[h.q.hc,h.q.hL,h.q.hi,h.bi,h.cz,ut,av,yn,ay,ez,z0x0,Z10,Z20,Z21]
  ·linarith only[h.q.hc,h.q.hL,h.q.hi,h.bi,h.so,ut,uk,yn,ez,kz,kwz,z0x0,z0x1]
  ·linarith only[h.q.hc,h.q.hL,h.q.hi,h.bi,h.so,h.cz,ut,uk,yn,ez,kz,kwz,z0x0]
 ·intro k r e w a H G c b v i p T u z L xT yT sp sn sB h lev hb0 hg ie hw hf hp cost
  norm_num[ubJ] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ef,gr,her,lf⟩:=h.outside hg hw hf
  simp only[Mode53.far,Mode53.spec] at cost
  rcases ucN cost hp with ⟨z0x0,z0x1⟩|⟨z0x0,z0x1,z0x2⟩|⟨z0x0,z0x1,z0x2⟩|⟨z0x0,z0x1⟩
  ·linarith only[h.q.hL,h.q.hi,h.b0,h.so,h.cz,h.pay.pole.1,un,uv,yn,cm,ie,gr,her,z0x0,sB]
  ·linarith only[h.q.hL,h.q.hi,h.b0,h.so,h.cz,h.pay.pole.1,un,uv,yn,cm,ie,gr,her,z0x1,sB]
  ·linarith only[h.q.hi,h.b0,h.so,h.cz,h.pay.pole.1,un,uv,yn,cm,ie,gr,her,z0x0,z0x1,sB]
  ·linarith only[h.q.hL,h.q.hi,h.bi,h.cz,h.pay.pole.1,un,uv,yn,cm,ie,hw,gr,her,z0x0,sB]
 ·intro k r e w a H G c b v i p T u z L xT yT sp sn sB h lev hg ie hk hs hv hL hX cost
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
    ·linarith only[h.q.hc,h.q.hi,h.bi,h.cz,h.pay.pole.1,un,uv,av,yn,hg,ie,hk,hs,hL,Z10,sB,Z20]
    ·linarith only[h.q.hc,h.q.he.2,h.bi,h.so,h.cz,h.pay.pole.1,un,uv,yn,hg,ie,hs,hL,Z10,sB,Z20]
   ·rcases nu with Z20|Z20
    ·linarith only[h.q.hc,h.q.hi,h.bi,h.cz,h.pay.pole.1,un,uv,av,yn,hg,ie,hk,hs,Z10,Z11,sB,Z20]
    ·linarith only[h.q.hc,h.q.he.2,h.bi,h.so,h.cz,h.pay.pole.1,un,uv,yn,hg,ie,hs,Z10,Z11,sB,Z20]
   ·rcases nu with Z20|Z20
    ·linarith only[h.q.hc,h.q.hi,h.bi,h.cz,h.pay.pole.1,un,uv,av,yn,hg,ie,hk,hs,Z10,Z11,sB,Z20]
    ·linarith only[h.q.hc,h.q.he.2,h.bi,h.so,h.cz,h.pay.pole.1,un,uv,yn,hg,ie,hs,Z10,Z11,sB,Z20]
   ·linarith only[h.q.hc,h.q.hi,h.bi,h.cz,h.pay.pole.1,ut,ue,yn,ie,hk,hs,rv,g0x0,Z10,sn]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,ubL,ubM] at y
   rcases nu with Z10|Z10
   ·linarith only[h.q.he.2,h.q.hi,h.bi,h.cz,h.pay.pole.1,un,av,yn,cm,ie,hk,hs,lmu,g0x0,sn,sB,Z10]
   ·linarith only[h.q.he.2,h.q.hi,h.bi,h.cz,ut,av,yn,ay,cm,ie,hk,hs,rv,lmu,g0x0,sn,Z10]
 ·intro k r e w a H G c b v i p T u z L xT yT sp sn sB h lev hb0 high cost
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
   ·linarith only[h.q.hc,h.q.hv.1,h.b0,h.so,h.cz,h.pay.pole.1,un,av,yn,hg,ie,hw,high.eq,wax0,wax1,sB]
   ·linarith only[h.q.hc,h.q.hL,h.q.hi,h.b0,h.so,h.cz,h.pay.pole.1,un,uv,av,yn,hg,ie,high.eq,wax0,sB]
   ·rcases ubS h.q.hp (by decide) (25) with Z20|Z20
    ·linarith only[h.q.hc,h.q.he.2,h.b0,h.so,h.cz,h.pay.pole.1,un,av,yn,hg,high.eq,la,wax0,wax1,sB,Z20]
    ·linarith only[h.q.hc,h.q.hi,h.q.hv.2,h.bi,h.so,h.cz,ut,uv,ay,ie,high.eq,g0x0,wax0,wax1,sB,Z20]
   ·rcases ubS h.q.hp (by decide) (22) with Z20|Z20
    ·rcases ubS h.q.hp (by decide) (21) with Z30|Z30
     ·linarith only[h.q.he.2,h.q.hv.1,h.q.hv.2,h.q.ha,h.b0,h.so,hg,high.eq,wax0,Z30]
     ·linarith only[h.q.hc,h.q.hL,h.q.he.2,h.b0,h.so,h.cz,h.pay.pole.1,un,av,yn,hg,high.eq,la,wax0,sB,Z20]
    ·rcases h.vCases with Z30|⟨Z30,Z31,Z32,Z33,Z34,Z35⟩
     ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hi,h.b0,h.so,h.cz,ut,av,ay,hg,high.eq,wax0,sB,Z20,Z30]
     ·linarith only[h.q.hc,h.q.hL,h.q.hi,h.q.hv.2,h.bi,h.cz,h.pay.pole.1,yn,ie,high.eq,g0x0,wax0,sB,Z20,Z31,Z35]
   ·rcases h.vCases with Z20|⟨Z20,Z21,Z22,Z23,Z24,Z25⟩
    ·rcases h.ubv high with ⟨Z30,Z31⟩|⟨Z30,Z31,Z32,Z33⟩|⟨Z30,Z31,Z32,Z33⟩|⟨Z30,Z31,Z32,Z33,Z34⟩|⟨Z30,Z31,Z32,Z33,Z34⟩
     ·linarith only[h.q.hc,h.q.he.1,h.q.hi,h.bi,h.cz,av,yn,high.eq,lm,g0x0,wax0,wax1,sn,sB,Z20,Z30]
     ·linarith only[h.q.hc,h.q.hi,h.q.ha,h.bi,h.cz,ut,yn,high.eq,lm,g0x0,wax0,wax1,sn,Z20,Z30,Z31]
     ·linarith only[h.q.hc,h.q.hi,h.q.ha,h.bi,h.cz,ut,yn,high.eq,lm,g0x0,wax0,wax1,sB,Z20,Z30,Z31]
     ·linarith only[h.q.hc,h.q.he.1,h.bi,h.cz,ut,ay,ie,high.eq,lm,g0x0,wax0,wax1,sB,Z20,Z30,Z31]
     ·linarith only[h.q.hc,h.q.he.1,h.bi,h.cz,ut,ay,ie,high.eq,lm,g0x0,wax0,wax1,sB,Z20,Z30,Z31]
    ·rcases h.ubv high with ⟨Z30,Z31⟩|⟨Z30,Z31,Z32,Z33⟩|⟨Z30,Z31,Z32,Z33⟩|⟨Z30,Z31,Z32,Z33,Z34⟩|⟨Z30,Z31,Z32,Z33,Z34⟩
     ·linarith only[Z24,Z30]
     ·linarith only[h.q.hc,h.q.hi,h.bi,h.cz,h.pay.pole.1,yn,ie,high.eq,high.w2,g0x0,wax0,wax1,sn,Z20,Z21,Z25]
     ·linarith only[h.q.he.2,h.q.hi,high.w2,Z20,Z21,Z32]
     ·linarith only[ie,high.w2,Z20,Z21,Z31]
     ·linarith only[ie,high.w2,Z20,Z21,Z31]
   ·rcases se g0x0 wax0 with ⟨Z20,Z21⟩|Z20
    ·simp only at Z21
     linarith only[h.q.hc,h.q.hL,h.q.hi,h.bi,h.cz,ut,av,yn,ay,ie,high.eq,high.w2,lm,g0x0,wax0,sn]
    ·rcases h.ubv high with ⟨Z30,Z31⟩|⟨Z30,Z31,Z32,Z33⟩|⟨Z30,Z31,Z32,Z33⟩|⟨Z30,Z31,Z32,Z33,Z34⟩|⟨Z30,Z31,Z32,Z33,Z34⟩
     ·linarith only[h.q.hc,h.q.hL,h.q.hi,h.bi,h.cz,uv,av,ay,ie,high.eq,high.w2,lm,g0x0,Z20,sn,Z30]
     ·linarith only[h.q.hc,h.q.hL,h.q.hi,h.bi,h.cz,ut,yn,ay,high.eq,high.w2,g0x0,Z20,sn,Z30,Z31,Z32]
     ·linarith only[h.q.hc,h.q.hL,h.q.hi,h.bi,h.cz,ut,ay,high.eq,high.w2,high.w5,lm,g0x0,Z20,sn,Z30,Z31]
     ·linarith only[h.q.hc,h.q.hL,h.q.hi,h.bi,h.cz,ut,ay,ie,high.eq,lm,g0x0,Z20,sB,Z30,Z31,Z32]
     ·linarith only[h.q.hc,h.q.hL,h.q.hi,h.bi,h.cz,ut,ay,ie,high.eq,lm,g0x0,Z20,sB,Z30,Z31,Z32]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,ubL,ubM] at y
   rcases hb2 g0x0 with Z10|⟨Z10,Z11⟩|Z10
   ·linarith only[h.q.hL,h.q.hi,h.b0,h.so,h.cz,h.pay.pole.1,un,uv,av,yn,ie,high.eq,g0x0,g0x1,sB,Z10]
   ·linarith only[h.q.he.2,h.q.hi,h.b0,h.cz,h.pay.pole.1,uv,av,yn,ie,high.eq,la,g0x0,g0x1,sB,Z10,Z11]
   ·linarith only[h.q.hL,h.q.hi,h.bi,h.cz,ut,av,yn,ay,ie,high.eq,high.w2,lm,g0x0,g0x1,sn,Z10]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,ubL,ubM] at y
   rcases hb3 g0x0 with Z10|⟨Z10,Z11,Z12⟩|Z10
   ·linarith only[h.q.hL,h.q.hi,h.b0,h.so,h.cz,h.pay.pole.1,un,uv,av,yn,cm,ie,high.eq,g0x0,sB,Z10]
   ·linarith only[h.q.hi,h.bi,h.so,h.cz,ut,av,yn,cm,ie,high.eq,high.w2,la,g0x0,sn,Z10,Z11]
   ·linarith only[h.q.hL,h.q.hi,h.bi,h.cz,ut,av,yn,ay,cm,ie,high.eq,high.w2,lm,g0x0,sn,Z10]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,ubL,ubM] at y
   linarith only[h.q.hL,h.q.he.2,h.q.hi,h.bi,h.cz,h.pay.pole.1,ut,av,ay,cm,ie,high.eq,high.w2,la,g0x1,sn]
end ProximityPrize.SubmissionBinaryLower.ube.ubf
end
namespace ProximityPrize.SubmissionBinaryLower.uga.Frame
open Lean (RArray)
open FQ RationalRows ube.ubf
set_option maxRecDepth 25000
set_option maxHeartbeats 240000000
theorem LF5161 (z:Site74) (pay:∀ (d:Line53) (E:ℤ),0≤d.n → 0≤d.p → 0≤d.l → RulesSp73 .a 64 d E → 0≤d.total 64 z.db (2*z.dt+z.du) z.back z.dt z.x14 ((z.x18-z.x19)/2) z.x10 (z.x17+z.x15-z.x19) (z.x15-2*z.x19) (z.x4+z.x5) z.x5 z.x6 (z.x8-z.x27) z.joint z.cr z.xr z.sr+E*z.x23):F5161 z:=by
 have h:=pay ⟨4000000500,2342844529,-3999999980,963834718,1036165397,-1999999975,-405855341,176042865,261898152,2000000010,0,139112135,-952831874,10416669,238207999,0,0⟩ (3637408501) (by decide) (by decide) (by decide) cast75xs576k0
 change (712358647889856+((-261898152)*z.cr+(3369690174*z.db+(4352086016*z.dt+(2000000115*z.du+((-2000000010)*z.joint+((-481917359)*z.x10+((-405855341)*z.x14+(963834578*z.x15+((-1036165397)*z.x17+(674135273*z.x18+((-3637969826)*z.x19+((-3637408501)*z.x23+(176042865*z.x27+((-4000000500)*z.x4+((-2342844529)*z.x5+(3999999980*z.x6+(-176042865)*z.x8)))))))))))))))))≤0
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
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ez,ezr,erz,kz,kwz,az,ar⟩:=h.noG hz
  change Zero45 _ _ _ _ _ at cost
  rcases cost with ⟨z0x0,z0x1,z0x2,z0x3⟩|⟨z0x0,z0x1⟩|⟨z0x0,z0x1⟩|⟨z0x0,z0x1⟩|⟨z0x0,z0x1⟩
  ·rcases h.vCases with Z10|⟨Z10,Z11,Z12,Z13,Z14,Z15⟩
   ·rcases h.ucJ with ⟨Z20,Z21⟩|⟨Z20,Z21⟩|⟨Z20,Z21,Z22,Z23⟩|⟨Z20,Z21,Z22,Z23⟩|⟨Z20,Z21,Z22,Z23⟩|⟨Z20,Z21,Z22,Z23⟩|⟨Z20,Z21,Z22,Z23⟩
    ·linarith only[h.q.hc,h.q.hi,h.q.hs,un,ue,erz,z0x0,z0x1,Z10,Z20]
    ·rcases ubS h.q.hp (by decide) (0) with Z30|Z30
     ·linarith only[h.q.hc,h.q.hi,h.q.hK,re,un,ut,erz,z0x0,z0x1,Z10]
     ·linarith only[h.q.hc,h.q.he.2,h.q.hi,h.b0,h.so,un,ut,z0x0,z0x1,Z10,Z30]
    ·linarith only[h.q.hc,h.q.he.2,h.q.hi,un,ut,erz,z0x0,z0x1,Z10,Z21,Z22]
    ·linarith only[h.q.hc,h.q.he.2,h.q.hi,un,ut,erz,z0x0,z0x1,Z10,Z21,Z22]
    ·linarith only[h.q.hc,h.q.he.2,h.q.hi,un,ut,erz,z0x0,z0x1,Z10,Z21,Z22]
    ·linarith only[h.q.hc,h.q.he.2,h.q.hi,un,ut,erz,z0x0,z0x1,Z10,Z21,Z22]
    ·linarith only[h.q.hc,h.q.he.2,h.q.hi,un,ut,erz,z0x0,z0x1,Z10,Z21,Z22]
   ·linarith only[h.q.hc,h.q.hi,h.pay.pole.1,un,ez,ezr,kz,z0x0,z0x1,Z10]
  ·rcases h.noGPay with Z10|⟨Z10,Z11⟩|Z10
   ·linarith only[h.q.he.1,h.q.hv.1,h.q.hv.2,h.b0,h.so,az,hz.hw,z0x0,Z10]
   ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hi,h.q.hr,un,ezr,erz,z0x0,Z10]
   ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hi,h.pay.pole.1,un,ur,ezr,erz,z0x0]
  ·rcases h.noGPay with Z10|⟨Z10,Z11⟩|Z10
   ·linarith only[h.q.he.1,h.q.hv.1,h.q.hv.2,h.b0,h.so,az,hz.hw,z0x0,Z10]
   ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hi,h.q.hr,un,ezr,erz,z0x0,Z10]
   ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hi,h.pay.pole.1,un,ur,ezr,erz,z0x0]
  ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hi,h.q.hr,h.pay.pole.1,un,ezr,erz,z0x0]
  ·rcases h.ucJ with ⟨Z10,Z11⟩|⟨Z10,Z11⟩|⟨Z10,Z11,Z12,Z13⟩|⟨Z10,Z11,Z12,Z13⟩|⟨Z10,Z11,Z12,Z13⟩|⟨Z10,Z11,Z12,Z13⟩|⟨Z10,Z11,Z12,Z13⟩
   ·linarith only[h.q.hc,h.q.hL,h.q.hi,uv,uk,ez,kz,kwz,z0x0,Z10]
   ·linarith only[h.q.hc,h.q.hL,h.q.hi,h.b0,h.so,un,ut,ez,kz,kwz,z0x0]
   ·linarith only[h.q.hc,h.q.hL,h.q.hi,h.b0,h.so,un,ut,uv,ez,z0x0,Z11,Z12]
   ·linarith only[h.q.hc,h.q.hL,h.q.hi,h.b0,h.so,un,ut,uv,ez,z0x0,Z11,Z12]
   ·linarith only[h.q.hc,h.q.hL,h.q.hi,h.b0,h.so,un,ut,uv,ez,z0x0,Z11,Z12]
   ·linarith only[h.q.hc,h.q.hL,h.q.hi,h.b0,h.so,un,ut,uv,ez,z0x0,Z11,Z12]
   ·linarith only[h.q.hc,h.q.hL,h.q.hi,h.b0,h.so,un,ut,uv,ez,z0x0,Z11,Z12]
 ·intro k r e w a H G c b v i p T u z L xT yT sp sn sB h lev hb0 hg ie hw hf hp cost
  norm_num[ubJ] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ef,gr,her,lf⟩:=h.outside hg hw hf
  obtain ⟨cost,more⟩:=cost
  rcases cost with ⟨z0x0,z0x1⟩|⟨z0x0,z0x1⟩|⟨z0x0,z0x1,z0x2⟩|⟨z0x0,z0x1,z0x2⟩|⟨z0x0,z0x1⟩
  ·linarith only[h.q.hL,h.q.he.2,h.q.hi,h.q.hv.2,h.b0,h.so,ut,uv,cm,gr,her,z0x0,sB]
  ·linarith only[h.q.hL,h.q.he.2,h.q.hi,h.q.hv.2,h.b0,h.so,ut,uv,cm,gr,her,z0x0,sB]
  ·linarith only[h.q.hL,h.q.he.2,h.q.hi,h.q.hv.2,h.b0,ut,uv,cm,hw,ef,gr,her,sB]
  ·linarith only[h.q.hL,h.q.he.2,h.q.hi,h.q.hv.2,ut,uv,cm,hw,gr,her,z0x0,sB]
  ·linarith only[h.q.hL,h.q.he.2,h.q.hi,h.q.hv.2,ut,uv,cm,hw,gr,her,z0x0,sB]
 ·intro k r e w a H G c b v i p T u z L xT yT sp sn sB h lev hg ie hk hs hv hL hX cost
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
    ·linarith only[h.q.hc,h.q.he.2,h.q.hi,h.b0,h.so,h.pay.pole.1,un,av,hg,ie,hk,hL,Z10,sB,Z20]
    ·linarith only[h.q.hc,h.q.he.2,h.q.hi,h.b0,h.so,ut,uv,hg,ie,hk,hL,Z10,sB,Z20]
   ·rcases nu with Z20|Z20
    ·linarith only[h.q.hc,h.q.he.2,h.q.hi,h.b0,h.so,h.pay.pole.1,un,av,hg,ie,hk,Z10,Z11,sB,Z20]
    ·linarith only[h.q.hc,h.q.he.2,h.q.hi,h.b0,h.so,ut,uv,hg,ie,hk,Z10,Z11,sB,Z20]
   ·rcases nu with Z20|Z20
    ·linarith only[h.q.hc,h.q.he.2,h.q.hi,h.b0,h.so,h.pay.pole.1,un,av,hg,ie,hk,Z10,Z11,sB,Z20]
    ·linarith only[h.q.hc,h.q.he.2,h.q.hi,h.b0,h.so,ut,uv,hg,ie,hk,Z10,Z11,sB,Z20]
   ·linarith only[h.q.hc,h.q.he.2,h.q.hi,h.b0,h.so,h.pay.pole.1,ut,ue,hk,rv,g0x0,Z10,sn]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,ubL,ubM] at y
   rcases nu with Z10|Z10
   ·linarith only[h.q.he.2,h.q.hi,h.q.hv.2,h.b0,h.so,h.pay.pole.1,un,av,cm,hk,lmu,g0x0,sn,sB,Z10]
   ·linarith only[h.q.he.2,h.q.hi,h.b0,h.so,h.pay.pole.1,ut,cm,ie,hk,rv,lmu,g0x0,sn,Z10]
 ·intro k r e w a H G c b v i p T u z L xT yT sp sn sB h lev hb0 high cost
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
   ·linarith only[h.q.hc,h.q.he.2,h.b0,h.so,h.pay.pole.1,un,av,hg,hw,high.eq,la,wax0,wax1,sB]
   ·linarith only[h.q.hc,h.q.hL,h.q.he.2,h.q.hi,h.q.hv.2,h.b0,h.so,h.pay.pole.1,un,av,hg,high.eq,wax0,sB]
   ·linarith only[h.q.hc,h.q.he.2,h.q.hi,h.q.hv.2,h.b0,h.so,h.pay.pole.1,un,av,hg,high.eq,wax0,wax1,sB]
   ·rcases ubS h.q.hp (by decide) (358) with Z20|Z20
    ·linarith only[h.q.hc,h.q.hL,h.q.he.2,h.b0,h.so,h.pay.pole.1,un,av,hg,high.eq,la,wax0,sB,Z20]
    ·linarith only[h.q.hc,h.q.hL,h.q.hi,h.q.hv.2,h.b0,h.so,h.pay.pole.1,uv,ie,g0x0,wax0,sB,Z20]
   ·rcases h.vCases with Z20|⟨Z20,Z21,Z22,Z23,Z24,Z25⟩
    ·rcases h.ubv high with ⟨Z30,Z31⟩|⟨Z30,Z31,Z32,Z33⟩|⟨Z30,Z31,Z32,Z33⟩|⟨Z30,Z31,Z32,Z33,Z34⟩|⟨Z30,Z31,Z32,Z33,Z34⟩
     ·linarith only[h.q.hc,h.q.he.2,h.q.hi,av,yn,ya,high.eq,lm,g0x0,wax0,wax1,sB,Z20,Z30]
     ·linarith only[h.q.hc,h.q.hi,ut,yn,ya,high.eq,lm,g0x0,wax0,wax1,sB,Z20,Z30,Z32]
     ·linarith only[h.q.hc,h.q.he.2,h.q.hi,ut,yn,ya,high.eq,lm,g0x0,wax0,wax1,sB,Z20,Z30]
     ·linarith only[h.q.hc,h.q.he.1,ut,ie,high.eq,lm,g0x0,wax0,wax1,sB,Z20,Z30,Z31]
     ·linarith only[h.q.hc,h.q.he.1,ut,ie,high.eq,lm,g0x0,wax0,wax1,sB,Z20,Z30,Z31]
    ·rcases h.ubv high with ⟨Z30,Z31⟩|⟨Z30,Z31,Z32,Z33⟩|⟨Z30,Z31,Z32,Z33⟩|⟨Z30,Z31,Z32,Z33,Z34⟩|⟨Z30,Z31,Z32,Z33,Z34⟩
     ·linarith only[Z24,Z30]
     ·linarith only[h.q.hc,h.q.he.2,h.q.hi,h.pay.pole.1,high.eq,high.w2,g0x0,wax0,wax1,sn,Z20,Z21,Z25]
     ·linarith only[h.q.he.2,h.q.hi,high.w2,Z20,Z21,Z32]
     ·linarith only[ie,high.w2,Z20,Z21,Z31]
     ·linarith only[ie,high.w2,Z20,Z21,Z31]
   ·rcases se g0x0 wax0 with ⟨Z20,Z21⟩|Z20
    ·simp only at Z21
     linarith only[h.q.hc,h.q.hL,h.q.he.2,h.q.hi,h.q.hv.2,h.pay.pole.1,ut,high.w2,high.w5,g0x0,wax0,sn]
    ·linarith only[h.q.hc,h.q.hL,h.q.he.2,h.q.hi,h.q.hv.2,h.pay.pole.1,ut,high.w2,high.w5,g0x0,Z20,sn]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,ubL,ubM] at y
   linarith only[h.q.hL,h.q.he.2,h.q.hi,h.q.hv.2,h.b0,h.so,h.pay.pole.1,un,av,high.eq,high.w2,g0x0,g0x1,sn]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,ubL,ubM] at y
   linarith only[h.q.hL,h.q.he.2,h.q.hi,h.q.hv.2,h.b0,h.so,h.pay.pole.1,un,av,cm,high.eq,high.w2,g0x0,sn]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,ubL,ubM] at y
   linarith only[h.q.hL,h.q.he.2,h.q.hi,h.q.hv.2,h.b0,h.so,h.pay.pole.1,ut,cm,high.eq,high.w2,la,g0x1,sn]
end ProximityPrize.SubmissionBinaryLower.ube.ubf
end
namespace ProximityPrize.SubmissionBinaryLower.uga.Frame
open Lean (RArray)
open FQ RationalRows ube.ubf
set_option maxRecDepth 25000
set_option maxHeartbeats 240000000
theorem LF5210 (z:Site74) {sel:FifthJet.Trial} (pay:∀ (d:Line53) (C E:ℤ),uiA sel 1024 d C E → 0≤d.total 1024 z.db (2*z.dt+z.du) z.back z.dt z.x14 ((z.x18-z.x19)/2) z.x10 (z.x17+z.x15-z.x19) (z.x15-2*z.x19) (z.x4+z.x5) z.x5 z.x6 (z.x8-z.x27) z.joint z.cr z.xr z.sr+C*z.mix+E*z.x23):F5210 z:=by
 have h:=pay ⟨4000000500,4000000500,-3999999980,998556935,1001443180,-1999999975,-379781391,0,368555049,-3999999990,0,2238492050,-987771115,0,248407654,0,0⟩ (0) (3855322384) ⟨by decide,by decide,by decide,gsp75 cast75xs849k0⟩
 change (1434491475406848+((-737110098)*z.cr+(6756676882*z.db+(289355838*z.dt+(4000000230*z.du+(7999999980*z.joint+((-998556935)*z.x10+((-759562782)*z.x14+(1997113590*z.x15+((-2002886360)*z.x17+(1367552506*z.x18+((-7364666046)*z.x19+((-7710644768)*z.x23+((-8000001000)*z.x4+((-8000001000)*z.x5+7999999960*z.x6)))))))))))))))≤0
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
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ez,ezr,erz,kz,kwz,az,ar⟩:=h.noG hz
  rcases cost with Z0|Z0|Z0
  ·rcases ubS h.q.hp (by decide) (9) with Z10|Z10
   ·rcases ubS h.q.hp (by decide) (0) with Z20|Z20
    ·rcases ubS (show (a-a%2)%2=0 by omega) (by decide) (0) with Z30|Z30
     ·linarith only[h.q.hc,h.q.hi,h.q.hv.1,h.q.hK,h.so,h.pay.pole.1,re,un,erz,hz.hw,Z30]
     ·linarith only[h.q.hc,h.q.hv.1,h.bi,h.so,h.pay.pole.1,h.limit,un,ya,erz,Z0,Z20,Z30]
    ·rcases ubS (show (a-a%2)%2=0 by omega) (by decide) (1) with Z30|Z30
     ·linarith only[h.q.hc,h.q.hi,h.q.hv.1,h.b0,h.so,h.pay.pole.1,un,ay,az,Z0,Z20,Z30]
     ·linarith only[h.q.hc,h.q.he.2,h.q.hi,h.q.hv.1,h.b0,h.so,h.pay.pole.1,h.limit,un,ya,Z0,Z20]
   ·linarith only[h.q.hc,h.q.he.2,h.q.hi,h.q.hv.1,h.b0,h.so,h.pay.pole.1,h.limit,un,ya,Z0,Z10]
  ·linarith only[h.q.hc,h.q.hi,h.q.hv.1,h.b0,h.so,h.pay.pole.1,h.limit,un,ya,erz,hz.hw,Z0]
  ·linarith only[h.q.hc,h.q.he.2,h.q.hi,h.b0,h.so,h.pay.pole.1,h.limit,un,uk,ya,kwz,Z0]
 ·intro k r e w a H G c b v i p T u h lev hb0 hg ie hw
  norm_num[ubJ] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  rcases ubV hb0 (by decide) (0) with Z0|Z0
  ·rcases ubV hb0 (by decide) (-1) with Z10|Z10
   ·linarith only[h.q.hc,h.q.he.1,h.q.hi,h.b0,h.so,h.pay.pole.1,h.limit,un,uk,ya,hg,ie,Z10]
   ·linarith only[h.q.hc,h.q.he.1,h.q.hi,h.q.hr,h.b0,h.so,h.pay.pole.1,h.limit,un,uk,ya,hg,hw]
  ·linarith only[h.q.hc,h.q.he.1,h.q.hi,h.b0,h.so,h.pay.pole.1,h.limit,un,ya,hg,ie,hw,Z0]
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
  ·rcases ubV hb0 (by decide) (1) with Z10|Z10
   ·linarith only[h.q.hv.1,h.b0,h.so,h.pay.pole.1,un,ya,cm,hg,ie,hw,high.eq,la,Z10]
   ·rcases ubS h.q.hp (by decide) (204) with Z20|Z20
    ·linarith only[h.q.hv.1,h.b0,h.so,h.pay.pole.1,un,ya,cm,hg,ie,high.eq,la,Z0,Z20]
    ·linarith only[h.q.he.1,h.q.hi,h.q.hv.1,h.b0,h.so,h.pay.pole.1,un,ya,cm,hg,high.eq,Z0,Z20]
  ·rcases h.bucket hg with Z10|⟨Z10,Z11⟩|⟨Z10,Z11⟩|⟨Z10,Z11⟩
   ·rcases ubS h.q.hp (by decide) (170) with Z20|Z20
    ·linarith only[h.q.hc,h.q.ha,h.bi,h.pay.pole.1,un,ya,ie,high.eq,high.w2,lm,Z0,Z10,Z20]
    ·linarith only[h.q.hc,h.q.he.1,h.q.hi,h.bi,h.pay.pole.1,un,ya,ie,high.eq,high.w5,lm,Z0,Z10]
   ·linarith only[h.q.he.1,h.q.hv.1,h.b0,h.so,h.pay.pole.1,un,ya,ie,high.eq,lm,la,Z10,Z11]
   ·linarith only[h.q.he.1,h.q.hv.1,h.b0,h.so,h.pay.pole.1,un,ya,cm,ie,high.eq,lm,la,Z10]
   ·linarith only[h.q.he.1,h.q.hv.1,h.b0,h.so,h.pay.pole.1,un,ya,cm,ie,high.eq,lm,la,Z11]
end ProximityPrize.SubmissionBinaryLower.ube.ubf
end
namespace ProximityPrize.SubmissionBinaryLower.uga.Frame
open Lean (RArray)
open FQ RationalRows ube.ubf
set_option maxRecDepth 25000
set_option maxHeartbeats 240000000
theorem LF5169 (z:Site74) (pay:∀ (d:Line53),ub6 .even 512 d → 0≤d.total 512 z.db (2*z.dt+z.du) z.back z.dt z.x14 ((z.x18-z.x19)/2) z.x10 (z.x17+z.x15-z.x19) (z.x15-2*z.x19) (z.x4+z.x5) z.x5 z.x6 (z.x8-z.x27) z.joint z.cr z.xr z.sr):F5169 z:=by
 have h:=pay ⟨754226989,623211120,-624904727,349716883,259329975,-233703958,-347854142,-28327753,86578557,568249246,0,56655514,55448,0,0,0,0⟩ ⟨by decide,by decide,by decide,⟨by decide,by decide,cast75xp632k0⟩⟩
 change (364693363359744+((-173157114)*z.cr+(2613235766*z.db+(1919206030*z.dt+(1161438210*z.du+((-1136498492)*z.joint+((-349716883)*z.x10+((-695708284)*z.x14+((-51252034)*z.x15+((-518659950)*z.x17+(347798694*z.x18+((-763954576)*z.x19+((-56655506)*z.x27+((-1508453978)*z.x4+((-1246422240)*z.x5+(1249809454*z.x6+56655506*z.x8))))))))))))))))≤0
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
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ez,ezr,erz,kz,kwz,az,ar⟩:=h.noG hz
  rcases cost with Z0|Z0|Z0
  ·rcases h.ucJ with ⟨Z10,Z11⟩|⟨Z10,Z11⟩|⟨Z10,Z11,Z12,Z13⟩|⟨Z10,Z11,Z12,Z13⟩|⟨Z10,Z11,Z12,Z13⟩|⟨Z10,Z11,Z12,Z13⟩|⟨Z10,Z11,Z12,Z13⟩
   ·rcases h.uCases with Z20|⟨Z20,Z21,Z22,Z23,Z24⟩
    ·linarith only[h.q.hc,h.q.hi,h.q.hv.1,h.bi,h.so,re,yn,erz,Z0,Z10,Z20]
    ·linarith only[h.q.hc,h.q.he.2,h.q.hi,h.bi,uv,uk,ay,ezr,az,Z0,Z10,Z20]
   ·linarith only[h.q.hc,h.q.hi,h.q.hv.1,h.q.hs,h.bi,h.so,ut,yn,erz,Z0,Z10]
   ·linarith only[h.q.hc,h.q.hi,h.bi,h.so,ut,ay,erz,az,Z0,Z10,Z11,Z12]
   ·linarith only[h.q.hc,h.q.hi,h.bi,h.so,ut,ay,erz,az,Z0,Z10,Z11,Z12]
   ·linarith only[h.q.hc,h.q.hi,h.bi,h.so,ut,ay,erz,az,Z0,Z10,Z11,Z12]
   ·linarith only[h.q.hc,h.q.hi,h.bi,h.so,ut,ay,erz,az,Z0,Z10,Z11,Z12]
   ·linarith only[h.q.hc,h.q.hi,h.bi,h.so,ut,ay,erz,az,Z0,Z10,Z11,Z12]
  ·linarith only[h.q.hc,h.q.he.1,h.q.hi,h.bi,ut,ur,yn,ay,erz,az,hz.hw,Z0]
  ·linarith only[h.q.hc,h.q.he.2,h.q.hi,h.bi,h.so,ut,uk,yn,ez,kwz,Z0]
 ·intro k r e w a H G c b v i p T u h lev hb0 hg ie hw
  norm_num[ubJ] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  rcases ubV hb0 (by decide) (-1) with Z0|Z0
  ·linarith only[h.q.hc,h.q.he.1,h.q.hi,h.bi,h.so,h.pay.pole.1,un,uk,yn,hg,ie,Z0]
  ·linarith only[h.q.hc,h.q.he.1,h.q.hi,h.q.hr,h.bi,h.so,h.pay.pole.1,uk,yn,hg,ie,hw]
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
  ·rcases ubS h.q.hp (by decide) (51) with Z10|Z10
   ·linarith only[h.q.hv.1,h.q.ha,h.b0,ut,av,yn,cm,hg,ie,high.eq,la,Z0,Z10]
   ·linarith only[h.q.he.1,h.q.hi,h.bi,h.so,ut,av,ay,cm,hg,ie,high.eq,Z0,Z10]
  ·rcases h.cash67 with Z10|⟨Z10,Z11⟩
   ·linarith only[h.q.he.1,h.q.hi,h.bi,ut,yn,ay,cm,hg,ie,high.eq,lm,Z0,Z10]
   ·linarith only[h.q.he.1,h.q.hi,h.bi,av,yn,ay,cm,hg,ie,high.eq,lm,Z0,Z10]
end ProximityPrize.SubmissionBinaryLower.ube.ubf
end
namespace ProximityPrize.SubmissionBinaryLower.uga.Frame
open Lean (RArray)
open FQ RationalRows ube.ubf
set_option maxRecDepth 25000
set_option maxHeartbeats 240000000
theorem LF5264 (z:Site74) (pay:∀ (d:Line53),ub6 .even 128 d → 0≤d.total 128 z.db (2*z.dt+z.du) z.back z.dt z.x14 ((z.x18-z.x19)/2) z.x10 (z.x17+z.x15-z.x19) (z.x15-2*z.x19) (z.x4+z.x5) z.x5 z.x6 (z.x8-z.x27) z.joint z.cr z.xr z.sr):F5264 z:=by
 have h:=pay ⟨71590294,52524514,-75980580,25585438,18218463,-30080617,-25079967,3430788,38351296,102216285,0,-6861569,120,0,0,0,0⟩ ⟨by decide,by decide,by decide,⟨by decide,by decide,cast75xh40k0⟩⟩
 change (26298125647872+((-76702592)*z.cr+(188938612*z.db+(188938872*z.dt+(87607802*z.du+((-204432570)*z.joint+((-25585438)*z.x10+((-50159934)*z.x14+(23724308*z.x15+((-36436926)*z.x17+(25079847*z.x18+((-108965389)*z.x19+(6861576*z.x27+((-143180588)*z.x4+((-105049028)*z.x5+(151961160*z.x6+(-6861576)*z.x8))))))))))))))))≤0
 norm_num [Line53.total,Line53.offset] at h
 linear_combination (2:ℚ)/1*h
end ProximityPrize.SubmissionBinaryLower.uga.Frame
