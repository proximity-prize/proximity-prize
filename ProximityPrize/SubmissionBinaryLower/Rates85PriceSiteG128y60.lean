import ProximityPrize.SubmissionBinaryLower.FarkasCore
import ProximityPrize.SubmissionBinaryLower.Extra53
import ProximityPrize.SubmissionBinaryLower.AffineZero68
import ProximityPrize.SubmissionBinaryLower.Rates85EdgePrice70
import ProximityPrize.SubmissionBinaryLower.Rates85PayCore85
import ProximityPrize.SubmissionBinaryLower.Rates85TMoveShape69
set_option Elab.async false
set_option linter.all false
open ProximityPrize.SubmissionBinaryLower.uiD
private theorem jLb {a b:ℤ} (u:a<b→False):b≤a:=Int.not_lt.mp u
namespace ProximityPrize.SubmissionBinaryLower
private def Yw:FQ.R:=.lt (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.mul 10427575525 WN) (.mul 10087392561 QI)) (.mul (-9405006453) QJ)) (.mul 3485367945 QH)) (.mul 4345259858 WD)) (.mul (-4117635542) QF)) (.mul (-2119341383) WO)) (.mul 144008652 QQ)) (.mul 51463855 Q8)) Wrs) (.mul 219669277 QS)) (.mul 10624086 QP)) (.mul 157606003 QK)) Qn
private def Ya:FQ.R:=.eq QT QaG
private def Yh:FQ.R:=.lt (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.mul 10427575525 WN) (.mul 10087392561 QI)) (.mul (-9405006453) QJ)) (.mul 3485367945 QH)) (.mul 4345259858 WD)) (.mul (-4117635542) QF)) (.mul (-2119341383) WO)) (.mul 144008652 QQ)) (.mul 1322255451 QF)) (.mul 51463855 Q8)) (.mul (-2329001262) Q0)) Wrs) (.mul 219669277 QS)) (.mul 10624086 QP)) (.mul 157606003 QK)) Qn
private def Yc:FQ.R:=.lt (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.mul 10427575525 WN) (.mul 10087392561 QI)) (.mul (-9405006453) QJ)) (.mul 3485367945 QH)) (.mul 4345259858 WD)) (.mul (-4117635542) QF)) (.mul (-2119341383) WO)) (.mul 144008652 QQ)) (.mul 1322255451 QF)) (.mul 51463855 Q8)) (.mul (-2329001262) Wk)) Wrs) (.mul 219669277 QS)) (.mul 10624086 QP)) (.mul 157606003 QK)) Qn
private def YO:FQ.R:=.lt (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.mul 10427575525 WN) (.mul 10087392561 QI)) (.mul (-9405006453) QJ)) (.mul 3485367945 QH)) (.mul 4345259858 WD)) (.mul (-4117635542) QF)) (.mul (-2119341383) WO)) (.mul 144008652 QQ)) (.mul 1322255451 QF)) (.mul 51463855 Q8)) (.mul (-2329001262) WI)) Wrs) (.mul 219669277 QS)) (.mul 10624086 QP)) (.mul 157606003 QK)) Qn
private def YP:FQ.R:=.le Q9 (.k 115)
private def YQ:FQ.R:=.le Xgq Q9
private def Yf:FQ.R:=.le (.mul 2 (.add (.k 56) Q1)) Qaq
private def Yu:FQ.R:=.le Qaq ZUS
private abbrev Jv:List FQ.C:=[⟨[Vi,Zh],[1,1]⟩]
private theorem Jp:FQ.allOk 1 Jv=true:=by decide +kernel
private abbrev Jw:List FQ.C:=[⟨[Qtw,Zh,QGC],[1,2,1]⟩]
private theorem Jq:FQ.allOk 2 Jw=true:=by decide +kernel
private abbrev JI:List FQ.C:=[⟨[XfW,Xdi,Xe4],[1,(-3),1]⟩]
private theorem Js:FQ.allOk 5 JI=true:=by decide +kernel
private abbrev JK:List FQ.C:=[⟨[WjU,Qc3,QGF,WeQ,X95,Vd,QnH,.le Qhe Zx7],[(-9),10,12,(-6),1,(-6),2,10]⟩]
private theorem Jr:FQ.allOk 7 JK=true:=by decide +kernel
private abbrev JL:List FQ.C:=[⟨[ZQE,Qk,Qj,Qc,We,WfM,WeU,XE8,Xdm,Zh,Vce],[(-9),4,8,4,8,12,(-6),2,1,8,10]⟩]
private theorem Jo:FQ.allOk 10 JL=true:=by decide +kernel
private abbrev JM:List FQ.C:=[⟨[Yw,Ya,Qa,Qh,Qf,Qg,Qt,WK,Qc,Qe,Wq,Wg,WY,WQ,QUn,Qaw],[6,(-2235477039),13540588548,24705813252,2041097784,XZ9,6655581350,6699929500,XC0,12720,XRv,63744516,20805033116,15396608634,3680981733,XDL]⟩]
private theorem JQ:FQ.allOk 15 JM=true:=by decide +kernel
private abbrev JN:List FQ.C:=[⟨[Yw,Qa,XQ,Qf,Qg,Wm,QgC,Qc,Qe,Qu,WY,WQ,Qd,Ql,Qv,Qdb],[24,51914261642,2248092550,8164391136,1235132520,53422043400,1607445517,3456207648,50880,45401209608,51130085556,7197592652,5272062648,254978064,3782544072,1607445517]⟩,⟨[Yh,Ya,Qa,Qb,Z1,Qh,Qf,Qg,Qi,Qt,Qc,Qe,Wq,Wg,Qag,Q2o,Qgd],[1,(-446784897),2256764758,112113617,4920501287,2795380091,228069347,51463855,6266810590,8492729065,144008652,2120,219669277,10624086,2578974382,157606003,2453987822]⟩,⟨[Yh,Ya,Qk,Qj,Qh,Qf,Qs,VR,Qe,Wq,Qd0,QeK,Ql,WPa,Qal,Z2,YQ],[12,63678358115,ZoX,VkN,22997631656,ZKa,WIC,QN9,25440,Qwl,ZAl,Qwj,Qwh,10546929436,XYm,WS3,Xz2]⟩,⟨[Yh,Ya,Qk,Qj,Qh,Qf,VR,Qe,Wq,Qd0,QeK,Ql,WPa,Qal,QD,QtG,YQ],[12,63678358115,ZoX,VkN,22997631656,ZKa,QN9,25440,Qwl,ZAl,Qwj,Qwh,10546929436,XYm,W7L,QI8,Xz2]⟩,⟨[Yh,Ya,Qa,Qk,Qh,Qf,Qg,Qi,Qt,VR,Qe,Wq,Wg,XY,QiM,QeK,QCq],[2,(-2582043076),9645732394,Z49,4837445361,Z4Y,Zia,Xxn,4868541126,Xut,4240,Zaa,ZlZ,ZsG,7937204895,Zn2,3567219675]⟩,⟨[Yh,Ya,Qa,Qk,Qh,Qf,Qg,Qi,Qt,VR,Qe,Wg,XY,QiM,Qdh,Q2z,Qd],[2,(-399797973),9645732394,Z49,1270225686,Z4Y,Zia,Xxn,4868541126,Xut,4240,ZlZ,ZsG,4369985220,3567219675,Zn2,Zaa]⟩,⟨[Yh,Ya,Qa,Qk,Qh,Qf,Qg,Qt,Wm,VR,Qe,Wq,Wg,QiM,Qdh,QGu,ZvD],[12,(-1156964289),54348100852,Vhi,10634613400,22418837312,QI8,23184728188,3526293512,QN9,25440,Qwl,Qwh,XYm,19383654180,4920501287,Qwj]⟩,⟨[Yh,Ya,Qa,Qk,Qh,Qf,Qg,Qi,Qt,VR,Qe,Wq,Wg,XY,QiM,Qdh,Qay],[2,(-1536519449),9645732394,Z49,1270225686,Z4Y,Zia,Xxn,4868541126,Xut,4240,Zaa,ZlZ,ZsG,4369985220,3567219675,Zn2]⟩,⟨[Yh,Ya,Qa,Qk,Qp,Qf,Qg,Qt,VR,Qe,Wq,Wg,XY,QiM,Qdh,QwK,QeK],[4,(-1205211017),25205775884,4339778348,5914311096,383203504,Z25,Ztx,Zrk,8480,Xcu,Z7X,5317306700,8739970440,5864213664,635112843,XaA]⟩,⟨[Yh,Ya,Qa,Qk,Qf,VR,Qe,Wq,Wg,Qq,Qal,ZN,Qlq,Qr,X7,QD,Qpe],[12,44446601211,73459692284,Vhi,22418837312,QN9,25440,Qwl,Qwh,15585297920,XYm,Qwj,ZsG,7599430268,QI8,XYA,49129859012]⟩,⟨[Yh,Ya,Qa,Qk,Qf,Qs,VR,Qe,Wq,Wg,Qq,Qal,ZN,Qlq,Qr,Z2,Qpe],[12,44446601211,73459692284,Vhi,22418837312,WIC,QN9,25440,Qwl,Qwh,15585297920,XYm,Qwj,ZsG,7599430268,WS3,49129859012]⟩,⟨[Yh,Ya,Qa,Qb,Qs,VR,Qe,Wg,QcI,Qal,Qay,QbW,Qd,Z2,Zt,Qr,QfQ],[60,134183339454,380695553212,XrC,66777554250,ZPn,127200,WDt,XA2,400125604344,WEx,(-52280519175),Wzv,63689722950,55867279616,620167666796,200811620436]⟩,⟨[Yh,Ya,Qb,Qs,VR,Qe,Wg,QA,QcI,Qal,Qay,QbW,Qd,Qbm,QY,QD,Qxq],[12,61785166,Q1E,QI8,QN9,25440,Qwh,33468603406,6757581706,WC3,Qwj,(Zhm),Qwl,26896099398,(-47910435586),W7L,60658900514]⟩,⟨[Yh,Ya,Qa,Qb,Qs,Qe,Wq,Wg,QA,QcI,QnB,Qa6,Qbj,Z2,Zt,Qha,Zv],[12,48159599,95820871172,Q1E,WIC,25440,Qwl,Qwh,33468603406,6757581706,WC3,(WR3),Qwj,WS3,21014336188,WyZ,83072406244]⟩]
private theorem Jk:FQ.allOk 16 JN=true:=by decide +kernel
private abbrev JO:List FQ.C:=[⟨[Yw,Ya,Qa,Qb,Qj,Qo,Qg,Xq,XO,Qc,Qe,Wq,Wg,Qu,Qd0,Qay,QcJ],[4,(-2101),9027059032,1360731856,7217648812,5948295144,Z25,Z8j,2225918475,Zrk,8480,Xcu,Z7X,22418837312,(-3485367945),XaA,2225918475]⟩,⟨[Yw,Ya,Qa,Qb,Qo,Qg,Xq,XO,Qc,Qe,Wq,Wg,Qu,Qck,QPF,Qa8,QpL,QcJ],[4,(-963673998),7222646829,1360731856,2339470738,Z25,Z8j,2225918475,Zrk,8480,Xcu,Z7X,18810012906,1804412203,1804412203,(-3485367945),XaA,2225918475]⟩,⟨[Yw,Ya,Qa,Qb,Qf,Qg,Xq,XO,QbJ,Qc,Qe,Wq,Wg,Qu,Qck,QGu,QeK,QcJ],[8,(-345485683),13175939990,381992974,2339470738,411710840,Ztx,5621572319,2439089037,1152069216,16960,1757354216,84992688,32941084336,2439089037,5801000521,1260848024,8060661356]⟩,⟨[Yc,Ya,Qa,Qk,Qj,QR,Qh,Qf,Qs,QV,WK,Qc,Qe,Wq,Wg,Qev,Q2o,Qhz],[1,(-446784897),2368878375,2341874205,2026710597,1750499448,2795380091,2682057169,51463855,703488374,12525643,144008652,2120,219669277,10624086,2578974382,157606003,2453987822]⟩,⟨[Yc,Ya,Qk,Qj,QR,Qh,Qf,Qs,QV,Qc,Qe,Wq,Qev,Qd0,QeK,Ql,Qhz,.le Qaq (.mul 2 WfX)],[12,(-52070430613),ZoX,62473094024,49382431304,XCw,ZKa,QI8,ZPd,QN9,25440,Qwl,XDc,ZAl,Qwj,Qwh,Xz2,Z8P]⟩,⟨[Yc,Ya,Qa,Qk,Qj,QR,Qf,Qs,QV,Qc,Qe,Wq,Qev,Qd0,QeK,Ql,Qhz,Zv],[60,(-51095961),141982394784,140813067732,123055610408,VeX,VgR,WWa,X3e,ZPn,127200,Wzv,XTm,XY7,WEx,WDt,147389577036,167722805460]⟩,⟨[Yc,Ya,Qa,Qb,QR,Qg,QV,Qc,Qe,Wq,Qd0,QeK,Ql,Qhz,WPa,Qr,Z4,YP],[4,4958397307,40349570244,1360731856,1690111224,Z25,2967891300,Zrk,8480,Xcu,(-3485367945),XaA,Z7X,4658002524,26664508688,34652134512,15482988324,27076839836]⟩,⟨[Yc,Ya,Qa,Qb,QR,QV,Qc,Qe,Wq,Qd0,QeK,Ql,Qhz,WPa,Qr,Z4,QtG,YP],[12,14875191921,121048710732,Q1E,5482044512,ZPd,QN9,25440,Qwl,(Zhm),Qwj,Qwh,13974007572,79993526064,104368114376,46448964972,QI8,81230519508]⟩,⟨[Yc,Ya,Qk,Qj,Qh,Qf,Qc,Qe,Wq,Qev,Qd0,QeK,Ql,Qhz,QD,QtG,Qy0,ZSC],[12,(-52070430613),ZoX,VkN,XCw,ZKa,QN9,25440,Qwl,XDc,ZAl,Qwj,Qwh,Xz2,W7L,QI8,Xz2,Z8P]⟩,⟨[Yc,Ya,Qa,Qk,Qh,Qf,QV,QgT,Qe,Wq,Qd0,QeK,Ql,Qhz,Qd5,QtG,Qy0,Wqc],[6,16915036835,23427410259,11004916513,1390329245,13046014297,4245981530,XC0,12720,XRv,1294955231,XDL,63744516,5509786923,2090381814,XZ9,1263805393,15381951301]⟩,⟨[Yc,Ya,Qa,Qk,Qj,Qh,Qf,Qs,QV,Qc,Qe,Wq,Qev,Qd0,QeK,Ql,Qhz,QhP],[60,(-51095961),141982394784,140813067732,123055610408,167722805460,VgR,WWa,X3e,ZPn,127200,Wzv,XTm,XY7,WEx,WDt,147389577036,VeX]⟩,⟨[Yc,Ya,Qa,Qk,QR,Qg,Qt,Qe,Wq,XY,QoA,QeK,Ql,Qhz,WPa,Qr,Ql8,Qem],[2,1298227750,6913679270,Z49,Z4Y,Zia,Z8j,4240,Zaa,3485367945,367706410,Zn2,ZlZ,Z4Y,2105392237,Xxn,(-1461827438),(-288017304)]⟩,⟨[Yc,Ya,Qa,Qk,QR,Qg,Qt,Qe,Wq,XY,QoA,QeK,Ql,Qhz,WPa,Qr,QA5,Qi1],[2,124417616,6913679270,Z49,Z4Y,Zia,Z8j,4240,Zaa,3485367945,367706410,Zn2,ZlZ,Z4Y,2105392237,Xxn,(-1365821670),96005768]⟩,⟨[Yc,Ya,Qa,Qk,QR,Qf,Qg,Qt,Qe,Wq,XY,QoA,QeK,Ql,Qhz,WPa,Qr,Qow],[2,3069813410,8087489404,Z49,1558242990,1173810134,Zia,Z8j,4240,Zaa,2311557811,1541516544,Zn2,ZlZ,1558242990,3279202371,Xxn,Xut]⟩,⟨[Yc,Ya,Qa,Qk,Qh,Qf,Qs,QV,Qc,Qe,Wq,Qev,Qd0,QeK,Ql,Qhz,X4,QcA],[60,(-51095961),234274102590,110049165130,167722805460,130460142970,WWa,X3e,ZPn,127200,Wzv,XTm,XY7,WEx,WDt,147389577036,(-104929761736),30763902602]⟩,⟨[Yh,Ya,Qa,Qk,Qh,Qf,Qg,Qt,Wm,Qc,Qe,Qag,QU,Qum,Qpl,QJK,Wkc,QbU],[6,(-15436741947),4372267676,8415006051,15009133790,WyZ,XZ9,11592364094,1763146756,XC0,12720,31629557928,ZsG,XRv,63744516,10019131197,XDL,11400891375]⟩,⟨[Yh,Ya,Qa,Qk,Qh,Qf,Qg,Qt,Wm,Qc,Qe,Qag,QU,Qpl,WfF,Qv0,Wa5,QbU],[6,(-13355078538),4372267676,8415006051,15009133790,WyZ,XZ9,11592364094,1763146756,XC0,12720,31629557928,ZsG,63744516,11337146859,XRv,XDL,11400891375]⟩,⟨[Yh,Ya,Qa,Qk,Qh,Qf,Qg,Qt,Wm,VR,Qe,QU,Ww,Qum,Qpl,QUv,Qvg,QbU],[6,(-513981345),9787869316,8415006051,4177930510,WyZ,XZ9,761160814,12594350036,XC0,12720,ZsG,5415601640,XRv,63744516,1895728737,XDL,3277488915]⟩,⟨[Yh,Ya,Qa,Qk,Qh,Qf,Qg,Qt,Wm,Qc,Qe,QU,Ww,Xr,Qum,QCq,XEZ,QbU],[6,(-1072706352),9202912782,8415006051,5347843578,WyZ,XZ9,1931073882,11424436968,XC0,12720,ZsG,4830645106,63744516,XRv,2645687292,XDL,4154923716]⟩,⟨[Yc,Ya,Qa,Qk,Qh,Qs,Qt,WK,Wm,Qc,Qe,Qev,Zb,ZB,QeK,Waw,Qd,Xr],[28,(-2436021176),12263962252,111376024936,15944925248,1440987940,21537884828,36030713256,1875143336,4032242256,59360,55689112592,(-60450573964),60450573964,4412968084,14835389681,6150739756,297474408]⟩,⟨[Yc,Ya,Qk,Qj,Qh,Qf,Qs,QV,Qc,Qe,Wq,Qev,Zb,XS,ZB,QeK,Wax,Ql],[84,(-7482060955),366271541084,231562067448,80499734604,86222523980,4322963820,59443741420,12096726768,178080,18452219268,231875762912,(-213755934460),37052633048,154312193040,13238904252,47074631665,892423224]⟩,⟨[Yc,Ya,Qa,Qk,Qh,XQ,We,Qs,QV,Qc,Qe,Wg,Qev,Zb,ZB,Q2z,Qa8,Qd],[72,(-3265839266),8065304788,313486229812,32277664942,11126887762,149250360552,3705397560,1201658176,10368622944,152640,764934192,172694628708,(-170191359786),168989701610,11347632216,32885115557,15816187944]⟩,⟨[Yc,Ya,Qk,Qj,QR,Qh,Qf,Qs,QV,Qc,Qe,Wq,Wg,Qev,Zb,ZN,Qlq,.le Qaq (.mul 2 (.k 56))],[12,(Veo),ZoX,62473094024,49382431304,XCw,ZKa,QI8,ZPd,QN9,25440,Qwl,Qwh,XDc,(Ves),Qwj,ZAl,Z8P]⟩,⟨[Yc,Ya,Qk,Qj,QR,Qf,QV,Qc,Qe,Wq,Wg,Qev,Zb,ZN,Qlq,X7,Zv,Wxw],[12,(Veo),ZoX,62884804864,48970720464,ZKa,Ztx,QN9,25440,Qwl,Qwh,XDc,(Ves),Qwj,ZAl,QI8,XCw,Z8P]⟩,⟨[Yc,Ya,Qa,Qk,Qf,QV,QgT,Qe,Wq,Wg,Zb,Qd5,ZN,Qlq,Qr,X7,Z4,Qpe],[12,31091090361,48970720464,21304533044,25386728612,Ztx,QN9,25440,Qwl,Qwh,(-8903673900),8412563520,Qwj,2237260471,2409489088,QI8,745841420,34290402512]⟩,⟨[Yc,Ya,Qf,QgT,Qe,Wq,Wg,Zb,Qd5,ZN,Qlq,Yf,Qr,QD,Z4,XM,QtG,QwM],[4,42320496353,1360731856,Zrk,8480,Xcu,Z7X,Vhi,45413253928,XaA,(-2805002017),46937689244,32177098388,ZPd,35756168880,ZoX,Z25,Vhi]⟩,⟨[Yc,Ya,Qk,Qj,Qh,Qf,Qc,Qe,Wq,Wg,Qev,Zb,ZN,Qlq,QD,QtG,Qy0,Wxw],[12,(Veo),ZoX,VkN,XCw,ZKa,QN9,25440,Qwl,Qwh,XDc,(Ves),Qwj,ZAl,W7L,QI8,Xz2,Z8P]⟩,⟨[Yc,Ya,Qk,XQ,Qf,QV,QgT,Qe,Wq,Wg,Zb,ZB,ZN,Qlq,QD,XM,QtG,Qpe],[108,223035009489,259600756124,1140540172,181296128652,60467407148,15552934416,228960,23724281916,1147401288,(-117989600940),57522193792,17021448324,26444766879,47880781176,345357754544,5558096340,244378856036]⟩,⟨[Yc,Ya,Qa,Qk,Qj,Qh,Qf,Qs,QV,Qc,Qe,Wq,Wg,Qev,Zb,ZN,Qlq,QhP],[60,1148640501,141982394784,140813067732,123055610408,167722805460,VgR,WWa,X3e,ZPn,127200,Wzv,WDt,XTm,(-147389577036),WEx,XY7,VeX]⟩,⟨[Yc,Ya,Qk,Qj,QR,Qf,Qs,QV,Qc,Qe,Wq,Wg,Qev,Zb,ZN,Qlq,Zv,Wxw],[12,(Veo),ZoX,62473094024,49382431304,ZKa,QI8,ZPd,QN9,25440,Qwl,Qwh,XDc,(Ves),Qwj,ZAl,XCw,Z8P]⟩,⟨[Yc,Ya,Qa,Qk,Qf,Qs,QV,QgT,Qe,Wq,Wg,Zb,Qd5,ZN,Qlq,Qr,Z4,Qpe],[36,95125969863,148147293912,63501888292,75748474996,1852698780,W7L,5184311472,76320,X8v,X2b,(-25475889180),27707955600,X5R,6505925993,10110443144,4296078460,VeX]⟩,⟨[Yc,Ya,Qf,Qs,QV,QgT,Qe,Wq,Wg,Zb,Qd5,ZN,Qlq,Yf,Qr,Z4,XM,QwM],[12,126961489059,Q1E,QI8,ZPd,QN9,25440,Qwl,Qwh,55009925232,136239761784,Qwj,(-8415006051),140813067732,88039332104,107268506640,112884319596,63501888292]⟩]
private theorem Ji:FQ.allOk 17 JO=true:=by decide +kernel
private abbrev Jx:List FQ.C:=[⟨[Yc,Ya,Qk,Qj,Qh,Qf,Qs,Qc,Qe,Wq,Wg,Qev,Zb,ZN,Qlq,Z2,Qy0,Wxw],[12,(Veo),ZoX,VkN,XCw,ZKa,WIC,QN9,25440,Qwl,Qwh,XDc,(Ves),Qwj,ZAl,WS3,Xz2,Z8P]⟩,⟨[Yc,Ya,Qk,XQ,Qf,We,Qs,QV,QgT,Qe,Wq,Wg,Zb,ZB,ZN,Qlq,XM,Qpe],[108,223035009489,259600756124,1140540172,181296128652,47880781176,5558096340,60467407148,15552934416,228960,23724281916,1147401288,(-117989600940),57522193792,17021448324,26444766879,345357754544,244378856036]⟩,⟨[Yc,Ya,Qa,Qk,Qf,We,Qs,QV,QgT,Qe,Wq,Wg,Zb,ZB,ZN,Qlq,Yf,QNl],[8,16806246857,25856630378,19884440182,13492706206,6144621590,411710840,3613101510,1152069216,16960,1757354216,84992688,(-8739970440),4556598844,1260848024,2053916635,18946982056,570270086]⟩,⟨[Yc,Ya,Qa,Qk,XQ,Qf,Qs,QV,QgT,Qe,Wq,Wg,Zb,ZB,ZN,Qlq,Yf,QeS],[42,89728385847,140512561364,87212292044,2216905666,81144223626,2161481910,29721870710,6048363384,89040,9226109634,446211612,(-45884844810),10177876453,6619452126,11281592283,101242989722,5985097647]⟩,⟨[Yc,Ya,Qa,Qk,Qf,Qs,Qt,QV,QgT,Qe,Wq,Wg,Zb,Qd5,ZN,Qlq,Qxq,Qpe],[4,13097162993,18145884292,6494074080,7854805936,Z25,5055221572,1145580496,Zrk,8480,Xcu,Z7X,(-1145580496),6448809448,XaA,442035023,3285798480,14467318844]⟩,⟨[Yc,Ya,Qk,Qj,Qh,Qf,We,Qs,Qc,Qe,Qev,Zb,X6,ZB,Qbj,Qqa,Qd,Xr],[4,(-606783336),18672791426,3931137740,1235388956,742058494,ZPd,Z25,Zrk,8480,9374661712,(-8744535352),300399014,9645732394,XaA,1708527499,Xcu,Z7X]⟩,⟨[Yc,Ya,Qk,Qj,Qh,Qf,Qs,QV,Qc,Qe,Wq,Qev,Zb,ZB,Qcp,QhE,Ql,WfC],[36,(-13089263773),162266750900,88654419464,45086352844,26366043692,1852698780,W7L,5184311472,76320,X8v,115255026840,(-99549536136),74073646956,X5R,18851533819,X2b,18526316524]⟩,⟨[Yc,Ya,Qa,Qk,Qf,We,Qs,QV,QgT,Qe,Wq,Zb,X6,ZB,Qcp,QhE,Ql,QZD],[20,30809003695,62645630644,48855695326,32876360386,9373718072,1029277100,11028699076,2880173040,42400,4393385540,(-20709385928),570270086,11391497110,3152120060,4707089023,212481720,43945834624]⟩,⟨[Yc,Ya,Qa,Qk,Qj,Qh,Qf,QV,Qc,Qe,Wq,Qev,Zb,ZB,Qcp,QhE,Ql,XFM],[60,(-201403677),37052633048,245742829468,123055610408,62793043724,56294283836,X3e,ZPn,127200,Wzv,XTm,(-147389577036),VeX,WEx,XY7,WDt,WWa]⟩,⟨[Yc,Ya,Qk,Qj,Qh,Qf,We,QV,Qc,Qe,Wq,Qev,Zb,ZB,Qcp,QhE,Ql,.le ZVg WrX],[20,(-67134559),94265154172,28667659120,8580136892,6413883596,37052633048,1802394084,2880173040,42400,4393385540,51679692784,(-49129859012),Z8P,3152120060,9443834537,212481720,1029277100]⟩,⟨[Yc,Ya,Qa,Qk,Qh,Qs,QV,Qc,Qe,Wq,Qev,Zb,ZB,Qcp,QhE,Ql,QcA,QD],[60,(-201403677),69773451308,257529562256,28752535412,WWa,8419306988,ZPn,127200,Wzv,XTm,(-147389577036),138970270048,WEx,XY7,WDt,22253775524,102121524936]⟩,⟨[Yc,Ya,Qb,QR,Qh,QV,QgT,Qe,Wg,QA,QfH,X6,Qd5,Qay,QbW,Qd,X7,QpR],[60,(-328387722722),XrC,224442624480,488579291524,44518369500,ZPn,127200,WDt,129945504420,41267411052,VlF,(-62445457832),WEx,(-52280519175),Wzv,WWa,493044972828]⟩,⟨[Yc,Ya,Qa,Qb,QgT,Qe,Wg,Zb,QA,X6,Qd5,Qay,QbW,Qd,X7,Qr,QfQ,QD],[4,3358828002,17930732932,1360731856,Zrk,8480,Z7X,18522512832,3896324480,6174170944,21088312328,XaA,(-3485367945),Xcu,Z25,22034727892,5007349420,Ztx]⟩,⟨[Yc,Ya,Qa,Qb,Qt,QgT,Qe,Wg,Zb,QfH,X6,Qd5,Qay,QbW,Qd,X7,Qr,QhP],[12,61785166,33762801116,Q1E,XYA,QN9,25440,Qwh,517643636,13347773660,6849013772,WC3,Qwj,(Zhm),Qwl,QI8,86149055736,20029397680]⟩,⟨[Yc,Ya,Qb,QR,Qs,QV,QgT,Qe,Wg,QA,QfH,X6,Qd5,Qay,QbW,Qd,QdA,QpR],[444,(-1356429839310),151041236016,1676108722232,22849951620,314202633220,63939841488,941280,4717094184,598353023075,84385955789,174034405280,611542920876,69977065332,(-386875841895),97533158988,1468208139612,2038073835678]⟩,⟨[Yc,Ya,Qa,Qb,Qs,QgT,Qe,Wg,Zb,Qd5,Qay,QbW,Qd,Z2,Qf0,QdA,Qr,QfQ],[12,40287970278,116493017804,Q1E,WIC,QN9,25440,Qwh,33628255968,93476423256,Qwj,(Zhm),Qwl,WS3,31350409504,2277846464,110582230972,60339277668]⟩,⟨[Yc,Ya,Qa,Qb,QR,Qg,QV,QgT,Qe,Wg,Zb,Qd5,Qay,QbW,Qd,QdA,Qr,Z4],[12,61785166,13566013684,Q1E,31322511212,QI8,Ztx,QN9,25440,Qwh,XRJ,WC3,Qwj,(Zhm),Qwl,53741348524,50215055012,73938135956]⟩,⟨[Yc,Ya,Qa,Qb,Qs,QV,QgT,Qe,Wg,Zb,QA,Qd5,Qay,QbW,Qd,QdA,X4,Qxq],[36,185355498,91324806904,12246586704,1852698780,W7L,5184311472,76320,X2b,40545490236,50626765852,159750714432,X5R,(-31368311505),X8v,110597279720,(-44575900304),120560876164]⟩,⟨[Yc,Ya,Qa,Qb,QR,Qh,Qg,QV,Qc,Qe,Wg,QA,QfH,X6,Qay,QbW,Qd,QpR],[20,(-91527594670),13451234678,6803659280,61362973482,140441039378,1029277100,14839456500,2880173040,42400,212481720,43315168140,13755803684,25400809994,3152120060,(-17426839725),4393385540,137445854920]⟩,⟨[Yc,Ya,Qa,Qb,Qh,Qs,QgT,Qe,Wg,Zb,QA,Qd5,Qay,QbW,Qd,QY,X4,QD],[12,61785166,67307362208,Q1E,33544561092,QI8,QN9,25440,Qwh,XRJ,53741348524,WC3,Qwj,(Zhm),Qwl,(-102105316660),XRJ,W7L]⟩,⟨[Yc,Ya,Qa,Qb,Qs,QgT,Qe,Wg,Zb,QA,X6,Qd5,Qay,QbW,Qd,Z2,QeS,Qr],[12,61785166,33762801116,Q1E,WIC,QN9,25440,Qwh,60574887916,16696322860,23529862252,WC3,Qwj,(Zhm),Qwl,WS3,10014698840,46074785996]⟩,⟨[Yc,Ya,Qa,Qb,QR,Qh,QV,QgT,Qe,Wq,Wg,Zb,X6,Qd5,QpL,Qkf,X7,Qr],[12,(-193199201),40436687946,Q1E,Z8j,6673886830,Ztx,QN9,25440,Qwl,Qwh,XA2,26870674262,WC3,Qwj,(Zhm),QI8,103956403536]⟩,⟨[Yc,Ya,Qa,Qb,QR,Qg,Qt,QV,QgT,Qe,Wq,Wg,QA,QfH,Qd5,QpL,Qkf,QdA],[12,(-193199201),43777499956,Q1E,1174068156,QI8,189129648,8840630684,QN9,25440,Qwl,Qwh,23453904566,6757581706,WC3,Qwj,(Zhm),10014698840]⟩,⟨[Yc,Ya,Qa,Qb,Qh,Qs,QgT,Qe,Wq,Wg,Zb,QA,QfH,X6,Qd5,QpL,Qkf,Z2],[12,(-193199201),53792198796,Q1E,20029397680,WIC,QN9,25440,Qwl,Qwh,31521504282,28215019359,1503997659,10507168094,WC3,Qwj,(Zhm),WS3]⟩,⟨[Yc,Ya,Qa,Qb,Qs,QV,QgT,Qe,Wq,Wg,QA,QfH,X6,Qd5,QpL,Qkf,Z2,Qbm],[324,(-5216378427),1050324006130,110219280336,173685878901,124608609366,46658803248,686880,71172845748,3442203864,695971276352,223990909184,41536203122,1437756429888,51064344972,(-282314803545),157011589881,138728375998]⟩,⟨[Yc,Ya,Qa,Qb,QR,Qh,Qg,Qt,QgT,Qe,Wq,Wg,QA,QfH,X6,Qd5,QeK,Qza],[60,(-15421074460),233166975564,XrC,35794018416,64352969984,WWa,133555108500,ZPn,127200,Wzv,WDt,107686319670,45719248002,11931339472,266251190720,WEx,Xzf]⟩,⟨[Yc,Ya,Qa,Qk,Qh,We,Qs,Qt,Qe,Wq,Wg,Zb,X6,ZB,Ql8,Qem,Qbj,QJB],[12,(-1298817481),4452350964,49339847832,2222049880,19459898544,QI8,6015990636,25440,Qwl,Qwh,(-12876553164),4611489512,XYA,(-17979153056),(WR3),Qwj,2899407015]⟩,⟨[Yc,Ya,Qa,Qk,Qh,We,Qs,Qt,Qe,Wg,Zb,X6,ZB,Ql8,Qem,Qbj,QEI,Qd],[12,(-1035441790),4452350964,49339847832,2222049880,19459898544,QI8,6015990636,25440,Qwh,(-12876553164),4611489512,XYA,(-17979153056),(WR3),Qwj,2899407015,Qwl]⟩,⟨[Yc,Ya,Qb,QR,Qh,QV,Qe,Wq,Wg,QA,QfH,X6,Ql8,Qem,Qbj,X7,Qha,Yu],[60,(-657152499109),XrC,224442624480,488579291524,44518369500,127200,Wzv,WDt,129945504420,41267411052,VlF,(-62445457832),(-8640519120),WEx,WWa,Xzf,493044972828]⟩,⟨[Yc,Ya,Qb,QR,QV,Qe,Wq,Wg,QA,QfH,X6,Ql8,Qem,Qbj,X7,Qha,Zv,QmR],[60,(-657152499109),XrC,224442624480,44518369500,127200,Wzv,WDt,129945504420,41267411052,VlF,(-62445457832),(-8640519120),WEx,WWa,Xzf,488579291524,493044972828]⟩,⟨[Yc,Ya,Qa,Qb,QV,Qe,Wq,Wg,Qq,Zb,X6,Ql8,Qem,Qbj,X7,Qha,Qr,QjA],[12,11919724799,45634366316,Q1E,Ztx,25440,Qwl,Qwh,745841420,XA2,25386728612,59186020744,(WR3),Qwj,QI8,WyZ,103210562116,Ztx]⟩,⟨[Yc,Ya,Qa,Qb,QV,Qe,Wq,Wg,QA,QfH,X6,Ql8,Qem,Qbj,X7,Qha,Qr,WfD],[36,144478797,101288403348,12246586704,60088193040,76320,X8v,X2b,258821818,40302142798,20029397680,159750714432,(-5184311472),X5R,51918455790,31368311505,277456751996,50065757010]⟩]
private theorem Jc:FQ.allOk 17 Jx=true:=by decide +kernel
private abbrev Jy:List FQ.C:=[⟨[Yc,Ya,Qa,Qb,QV,Qe,Wq,Wg,Zb,Ql8,Qem,Qbj,Qha,Qr,QUj,Z4,QtG,QwM],[12,215013553695,121048710732,Q1E,ZPd,25440,Qwl,Qwh,XA2,160732935192,(WR3),Qwj,WyZ,104368114376,VgR,127679484480,QI8,75748474996]⟩,⟨[Yc,Ya,Qa,Qb,Qh,Qe,Wq,Wg,Zb,X6,Ql8,Qem,Qbj,Qha,Qr,QD,QtG,Qy0],[12,48159599,40436687946,Q1E,6673886830,25440,Qwl,Qwh,XA2,26870674262,WC3,(WR3),Qwj,WyZ,112860077436,W7L,QI8,WIC]⟩,⟨[Yc,Ya,Qa,Qb,Qt,Qe,Wq,Wg,QA,QfH,X6,Ql8,Qem,Qbj,X7,Qha,Qr,QhP],[36,144478797,101288403348,12246586704,80133065100,76320,X8v,X2b,258821818,40302142798,20029397680,159750714432,(-5184311472),X5R,1852698780,31368311505,257411879936,60088193040]⟩,⟨[Yc,Ya,Qa,Qk,We,Qs,QV,Qe,Wq,Wg,Zb,X6,ZB,Ql8,Qem,Qbj,QdA,QJB],[30,(-5618256675),5169066691,129040530714,62877024195,1543915650,270899585,63600,6590078310,318722580,(-44115004348),7463883439,69623009817,(-52535764152),(-4320259560),4728180090,3387254737,8671245321]⟩,⟨[Yc,Ya,Qa,Qk,Qf,Qs,QV,Qe,Wg,Zb,X6,ZB,Ql8,Qem,Qbj,QdA,QEI,Qd],[300,(-10220086962),244513541108,1013746400682,125754048390,15439156500,212299076500,636000,3187225800,(-307012391864),91406040842,495023620746,(-324151164096),(-43202595600),47281800900,126092182856,48986238693,65900783100]⟩,⟨[Yc,Ya,Qb,QR,Qs,QV,Qe,Wq,Wg,QA,QfH,X6,Ql8,Qem,Qbj,Qha,Zv,QmR],[60,(-657975920789),XrC,226501178680,WWa,X3e,127200,Wzv,WDt,130460142970,41164483342,VlF,(-62857168672),(-8640519120),WEx,Xzf,489402713204,493662539088]⟩,⟨[Yc,Ya,Qa,Qb,Qs,Qe,Wq,Wg,Zb,QfH,Ql8,Qem,Qbj,Z2,Qf0,Qha,Qr,QjA],[12,75944836895,109659478412,Q1E,WIC,25440,Qwl,Qwh,27933639808,2277846464,91198576792,(WR3),Qwj,WS3,27933639808,WyZ,112860077436,56922507972]⟩,⟨[Yc,Ya,Qa,Qb,QR,Qg,QV,Qe,Wq,Wg,Zb,Ql8,Qem,Qbj,QdA,Qha,Qr,Z4],[12,48159599,13566013684,Q1E,31322511212,QI8,Ztx,25440,Qwl,Qwh,XRJ,WC3,(WR3),Qwj,53741348524,WyZ,50215055012,73938135956]⟩,⟨[Yc,Ya,Qa,Qb,Qs,QV,Qe,Wq,Wg,Zb,QA,Ql8,Qem,Qbj,QdA,Qha,X4,Qxq],[36,144478797,91324806904,12246586704,1852698780,W7L,76320,X8v,X2b,40545490236,50626765852,159750714432,(-5184311472),X5R,110597279720,31368311505,(-44575900304),120560876164]⟩,⟨[Yc,Ya,Qb,QR,Qh,Qg,QV,Qe,Wq,Wg,QA,QfH,X6,Ql8,Qem,Qbj,Qha,Yu],[60,(-657152499109),XrC,224442624480,488579291524,WWa,44518369500,127200,Wzv,WDt,129945504420,41267411052,VlF,(-62445457832),(-8640519120),WEx,Xzf,493044972828]⟩,⟨[Yc,Ya,Qa,Qb,Qs,QV,Qe,Wq,Wg,Zb,Ql8,Qem,Qbj,Qha,Qr,QUj,Z4,QwM],[12,215013553695,121048710732,Q1E,QI8,ZPd,25440,Qwl,Qwh,XA2,160732935192,(WR3),Qwj,WyZ,104368114376,VgR,127679484480,75748474996]⟩,⟨[Yc,Ya,Qa,Qb,Qh,Qs,Qe,Wq,Wg,Zb,X6,Ql8,Qem,Qbj,Z2,Qha,Qr,Qy0],[12,48159599,40436687946,Q1E,6673886830,WIC,25440,Qwl,Qwh,XA2,26870674262,WC3,(WR3),Qwj,WS3,WyZ,112860077436,WIC]⟩,⟨[Yc,Ya,Qa,Qb,Qh,Qs,Qe,Wq,Wg,Zb,QA,Ql8,Qem,Qbj,Qha,QY,X4,QD],[12,48159599,67307362208,Q1E,33544561092,QI8,25440,Qwl,Qwh,XRJ,53741348524,WC3,(WR3),Qwj,WyZ,(-102105316660),XRJ,W7L]⟩,⟨[Yc,Ya,Qa,Qk,Qf,Qs,QV,Qe,Wq,Wg,Zb,X6,ZB,Ql8,Qem,Qbj,Qbm,QJB],[444,(-2701421267),281181043812,1429733050610,286989737902,22849951620,314202633220,941280,97533158988,4717094184,(-313155095160),215979937474,646892274362,(-520093221376),(-63939841488),69977065332,126092182856,80065164237]⟩,⟨[Yc,Ya,Qa,Qk,Qf,Qs,QV,Qe,Wg,Zb,X6,ZB,Ql8,Qem,Qbj,Qbm,QEI,Qd],[444,(-20169416018),281181043812,1429733050610,286989737902,22849951620,314202633220,941280,4717094184,(-313155095160),215979937474,646892274362,(-520093221376),(-63939841488),69977065332,126092182856,80065164237,97533158988]⟩,⟨[Yc,Ya,Qa,Qb,Qs,Qe,Wq,Wg,Qq,Zb,X6,Ql8,Qem,Qbj,Z2,QeS,Qbm,Qha],[12,48159599,53629659045,Q1E,WIC,25440,Qwl,Qwh,92993219507,93967533636,40226185112,WC3,(WR3),Qwj,WS3,XYA,19866857929,WyZ]⟩,⟨[Yc,Ya,Qa,Qk,Qh,Qf,We,Qs,Qe,Wq,Wg,Zb,X6,ZB,QA5,Qi1,Qbj,QRS],[24,(-1810846905),5896706610,103191688641,5446764866,1503997659,50951778360,1235132520,50880,5272062648,254978064,(-34777092282),6716316259,54926041059,(-42827557744),1152069216,3782544072,7302811689]⟩,⟨[Yc,Ya,Qa,Qk,Qh,QV,Qe,Zb,X6,ZB,QA5,Qi1,Qbj,Qd,Xr,X7,Qr,QD],[12,(-17537964),13150572009,37742219772,3188518885,2899407015,25440,4519888926,9443834537,20912207670,(-1939614368),Zrk,Qwj,Qwl,Qwh,QI8,26311839741,18012800655]⟩,⟨[Yc,Ya,Qa,Qk,Qh,Qf,Qt,Qe,QfH,X6,QA5,Qi1,Qbj,Qd,Xr,X7,Qr,QhP],[30,(-43844910),84026976966,42075030255,59121844156,Xzf,66777554250,63600,2259944463,20219669648,(-4849035920),1440086520,4728180090,6590078310,318722580,1543915650,6250562640,60659008944]⟩,⟨[Yc,Ya,Qa,Qk,Qs,QV,Qe,Zb,X6,ZB,QA5,Qi1,Qbj,Qie,Qd,Xr,Z2,QdA],[60,(-87689820),10338133382,258081061428,65964855495,541799170,127200,(-88230008696),14927766878,139246019634,(-102191355264),2880173040,WEx,17342490642,Wzv,WDt,62877024195,6774509474]⟩,⟨[Yc,Ya,Qa,Qk,Qh,Qs,Qe,Zb,X6,ZB,QA5,Qi1,Qbj,Qie,Qd,Xr,Z2,Qr],[12,(-17537964),4452350964,49339847832,2222049880,WIC,25440,(-12876553164),4611489512,XYA,(-17403118448),Zrk,Qwj,2899407015,Qwl,Qwh,WS3,6015990636]⟩,⟨[Yc,Ya,Qa,Qk,Qh,Qs,QV,Qe,Zb,QA,ZB,Qi1,Qbj,Qie,Qd,Xr,QcA,QD],[2,(-2922994),13269075873,1437677656,4531738390,Zia,1173973702,4240,(-2232995494),3349988009,1059021792,96005768,Zn2,(-60612949),Zaa,ZlZ,2305120255,724060424]⟩,⟨[Yc,Ya,Qa,Qk,Qf,Qs,QV,Qe,QA,QfH,X6,ZB,QA5,Qi1,Qbj,Qd,Xr,QeS],[18,(-26306946),14943079686,37194198971,19419130687,926349390,WS3,38160,7769731386,3325240964,14101076075,11949180818,(-2909421552),XC0,2836908054,3954046986,191233548,17616102817]⟩,⟨[Yc,Ya,Qa,Qh,Qs,Qt,QV,QgT,Qe,Wq,Wg,QA,QfH,X6,ZB,QA5,Qbj,QLn],[52,(-28988147721),211215147288,59013171076,2676120460,44742377296,21884380828,7488449904,110240,11422802404,552452472,96763637294,33629395314,10243045964,8844757064,207165013120,8195512156,40887404753]⟩,⟨[Yc,Ya,Qa,Qk,QR,Qh,Qg,Qt,Qe,Wq,Wg,QA,QfH,X6,ZB,XeR,Qow,Qbj],[30,(-3744426020),32684042187,94355549430,7440905373,7778909377,1543915650,66777554250,63600,6590078310,318722580,1562640660,1947416331,19907141516,Xzf,1968862880,4320259560,4728180090]⟩]
private theorem Jd:FQ.allOk 17 Jy=true:=by decide +kernel
private abbrev JC:List FQ.C:=[⟨[YO,Ya,Qa,Qk,Qf,Qg,Qi,Qt,XO,QdP,Qe,Wq,XY,Qdh,QeK,Ql,QcJ,QuS],[2,(-327545431),6545972860,Z49,Z4Y,Zia,Xxn,4868541126,457383462,Xut,4240,Zaa,ZsG,4837445361,Zn2,ZlZ,457383462,2184992610]⟩,⟨[Yc,Ya,Qa,Qk,QR,Qh,Qf,Qg,Qt,WK,Qc,Qe,Qev,QU,QE4,Qzg,Q2Z,Wkc,Qgl],[52,(-35918507541),137328135720,37238235174,113460906524,145359764732,54927749302,2676120460,44364126164,71383634536,7488449904,110240,105813747424,56246303046,11422802404,552452472,16389971755,8195512156,28365226631]⟩,⟨[Yc,Ya,Qa,Qk,QR,Qh,Qf,Qg,Qt,Wm,Qc,Qe,QU,Ww,Qzg,WkF,Qv0,Wa5,Qgl],[12,(-2067602934),19287721328,16830012102,13974007572,8931895628,20912207670,QI8,2098356236,24612665464,QN9,25440,6164632166,1227180928,Qwh,3366012861,Qwl,Qwj,3493501893]⟩,⟨[Yc,Ya,Qa,Qk,QR,Qh,Q6,Qf,Qg,Wm,QgT,Qe,QU,Ww,QE4,Zev,Qvg,Qd5,Qgl],[2,(-1275523580),3436541228,Z49,1757354216,1091865245,47057987,3485367945,Zia,Z8j,Xut,4240,836889679,760491205,Zaa,ZlZ,Zn2,855276788,Zaa]⟩,⟨[YO,Ya,Qa,Qk,Qf,Qg,Qi,Wm,XO,QdP,Qe,QU,Ww,Qis,QmQ,Qvg,QiD,QcJ],[12,(-25572),20336899446,16830012102,20912207670,QI8,6833539392,33544561092,1996466913,QN9,25440,1506629642,11592364094,Qwl,Qwh,Qwj,XYm,1996466913]⟩,⟨[Yc,Ya,Qa,Qk,Z1,QR,Qh,Qf,Qg,Qt,Qc,Qe,Wq,Wg,Qev,QU,Ww,VmZ,Qgl],[2,(-1479614704),5863188322,455190239,4699623556,3782544072,5590760182,1135556167,Zia,Z8j,Xut,4240,Zaa,ZlZ,2907085620,2295223557,317528530,Zn2,XDL]⟩]
private theorem Jj:FQ.allOk 18 JC=true:=by decide +kernel
end ProximityPrize.SubmissionBinaryLower
namespace ProximityPrize.SubmissionBinaryLower.ube.ubf
set_option autoImplicit false
set_option maxHeartbeats 70000000
set_option maxRecDepth 7200
theorem uDCD:Rules53 .g 128 ⟨10427575525,10087392561,-9405006453,3485367945,4345259858,-4117635542,-2119341383,0,144008652,1322255451,0,51463855,-2329001262,2120,219669277,10624086,157606003⟩:=by
 constructor
 ·intro k r e w a H c b v i p T u z L xT yT h lev hb0 hz cost
  have A:=h.pay.pole.1
  have B:=h.oddLimit
  have D:=h.q.hi
  have F:=h.q.hc
  have I:=h.q.hL
  have J:=h.q.hX
  have K:=h.cz
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  norm_num[ubJ] at lev
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ez,ezr,erz,kz,kwz,az,ar⟩:=h.noG hz
  change Zero45 _ _ _ _ _ at cost
  rcases cost with ⟨t,l,x,y⟩|⟨t,y⟩|⟨t,y⟩|⟨t,y⟩|⟨t,y⟩;exact jnp16 Jk 0 D h.q.hs h.so A ue yn F K erz kz kwz l x y B;exact jnp17 Ji 0 lev D h.bi h.q.hv.1 h.q.he.1 A ur yn F K I J erz t y B;exact jnp17 Ji 1 lev D h.bi h.q.he.1 A ur yn F K I J erz az ar t y B;exact jnp17 Ji 2 lev D h.bi h.so A ur yn ay F K I J erz az t y B;exact jnp15 JQ 0 lev D h.q.he.2 h.so A uv uk F K I J kz kwz t y
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hb0 hg ie hw hf hp cost
  have A:=h.pay.pole.1
  have B:=h.q.hi
  have D:=h.q.hL
  have F:=h.q.he.2
  have I:=h.so
  have J:=h.cz
  have K:=h.b0
  have M:=h.q.hv.1
  have N:=h.q.hc
  have Q:=h.q.ha
  have R:=h.q.hX
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  norm_num[ubJ] at lev
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ef,gr,her,lf⟩:=h.outside hg hw hf
  obtain ⟨qf,fx⟩:=cost
  change Far45 _ _ _ at qf
  rcases qf with ⟨t,y⟩|⟨t,y⟩|⟨t,j,y⟩|⟨t,j,y⟩|⟨t,y⟩
  ·rcases hf with s0|s0;exact jnp16 Jk 1 lev B h.bi h.q.hK F I A un uv N J D R hg y s0;exact jnp17 Ji 3 lev B K M Q F I ut av uk N J D R hg y s0
  ·rcases h.far1 hg fx t with x|x
   ·rcases hf with s0|s0
    ·exact jnp18 Jj 0 lev B K I A un uv yn cm J D ef her y x h.oddLimit s0
    ·obtain s1|s1:=h.byR74 69
     ·exact jnp17 Ji 4 lev K M Q F I ut av N J D hg t y x s0 s1
     ·rcases h.vCases with s2|⟨s2,s21,s22,s23,s24,s25⟩
      ·rcases h.bucket hg with s3|⟨s3,s31⟩|⟨s3,s31⟩|⟨s3,s31⟩;obtain s4|s4:=step53 e 0;exact jnp17 Ji 5 lev B K M Q I ut av N J D hg t y x s0 s4;rcases h.fix with s5|⟨s5,s51,s52⟩;obtain s6|s6:=step53 w 115;exact jnp17 Ji 6 lev B h.bi Q A av N J D t y x s0 s1 s2 s4 s6;exact jnp16 Jk 2 lev K M F I ut cm J D t y x s1 s3 s5 s6;rcases h.uCases with s6|⟨s60,s61,s62,s63,s64⟩;obtain s7|s7:=h.byT74 0;exact jLb fun O=>FQ.f2 Jq 0 s5 s6 s7;obtain s8|s8:=step53 a 0;obtain s9|s9:=step53 w 115;exact jnp17 Ji 7 lev B h.bi Q av N J D t y x s0 s1 s2 s4 s7 s9;exact jnp16 Jk 3 lev K M F I cm J D t y x s1 s3 s6 s7 s9;obtain s9|s9:=h.byR74 70;exact jnp17 Ji 8 lev K M F I N J D hg t y x s0 s6 s7 s8 s9;exact jnp17 Ji 9 lev B K F I av cm J D t y x s0 s3 s7 s8 s9;exact jnp17 Ji 10 lev B K M F I ut av N J D hg t y x s0 s62;exact jnp17 Ji 11 lev B K Q A uv J D ef gr y x s0 s1 s2 s3 s31;exact jnp17 Ji 12 lev B K Q A uv J D ef gr y x s0 s1 s2 s3 s31;exact jnp17 Ji 13 lev B K Q I A uv J D ef gr y x s0 s1 s2 s31
      ·have s26:1≤e:=by have:=B;omega
       exact jnp17 Ji 14 lev B K F I ut av N J D hg t y x s0 s21 s23
   ·exact jnp16 Jk 4 lev B K F I A un uv cm J D R ef gr y x
  ·rcases (show (4*(k-r+w)=2*H∧0≤L)∨3*H≤4*(k-r+w) by have:=h.q.hH;omega) with ⟨z2,l⟩|z3
   ·have y2: -9*H≤yT:=by exact jnp5 Js 0 z2 y
    exact jnp16 Jk 5 lev B K F I A un uv cm J R ef gr her y2 l
   ·exact jnp16 Jk 6 lev B K F I A uv ue cm J D R gr her z3 y
  ·exact jnp16 Jk 7 lev B K F I A un uv cm J D R ef gr her y
  ·exact jnp16 Jk 8 lev B K h.q.hv.2 I A uv cm J D R ef gr her t y
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hg ie hk hs hv hL hX cost
  have A:=h.pay.pole.1
  have B:=h.q.he.2
  have D:=h.q.hi
  have F:=h.q.hc
  have I:=h.b0
  have J:=h.so
  have K:=h.cz
  have N:=h.q.ha
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  norm_num[ubJ] at lev
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have rv:2*v≤r:=h.twoV73 hv
  obtain ⟨M,nu,lmu,xmu,nuq,rest,eqn⟩:=cost
  obtain g|g:=h.step hg
  ·specialize eqn g
   simp only[Mode53.spec,ubL,ubM] at eqn
   rcases eqn with ⟨t,y⟩|⟨t,l,x,y⟩|⟨t,l,x,y⟩|⟨l,x,y⟩;rcases nu with s0|s0;exact jnp18 Jj 1 lev D I N B J A uv uk F K hg hs lmu xmu t y s0;exact jnp17 Ji 15 lev D I B J A uv ue F K hg hs lmu xmu t y s0;rcases nu with s0|s0;exact jnp18 Jj 2 lev D I N B J A uv ue F K hs rv xmu t l y s0;exact jnp17 Ji 16 lev D I B J A uv ue F K hg hs xmu t l y s0;rcases nu with s0|s0;exact jnp18 Jj 3 lev D I N B re J A ue cm K hs rv lmu x y g s0;exact jnp17 Ji 17 lev D I B J A uv ue cm K hs rv lmu xmu t y s0;exact jnp18 Jj 4 lev D I J A un ue yn cm K hs rv l x y g h.oddLimit
  ·have y:=rest (by have:=h.q.hH;omega)
   simp only[Mode53.spec,ubL,ubM] at y
   rcases nu with s0|s0;exact jnp18 Jj 5 lev D I h.q.hK N B J A uv F K h.q.hL h.q.hX hg hs rv y s0;exact jnp17 Ji 18 lev D I B J A uv ue F K hs rv hX lmu g y s0
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hb0 high cost
  have A:=h.q.hi
  have B:=h.q.hX
  have D:=h.q.hL
  have F:=h.q.he.2
  have I:=h.cz
  have J:=h.b0
  have K:=h.bi
  have M:=h.so
  have N:=h.q.hv.1
  have Q:=h.q.hc
  have R:=h.q.ha
  have S:=h.pay.pole.1
  have U:=h.q.hp
  have V:=h.vCases
  have W:=h.ubv
  have y0:=h.q.hs
  have y1:=h.uCases
  have y2:=h.modT
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  norm_num[ubJ] at lev
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have hg:=high.hi
  have ie:=high.src
  obtain ⟨lm,la,lb⟩:=h.peak high
  have hw:r+1≤w:=high.hw
  obtain ⟨rest,hb2,hb3,one,se⟩:=cost
  rcases h.bucket hg with g|⟨g,cg⟩|⟨g,cg⟩|⟨g,cg⟩
  ·specialize one g
   simp only[Main,Mode53.spec,ubL,ubM] at one
   rcases one with ⟨t,l,x,y⟩|⟨t,x,y⟩|⟨t,l,y⟩|⟨t,y⟩|⟨t,l,x,y⟩|⟨t,x,y⟩|⟨t,l,y,_⟩|⟨t,y⟩
   ·exact jnp17 Ji 19 lev A J F ut uv uk ue Q I hg high.eq la y t l x
   ·exact jnp17 Ji 20 lev J N F M ut av Q I D hg high.eq hw la y t x
   ·exact jnp17 Ji 21 lev A J F y0 um ut av Q I B hg high.eq la y t l
   ·obtain s0|s0:=ubS U (by decide) 56
    ·exact jnp17 Ji 22 lev J N R F M ut av Q I D B hg high.eq y t s0
    ·rcases V with s1|⟨s1,s11,s12,s13,s14,s15⟩
     ·rcases W high with ⟨s2,s21⟩|⟨s2,s21,s22,s23⟩|⟨s2,s21,s22,s23⟩|⟨s2,s21,s22,s23,s24⟩|⟨s2,s21,s22,s23,s24⟩;rcases y1 with s3|⟨s30,s31,s32,s33,s34⟩;obtain s4|s4:=step53 e 0;obtain s5|s5:=ubS U (by decide) 57;exact jnp17 Ji 23 lev J N R M av Q I D B hg high.eq y t s2 s4 s5;exact jnp16 Jk 9 lev A J M cm I D B ie g y t s1 s2 s3 s5;obtain s5|s5:=step53 i 0;obtain s6|s6:=ubS U (by decide) 57;exact jLb fun O=>FQ.f10 Jo 0 lev J N R F hg high.eq la t s5 s6;exact jnp17 Ji 24 lev A J M av cm I D B high.eq g y t s1 s2 s4 s6;obtain s6|s6:=ubS y2 (by decide) 0;exact jLb fun O=>FQ.f2 Jq 0 s2 s3 s6;obtain s7|s7:=step53 a 0;exact jnp17 Ji 25 lev M cm I D B high.eq g y t s0 s1 s3 s4 s5 s6 s7;obtain s8|s8:=ubS U (by decide) 57;exact jnp17 Ji 26 lev J N F M Q I D B hg high.eq y t s3 s6 s7 s8;exact jnp17 Ji 27 lev J y0 M av cm I D B high.eq la y t s3 s5 s6 s8;exact jnp17 Ji 28 lev A J N F M ut av Q I D B hg high.eq y t s32;obtain s3|s3:=step53 e 0;obtain s4|s4:=ubS U (by decide) 57;exact jnp17 Ji 29 lev J N R M ut av Q I D B hg high.eq y t s3 s4;exact jnp16 Jk 10 lev A J M ut cm I D B ie g y t s1 s2 s4;obtain s4|s4:=step53 i 0;obtain s5|s5:=ubS U (by decide) 57;exact jLb fun O=>FQ.f10 Jo 0 lev J N R F hg high.eq la t s4 s5;exact jnp17 Ji 30 lev A J M ut av cm I D B high.eq g y t s1 s3 s5;obtain s5|s5:=step53 a 0;exact jnp17 Ji 31 lev M ut av cm I D B high.eq g y t s0 s1 s3 s4 s5;obtain s6|s6:=ubS U (by decide) 57;exact jnp17 Jc 0 lev J N F M ut Q I D B hg high.eq y t s2 s5 s6;exact jnp17 Jc 1 lev J y0 M um ut av cm I D B high.eq la y t s4 s6;exact jnp17 Jc 2 lev A J M um ut av cm I D B high.eq la y t s0 s22;exact jnp17 Jc 3 lev A J y0 M ut av cm I D B high.eq la y t s0 s21;exact jnp17 Jc 3 lev A J y0 M ut av cm I D B high.eq la y t s0 s21
     ·have s16:1≤e:=by have:=A;omega
      obtain s2|s2:=ubS U (by decide) 57;exact jLb fun O=>FQ.f7 Jr 0 lev F hg high.eq t s11 s13 s2;exact jnp17 Jc 4 lev A J M ut uv av cm I D B high.eq g y t s16 s2
   ·exact jnp17 Jc 5 lev J N F M um ut Q I hg high.eq lm la y t l x
   ·rcases V with s0|⟨s0,s01,s02,s03,s04,s05⟩
    ·obtain s1|s1:=ubS y2 (by decide) 12;obtain s2|s2:=ubS y2 (by decide) 2;obtain s3|s3:=ubS U (by decide) 44;exact jnp17 Jc 6 lev J N F M ut av Q I D hg high.eq la y t x s3;exact jnp17 Jc 7 lev A J M um ut av cm I D high.eq lm la y t x s3;exact jnp17 Jc 8 lev A J N F M av Q I D hg high.eq la y t x s2;exact jnp17 Jc 9 lev J N F M um av Q I D hg high.eq la y t x s1
    ·have s06:1≤e:=by have:=A;omega
     exact jnp17 Jc 10 lev A J F ut av Q I D hg high.eq la y t x s03 s05
   ·rcases W high with ⟨s0,s01⟩|⟨s0,s01,s02,s03⟩|⟨s0,s01,s02,s03⟩|⟨s0,s01,s02,s03,s04⟩|⟨s0,s01,s02,s03,s04⟩
    ·rcases h.fix with s1|⟨s1,s11,s12⟩;exact jLb fun O=>FQ.f1 Jp 0 s0 s1;obtain s2|s2:=ubS U (by decide) 42;exact jnp17 Jc 11 lev K R F av cm I B high.w2 high.w5 lm g y t l s0 s2;rcases y1 with s3|⟨s30,s31,s32,s33,s34⟩;exact jnp17 Jc 12 lev A K cm I B high.eq high.w2 lm g y t l s0 s11 s2 s3;exact jnp17 Jc 13 lev A K uv cm I B high.eq high.w5 lm g y t l s0 s11 s32
    ·rcases V with s1|⟨s1,s11,s12,s13,s14,s15⟩
     ·obtain s2|s2:=step53 e 0;obtain s3|s3:=ubS U (by decide) 42;exact jnp17 Jc 14 lev K R ut av cm I B high.w2 high.w5 lm g y t l s02 s3;exact jnp17 Jc 15 lev A K ut cm I B high.eq g y t l s0 s01 s02 s1 s3;exact jnp17 Jc 16 lev A K R S av cm I B high.eq g y t l s02 s1 s2
     ·have s16:1≤e:=by have:=A;omega
      exact jnp17 Jc 17 lev A K ut av cm I B high.eq high.w2 g y t l s02 s11 s16
    ·rcases V with s1|⟨s1,s11,s12,s13,s14,s15⟩
     ·obtain s2|s2:=ubS U (by decide) 42;exact jnp17 Jc 18 lev A K R F S av Q I B high.w2 high.w5 lm y t l s2;exact jnp16 Jk 11 lev A K ut cm I B high.w5 g y t l s0 s01 s1 s2
     ·have s16:1≤e:=by have:=A;omega
      exact jnp17 Jc 19 lev A K F ut cm I B high.eq high.w2 g y t l s1 s11 s15
    ·rcases V with s1|⟨s1,s11,s12,s13,s14,s15⟩
     ·exact jnp17 Jc 20 lev A K ut cm I B high.eq high.w2 lm g y t l s0 s01 s1
     ·have s16:1≤e:=by have:=A;omega
      exact jnp16 Jk 12 lev K ut cm I B high.w2 high.w5 g y t l s02 s1 s15 s16
    ·rcases V with s1|⟨s1,s11,s12,s13,s14,s15⟩
     ·exact jnp17 Jc 20 lev A K ut cm I B high.eq high.w2 lm g y t l s0 s01 s1
     ·have s16:1≤e:=by have:=A;omega
      exact jnp16 Jk 12 lev K ut cm I B high.w2 high.w5 g y t l s02 s1 s15 s16
   ·rcases se g t with ⟨eq7,y7⟩|ge8
    ·simp only at y7
     rcases W high with ⟨s0,s01⟩|⟨s0,s01,s02,s03⟩|⟨s0,s01,s02,s03⟩|⟨s0,s01,s02,s03,s04⟩|⟨s0,s01,s02,s03,s04⟩;rcases h.fix with s1|⟨s1,s11,s12⟩;exact jLb fun O=>FQ.f1 Jp 0 s0 s1;exact jnp17 Jc 21 lev A K R F av cm I D B high.eq lm g y7 eq7 s0 s11;exact jnp17 Jc 22 lev A K R S uv av cm I D B high.w2 high.w5 g y7 eq7 s02;exact jnp17 Jc 23 lev A K F ut cm I D B high.eq high.w2 high.w5 lm g y7 eq7 s0;exact jnp17 Jc 24 lev A K ut av cm I D B high.w2 high.w5 lm g y7 eq7 s0 s02;exact jnp17 Jc 24 lev A K ut av cm I D B high.w2 high.w5 lm g y7 eq7 s0 s02
    ·exact jnp17 Jc 25 lev A K R F S uv cm I D B high.w2 high.w5 lm g y ge8
  ·have y:=rest (by have:=h.q.hH;omega)
   simp only[Mode53.spec,ubL,ubM] at y
   have top:=hb2 g
   rcases W high with ⟨s0,s01⟩|⟨s0,s01,s02,s03⟩|⟨s0,s01,s02,s03⟩|⟨s0,s01,s02,s03,s04⟩|⟨s0,s01,s02,s03,s04⟩
   ·rcases top with s1|⟨s1,s12⟩|s1;exact jnp17 Jc 26 lev A J F um ut uv I D B high.eq lm la g cg y s1;exact jnp17 Jc 27 lev A J F um ut uv I B high.eq lm la g cg y s1 s12;rcases h.fix with s2|⟨s2,s21,s22⟩;exact jLb fun O=>FQ.f1 Jp 0 s0 s2;obtain s3|s3:=ubS U (by decide) 84;exact jnp17 Jc 28 lev K R F av I D B high.w2 high.w5 lm g cg y s0 s1 s3;obtain s4|s4:=step53 e 0;obtain s5|s5:=ubS U (by decide) 85;exact jnp17 Jc 29 lev K R av I D B high.w2 high.w5 lm g cg y s0 s1 s4 s5;exact jnp17 Jc 30 lev A K av I D B ie high.eq lm g cg y s0 s1 s21 s5;rcases y1 with s5|⟨s50,s51,s52,s53,s54⟩;obtain s6|s6:=ubS y2 (by decide) 0;exact jnp17 Jc 31 lev A K av I D B high.w2 high.w5 lm g cg y s0 s1 s21 s6;obtain s7|s7:=step53 a 0;exact jnp17 Jd 0 lev A K av I D B high.eq g cg y s1 s21 s3 s4 s6 s7;exact jnp17 Jd 1 lev A K F I D B high.eq lm g cg y s1 s21 s5 s6 s7;exact jnp17 Jd 2 lev A K uv I D B high.w2 high.w5 lm g cg y s0 s1 s21 s52
   ·rcases top with s1|⟨s1,s12⟩|s1
    ·exact jnp17 Jd 3 lev A J um ut av I D B high.eq lm la g cg y s02 s1
    ·exact jnp17 Jd 4 lev A J M ut av I B high.eq lm la g cg y s02 s1 s12
    ·rcases V with s2|⟨s2,s21,s22,s23,s24,s25⟩
     ·obtain s3|s3:=step53 e 0;obtain s4|s4:=ubS U (by decide) 85;exact jnp17 Jd 5 lev K R ut av I D B high.w2 high.w5 lm g cg y s1 s3 s4;exact jnp17 Jd 6 lev A K ut I D B high.eq high.w5 g cg y s0 s01 s1 s2 s4;exact jnp17 Jd 7 lev A K R S av I D B high.eq g cg y s02 s1 s2 s3
     ·have s26:1≤e:=by have:=A;omega
      exact jnp17 Jd 8 lev A K ut av I D B high.eq high.w2 g cg y s02 s1 s21 s26
   ·rcases top with s1|⟨s1,s12⟩|s1
    ·exact jnp17 Jc 26 lev A J F um ut uv I D B high.eq lm la g cg y s1
    ·exact jnp17 Jc 27 lev A J F um ut uv I B high.eq lm la g cg y s1 s12
    ·rcases V with s2|⟨s2,s21,s22,s23,s24,s25⟩
     ·obtain s3|s3:=ubS U (by decide) 84;exact jnp17 Jd 9 lev K R F S av I D B high.w2 high.w5 lm g cg y s1 s3;obtain s4|s4:=step53 e 0;exact jnp16 Jk 13 lev A K ut I D B high.w2 high.w5 g cg y s0 s01 s1 s4;obtain s5|s5:=step53 a 0;exact jnp17 Jd 10 lev A K ut av I D B high.eq g cg y s1 s2 s3 s4 s5;exact jnp17 Jd 11 lev A K F ut I D B high.eq lm g cg y s0 s1 s2 s5
     ·have s26:1≤e:=by have:=A;omega
      exact jnp17 Jd 12 lev A K F ut I D B high.eq high.w2 g cg y s1 s2 s21 s25
   ·rcases top with s1|⟨s1,s12⟩|s1;exact jnp17 Jd 13 lev A J M ut av I D B high.eq lm la g cg y s02 s1;exact jnp17 Jd 14 lev A J M ut av I B high.eq lm la g cg y s02 s1 s12;exact jnp17 Jd 15 lev A K ut I D B ie high.eq lm g cg y s0 s01 s02 s1
   ·rcases top with s1|⟨s1,s12⟩|s1;exact jnp17 Jd 13 lev A J M ut av I D B high.eq lm la g cg y s02 s1;exact jnp17 Jd 14 lev A J M ut av I B high.eq lm la g cg y s02 s1 s12;exact jnp17 Jd 15 lev A K ut I D B ie high.eq lm g cg y s0 s01 s02 s1
  ·have y:=rest (by have:=h.q.hH;omega)
   simp only[Mode53.spec,ubL,ubM] at y
   have top:=hb3 g
   rcases top with s0|⟨s0,s02,s03⟩|s0
   ·exact jnp17 Jd 16 lev A J F M um ut I D B high.eq lm la g cg y s0
   ·rcases W high with ⟨s1,s11⟩|⟨s1,s11,s12,s13⟩|⟨s1,s11,s12,s13⟩|⟨s1,s11,s12,s13,s14⟩|⟨s1,s11,s12,s13,s14⟩
    ·rcases h.fix with s2|⟨s2,s21,s22⟩;exact jLb fun O=>FQ.f1 Jp 0 s1 s2;rcases y1 with s3|⟨s30,s31,s32,s33,s34⟩;exact jnp17 Jd 17 lev A J F av I high.eq lm la g cg y s02 s03 s1 s21 s3;exact jnp17 Jd 18 lev A J F M uv I high.w5 lm g cg y s02 s03 s1 s21 s32
    ·exact jnp17 Jd 19 lev A J ut av I high.eq lm la g cg y s0 s02 s03 s1 s12
    ·rcases V with s2|⟨s2,s21,s22,s23,s24,s25⟩
     ·exact jnp17 Jd 20 lev A J F ut I high.eq lm la g cg y s0 s02 s03 s1 s2
     ·have s26:1≤e:=by have:=A;omega
      exact jnp17 Jd 21 lev A J F ut av I high.eq high.w2 la cg y s0 s02 s03 s23 s25
    ·exact jnp17 Jd 22 lev A J M ut av I high.w2 high.w5 lm la g cg y s02 s03 s11
    ·exact jnp17 Jd 22 lev A J M ut av I high.w2 high.w5 lm la g cg y s02 s03 s11
   ·exact jnp17 Jd 23 lev A F ut uv av cm I D B high.w2 high.w5 lm la g y s0
  ·have y:=rest (by have:=h.q.hH;omega)
   simp only[Mode53.spec,ubL,ubM] at y
   exact jnp17 Jd 24 lev A J R F S uv I D B high.w2 high.w5 lm la g cg y
