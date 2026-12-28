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
private def Yq:FQ.R:=.lt (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.mul 1032020498 WN) (.mul 780518103 QI)) (.mul (-943063343) QJ)) (.mul 240108907 QH)) (.mul 545087536 WD)) (.mul (-271794316) QF)) (.mul (-264720081) WO)) (.mul (-137844468) WrL)) (.mul 17637834 QQ)) QdB) QiO) (.mul 21392695 QS)) (.mul 407122 QP)) (.mul 9455071 QK)) Qn
private def Ya:FQ.R:=.lt (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.mul 1032020498 WN) (.mul 780518103 QI)) (.mul (-943063343) QJ)) (.mul 240108907 QH)) (.mul 545087536 WD)) (.mul (-271794316) QF)) (.mul (-264720081) WO)) (.mul (-137844468) WrL)) (.mul 17637834 QQ)) QdB) (.mul (-171887762) WI)) QiO) (.mul 21392695 QS)) (.mul 407122 QP)) (.mul 9455071 QK)) Qn
private def Yw:FQ.R:=.le ZU (.mul 6 QT)
private def Yo:FQ.R:=.lt (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.mul 313270656 WN) XKj) XJu) (.mul 94608616 QH)) (.mul 128457651 WD)) (.mul (-223066227) QF)) (.mul (-62026632) WO)) (.mul 3773191 QQ)) QdB) QiO) (.mul 5932836 QS)) (.mul 234907 QP)) (.mul 4312376 QK)) Qn
private def Yd:FQ.R:=.lt (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.mul 313270656 WN) XKj) XJu) (.mul 94608616 QH)) (.mul 128457651 WD)) (.mul (-223066227) QF)) (.mul (-62026632) WO)) (.mul 3773191 QQ)) QdB) (.mul (-62549610) Q0)) QiO) (.mul 5932836 QS)) (.mul 234907 QP)) (.mul 4312376 QK)) Qn
private def Yb:FQ.R:=.lt (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.mul 313270656 WN) XKj) XJu) (.mul 94608616 QH)) (.mul 128457651 WD)) (.mul (-223066227) QF)) (.mul (-62026632) WO)) (.mul 3773191 QQ)) QdB) (.mul (-62549610) Wk)) QiO) (.mul 5932836 QS)) (.mul 234907 QP)) (.mul 4312376 QK)) Qn
private def Yt:FQ.R:=.lt (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.mul 313270656 WN) XKj) XJu) (.mul 94608616 QH)) (.mul 128457651 WD)) (.mul (-223066227) QF)) (.mul (-62026632) WO)) (.mul 3773191 QQ)) QdB) (.mul (-62549610) WI)) QiO) (.mul 5932836 QS)) (.mul 234907 QP)) (.mul 4312376 QK)) Qn
private abbrev Y2:List FQ.C:=[⟨[QbV,Vi,Qgx],[1,1,1]⟩,⟨[QJI,Qmn,QLo],[1,1,1]⟩]
private theorem YX:FQ.allOk 2 Y2=true:=by decide +kernel
private abbrev Y3:List FQ.C:=[⟨[XfW,Xdi,Xe4],[1,(-3),1]⟩,⟨[Qk,Xo,XFL,Qdx,Zh,Vca],[4,2,1,3,3,2]⟩]
private theorem YU:FQ.allOk 5 Y3=true:=by decide +kernel
private abbrev Y8:List FQ.C:=[⟨[Qqc,Qc3,QGF,WeQ,WpB,WFH,Vd,QnH],[(-7),10,12,(-6),1,10,(-6),2]⟩]
private theorem YY:FQ.allOk 7 Y8=true:=by decide +kernel
private abbrev Ja:List FQ.C:=[⟨[Yo,Qa,Qb,Qg,Qi,Wm,Qc,Qe,Qz,Qu,WQ,Wr,Qd,Ql,Qv],[2,77959739,XXi,VO,132419379,442499,WZn,40,132419459,ZIa,80,(-189217152),W4w,469814,Zcv]⟩]
private theorem Y1:FQ.allOk 14 Ja=true:=by decide +kernel
private abbrev Jb:List FQ.C:=[⟨[Yo,Zx,Qa,Qb,Qg,Qi,Qc,Qe,Wq,Wg,QC,Qz,Qu,WQ,Qa8,QpL],[4,(-24725522),156804476,469736996,ZP,262183764,15092764,80,23731344,939628,1769996,263953920,626540992,1770156,(-94166077),17249504]⟩,⟨[Yo,Zx,Qa,Qb,Qg,Qi,Qc,Qe,Wq,Wg,QC,Qz,Qu,WQ,QGu,QeK],[4,(-49893583),156804476,469736996,ZP,262183764,15092764,80,23731344,939628,1769996,263953920,626540992,1770156,94166077,17249504]⟩,⟨[Yo,Zx,Qa,Qb,Qh,Qg,Qc,Qe,Wq,Wg,QC,Qz,WY,WQ,QUn,Qaw],[8,(-35766059),575792716,939473992,990898220,Qwq,30185528,160,47462688,1879256,527907520,265724076,1253081984,265724076,86987259,34499008]⟩]
private theorem YV:FQ.allOk 15 Jb=true:=by decide +kernel
private abbrev Jc:List FQ.C:=[⟨[.lt (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.mul 1032020498 WN) (.mul 780518103 QI)) (.mul (-943063343) QJ)) (.mul 240108907 QH)) (.mul 545087536 WD)) (.mul (-271794316) QF)) (.mul (-264720081) WO)) (.mul (-137844468) QXc)) (.mul 17637834 QQ)) QdB) QiO) (.mul 21392695 QS)) (.mul 407122 QP)) (.mul 9455071 QK)) Qn,Qb,Q6,Qf,Qg,Qc,Qe,Qz,Qu,WY,WQ,Wr,Qd,Ql,Qv,Qdb],[2,431731638,4678161,71273152,XcR,Z6J,40,4678519,534231952,261606568,71273510,(-4791432),Z71,814244,Z2j,XYU]⟩,⟨[Yd,Zx,Qb,Qp,Z1,Qh,Qf,Qg,Qi,Qt,Qc,Qe,Wq,Wg,Qag,Q2o,Qgd],[1,(-32717506),107156129,27229860,125800888,223066227,10278120,Xt,310916596,377347615,3773191,20,5932836,234907,90868668,4312376,76709139]⟩,⟨[Yd,Zx,Qa,Qb,Qh,Qf,Qg,Qi,Qt,VR,Qe,Wq,XY,Qdh,QeK,Ql,Qgd],[2,(-45785157),114234515,140259882,247993571,65163968,VO,380083408,512945446,WZn,40,W4w,29444648,168694235,Zcv,469814,58776419]⟩,⟨[Yd,Zx,Qa,Qb,Qh,Qf,Qg,Qi,Qt,VR,Qe,Wq,Wg,QiM,Qd0,QeK,QCq],[3,(-166063875),274238725,195667499,669198681,156635248,VD,511235816,710528873,ZXX,60,ZkY,704721,355928305,7361162,ZBF,179599048]⟩,⟨[Yd,Zx,Qa,Qb,Qh,Qf,Qg,Qi,Qt,VR,Qe,Wg,XY,QiM,Qdh,Q2z,Qd],[1,(-11904519),86505467,70129941,153384995,32581984,Xt,190041704,256472723,3773191,20,234907,14722324,58776419,54958908,4312376,5932836]⟩,⟨[Yd,Zx,Qa,Qb,Qh,Qf,Qg,Qi,Qt,VR,Qe,Wq,Wg,QiM,Qdh,QGu,ZvD],[3,(-49365271),274238725,195667499,489599633,156635248,VD,511235816,710528873,ZXX,60,ZkY,704721,176329257,179599048,31450222,ZBF]⟩,⟨[Yd,Zx,Qa,Qb,Qh,Qf,Qg,Qi,Qt,VR,Qe,Wq,Wg,XY,QiM,Qdh,Qay],[1,(-27533563),86505467,70129941,153384995,32581984,Xt,190041704,256472723,3773191,20,5932836,234907,14722324,58776419,54958908,4312376]⟩,⟨[Yd,Zx,Qa,Qb,Qp,Qh,Qg,Qt,VR,Qe,Wq,Wg,XY,QiM,Qdh,QwK,QeK],[1,(-13398295),300983659,78275437,222623688,137094003,Xt,XaM,3773191,20,5932836,234907,39158812,58776419,46813412,4072748,4312376]⟩,⟨[Yd,Zx,Qb,Q6,Qf,Qg,Qi,Wm,VR,Qe,Qy,Qis,QmQ,Qvg,Qal,Qr,XN],[1,(-697839),117434229,27229860,20,Xt,129405348,195836367,3773191,20,(-94608576),5932836,234907,4312376,58776419,445689875,156635188]⟩,⟨[Yd,Zx,Qa,Qb,Qh,Qf,Qg,Wm,VR,Qe,QU,Qis,QmQ,Qvg,Qal,Qr,VZ],[3,(-2093517),60223344,210389823,313270376,XSh,VD,ZE4,ZXX,60,14722324,ZkY,704721,ZBF,176329257,710528873,156635248]⟩,⟨[Yd,Zx,Qb,Qh,Q6,Qf,Qg,Qs,VR,Qe,QU,Qis,QmQ,Qvg,Qal,Qr,XM],[6,(-4187034),420779646,626540752,711856610,283825848,29800706943,ZE4,Wtt,120,29444648,Win,WgZ,Wh3,352658514,1421057746,519032802]⟩,⟨[Yd,Zx,Qa,Qb,Qp,Qf,Qg,Qt,VR,Qe,Qy,Qis,QmQ,Qvg,Qal,VZ,XN],[1,(-697839),575095223,117434229,379258856,20,Xt,XaM,3773191,20,(-94608576),5932836,234907,4312376,58776419,223066227,156635188]⟩,⟨[Yd,Zx,Qb,Qp,Qh,Qf,Qg,Qs,VR,Qe,QU,Qis,QmQ,Qvg,Qal,QcA,Qad],[12,(-8374068),1025361821,729899168,2676794724,383849167,59601413886,Zpa,45278292,240,770745906,71194032,2818884,51748512,705317028,183802529,2135569830]⟩,⟨[Yd,Zx,Qa,Qb,Qg,Qt,VR,Qe,Wg,QA,QcI,Qal,Qay,QbW,Qd,Qr,Zv],[6,(-9047060),235206954,Xa6,QaY,Zpa,Wtt,120,WgZ,488790343,90204229,XBK,Wh3,(XNj),Win,320392244,1157988904]⟩,⟨[Yd,Zx,Qa,Qb,Qh,Qg,Qs,VR,Qe,Wg,QcI,Qal,Qay,QbW,Qd,Qr,Vg],[10,636642024,392011590,1174342490,626540592,49667844905,332155095,37731910,200,2349070,ZIa,1840846174,43123760,(-236521540),59328360,4456899550,977580686]⟩,⟨[Yd,Zx,Qa,Qb,Qh,Qg,Qs,VR,Qe,Wg,QA,Qal,Qay,QbW,Qd,QY,QaK],[2,(-123287992),78402318,XXi,626540912,9933568981,XaM,WZn,40,469814,ZIa,117552838,Zcv,(-47304308),W4w,(-361702074),180408458]⟩,⟨[Yd,Zx,Qa,Qb,Qg,Qt,VR,Qe,Wq,Wg,QA,QcI,Qal,QpL,Qkf,Qr,Zv],[6,(-11865944),235206954,Xa6,QaY,Zpa,Wtt,120,Win,WgZ,488790343,90204229,XBK,Wh3,(XNj),320392244,1157988904]⟩,⟨[Yd,Zx,Qa,Qb,Qh,Qg,Qs,VR,Qe,Wq,Wg,QA,Qal,QpL,Qkf,QY,QaK],[2,(-124227620),78402318,XXi,626540912,9933568981,XaM,WZn,40,W4w,469814,ZIa,117552838,Zcv,(-47304308),(-361702074),180408458]⟩,⟨[Yd,Zx,Qa,Qb,Qh,Qg,Qi,Qt,VR,Qe,Wq,Wg,QA,QcI,Qal,QeK,Qza],[6,(-50281844),235206954,Xa6,1157988904,QaY,320392244,718978358,Wtt,120,Win,WgZ,488790343,90204229,XBK,Wh3,XSh]⟩]
private theorem YS:FQ.allOk 16 Jc=true:=by decide +kernel
private abbrev Je:List FQ.C:=[⟨[Yq,Zx,Qb,Qj,Qw,Qo,Qg,Qs,Qc,Qe,Wq,Wg,Qu,Qck,QPF,Qd0,Qay,QcJ],[4,(-15),ZhW,266375668,Z2a,932137256,Z2g,WZ2,Wpc,80,WeA,WcJ,2019314520,716,716,(XkF),WdC,Wvf]⟩,⟨[Yq,Zx,Qb,Qw,Qo,Qf,Qg,Xq,Qc,Qe,Wq,Wg,Qu,Qck,QPF,Qa8,QpL,QcJ],[2,(-19096908),477687805,29995504,348840741,25316985,XcR,4678519,Z6J,40,Z71,814244,892429373,20638824,20638824,(-107395961),Z2j,XYU]⟩,⟨[Yq,Zx,Qb,Qw,Qo,Qf,Qg,Xq,Qc,Qe,Wq,Wg,Qu,Qck,QPF,QGu,QeK,QcJ],[2,(-50852301),477687805,29995504,348840741,25316985,XcR,4678519,Z6J,40,Z71,814244,892429373,20638824,20638824,107395961,Z2j,XYU]⟩,⟨[Yq,Zx,Qb,Qh,Qf,Qg,Wm,Qc,Qe,Wq,Wg,QC,WY,WQ,QUn,Qaw,QcJ],[4,(-62431473),863463634,1049749828,142545946,Zlj,Z2a,Wpc,80,WeA,WcJ,18713360,1591678114,142545946,151259229,WdC,Wvf]⟩,⟨[Yo,Qa,Qb,Qg,Qi,Wm,XO,Qc,Qe,Wq,Wg,Qz,Qu,Qd0,Qay,QcJ],[2,77959739,XXi,VO,132419379,442499,40,WZn,40,W4w,469814,132419459,ZIa,(-47304308),Zcv,40]⟩,⟨[Yb,Zx,Qa,Qb,QR,Qh,Qf,Qg,Qi,Qt,Qc,Qe,Wq,Wg,Qev,Qdh,Q2o,Qhz],[1,(-18908811),49479279,44255685,62900444,209257532,73178564,Xt,86544680,152975699,3773191,20,5932836,234907,63251278,13808695,4312376,62900444]⟩,⟨[Yb,Zx,Qa,Qb,Qp,QR,Qh,Qf,Qg,Qt,Qc,Qe,Wq,Qev,Qd0,QeK,Ql,Qhz],[2,(-15644733),238907050,82987892,150995448,142371322,446132454,151880606,VO,132862038,WZn,40,W4w,159643424,28635995,Zcv,469814,142371322]⟩,⟨[Yd,Zx,Qb,Qh,Qf,Qg,Qi,Qt,Qc,Qe,Qag,QU,Ww,Qum,Qpl,QJK,Wkc,QbU],[6,(-272470821),420779646,1338397362,283825848,QaY,636824016,1035410130,Wtt,120,662767944,29444648,192823808,Win,WgZ,222509943,Wh3,259516401]⟩,⟨[Yd,Zx,Qa,Qb,Qp,Qh,Qf,Qg,Qt,Qc,Qe,Qag,QU,Qpl,WfF,Qv0,Wa5,QbU],[6,(-459501494),829647824,420779646,1022471632,1338397362,283825848,QaY,Zpa,Wtt,120,1048415560,29444648,WgZ,354518863,Win,Wh3,355928305]⟩,⟨[Yd,Zx,Qa,Qb,Qh,Qf,Qg,Qt,Qc,Qe,Qag,QU,Ww,Qum,Qpl,QUv,Qvg,QbU],[6,(-30484515),318412008,420779646,1338397362,283825848,QaY,Zpa,Wtt,120,25943928,29444648,511235816,Win,WgZ,63303939,Wh3,100310397]⟩,⟨[Yd,Zx,Qa,Qb,Qh,Qf,Qg,Qi,Qt,VR,Qe,QU,Ww,Xr,Qum,QCq,XEZ,QbU],[3,(-31586436),146296617,210389823,669198681,XSh,VD,25818774,225111831,ZXX,60,14722324,242708521,704721,ZkY,50110311,ZBF,56609892]⟩,⟨[Yb,Zx,Qk,Qh,Qf,Qg,Qt,Qc,Qe,Qev,Zb,XS,QA,ZB,QeK,Waw,Qd,Xr],[12,(-146181308),281668958,1916505896,170302290,Vk,797172228,45278292,240,769982336,(-760288828),359047240,207185690,760288828,51748512,181469711,71194032,2818884]⟩,⟨[Yb,Zx,Qk,Qp,Qh,Qf,Qg,Qt,Qc,Qe,Wq,Qev,Zb,XS,ZB,QeK,Wax,Ql],[6,(-82838923),285864462,165748552,875378672,64432576,QaY,Zpa,Wtt,120,Win,550739720,(-463018690),179523620,463018690,Wh3,121812709,WgZ]⟩,⟨[Yb,Zx,Qk,Qp,Qh,Qf,Qg,Qt,Qc,Qe,Wg,Qev,Zb,XS,ZB,Q2z,Qa8,Qd],[6,(-71427114),285864462,165748552,875378672,64432576,QaY,Zpa,Wtt,120,WgZ,550739720,(-463018690),179523620,463018690,Wh3,121812709,Win]⟩,⟨[Yb,Zx,Qa,Qk,Qp,Qh,Qf,Qg,Qt,Qc,Qe,Wq,Wg,Qev,Zb,ZB,ZN,Qlq],[2,(-9181627),179523620,59383430,150995448,303761132,9509284,VO,132862038,WZn,40,W4w,469814,159643424,(-142371322),142371322,Zcv,28635995]⟩,⟨[Yb,Zx,Qa,Qk,Qh,Qf,Qg,Qi,Qt,Qc,Qe,Qev,Zb,ZB,Qbj,Qqa,Qd,Xr],[2,(-18755374),28528172,59383430,303761132,9509284,VO,150995448,283857486,WZn,40,159643424,(-142371322),142371322,Zcv,28635995,W4w,469814]⟩,⟨[Yb,Zx,Qa,Qk,Qh,Qg,Qs,Qc,Qe,Wq,Qev,Zb,ZB,Qcp,QhE,Ql,Qj0,Qr],[2,(-21239024),320,78401998,313270416,9933568981,XaM,WZn,40,W4w,188171276,(-156635248),156635248,Zcv,31013316,469814,23773210,264838918]⟩,⟨[Yb,Zx,Qa,Qb,Qh,Qf,Qg,Qt,Qc,Qe,Wq,Zb,ZB,Qcp,QhE,Ql,QfG,Qr],[6,265582661,423378230,141136558,751639972,188171276,QaY,Zpa,Wtt,120,Win,(-187648830),187648830,Wh3,45997129,WgZ,399108560,772273192]⟩,⟨[Yb,Zx,Qa,Qb,Qg,Qi,Qt,QgT,Qe,Wq,Zb,ZB,Qd5,Qcp,QhE,Ql,QfG,X4],[1,126436295,117518763,39116605,Xt,222623648,289054667,3773191,20,5932836,39158782,39158822,137093983,4312376,(-4072743),234907,183907405,78317604]⟩,⟨[Yb,Zx,Qa,Qb,Qh,Qg,QV,QgT,Qe,Wg,QA,QfH,X6,Qd5,Qay,QbW,Qd,QE5],[6,(-303419708),102344916,Xa6,1613872162,QaY,132862038,Wtt,120,WgZ,635319423,60898413,44287346,419102782,Wh3,(XNj),Win,441558972]⟩,⟨[Yb,Zx,Qa,Qb,Qg,Qs,QgT,Qe,Wg,Zb,Qd5,Qay,QbW,Qd,Qr,QiA,Z4,QwM],[2,503253000,391672814,XXi,9933568981,XaM,WZn,40,469814,ZIa,744093830,Zcv,(-47304308),W4w,891379910,759403030,313270576,ZIa]⟩,⟨[Yb,Zx,Qb,Qh,Qg,Qs,QgT,Qe,Wg,Zb,X6,Qay,QbW,Qd,Qr,Zh,Qy0,QaK],[4,(-481681660),469736996,1233693423,19867137962,132862038,15092764,80,939628,626540992,372046915,17249504,(-94608616),23731344,1782759820,332795117,489599753,XBK]⟩,⟨[Yb,Zx,Qa,Qb,Qg,Qi,Qt,QgT,Qe,Wg,Zb,QA,Qd5,Qay,QbW,Qd,X4,Vg],[3,441608924,430873933,352302747,VD,511235656,710528713,ZXX,60,704721,313270456,156635288,802870169,ZBF,(-70956462),ZkY,313270456,669198681]⟩,⟨[Yb,Zx,Qa,Qb,Qh,Qg,QV,QgT,Qe,Wq,Wg,QA,QfH,X6,Qd5,QpL,Qkf,QE5],[6,(-306238592),102344916,Xa6,1613872162,QaY,132862038,Wtt,120,Win,WgZ,635319423,60898413,44287346,419102782,Wh3,(XNj),441558972]⟩,⟨[Yb,Zx,Qa,Qb,Qg,Qs,QgT,Qe,Wq,Wg,Zb,Qd5,QpL,Qkf,Qr,QiA,QwM,Z4],[2,502313372,391672814,XXi,9933568981,XaM,WZn,40,W4w,469814,ZIa,744093830,Zcv,(-47304308),891379910,759403030,ZIa,313270576]⟩,⟨[Yb,Zx,Qa,Qb,Qh,Qg,Qs,QgT,Qe,Wq,Wg,Zb,X6,Qd5,QpL,Qkf,Qr,Qy0],[6,(-11865944),35913897,Xa6,958695847,29800706943,ZE4,Wtt,120,Win,WgZ,939811488,379701515,XBK,Wh3,(XNj),2674139730,ZE4]⟩,⟨[Yb,Zx,Qa,Qb,Qp,Qg,Qt,QgT,Qe,Wq,Wg,Zb,QA,Qd5,QpL,Qkf,X4,Vg],[3,440199482,942109589,352302747,511235656,VD,ZE4,ZXX,60,ZkY,704721,313270456,156635288,802870169,ZBF,(-70956462),313270456,669198681]⟩,⟨[Yb,Zx,Qa,Qp,Qh,Qf,Qg,Qt,Qe,Wq,Wg,Zb,QA,ZB,Ql8,Qem,Qbj,QJB],[7,(-58687066),628332670,290950348,1181930822,62974209,QYf,465017133,140,41529852,1644349,(-379532767),148458575,379532767,(-347630601),(-26412337),30186632,55688410]⟩,⟨[Yb,Zx,Qa,Qp,Qh,Qf,Qg,Qt,Qe,Wg,Zb,QA,ZB,Ql8,Qem,Qbj,QEI,Qd],[7,(-44528508),628332670,290950348,1181930822,62974209,QYf,465017133,140,1644349,(-379532767),148458575,379532767,(-347630601),(-26412337),30186632,55688410,41529852]⟩,⟨[Yb,Zx,Qb,QR,Qh,Qg,QV,Qe,Wq,Wg,Zb,QfH,X6,Ql8,Qem,Qbj,Qha,Qr],[3,(-9026318),352302747,51172458,461390975,VD,XaM,60,ZkY,704721,290336259,35913897,135979912,356737715,(-11319573),ZBF,70956462,1270638846]⟩,⟨[Yb,Zx,Qa,Qb,Qh,Qg,Qs,Qe,Wq,Wg,Zb,QA,Ql8,Qem,Qbj,Qha,QY,X4],[6,(-18052636),415615412,Xa6,1338397362,29800706943,ZE4,120,Win,WgZ,180408458,759403030,XBK,(-22639146),Wh3,XSh,(-363472390),180408458]⟩,⟨[Yb,Zx,Qa,Qp,Qh,Qf,Qg,Qt,Qe,Wq,Wg,Zb,QA,ZB,QA5,Qi1,Qbj,QRS],[21,(-137324610),1884998010,872851044,3545792466,188922627,VeY,1395051399,420,124589556,4933047,(-1138598301),445375725,1138598301,(-1016479466),26412337,90559896,167065230]⟩]
private theorem YR:FQ.allOk 17 Je=true:=by decide +kernel
private abbrev Jf:List FQ.C:=[⟨[Yb,Zx,Qa,Qb,Qh,Qf,Qg,Qt,Qe,Zb,QA,X6,ZB,QA5,Qi1,Qbj,Qd,Xr],[6,(-28509138),320358099,222104943,1139073962,85151145,QaY,Zpa,120,(-196728612),285062556,648697,198674703,(-35847116),WZn,Wh3,Win,WgZ]⟩,⟨[Yb,Zx,Qa,Qb,Qh,Qf,Qg,Qt,QgT,Qe,Wq,Wg,Zb,QA,X6,QA5,Qbj,QLn],[12,(-181680063),640716198,1238908698,2543047528,170302290,Vk,797172228,45278292,240,71194032,2818884,401241588,967474518,133747196,972811420,51748512,198674703]⟩,⟨[Yb,Zx,Qa,Qb,Qh,Qf,Qg,Qt,Qe,Wq,Wg,Zb,QA,X6,ZB,XeR,Qow,Qbj],[6,(-57535324),320358099,222104943,1139073962,85151145,QaY,Zpa,120,Win,WgZ,(-196728612),285062556,648697,198674703,20754352,Wtt,Wh3]⟩]
private theorem YZ:FQ.allOk 17 Jf=true:=by decide +kernel
private abbrev Y4:List FQ.C:=[⟨[Ya,Zx,Qb,Qp,Z1,Qh,Qf,Qg,Qi,Qt,Qc,Qe,Wq,Wg,Q2o,QcJ,QuS,.le ZU (.mulr QT (-9))],[4,(-87273639),680948132,18713360,1044131608,1087177264,325061448,Zlj,2434580144,2453294220,Wpc,80,WeA,WcJ,WdC,Wvf,343775524,69993867]⟩,⟨[Ya,Zx,Qb,Qp,Z1,Qh,Qf,Qg,WK,Qc,Qe,Wq,Wg,QjK,Q2o,QcJ,QuS,Qr],[1,(-4319943),100243166,4678340,46372782,271794316,151259229,4724311064,4678519,17637834,20,21392695,407122,139987734,9455071,137844468,155937748,333348087]⟩,⟨[Ya,Zx,Qa,Qb,Qp,Qf,Qg,Qt,Qaa,QdP,Qe,Wq,Wg,Qdh,Q2o,QcJ,QuS,.le (.mulr QT (-8)) ZU,X4],[12,(-1013453884),6388745792,998712788,3183354080,WUC,Z9S,56142228,1055786590,Z3d,240,ZGW,ZK9,3261531792,ZAV,598347026,925499568,51051301,1055786590]⟩,⟨[Ya,Zx,Qa,Qb,Qh,Qf,Qg,Qi,Qt,Qaa,QdP,Qe,Wq,Wg,XY,Qdh,Q2o,QcJ,QBa],[2,(-56315547),507820045,149435031,77463208,250371132,XcR,462490612,471847650,154249928,Z6J,40,Z71,814244,103198627,362926797,Z2j,121439008,154249928]⟩,⟨[Ya,Zx,Qb,Qh,Qf,Qg,Qi,Qt,Qc,Qe,Wq,QjK,Qdh,Qd0,QeK,Ql,QcJ,QuS],[12,(-124549317),998712788,3205391712,WUC,Z9S,3183354080,3239496308,Z3d,240,ZGW,1975983056,56140080,Z5h,ZAV,ZK9,Z1b,2019318100]⟩,⟨[Ya,Zx,Qa,Qb,Qp,Qf,Qg,Qt,Qaa,Qc,Qe,Wq,XY,Qdh,Qd0,QeK,Ql,QcJ,QBa],[4,(-43065867),2155373104,358695436,1164282720,226165100,Zlj,Z2a,343775524,Wpc,80,WeA,421149044,666028220,83548165,WdC,WcJ,207602348,343775524]⟩,⟨[Ya,Zx,Qb,Qh,Qg,Qi,Qt,Qc,Qe,Wq,Wg,XY,Qdh,Qd0,QeK,XeC,QcJ,QuS],[4,(-107953329),501180592,563634916,Zlj,1734223344,1752937420,Wpc,80,WeA,WcJ,504828988,18713360,12305587,WdC,322108360,Wvf,504829704]⟩,⟨[Ya,Zx,Qa,Qb,Qp,Qf,Qg,Qt,Qaa,Qc,Qe,Wq,Wg,XY,Qdh,Qd0,QeK,QcJ,QBa],[4,(-39808891),2155373104,358695436,1164282720,226165100,Zlj,Z2a,343775524,Wpc,80,WeA,WcJ,421149044,666028220,83548165,WdC,207602348,343775524]⟩,⟨[Ya,Zx,Qb,Qp,Qh,Qf,Qg,Qi,Qt,Qc,Qe,Wg,QjK,Qa8,Q2z,Qd,QcJ,QuS],[12,(-478682110),998712788,56140080,3261531792,WUC,Z9S,3127214000,3183356228,Z3d,240,ZK9,2088263216,Z5h,ZAV,ZGW,Z1b,2075458180]⟩,⟨[Ya,Zx,Qa,Qb,Qp,Qf,Qg,Qt,Qaa,QdP,Qe,Wg,XY,Qdh,Qa8,Q2z,Qd,QcJ,QBa],[2,(-42370511),1086505469,188166635,617417028,95444716,XcR,WZ2,154249928,Z6J,40,814244,219393439,324195193,37364624,Z2j,Z71,121439008,154249928]⟩,⟨[Ya,Zx,Qb,Qh,Qf,Qg,Qi,Qt,Qc,Qe,Wq,Wg,QjK,Qdh,QGu,ZvD,QcJ,QuS],[12,(-216880991),998712788,3205391712,WUC,Z9S,3183354080,3239496308,Z3d,240,ZGW,ZK9,1975983056,56140080,51051301,ZAV,Z1b,2019318100]⟩,⟨[Ya,Zx,Qa,Qb,Qp,Qh,Qf,Qg,Qt,Qaa,Qc,Qe,Wq,Wg,XY,Qdh,ZvD,QcJ,QBa],[2,(-34860789),987948491,149435031,462490612,59825374,232733298,XcR,WZ2,171887762,Z6J,40,Z71,814244,120836461,362926797,Z2j,103801174,171887762]⟩,⟨[Ya,Zx,Qb,Qp,Qh,Qg,Qi,Qt,Qc,Qe,Wq,Wg,QjK,XY,Yw,Qay,QcJ,QuS],[4,(-45592666),501180592,18713360,582348276,Zlj,1715509984,1734224060,Wpc,80,WeA,WcJ,359535080,504828988,12305587,WdC,Wvf,523543064]⟩,⟨[Ya,Zx,Qa,Qb,Qp,Qg,Qt,Qaa,Qc,Qe,Wq,Wg,Qq,XY,Qdh,Yw,Qay,QcJ,QBa],[8,(-75425776),4649993858,830473422,2554730540,37794488512,37428152,687551048,141102672,160,171141560,3256976,226165100,1181545738,1218973890,110555055,75640568,415204696,687551048]⟩,⟨[Ya,Zx,Qa,Qb,Qh,Qg,Qi,Qt,QdP,Qe,Wq,Wg,ZJ,XY,QwK,QeK,QcJ,QuS],[4,(-53289619),841459472,716223800,797391484,Zlj,2594396176,2613110252,Wpc,80,WeA,WcJ,860172832,289785780,95216017,WdC,Wvf,308499856]⟩,⟨[Ya,Zx,Qa,Qb,Qh,Qg,Qi,Qt,Qaa,Qc,Qe,Wq,Wg,QjK,ZJ,XY,Qdh,QeK,QBa],[2,(-185732711),840709485,262895883,54013780,XcR,916334020,925691058,XYU,Z6J,40,Z71,814244,207602348,324911284,240108907,249465945,Z2j,XYU]⟩,⟨[Ya,Zx,Qb,Q6,Qf,Qg,Qi,Wm,QdP,Qe,Qy,Qis,QmQ,Qvg,QiD,QcJ,Qr,XN],[2,(-46),265291599,9356680,237713191,XcR,524874914,534231952,Z6J,40,(-4791432),Z71,814244,Z2j,308499856,XYU,935273922,296518403]⟩,⟨[Ya,Zx,Qb,Qh,Qf,Qg,Wm,QdP,Qe,QU,Qis,QmQ,Qvg,QiD,QcJ,Qr,Qad,VZ],[6,(-138),Zcd,1054541260,WZc,WVN,Zni,W37,120,520083482,WIt,WVg,WYp,925499568,Zcl,696739246,692256681,548153522]⟩,⟨[Ya,Zx,Qb,Qh,Q6,Qf,Qg,Wm,QdP,Qe,QU,Qis,QmQ,Qvg,QiD,QcJ,Qr,XM],[6,(-138),Zcd,593036806,1009657976,WZc,WVN,Zni,W37,120,Z5h,WIt,WVg,WYp,925499568,Zcl,1619748154,692256681]⟩,⟨[Ya,Zx,Qa,Qb,Qh,Qf,Qg,Wm,Qaa,QdP,Qe,QU,Ww,Qis,QmQ,Qvg,QiD,X4,QaB],[6,(-138),2346390297,Zcd,1602694782,WZc,WVN,Zni,Zcl,W37,120,Z5h,809874077,WIt,WVg,WYp,925499568,Zcl,1853917515]⟩,⟨[Ya,Zx,Qa,Qh,Qf,Qg,Qt,Qaa,Qc,Qe,QjK,Qbq,QA,Qi7,ZB,QeK,Waw,Qd,Xr],[24,(-1277237440),6067283772,4005438668,2759012244,Vfi,112284456,X0L,423308016,480,4010068816,(Vd8),Xnh,879102298,1638522618,XWQ,758113989,Xy8,9770928]⟩,⟨[Ya,Zx,Qa,Qk,Qh,Qf,Qg,Qt,Qaa,Qc,Qe,Wq,QjK,Qbq,Qi7,ZB,QeK,Wax,Ql],[12,(-1343240105),1800867804,Xnh,1591794640,1379506122,Z9S,56142228,Z1b,Z3d,240,ZGW,3648733184,(-2387515560),234088802,1435648350,ZAV,687250515,ZK9]⟩,⟨[Ya,Zx,Qa,Qh,Qf,Qg,Qt,Qaa,Qc,Qe,Wg,QjK,Qbq,QA,Qi7,ZB,Q2z,Qa8,Qd],[24,(-432003646),6067283772,4005438668,2759012244,Vfi,112284456,X0L,423308016,480,9770928,4010068816,(Vd8),Xnh,879102298,1638522618,XWQ,758113989,Xy8]⟩]
private theorem YO:FQ.allOk 18 Y4=true:=by decide +kernel
private abbrev Y5:List FQ.C:=[⟨[Ya,Zx,Qa,Qk,Qh,Qf,Qg,Qt,Qaa,Qc,Qe,Wq,Wg,QjK,Qbq,Qi7,ZB,ZN,Qlq],[12,(-639733259),1800867804,Xnh,1591794640,1379506122,Z9S,56142228,Z1b,Z3d,240,ZGW,ZK9,3648733184,(-2387515560),234088802,1435648350,ZAV,687250515]⟩,⟨[Ya,Zx,Qa,Qh,Qf,Qg,Qt,Qaa,Qc,Qe,QjK,Qbq,QA,Qi7,ZB,Qbj,Qqa,Qd,Xr],[24,(-287076820),6067283772,4005438668,2759012244,Vfi,112284456,X0L,423308016,480,4010068816,(Vd8),Xnh,879102298,1638522618,XWQ,758113989,Xy8,9770928]⟩,⟨[Ya,Zx,Qa,Qk,Qj,Qh,Qg,Qs,Qaa,Qc,Qe,Wq,QjK,Qbq,ZB,Qcp,QhE,Ql,QqN],[20,(-4310049),3064,5290155548,1779140036,275784596,XDJ,Xym,223623688,Z6K,400,Z72,7329695584,(-5383725412),5160101724,Z2k,1379506327,8142440,2533265672]⟩,⟨[Ya,Zx,Qa,Qk,Qj,Qh,Qf,Qg,Qs,Qaa,Qc,Qe,Wq,QjK,Qbq,Qcp,QhE,Ql,Qxu],[20,(-4310049),5160104788,130053824,1779140036,5435886320,5160101724,XDJ,Xym,5383725412,Z6K,400,Z72,7329695584,(-5383725412),Z2k,1379506327,8142440,2626836052]⟩,⟨[Ya,Zx,Qa,Qb,Qp,Qh,Qf,Qg,Qt,Qaa,Qc,Qe,Wq,QjK,Qbq,Qcp,QhE,Ql,QfG],[12,1836199207,5202672180,447334916,977842592,634695740,2570693824,Z9S,56142228,Z1b,Z3d,240,ZGW,1245614088,(-1654133616),ZAV,565020191,ZK9,2626836052]⟩,⟨[Ya,Zx,Qa,Qb,Qh,Qg,Qs,Qaa,QdP,Qe,Wg,QA,QfX,Qi7,QiD,Qay,QbW,Qd,QE5],[20,(-2363663454),2756892940,X4K,5909911708,XDJ,Xym,2756889360,Z6K,400,8142440,4715316715,1076252609,918963120,3714156516,Z2k,(XM7),Z72,3545493726]⟩,⟨[Ya,Zx,Qa,Qb,Qg,Qs,Qaa,QdP,Qe,Wg,Qbq,QA,Qi7,QiD,Qay,QbW,Qd,QqN,Zv],[8,(-388),2027106443,2012019160,37775774436,Z2a,178406477,141102672,160,3256976,2152505218,1886126686,776970565,2431127600,75640568,(-480217814),171141560,924349267,1397383963]⟩,⟨[Ya,Zx,Qa,Qb,Qg,Qs,QdP,Qe,Wg,Qbq,QiD,Qay,QbW,Qd,Qr,QiA,QqN,Z4,QwM],[4,3440067622,3122072412,ZhW,Z2g,WZ2,Wpc,80,WcJ,WUC,4655631616,WdC,(XkF),WeA,3772253372,5160101724,Wvf,4072924460,WUC]⟩,⟨[Ya,Zx,Qa,Qb,Qh,Qg,Qs,QdP,Qe,Wg,Qbq,Qi7,QiD,Qay,QbW,Qd,Qr,QqN,Qy0],[4,(-194),542021550,ZhW,227160310,Z2g,WZ2,Wpc,80,WcJ,WUC,860016954,Xm5,WdC,(XkF),WeA,3772253372,Wvf,560734910]⟩,⟨[Ya,Zx,Qb,Qh,Qg,Qs,QdP,Qe,Wg,QA,QfX,QiD,Qay,QbW,Qd,QiA,QqN,XM],[20,1312189026,X4K,1315096108,XDJ,Xym,Z6K,400,8142440,4715316715,1076252609,7390008996,Z2k,(XM7),Z72,1968284994,2756889360,5513782300]⟩,⟨[Ya,Zx,Qb,Qh,Qg,Qs,Qaa,QdP,Qe,Wg,QfX,Qi7,QiD,Qay,QbW,Qd,Qr,Qxu,QaK],[60,(-6801802006),15090143700,8880679592,283318308270,140355570,16541346900,1058270040,1200,24427320,6057947856,5513782300,11431657904,567304260,(-3601633605),1283561700,56583800580,8270678820,10202698644]⟩,⟨[Ya,Zx,Qa,Qb,Qg,Qs,Qaa,QdP,Qe,Wg,Qbq,Qi7,QiD,Qay,QbW,Qd,Qr,Vg,Zv],[12,37427570,1654135764,3018028740,56663661654,Zni,Z1b,Z3d,240,ZK9,6057947856,2570693824,3684119552,ZAV,(-720326721),ZGW,11316760116,56142228,634695740]⟩,⟨[Ya,Zx,Qa,Qb,Qg,Qs,Qaa,QdP,Qe,Wg,QfX,Qi7,QiD,Qay,QbW,Qd,Qr,Vg,Z4],[20,1408589918,2756892940,X4K,XDJ,Xym,2756889360,Z6K,400,8142440,WUC,918963120,7486409888,Z2k,(XM7),Z72,18861266860,2112886332,1634595036]⟩,⟨[Ya,Zx,Qa,Qb,Qh,Qg,Qt,Qaa,QdP,Qe,Wg,QfX,Qi7,QiD,Qay,QbW,Qd,Qr,.le WxR Q0],[20,(-970),1700449774,X4K,126143574,94486221280,93570380,2756889360,Z6K,400,8142440,WUC,1271110842,6077819000,Z2k,(XM7),Z72,18767696480,1056443166]⟩,⟨[Ya,Zx,Qa,Qb,Qh,Qg,Qs,Qaa,QdP,Qe,Wg,QfX,Qi7,QiD,Qay,QbW,Qd,Qr,.le WQ1 WbY],[20,(-970),1700449774,X4K,126143574,XDJ,Xym,3813332526,Z6K,400,8142440,WUC,1271110842,6077819000,Z2k,(XM7),Z72,18861266860,1056443166]⟩,⟨[Ya,Zx,Qa,Qb,Qh,Qg,Qs,Qaa,QdP,Qe,Wg,Qbq,QA,QiD,Qay,QbW,Qd,QY,X4],[4,(-194),1402038504,ZhW,1087177264,Z2g,WZ2,Wvf,Wpc,80,WcJ,299282044,1720033908,Xm5,WdC,(XkF),WeA,(-3107882260),850659916]⟩,⟨[Ya,Zx,Qa,Qb,Qh,Qg,Qs,Qaa,QdP,Qe,Wq,Wg,QA,QfX,Qi7,QiD,QpL,Qkf,QE5],[20,(-2379948409),2756892940,X4K,5909911708,XDJ,Xym,2756889360,Z6K,400,Z72,8142440,4715316715,1076252609,918963120,3714156516,Z2k,(XM7),3545493726]⟩,⟨[Ya,Zx,Qa,Qb,Qg,Qs,Qaa,QdP,Qe,Wq,Wg,Qbq,Qi7,QiD,QpL,Qkf,Qr,QiA,QqN],[4,178471063,678317736,ZhW,Z2g,WZ2,424438724,Wpc,80,WeA,WcJ,WUC,814584892,1397292048,WdC,(XkF),3772253372,272592372,126939148]⟩,⟨[Ya,Zx,Qa,Qb,Qh,Qg,Qs,Qaa,QdP,Qe,Wq,Wg,Qbq,Qi7,QiD,QpL,Qkf,Qr,Qxu],[4,(-3257185),542021550,ZhW,227160310,Z2g,WZ2,560734910,Wpc,80,WeA,WcJ,WUC,860016954,Xm5,WdC,(XkF),3772253372,WZ2]⟩,⟨[Ya,Zx,Qa,Qb,Qh,Qg,Qs,Qaa,QdP,Qe,Wq,Wg,Qbq,QA,QiD,QpL,Qkf,QY,X4],[4,(-3257185),1402038504,ZhW,1087177264,Z2g,WZ2,Wvf,Wpc,80,WeA,WcJ,299282044,1720033908,Xm5,WdC,(XkF),(-3107882260),850659916]⟩,⟨[Ya,Zx,Qa,Qb,Qh,Qg,Qi,Qt,Qaa,QdP,Qe,Wq,Wg,QA,QfX,Qi7,QiD,QeK,Qza],[4,(-92084956),551378588,ZhW,236517348,Zlj,2344948408,2363662484,Wvf,Wpc,80,WeA,WcJ,352147722,333433646,183792624,Xm5,WdC,240108907]⟩,⟨[Ya,Zx,Qa,Qh,Qf,Qg,Qt,Qaa,Qe,Wq,Wg,Qbq,QA,Qi7,ZB,QqE,QlX,Qbj,QJB],[24,(-829996115),6067283772,4005438668,2759012244,Vfi,112284456,X0L,480,Xy8,9770928,(Vd8),Xnh,879102298,1638522618,(-4433376832),(-423308016),XWQ,758113989]⟩,⟨[Ya,Zx,Qa,Qb,Qh,Qf,Qg,Qt,Qaa,Qe,Wg,QA,Qi7,ZB,QqE,QlX,Qbj,QEI,Qd],[4,(-33398830),1011213962,384913826,795877720,459835374,Zlj,Z2a,Wvf,80,WcJ,397919260,210669354,80630190,(-225677704),(-70551336),WdC,30123875,WeA]⟩,⟨[Ya,Zx,Qa,Qb,QR,Qh,Qg,QV,Qaa,Qe,Wq,Wg,Qbq,Qi7,QqE,QlX,Qbj,Qha,Qr],[12,(-23345307),1626064650,3018028740,WZ2,681480930,Z9S,Z2a,Z1b,240,ZGW,ZK9,6057947856,2580050862,3646691400,(-211654008),ZAV,WZc,11298046040]⟩,⟨[Ya,Zx,Qa,Qb,Qh,Qg,Qs,Qaa,Qe,Wq,Wg,QA,QfX,QqE,QlX,Qbj,Qha,QY,X4],[4,(-7781769),1102756460,ZhW,787895220,Z2g,WZ2,Wvf,80,WeA,WcJ,1271110842,149641022,Xm5,(-70551336),WdC,240108907,(-1312189996),Wvf]⟩,⟨[Ya,Zx,Qa,Qh,Qf,Qg,Qt,Qaa,Qe,Wq,Wg,Qbq,QA,Qi7,ZB,QHM,QCr,Qbj,QRS],[24,(-291380997),6067283772,4005438668,2759012244,Vfi,112284456,X0L,480,Xy8,9770928,(Vd8),Xnh,879102298,1638522618,(-4292274160),141102672,XWQ,758113989]⟩,⟨[Ya,Zx,Qa,Qk,Qh,Qf,Qg,Qs,Qaa,Qe,Qbq,Qi7,ZB,QHM,QCr,Qbj,Qie,Qd,Xr],[24,(-56462616),3573664494,2507654835,3192946318,2773047801,113327323308,56142228,X0L,480,(-4859244462),444785009,2885332257,(-7654528016),141102672,XWQ,1388536587,Xy8,9770928]⟩,⟨[Ya,Zx,Qa,Qb,Qp,Qh,Qg,Qt,Qaa,QdP,Qe,Wq,Wg,Qbq,QA,QfX,QHM,Qbj,QLn],[4,(-162320075),2528741748,ZhW,1977363160,236517348,Zlj,Z2a,Wvf,Wpc,80,WeA,WcJ,(-551377872),444044034,425329958,Xm5,WdC,240108907]⟩,⟨[Ya,Zx,Qa,Qb,Qh,Qf,Qg,Qt,Qaa,QdP,Qe,Wq,Wg,QA,QfX,Qi7,ZB,Qow,Qbj],[6,(-78367864),1498746618,740039664,1217915680,671678736,WVN,Zni,Zcl,8301448,120,WIt,WVg,687250515,36148650,291904931,48647985,97525556,WYp]⟩,⟨[Yb,Zx,Qa,Qb,QR,Qh,Qf,Qg,Qi,Qt,Qc,Qe,Qev,QU,QE4,Qzg,Q2Z,Wkc,Qgl],[4,(-160914039),61279224,280519764,284742644,892264908,189217232,ZP,301990896,567714972,15092764,80,319286848,114543980,23731344,939628,46514689,17249504,71185661]⟩,⟨[Yb,Zx,Qa,Qb,QR,Qh,Qf,Qg,Qt,Wm,Qc,Qe,QU,Ww,Qzg,WkF,Qv0,Wa5,Qgl],[12,(-58236258),645471992,841559292,375297660,2659498772,567651696,Vk,779876276,17295952,45278292,240,183988516,780921168,2818884,91005531,71194032,51748512,93824415]⟩,⟨[Yb,Zx,Qa,Qb,QR,Qh,Qf,Qg,Qt,Wm,QgT,Qe,QU,Ww,QE4,Zev,Qvg,Qd5,Qgl],[3,(-54079599),168911459,210389823,71194032,649787771,XSh,VD,179882147,19410910,ZXX,60,38453668,217860675,ZkY,704721,ZBF,33941193,ZkY]⟩]
private theorem YP:FQ.allOk 18 Y5=true:=by decide +kernel
private abbrev Y6:List FQ.C:=[⟨[Yb,Zx,Qa,Qb,QR,Qh,Qf,Qg,Qi,Qt,Qc,Qe,Wq,Wg,Qev,QU,Ww,VmZ,Qgl],[3,(-64822908),104270865,210389823,155245536,669198681,XSh,VD,109870278,309163335,ZXX,60,ZkY,704721,122842242,66470836,97185745,ZBF,38811384]⟩,⟨[Yt,Zx,Qb,Qg,Qs,QbJ,QdP,Qe,Wg,Qbq,Qi7,QiD,Qay,QbW,Qd,Qr,QiA,QqN,XM],[10,1263182696,1174342490,49667844905,332155095,626540752,37731910,200,2349070,1566352480,313270576,2467386846,43123760,(-236521540),59328360,4456899550,1917391694,626540752,1018552342]⟩,⟨[Yt,Zx,Qa,Qb,Qh,Qg,Qs,Qaa,QdP,Qe,Wg,Qbq,Qi7,QiD,Qay,QbW,Qd,Qr,Qxu],[6,(-9047060),35913897,Xa6,958695847,29800706943,ZE4,ZE4,Wtt,120,WgZ,939811488,379701515,XBK,Wh3,(XNj),Win,2674139730,ZE4]⟩,⟨[Yt,Zx,Qb,Qp,Qh,Qg,Qs,Qaa,QdP,Qe,Wq,Wg,QfX,Qi7,QiD,QpL,Qkf,Qr,Qxu],[30,(-59329720),3523027470,290336259,4323573491,149003534715,996465285,1466371029,113195730,600,177985080,7047210,939811488,488790343,3567377150,129371280,(-709564620),13080362391,1466371029]⟩]
private theorem YW:FQ.allOk 18 Y6=true:=by decide +kernel
private abbrev Y7:List FQ.C:=[⟨[Ya,Zx,Qa,Qb,Qh,Qf,Qg,Qi,Wm,Qaa,Qc,Qe,QjK,QU,Ww,Qyv,Qun,WxB,Wkc,Wkk],[6,(-129945480),492472782,Zcd,575844075,WZc,WVN,1026850707,1054921821,Zcl,W37,120,622807044,565020191,258496205,WIt,WVg,75967800,WYp,206766702]⟩,⟨[Ya,Zx,Qb,Qp,Qh,Qf,Qg,Qi,Qt,Qc,Qe,QjK,QU,Qyv,Qun,WxB,Wkc,QcJ,QpQ],[6,(-239172201),Zcd,317401295,1630765896,WZc,WVN,1274275745,1302346859,W37,120,1044131608,Z5h,WIt,WVg,388065643,WYp,Zcl,518864545]⟩,⟨[Ya,Zx,Qa,Qb,Qh,Q6,Qf,Qg,Wm,Qaa,Qc,Qe,QjK,QU,Ww,Qyv,Qun,WFW,Wa5,Wkk],[6,(-451090662),1519323489,Zcd,575844075,1026850707,WZc,WVN,Zni,Zcl,W37,120,622807044,565020191,258496205,WIt,WVg,75967800,WYp,206766702]⟩,⟨[Ya,Zx,Qa,Qb,Qp,Qh,Qf,Qg,Qt,Qc,Qe,QjK,QU,Qun,WFW,Qv0,Wa5,QcJ,QpQ],[6,(-376575710),1274275745,Zcd,1591677040,1630765896,WZc,WVN,Zni,W37,120,1044131608,Z5h,WVg,516421813,WIt,WYp,Zcl,518864545]⟩,⟨[Ya,Zx,Qa,Qb,Qh,Q6,Qf,Qg,Wm,Qaa,QdP,Qe,QU,Ww,Xr,Qyv,Qvg,QiD,QcJ,Wkk],[6,(-375297720),1205681361,Zcd,889486203,713208579,WZc,WVN,Zni,Xy8,W37,120,460472815,467590957,WVg,WIt,WYp,(-101349792),313642128,WIt]⟩,⟨[Ya,Zx,Qa,Qb,Qp,Qh,Qf,Qg,Qt,Qc,Qe,QjK,QU,Qyv,Qun,XfA,Qvg,QcJ,QpQ],[6,(-257266879),1274275745,Zcd,1591677040,1630765896,WZc,WVN,Zni,W37,120,1044131608,Z5h,WIt,WVg,388065643,WYp,Zcl,518864545]⟩,⟨[Ya,Zx,Qa,Qb,QR,Qh,Qf,Qg,Qt,Qaa,Qc,Qe,Wq,Wg,QjK,QU,Ww,XE0,QcJ,Wkk],[6,(-26770740),478437225,Zcd,461327841,1630765896,WZc,WVN,Zni,219437271,W37,120,WIt,WVg,330203652,516252959,341995112,WYp,607629537,170191278]⟩,⟨[Ya,Zx,Qa,Qb,Qh,Qf,Qg,Qi,Qt,QdP,Qe,QU,Ww,Xr,Qyv,XeC,XE0,QcJ,QpQ],[6,(-130563264),123232899,Zcd,1630765896,WZc,WVN,710408652,738479766,W37,120,Z5h,440634194,WVg,WIt,268690224,WYp,Zcl,298547448]⟩]
private theorem YT:FQ.allOk 19 Y7=true:=by decide +kernel
end ProximityPrize.SubmissionBinaryLower
namespace ProximityPrize.SubmissionBinaryLower.ube.ubf
set_option autoImplicit false
set_option maxHeartbeats 70000000
set_option maxRecDepth 7200
theorem uDNi:Rules53 .g 64 ⟨1032020498,780518103,-943063343,240108907,545087536,-271794316,-264720081,-137844468,17637834,0,0,5000000000,-171887762,20,21392695,407122,9455071⟩:=by
 constructor
 ·intro k r e w a H c b v i p T u z L xT yT h lev hb0 hz cost
  have A:=h.pay.pole.1
  have B:=h.oddLimit
  have D:=h.q.hc
  have F:=h.q.he.1
  have I:=h.q.hL
  have J:=h.q.hX
  have K:=h.bi
  have M:=h.cz
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  norm_num[ubJ] at lev
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ez,ezr,erz,kz,kwz,az,ar⟩:=h.noG hz
  change Zero45 _ _ _ _ _ at cost
  rcases cost with ⟨t,l,x,y⟩|⟨t,y⟩|⟨t,y⟩|⟨t,y⟩|⟨t,y⟩;exact jnp16 YS 0 K re h.so A D M ezr erz kz kwz t l x y B;exact jnp17 YR 0 lev K h.q.hv.1 h.q.hr F A ut D M I J erz az ar t y B;exact jnp17 YR 1 lev K h.q.hr F h.so A ur D M I J erz az ar t y B;exact jnp17 YR 2 lev K h.q.hr F h.so A ur D M I J erz az ar t y B;exact jnp17 YR 3 lev K h.q.he.2 h.so A ue D M I J ez kz kwz t y B
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hb0 hg ie hw hf hp cost
  have A:=h.pay.pole.1
  have B:=h.oddLimit
  have D:=h.q.he.2
  have F:=h.q.hv.2
  have I:=h.q.hL
  have J:=h.q.hX
  have K:=h.q.hc
  have M:=h.q.hi
  have N:=h.bi
  have Q:=h.cz
  have R:=h.so
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  norm_num[ubJ] at lev
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ef,gr,her,lf⟩:=h.outside hg hw hf
  obtain ⟨qf,fx⟩:=cost
  change Far45 _ _ _ at qf
  rcases qf with ⟨t,y⟩|⟨t,y⟩|⟨t,j,y⟩|⟨t,j,y⟩|⟨t,y⟩
  ·rcases hf with s0|s0
   ·rcases ubV hb0 (by have:=h.q.hH;omega) (-9) with s1|s1
    ·exact jnp18 YO 0 lev N F h.q.hK D R A un uv K Q I J y B s0 s1
    ·rcases h.vCases with s2|⟨s2,s21,s22,s23,s24,s25⟩
     ·exact jnp18 YO 1 lev N F h.q.hK D R A uk K Q I J hg y B s0 s2
     ·have s26:1≤e:=by have:=M;omega
      exact jnp18 YO 2 lev M N F R A uv ya cm Q I J her y B s0 s1 s21
   ·exact jnp18 YO 3 lev M N D R A un uv ya cm Q I J ef her y B s0
  ·rcases h.far1 hg fx t with x|x;rcases hf with s0|s0;exact jnp18 YO 4 lev N D R A un uv K Q I hg her t y x B s0;exact jnp18 YO 5 lev M N F R A uv ya K Q I ef her t y x B s0;rcases hf with s0|s0;exact jnp18 YO 6 lev N D A un uv K Q I J ef her t y x B s0;exact jnp18 YO 7 lev M N F R A uv ya K Q I J ef her t y B s0
  ·rcases (show (4*(k-r+w)=2*H∧0≤L)∨3*H≤4*(k-r+w) by have:=h.q.hH;omega) with ⟨z2,l⟩|z3
   ·have y2: -9*H≤yT:=by exact jnp5 YU 0 z2 y
    rcases hf with s0|s0;exact jnp18 YO 8 lev N F D R A un uv K Q J hg z2 y2 l B s0;exact jnp18 YO 9 lev M N F R A uv ya cm Q J ef her z2 y2 l B s0
   ·rcases hf with s0|s0;exact jnp18 YO 10 lev N D R A un uv K Q I J hg her z3 y B s0;exact jnp18 YO 11 lev M N F D R A uv ya K Q I J ef her y B s0
  ·rcases hf with s0|s0;exact jnp18 YO 12 lev N F D A un uv K Q I J hg ef j y B s0;exact jnp18 YO 13 lev M N F A uv ya K Q I J ie ef her j y B s0
  ·rcases hf with s0|s0;exact jnp18 YO 14 lev M N D A un uv cm Q I J hw ef t y B s0;exact jnp18 YO 15 lev M N D A un uv ya K Q I J hg hw ef her y s0
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hg ie hk hs hv hL hX cost
  have A:=h.pay.pole.1
  have B:=h.oddLimit
  have D:=h.q.he.2
  have F:=h.q.hi
  have I:=h.bi
  have J:=h.so
  have K:=h.cz
  have N:=h.q.hc
  have Q:=h.q.hv.2
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  norm_num[ubJ] at lev
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have rv:2*v≤r:=h.twoV73 hv
  obtain ⟨M,nu,lmu,xmu,nuq,rest,eqn⟩:=cost
  obtain g|g:=h.step hg
  ·specialize eqn g
   simp only[Mode53.spec,ubL,ubM] at eqn
   rcases eqn with ⟨t,y⟩|⟨t,l,x,y⟩|⟨t,l,x,y⟩|⟨l,x,y⟩
   ·rcases nu with s0|s0;exact jnp19 YT 0 lev F I D J A un ue ya N K hg hs rv lmu xmu t y s0;exact jnp19 YT 1 lev I Q D J A un uv N K hg hs lmu xmu t y B s0
   ·rcases nu with s0|s0;exact jnp19 YT 2 lev F I D re J A ue ya N K hg hs rv lmu xmu t y s0;exact jnp19 YT 3 lev F I Q D J A uv N K hg hs xmu t l y B s0
   ·rcases nu with s0|s0;exact jnp19 YT 4 lev F I D re J A ue ya cm K hs rv hX lmu y g B s0;exact jnp19 YT 5 lev F I Q D J A uv N K hg hs lmu xmu t y B s0
   ·rcases h.vCases with s0|⟨s0,s01,s02,s03,s04,s05⟩
    ·obtain s1|s1:=step53 w 0;exact jnp18 YO 16 lev I re J A un ue cm K hk l x y g B s0 s1;obtain s2|s2:=step53 i 0;obtain s3|s3:=h.byR74 0;exact jLb fun O=>FQ.f5 YU 1 h.q.hv.1 D hs s1 s2 s3;exact jnp18 YO 17 lev I D J A ue cm K hs l x y g B s0 s1 s3;exact jnp18 YO 18 lev I D re J A ue cm K hs l x y g B s0 s2
    ·have s06:1≤e:=by have:=F;omega
     have s07:=hv s0
     exact jnp18 YO 19 lev F I D J A ue ya cm K hs rv l x y g s01 s07
  ·have y:=rest (by have:=h.q.hH;omega)
   simp only[Mode53.spec,ubL,ubM] at y
   rcases nu with s0|s0;exact jnp19 YT 6 lev F I h.q.ha D J A uv ya N K h.q.hL h.q.hX hg hs rv y B s0;exact jnp19 YT 7 lev F I D J A un uv cm K hs rv hX lmu g y B s0
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hb0 high cost
  have A:=h.pay.pole.1
  have B:=h.q.he.2
  have D:=h.q.hi
  have F:=h.q.hX
  have I:=h.cz
  have J:=h.q.hL
  have K:=h.bi
  have M:=h.q.hc
  have N:=h.so
  have Q:=h.vCases
  have R:=h.q.hp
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
   ·exact jnp18 YO 20 lev D B N A uv ya M I hg high.eq high.w2 lm la y t l x
   ·exact jnp18 YO 21 lev D h.b0 B N A uv ya M I J hg high.eq lm la y t x
   ·exact jnp18 YO 22 lev D B N A uv ya M I F hg high.eq high.w2 lm la y t l
   ·exact jnp18 YP 0 lev D h.b0 B N A uv ya M I J F hg high.eq lm la y t
   ·exact jnp18 YP 1 lev D B N A uv ya M I hg high.eq high.w2 lm la y t l x
   ·obtain s0|s0:=ubS R (by decide) 22
    ·rcases Q with s1|⟨s1,s11,s12,s13,s14,s15⟩
     ·obtain s2|s2:=ubS (ubj a) (by decide) 0;exact jnp18 YP 2 lev D h.b0 h.q.hv.1 B A ut ya M I J hg high.eq la y t x s2;exact jnp18 YP 3 lev D h.b0 h.q.hv.1 B N A ut ya M I J hg high.eq y t x s2
     ·have s16:1≤e:=by have:=D;omega
      exact jLb fun O=>FQ.f7 YY 0 lev B hg high.eq t s0 s11 s13
    ·exact jnp18 YP 4 lev D K h.q.hv.2 B N A uv ya M I J hg high.eq y t x s0
   ·rcases Q with s0|⟨s0,s01,s02,s03,s04,s05⟩
    ·obtain s1|s1:=ubS R (by decide) 20;exact jnp18 YP 5 lev D K B A ut ya cm I F high.w2 high.w5 lm g y t l s1;obtain s2|s2:=ubS (ubj a) (by decide) 0;obtain s3|s3:=step53 e 0;exact jnp18 YP 6 lev D K A ut ya cm I F high.eq high.w2 lm g y t l s2 s3;obtain s4|s4:=step53 i 0;obtain s5|s5:=step53 a 0;exact jnp18 YP 7 lev D K A ut cm I F high.eq g y t l s0 s1 s2 s3 s5;exact jnp18 YP 8 lev D K B A ut cm I F high.eq lm g y t l s0 s2 s5;exact jnp18 YP 9 lev K B A ut cm I F high.w2 high.w5 g y t l s1 s2 s4;obtain s3|s3:=ubS R (by decide) 21;exact jnp18 YP 10 lev K B A ut ya cm I F high.w5 lm g y t l s0 s2 s3;obtain s4|s4:=ubS (ubj a) (by decide) 2;obtain s5|s5:=step53 a 4;obtain s6|s6:=step53 e 0;exact jnp18 YP 11 lev D K A ut ya cm I F high.eq lm g y t l s0 s3 s6;exact jnp18 YP 12 lev D K A ut ya cm I F high.w5 lm g y t l s0 s3 s6;exact jnp18 YP 13 lev D K B A uv ya cm I F high.w5 lm g y t l s0 s5;exact jnp18 YP 14 lev D K B A ut ya cm I F high.w5 lm g y t l s0 s4
    ·have s06:1≤e:=by have:=D;omega
     exact jnp18 YP 15 lev D K B A ut ya cm I F high.eq high.w2 g y t l s0 s01
   ·rcases se g t with ⟨eq7,y7⟩|ge8
    ·simp only at y7
     rcases Q with s0|⟨s0,s01,s02,s03,s04,s05⟩
     ·obtain s1|s1:=ubS R (by decide) 20;exact jnp18 YP 16 lev D K B A ut ya cm I J F high.w2 high.w5 lm g y7 eq7 s1;obtain s2|s2:=ubS (ubj a) (by decide) 0;exact jnp18 YP 17 lev D K A ut ya cm I J F high.eq lm g y7 eq7 s0 s1 s2;exact jnp18 YP 18 lev D K B A ut ya cm I J F high.eq lm g y7 eq7 s0 s2
     ·have s06:1≤e:=by have:=D;omega
      exact jnp18 YP 19 lev D K B A ut ya cm I J F high.eq high.w2 g y7 eq7 s0 s01
    ·exact jnp18 YP 20 lev D K B A un uv ya cm I J F high.w2 high.w5 lm g y ge8
  ·have y:=rest (by have:=h.q.hH;omega)
   simp only[Mode53.spec,ubL,ubM] at y
   have top:=hb2 g
   rcases top with s0|⟨s0,s02⟩|s0
   ·exact jnp18 YP 21 lev D B N A uv ya I J F high.eq high.w2 lm la g cg y s0
   ·exact jnp18 YP 22 lev D K B N A uv ya I F high.w2 lm la g cg y s0 s02
   ·rcases Q with s1|⟨s1,s11,s12,s13,s14,s15⟩
    ·exact jnp18 YP 23 lev D K h.q.ha B A av ya I J F high.eq lm g cg y s0 s1
    ·have s16:1≤e:=by have:=D;omega
     exact jnp18 YP 24 lev D K B A ut ya I J F high.w2 high.w5 g cg y s0 s1 s11
  ·have y:=rest (by have:=h.q.hH;omega)
   simp only[Mode53.spec,ubL,ubM] at y
   have top:=hb3 g
   rcases top with s0|⟨s0,s02,s03⟩|s0;exact jnp18 YP 25 lev D B N A uv ya I J F high.eq high.w2 lm la g cg y s0;exact jnp18 YP 26 lev D h.b0 B N A ut ya I high.eq lm la g cg y s0 s02 s03;exact jnp18 YP 27 lev D K h.q.hv.2 B A uv ya cm I J F high.eq high.w2 high.w5 g y s0
  ·have y:=rest (by have:=h.q.hH;omega)
   simp only[Mode53.spec,ubL,ubM] at y
   exact jnp18 YP 28 lev D K B N A uv ya cm I J F high.w2 high.w5 lm la cg y
theorem uDNj:Rules53 .g 64 ⟨313270656,195836407,-445689955,94608616,128457651,-223066227,-62026632,0,3773191,0,0,5000000000,-62549610,20,5932836,234907,4312376⟩:=by
 constructor
 ·intro k r e w a H c b v i p T u z L xT yT h lev hb0 hz cost
  have A:=h.pay.pole.1
  have B:=h.q.hi
  have D:=h.q.hc
  have F:=h.q.hL
  have I:=h.q.hX
  have J:=h.bi
  have K:=h.cz
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  norm_num[ubJ] at lev
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ez,ezr,erz,kz,kwz,az,ar⟩:=h.noG hz
  change Zero45 _ _ _ _ _ at cost
  rcases cost with ⟨t,l,x,y⟩|⟨t,y⟩|⟨t,y⟩|⟨t,y⟩|⟨t,y⟩;exact jnp14 Y1 0 B J A un ue D K ezr erz kwz t l x y;exact jnp17 YR 4 B J A un ue yn D K F I ezr erz t y h.oddLimit;exact jnp15 YV 0 lev B J A un D K F I ez ezr erz kwz t y;exact jnp15 YV 1 lev B J A un D K F I ez ezr erz kwz t y;exact jnp15 YV 2 lev B J h.q.he.2 A D K F I ez ezr kz kwz t y
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hb0 hg ie hw hf hp cost
  have A:=h.pay.pole.1
  have B:=h.q.he.2
  have D:=h.q.hL
  have F:=h.q.hi
  have I:=h.q.hX
  have J:=h.bi
  have K:=h.so
  have M:=h.cz
  have N:=h.q.hv.2
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  norm_num[ubJ] at lev
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ef,gr,her,lf⟩:=h.outside hg hw hf
  obtain ⟨qf,fx⟩:=cost
  change Far45 _ _ _ at qf
  rcases qf with ⟨t,y⟩|⟨t,y⟩|⟨t,j,y⟩|⟨t,j,y⟩|⟨t,y⟩
  ·rcases hf with s0|s0;exact jnp16 YS 1 lev J N h.q.hK B K A un uv h.q.hc M D I hg y s0;exact jnp17 YR 5 lev F J h.q.ha B K A un uv h.q.hc M D I hg her y s0
  ·rcases h.far1 hg fx t with x|x;rcases hf with s0|s0;exact jnp16 YS 2 lev F J B K A un uv cm M D ef her y x s0;exact jnp17 YR 6 lev F J N h.q.ha B K A uv h.q.hc M D hg t y x s0;exact jnp16 YS 3 lev F J B K A un uv cm M D I gr t y x
  ·rcases (show (4*(k-r+w)=2*H∧0≤L)∨3*H≤4*(k-r+w) by have:=h.q.hH;omega) with ⟨z2,l⟩|z3
   ·have y2: -9*H≤yT:=by exact jnp5 YU 0 z2 y
    exact jnp16 YS 4 lev F J B K A un uv cm M I ef gr her y2 l
   ·exact jnp16 YS 5 lev F J B K A un uv cm M D I gr her z3 y
  ·exact jnp16 YS 6 lev F J B K A un uv cm M D I ef gr her y
  ·exact jnp16 YS 7 lev F J N B A uv cm M D I ef gr her t y
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hg ie hk hs hv hL hX cost
  have A:=h.pay.pole.1
  have B:=h.q.he.2
  have D:=h.q.hi
  have F:=h.bi
  have I:=h.so
  have J:=h.cz
  have K:=h.q.hc
  have N:=h.q.hv.2
  have Q:=h.q.ha
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  norm_num[ubJ] at lev
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have rv:2*v≤r:=h.twoV73 hv
  obtain ⟨M,nu,lmu,xmu,nuq,rest,eqn⟩:=cost
  obtain g|g:=h.step hg
  ·specialize eqn g
   simp only[Mode53.spec,ubL,ubM] at eqn
   rcases eqn with ⟨t,y⟩|⟨t,l,x,y⟩|⟨t,l,x,y⟩|⟨l,x,y⟩
   ·rcases nu with s0|s0;exact jnp18 YP 29 lev D F Q B I A un uv K J hg hs lmu xmu t y s0;exact jnp17 YR 7 lev F B I A un uv K J hg hs rv lmu xmu t y s0
   ·rcases nu with s0|s0;exact jnp18 YP 30 lev D F Q B I A uv ue K J hs rv xmu t l y s0;exact jnp17 YR 8 lev D F N B I A uv K J hg hs xmu t l y s0
   ·rcases nu with s0|s0;exact jnp18 YP 31 lev D F Q B I A uv ue cm J hs rv lmu x y g s0;exact jnp17 YR 9 lev D F B I A uv K J hg hs rv lmu xmu t y s0
   ·rcases h.vCases with s0|⟨s0,s01,s02,s03,s04,s05⟩
    ·obtain s1|s1:=step53 w 0;exact jnp16 YS 8 lev F re I A un ue cm J hk l x y g s0 s1;obtain s2|s2:=step53 i 0;obtain s3|s3:=h.byR74 0;exact jLb fun O=>FQ.f5 YU 1 h.q.hv.1 B hs s1 s2 s3;exact jnp16 YS 9 lev D F B I A ue cm J hs l x y g s0 s3;exact jnp16 YS 10 lev F B re I A ut cm J hs l x y g s0 s2
    ·have s06:1≤e:=by have:=D;omega
     have s07:=hv s0
     obtain s1|s1:=h.byR74 0;exact jLb fun O=>FQ.f2 YX 0 B s07 s1;obtain s2|s2:=ubS (ubj a) (by decide) 0;obtain s3|s3:=step53 w 0;exact jnp16 YS 11 lev D F N I A uv cm J hk l x y g s1 s3;exact jnp16 YS 12 lev F N B I A ut cm J hs l x y g s03 s3;exact jLb fun O=>FQ.f2 YX 1 ya s01 s2
  ·have y:=rest (by have:=h.q.hH;omega)
   simp only[Mode53.spec,ubL,ubM] at y
   rcases nu with s0|s0;exact jnp18 YW 0 lev D F Q B I A un uv K J h.q.hL h.q.hX hg hs rv y s0;exact jnp17 YR 10 lev D F B I A un uv cm J hs rv hX lmu g y s0
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hb0 high cost
  have A:=h.pay.pole.1
  have B:=h.q.he.2
  have D:=h.q.hi
  have F:=h.q.hX
  have I:=h.cz
  have J:=h.q.hL
  have K:=h.bi
  have M:=h.q.hv.2
  have N:=h.so
  have Q:=h.q.hc
  have R:=h.vCases
  have S:=h.q.hp
  have U:=h.b0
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
   ·exact jnp17 YR 11 lev U B N A uv Q I hg high.eq hw high.w2 la y t l x
   ·exact jnp17 YR 12 lev U M B N A uv Q I J hg high.eq hw la y t x
   ·exact jnp17 YR 13 lev U M B N A uv Q I F hg high.eq hw la y t l
   ·exact jnp17 YR 14 lev D U M B N A uv Q I J F hg high.eq la y t
   ·exact jnp17 YR 15 lev D U B N A un uv Q I hg high.eq la y t l x
   ·obtain s0|s0:=ubS S (by decide) 22
    ·rcases R with s1|⟨s1,s11,s12,s13,s14,s15⟩
     ·exact jnp17 YR 16 lev D U B A ut Q I J hg high.eq la y t x s0 s1
     ·have s16:1≤e:=by have:=D;omega
      exact jLb fun O=>FQ.f7 YY 0 lev B hg high.eq t s0 s11 s13
    ·rcases R with s1|⟨s1,s11,s12,s13,s14,s15⟩
     ·exact jnp17 YR 17 lev D K B N A uv Q I J high.eq la y t x s0 s1
     ·have s16:1≤e:=by have:=D;omega
      exact jnp17 YR 18 lev D K A un uv cm I J high.eq la g y t x s0 s11
   ·rcases R with s0|⟨s0,s01,s02,s03,s04,s05⟩
    ·obtain s1|s1:=ubS S (by decide) 20;exact jnp17 YR 19 lev D K B A av cm I F high.w2 high.w5 lm g y t l s1;obtain s2|s2:=ubS (ubj a) (by decide) 0;obtain s3|s3:=step53 e 0;exact jnp16 YS 13 lev D K A uv cm I F high.w2 high.w5 g y t l s0 s3;obtain s4|s4:=step53 i 0;obtain s5|s5:=step53 a 0;exact jnp17 YR 20 lev D K A ut cm I F high.eq g y t l s0 s1 s3 s5;obtain s6|s6:=ubS S (by decide) 21;exact jnp17 YR 21 lev K B A ut cm I F high.eq lm y t l s0 s4 s5 s6;exact jnp16 YS 14 lev D K B A ut cm I F high.w5 g y t l s0 s6;exact jnp18 YW 1 lev K A ut ay cm I F high.eq lm g y t l s0 s1 s2 s4;exact jnp18 YW 2 lev D K B A ut ya cm I F high.eq lm g y t l s0 s2
    ·have s06:1≤e:=by have:=D;omega
     obtain s1|s1:=ubS S (by decide) 21;exact jnp16 YS 15 lev D K B A ut cm I F high.w2 g y t l s0 s1;exact jnp17 YR 22 lev D K A un uv cm I F high.eq high.w2 g y t l s01 s1
   ·rcases se g t with ⟨eq7,y7⟩|ge8
    ·simp only at y7
     rcases R with s0|⟨s0,s01,s02,s03,s04,s05⟩
     ·obtain s1|s1:=ubS S (by decide) 20;exact jnp17 YR 23 lev D K B A av cm I J F high.w2 high.w5 lm g y7 eq7 s1;obtain s2|s2:=ubS (ubj a) (by decide) 0;obtain s3|s3:=step53 a 0;obtain s4|s4:=step53 e 0;exact jnp16 YS 16 lev D K A uv cm I J F high.w2 high.w5 g y7 eq7 s0 s4;exact jnp17 YR 24 lev D K A ut cm I J F high.eq g y7 eq7 s0 s1 s3 s4;exact jnp17 YR 25 lev D K B A ut cm I J F high.eq lm g y7 eq7 s0 s3;exact jnp18 YW 3 lev K M B A ut ya cm I J F high.w5 lm g y7 eq7 s0 s2
     ·have s06:1≤e:=by have:=D;omega
      obtain s1|s1:=ubS S (by decide) 21;exact jnp16 YS 17 lev D K B A ut cm I J F high.w2 g y7 eq7 s0 s1;exact jnp17 YR 26 lev D K M A uv cm I J F high.eq high.w2 g y7 eq7 s01 s1
    ·exact jnp16 YS 18 lev D K B A un uv cm I J F high.w2 high.w5 g y ge8
  ·have y:=rest (by have:=h.q.hH;omega)
   simp only[Mode53.spec,ubL,ubM] at y
   have top:=hb2 g
   rcases top with s0|⟨s0,s02⟩|s0
   ·exact jnp17 YR 27 lev D M B N A uv I J F high.eq high.w2 la g cg y s0
   ·exact jnp17 YR 28 lev D M B N A uv I F high.eq high.w2 la g cg y s0 s02
   ·rcases R with s1|⟨s1,s11,s12,s13,s14,s15⟩
    ·exact jnp17 YR 29 lev K h.q.ha B A av I J F high.eq high.w5 lm g cg y s0 s1
    ·have s16:1≤e:=by have:=D;omega
     exact jnp17 YR 30 lev D K B A ut I J F high.eq high.w2 g cg y s0 s1 s11
  ·have y:=rest (by have:=h.q.hH;omega)
   simp only[Mode53.spec,ubL,ubM] at y
   have top:=hb3 g
   rcases top with s0|⟨s0,s02,s03⟩|s0;exact jnp17 YR 31 lev D M B N A uv I J F high.eq high.w2 la g cg y s0;exact jnp17 YZ 0 lev D K B N A uv I high.eq high.w2 lm la g cg y s02 s03;exact jnp17 YZ 1 lev D K B N A uv cm I J F high.eq high.w2 lm g y s0
  ·have y:=rest (by have:=h.q.hH;omega)
   simp only[Mode53.spec,ubL,ubM] at y
   exact jnp17 YZ 2 lev D K B N A uv I J F high.eq high.w2 lm la g cg y
end ProximityPrize.SubmissionBinaryLower.ube.ubf
