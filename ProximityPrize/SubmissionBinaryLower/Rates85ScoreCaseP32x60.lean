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
private def Yg:FQ.R:=.lt (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.mul 1520269646 WN) (.mul 1086464867 QI)) (.mul (-1276942795) QJ)) (.mul 439809118 QH)) (.mul 623376032 WD)) (.mul (-278787106) QF)) (.mul (-393115467) WO)) (.mul (-115130273) WrL)) (.mul 62319272 QQ)) QdB) (.mul 22407424 Q4)) (.mul 6025724 QS)) (.mul 25981638 QP)) (.mul 17321092 QK)) Qn
private def Yv:FQ.R:=.le ZU (.mulr QT (-3))
private def Yb:FQ.R:=.lt (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.mul 1520269646 WN) (.mul 1086464867 QI)) (.mul (-1276942795) QJ)) (.mul 439809118 QH)) (.mul 623376032 WD)) (.mul (-278787106) QF)) (.mul (-393115467) WO)) (.mul (-115130273) (.sub (.add WyH XL) XT))) (.mul 62319272 QQ)) QdB) (.mul (-205974338) Q0)) (.mul 22407424 Q4)) (.mul 6025724 QS)) (.mul 25981638 QP)) (.mul 17321092 QK)) Qn
private def Yd:FQ.R:=.lt (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.mul 151304885 WN) (.mul 119959276 QI)) (.mul (-302609309) QJ)) (.mul 71572176 QH)) (.mul 79732529 WD)) (.mul (-151304665) QF)) (.mul (-42853124) WO)) (.mul 1588771 QQ)) QdB) (.mul 1948290 Q4)) (.mul 3364455 QS)) (.mul 1363816 QP)) (.mul 3933651 QK)) Qn
private def Ya:FQ.R:=.lt (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.mul 151304885 WN) (.mul 119959276 QI)) (.mul (-302609309) QJ)) (.mul 71572176 QH)) (.mul 79732529 WD)) (.mul (-151304665) QF)) (.mul (-42853124) WO)) (.mul 1588771 QQ)) QdB) (.mul (-39939497) Q0)) (.mul 1948290 Q4)) (.mul 3364455 QS)) (.mul 1363816 QP)) (.mul 3933651 QK)) Qn
private abbrev Jc:List FQ.C:=[⟨[QbV,Vi,Qgx],[1,1,1]⟩,⟨[QJI,Qmn,QLo],[1,1,1]⟩]
private theorem Ja:FQ.allOk 2 Jc=true:=by decide +kernel
private abbrev Jd:List FQ.C:=[⟨[Qxg,Qc3,WqF,Zdi,WpB,W1x,QA6,QnH],[(-7),10,12,(-6),1,10,(-6),2]⟩]
private theorem Jb:FQ.allOk 7 Jd=true:=by decide +kernel
private abbrev Jf:List FQ.C:=[⟨[QHO,Qk,Qj,Qp,Qg,We,QcZ,W1U,.eq QF (.sub (.add Vc Q8) QW),W0k,W1D],[(-7),2,14,6,6,10,2,12,(-6),1,10]⟩]
private theorem Jo:FQ.allOk 10 Jf=true:=by decide +kernel
private abbrev Jg:List FQ.C:=[⟨[Yd,Qa,Qb,Qg,Qi,Wm,Qc,Qe,Qz,Qu,WQ,Wr,Qd,Ql,Qv],[2,11067851,Xax,VO,73758629,21,WWg,WuA,73758709,228850600,80,(-143144272),WvJ,WtU,Wv9]⟩]
private theorem Y9:FQ.allOk 14 Jg=true:=by decide +kernel
private abbrev Jh:List FQ.C:=[⟨[Yd,Zg,Qa,Qb,Qg,Qc,QC,Qz,Qu,WY,WQ,Wr,Qd,Ql,Qhv,Qcp],[2,(-3896580),47947155,Xax,VO,WWg,73758608,Wip,191971317,36879283,Wip,(-69385664),WvJ,WtU,WuA,Wv9]⟩,⟨[Yd,Zg,Qa,Qb,Qg,Voh,Wq,Wg,QC,Qz,Qu,WY,WQ,Qd0,Qhv,Qcp],[2,(-5881280),47947155,Xax,VO,WWg,WvJ,WtU,73758608,Wip,191971317,36879283,Wip,(-17346416),WuA,Wv9]⟩,⟨[Yd,Zg,Qa,Qb,Qg,Qi,Qc,Qe,Wq,Wg,QC,Qz,Qu,WQ,QZF,ZN],[4,(-24368258),22135744,125382436,ZP,147517132,6355084,7793160,Xn7,5455264,84,147517376,457701200,244,71572115,Xpw]⟩,⟨[Yd,Zg,Qa,Qb,Qh,Qg,Qt,Qc,Qe,Wq,QC,WY,WQ,Qu9,Xr,Vy],[4,(-29350237),22135500,125382436,457701444,ZP,147517620,6355084,7793160,Xn7,147517216,457701200,147517620,79732529,5455264,Xpw]⟩,⟨[Yd,Zg,Qa,Qf,Qg,Wm,Qc,Wq,Wg,QC,Qz,Qu,WQ,Qu9,Qhv,Qcp],[12,(-60081529),1091601416,376147308,Vk,103247740,19065252,40373460,16365792,1298094004,169652560,244661676,545799868,109807093,23379480,47203812]⟩,⟨[Yd,Zg,Qh,Qf,Qg,Qs,Qc,Qe,Wq,Wg,QC,WY,WQ,QH9,Qnj,QZV],[4,(-219428874),479836944,125382436,19926241190,73758810,6355084,7793160,Xn7,5455264,545799708,81553892,693318048,169102423,Xpw,420417992]⟩,⟨[Yd,Zg,Qa,Qb,Qh,Qg,Qt,Qc,Qe,Wq,Wg,QC,WY,Qnj,QdV,Yv],[1,9355103,42413280,31345609,77545956,Xt,Wip,1588771,1948290,3364455,1363816,36879304,114425300,3933651,Wip,6779630]⟩,⟨[Yd,Zg,Qa,Qh,Qf,Qg,Qs,Qc,Qe,Wq,Wg,Qnj,QdV,Qr,.le (.mulr QT (-2)) ZU,XN],[2,84003548,114536116,125382356,Xax,X9V,Wip,WWg,WuA,WvJ,WtU,Wv9,177226974,354453746,12307781,40776946]⟩,⟨[Yd,Zg,Qa,Qk,Qh,Qf,Qg,Qs,Qc,Qe,Wq,Wg,Qnj,QdV,Qr,Qad],[2,59387986,40689430,24615562,174613480,87306780,X9V,Wip,WWg,WuA,WvJ,WtU,Wv9,127995850,255991498,33069740]⟩,⟨[Yd,Zg,Qa,Qb,Qg,Qt,Qc,Qe,Wq,Wg,QC,WY,QH9,Qnj,QdV,VU],[1,16134733,42413280,31345609,Xt,Wip,1588771,1948290,3364455,1363816,36879304,114425300,6779630,3933651,Wip,77545956]⟩]
private theorem Y7:FQ.allOk 15 Jh=true:=by decide +kernel
private abbrev Ji:List FQ.C:=[⟨[.lt (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.mul 1520269646 WN) (.mul 1086464867 QI)) (.mul (-1276942795) QJ)) (.mul 439809118 QH)) (.mul 623376032 WD)) (.mul (-278787106) QF)) (.mul (-393115467) WO)) (.mul (-115130273) QXc)) (.mul 62319272 QQ)) QdB) (.mul 22407424 Q4)) (.mul 6025724 QS)) (.mul 25981638 QP)) (.mul 17321092 QK)) Qn,Qa,Qb,XQ,Qf,Qg,Wm,QgC,Qc,Qe,Qu,WQ,Qd,Ql,Qv,Qdb],[48,1000538158,12190205940,116888258,8632423452,228947493792,912,2685436991,2991325056,1075556352,13381780176,3378437728,289234752,1247118624,831412416,8211690095]⟩,⟨[Ya,Zg,Qa,Qb,Z1,Qh,Qf,Qg,Qi,Qt,VR,Qe,Wq,Wg,Qdh,Qnj,Qgd],[1,(-13539798),13477133,4227089,33069740,106482103,27118520,Xt,157255824,194135229,1588771,1948290,3364455,1363816,44822562,3933651,19175363]⟩,⟨[Ya,Zg,Qa,Qk,Qp,Qh,Qf,Qg,Qt,VR,Qe,Wq,Wg,XY,Qdh,ZN,Qgd],[1,(-22207366),140289774,4440479,122585552,90747499,28719052,Xt,Wip,1588771,1948290,3364455,1363816,7067036,53490130,3933651,19175363]⟩,⟨[Ya,Zg,Qa,Qb,Qp,Qh,Qg,Qt,VR,Qe,Wq,Wg,ZJ,XY,QiM,QGu,ZN],[2,(-40378773),750779866,59748576,519689240,299666688,VO,73758810,WWg,WuA,WvJ,WtU,217080032,2942642,76701452,34314767,Wv9]⟩,⟨[Ya,Zg,Qb,Q6,Qf,Qg,Qi,Wm,VR,Qe,Qy,Qis,QmQ,Qi9,Qal,Qr,XN],[1,(-1211677),31345589,31345429,20,Xt,83079831,119959236,1588771,1948290,(-71572136),3364455,1363816,3933651,38350726,302609229,114425240]⟩,⟨[Ya,Zg,Qk,Qh,Q6,Qf,Qg,Qs,VR,Qe,QU,Qis,QmQ,Qi9,Qal,Zh,Qad],[4,(-4846708),17761916,605218458,202,143144352,19926241190,73758810,6355084,7793160,159464957,Xn7,5455264,Xpw,153402904,302608387,450126727]⟩,⟨[Ya,Zg,Qk,Qh,Q6,Qf,Qg,Qs,VR,Qe,Qis,QmQ,Qi9,Qal,Qr,XM,QnY],[2,(-2423354),8880958,143144272,159465058,71572176,X9V,Wip,WWg,WuA,WvJ,WtU,Wv9,76701452,318929914,87893242,14134072]⟩,⟨[Ya,Zg,Qk,Qh,Q6,Qf,Qg,Qs,VR,Qe,QU,Qis,QmQ,Qi9,Qal,Qr,Qyf],[6,(-7270062),26642874,605219300,302608690,214716528,Vi1,ZAN,9532626,WH9,87893242,WJF,WNJ,WAZ,230104356,605216774,221277510]⟩,⟨[Ya,Zg,Qa,Qb,Qp,Qf,Qg,Qt,VR,Qe,Qy,Qis,QmQ,Qi9,Qal,VZ,XN],[1,(-1211677),385689060,31345589,265729824,20,Xt,Wip,1588771,1948290,(-71572136),3364455,1363816,3933651,38350726,151304665,114425240]⟩,⟨[Ya,Zg,Qb,Qp,Qh,Qf,Qg,Qs,VR,Qe,QU,Qis,QmQ,Qi9,Qal,QcA,Qad],[12,(-14540124),89137841,569693144,1815655980,287009467,59778723570,XWD,19065252,23379480,478395174,40373460,16365792,47203812,460208712,142423589,1350381090]⟩,⟨[Ya,Zg,Qa,Qk,Qp,Qh,Qf,Qg,Qt,VR,Qe,Wq,Qal,Qcp,QhE,Ql,QcV],[3,147579446,450127267,20388473,339488512,228850480,114425300,VD,ZAN,4766313,5844870,10093365,115052178,11800953,3533518,4091448,225063515]⟩,⟨[Ya,Zg,Qa,Qb,Qh,Qg,Qi,Qt,VR,Qe,Wq,Wg,QA,QcI,Qal,ZN,Qza],[6,(-130881592),33203856,XVf,752736200,QaY,399090124,620366554,9532626,WH9,WJF,WNJ,298822325,77545895,X5v,WAZ,XlW]⟩,⟨[Ya,Zg,Qa,Qb,Qg,Qs,Qe,Wq,Wg,QA,QcI,QnB,Qa6,Vy,Qha,Qr,Zv],[6,(-16608698),33203856,XVf,Vi1,ZAN,WH9,WJF,WNJ,298822325,77545895,X5v,(-9532626),WAZ,XlW,620366554,752736200]⟩,⟨[Ya,Zg,Qa,Qb,Qh,Qg,Qs,Qe,Wq,Wg,QA,QnB,Qa6,Vy,Qha,QY,QaK],[2,(-212325286),11067952,Xax,457701120,X9V,Wip,WuA,WvJ,WtU,228850600,76701452,(-3177542),Wv9,35786088,(-310183782),155091790]⟩]
private theorem Y5:FQ.allOk 16 Ji=true:=by decide +kernel
private abbrev Jj:List FQ.C:=[⟨[Yg,Zg,Qa,Qb,XQ,Qf,Qg,Wm,XO,Qc,Qu,WQ,Qd,Ql,Qhv,Qcp,QcJ],[48,(-1075556352),1000538158,12190205940,116888258,8632423452,228947493792,912,2685436991,2991325056,13381780176,3378437728,289234752,1247118624,1075556352,831412416,8211690095]⟩,⟨[Yg,Zg,Qa,Qb,Qj,Qo,Qg,Xq,XO,Qc,Qe,Wq,Wg,Qu,Qd0,Qbj,QcJ],[4,(-14),93118868,1735219116,1555625500,2216549916,XVk,38,19,Xtr,XDl,Xtc,Q7v,3331698340,(-439809118),XBs,460521111]⟩,⟨[Yg,Zg,Qb,Qw,Qo,Qf,Qg,Xq,Qc,Wq,Wg,Qu,Qck,QPF,Qd0,Qhv,Qcp,QcJ],[4,(-198886991),1538027470,197191684,1044353874,197191646,XVk,38,Xtr,Xtc,Q7v,2159502298,290310552,290310552,(-341213295),XDl,XBs,X3V]⟩,⟨[Yg,Zg,Qb,Qw,Qo,Qf,Qg,Xq,Qc,Qe,Wq,Wg,Qu,Qck,QPF,QZF,ZN,QcJ],[4,(-34764382),1538027470,197191684,1044353874,197191646,XVk,38,Xtr,XDl,Xtc,Q7v,2159502298,290310552,290310552,341213295,XBs,X3V]⟩,⟨[Yg,Zg,Qa,Qb,Qh,Qf,Qg,Wm,Qc,Qe,Wq,QC,WQ,Qu9,Xr,Vy,QcJ],[12,(-379551849),2275876784,1873959008,1348924864,3331698340,57236873448,228,747831264,268889088,72308688,1996520180,3331698340,1179346401,311779656,ZFs,1381563276]⟩,⟨[Yg,Zg,Qa,Qb,Qh,Qf,Qg,Wm,Qc,Wq,Wg,QC,WQ,Qu9,Qhv,Qcp,QcJ],[12,(-752367489),2275876784,1873959008,1348924864,3331698340,57236873448,228,747831264,72308688,311779656,1996520180,3331698340,1179346401,268889088,ZFs,1381563276]⟩,⟨[Yg,Zg,Qb,Z1,Qh,Qg,WK,Qc,Qe,Wq,Wg,QC,WQ,QH9,Qnj,QcJ,QZV],[2,(-1300222526),867609558,1665849132,604133646,9539478908,38,ZYN,Z8r,ZYA,ZqN,2553885590,2600445062,812026815,Z6B,XW3,2600445024]⟩,⟨[Yg,Zg,Qa,Qb,Qf,Qg,Qc,Qe,Wq,Wg,Qz,Qu,Qnj,QcJ,QdV,Qr,Yv],[2,256265086,600696970,313472060,554137498,9539478908,ZYN,Z8r,ZYA,ZqN,19,3436676,Z6B,XW3,554137517,330462208,22522006]⟩]
private theorem Y2:FQ.allOk 17 Jj=true:=by decide +kernel
private abbrev Jk:List FQ.C:=[⟨[Yg,Zg,Qa,Qb,Qf,Qg,Qs,Qc,Qe,Wq,Wg,QH9,Qnj,QcJ,QdV,Qr,XN],[2,278787092,604133646,313472060,554137498,9539478889,19,ZYN,Z8r,ZYA,ZqN,22522006,Z6B,XW3,557574212,337335598,3436676]⟩,⟨[Yg,Zg,Qa,Qb,Qh,Qf,Qg,Qs,Qc,Qe,Wq,Wg,QH9,Qnj,QcJ,QdV,Qad],[8,777812770,1741863388,916552642,674671196,2553885590,38157915556,76,498554176,179259392,48205792,ZFs,258755823,138568736,X9r,1555625652,998260090]⟩,⟨[Yg,Zg,Qa,Qb,Qf,Qg,Qt,Qaa,Qc,Qe,Wq,Wg,WY,QH9,Qnj,QcJ,QdV,X4],[2,194453202,604133646,478703164,388906394,9539478908,38,84333890,ZYN,Z8r,ZYA,ZqN,499129988,64688951,Z6B,145926656,557574212,84333890]⟩,⟨[Yd,Zg,Qa,Qb,Qg,Qi,Wm,XO,Qc,Qe,Wq,Wg,Qz,Qu,Qd0,Qbj,QcJ],[2,(-8),11067851,Xax,VO,73758629,21,40,WWg,WuA,WvJ,WtU,73758709,228850600,(-35786088),Wv9,40]⟩,⟨[Ya,Zg,Qa,Qk,QO,Qh,Qf,Qg,Qi,Qt,VR,Qe,Wq,Wg,XY,Qdh,Qnj,QeC],[1,(-10899305),17704222,12307781,19175363,106482103,41012897,Xt,91116344,127995749,1588771,1948290,3364455,1363816,2640493,42182069,3933651,19175363]⟩,⟨[Ya,Zg,Qa,Qk,Qp,QO,Qh,Qf,Qg,Qt,VR,Qe,Wq,Wg,Qdh,QPu,ZN,QeC],[6,(-44434417),631799452,79127672,525574120,115052178,649454590,267201326,QaY,XWD,9532626,WH9,WJF,WNJ,258373400,26242399,WAZ,115052178]⟩,⟨[Ya,Zg,Qa,Qk,Qp,Qh,Qf,Qg,Qi,QL,Qc,Qe,Wg,Qag,Qa8,Qd,ZN,QeC],[2,(-12792916),73758968,43600784,90025204,302609330,106292002,VO,196317408,90025406,WWg,WuA,WtU,100171818,17359913,WvJ,Wv9,90025406]⟩,⟨[Ya,Zg,Qk,Qp,Qh,Qf,Qg,Qi,Qt,Qc,Qe,Qag,QU,Qum,Qpl,QJK,Qay,QbU],[6,(-332963043),26642874,228849520,907827990,214716528,QaY,450127504,671403934,9532626,WH9,660617078,14134072,WJF,WNJ,196693889,WAZ,225063515]⟩,⟨[Ya,Zg,Qa,Qk,Qp,Qh,Qf,Qg,Qt,Qc,Qe,Qag,QU,Qpl,WfF,Qv0,QRO,QbU],[6,(-274465414),450127504,26642874,678977024,907827990,214716528,QaY,XWD,9532626,WH9,660617078,14134072,WNJ,216880619,WJF,WAZ,225063515]⟩,⟨[Ya,Zg,Qa,Qk,Qp,Qh,Qf,Qg,Qt,Qc,Qe,Qag,QU,Qum,Qpl,QUv,Qi9,QbU],[6,(-175594325),450127504,26642874,678977024,907827990,214716528,QaY,XWD,9532626,WH9,660617078,14134072,WJF,WNJ,196693889,WAZ,225063515]⟩,⟨[Ya,Zg,Qa,Qk,Qh,Qf,Qg,Qi,Qt,VR,Qe,QU,Ww,Qum,Qpl,QCq,ZQ4,QbU],[3,(-25544916),35065317,13321437,453913995,XlW,VD,40508358,151146573,4766313,5844870,7067036,149490077,10093365,4091448,36094698,11800953,37786719]⟩,⟨[Ya,Zg,Qk,Qp,Qh,Qf,Qg,Qt,Qc,Qe,Qag,Qaz,XS,Zr,ZN,Waw,Qd,Xr],[30,(-753605926),2004393324,1594375736,3188758702,243999098,Z0e,1106382150,47663130,58448700,1502577586,(-1350381248),790,1350381248,118009530,260398853,100933650,40914480]⟩,⟨[Ya,Zg,Qk,Qp,Qh,Qf,Qg,Qt,Qc,Qe,Wq,Qag,Qaz,XS,Zr,ZN,Wax,Ql],[30,(-433187903),2004393324,1594375736,3188758702,243999098,Z0e,1106382150,47663130,58448700,100933650,1502577586,(-1350381248),790,1350381248,118009530,260398853,40914480]⟩,⟨[Ya,Zg,Qk,Qp,Qh,Qf,Qg,Qt,Qc,Qe,Wg,Qag,Qaz,XS,Zr,ZN,Qa8,Qd],[30,(-191893740),2004393324,1594375736,3188758702,243999098,Z0e,1106382150,47663130,58448700,40914480,1502577586,(-1350381248),790,1350381248,118009530,260398853,100933650]⟩,⟨[Ya,Zg,Qa,Qk,Qp,Qh,Qf,Qg,Qt,Qc,Qe,Wq,Wg,Qag,Qaz,Zr,Qbj,Qlq],[2,(-12305999),158,133626190,106291800,212583924,16266596,VO,73758810,WWg,WuA,WvJ,WtU,100171818,(-90025406),90025406,Wv9,17359913]⟩,⟨[Ya,Zg,Qk,Qp,Qh,Qf,Qg,Qi,Qt,Qc,Qe,Qag,Qaz,Zr,Vy,Qqa,Qd,Xr],[2,(-12269930),133626190,106291642,212583924,16266596,VO,158,73758968,WWg,WuA,100171818,(-90025406),90025406,Wv9,17359913,WvJ,WtU]⟩,⟨[Ya,Zg,Qk,Qh,Qf,Qg,Qs,VR,Qe,Wq,Qaz,Zr,Qal,Qcp,QhE,Ql,Qr,Qan],[12,332160689,376590572,1062920260,310182860,59778723570,XWD,19065252,23379480,40373460,(-221277510),221277510,17653692,47203812,51013657,16365792,1505470228,531458210]⟩,⟨[Ya,Zg,Qa,Qb,Qh,Qf,Qg,Qs,VR,Qe,Wg,QA,Qjl,Zr,Qal,Qcp,QbW,Qd],[48,(-313522058),1196180982,574036674,7262622304,930550134,239114894280,885105720,76261008,93517920,65463168,2700760362,404,1212,1840833232,188815248,(-393590439),161493840]⟩,⟨[Ya,Zg,Qb,Qh,Qg,Qs,QL,VR,Qe,Wq,Wg,Qaz,QA,Qjl,Qal,ZN,Qkf,Qr],[6,(-23523328),XVf,719532344,29939167569,60832431,33203856,9532626,WH9,WJF,WNJ,531683082,154868718,188295646,X5v,WAZ,(-107358264),1162977126]⟩,⟨[Ya,Zg,Qa,Qb,Qh,Qg,Qs,VR,Qe,Wq,Wg,Qaz,QA,Qal,ZN,Qkf,QY,VF],[6,(-23523328),188295646,XVf,907827990,Vi1,ZAN,9532626,WH9,WJF,WNJ,155091790,531460010,X5v,WAZ,(-107358264),(-310184186),155091790]⟩,⟨[Ya,Zg,Qa,Qk,Qp,Qh,Qf,Qg,Qt,Qe,Wq,Wg,Qaz,Zr,QnB,Qa6,Vy,QJB],[2,(-22540725),158,133626190,106291800,212583924,16266596,VO,73758810,WuA,WvJ,WtU,(-90025406),90025406,(-103349360),(-3177542),Wv9,17359913]⟩,⟨[Ya,Zg,Qk,Qp,Qh,Qf,Qg,Qs,Qe,Wg,Qaz,Zr,QnB,Qa6,Vy,QEI,Qd,Qj0],[10,(-317704998),815648886,752735114,1136678588,7574012,49815602975,184397025,19482900,13638160,(-560765482),560765482,(-738023704),(-15887710),39336510,105239307,33644550,184397420]⟩,⟨[Ya,Zg,Qk,Qp,Qh,Qf,Qg,Qi,Qt,Qe,Wg,Qaz,Zr,Qa6,Vy,QEI,Qd,QfG],[6,325993594,194179850,8826846,534402412,152149148,QaY,516747274,738023704,WH9,WNJ,(-115052178),115052178,(-9532626),WAZ,26242399,WJF,258373400]⟩,⟨[Ya,Zg,Qb,Qp,QO,Qh,Qg,Qs,Qe,Wq,Wg,QA,QcI,Qjl,Qa6,Vy,Qha,QE5],[34,(-6217379230),1065750706,1859714086,2047869270,8340899138,169373050115,626949885,66241860,114391470,46369744,2107250605,356641919,682623090,(-54018214),133744134,608363496,4592447456]⟩,⟨[Ya,Zg,Qa,Qb,Qg,Qs,Qe,Wq,Wg,Qaz,Qjl,QnB,Qa6,Vy,Qha,Qr,QiA,QwN],[2,336916026,102608144,Xax,X9V,Wip,WuA,WvJ,WtU,228850600,45770136,351322108,(-3177542),Wv9,35786088,605218618,256839194,91540192]⟩,⟨[Ya,Zg,Qb,Qh,Qg,Qs,Qe,Wq,Wg,Qaz,Qjl,QnB,Qa6,Vy,Qha,Qr,Zh,Qxk],[6,(-16608698),XVf,642097985,Vi1,ZAN,WH9,WJF,WNJ,686551800,265730005,X5v,(-9532626),WAZ,XlW,1815655854,77434359,ZAN]⟩,⟨[Ya,Zg,Qa,Qb,Qh,Qg,Qt,Qe,Wq,Wg,Qaz,QA,QnB,Qa6,Vy,Qha,VF,Vg],[1,85808653,53526800,31345609,84872088,Xt,Wip,1948290,3364455,1363816,47992824,66432476,134336374,(-1588771),3933651,17893044,47992824,66432577]⟩,⟨[Ya,Zg,Qa,Qk,Qp,Qh,Qf,Qg,Qt,Qe,Wq,Wg,Qaz,Zr,QhF,QdF,Vy,QRS],[6,(-55659195),474,400878570,318875400,637751772,48799788,QaY,XWD,WH9,WJF,WNJ,(-270076218),270076218,(-306870538),WWg,WAZ,52079739]⟩,⟨[Ya,Zg,Qa,Qk,Qh,Qf,Qg,Qt,VR,Qe,Qaz,QA,Zr,QhF,Vy,Qie,Qd,Xr],[4,(-21299388),316,81241730,531459648,59106142,ZP,147517620,6355084,7793160,(-73759012),132864750,73759012,5884880,Xpw,(-5139599),Xn7,5455264]⟩,⟨[Ya,Zg,Qa,Qh,Qf,Qg,Qs,Qt,VR,Qe,Wq,Wg,Qaz,QA,Zr,QhF,Vy,QLn],[7,(-43635979),162484013,1011296114,123746181,34918758270,81241730,95672375,11121397,13638030,23551185,9546712,(-47836541),334065475,47836541,172782000,27535557,39459947]⟩,⟨[Ya,Zg,Qk,Qp,Qh,Qf,Qg,Qt,Qe,Wq,Wg,Qaz,XS,QA,Zr,Qve,Qow,Vy],[9,(-68101699),236759603,61674556,1164946693,125279500,Zad,331914645,17534610,30280095,12274344,(-196795292),237,260398853,196795292,34135111,14298939,35402859]⟩]
private theorem Y4:FQ.allOk 17 Jk=true:=by decide +kernel
private abbrev Jl:List FQ.C:=[⟨[Yb,Zg,Qa,Qb,Qh,Qf,Qg,Qi,Qt,Qc,Qe,Wq,Wg,Qdh,V9,Qnj,QkG,Qgd],[3,(-38216479),593802286,468489752,312398183,832924585,14309218362,499129988,X4w,186957816,67222272,18077172,77944914,523963135,34642178,ZqN,345390819,308961507]⟩,⟨[Yb,Zg,Qa,Qb,QO,Qf,Qg,Qi,Qt,QdH,VR,Qe,Wq,Wg,Qdh,V9,Qnj,QkG,QeC],[6,(-327313692),2243366136,793324438,68390857,1809504236,Xup,423639712,423639826,362574341,WWY,WTd,WWN,WTK,XUc,141111889,Q7v,328207297,430965198]⟩,⟨[Yb,Zg,Qa,Qb,Qp,Qh,Qf,Qg,Qt,Qc,Qe,Wq,Wg,Qag,QPu,ZN,QkG,Qgd],[3,(-475574160),568969139,468489752,499129988,836361318,832924585,14309218362,57,186957816,67222272,18077172,77944914,1047926270,86605454,ZqN,345390819,832924642]⟩,⟨[Yb,Zg,Qa,Qb,Qp,QO,Qf,Qg,Qt,QdH,VR,Qe,Wq,Wg,Qdh,QPu,ZN,QkG,QeC],[6,(-82275251),2667005848,793324438,423639712,68390857,1809504236,Xup,114,362574341,WWY,WTd,WWN,WTK,XUc,245038441,Q7v,328207297,430965198]⟩,⟨[Yb,Zg,Qa,Qb,Qp,Qh,Qf,Qg,Qt,Qc,Qe,Wg,Qag,XY,Qd,ZN,QkG,Qgd],[1,(-77944990),420604257,213900220,397324540,105576198,46693651,4769739454,19,62319272,22407424,25981638,233834818,173210908,6025724,17321092,115130273,219904578]⟩,⟨[Yb,Zg,Qa,Qb,Qp,QO,Qf,Qg,Qt,QdH,Qc,Qe,Wg,Qdh,Qa8,Qd,ZN,QkG,QeC],[6,(-184987514),2604686576,731005166,174362624,99550493,1871823508,Xup,114,518372521,WWY,WTd,WTK,XUc,276198077,WWN,Q7v,172409117,617923014]⟩,⟨[Yb,Zg,Qa,Qb,Qh,Qf,Qg,Qi,Qt,Qc,Qe,Wq,Wg,Qag,XY,ZN,QkG,Qgd],[1,(-71919266),23279717,213900220,105576198,46693651,4769739454,397324540,397324559,62319272,22407424,6025724,25981638,233834818,173210908,17321092,115130273,219904578]⟩,⟨[Yb,Zg,Qa,Qb,Qg,Qi,Qt,QdH,Qc,Qe,Wq,Wg,Qq,ZJ,XY,Qdh,ZN,QkG,QeC],[1,(-57989026),563487013,213900220,4769739454,236302509,236302528,102987169,62319272,22407424,6025724,25981638,161022031,56293518,219904559,219904578,17321092,12143104,102987169]⟩,⟨[Yb,Zg,Qb,Q6,Qf,Qg,Qi,Wm,VR,Qe,QU,Qis,QmQ,Qi9,Qal,QkG,Qr,XN],[1,(-24),213900220,33884473,219904559,4769739454,244902614,244902633,62319272,22407424,57164190,6025724,25981638,17321092,143655066,115130273,168667799,1718338]⟩,⟨[Yb,Zg,Qb,Qh,Q6,Qf,Qg,Qi,Wm,VR,Qe,QU,Qis,QmQ,Qi9,Qal,QkG,Qad],[4,(-96),855600880,337335598,304205691,879618236,XVk,473607059,473607135,Xtr,XDl,397324559,Xtc,Q7v,XBs,574620264,X3V,X4w]⟩,⟨[Yb,Zg,Qb,Qh,Q6,Qf,Qg,Wm,VR,Qe,QU,Ww,Qis,QmQ,Qi9,Qal,QkG,XM],[6,(-144),1283401320,506003397,1166719125,1319427354,Xup,114,WWY,WTd,346421816,X4w,WWN,WTK,Q7v,861930396,ZNt,1459105656]⟩,⟨[Yb,Zg,Qa,Qb,Qh,Qf,Qg,Wm,VR,Qe,QU,Ww,Qis,QmQ,Qi9,Qal,QkG,QaB],[6,(-144),1459105656,1283401320,1672722522,1319427354,Xup,114,WWY,WTd,346421816,X4w,WWN,WTK,Q7v,861930396,ZNt,1166719125]⟩,⟨[Yb,Zg,Qa,Qh,Qf,Qg,Wm,QdH,Qc,Qe,Qag,Qaz,QA,Qjl,Zr,ZN,Waw,Qd,Xr],[96,(-5142875248),28610672580,8082907868,15323313540,457894987584,1824,11052506208,5982650112,2151112704,17614061488,(-7654439244),2162340918,5519679862,13160972622,1662824832,3686724249,578469504,2494237248]⟩,⟨[Yb,Zg,Qa,Qh,Qf,Qg,Qt,QdH,Qc,Qe,Wq,Qag,Qaz,QA,Qjl,Zr,ZN,Wax,Ql],[8,(-280993227),2384222772,673575700,1276942700,38157915632,152,X9r,498554176,179259392,48205792,1467838432,(-637869804),180195086,459973382,1096747766,138568736,307226997,ZFs]⟩,⟨[Yb,Zg,Qa,Qk,Qh,XQ,Qf,Qg,Qs,QdH,Qc,Qe,Wg,Qag,Qaz,Zr,ZN,Qa8,Qd],[88,(-5371034374),19862708252,5164017484,9287168782,2399449930,12846644944,419737071116,836,10131464024,5484095936,1971853312,2286384144,32629379396,(-25377560570),15246096546,1524256096,6770020079,530263712]⟩,⟨[Yb,Zg,Qa,Qk,Qh,XQ,Qf,Qg,Qs,QdH,Qc,Qe,Wq,Wg,Qag,Qaz,Zr,Qbj,Qlq],[88,(-2643518871),19862708252,5164017484,9287168782,2399449930,12846644944,419737071116,836,10131464024,5484095936,1971853312,530263712,2286384144,32629379396,(-25377560570),15246096546,1524256096,6770020079]⟩,⟨[Yb,Zg,Qa,Qk,Qj,Qh,Qf,Qg,Qs,QdH,Qc,Qe,Qag,Qaz,Zr,Vy,Qqa,Qd,Xr],[2,(-48499152),385985644,270056302,479889986,178352246,379221928,9539478889,19,XW3,ZYN,Z8r,807016348,(-609482512),379221966,Z6B,159317388,ZYA,ZqN]⟩,⟨[Yb,Zg,Qk,Qj,Qh,Qf,Qg,Qs,QdH,Qc,Qe,Wq,Qag,Qaz,Zr,Qcp,QhE,Ql,Qhu],[6,(-670608757),1582140194,2211641246,921042382,751680140,ViT,57,ZNt,WWY,WTd,WWN,3579005976,(-2407426002),1716644364,Q7v,574448575,WTK,964964110]⟩,⟨[Yb,Zg,Qa,Qk,Qj,Qf,Qg,Qs,Qc,Qe,Wq,Qag,Qaz,Zr,Qcp,QhE,Ql,Qij,QLz],[2,(-89217485),198,604133448,583706586,97053082,9539478889,19,ZYN,Z8r,ZYA,962741248,(-687344962),687344962,Z6B,172294463,ZqN,129770750,XW3]⟩,⟨[Yb,Zg,Qa,Qb,Qj,Qh,Qf,Qg,Qs,QdH,Qc,Qe,Wq,Qag,Qaz,Qcp,QhE,Ql,Q6o],[2,1622040,656041946,109165664,479889986,557574212,758443894,9539478889,19,609482512,ZYN,Z8r,ZYA,807016348,(-609482512),Z6B,159317388,ZqN,379221966]⟩,⟨[Yb,Zg,Qa,Qk,Qf,Qg,Qs,QdH,Qc,Qe,Wq,Qag,Qaz,Zr,Qcp,QhE,Ql,VF,QcA],[4,3244080,1135101775,656872103,161794371,19078957778,38,X3V,Xtr,XDl,Xtc,1614032696,(-1218965024),1115148424,XBs,318634776,Q7v,356704492,239944993]⟩,⟨[Yb,Zg,Qa,Qb,Qf,Qg,Qt,QdH,Qc,Qe,Wq,Qaz,QA,Qjl,Zr,Qcp,QhE,Ql,QcV],[4,754455691,1712379040,550439412,1158739004,XVk,76,X3V,Xtr,XDl,Xtc,(-288763144),105183422,61592766,13020350,XBs,146070559,Q7v,1040535308]⟩,⟨[Yb,Zg,Qa,Qb,Qg,Qs,QdH,VR,Qe,Wg,Qq,Qaz,QA,Qjl,Qal,Qcp,QbW,Qd,Qr],[6,(-298),1053847096,2602828674,ViT,57,ZNt,WWY,WTd,WTK,223387042,4997547396,114,1896109678,3272586476,Q7v,(-659713677),WWN,7438269272]⟩]
private theorem Y3:FQ.allOk 18 Jl=true:=by decide +kernel
private abbrev Jm:List FQ.C:=[⟨[Yb,Zg,Qa,Qb,Qh,Qg,Qs,QdH,VR,Qe,Wg,Qaz,QA,Qal,Qcp,QbW,Qd,QY,VF],[6,(-298),2726569732,2602828674,XUc,ViT,57,ZNt,WWY,WTd,WTK,1205328040,3792219470,3272586476,Q7v,(-659713677),WWN,(-7507221110),1896109678]⟩,⟨[Yb,Zg,Qa,Qb,Qg,Qs,QdH,VR,Qe,Wq,Wg,Qq,Qaz,QA,Qjl,Qal,ZN,Qkf,Qr],[6,(-319),1053847096,2602828674,ViT,57,ZNt,WWY,WTd,WWN,WTK,223387042,4997547396,114,1896109678,3272586476,Q7v,(-659713677),7438269272]⟩,⟨[Yb,Zg,Qa,Qb,Qh,Qg,Qs,QdH,VR,Qe,Wq,Wg,Qaz,QA,Qal,ZN,Qkf,QY,VF],[6,(-319),2726569732,2602828674,XUc,ViT,57,ZNt,WWY,WTd,WWN,WTK,1205328040,3792219470,3272586476,Q7v,(-659713677),(-7507221110),1896109678]⟩,⟨[Yb,Zg,Qa,Qb,Qf,Qg,Qi,Qt,QdH,VR,Qe,Wq,Wg,QA,QcI,Qjl,Qal,ZN,Qza],[24,(-1745307816),3992001342,9741153570,670161126,114473746896,13745639072,13745639528,2763126552,1495662528,537778176,144617376,623559312,3555085762,2884924180,X9r,11303249568,X2W,2303774145]⟩,⟨[Yb,Zg,Qa,Qb,Qh,Qf,Qg,Qt,QdH,Qe,Wq,Wg,QA,Qjl,Zr,QnB,Qa6,Vy,QJB],[4,(-80456843),1192111386,318934902,443099484,638471350,XVk,76,X3V,XDl,Xtc,Q7v,249564994,283142508,388906432,(-557949768),(-249277088),XBs,73879773]⟩,⟨[Yb,Zg,Qa,Qb,Qh,Qf,Qg,Qs,QdH,Qe,Wg,QA,Qjl,Zr,QnB,Qa6,Vy,QEI,Qd],[48,(-368159554),14305336746,3827219166,5317194112,7661656314,228947493336,456,5526253104,1075556352,1247118624,2994780270,3397710020,4666876956,(-6695396912),(-2991325056),831412416,886557219,289234752]⟩,⟨[Yb,Zg,Qa,Qb,Qf,Qg,Qs,QdH,Qe,Wq,Wg,QA,QcI,Qjl,QnB,Qa6,Vy,Qha,Qr],[24,(-511868043),3992001342,9741153570,670161126,114473746668,228,2763126552,537778176,144617376,623559312,3555085762,2884924180,X9r,11303249568,(-1495662528),X2W,2303774145,13745639528]⟩,⟨[Yb,Zg,Qa,Qb,Qh,Qg,Qs,QdH,Qe,Wq,Wg,Qaz,QA,Zr,Qa6,Vy,Qha,VF,QcA],[8,64861685,5913084986,3020941512,2005548488,38157915556,76,X9r,179259392,48205792,ZFs,(-574620264),2329137230,224748360,(-498554176),138568736,61471617,571170280,1411544878]⟩,⟨[Yb,Zg,Qa,Qh,Qf,Qg,Qt,QdH,Qe,Wq,Wg,Qaz,QA,Qjl,Zr,QhF,QdF,Vy,QRS],[24,(-153507663),7152668316,2020727100,3830828100,114473746896,456,2763126552,537778176,144617376,623559312,(-1913609412),540585258,1379920146,3290243298,(-5400623648),498554176,X2W,921680991]⟩,⟨[Yb,Zg,Qa,Qb,Qf,Qg,Qs,QdH,VR,Qe,Qaz,Qjl,Zr,QhF,Vy,Qie,Qd,Xr,Qr],[2,(-280),388513577,532528805,111693559,9539478889,19,XW3,ZYN,Z8r,995687702,445880615,111693597,495163076,Z6B,(-108210981),ZYA,ZqN,1660336966]⟩,⟨[Yb,Zg,Qa,Qb,Qh,Qg,Qs,QdH,Qe,QA,Qjl,Zr,QhF,QdF,Vy,Qd,Xr,VF,QcA],[12,(-1680),5792727234,1701062370,1039239351,57236873334,114,1381563276,268889088,2078530896,553908432,1752297489,(-242495848),Xtr,ZFs,72308688,311779656,1472135469,886557219]⟩,⟨[Yb,Zg,Qa,Qb,Qh,Qf,Qg,Qs,QdH,VR,Qe,Wq,Wg,QA,QcI,Qjl,QhF,Vy,QLn],[96,(-987788445),26277235014,28655384634,13745639528,12989874150,457894986672,912,11052506208,5982650112,2151112704,578469504,2494237248,17656752930,4666876956,3684168736,17721719216,1662824832,4060481757]⟩,⟨[Yb,Zg,Qa,Qb,Qh,Qf,Qg,Qt,QdH,VR,Qe,Wq,Wg,QA,QcI,Qjl,Zr,Qow,Vy],[5,(-249774670),1453199346,731127606,603127537,761149301,23848697270,95,575651365,106690970,112037120,30128620,129908190,496655675,73879773,304674953,338373494,204905390,86605460]⟩,⟨[Ya,Zg,Qa,Qk,Qp,QO,Qh,Qf,Qg,Qt,Qc,Qe,Qag,QU,QE4,Qzg,Q2Z,Qay,QEY],[4,(-86937253),180051128,17761916,212583600,180050812,605218660,143144352,ZP,147517620,6355084,7793160,200343636,69439652,Xn7,5455264,26099619,Xpw,45012703]⟩,⟨[Ya,Zg,Qa,Qk,Qp,QO,Qh,Qf,Qg,Qt,Qc,Qe,Qag,QU,Qzg,WkF,Qv0,QRO,QEY],[4,(-152968474),180051128,17761916,212583600,180050812,605218660,143144352,ZP,147517620,6355084,7793160,200343636,69439652,5455264,39557439,Xn7,Xpw,45012703]⟩,⟨[Ya,Zg,Qa,Qk,QO,Qh,Qf,Qg,Qt,Wm,VR,Qe,QU,Ww,QE4,Zev,Qi9,Qal,QEY],[3,(-25732230),60301429,13321437,40373460,443950129,XlW,VD,100674349,9963866,4766313,5844870,20524856,147810549,10093365,4091448,11800953,34305258,10093365]⟩,⟨[Ya,Zg,Qa,Qk,QO,Qh,Qf,Qg,Qi,Qt,Qc,Qe,Wq,Wg,Qag,QU,Ww,ZQ5,QEY],[3,(-27118590),16231131,13321437,94407624,453913995,XlW,VD,78176730,188814945,4766313,5844870,10093365,4091448,68996757,38536244,67717475,11800953,WAZ]⟩,⟨[Ya,Zg,Qb,Qg,Qs,QUu,Qe,Wq,Wg,Qaz,Qjl,QnB,Qa6,Vy,Qha,Qr,QiA,QLz,XM],[2,336916026,Xax,X9V,Wip,91540192,WuA,WvJ,WtU,228850600,45770136,351322108,(-3177542),Wv9,35786088,605218618,256839194,91540192,102608144]⟩,⟨[Ya,Zg,Qb,Qp,Qh,Qg,Qs,QdH,Qe,Wq,Wg,Qaz,Qjl,QnB,Qa6,Vy,Qha,Qr,Q6o],[6,(-16608698),XVf,77434359,642097985,Vi1,ZAN,ZAN,WH9,WJF,WNJ,686551800,265730005,X5v,(-9532626),WAZ,XlW,1738221495,ZAN]⟩]
private theorem Y6:FQ.allOk 18 Jm=true:=by decide +kernel
private abbrev Je:List FQ.C:=[⟨[Yb,Zg,Qa,Qb,QO,Qh,XQ,Qf,Qg,Wm,QdH,Qc,Qe,Qag,QU,Qyv,Qun,WxB,Qay,Wxj],[16,(-3254832569),2088488204,4294930712,2772017388,4460593392,436263596,2645945752,76315831264,304,1842084368,997108352,358518784,5932614104,2461825428,96411584,X2W,641407647,277137472,1153525439]⟩,⟨[Yb,Zg,Qb,Qh,Qf,Qg,Qi,Qt,Qc,Qe,Qag,QU,Ww,Qyv,Qun,WxB,Qay,QkG,WFF],[6,(-381216591),1283401320,XUc,1319427354,Xup,584772948,584773062,WWY,WTd,1682365512,346421816,206743514,WWN,WTK,537508713,Q7v,ZNt,729552885]⟩,⟨[Yb,Zg,Qa,Qb,QO,Q6,Qf,Qg,Wm,QdH,Qc,Qe,Qag,QU,Qyv,Qun,Qv0,QRO,QkG,Wxj],[16,(-85727665),5240290808,3422403520,323588894,4460593392,3518472944,76315831264,304,1672931286,997108352,358518784,697450952,1589298236,83423837,X2W,12987747,277137472,169153082,X4w]⟩,⟨[Yb,Zg,Qa,Qb,Qh,Qf,Qg,Wm,Qc,Qe,Qag,QU,Ww,Qun,WFW,Qv0,QRO,QkG,WFF],[12,(-214216674),584773062,2566802640,3345445044,2638854708,57236873448,228,747831264,268889088,2195184444,692843632,998260090,311779656,854939469,72308688,ZFs,1381563276,1166719125]⟩,⟨[Yb,Zg,Qa,Qb,Q6,Qf,Qg,Wm,QdH,VR,Qe,QU,Ww,Qyv,Qun,Zev,Qi9,Qal,QkG,Wxj],[24,(-993664185),7860436212,5133605280,6690890088,5277709416,114473746896,456,2024013588,1495662528,537778176,2060358460,647177788,144617376,361386021,262173291,X2W,(-600305592),739112964,506003397]⟩,⟨[Yb,Zg,Qa,Qb,Qh,Qf,Qg,Wm,Qc,Qe,Qag,QU,Ww,Qyv,Qun,XfA,Qi9,QkG,WFF],[12,(-398542725),584773062,2566802640,3345445044,2638854708,57236873448,228,747831264,268889088,2195184444,692843632,998260090,72308688,311779656,782630781,ZFs,1381563276,1166719125]⟩,⟨[Yb,Zg,Qa,Qb,Z1,QO,Qh,Qf,Qg,Qi,Wm,QdH,Qc,Qe,Wq,Qag,QU,Xr,ZQ6,Wxj],[8,(-36108704),444993607,1766346659,110289798,187507704,51426514,1704091573,38157915632,2178870182,2178870334,X9r,498554176,179259392,48205792,569305072,849794017,ZFs,138568736,277137472]⟩,⟨[Yb,Zg,Qa,Qb,Qh,Qf,Qg,Qi,Wm,Qc,Qe,QU,Ww,Qyv,Qun,QCq,ZQ6,QkG,WFF],[6,(-171699048),292386531,1283401320,1305797949,1319427354,Xup,366924573,366924687,WWY,WTd,346421816,X4w,WWN,WTK,363743076,Q7v,ZNt,399897276]⟩]
private theorem Y8:FQ.allOk 19 Je=true:=by decide +kernel
end ProximityPrize.SubmissionBinaryLower
namespace ProximityPrize.SubmissionBinaryLower.ube.ubf
set_option autoImplicit false
set_option maxHeartbeats 70000000
set_option maxRecDepth 7200
theorem uDNk:Rules53 .p 32 ⟨1520269646,1086464867,-1276942795,439809118,623376032,-278787106,-393115467,-115130273,62319272,0,0,5000000000,-205974338,22407424,6025724,25981638,17321092⟩:=by
 constructor
 ·intro k r e w a H c b v i p T u z L xT yT h lev hb0 hz cost
  have A:=h.pay.pole.1
  have B:=h.oddLimit
  have D:=h.q.hc
  have F:=h.q.hL
  have I:=h.q.hi
  have J:=h.q.hX
  have K:=h.bi
  have M:=h.q.he.2
  have N:=h.so
  have Q:=h.cz
  have R:=h.q.he.1
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  norm_num[ubJ] at lev
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ez,ezr,erz,kz,kwz,az,ar⟩:=h.noG hz
  simp only[Mode53.zero,Zero,Mode53.spec] at cost
  rcases cost with ⟨t,l,x,y⟩|⟨t,l,x,qz,y⟩|⟨t,y⟩|⟨t,qz,y⟩|⟨t,y⟩|⟨t,x,y⟩|⟨t,qz,y⟩|⟨t,y⟩
  ·exact jnp16 Y5 0 I K h.q.hs N A ue yn D Q erz kwz l x y B
  ·exact jnp17 Y2 0 lev I K h.q.hs N A ue yn D erz kwz l x qz y B
  ·exact jnp17 Y2 1 lev I K h.q.hv.1 R A ur yn D Q F J erz t y B
  ·exact jnp17 Y2 2 lev K h.q.hr R N A ur D F J erz az ar t qz y B
  ·exact jnp17 Y2 3 lev K h.q.hr R N A ur D Q F J erz az ar t y B
  ·exact jnp17 Y2 4 lev I K M N A ue D Q F ez kwz t x y B
  ·exact jnp17 Y2 5 lev I K M N A ue D F J ez kwz t qz y B
  ·obtain s0|s0:=h.byR74 7
   ·exact jnp17 Y2 6 lev K h.q.hK M A uk D Q F J ez kwz t y B s0
   ·rcases h.vCases with s1|⟨s1,s11,s12,s13,s14,s15⟩
    ·rcases ubV hb0 (by have:=h.q.hH;omega) (-3) with s2|s2
     ·exact jnp17 Y2 7 lev I K N A D Q F J ezr erz y B s0 s1 s2
     ·obtain s3|s3:=step53 w 0;exact jnp17 Y4 0 lev I K N A ut D Q F J t y B s0 s1 s3;exact jnp17 Y4 1 lev I K M N A ut D Q F J t y B s0 s3
    ·obtain ⟨s16,s17,s18,_⟩:=hz.hv s1
     exact jnp17 Y4 2 lev I K N A uv ya D Q F J kz t y B s0 s11
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hb0 hg ie hw hf hp cost
  have A:=h.pay.pole.1
  have B:=h.oddLimit
  have D:=h.q.hi
  have F:=h.q.hX
  have I:=h.q.hc
  have J:=h.q.hL
  have K:=h.q.he.2
  have M:=h.q.hv.2
  have N:=h.bi
  have Q:=h.cz
  have R:=h.so
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  norm_num[ubJ] at lev
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ef,gr,her,lf⟩:=h.outside hg hw hf
  simp only[Mode53.far,Mode53.spec] at cost
  rcases ucN cost hp with ⟨t,y⟩|⟨t,j,y⟩|⟨t,l,y⟩|⟨t,y⟩;rcases hf with s0|s0;exact jnp18 Y3 0 lev D N K R A un uv I Q J F her t y B s0;exact jnp18 Y3 1 lev D N h.q.ha R A un uv ya cm Q J F her t y B s0;rcases hf with s0|s0;exact jnp18 Y3 2 lev D N M K R A uv I Q J F hg j y B s0;exact jnp18 Y3 3 lev D N M h.q.ha R A uv ya cm Q J F her j y B s0;rcases hf with s0|s0;exact jnp18 Y3 4 lev D N M K R A uv I Q F hg ef l y B s0;exact jnp18 Y3 5 lev D N M h.q.ha R A uv ya I Q F her t l y B s0;rcases hf with s0|s0;exact jnp18 Y3 6 lev D N K R A un uv I Q J F hg ef y B s0;exact jnp18 Y3 7 lev D N A un uv ya I Q J F ie hw ef her y B s0
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hg ie hk hs hv hL hX cost
  have A:=h.pay.pole.1
  have B:=h.oddLimit
  have D:=h.q.he.2
  have F:=h.q.hi
  have I:=h.bi
  have J:=h.so
  have K:=h.cz
  have N:=h.q.hc
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  norm_num[ubJ] at lev
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have rv:2*v≤r:=h.twoV73 hv
  obtain ⟨M,nu,lmu,xmu,nuq,rest,eqn⟩:=cost
  obtain g|g:=h.step hg
  ·specialize eqn g
   simp only[Mode53.spec,ubL,ubM] at eqn
   rcases eqn with ⟨t,y⟩|⟨t,l,x,y⟩|⟨t,l,x,y⟩|⟨l,x,y⟩
   ·rcases nu with s0|s0;exact jnp19 Y8 0 lev F I h.q.ha D h.q.hs J A ue ya N K hg hs lmu xmu t y s0;exact jnp19 Y8 1 lev I D J A un uv N K hg hs rv lmu xmu t y B s0
   ·rcases nu with s0|s0;exact jnp19 Y8 2 lev F I h.q.ha re J A ue ya N K hg hs lmu xmu l y B s0;exact jnp19 Y8 3 lev F I D J A ue N K hg hs rv xmu t l y B s0
   ·rcases nu with s0|s0;exact jnp19 Y8 4 lev F I re J A ue ya cm K hs rv lmu xmu x y g B s0;exact jnp19 Y8 5 lev F I D J A ue N K hg hs rv lmu xmu t y B s0
   ·rcases h.vCases with s0|⟨s0,s01,s02,s03,s04,s05⟩
    ·obtain s1|s1:=step53 i 0;obtain s2|s2:=step53 w 0;exact jnp18 Y3 8 lev I re J A un ue cm K hs l x y g B s0 s2;exact jnp18 Y3 9 lev I D re J A un ue cm K hs l x y g B s2;exact jnp18 Y3 10 lev I D re J A ue cm K hs rv l x y g B s1
    ·have s06:1≤e:=by have:=F;omega
     have s07:=hv s0
     exact jnp18 Y3 11 lev F I D J A ue cm K hs rv l x y g B s07
  ·have y:=rest (by have:=h.q.hH;omega)
   simp only[Mode53.spec,ubL,ubM] at y
   rcases nu with s0|s0;exact jnp19 Y8 6 lev F I h.q.hK h.q.ha D J A un ue ya N K h.q.hL hg hs hX y s0;exact jnp19 Y8 7 lev F I D J A un ue N K hs rv lmu xmu g y B s0
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hb0 high cost
  have A:=h.pay.pole.1
  have B:=h.q.hi
  have D:=h.q.he.2
  have F:=h.q.hL
  have I:=h.cz
  have J:=h.q.hX
  have K:=h.so
  have M:=h.q.hc
  have N:=h.bi
  have Q:=h.vCases
  have R:=h.q.hv.1
  have S:=h.oddLimit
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
   ·exact jnp18 Y3 12 lev B D K A ue ya M I hg high.eq high.w2 lm la y t l x
   ·exact jnp18 Y3 13 lev B D K A uv ya M I F hg high.eq high.w2 lm la y t x
   ·exact jnp18 Y3 14 lev B U D h.q.hs K A ut ya M I J hg high.eq la y t l
   ·exact jnp18 Y3 15 lev B U D h.q.hs K A ut ya M I F J hg high.eq la y t
   ·exact jnp18 Y3 16 lev B U R D K A ut ya M I hg high.eq la y t l x
   ·obtain s0|s0:=h.byR74 11
    ·rcases Q with s1|⟨s1,s11,s12,s13,s14,s15⟩
     ·obtain s2|s2:=h.byR74 10;exact jnp18 Y3 17 lev U R D K A ut ya M I F hg high.eq la y t x s2;obtain s3|s3:=ubS (ubj a) (by decide) 0;exact jnp18 Y3 18 lev B U R K A ut M I F hg high.eq la y t x s0 s3;exact jnp18 Y3 19 lev B N R D K A ut ya M I F hg high.eq y t x s3
     ·have s16:1≤e:=by have:=B;omega
      exact jnp18 Y3 20 lev B U K A ut ya M I F hg high.eq la y t x s11 s13
    ·exact jnp18 Y3 21 lev B N K A uv ya M I F high.eq high.w2 lm la y t x s0
   ·rcases Q with s0|⟨s0,s01,s02,s03,s04,s05⟩
    ·exact jnp18 Y3 22 lev B N A ut ya cm I J ie high.eq high.w2 lm g y t l s0
    ·have s06:1≤e:=by have:=B;omega
     exact jnp18 Y6 0 lev B N D A ut ya cm I J high.eq high.w2 g y t l s0 s01
   ·rcases se g t with ⟨eq7,y7⟩|ge8
    ·simp only at y7
     rcases Q with s0|⟨s0,s01,s02,s03,s04,s05⟩
     ·exact jnp18 Y6 1 lev B N A ut ya cm I F J ie high.eq high.w2 lm g y7 eq7 s0
     ·have s06:1≤e:=by have:=B;omega
      exact jnp18 Y6 2 lev B N D A ut ya cm I F J high.eq high.w2 g y7 eq7 s0 s01
    ·exact jnp18 Y6 3 lev B N K A un uv ya cm I F J high.w2 high.w5 lm g y ge8
  ·have y:=rest (by have:=h.q.hH;omega)
   simp only[Mode53.spec,ubL,ubM] at y
   have top:=hb2 g
   rcases top with s0|⟨s0,s02⟩|s0
   ·exact jnp18 Y6 4 lev B N D K A uv ya I F J high.w2 lm la g cg y s0
   ·exact jnp18 Y6 5 lev B N D K A ut ya I J high.w2 lm la g cg y s0 s02
   ·rcases Q with s1|⟨s1,s11,s12,s13,s14,s15⟩
    ·exact jnp18 Y6 6 lev B N K A ut ya I F J high.w2 high.w5 lm g cg y s0 s1
    ·have s16:1≤e:=by have:=B;omega
     exact jnp18 Y6 7 lev B N D A ut ya I F J high.eq high.w2 la cg y s0 s11 s13
  ·have y:=rest (by have:=h.q.hH;omega)
   simp only[Mode53.spec,ubL,ubM] at y
   have top:=hb3 g
   rcases top with s0|⟨s0,s02,s03⟩|s0
   ·exact jnp18 Y6 8 lev B D K A uv ya I F J high.eq high.w2 lm la g cg y s0
   ·rcases Q with s1|⟨s1,s11,s12,s13,s14,s15⟩
    ·exact jnp18 Y6 9 lev B N K A ut ya cm I high.eq lm la g y s0 s02 s03 s1
    ·have s16:1≤e:=by have:=B;omega
     exact jnp18 Y6 10 lev B N D A ut ya I high.w2 lm la g cg y s02 s03 s11 s13
   ·exact jnp18 Y6 11 lev B N D K A ut ya cm I F J high.w2 high.w5 lm g y s0
  ·have y:=rest (by have:=h.q.hH;omega)
   simp only[Mode53.spec,ubL,ubM] at y
   exact jnp18 Y6 12 lev B N D K A uv ya cm I F J high.w2 high.w5 lm la cg y
theorem uDNl:Rules53 .p 32 ⟨151304885,119959276,-302609309,71572176,79732529,-151304665,-42853124,0,1588771,0,0,5000000000,-39939497,1948290,3364455,1363816,3933651⟩:=by
 constructor
 ·intro k r e w a H c b v i p T u z L xT yT h lev hb0 hz cost
  have A:=h.pay.pole.1
  have B:=h.q.hi
  have D:=h.q.hc
  have F:=h.q.hL
  have I:=h.q.hX
  have J:=h.q.he.2
  have K:=h.bi
  have M:=h.cz
  have N:=h.so
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  norm_num[ubJ] at lev
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ez,ezr,erz,kz,kwz,az,ar⟩:=h.noG hz
  simp only[Mode53.zero,Zero,Mode53.spec] at cost
  rcases cost with ⟨t,l,x,y⟩|⟨t,l,x,qz,y⟩|⟨t,y⟩|⟨t,qz,y⟩|⟨t,y⟩|⟨t,x,y⟩|⟨t,qz,y⟩|⟨t,y⟩
  ·exact jnp14 Y9 0 B K A un ue D M ezr erz kwz t l x y
  ·exact jnp15 Y7 0 lev B K A D ez ezr erz kz kwz t l x qz y
  ·exact jnp17 Y4 3 lev B K A un ue yn D M F I ezr erz t y h.oddLimit
  ·exact jnp15 Y7 1 lev B K A cm F I ez ezr erz kz kwz t qz y
  ·exact jnp15 Y7 2 lev B K A un D M F I ez ezr erz kwz t y
  ·exact jnp15 Y7 3 lev B K J A uv D M F ez kz kwz t x y
  ·exact jnp15 Y7 4 lev B N A ue D F I ez ezr erz kwz t qz y
  ·obtain s0|s0:=h.byR74 7
   ·exact jnp15 Y7 5 lev J N A ut D M F I ez kz kwz t y s0
   ·rcases h.vCases with s1|⟨s1,s11,s12,s13,s14,s15⟩
    ·rcases ubV hb0 (by have:=h.q.hH;omega) (-3) with s2|s2
     ·exact jnp15 Y7 6 lev B K J A uv D M F I ez kz y s0 s2
     ·obtain s3|s3:=step53 w 0;exact jnp15 Y7 7 lev B J N A ut D M F I y s0 s1 s2 s3;exact jnp15 Y7 8 lev B h.b0 J N A ut D M F I y s0 s1 s3
    ·obtain ⟨s16,s17,s18,_⟩:=hz.hv s1
     exact jnp15 Y7 9 lev B K A uv D M F I ez kz t y s0 s16
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hb0 hg ie hw hf hp cost
  have A:=h.pay.pole.1
  have B:=h.q.he.2
  have D:=h.q.hi
  have F:=h.q.hX
  have I:=h.q.hv.2
  have J:=h.q.hL
  have K:=h.cz
  have M:=h.so
  have N:=h.b0
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  norm_num[ubJ] at lev
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ef,gr,her,lf⟩:=h.outside hg hw hf
  simp only[Mode53.far,Mode53.spec] at cost
  rcases ucN cost hp with ⟨t,y⟩|⟨t,j,y⟩|⟨t,l,y⟩|⟨t,y⟩;rcases hf with s0|s0;exact jnp16 Y5 1 lev D h.bi h.q.hK B M A un uv cm K J F her y s0;exact jnp17 Y4 4 lev D N h.q.ha B M A un uv cm K J F ef her y s0;rcases hf with s0|s0;exact jnp16 Y5 2 lev D N I B M A uv cm K J F ef her y s0;exact jnp17 Y4 5 lev D N I h.q.ha B M A uv cm K J F her j y s0;rcases hf with s0|s0;exact jnp16 Y5 2 lev D N I B M A uv cm K J F ef her y s0;exact jnp17 Y4 6 lev D N I B M A un av h.q.hc K F hg t l y s0;exact jnp16 Y5 3 lev D h.bi I B A uv cm K J F hw ef gr t y
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hg ie hk hs hv hL hX cost
  have A:=h.pay.pole.1
  have B:=h.q.he.2
  have D:=h.q.hi
  have F:=h.q.hv.2
  have I:=h.so
  have J:=h.cz
  have K:=h.b0
  have N:=h.q.hc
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
   ·rcases nu with s0|s0;exact jnp18 Y6 13 lev D K F Q B I A uv N J hg hs lmu xmu t y s0;exact jnp17 Y4 7 lev K F B I A un uv N J hg hs lmu xmu t y s0
   ·rcases nu with s0|s0;exact jnp18 Y6 14 lev D K F Q B I A uv N J hg hs xmu t l y s0;exact jnp17 Y4 8 lev D K F B I A uv N J hg hs xmu t l y s0
   ·rcases nu with s0|s0;exact jnp18 Y6 15 lev D K Q B I A uv ue cm J hs rv lmu x y g s0;exact jnp17 Y4 9 lev D K F B I A uv N J hg hs lmu xmu t y s0
   ·rcases h.vCases with s0|⟨s0,s01,s02,s03,s04,s05⟩
    ·obtain s1|s1:=step53 i 0;obtain s2|s2:=step53 w 0;exact jnp16 Y5 4 lev h.bi re I A un ue cm J hk l x y g s0 s2;exact jnp16 Y5 5 lev K B re I A ut cm J hs l x y g s1 s2;obtain s2|s2:=step53 w 1;exact jnp16 Y5 6 lev K B re I A ut cm J l x y g s0 s1 s2;exact jnp16 Y5 7 lev K B re I A ut cm J hs l x y g s0 s2
    ·have s06:1≤e:=by have:=D;omega
     have s07:=hv s0
     obtain s1|s1:=h.byR74 0;exact jLb fun O=>FQ.f2 Ja 0 B s07 s1;obtain s2|s2:=ubS (ubj a) (by decide) 0;obtain s3|s3:=step53 w 0;exact jnp16 Y5 8 lev D h.bi F I A uv cm J hk l x y g s1 s3;exact jnp16 Y5 9 lev h.bi F B I A ut cm J hs l x y g s03 s3;exact jLb fun O=>FQ.f2 Ja 1 ya s01 s2
  ·have y:=rest (by have:=h.q.hH;omega)
   simp only[Mode53.spec,ubL,ubM] at y
   rcases nu with s0|s0;exact jnp18 Y6 16 lev D K Q B I A un uv N J h.q.hL h.q.hX hg hs rv y s0;exact jnp17 Y4 10 lev D K B I A un uv cm J hs rv lmu xmu g y s0
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hb0 high cost
  have A:=h.pay.pole.1
  have B:=h.q.he.2
  have D:=h.q.hv.2
  have F:=h.q.hL
  have I:=h.q.hX
  have J:=h.cz
  have K:=h.q.hi
  have M:=h.so
  have N:=h.b0
  have Q:=h.bi
  have R:=h.q.hc
  have S:=h.q.hp
  have U:=h.vCases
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
   ·exact jnp17 Y4 11 lev N D B M A uv R J hg high.eq hw la y t l x
   ·exact jnp17 Y4 12 lev N D B M A uv R J F hg high.eq hw la y t x
   ·exact jnp17 Y4 13 lev N D B M A uv R J I hg high.eq hw la y t l
   ·exact jnp17 Y4 14 lev K N D B M A uv R J F I hg high.eq la y t
   ·exact jnp17 Y4 15 lev N D B M A un uv R J hg high.eq la y t l x
   ·obtain s0|s0:=ubS S (by decide) 11
    ·rcases U with s1|⟨s1,s11,s12,s13,s14,s15⟩
     ·obtain s2|s2:=ubS S (by decide) 10;exact jLb fun O=>FQ.f10 Jo 0 lev N h.q.hv.1 D h.q.ha B M hg high.eq t s2;exact jnp17 Y4 16 lev N B M A ut cm J F high.eq la g y t x s1 s2
     ·have s16:1≤e:=by have:=K;omega
      exact jLb fun O=>FQ.f7 Jb 0 lev B hg high.eq t s0 s11 s13
    ·exact jnp16 Y5 10 lev K N D B M A uv cm J F g y t x s0
   ·exact jnp17 Y4 17 lev K Q B M A ut cm J I high.w2 lm la g y t l
   ·rcases se g t with ⟨eq7,y7⟩|ge8
    ·simp only at y7
     rcases U with s0|⟨s0,s01,s02,s03,s04,s05⟩
     ·exact jnp17 Y4 18 lev Q B A ut av cm J F I high.eq high.w2 lm g y7 eq7 s0
     ·have s06:1≤e:=by have:=K;omega
      exact jnp17 Y4 19 lev K Q B A ut cm J F I high.eq high.w2 g y7 eq7 s0 s01
    ·exact jnp16 Y5 11 lev K Q B A un uv cm J F I high.w2 high.w5 g y ge8
  ·have y:=rest (by have:=h.q.hH;omega)
   simp only[Mode53.spec,ubL,ubM] at y
   have top:=hb2 g
   rcases top with s0|⟨s0,s02⟩|s0
   ·exact jnp17 Y4 20 lev K N D B M A uv J F I high.eq la g cg y s0
   ·obtain s1|s1:=ubS S (by decide) 22;exact jnp17 Y4 21 lev N D B M A ut J I high.eq la g cg y s0 s02 s1;exact jnp17 Y4 22 lev N D B M A un uv J I high.eq la cg y s0 s02 s1
   ·rcases U with s1|⟨s1,s11,s12,s13,s14,s15⟩
    ·obtain s2|s2:=ubS S (by decide) 20;exact jnp17 Y4 23 lev Q D h.q.ha B A ut J F I high.w2 high.w5 lm cg y s0 s2;obtain s3|s3:=ubS (ubj a) (by decide) 0;obtain s4|s4:=step53 e 0;exact jnp16 Y5 12 lev K Q A ut J F I high.w2 high.w5 g cg y s0 s1 s4;obtain s5|s5:=step53 i 0;obtain s6|s6:=step53 a 0;exact jnp17 Y4 24 lev K Q A ut J F I high.eq lm g cg y s0 s1 s2 s6;exact jnp17 Y4 25 lev Q B A ut J F I high.eq lm g cg y s0 s1 s5 s6;exact jnp18 Y6 17 lev Q A ut ay J F I high.eq lm g cg y s0 s1 s2 s3 s5;exact jnp18 Y6 18 lev Q D B A ut ya J F I high.eq lm g cg y s0 s1 s3
    ·have s16:1≤e:=by have:=K;omega
     obtain s2|s2:=ubS S (by decide) 21;exact jnp16 Y5 13 lev K Q B A ut J F I high.w2 g cg y s0 s1 s2;exact jnp17 Y4 26 lev K Q B A uv J F I high.eq high.w2 g cg y s0 s11 s2
  ·have y:=rest (by have:=h.q.hH;omega)
   simp only[Mode53.spec,ubL,ubM] at y
   have top:=hb3 g
   rcases top with s0|⟨s0,s02,s03⟩|s0;exact jnp17 Y4 27 lev K N D B M A uv J F I high.eq la g cg y s0;exact jnp17 Y4 28 lev K N B M A uv cm J high.eq high.w2 la g y s0 s02 s03;exact jnp17 Y4 29 lev K B M A ut uv cm J F I high.eq high.w2 la g y s0
  ·have y:=rest (by have:=h.q.hH;omega)
   simp only[Mode53.spec,ubL,ubM] at y
   exact jnp17 Y4 30 lev N D B M A uv J F I high.eq hw high.w2 la g cg y
end ProximityPrize.SubmissionBinaryLower.ube.ubf
