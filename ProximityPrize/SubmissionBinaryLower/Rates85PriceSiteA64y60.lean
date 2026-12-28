import ProximityPrize.SubmissionBinaryLower.FarkasCore
import ProximityPrize.SubmissionBinaryLower.Extra53
import ProximityPrize.SubmissionBinaryLower.AffineZero68
import ProximityPrize.SubmissionBinaryLower.Rates85EdgePrice70
import ProximityPrize.SubmissionBinaryLower.Rates85PayCore85
import ProximityPrize.SubmissionBinaryLower.Rates85TMoveShape69
set_option Elab.async false
set_option linter.all false
private abbrev _c:=ProximityPrize.SubmissionBinaryLower.FQ.C.mk
open ProximityPrize.SubmissionBinaryLower.uiD
private theorem ab {a b:ℤ} (u:a<b->False):b<=a:=Int.not_lt.mp u
namespace ProximityPrize.SubmissionBinaryLower
private def Yf:FQ.R:=.lt (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.mul 9274189124 WN) (.mul 8877626426 QI)) (.mul (-9208833394) QJ)) (.mul 3741669314 QH)) (.mul 3925624404 WD)) (.mul (-3127236532) QF)) (.mul (-797185610) WO)) (.mul 2299136591 QQ)) (.mul 312698181 Q8)) (.mul 1103587684 Q4)) (.mul 199693090 QS)) (.mul 183930928 QP)) Qn
private def Yd:FQ.R:=.lt (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.mul 9274189124 WN) (.mul 8877626426 QI)) (.mul (-9208833394) QJ)) (.mul 3741669314 QH)) (.mul 3925624404 WD)) (.mul (-3127236532) QF)) (.mul (-797185610) WO)) (.mul 2299136591 QQ)) (.mul 312698181 Q8)) (.mul (-3557734147) QT)) (.mul 1103587684 Q4)) (.mul 199693090 QS)) (.mul 183930928 QP)) Qn
private def Ya:FQ.R:=.lt (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.mul 9274189124 WN) (.mul 8877626426 QI)) (.mul (-9208833394) QJ)) (.mul 3741669314 QH)) (.mul 3925624404 WD)) (.mul (-3127236532) QF)) (.mul (-797185610) WO)) (.mul 2299136591 QQ)) (.mul 312698181 Q8)) (.mul (-3557734147) Q0)) (.mul 1103587684 Q4)) (.mul 199693090 QS)) (.mul 183930928 QP)) Qn
private def Yu:FQ.R:=.lt (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.mul 9274189124 WN) (.mul 8877626426 QI)) (.mul (-9208833394) QJ)) (.mul 3741669314 QH)) (.mul 3925624404 WD)) (.mul (-3127236532) QF)) (.mul (-797185610) WO)) (.mul 2299136591 QQ)) (.mul 312698181 Q8)) (.mul (-3557734147) Wk)) (.mul 1103587684 Q4)) (.mul 199693090 QS)) (.mul 183930928 QP)) Qn
private def Ym:FQ.R:=.le ZVz QP
private def Yk:FQ.R:=.le WGy QP
private def Yl:FQ.R:=.le (.add ZfQ VC) QP
private abbrev Jj:List FQ.C:=[_c [Vi,Zh] [1,1]]
private theorem Jh:FQ.YKv 1 Jj=true:=by decide +kernel
private abbrev Jk:List FQ.C:=[_c [QmD,Wxc,W0s] [1,1,1]]
private theorem Jg:FQ.YKv 2 Jk=true:=by decide +kernel
private abbrev Jo:List FQ.C:=[_c [Yf,X2,Qa,Qh,Qf,WK,Qc,Qe,W2,WY,WQ,QnO,Qa9,X7,Qr] [1,45989299,1210332708,3127236532,396562698,3128438794,XsH,1103587684,199693090,220728036,3525001492,981406101,183930928,312698181,7181126530],_c [Yf,X2,Qa,Qb,Qs,WK,Qc,Qe,W2,QC,WY,WQ,QnO,Qa9,QZV] [2,1096964537,8675138480,793125396,Xaw,XyS,Xya,ZFL,Z7q,10274416820,4071624984,10276821344,2967798141,ZJm,4019943756],_c [Yf,Qa,Qb,Qs,WK,Qc,Qe,W2,QC,WY,WQ,QnO,Qa9,Z2,QdV] [2,8675138480,793125396,1722360899,2812155790,Xya,ZFL,Z7q,5886558672,6265554058,5888963196,1870833604,ZJm,1096964537,367914392],_c [Yf,X2,Qa,Qh,Qf,Qg,Wm,Qc,W2,Qz,WY,WQ,QnO,Wqw,QbY] [4,460546185,6689828716,1843688836,1586250792,1250792724,8816759408,9196546364,798772360,1848497884,13396667320,3434748676,1259310081,4414350736,735723712],_c [Yf,X2,Qa,Qh,Qf,Qg,Qt,WK,Qc,Qe,W2,WY,WQ,XeI,WOO] [3,1978600632,3630998124,ZtP,1189688094,Www,7181126530,2204189852,Zsi,Wuj,Wvt,7843310638,10575004476,2944218303,Wvg]]
private theorem Jf:FQ.YKv 14 Jo=true:=by decide +kernel
private abbrev Jp:List FQ.C:=[_c [Yf,Qa,Qf,Qg,Wm,WOY,Qc,Qe,Qz,Qu,WY,WQ,Qd,Ql,WFI] [1,1672457179,396562698,312698181,2204189852,399193936,XsH,1103587684,462124471,460922209,2888244621,60299297,199693090,183930928,399193936],_c [Yf,X2,Qa,Qh,Qf,Qs,Qt,WK,Qc,Qe,W2,WY,QnO,Qa9,QnF,Qf7] [3,2781719016,14206002600,ZtP,1189688094,Www,5930333806,1578793490,Zsi,Wuj,Wvt,8468707000,5587969422,Wvg,21150008952,10575004476],_c [Yd,X2,Qa,Qk,Z1,Qh,Qf,Qg,Qi,Qt,Qc,Qe,W2,QgR,WOO,Qph] [2,1686957345,5912934253,801245824,4294596188,1960958403,1594371220,Xaw,5783304320,12040181908,Xya,ZFL,Z7q,4293514661,ZJm,3557734147],_c [Yd,X2,Qa,Qk,Qf,Qg,Qi,Qt,Qc,Qc9,Qe,W2,QgR,Qfe,QbY,Qph] [6,7767189202,19327081780,6698333660,9077709848,QG8,171528208,18942160972,10618261504,3176558042,QFU,QFo,18763419192,1073649047,Qzw,9084923420],_c [Yd,X2,Qa,Qk,Qf,Qg,WK,Wm,Qc9,Qe,Qy,Ww,QiI,Yk,VH,Qr] [3,6399,4824293004,3347964568,4537652662,Www,3606786,ZtP,Zsi,Wuj,(-2146095832),4541259448,Wvt,Wvg,3775792668,393370638],_c [Yd,X2,Qa,Qk,Qh,Qf,Qs,Wm,Qc9,Qe,Qy,Ww,QiI,Yk,VH,QaB] [3,6399,6696875304,Zok,1872582300,ZpR,Www,7509127296,Zsi,Wuj,(Zhu),4735540243,Wvt,Wvg,3775792668,1679503767],_c [Yd,X2,Qa,Qk,Qf,Qt,Wm,Qc9,Qe,Qy,Ww,QiI,Yk,VH,X7,Qr] [3,6399,4824293004,Zok,ZpR,3606786,ZtP,Zsi,Wuj,(Zhu),4542461710,Wvt,Wvg,3775792668,Www,382550280],_c [Yd,X2,Qa,Qb,Qh,Qs,Qc9,Qe,QA,Qa7,VH,QbY,Qbp,Qd,QY,QD] [2,21813672,8677543004,793125396,5314195644,Xaw,Xya,ZFL,6727016298,470138710,4397749952,ZJm,(-1870834657),Z7q,(-8490398404),XyS]]
private theorem Jd:FQ.YKv 15 Jp=true:=by decide +kernel
private abbrev Jq:List FQ.C:=[_c [Yf,X2,Qa,Qb,Qf,Qg,Wm,QgC,Qc,Qz,Qu,WY,Qd,Wqw,QbY,Qdb] [2,4232,3284615061,60299297,732826099,Xaw,4528978298,798387872,Xya,863949645,861545121,6017686430,Z7q,ZFL,ZJm,798387872],_c [Yf,X2,Qa,Qb,Qo,Qg,Xq,QgC,Qc,Qe,W2,Qz,Qu,Qfa,Qa9,Qdb] [2,1053,2551788962,793125396,2954360330,Xaw,2997315248,1564219397,Xya,ZFL,Z7q,131123546,9077709848,(-1870834657),ZJm,1564219397],_c [Yf,X2,Qa,Qf,Qg,Qt,Xq,QgC,Qc,W2,Qu,WY,Qfa,Wqw,QbY,Qdb] [1,481962431,1210332708,396562698,312698181,924248942,1102094926,1211453283,XsH,199693090,3127236532,221930298,(-681653405),1103587684,183930928,1211453283],_c [Yf,X2,Qa,Qf,Qg,Qt,Xq,QgC,Qc,Qe,W2,Qu,WY,WPe,QbY,Qdb] [1,60028152,1210332708,396562698,312698181,924248942,1102094926,1211453283,XsH,1103587684,199693090,3127236532,221930298,681653405,183930928,1211453283],_c [Ya,X2,Qa,Qk,QB,Qh,Qf,Qg,Qt,Wy,Qc,Qfg,Qe,W2,QgR,WOO,Qmp] [1,138260646,3661685153,1474271959,372177033,275261175,1870834657,312698181,1024022752,701472014,888700538,1410436053,1103587684,199693090,2851975357,183930928,1073649047],_c [Ya,X2,Qa,Qk,QB,Qf,Qg,Qt,Wy,Qc,Qfg,Qe,W2,QgR,Qfe,QbY,Qmp] [2,166416822,7653683716,2838439448,634249596,3631564844,Xaw,2708672324,1182735088,1116774256,3481498926,ZFL,Z7q,6254473064,55052235,ZJm,1816984684],_c [Yd,X2,Qa,Qk,Qh,Qf,Qg,Qt,Qc,Qe,QcW,Qy,Ww,QCy,QZY,Qk0,Qeh] [3,9045145872,324713346,Zok,ZtP,ZpR,Www,9385316382,Zsi,Wuj,17089376067,(Zhu),42882052,Wvt,6341565357,Wvg,6940644627],_c [Yd,X2,Qa,Qk,Qh,Qf,Qg,Qt,Qc,Qe,QcW,Qy,Ww,WPN,Qyo,Qmr,Qeh] [3,4406245353,324713346,Zok,ZtP,ZpR,Www,9385316382,Zsi,Wuj,17089376067,(Zhu),42882052,6940644627,Wvt,Wvg,6940644627],_c [Yd,X2,Qa,Qk,Qh,Qf,Qg,Qt,Qc,Qe,QcW,Qy,Ww,QCy,Q2X,Ym,Qeh] [3,1328150214,324713346,Zok,ZtP,ZpR,Www,9385316382,Zsi,Wuj,17089376067,(Zhu),42882052,Wvt,6341565357,Wvg,6940644627],_c [Yd,X2,Qa,Qk,Qh,Qf,Qg,Qt,Qc9,Qe,Qy,Ww,QCy,QH6,Yl,Qeh,XGq] [3,1604052978,324713346,Zok,ZtP,ZpR,Www,9385316382,Zsi,Wuj,(Zhu),42882052,Wvt,3034866684,Wvg,6940644627,5237979789],_c [Yd,X2,Qa,Qk,Qh,Qf,Qg,Qt,Wm,Qe,Qy,Ww,QH6,Yl,Qeh,Qis,Qgf] [3,3862562232,4216086052,Zok,1598964184,ZpR,Www,1602570970,7782745412,Wuj,(Zhu),3934254758,3034866684,Wvg,Qzw,Wvt,(-6897409773)],_c [Yd,X2,Qa,Qk,Qf,Qg,WK,Wm,Qe,Qy,Ww,Yl,Qeh,Qis,QhZ,Qj9,Qr] [3,19143,2617121868,3347964568,4537652662,Www,3606786,ZtP,Wuj,(-2146095832),2334088312,Wvg,Qzw,Wvt,(-735730093),XsH,4807712910],_c [Yd,X2,Qa,Qk,Qh,Qf,Qs,Wm,Qe,Qy,Ww,Yl,Qis,Qve,QhZ,Qj9,QaB] [3,19143,6696875304,Zok,1872582300,ZpR,Www,7509127296,Wuj,(Zhu),4735540243,Wvg,Wvt,Qzw,(-735730093),XsH,1679503767],_c [Yd,X2,Qa,Qk,Qf,Qt,Wm,Qe,Qy,Ww,Yl,Qeh,Qis,QhZ,Qj9,X7,Qr] [3,19143,2617121868,Zok,ZpR,3606786,ZtP,Wuj,(Zhu),2335290574,Wvg,Qzw,Wvt,(-735730093),XsH,Www,4796892552],_c [Yd,X2,Qa,Qk,Qh,Qf,Qg,Qt,Wm,Qc9,Qe,Qy,Ww,Yl,Qeh,Qis,QIc] [3,6069752511,4216086052,Zok,1598964184,ZpR,Www,1602570970,7782745412,3862543089,Wuj,(Zhu),3934254758,Wvg,Qzw,Wvt,3034866684],_c [Ya,X2,Qk,Qh,Qs,Qt,Wy,WK,Qc,Qe,Qfm,Zm,VG,XV,QbY,W0l,Qd] [3,1580126719,11494771118,2957749928,Www,736038370,1521543388,2208458762,Zsi,Wuj,4890883423,(-7618582808),81730062,6342229606,Wvg,916977508,Wvt],_c [Ya,X2,Qa,Qk,Qh,XQ,Qs,Qt,Wy,Qc,Qe,W2,Qfm,Zm,XV,QbY,W0m] [60,12361937029,3763077028,216971590036,67251515962,11859594430,18761890860,31407676752,39591623056,137948195460,66215261040,11981585400,106484549208,(-159974299014),120382675958,11035855680,15925892699],_c [Ya,X2,Qk,Qh,XQ,We,Qs,Qt,Wy,Qc,Qe,Qfm,Zm,XV,QbY,Qxd,Qd] [14,2277703356,52006499252,15002122936,2453648948,3763077028,4377774534,5070611692,8736301776,32187912274,15450227576,25222702518,(-37515490288),28779188512,2575032992,3747400605,2795703260],_c [Ya,X2,Qa,Qk,Qh,Qg,Qs,Qt,Wy,Qc,Qe,W2,Qfm,Zm,VG,XV,Qmr] [6,1747126570,2189176905,20070639696,4686435893,1440169413,436019673,6580156185,3772812411,QG0,QFU,QFo,2945285110,(-6441894282),2851975357,11225007942,Qzw],_c [Ya,X2,Qk,Qg,Qt,WK,Xq,Wm,Qc,Qfg,Qe,Zm,QA,VG,XV,.le QD4 QP,Qd] [20,1404510172,62252059274,6253963620,31995047424,4650073046,1400284644,23123086122,36351386312,9631345508,22071753680,(-22101692914),2953748497,4329987901,35091656617,3678618560,3993861800],_c [Ya,X2,Qa,Qk,Qj,Qh,Qf,Qs,Wy,Qc,Qe,W2,Qfm,Zm,XV,Qk0,Qif] [30,551752527,394648,119854614428,41712989908,35302492444,14722288336,9380945430,25030424320,68974097730,33107630520,5990792700,60358031262,(-83545027836),58514603516,5517927840,8555926071],_c [Ya,X2,Qa,Qb,QB,Qh,Wy,Qfg,Qe,Zm,VG,QgH,QbY,Qbp,Qd,X7,Qr] [6,65441016,16647312630,QMo,3128438794,6557270550,QYE,QG0,QFU,27233129544,12206148642,13193249856,Qzw,(QL3),QFo,QG8,WiH],_c [Ya,X2,Qb,QB,Qs,Wy,Qfg,Qe,QA,QcI,VG,QgH,QbY,Qbp,Qd,Qmu,QE5] [222,542632520484,88036918956,777982133476,69418996182,185225139968,510408323202,244996465848,288011256169,2504737627,85372141540,(-52060958220),40832666016,(-207662646927),44331865980,707090848824,810316804338],_c [Ya,X2,Qa,Qb,Qg,Wy,Qfg,Qe,Zm,QA,VG,QgH,QbY,Qbp,Qd,Qmu,Qk4] [30,61477040820,25498954232,11896880940,9380945430,31284387940,68974097730,33107630520,130323837820,55253000364,45879871112,114886117872,5517927840,(-46407470577),5990792700,23968612424,73379802888],_c [Ya,Qa,Qb,QB,Qg,Wy,Qfg,Qe,QA,VG,QgH,QbY,Qbp,Qd,Qmu,QaA,QaK] [510,1454504897832,202246975980,703207482360,159476072310,531834594980,1172559661410,562829718840,775542644624,57514073292,411828460392,93804773280,(-357869460247),101843475900,0xf761ed3438,476773509152,587623156900],_c [Ya,Qa,Qb,QB,Qg,Wy,Qfg,Qe,Zm,VG,QgH,QbY,Qbp,Qd,Qmu,Qr,Vg] [6,14537903632,QMo,5237847792,QG8,QYE,QG0,QFU,22916150024,10031298628,QQa,Qzw,(QL3),QFo,4316979520,44679143256,98161524],_c [Ya,X2,Qa,Qb,Qs,Wy,Qfg,Qe,QA,QcI,QgH,QbY,Qbp,Qd,Qmu,QbL,Qxq] [18,196323048,47620606960,7138128564,5628567258,15018254592,41384458638,19864578312,30065866606,4231248390,39579749568,3310756704,(-16837511913),3594475620,30477280076,(-15459025484),13126799356],_c [Ya,X2,Qb,QB,Qh,Qg,Wy,Qfg,Qe,QA,QcI,VG,QgH,QbY,Qbp,Qd,QE5] [6,28429998472,QMo,19775751424,46639072832,QG8,QYE,QG0,QFU,12249030694,2996819770,8677543004,(-15171307600),Qzw,(QL3),QFo,42546836184],_c [Ya,X2,Qa,Qb,QB,Qg,Wy,Qc,Qe,QA,VG,QbY,Qbp,Qd,Qr,QiA,QZ3] [24,108214041672,147909145551,9517504752,39011704294,7504756344,25027510352,55179278184,26486104416,1114674027,21346404882,4414342272,(-22450015884),4792634160,191525794996,53707271886,107817844149],_c [Ya,Qb,QB,Qh,Qg,Wy,Qfg,Qe,Zm,VG,QgH,QbY,Qbp,Qd,Qr,Qyg,QaK] [6,QMo,WZO,Wtw,QG8,QYE,QG0,QFU,WW5,WUe,QQa,Qzw,(QL3),QFo,WiH,WSC,WUS],_c [Ya,Qa,Qb,QB,Qg,Wy,Qfg,Qe,Zm,VG,QgH,QbY,Qbp,Qd,Qr,Vg,.le Q9 (.k 89)] [6,Wtw,QMo,920868272,QG8,QYE,QG0,QFU,22916150024,10031298628,QQa,Qzw,(QL3),QFo,WiH,8732120564,4316979520],_c [Ya,Qb,QB,Qh,Qg,Wy,Qfg,Qe,Zm,VG,QgH,QbY,Qbp,Qd,Qr,.le W19 Q9,Qj0] [6,QMo,WZO,Wtw,QG8,QYE,QG0,QFU,WW5,WUe,QQa,Qzw,(QL3),QFo,WiH,WSC,WUS]]
private theorem Y8:FQ.YKv 16 Jq=true:=by decide +kernel
private abbrev Jr:List FQ.C:=[_c [Ya,Qa,Qb,QB,Qg,Wy,Qfg,Qe,Zm,VG,QgH,QbY,Qbp,Qd,Qr,QfG,VuR] [6,Wtw,QMo,920868272,QG8,QYE,QG0,QFU,22916150024,10031298628,QQa,Qzw,(QL3),QFo,WiH,8732120564,4316979520],_c [Ya,Qb,QB,Qh,Qg,Wy,Qfg,Qe,Zm,VG,QgH,QbY,Qbp,Qd,Qr,.le (.add (.k 93) Q1) Q9,Vcg] [6,QMo,WZO,Wtw,QG8,QYE,QG0,QFU,WW5,WUe,QQa,Qzw,(QL3),QFo,WiH,WSC,WUS],_c [Ya,Qa,Qb,QB,Qg,Wy,Qfg,Qe,Zm,VG,QgH,QbY,Qbp,Qd,Qr,Zvh,.le Q9 (.k 97)] [6,Wtw,QMo,920868272,QG8,QYE,QG0,QFU,22916150024,10031298628,QQa,Qzw,(QL3),QFo,WiH,8732120564,4316979520],_c [Ya,Qb,QB,Qh,Qg,Wy,Qfg,Qe,Zm,VG,QgH,QbY,Qbp,Qd,Qr,.le (.add (.k 97) Q1) Q9,Zes] [6,QMo,WZO,Wtw,QG8,QYE,QG0,QFU,WW5,WUe,QQa,Qzw,(QL3),QFo,WiH,WSC,WUS],_c [Ya,Qa,Qb,Qg,Wy,Qfg,Qe,Zm,QA,VG,QgH,QbY,Qbp,Qd,Qr,Zd1,.le Q9 (.k 101)] [6,24553165080,QMo,QG8,QYE,QG0,QFU,21074413480,1381302408,9110430356,QQa,Qzw,(QL3),QFo,43470913144,9652988836,4777413656],_c [Ya,Qb,QB,Qh,Qg,Wy,Qfg,Qe,Zm,VG,QgH,QbY,Qbp,Qd,Qr,.le (.add (.k 101) Q1) Q9,QCz] [6,QMo,WZO,Wtw,QG8,QYE,QG0,QFU,WW5,WUe,QQa,Qzw,(QL3),QFo,WiH,WSC,WUS],_c [Ya,Qa,Qb,Qg,Wy,Qfg,Qe,Zm,QA,VG,QgH,QbY,Qbp,Qd,Qr,QnV,.le Q9 (.k 105)] [6,24553165080,QMo,QG8,QYE,QG0,QFU,21074413480,1381302408,9110430356,QQa,Qzw,(QL3),QFo,43470913144,9652988836,4777413656],_c [Ya,Qb,QB,Qh,Qg,Wy,Qfg,Qe,Zm,VG,QgH,QbY,Qbp,Qd,Qr,.le (.add (.k 105) Q1) Q9,VoB] [6,QMo,WZO,Wtw,QG8,QYE,QG0,QFU,WW5,WUe,QQa,Qzw,(QL3),QFo,WiH,WSC,WUS],_c [Ya,Qa,Qb,Qg,Wy,Qfg,Qe,Zm,QA,VG,QgH,QbY,Qbp,Qd,Qr,Xeu,.le Q9 (.k 109)] [6,24553165080,QMo,QG8,QYE,QG0,QFU,21074413480,1381302408,9110430356,QQa,Qzw,(QL3),QFo,43470913144,9652988836,4777413656],_c [Ya,Qb,QB,Qh,Qg,Wy,Qfg,Qe,Zm,VG,QgH,QbY,Qbp,Qd,Qr,.le (.add (.k 109) Q1) Q9,.le Qaq (.mul 2 QIq)] [6,QMo,WZO,Wtw,QG8,QYE,QG0,QFU,WW5,WUe,QQa,Qzw,(QL3),QFo,WiH,WSC,WUS],_c [Ya,Qa,Qb,Qs,Wy,Qfg,Qe,Zm,QA,VG,QgH,QbY,Qbp,Qd,Qr,.le (.mul 2 WxQ) Qaq,.le Q9 (.k 113)] [6,ViJ,QMo,QG8,XyS,QG0,QFU,Vhl,3257491494,7859637632,QQa,Qzw,(QL3),QFo,VjM,Ve7,5402810018],_c [Ya,Qb,QB,Qh,Qg,Wy,Qfg,Qe,Zm,VG,QgH,QbY,Qbp,Qd,Qr,.le (.add (.k 113) Q1) Q9,W1E] [6,QMo,WZO,Wtw,QG8,QYE,QG0,QFU,WW5,WUe,QQa,Qzw,(QL3),QFo,WiH,WSC,WUS],_c [Ya,Qa,Qb,Qs,Wy,Qfg,Qe,Zm,QA,VG,QgH,QbY,Qbp,Qd,Qr,WFr,.le Q9 (.k 117)] [6,ViJ,QMo,QG8,XyS,QG0,QFU,Vhl,3257491494,7859637632,QQa,Qzw,(QL3),QFo,VjM,Ve7,5402810018],_c [Ya,Qb,QB,Qh,Qg,Wy,Qfg,Qe,Zm,VG,QgH,QbY,Qbp,Qd,Qr,.le (.add (.k 117) Q1) Q9,.le Qaq (.mul 2 (.k 29))] [6,QMo,WZO,Wtw,QG8,QYE,QG0,QFU,WW5,WUe,QQa,Qzw,(QL3),QFo,WiH,WSC,WUS],_c [Ya,Qa,Qb,Qs,Wy,Qfg,Qe,Zm,QA,VG,QgH,QbY,Qbp,Qd,Qr,.le (.mul 2 (.add (.k 29) Q1)) Qaq,.le Q9 (.k 121)] [6,ViJ,QMo,QG8,XyS,QG0,QFU,Vhl,3257491494,7859637632,QQa,Qzw,(QL3),QFo,VjM,Ve7,5402810018],_c [Ya,Qb,QB,Qh,Qg,Wy,Qfg,Qe,Zm,VG,QgH,QbY,Qbp,Qd,Qr,.le (.add (.k 121) Q1) Q9,.le Qaq (.mul 2 Q6W)] [6,QMo,WZO,Wtw,QG8,QYE,QG0,QFU,WW5,WUe,QQa,Qzw,(QL3),QFo,WiH,WSC,WUS],_c [Ya,Qa,Qb,Qs,Wy,Qfg,Qe,Zm,QA,VG,QgH,QbY,Qbp,Qd,Qr,.le (.mul 2 Xgu) Qaq,.le Q9 (.k 125)] [6,ViJ,QMo,QG8,XyS,QG0,QFU,Vhl,3257491494,7859637632,QQa,Qzw,(QL3),QFo,VjM,Ve7,5402810018],_c [Ya,Qb,QB,Qh,Qg,Wy,Qfg,Qe,Zm,VG,QgH,QbY,Qbp,Qd,Qr,.le (.add (.k 125) Q1) Q9,WfB] [6,QMo,WZO,Wtw,QG8,QYE,QG0,QFU,WW5,WUe,QQa,Qzw,(QL3),QFo,WiH,WSC,WUS],_c [Ya,Qa,Qb,Qs,Wy,Qfg,Qe,Zm,QA,VG,QgH,QbY,Qbp,Qd,Qr,Qlu,VuO] [6,ViJ,QMo,QG8,XyS,QG0,QFU,Vhl,3257491494,7859637632,QQa,Qzw,(QL3),QFo,VjM,Ve7,5402810018],_c [Ya,Qb,QB,Qh,Qg,Wy,Qfg,Qe,Zm,VG,QgH,QbY,Qbp,Qd,Qr,.le ZTh Q9,Vch] [6,QMo,WZO,Wtw,QG8,QYE,QG0,QFU,WW5,WUe,QQa,Qzw,(QL3),QFo,WiH,WSC,WUS],_c [Ya,Qa,Qb,QB,Qh,Qg,Wy,Qfg,Qe,Zm,VG,QgH,QbY,Qbp,Qd,Qr,QPl] [6,16696393392,QMo,3079358032,6475469280,QG8,QYE,QG0,QFU,27233129544,12189788388,QQa,Qzw,(QL3),QFo,WiH,98161524],_c [Ya,X2,Qb,Qh,Qg,Qt,Wy,Qfg,Qe,QA,QcI,VG,QgH,QbY,Qbp,Qd,XM] [26,283577736,10310630148,46963629384,8130152706,14976666680,22120913988,59777551366,28693279784,50583021894,13485441226,7373637996,57170749376,4782204128,(-24320850541),5192020340,90687145064],_c [Ya,X2,Qa,Qb,Qs,Wy,Qfg,Qe,QA,QcI,VG,QgH,QbY,Qbp,Qd,Z2,Qmt] [26,283577736,43723515680,10310630148,34348085368,4214412636,59777551366,28693279784,58803813902,18328295898,12216492668,57170749376,4782204128,(-24320850541),5192020340,26217932662,32435065368],_c [Ya,X2,Qa,Qk,Qh,Qg,Qt,Wy,Qfg,Qe,W2,QA,QcI,VG,XV,QbY,WEL] [26,1546548757,61418025644,32567431884,35969254504,8130152706,24871604072,18822601524,59777551366,28693279784,5192020340,27494834646,5239660066,13420544180,21439031016,4782204128,(-13601335033)],_c [Ya,X2,Qa,Qk,Qh,Qg,Qt,Wy,Qfg,Qe,W2,QA,QcI,VG,XV,QbY,Wko] [26,15147883790,61418025644,32567431884,35969254504,8130152706,24871604072,18822601524,59777551366,28693279784,5192020340,27494834646,5239660066,13420544180,21439031016,4782204128,13601335033],_c [Ya,X2,Qa,Qk,Qf,Qg,Qt,WK,Wm,Qe,W2,Zm,QA,XV,Qn8,Qa6,Qa9] [7,11690015234,2292109018,17939152148,2785941718,2188887267,6282338046,2690652446,12926081066,7725113788,1397851630,(-8964574658),2794357552,8964574658,(-9118966424),(-16093956137),1287516496],_c [Ya,X2,Qa,Qk,Qf,Qg,Qt,WK,Wm,Qe,W2,Zm,QA,XV,QHL,QdF,Qa9] [21,14145076563,6876327054,53817456444,8357825154,6566661801,18847014138,8071957338,38778243198,23175341364,4193554890,(-26893723974),8383072656,26893723974,(-11262943135),16093956137,3862549488],_c [Ya,X2,Qa,Qk,Qf,Qg,Qt,WK,Wm,Qfg,Qe,W2,Zm,QA,XV,QIc,Qa9] [7,22952958369,2292109018,17939152148,2785941718,2188887267,6282338046,2690652446,12926081066,6974989713,7725113788,1397851630,(-8964574658),2794357552,8964574658,9118966424,1287516496]]
private theorem Ja:FQ.YKv 16 Jr=true:=by decide +kernel
private abbrev Js:List FQ.C:=[_c [Yu,X2,Qa,Qk,Qf,Qg,Qi,Qt,QgC,QfI,Qe,QoA,QgR,Qxd,Qd,QbY,Qdb] [6,494384332,26878667116,6698333660,9077709848,QG8,171528208,18942160972,766669042,QG0,QFU,7551585336,18763419192,(-1073649047),QFo,Qzw,766669042],_c [Yu,X2,Qa,Qk,Qp,Qf,Qg,Qt,QgC,QfI,Qe,W2,QoA,QgR,QNg,QbY,Qdb] [6,369874839,27050195324,6698333660,171528208,9077709848,QG8,18770632764,766669042,QG0,QFU,QFo,7551585336,18763419192,1073649047,Qzw,766669042],_c [Ya,X2,Qa,Qk,QB,Qh,Qf,Qg,Wy,WK,Qc,Qe,Qfm,QU,QNp,Wbq,Qk0,QjB] [58,38187675603,122722387156,61524296858,107432830936,181379718856,84524933342,18136494498,44494165508,47966953528,133349922278,64008085672,97505412362,37879609494,11582199220,26399549891,10667993824,37981749111],_c [Ya,X2,Qa,Qk,QB,Qh,Qf,Qg,Wy,WK,Qc,Qe,Qfm,QU,Wqy,Qyo,Qmr,QjB] [58,44706312580,122722387156,61524296858,107432830936,181379718856,84524933342,18136494498,44494165508,47966953528,133349922278,64008085672,97505412362,37879609494,37981749111,11582199220,10667993824,37981749111],_c [Ya,X2,Qa,Qk,QB,Qh,Qf,Qg,Qt,Wm,Qc,Qfg,Qe,QU,QNp,Zez,Ym,QjB] [2,149985783,2263433516,2948543918,3113318980,2160557160,3741669314,Xaw,2162961684,4093915904,3709442848,888830334,ZFL,322006962,Z7q,378943565,ZJm,778329745],_c [Ya,X2,Qa,Qk,QB,Qh,Qf,Qg,Qt,Wm,Qfg,Qe,QU,Qd,QNp,XeB,.le (.add ZfQ Qao) QP,QjB] [2,1306559057,2263433516,2948543918,3113318980,2160557160,3741669314,Xaw,2162961684,4093915904,Xya,ZFL,322006962,356780147,42606033,3709442848,ZJm,778329745]]
private theorem Jb:FQ.YKv 17 Js=true:=by decide +kernel
end ProximityPrize.SubmissionBinaryLower
namespace ProximityPrize.SubmissionBinaryLower.ube.ubf
set_option autoImplicit false
set_option maxHeartbeats 70000000
set_option maxRecDepth 7200
theorem KcE {P:ℤ} (hp:64<=P):Rules53 .a P ⟨9274189124,8877626426,-9208833394,3741669314,3925624404,-3127236532,-797185610,0,2299136591,0,0,312698181,-3557734147,1103587684,199693090,0,183930928⟩:=by
 constructor
 ·intro k r e w a H c b v i p T u z L xT yT h lev hb0 hz cost
  have A:=h.q.hi
  have B:=h.q.hc
  have D:=h.pay.pole.1
  have F:=h.q.hL
  have I:=h.q.he.2
  have J:=h.oddLimit
  have K:=h.so
  have M:=h.cz
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have lev:64<=H:=by unfold ubJ at lev;split at lev<;>omega
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ez,ezr,erz,kz,kwz,az,ar⟩:=h.noG hz
  simp only[Mode53.zero,Zero,Mode53.spec] at cost
  rcases cost with ⟨t,l,x,y⟩|⟨t,l,x,qz,y⟩|⟨t,y⟩|⟨t,qz,y⟩|⟨t,y⟩|⟨t,x,y⟩|⟨t,qz,y⟩|⟨t,y⟩;exact x5u Jd 0 A K D ue yn B M ezr erz kz kwz l y J;exact x5s Y8 0 lev A h.bi K D ue yn B ezr erz kz l qz y J;exact x5s Y8 1 lev A h.bi h.q.he.1 D ur yn B M F ezr erz t y J;exact x5s Y8 2 lev A K D uv ur yn B F erz kz t qz y J;exact x5s Y8 3 lev A K D uv ur yn B M F erz kz t y J;rcases h.ucJ with ⟨s0x,W⟩|⟨s0x,W⟩|⟨s0x,W,s,o⟩|⟨s0x,W,s,o⟩|⟨s0x,W,s,o⟩|⟨s0x,W,s,o⟩|⟨s0x,W,s,o⟩;rcases h.fix with s1x|⟨s1x,a0,a2⟩;exact ab fun O=>FQ.f1 Jh 0 s0x s1x;exact x5w Jf 0 lev A I K uk B M F kz kwz t y s0x a0;obtain s1x|s1x:=h.byR74 7;exact x5w Jf 1 lev A h.bi ut uk B M F ez kz kwz t y s1x;exact x5w Jf 2 A h.bi ut uk B M F ez kz kwz t y s0x s1x;exact x5u Jd 1 lev A I K ut uv uk B M F kz t y W s;exact x5u Jd 1 lev A I K ut uv uk B M F kz t y W s;exact x5u Jd 1 lev A I K ut uv uk B M F kz t y W s;exact x5u Jd 1 lev A I K ut uv uk B M F kz t y W s;exact x5u Jd 1 lev A I K ut uv uk B M F kz t y W s;exact x5w Jf 3 lev A I K D ue B F ezr kz kwz t qz y;exact x5w Jf 4 lev A I K D uv uk B M F kz kwz t y
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hb0 hg ie hw hf hp cost
  have A:=h.pay.pole.1
  have B:=h.q.hi
  have D:=h.q.hL
  have F:=h.oddLimit
  have I:=h.q.hc
  have J:=h.b0
  have K:=h.so
  have M:=h.cz
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have lev:64<=H:=by unfold ubJ at lev;split at lev<;>omega
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ef,gr,ai,lf⟩:=h.outside hg hw hf
  simp only[Mode53.far,Mode53.spec] at cost
  rcases ucN cost hp with ⟨t,y⟩|⟨t,j,y⟩|⟨t,l,y⟩|⟨t,y⟩;rcases hf with s0x|s0x;exact x5u Jd 2 lev B J h.q.hK h.q.he.2 K A un uv I M D ai y s0x;exact x5s Y8 4 lev B J h.q.ha h.q.he.2 K A uv av I cm M D ai y s0x;rcases hf with s0x|s0x;exact x5u Jd 3 lev B J K A un uv I cm M D ai t y s0x;exact x5s Y8 5 lev B J h.q.ha K A uv av I cm M D ai t y s0x;exact x5r Jb 0 lev B J K A un uv yn cm M gr ai t l y F;exact x5r Jb 1 lev B J h.q.hv.2 K A uv yn cm M D gr ai t y F
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hg ie hk hs hv hL hX cost
  have A:=h.pay.pole.1
  have B:=h.q.hi
  have D:=h.q.he.2
  have F:=h.b0
  have I:=h.so
  have J:=h.cz
  have K:=h.q.hc
  have N:=h.q.ha
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have lev:64<=H:=by unfold ubJ at lev;split at lev<;>omega
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have rv:2*v<=r:=h.twoV73 hv
  obtain ⟨M,nu,lmu,xmu,nuq,rest,eqn⟩:=cost
  obtain g|g:=h.step hg
  ·specialize eqn g
   simp only[Mode53.spec,ubL,ubM] at eqn
   rcases eqn with ⟨t,y⟩|⟨t,l,x,y⟩|⟨t,l,x,y⟩|⟨l,x,y⟩
   ·rcases nu with s0x|s0x;exact x5r Jb 2 lev B F N D I A av uk K J hg hs lmu t y s0x;exact x5s Y8 6 lev B F D I A uv K J hg hk rv lmu t y s0x
   ·rcases nu with s0x|s0x;exact x5r Jb 3 lev B F N D I A av uk K J hg hs t l y s0x;exact x5s Y8 7 lev B F D I A uv K J hg hk rv t l y s0x
   ·rcases nu with s0x|s0x;exact x5r Jb 4 lev B F N D I A uv ue K cm J hs lmu t y s0x;exact x5s Y8 8 lev B F D I A uv K J hg hk rv lmu t y s0x
   ·rcases h.fix with s0x|⟨s0x,W,s⟩
    ·rcases h.vCases with s1x|⟨s1x,a0,a2,a5,a6,a3⟩
     ·exact x5u Jd 4 lev B F I A uk ue cm J hk rv l y g s1x
     ·have a4:1<=e:=by have:=B;omega
      have a8:=hv s1x
      exact x5u Jd 5 lev B F D I ut ue cm J hk rv l y g a8
    ·exact x5u Jd 6 lev B F I uv ue cm J hk rv l y g s0x W
  ·have y:=rest (by have:=h.q.hH;omega)
   simp only[Mode53.spec,ubL,ubM] at y
   rcases nu with s0x|s0x
   ·exact x5r Jb 5 lev B F N D I A uv ue cm J hs hL lmu g y s0x
   ·rcases uca nuq with s1x|⟨s1x,a0⟩
    ·exact x5s Y8 9 lev B F D I A uv cm J hk rv lmu g y s0x s1x
    ·rcases h.bucket hg with s2x|⟨s2x,a1⟩|⟨s2x,a1⟩|⟨s2x,a1⟩
     ·exact ab fun O=>FQ.f2 Jg 0 lev g s2x
     ·exact x5s Y8 10 lev B F D I A uv ue J hk rv g y s0x s1x a1
     ·rcases h.fix with s3x|⟨s3x,a9,b2⟩
      ·rcases h.vCases with s4x|⟨s4x,b3,b4,b5,b6,b7⟩
       ·exact x5s Y8 11 lev B F I A uk ue J hk rv y s0x s1x s2x a1 s4x
       ·have b8:1<=e:=by have:=B;omega
        have b1:=hv s4x
        exact x5s Y8 12 lev B F D I ut ue J hk rv y s1x a0 s2x a1 b1
      ·exact x5s Y8 13 lev B F I uv ue J hk rv y s0x s1x s2x a1 s3x a9
     ·exact x5s Y8 14 lev B F D I A uv ue cm J hk rv y s0x s1x a1
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hb0 high cost
  have A:=h.pay.pole.1
  have B:=h.q.hi
  have D:=h.q.he.2
  have F:=h.cz
  have I:=h.q.ha
  have J:=h.bi
  have K:=h.q.hp
  have M:=h.q.hc
  have N:=h.q.hL
  have Q:=h.b0
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have lev:64<=H:=by unfold ubJ at lev;split at lev<;>omega
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have hg:=high.hi
  have ie:=high.src
  obtain ⟨lm,la,lb⟩:=h.peak high
  have hw:r+1<=w:=high.hw
  obtain ⟨rest,aj,ak,one,se⟩:=cost
  rcases h.bucket hg with g|⟨g,cg⟩|⟨g,cg⟩|⟨g,cg⟩
  ·specialize one g
   simp only[Main,Mode53.spec,ubL,ubM] at one
   rcases one with ⟨t,l,x,y⟩|⟨t,x,y⟩|⟨t,l,y⟩|⟨t,y⟩|⟨t,l,x,y⟩|⟨t,x,y⟩|⟨t,l,y,_⟩|⟨t,y⟩
   ·exact x5s Y8 15 lev Q D ut uv av uk M F hg high.eq lm la y t l
   ·exact x5s Y8 16 lev B Q D h.q.hs ut uv av M F N hg high.eq la y t
   ·exact x5s Y8 17 lev Q D h.q.hs um ut uv av M F hg high.eq la y t l
   ·exact x5s Y8 18 lev B Q D A ut uv av M F N hg high.eq lm la y
   ·exact x5s Y8 19 lev Q A uv uk ur ue M cm F high.eq high.w2 lm la y l
   ·exact x5s Y8 20 lev B Q h.q.hv.1 D h.so ut av M F N hg high.eq la y t
   ·rcases h.ubv high with ⟨s0x,W⟩|⟨s0x,W,s,o⟩|⟨s0x,W,s,o⟩|⟨s0x,W,s,o,a7⟩|⟨s0x,W,s,o,a7⟩
    ·rcases h.fix with s1x|⟨s1x,a0,a2⟩;exact ab fun O=>FQ.f1 Jh 0 s0x s1x;exact x5s Y8 21 lev B J I D av cm F high.eq lm g y t l s0x a0
    ·rcases h.vCases with s1x|⟨s1x,a0,a2,a5,a6,a3⟩
     ·obtain s2x|s2x:=ubS K (by decide) 20;exact x5s Y8 22 lev J I ut av cm F high.w2 high.w5 lm g y t l s s2x;obtain s3x|s3x:=step53 k 53;exact x5s Y8 23 lev B J A av cm F high.eq high.w2 lm g y t l s s3x;obtain s4x|s4x:=ubS K (by decide) 21;exact x5s Y8 24 B J I A av cm F high.w2 lm g y t l s s3x s4x;exact x5s Y8 25 B J I A av cm F high.eq lm g y t l s s1x s4x
     ·have a4:1<=e:=by have:=B;omega
      exact x5s Y8 26 lev B J ut av cm F high.w2 high.w5 g y t l s a0 a4
    ·rcases h.vCases with s1x|⟨s1x,a0,a2,a5,a6,a3⟩
     ·obtain s2x|s2x:=ubS K (by decide) 20;exact x5s Y8 27 lev J I D A av cm F high.w2 high.w5 lm g y t l s2x;obtain s3x|s3x:=step53 w 85;exact x5s Y8 28 lev B J I A av M F high.w2 lm y t l s1x s2x s3x;obtain s4x|s4x:=step53 i 0;obtain s5x|s5x:=ubS K (by decide) 21;exact x5s Y8 29 J I D A av cm F high.eq lm g y t l s1x s3x s5x;obtain s6x|s6x:=step53 w 89;exact x5s Y8 30 B J I A av cm F high.eq lm g y t l s1x s5x s6x;obtain s7x|s7x:=ubS K (by decide) 22;exact x5s Y8 31 J I D A av cm F high.eq lm g y t l s1x s6x s7x;obtain s8x|s8x:=step53 w 93;exact x5s Ja 0 B J I A av cm F high.eq lm g y t l s1x s7x s8x;obtain s9x|s9x:=ubS K (by decide) 23;exact x5s Ja 1 J I D A av cm F high.eq lm g y t l s1x s8x s9x;obtain s10x|s10x:=step53 w 97;exact x5s Ja 2 B J I A av cm F high.eq lm g y t l s1x s9x s10x;obtain s11x|s11x:=ubS K (by decide) 24;exact x5s Ja 3 J I D A av cm F high.eq lm g y t l s1x s10x s11x;obtain s12x|s12x:=step53 w 101;exact x5s Ja 4 B J A av cm F high.eq high.w2 lm g y t l s1x s11x s12x;obtain s13x|s13x:=ubS K (by decide) 25;exact x5s Ja 5 J I D A av cm F high.eq lm g y t l s1x s12x s13x;obtain s14x|s14x:=step53 w 105;exact x5s Ja 6 B J A av cm F high.eq high.w2 lm g y t l s1x s13x s14x;obtain s15x|s15x:=ubS K (by decide) 26;exact x5s Ja 7 J I D A av cm F high.eq lm g y t l s1x s14x s15x;obtain s16x|s16x:=step53 w 109;exact x5s Ja 8 B J A av cm F high.eq high.w2 lm g y t l s1x s15x s16x;obtain s17x|s17x:=ubS K (by decide) 27;exact x5s Ja 9 J I D A av cm F high.eq lm g y t l s1x s16x s17x;obtain s18x|s18x:=step53 w 113;exact x5s Ja 10 B J ut av cm F high.eq high.w2 lm g y t l s1x s17x s18x;obtain s19x|s19x:=ubS K (by decide) 28;exact x5s Ja 11 J I D A av cm F high.eq lm g y t l s1x s18x s19x;obtain s20x|s20x:=step53 w 117;exact x5s Ja 12 B J ut av cm F high.eq high.w2 lm g y t l s1x s19x s20x;obtain s21x|s21x:=ubS K (by decide) 29;exact x5s Ja 13 J I D A av cm F high.eq lm g y t l s1x s20x s21x;obtain s22x|s22x:=step53 w 121;exact x5s Ja 14 B J ut av cm F high.eq high.w2 lm g y t l s1x s21x s22x;obtain s23x|s23x:=ubS K (by decide) 30;exact x5s Ja 15 J I D A av cm F high.eq lm g y t l s1x s22x s23x;obtain s24x|s24x:=step53 w 125;exact x5s Ja 16 B J ut av cm F high.eq high.w2 lm g y t l s1x s23x s24x;obtain s25x|s25x:=ubS K (by decide) 31;exact x5s Ja 17 J I D A av cm F high.eq lm g y t l s1x s24x s25x;obtain s26x|s26x:=step53 w 129;exact x5s Ja 18 B J ut av cm F high.eq high.w2 lm g y t l s1x s25x s26x;obtain s27x|s27x:=ubS K (by decide) 32;exact x5s Ja 19 J I D A av cm F high.eq lm g y t l s1x s26x s27x;exact x5s Ja 20 B J I D A av cm F high.eq lm g y t l s1x s27x;exact x5s Ja 21 lev J D A uv av cm F high.w2 high.w5 lm g y t l s4x
     ·have a4:1<=e:=by have:=B;omega
      exact x5u Jd 7 lev B J D ut cm F high.w2 high.w5 g y t l s1x a3
    ·exact x5s Ja 22 lev B J ut av cm F high.w2 high.w5 lm g y t l s0x W
    ·exact x5s Ja 22 lev B J ut av cm F high.w2 high.w5 lm g y t l s0x W
   ·rcases se g t with ⟨eq7,y7⟩|ge8
    ·simp only at y7
     exact x5s Ja 23 lev B Q D A uv av cm F N high.w2 high.w5 lm la y7 eq7
    ·exact x5s Ja 24 lev B Q D A uv av cm F N high.w2 high.w5 lm la y ge8
  ·have y:=rest (by have:=h.q.hH;omega)
   simp only[Mode53.spec,ubL,ubM] at y
   have top:=aj g
   exact x5s Ja 25 lev B Q h.so A uv uk ue F N high.eq high.w2 la g cg y
  ·have y:=rest (by have:=h.q.hH;omega)
   simp only[Mode53.spec,ubL,ubM] at y
   have top:=ak g
   exact x5s Ja 26 lev B Q h.so A uv uk ue F N high.eq high.w2 la g cg y
  ·have y:=rest (by have:=h.q.hH;omega)
   simp only[Mode53.spec,ubL,ubM] at y
   exact x5s Ja 27 lev B Q h.so A uv uk ue cm F N high.eq high.w2 la cg y
