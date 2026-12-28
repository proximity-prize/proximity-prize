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
private def Yu:FQ.R:=.lt (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.mul 12274767480 WN) (.mul 8158260031 QI)) (.mul (-23060216746) QJ)) (.mul 5091863207 QH)) (.mul 6438250526 WD)) (.mul (-5137679725) QF)) (.mul (-3066378344) WO)) (.mul 94070585 QcG)) (.mul 195221372 QS)) ZVK) (.mul 2120 QP)) (.mul 360315922 QK)) (.mul 23459155 QT)) (.mul 216432761 Q0)) Qn
private def Ya:FQ.R:=.lt (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.mul 12274767480 WN) (.mul 8158260031 QI)) (.mul (-23060216746) QJ)) (.mul 5091863207 QH)) (.mul 6438250526 WD)) (.mul (-5137679725) QF)) (.mul (-3066378344) WO)) (.mul 94070585 QcG)) (.mul 195221372 QS)) (.mul 1152035274 QF)) ZVK) (.mul (-3459533873) WI)) (.mul 2120 QP)) (.mul 360315922 QK)) (.mul 23459155 QT)) (.mul 216432761 Q0)) Qn
private def Ye:FQ.R:=.le (.sub WI Wk) QS
private def Y0:FQ.R:=.le (.add (.mul (-3) Wk) Q68) Q0
private abbrev JK:List FQ.C:=[⟨[Vi,Zh],[1,1]⟩]
private theorem JA:FQ.allOk 1 JK=true:=by decide +kernel
private abbrev JL:List FQ.C:=[⟨[QbV,Vi,Qgx],[1,1,1]⟩]
private theorem JC:FQ.allOk 2 JL=true:=by decide +kernel
private abbrev JX:List FQ.C:=[⟨[XfW,Xdi,Xe4],[1,(-3),1]⟩]
private theorem J4:FQ.allOk 5 JX=true:=by decide +kernel
private abbrev JY:List FQ.C:=[⟨[Qa,Xo,Qdm,Qll,Qax,Vd],[1,2,1,1,(-3),1]⟩]
private theorem J5:FQ.allOk 6 JY=true:=by decide +kernel
private abbrev JZ:List FQ.C:=[⟨[QY9,Qc3,WPY,QT5,.eq QJW QhR,.le Qhe WQ2,ZH,QnH],[(-9),10,12,(-6),1,10,(-6),2]⟩,⟨[QY9,Qc3,WPY,QT5,.eq QJW Qrh,ZH,QnH,W1x],[(-7),10,12,(-6),1,(-6),2,10]⟩]
private theorem JH:FQ.allOk 7 JZ=true:=by decide +kernel
private abbrev JM:List FQ.C:=[⟨[Yu,Qa,Qb,Qo,Qe,Qi,QE,Qd,Ql,Qz,Qu,WY,Qv,QB,QR,QaE],[1,13120,4116507449,1300565441,188142130,3183720292,94073265,195221372,2120,3371866822,3066378344,5091863207,360315922,23459155,216432761,2680]⟩]
private theorem Jv:FQ.allOk 16 JM=true:=by decide +kernel
private abbrev JO:List FQ.C:=[⟨[Yu,Qcg,Qa,Qb,Qo,Qe,Qi,QE,Qd,Ql,ZS,ZD,Qz,Qu,Qop,Qj8,QaE],[4,(-2103),52480,VgY,25569714592,XBY,12734881168,376293060,X8o,8480,XoI,XDG,13487467288,X0A,(-5091863207),XC3,10720]⟩,⟨[Yu,Qcg,Qb,Qp,Qo,Qe,Qt,QE,Qd,Ql,ZS,ZD,Qz,Qu,QT3,QWv,QaE],[4,(-1628941134),VgY,12734881168,12834780944,XBY,12734986128,6743759884,X8o,8480,XoI,XDG,752533640,X0A,(-5091863207),XC3,6367477544]⟩,⟨[Yu,Qcg,Qb,Qp,Qo,Qe,Qt,QE,Qd,Ql,ZS,ZD,Qz,Qu,W1h,Qrz,QaE],[4,(-3257880165),VgY,12734881168,12834780944,XBY,12734986128,6743759884,X8o,8480,XoI,XDG,752533640,X0A,5091863207,XC3,6367477544]⟩,⟨[Yu,Qcg,Qa,Qb,Qh,Qe,QE,Qd,Ql,ZS,ZD,QC,Qz,WY,WQ,ZR7,Zd9],[2,(-216056895),3183746532,8233014898,347905514,X1X,XVg,X2r,4240,X7F,46918310,6367440584,3560013352,16316483102,3183731012,1030525359,X3o]⟩]
private theorem Jw:FQ.allOk 17 JO=true:=by decide +kernel
private abbrev JS:List FQ.C:=[⟨[Ya,Qcg,Qb,Qp,Z1,Qh,Qf,Qe,Qi,Qt,QE,Qd,Ql,ZS,ZD,Qkl,ZQ3,QuS],[1,(-1218153551),3647322237,3371853702,6750685915,3985644451,469185212,188142130,14251608844,17811622196,94070585,195221372,2120,360315922,23459155,4222580915,216432761,3841057394]⟩,⟨[Ya,Qcg,Qa,Qb,Qc,Qh,Qf,Qe,Qi,Qt,QE,Qd,Ql,ZS,ZD,Qkl,QuJ,ZQ3,Q2q],[2,(-1504878229),938407384,543958559,6750685915,7039860029,7689056339,X1X,8244181432,15364208136,XVg,X2r,4240,X7F,46918310,6582304084,931428873,X3o,6750685915]⟩,⟨[Ya,Qcg,Qa,Qb,Qp,Qf,Qe,Qt,QE,Ye,Ql,ZS,QuJ,Qop,Qrz,QB,QaE,QuS],[12,(-8954074819),110836064900,XUd,103470575912,X0A,Wnl,Vkb,3969759005,Wnp,25440,QTv,Vku,W30,QS8,QTe,2840911985,19585875006]⟩,⟨[Ya,Qcg,Qa,Qp,Qh,Qf,Qe,Qi,Zk,QE,Qd,Ql,ZS,Qkl,Qop,Qrz,QB,Q2q,ZvR],[4,(-4720922969),9312605148,9611624616,19519305648,VgY,XBY,36055316144,XUd,376282340,X8o,8480,XoI,19692110876,3141151691,XC3,XDG,XUd,3576727844]⟩,⟨[Ya,Qcg,Qa,Qb,Qh,Qf,Qe,Qi,Qt,Zk,QE,Ye,Ql,ZS,Qop,Qrz,QB,Q2q,Wkf],[6,21068985547,9787968980,5118249091,3687713017,19580795603,WSI,58263912958,50245180561,9792937503,WMJ,WIa,12720,WAL,2152602991,WIw,WIK,9792937503,20226153689]⟩,⟨[Ya,Qcg,Qa,Qb,Qh,Qf,Qe,Qi,Qt,QE,Ye,Ql,ZS,ZD,QpT,Qop,Qrz,W1d],[12,(-28410686439),32633187964,XUd,Vku,X0A,Wnl,103470575912,146190736136,QSK,Wnp,25440,QTv,QTe,73095432388,W30,QS8,33923682376]⟩,⟨[Ya,Qcg,Qa,Qb,Qh,Qf,Qe,Qi,Qt,QE,Ye,Ql,ZD,XY,QpT,QuJ,ZRH,Qv],[2,(-926913507),5091900167,3141151691,1623412852,4050969726,X1X,18632953960,25752980664,XVg,X2r,4240,46918310,W30,6528625002,5306982569,X3o,X7F]⟩,⟨[Ya,Qcg,Qa,Qb,Qh,Qf,Qe,Qi,Qt,QE,Ye,Ql,ZS,ZD,QpT,QuJ,W1h,Vb2],[12,(-7988375893),32633187964,XUd,13904051036,X0A,Wnl,103470575912,146190736136,QSK,Wnp,25440,QTv,QTe,39171750012,33923682376,6750685915,QS8]⟩,⟨[Ya,Qcg,Qa,Qb,Qh,Qf,Qe,Qi,Qt,QE,Ye,Ql,ZS,ZD,XY,QpT,QuJ,Qj8],[2,(-2370609273),5091900167,3141151691,1623412852,4050969726,X1X,18632953960,25752980664,XVg,X2r,4240,X7F,46918310,W30,6528625002,5306982569,X3o]⟩,⟨[Ya,Qcg,Qa,Qb,Qp,Qf,Qe,Qt,QE,Ye,Ql,ZS,ZD,XY,QpT,QuJ,QE1,Qrz],[2,(-936951162),26159973405,3952858117,21879779664,804144022,X1X,7120026704,XVg,X2r,4240,X7F,46918310,3476012759,6528625002,4495276143,405853213,X3o]⟩,⟨[Ya,Qcg,Qb,Q6,Qf,Qm,Wm,QE,Ye,Ql,Qq,Qy,Ww,QCt,QZH,QZP,Qi6,Qr],[3,(-6387),4191280796,3798636362,8158241551,564426390,9551187276,282211755,585664116,6360,1392890285,W30,4924034459,1080947766,70377465,649298283,9792937503,25306724831]⟩,⟨[Ya,Qcg,Qa,Qb,Qf,Qe,Qi,Qt,QE,Ye,Ql,QU,Ww,QCt,QZH,QZP,Qi6,VZ],[6,(-12774),15275700501,XDI,WmC,WSI,26467588980,47827669092,WMJ,WIa,12720,W30,12633849488,WAL,WIK,WIw,19585875006,Xs4]⟩,⟨[Ya,Qcg,Qk,Qp,Qh,Qf,Qe,Qt,QX,Qd,Ql,Qkl,Qam,XS,W5,Qrz,VlS,Qv,QAb],[60,(-77460874904),219749523996,210173349304,12358409708,13179456232,Vfd,213600801120,5644235100,11713282320,127200,234700012124,(-221136022252),X9u,226780257352,VfP,43601908687,Vh4,1407549300]⟩,⟨[Ya,Qcg,Qk,Qp,Qh,Qf,Qe,Qt,QX,Qd,Ql,ZS,Qkl,Qam,XS,W5,Qrz,VlT,QB],[60,(-13647560197),219749523996,210173349304,12358409708,13179456232,Vfd,213600801120,5644235100,11713282320,127200,Vh4,234700012124,(-221136022252),X9u,226780257352,VfP,43601908687,1407549300]⟩,⟨[Ya,Qcg,Qk,Qp,Qh,Qf,Qe,Qt,QX,Qd,Ql,ZD,Qkl,Qam,XS,W5,ZRH,QT3,Qv],[60,(-27807405210),219749523996,210173349304,12358409708,13179456232,Vfd,213600801120,5644235100,11713282320,127200,1407549300,234700012124,(-221136022252),X9u,226780257352,VfP,43601908687,Vh4]⟩,⟨[Ya,Qcg,Qk,Qp,Qh,Qf,Qm,Zk,QE,Qd,Ql,ZS,ZD,Qkl,Qam,W5,QfC,QCb,Wqt],[30,(-57270036957),121838948404,138050502136,66462567122,15625182788,5644263900,31837290920,2822117550,5856641160,63600,10809477660,703774650,189597554736,(-146691785463),114854494543,6492982830,27050864613,61747728135]⟩,⟨[Ya,Qcg,Qk,Qh,Qf,Zk,QE,Qd,Ql,ZS,ZD,Qkl,Qam,W5,QfC,QCb,QBf,W8,Qr],[18,26067424617,17130599668,15277713926,38490347140,Zl3,1693270530,3513984696,38160,6485686596,422264790,33185937120,(-47728773417),26368693305,3895789698,9516135791,30095192887,3386558340,134287659536]⟩,⟨[Ya,Qcg,Qk,Qf,Qm,Zk,QE,Qd,Ql,ZS,ZD,Qkl,Qam,W5,QfC,QCb,QBf,Qx,Qr],[16,30809901067,18622247244,27423546824,15277713926,8801595260,1505129360,3123541952,33920,5765054752,375346480,19313468156,(-37333005062),28531409802,3462924176,7610025485,35238901414,12267439846,136342046172]⟩,⟨[Ya,Qcg,Qa,Qk,Qf,Qe,Qt,QE,Qd,Ql,ZS,ZD,Qq,Qam,W5,QfC,QCb,Qxv,Qr],[6,16985625819,9656734078,5455573900,9397415356,WSI,Zl3,WMJ,WIa,12720,WAL,WIK,5714781742,(-10378601619),10378601619,WIw,2250213677,19250046829,32182370722]⟩,⟨[Ya,Qcg,Qa,Qe,Qi,Qt,QX,Ye,Ql,ZS,ZD,Qq,Qam,W5,Qi6,QfC,QCb,Qxv,Vn],[2,16801617215,23022897034,X1X,7594985122,14715011826,XVg,X2r,4240,X7F,46918310,14939391870,3966960755,4116507449,14462546512,X3o,(-487677879),18794173323,7895327034]⟩,⟨[Ya,Qcg,Qk,Qp,Qh,Qf,Qe,Qt,QX,Qd,Ql,ZS,ZD,Qkl,Qam,W5,QfC,QCb,QrX],[4,(-1521085113),15019913284,12408461544,5016604180,2235095480,XBY,XoE,376282340,X8o,8480,XoI,XDG,18359597604,(-16098866548),14625423800,XC3,3338396433,1849725088]⟩,⟨[Ya,Qcg,Qk,Qf,Qe,Qt,QE,Qd,Ql,ZS,ZD,Qkl,Qq,Qam,W5,QfC,QCb,QBf,Qh4],[24,36292122533,41135763756,67623843616,4515411120,85440320448,2257694040,4685312928,50880,8647582128,563019720,68661118504,52893309160,(-75844965728),36154049458,5194386264,21337767295,72703810256,39690916270]⟩,⟨[Ya,Qcg,Qk,Qp,Qh,Qf,Qe,Qi,Qt,QX,Qd,Ql,Qkl,Qam,W5,Qi0,Q2e,Qv,QAb],[20,(-7875460424),71400116244,65741757896,4736044932,3776577048,3762842600,X9u,80448892480,1881411700,3904427440,42400,77000187316,(-73095432388),74976844088,4328655220,13917394533,7206318440,469183100]⟩,⟨[Ya,Qcg,Qk,Qp,Qc,Qh,Qf,Qm,Zk,QE,Qd,Ql,ZS,Qkl,Qam,QtC,Qu8,QB,Qhu],[84,(-282690803591),65498268628,202774214712,459417978172,737396761748,411284894344,15803938920,89144414576,7901929140,16398595248,178080,30266537448,806523940164,(-548562392748),18180351924,98713319825,1970569020,402602627864]⟩,⟨[Ya,Qcg,Qa,Qk,Qf,Qe,Zk,QE,Qd,Ql,ZS,Qkl,Qq,Qam,W5,QtC,Qu8,QB,Zv],[60,(-620688633),246990912540,137355846592,88174233284,Vfd,71200267040,5644235100,11713282320,127200,Vh4,231000561948,367371684088,(-219286297164),148086030124,VfP,41752183599,1407549300,458424321024]⟩,⟨[Ya,Qcg,Qa,Qk,Qf,QE,Qd,Ql,ZS,Qam,W5,QtC,Qu8,QB,Qan,Z4,Qr,W8,QD],[6,13412963917,3941952336,5455573900,9397415356,WMJ,WIa,12720,WAL,(-10378601619),10378601619,WIw,2250213677,WIK,19250046829,5714781742,59257232576,WSI,Zl3]⟩,⟨[Ya,Qcg,Qa,Qb,Qh,Qf,Qt,QX,Qd,Ql,ZS,Qam,QtC,Qu8,QB,Qan,Qr,W8,Qqh],[6,13412963917,9397526236,4923027719,4663819877,19776016975,Zl3,WMJ,WIa,12720,WAL,(-10378601619),WIw,2250213677,WIK,19250046829,37897152464,WSI,10943025129]⟩,⟨[Ya,Qcg,Qa,Qk,Qf,Qm,QE,Qd,Ql,ZS,Qam,W5,QtC,Qu8,QB,Qan,Z4,Qr,Qx],[6,13412963917,3941952336,5455573900,9397415356,10680040056,WMJ,WIa,12720,WAL,(-10378601619),10378601619,WIw,2250213677,WIK,19250046829,5714781742,59257232576,9551187276]⟩,⟨[Ya,Qcg,Qa,Qk,Qf,Qm,QE,Qd,Ql,ZS,Qam,W5,QtC,Qu8,QB,Qan,Qr,Qx,QrX],[10,27117257980,17999484044,5282768672,23282067916,17800066760,940705850,1952213720,21200,3603159220,(-17297669365),11582887623,2164327610,4702819752,234591550,39703120371,96857127046,15918645460,5714781742]⟩,⟨[Ya,Qcg,Qf,Qm,Zk,QE,Qd,Ql,ZS,Qkl,Qam,W5,QtC,Qu8,QB,Qan,Z4,Qr,Qh4],[6,14850461192,24250515492,WSI,6367458184,WMJ,WIa,12720,WAL,10309410520,(-15533306879),224264601,WIw,4599595236,WIK,22580983521,7832965510,34094721920,8941584094]⟩,⟨[Ya,Qcg,Qa,Qf,Qe,Qi,Qt,QX,Ye,Ql,ZS,Qq,W5,Qi6,QtC,Qu8,QB,Vn,QcV],[12,51042664945,74666010124,15867843020,Wnl,61437753752,104157913976,QSK,Wnp,25440,QTv,42032822160,XUd,39171750012,QS8,W30,QTe,15636276164,73095432388]⟩,⟨[Ya,Qcg,Qb,Qp,Qh,Zk,QE,Ye,Ql,ZD,Qam,QA,Qfc,Qi6,Qj8,Qjv,Qv,W8,Qr],[12,(XOy),WdW,14239831648,14442202528,XoE,QSK,Wnp,25440,QTe,85916539244,11982359368,33385530884,Wpj,QS8,(W3I),QTv,Wnl,200313278424]⟩]
private theorem Jt:FQ.allOk 18 JS=true:=by decide +kernel
private abbrev JT:List FQ.C:=[⟨[Ya,Qcg,Qb,Qm,Zk,QE,Ye,Ql,ZD,Qam,QA,Qi6,Qj8,Qjv,Qv,QaW,QaD,WP,Qr],[12,(XOy),47285430964,Wnl,12734916368,QSK,Wnp,25440,QTe,Xq3,46873027292,Wpj,QS8,(W3I),QTv,5311018092,26569375752,2112658424,49926199664]⟩,⟨[Ya,Qcg,Qa,Qb,Qh,Qm,QX,Ye,Ql,ZD,Qam,QA,Qi6,Qj8,Qjv,Qv,QY,Vn,QD],[12,(XOy),19145699236,WdW,Vku,Wnl,QSK,Wnp,25440,QTe,Xq3,78753421136,Wpj,QS8,(W3I),QTv,(-38291083592),18016630456,38204749104]⟩,⟨[Ya,Qcg,Qb,Qp,Qm,Zk,QE,Ye,Ql,ZD,Qam,QA,Qi6,Qj8,Qjv,Qv,Qx,QaD,Qa3],[12,(XOy),73312049214,28682127296,14207496267,4768389230,QSK,Wnp,25440,QTe,Xq3,54839554430,Wpj,QS8,(W3I),QTv,11949790707,Xs4,23913959826]⟩,⟨[Ya,Qcg,Qb,Qh,Qm,Zk,QE,Ye,Ql,ZD,Qam,QA,Qfc,Qi6,Qj8,Qjv,Qv,Qx,Qr],[12,(XOy),WdW,ViU,21359747472,221760,QSK,Wnp,25440,QTe,57436875948,40462022664,19145699236,Wpj,QS8,(W3I),QTv,19102041912,114874288536]⟩,⟨[Ya,Qcg,Qa,Qb,Qm,QX,Ye,Ql,ZD,Qq,Qam,Qfc,Qi6,Qj8,Qjv,Qv,Qx,Qh4,Qbm],[12,(XOy),26591311689,WdW,Zl3,QSK,Wnp,25440,QTe,221449255087,140619058836,60736790680,Wpj,QS8,(W3I),QTv,19102374552,Vkb,55273345865]⟩,⟨[Ya,Qcg,Qb,Qp,Qh,Zk,QE,Ye,Ql,ZS,ZD,Qam,QA,Qfc,Qi6,QWv,W0p,W8,Qr],[12,(VdY),WdW,14239831648,14442202528,XoE,QSK,Wnp,25440,QTv,QTe,85916539244,11982359368,33385530884,Wpj,QS8,(W3I),Wnl,200313278424]⟩,⟨[Ya,Qcg,Qa,Qb,Qh,Qm,Qt,QX,Ye,Ql,ZS,ZD,Qam,QA,Qi6,QWv,W0p,Qx,QaD],[12,(VdY),1129068780,WdW,11794472500,13480676224,15758807776,QSK,Wnp,25440,QTv,QTe,Xq3,60736790680,Wpj,QS8,(W3I),11222970664,18016630456]⟩,⟨[Ya,Qcg,Qb,Qh,Qm,Zk,QE,Ye,Ql,ZS,ZD,Qam,QA,Qfc,Qi6,QWv,W0p,Qx,Qr],[12,(VdY),WdW,ViU,21359747472,221760,QSK,Wnp,25440,QTv,QTe,57436875948,40462022664,19145699236,Wpj,QS8,(W3I),19102041912,114874288536]⟩,⟨[Ya,Qcg,Qa,Qb,Qh,Qm,QX,Ye,Ql,ZS,ZD,Qam,QA,Qi6,QWv,W0p,QY,Vn,QD],[12,(VdY),19145699236,WdW,Vku,Wnl,QSK,Wnp,25440,QTv,QTe,Xq3,78753421136,Wpj,QS8,(W3I),(-38291083592),18016630456,38204749104]⟩,⟨[Ya,Qcg,Qb,Qm,QX,Ye,Ql,ZS,ZD,Qq,Qam,QA,QfX,Qfc,Qi6,QWv,W0p,Qx,Qbm],[12,(VdY),WdW,Zl3,QSK,Wnp,25440,QTv,QTe,56234999572,23791348926,47951391801,5231231577,7554167302,Wpj,QS8,(W3I),19102374552,ViU]⟩,⟨[Ya,Qcg,Qa,Qb,Qh,Qe,Qi,Qt,QX,Ye,Ql,ZS,ZD,Qam,QA,QfX,Qi6,Qrz,Q6t],[12,(-6346227172),1129068780,WdW,29811102956,Wnl,27088538920,69808699144,QSK,Wnp,25440,QTv,QTe,QSK,51728475452,9008315228,Wpj,QS8,WmC]⟩,⟨[Ya,Qcg,Qa,Qk,Qp,Qh,Qf,Qe,Qt,QX,Ql,ZS,ZD,Qam,W5,QyX,QpC,Qi0,WPk],[20,(-15422028415),X9u,71400116244,74990383336,4736044932,3776577048,3762842600,71200267040,1881411700,42400,7206318440,469183100,(-73095432388),74976844088,(-80904614756),(-3904427440),4328655220,13917394533]⟩,⟨[Ya,Qcg,Qa,Qk,Qp,Qh,Qf,Qe,Qt,QX,Ql,ZD,Qam,W5,QyX,QpC,Qi0,Zc7,Qv],[20,(-8710952322),X9u,71400116244,74990383336,4736044932,3776577048,3762842600,71200267040,1881411700,42400,469183100,(-73095432388),74976844088,(-80904614756),(-3904427440),4328655220,13917394533,7206318440]⟩,⟨[Ya,Qcg,Qb,Qp,Qc,Qh,Zk,QE,Ql,ZS,ZD,QA,QfX,Qfc,QpC,Qi0,Qqj,W8,QE5],[12,(-155353095651),WdW,57347703276,43107871628,126259740828,XoE,QSK,25440,QTv,QTe,51283711067,9323037509,19115975012,(ZWz),QS8,WmC,Wnl,116194057446]⟩,⟨[Ya,Qcg,Qb,Zk,QX,Ql,ZS,ZD,Qq,Qam,QA,Qfc,QyX,QpC,Qi0,Qqj,W8,Qr,Zv],[12,(-427685723),WdW,XoE,QSK,25440,QTv,QTe,13110984628,83658845204,XoE,32256683864,Wpj,(ZWz),QS8,WmC,Wnl,192411349284,ViU]⟩,⟨[Ya,Qcg,Qb,Zk,QE,Ql,ZS,ZD,Qam,QA,Qfc,QyX,QpC,Qi0,Qqj,W8,Qr,QiA,QD],[4,9418116151,VgY,73920,376282340,8480,XoI,XDG,26316133860,6316832344,8772069260,30601240684,(-780885488),XC3,5091863207,XBY,66973463688,7170508544,14239831648]⟩,⟨[Ya,Qcg,Qb,Qp,Qt,QX,Ql,ZS,ZD,Qam,QfX,Qfc,QyX,QpC,Qi0,Qqj,W8,Qr,Qqh],[12,(-427685723),WdW,ViU,Vkb,QSK,25440,QTv,QTe,13388670172,16902045688,14023642036,Wpj,(ZWz),QS8,WmC,Wnl,205320406552,29811102956]⟩,⟨[Ya,Qcg,Qb,Qp,Qc,Qe,Zk,QE,Ql,ZS,ZD,Qam,QA,Qfc,QpC,Qi0,Qqj,QaD,QE5],[36,(-466059286953),148194268164,320544748354,277825253410,6773116680,Vkb,3386541060,76320,12971373192,844529580,4262784298,59156327580,31510204658,(-7027969392),7791579396,45826768863,230277583958,348582172338]⟩,⟨[Ya,Qcg,Qa,Qb,Qm,QE,Ql,ZS,ZD,Qam,QA,QyX,QpC,Qi0,Qqj,Qx,QaW,Qr,Zv],[12,(-427685723),38291176712,WdW,Zl3,QSK,25440,QTv,QTe,Xq3,59607943660,Wpj,(ZWz),QS8,WmC,19102374552,Xq3,38290826312,66973210888]⟩,⟨[Ya,Qcg,Qb,Qm,Zk,QE,Ql,ZS,ZD,Qq,Qam,QyX,QpC,Qi0,Qqj,QaD,QiA,Qr,Z4],[12,93318368861,WdW,Wnl,12734916368,QSK,25440,QTv,QTe,12734694608,42581991122,124335732256,(ZWz),QS8,WmC,55316907490,70309540938,195936082486,120380927898]⟩,⟨[Ya,Qcg,Qb,Qp,Qm,Zk,QE,Ql,ZS,ZD,QA,QyX,QpC,Qi0,Qqj,QaD,QY,Vn,QaK],[12,(-77009595627),WdW,52631861160,Wnl,12734916368,QSK,25440,QTv,QTe,45266815692,39171750012,(ZWz),QS8,WmC,52632082920,(-22343522264),(-39897166552),57436432428]⟩,⟨[Ya,Qcg,Qa,Qb,Qm,Qt,QX,Ql,ZS,ZD,Qam,QA,QyX,QpC,Qi0,Qqj,Vn,QD,Vg],[12,63342625493,35088277040,WdW,Wnl,25479227624,QSK,25440,QTv,QTe,35088055280,62810843332,109347860572,(ZWz),QS8,WmC,33959208260,12725521480,Vku]⟩,⟨[Ya,Qcg,Qb,Qp,Qc,Qh,Qm,Zk,QE,Ql,ZS,ZD,QA,QfX,Qfc,QpC,Qi0,Qqj,QE5],[204,(-2641002626067),839767519596,970395544572,753905736236,2150931005196,38380994520,216493578256,19190399340,432480,73504448088,4785667620,879348773339,156986500613,323466438164,(-39825159888),44152283244,259685023557,1975298976582]⟩,⟨[Ya,Qcg,Qb,Qm,Zk,QE,Ql,ZS,ZD,Qam,Qfc,QyX,QpC,Qi0,Qqj,Qx,Zt,Qr,QiA],[76,204211536245,312854566124,59476412528,50536063232,7149364460,161120,27384010072,1782895780,620026357876,223520807036,594057237684,(-14836824272),16448889836,96745400933,45177610648,25267329376,1727307738840,155190159368]⟩,⟨[Ya,Qcg,Qa,Qb,Qm,QX,Ql,ZS,ZD,Qq,Qam,Qfc,QyX,QpC,Qi0,Qqj,Qx,Qh4,Qbm],[12,(-427685723),26591311689,WdW,Zl3,QSK,25440,QTv,QTe,221449255087,140619058836,60736790680,Wpj,(ZWz),QS8,WmC,19102374552,Vkb,55273345865]⟩,⟨[Ya,Qcg,Qa,Qk,Qp,Qh,Qf,Qe,Qt,QX,Ql,ZS,ZD,Qam,W5,QRt,QGt,Qi0,WPj],[60,(-26753545599),27745876320,214200348732,224971150008,14208134796,11329731144,Vfd,213600801120,5644235100,127200,Vh4,1407549300,(-219286297164),224930532264,(-238809416828),3904427440,VfP,41752183599]⟩,⟨[Ya,Qcg,Qh,Qf,Qm,Qt,Zk,QE,Ql,Qam,QA,Qfc,W5,QGt,Qi0,QRq,Qv,QAb,Qr],[48,(-6422293296),73622960056,37138413804,9030822240,41401093884,37139300844,4515388080,101760,(-4983267564),44482704978,37461001718,80226971874,3123541952,10388772528,(-2419665645),17295164256,1126039440,380957646456]⟩,⟨[Ya,Qcg,Qa,Qb,Qh,Qm,QX,Ye,Ql,Qam,QA,W5,QRt,Qi0,QRq,Qv,QAb,Vn,QD],[8,(-1070382216),9572875858,13786517796,22312384710,1505137040,752564680,1561770976,16960,(-42880),36547662594,9572770898,26114414248,1731462088,(-5397340965),2882527376,187673240,8820163338,25469832736]⟩,⟨[Ya,Qcg,Qa,Qb,Qh,Qf,Qm,Qt,QX,Ye,Ql,ZS,ZD,Qam,QA,Qfc,QRt,Qi0,WFo],[24,(-16097072673),19167440298,81886876038,82167942896,16909302738,4515411120,76409498208,2257694040,4685312928,50880,8647582128,563019720,42720265824,102349623186,13487523928,109833935960,5194386264,22096527873]⟩,⟨[Ya,Qcg,Qa,Qk,Qh,Qf,Qe,Qt,QX,Ql,ZS,ZD,Qam,XS,QA,W5,Quh,QRW,Qi0],[4,(-963822572),1677762277,1271348039,8388926383,2630074993,XBY,XoE,376282340,8480,XoI,XDG,(-7177369081),57320937,9316476980,7553651421,516602670,X8o,XC3]⟩]
private theorem Js:FQ.allOk 18 JT=true:=by decide +kernel
private abbrev JV:List FQ.C:=[⟨[Ya,Qcg,Qa,Qb,Qp,Qc,Qh,Qf,Qe,Qt,QE,Qd,Ql,Qkl,QU,Q2T,QWJ,Zv8,Xen,QBi],[20,(-36613870019),52813952618,31411516910,74990383336,73095432388,79712889020,50918632070,3762842600,71200267040,1881411700,3904427440,42400,77000187316,27834789066,7206318440,469183100,10598356557,4328655220,18273858097]⟩,⟨[Ya,Qcg,Qb,Qp,Qh,Qf,Qe,Qi,Qt,QE,Qd,Ql,Qkl,QU,Q2T,QWJ,Zv8,Xen,QpQ],[6,(-27430633293),XDI,21272015693,Xs4,WmC,WSI,30463272263,51823352375,WMJ,WIa,12720,52338229150,W30,WAL,WIK,15971207635,WIw,18273858097]⟩,⟨[Ya,Qcg,Qa,Qb,Qc,Qh,Qf,Qe,Qt,Wm,QE,Qd,Ql,QU,Ww,QWJ,Zv7,QZG,ZRX,QBi],[24,(-6926733546),18784473936,37693820292,41514406476,94851545232,61102358484,4515411120,84636398856,803921592,2257694040,4685312928,50880,18001709416,76196265724,563019720,9815581899,8647582128,5194386264,10378601619]⟩,⟨[Ya,Qcg,Qa,Qb,Qp,Qh,Qf,Qe,Qt,QE,Qd,Ql,Qkl,QU,QWJ,Zv7,QZG,ZRX,QpQ],[6,(-22711497152),30463272263,XDI,51735287956,Xs4,WmC,WSI,Zl3,WMJ,WIa,12720,52338229150,W30,WIK,18133103167,WAL,WIw,18273858097]⟩,⟨[Ya,Qcg,Qa,Qb,Qc,Qh,Qf,Qe,Qt,Wm,QE,Ye,Ql,QU,Ww,Q2T,QJK,QZP,Qi6,QBi],[6,(-6204189510),5273124981,XDI,8647582128,22558873314,WmC,WSI,20005086720,1354993392,WMJ,WIa,12720,3923420857,20780085922,WAL,WIK,WIw,2290710750,WAL]⟩,⟨[Ya,Qcg,Qa,Qb,Qp,Qh,Qf,Qe,Qt,QE,Qd,Ql,Qkl,QU,Q2T,QWJ,XfB,QZP,QpQ],[6,(-13668569947),30463272263,XDI,51735287956,Xs4,WmC,WSI,Zl3,WMJ,WIa,12720,52338229150,W30,WAL,WIK,15971207635,WIw,18273858097]⟩,⟨[Ya,Qcg,Qb,Qp,Qc,Qh,Qf,Qe,Qi,Qt,QE,Qd,Ql,ZS,ZD,Qkl,QU,Ww,Y0,QBi],[6,(-4069919256),XDI,307458291,15583158792,Xs4,WmC,WSI,9498714861,30858794973,WMJ,WIa,12720,WAL,WIK,10409114346,6235279745,10575784874,WIw,3895789698]⟩,⟨[Ya,Qcg,Qa,Qb,Qh,Qf,Qe,Qi,Qt,QE,Ye,Ql,QU,Ww,QAb,Q2T,W1d,Y0,QpQ],[6,(-1919963436),3160330041,XDI,Xs4,WmC,WSI,2870596488,24230676600,WMJ,WIa,12720,W30,24432345734,WIK,WAL,4644865914,WIw,6057685230]⟩]
private theorem JB:FQ.allOk 19 JV=true:=by decide +kernel
end ProximityPrize.SubmissionBinaryLower
namespace ProximityPrize.SubmissionBinaryLower.ube.ubf
set_option autoImplicit false
set_option maxHeartbeats 70000000
set_option maxRecDepth 7200
theorem uDCE:Rules53 .g 32 ⟨12274767480,8158260031,-23060216746,5091863207,6438250526,-5137679725,-3066378344,94070585,195221372,1152035274,0,960,-3459533873,2120,360315922,23459155,216432761⟩:=by
 constructor
 ·intro k r e w a H c b v i p T u z L xT yT h lev hb0 hz cost
  have A:=h.pay.pole.1
  have B:=h.oddLimit
  have D:=h.q.he.1
  have F:=h.q.hc
  have I:=h.q.hL
  have J:=h.q.hX
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  norm_num[ubJ] at lev
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ez,ezr,erz,kz,kwz,az,ar⟩:=h.noG hz
  change Zero45 _ _ _ _ _ at cost
  rcases cost with ⟨t,l,x,y⟩|⟨t,y⟩|⟨t,y⟩|⟨t,y⟩|⟨t,y⟩;exact jnp16 Jv 0 h.q.hi h.bi D A un yn F h.cz ezr erz kz l x y B;exact jnp17 Jw 0 lev h.q.hi h.bi D A un yn F h.cz I J ezr erz t y B;exact jnp17 Jw 1 lev h.bi h.q.hv.2 D A uv yn F h.cz I J ezr erz t y B;exact jnp17 Jw 2 lev h.bi h.q.hv.2 D A uv yn F h.cz I J ezr erz t y B;exact jnp17 Jw 3 lev h.q.hi h.bi h.q.he.2 A yn F h.cz I J ez ezr kz kwz t y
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
  ·rcases hf with s0|s0;exact jnp18 Jt 0 lev J N h.q.hK B K A un uv yn h.q.hc M D I hg y s0;exact jnp18 Jt 1 lev F J h.q.ha B K A un uv yn h.q.hc M D I hg her y s0
  ·rcases h.far1 hg fx t with x|x;rcases hf with s0|s0;exact jnp18 Jt 2 lev F J N K A uv yn cm M D her t y x h.oddLimit s0;obtain s1|s1:=h.byR74 17;exact jnp18 Jt 3 lev F N B K A un av yn h.q.hc M D hg t y x s0 s1;exact jnp18 Jt 4 lev F J B K A un uv av yn cm M D t y x s0 s1;exact jnp18 Jt 5 lev F J B K A un uv yn cm M D I gr t y x
  ·rcases (show (4*(k-r+w)=2*H∧0≤L)∨3*H≤4*(k-r+w) by have:=h.q.hH;omega) with ⟨z2,l⟩|z3
   ·have y2: -9*H≤yT:=by exact jnp5 J4 0 z2 y
    exact jnp18 Jt 6 lev F J B K A un uv yn cm M I ef gr her y2 l
   ·exact jnp18 Jt 7 lev F J B K A un uv yn cm M D I gr her z3 y
  ·exact jnp18 Jt 8 lev F J B K A un uv yn cm M D I ef gr her y
  ·exact jnp18 Jt 9 lev F J N K A uv yn cm M D I ef gr her t y
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hg ie hk hs hv hL hX cost
  have A:=h.pay.pole.1
  have B:=h.q.he.2
  have D:=h.q.hi
  have F:=h.q.hv.2
  have I:=h.bi
  have J:=h.so
  have K:=h.cz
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
   ·rcases nu with s0|s0;exact jnp19 JB 0 lev D I F Q B J A uv yn N K hg hs lmu xmu t y s0;exact jnp19 JB 1 lev I F B J A un uv yn N K hg hs lmu xmu t y s0
   ·rcases nu with s0|s0;exact jnp19 JB 2 lev D I Q B J A uv ue yn N K hs rv xmu t l y s0;exact jnp19 JB 3 lev D I F B J A uv yn N K hg hs xmu t l y s0
   ·rcases nu with s0|s0;exact jnp19 JB 4 lev D I Q B J A uv ue yn cm K hs rv lmu x y g s0;exact jnp19 JB 5 lev D I F B J A uv yn N K hg hs lmu xmu t y s0
   ·rcases h.vCases with s0|⟨s0,s01,s02,s03,s04,s05⟩
    ·exact jnp18 Jt 10 lev I re J ut ue yn cm K ie hk rv l x y g s0
    ·have s06:1≤e:=by have:=D;omega
     have s07:=hv s0
     obtain s1|s1:=h.byR74 0;exact jLb fun O=>FQ.f2 JC 0 B s07 s1;exact jnp18 Jt 11 lev D I J A un uv yn cm K hs rv l x y g s1
  ·have y:=rest (by have:=h.q.hH;omega)
   simp only[Mode53.spec,ubL,ubM] at y
   rcases nu with s0|s0;exact jnp19 JB 6 lev I F Q B J A un uv yn N K h.q.hL h.q.hX hg hs rv y s0;exact jnp19 JB 7 lev D I B J A un uv yn cm K hs rv hX lmu g y s0
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hb0 high cost
  have A:=h.q.he.2
  have B:=h.q.hL
  have D:=h.q.hX
  have F:=h.q.hi
  have I:=h.pay.pole.1
  have J:=h.cz
  have K:=h.q.hv.2
  have M:=h.q.hc
  have N:=h.bi
  have Q:=h.so
  have R:=h.b0
  have S:=h.vCases
  have U:=h.q.hp
  have V:=h.ubv
  have W:=h.q.ha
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
   ·exact jnp18 Jt 12 lev R K A Q I uv ay M J hg high.eq hw la y t l x
   ·exact jnp18 Jt 13 lev R K A Q I uv ay M J B hg high.eq hw la y t x
   ·exact jnp18 Jt 14 lev R K A Q I uv ay M J D hg high.eq hw la y t l
   ·obtain s0|s0:=ubS U (by decide) 13
    ·exact jnp18 Jt 15 lev R K A Q ut av yn M J B D hg high.eq la y t s0
    ·rcases V high with ⟨s1,s11⟩|⟨s1,s11,s12,s13⟩|⟨s1,s11,s12,s13⟩|⟨s1,s11,s12,s13,s14⟩|⟨s1,s11,s12,s13,s14⟩
     ·rcases h.fix with s2|⟨s2,s21,s22⟩;exact jLb fun O=>FQ.f1 JA 0 s1 s2;exact jnp18 Jt 16 lev R A Q av yn M J B D hg high.eq la y t s0 s1 s21
     ·obtain s2|s2:=ubS U (by decide) 14
      ·rcases S with s3|⟨s3,s31,s32,s33,s34,s35⟩
       ·exact jnp18 Jt 17 lev R Q ut av yn M J B D hg high.eq la y t s0 s1 s3
       ·have s36:1≤e:=by have:=F;omega
        exact jLb fun O=>FQ.f7 JH 0 lev A hg high.eq t s2 s31 s33
      ·rcases S with s3|⟨s3,s31,s32,s33,s34,s35⟩
       ·exact jnp18 Jt 18 lev F R Q I uv yn M J B D ie high.eq la y t s2 s3
       ·have s36:1≤e:=by have:=F;omega
        exact jnp18 Jt 19 lev F I un uv ay cm J B D ie high.eq la g y t s2 s31
     ·exact jnp18 Jt 20 lev R K A Q I uv ay M J B D hg high.eq la y t s12
     ·exact jnp18 Jt 21 lev R Q I uv yn M J B D hg ie high.eq la y t s0 s11
     ·exact jnp18 Jt 21 lev R Q I uv yn M J B D hg ie high.eq la y t s0 s11
   ·exact jnp18 Jt 22 lev R K A Q I un uv ay M J hg high.eq la y t l x
   ·obtain s0|s0:=ubS U (by decide) 10
    ·exact jnp18 Jt 23 lev R K W A Q ut av yn M J B hg high.eq y t x s0
    ·obtain s1|s1:=step53 e 0
     ·exact jnp18 Jt 24 lev F R Q I av yn M J B hg ie high.eq la y t x s1
     ·rcases S with s2|⟨s2,s21,s22,s23,s24,s25⟩
      ·rcases V high with ⟨s3,s31⟩|⟨s3,s31,s32,s33⟩|⟨s3,s31,s32,s33⟩|⟨s3,s31,s32,s33,s34⟩|⟨s3,s31,s32,s33,s34⟩;rcases h.uCases with s4|⟨s40,s41,s42,s43,s44⟩;exact jnp18 Jt 25 lev F R Q yn M J B high.eq la y t x s0 s1 s2 s3 s4;exact jnp18 Jt 26 lev F N A Q uv ay M J B high.eq y t x s0 s2 s3 s42;exact jnp18 Jt 27 lev F R Q ut yn M J B high.eq la y t x s0 s1 s2 s3;exact jnp18 Jt 28 lev F R Q ut yn M J B high.eq la y t x s0 s2 s3 s32;exact jnp18 Jt 29 lev Q ut av yn M J B hg high.eq la y t x s0 s1 s2 s31;exact jnp18 Jt 29 lev Q ut av yn M J B hg high.eq la y t x s0 s1 s2 s31
      ·have s26:1≤e:=by have:=F;omega
       obtain s3|s3:=ubS U (by decide) 11;exact jLb fun O=>FQ.f7 JH 1 lev A hg high.eq t s21 s23 s3;exact jnp18 Jt 30 lev F Q I un uv ay cm J B ie la g y t x s21 s3
   ·rcases V high with ⟨s0,s01⟩|⟨s0,s01,s02,s03⟩|⟨s0,s01,s02,s03⟩|⟨s0,s01,s02,s03,s04⟩|⟨s0,s01,s02,s03,s04⟩
    ·rcases h.fix with s1|⟨s1,s11,s12⟩;exact jLb fun O=>FQ.f1 JA 0 s0 s1;exact jnp18 Jt 31 lev N K A av yn cm J D high.eq high.w2 lm g y t l s0 s11
    ·obtain s1|s1:=step53 b 0
     ·rcases S with s2|⟨s2,s21,s22,s23,s24,s25⟩
      ·exact jnp18 Js 0 lev N ut av yn cm J D high.eq high.w2 g y t l s01 s02 s1 s2
      ·have s26:1≤e:=by have:=F;omega
       exact jnp18 Js 1 lev F N A ut ay cm J D high.eq high.w2 g y t l s2 s21 s25
     ·exact jnp18 Js 2 lev N K ut av yn cm J D high.eq high.w2 g y t l s0 s02 s1
    ·rcases S with s1|⟨s1,s11,s12,s13,s14,s15⟩
     ·exact jnp18 Js 3 lev N A ut av yn cm J D high.eq high.w2 lm g y t l s0 s1
     ·have s16:1≤e:=by have:=F;omega
      exact jnp18 Js 1 lev F N A ut ay cm J D high.eq high.w2 g y t l s1 s11 s15
    ·exact jnp18 Js 4 lev F N ut ay cm J D ie high.eq lm g y t l s0 s01 s02
    ·exact jnp18 Js 4 lev F N ut ay cm J D ie high.eq lm g y t l s0 s01 s02
   ·rcases se g t with ⟨eq7,y7⟩|ge8
    ·simp only at y7
     rcases V high with ⟨s0,s01⟩|⟨s0,s01,s02,s03⟩|⟨s0,s01,s02,s03⟩|⟨s0,s01,s02,s03,s04⟩|⟨s0,s01,s02,s03,s04⟩
     ·rcases h.fix with s1|⟨s1,s11,s12⟩;exact jLb fun O=>FQ.f1 JA 0 s0 s1;exact jnp18 Js 5 lev N K A av yn cm J B D high.eq high.w2 lm g y7 eq7 s0 s11
     ·exact jnp18 Js 6 lev F N A ut uv ay cm J B D high.eq high.w2 g y7 eq7 s0 s02
     ·rcases S with s1|⟨s1,s11,s12,s13,s14,s15⟩
      ·exact jnp18 Js 7 lev N A ut av yn cm J B D high.eq high.w2 lm g y7 eq7 s0 s1
      ·have s16:1≤e:=by have:=F;omega
       exact jnp18 Js 8 lev F N A ut ay cm J B D high.eq high.w2 g y7 eq7 s1 s11 s15
     ·exact jnp18 Js 9 lev N ut ay cm J B D ie high.eq high.w2 high.w5 lm g y7 eq7 s0 s02
     ·exact jnp18 Js 9 lev N ut ay cm J B D ie high.eq high.w2 high.w5 lm g y7 eq7 s0 s02
    ·exact jnp18 Js 10 lev F N A I un uv ay cm J B D high.eq high.w2 high.w5 g y ge8
  ·have y:=rest (by have:=h.q.hH;omega)
   simp only[Mode53.spec,ubL,ubM] at y
   have top:=hb2 g
   rcases top with s0|⟨s0,s02⟩|s0
   ·exact jnp18 Js 11 lev F R K A Q I uv ay J B D high.eq la g cg y s0
   ·exact jnp18 Js 12 lev F R K A Q I uv ay J D high.eq la g cg y s0 s02
   ·rcases V high with ⟨s1,s11⟩|⟨s1,s11,s12,s13⟩|⟨s1,s11,s12,s13⟩|⟨s1,s11,s12,s13,s14⟩|⟨s1,s11,s12,s13,s14⟩
    ·rcases h.fix with s2|⟨s2,s21,s22⟩;exact jLb fun O=>FQ.f1 JA 0 s1 s2;obtain s3|s3:=ubS U (by decide) 20;exact jnp18 Js 13 lev N K W A av yn J B D high.w2 high.w5 lm cg y s0 s1 s3;obtain s4|s4:=step53 e 0;exact jnp18 Js 14 lev N av ay J B D ie high.eq high.w2 lm g cg y s0 s1 s21 s4;rcases h.uCases with s5|⟨s50,s51,s52,s53,s54⟩;exact jnp18 Js 15 lev N av yn J B D high.eq high.w2 lm g cg y s0 s1 s21 s3 s5;exact jnp18 Js 16 lev N K uv ay J B D high.eq high.w5 lm g cg y s0 s1 s21 s52
    ·obtain s2|s2:=ubS U (by decide) 20
     ·exact jnp18 Js 17 lev N K W I av yn J B D high.eq high.w2 lm cg y s0 s12 s2
     ·rcases S with s3|⟨s3,s31,s32,s33,s34,s35⟩
      ·obtain s4|s4:=step53 e 0;exact jnp18 Js 18 lev F N ut yn J B D high.eq high.w2 g cg y s0 s1 s11 s3 s4;exact jnp18 Js 19 lev N ut av yn J B D ie high.eq g cg y s0 s12 s2 s3 s4
      ·have s36:1≤e:=by have:=F;omega
       obtain s4|s4:=ubS U (by decide) 21;exact jnp18 Js 20 lev N K ut av yn J B D high.w2 g cg y s0 s12 s3 s31 s4;exact jnp18 Js 21 lev F N ut uv ay J B D high.eq high.w2 g cg y s0 s31 s35 s4
    ·rcases S with s2|⟨s2,s21,s22,s23,s24,s25⟩
     ·obtain s3|s3:=ubS U (by decide) 20;exact jnp18 Js 22 lev N K W A ut av yn J B D high.w2 high.w5 lm cg y s0 s3;exact jnp18 Js 23 lev N ut av yn J B D high.eq lm g cg y s0 s1 s11 s2 s3
     ·have s26:1≤e:=by have:=F;omega
      exact jLb fun O=>FQ.f6 J5 0 F A high.w2 s12 s2 s21
    ·exact jnp18 Js 24 lev F N ut ay J B D ie high.eq lm g cg y s0 s1 s11 s12
    ·exact jnp18 Js 24 lev F N ut ay J B D ie high.eq lm g cg y s0 s1 s11 s12
  ·have y:=rest (by have:=h.q.hH;omega)
   simp only[Mode53.spec,ubL,ubM] at y
   have top:=hb3 g
   rcases top with s0|⟨s0,s02,s03⟩|s0
   ·exact jnp18 Js 25 lev F R K A Q I uv ay J B D high.eq la g cg y s0
   ·rcases S with s1|⟨s1,s11,s12,s13,s14,s15⟩
    ·exact jnp18 Js 26 lev A Q ut uv av yn J high.eq high.w2 lm la cg y s0 s02 s03 s1
    ·have s16:1≤e:=by have:=F;omega
     exact jnp18 Js 27 lev F N A ut ay cm J high.eq high.w2 la g y s0 s02 s03 s11 s15
   ·exact jnp18 Js 28 lev F N A Q ut uv ay cm J B D high.eq high.w2 lm g y s0
  ·have y:=rest (by have:=h.q.hH;omega)
   simp only[Mode53.spec,ubL,ubM] at y
   exact jnp18 Js 29 lev F R A Q I uv ay J B D high.eq hw high.w2 la g cg y
