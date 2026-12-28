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
private def Ye:FQ.R:=.lt (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.mul 18094073 WN) VdF) Vdv) (.mul 3967370 QH)) (.mul 9743182 WD)) (.mul (-13709952) QF)) (.mul (-4263857) WO)) (.mul 786705 QQ)) (.mul 249437 Q8)) (.mul 1585774 Q4)) (.mul 140710 QS)) (.mul 351026 QP)) Qn
private def Ya:FQ.R:=.le QD1 QS
private def Yh:FQ.R:=.le XL9 QK
private def Yf:FQ.R:=.lt (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.mul 18094073 WN) VdF) Vdv) (.mul 3967370 QH)) (.mul 9743182 WD)) (.mul (-13709952) QF)) (.mul (-4263857) WO)) (.mul 786705 QQ)) QgU) (.mul 249437 Q8)) (.mul 1585774 Q4)) (.mul (-3581316) QK)) (.mul 140710 QS)) (.mul 351026 QP)) Qn
private def Yc:FQ.R:=.lt (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.mul 18094073 WN) VdF) Vdv) (.mul 3967370 QH)) (.mul 9743182 WD)) (.mul (-13709952) QF)) (.mul (-4263857) WO)) (.mul 786705 QQ)) QgU) (.mul 249437 Q8)) (.mul 1585774 Q4)) (.mul (-3581316) QT)) (.mul 140710 QS)) (.mul 351026 QP)) Qn
private def Yi:FQ.R:=.le Qrg QS
private def Yk:FQ.R:=.lt (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.mul 18094073 WN) VdF) Vdv) (.mul 3967370 QH)) (.mul 9743182 WD)) (.mul (-13709952) QF)) (.mul (-4263857) WO)) (.mul 786705 QQ)) QgU) (.mul 249437 Q8)) (.mul 1585774 Q4)) (.mul (-3581316) Q0)) (.mul 140710 QS)) (.mul 351026 QP)) Qn
private def Yj:FQ.R:=.eq Q9 (.sub (.add VC QK) QW)
private abbrev YZ:List FQ.C:=[⟨[Vi,Zh],[1,1]⟩]
private theorem YY:FQ.allOk 1 YZ=true:=by decide +kernel
private abbrev Y0:List FQ.C:=[⟨[QbV,Vi,Qgx],[1,1,1]⟩,⟨[QbV,XdK,Vb8],[1,1,1]⟩,⟨[Zh,Qtw,QGC],[2,1,1]⟩]
private theorem YV:FQ.allOk 2 Y0=true:=by decide +kernel
private abbrev Y9:List FQ.C:=[⟨[Qj,Qk,WaQ,Qdx,Zh,Qb2],[4,1,1,1,3,2]⟩]
private theorem Jh:FQ.allOk 5 Y9=true:=by decide +kernel
private abbrev Ja:List FQ.C:=[⟨[Qk,Xe,QwE,Qew,QlY,WaY,VcA],[3,2,4,1,1,3,6]⟩,⟨[Xo,Qw,QwE,QlY,Qgt,WP,XGu],[7,6,8,2,3,3,12]⟩,⟨[Xo,Qa,Qdm,Qll,Qax,Vd],[2,1,1,1,(-3),1]⟩,⟨[Xo,Qk,Xe,Qw,QlY,ZQy,Xff],[5,3,3,3,1,(-4),6]⟩,⟨[Xo,Qk,Xe,QlY,ZQy,WaY,ZSw],[5,3,3,1,(-4),3,6]⟩]
private theorem YU:FQ.allOk 6 Ja=true:=by decide +kernel
private abbrev Jb:List FQ.C:=[⟨[Xo,Xe,Qhj,Qdm,W0y,Qax,Vd,ZSw],[3,1,(-1),1,(-2),(-5),(-1),3]⟩]
private theorem YX:FQ.allOk 7 Jb=true:=by decide +kernel
private abbrev Jc:List FQ.C:=[⟨[Qw,Xe,W0j,Wks,Wku,XGN,Qax,QRw,QCl],[10,135,(-20),1,1,5,(-135),65,80]⟩,⟨[Qk,QvV,W0j,Wks,XdJ,Qdx,W1S,QD],[93,93,(-10),1,15,98,3,60]⟩,⟨[Qj,Qp,Qo,Qk,Qb8,Qud,Qf9,QiQ,ZQq],[14,6,1,2,2,2,5,(-1),1]⟩,⟨[Qj,Qp,Qo,Qk,Qb8,Qud,Qf9,QiQ,ZQr],[14,6,1,2,2,2,5,(-1),1]⟩,⟨[Qk,QWQ,Qew,QA7,Qsj,Wbn,Qk9],[3,1,3,1,2,1,2]⟩]
private theorem YS:FQ.allOk 8 Jc=true:=by decide +kernel
private abbrev Jd:List FQ.C:=[⟨[We,Qj,Qp,QM,Qk,QcZ,Q6i,Qmo,WEJ,W1D],[10,14,6,6,2,2,12,(-6),1,10]⟩,⟨[Qj,QM,Qk,QcZ,Q6i,Qnk,Qmo,WEJ,WxG,XFA],[14,6,2,2,12,6,(-6),1,16,6]⟩,⟨[Qj,Qk,Qb8,Wbo,XEs,Vat,.eq Qqq Xic,ZdY,Zwb,Zh],[32,8,8,4,(-4),(-8),(-1),4,20,24]⟩]
private theorem YW:FQ.allOk 9 Jd=true:=by decide +kernel
private abbrev Je:List FQ.C:=[⟨[Qj,Qk,QcZ,WkM,QZb,Zup,.eq QtR Xic,VbI,.le WlF Qi4,QH0,Zwb],[40,16,16,28,28,56,(-11),72,28,24,76]⟩]
private theorem Ji:FQ.allOk 10 Je=true:=by decide +kernel
private abbrev Jf:List FQ.C:=[⟨[Ye,Qc,Qa,Qb,Qg,Qe,Qi,Wm,Qz,Qu,WQ,Wr,Qd,Ql],[1,786705,4021300,427649,249437,1585774,64828,5413297,65428,Zs8,600,(-3966770),140710,351026]⟩,⟨[Ye,Qc,Ya,Qa,Qb,Q6,Qm,QC,Qu,Wf,Qhs,Qx,Z4,QT9],[2,W5A,281420,19132106,855298,10958650,5479325,261712,16462454,(-1983685),702052,2307777,262912,498874]⟩,⟨[Ye,Qc,Ya,Qh,Qa,Qb,Qm,Qu,Wf,Qhs,Qx,Qnh,XdV,Qad],[4,3146820,562840,21653188,37479076,1710596,10958650,33186620,1446527,1404104,4615554,21655588,997748,21917300]⟩,⟨[Ye,Qc,Ya,Qh,Qa,Qb,Qg,Qm,WK,QC,WY,WQ,Qfk,QpN],[2,W5A,281420,17927084,17404564,855298,498874,3171548,4615554,9492820,11846900,10958650,2765435,702052]⟩]
private theorem YT:FQ.allOk 13 Jf=true:=by decide +kernel
private abbrev Y1:List FQ.C:=[⟨[Ye,Qc,Ya,Qo,Qj,Qw,Qv,Qb,Qg,Qz,Qu,Wf,Qhs,QRy,QCi],[774,608909670,108909540,2942194923,13432916570,798926121,415628516,331000326,124875956,1779557365,11358511890,(-1598943127),271694124,74687106,68188282]⟩,⟨[Ye,Qc,Ya,Qo,Qj,Qf,Qnt,Qg,Qm,QC,Wf,Qhs,QRy,Qx,QwP],[2,W5A,281420,206854286,198601788,855298,78873274,498874,5479325,228367216,(-34565046),702052,5906974,2307777,84780248]⟩,⟨[Ye,Qc,Ya,Qo,Qj,Qw,Qb,Qnt,Qm,Qu,Wf,Qhs,QRy,Qx,ZSo],[42,33041610,5909820,116296100,529252908,19693640,17961258,51926305,115065825,665467734,(-94950085),14743092,455465,48463317,5238177]⟩,⟨[Ye,Qc,Ya,Qj,Qb,Qnt,Qe,Qi,QC,Qz,Qu,Wf,Qhs,QRy,ZSp],[106,83390730,14915260,903938764,45330794,386964805,168092044,542248350,92198540,561528400,723787142,(-256616965),37208756,9640025,13220161]⟩,⟨[Ye,Qc,Ya,Qj,Qw,Qb,Qm,Qz,Qu,Wf,Qhs,QRy,Qx,QHT,ZSn],[84,66083220,11819640,802848496,8704235,35922516,147522300,82609350,1015733918,(-189900170),29486184,910930,14317284,157600775,10476354]⟩,⟨[Ye,Qc,Ya,Qj,Qb,Qnt,Qe,Qm,QC,Qz,Qu,Wf,Qhs,QRy,QDU],[106,83390730,14915260,222975754,45330794,1035501005,149869299,18222745,748217850,272181480,344642902,(-281560665),37208756,22111875,13220161]⟩,⟨[Ye,Qc,Ya,Qj,Qb,Qnt,Qe,Qm,QC,Qz,Qu,Wf,Qhs,QRy,Wfz],[106,83390730,14915260,420030984,45330794,910782505,164835519,3256525,566128840,287147700,519248802,(-266594445),37208756,14628765,13220161]⟩,⟨[Ye,Qc,Ya,Qo,Qj,Qw,Qv,Qb,Qg,Qwz,Qz,Qu,Wf,Qhs,QCi],[774,608909670,108909540,2942194923,13432916570,798926121,415628516,331000326,50188850,74687106,1779557365,11358511890,(-1598943127),271694124,68188282]⟩,⟨[Ye,Qc,Ya,Qo,Qj,Qv,Qb,XA,QC,Qz,Qu,Wf,Qhs,Qsq,QCi],[54,42482070,7598340,448897108,1250660444,2238940,23093046,65109050,220264758,26491590,904171098,(-130173635),18955404,2904092,WCF]⟩,⟨[Ye,Qc,Ya,Qa,Qb,Qnt,Qe,Qi,Qt,QC,Qz,Wf,Qhs,Qsq,QwP],[12,9440460,1688520,99244364,5131788,143673384,19029288,9656596,3769576,123711224,35819460,(-61539491),4212312,997748,158639604]⟩,⟨[Ye,Qc,Ya,Qo,Qa,Qj,Qw,Qb,Qnt,Qm,Qu,Wf,Qhs,Qx,ZSo],[2,W5A,281420,5255955,910930,24681988,981170,855298,2494370,5479325,31428674,(-4478055),702052,2307777,249437]⟩,⟨[Ye,Qc,Ya,Qa,Qb,Qnt,Qe,Qi,Wm,QC,Qz,Qu,Wf,Qhs,ZSp],[4,3146820,562840,3861587,1710596,14966220,6343096,6498837,15418463,7480710,6498837,22947428,(-8956110),1404104,498874]⟩,⟨[Ye,Qc,Ya,Qj,Qv,Qb,Q6,Qm,Wm,Qu,Wf,Qhs,Qx,QHT,ZSn],[2,W5A,281420,14709308,2400,855298,1316225,5025060,908530,23947964,(-4478055),702052,1853512,3740355,249437]⟩,⟨[Ye,Qc,Ya,Qw,Qb,Q6,Qm,Wf,Qhs,Qsq,Qx,QDU,QR9,Qr,XN],[538,423247290,75701980,1973073480,230075162,6816517416,1473938425,(-1652484785),188851988,94220928,620792013,17666424,183798526,8927200780,9021670366]⟩,⟨[Ye,Qc,Ya,Qp,Qb,Qnt,Qm,Wf,Qhs,Qx,QDU,QR9,Qr,Qad,Zv],[10,7867050,1407100,32421678,4276490,137105520,W74,(-27056615),3510260,11538885,1713819,933268,133511422,20516870,128530425]⟩,⟨[Ye,Qc,Ya,Qj,Qb,Qm,QC,Qu,Wf,Qhs,Qsq,Qx,QDU,QR9,Z4],[108,84964140,15196680,3299916486,46186092,295883550,1604499534,1743747216,(-315333340),37910808,17533840,124619958,3287595,32237514,1971679109]⟩,⟨[Ye,Qc,Ya,Qb,Qnt,Qm,Qu,Wf,Qhs,Qsq,Qx,QDU,W0K,WpQ,Zv],[5250,4130201250,738727500,2245157250,22085168145,14383228125,43557438750,(-9201266885),1842886500,202567163,6057914625,196842213,308158335,9376298550,26422762370]⟩,⟨[Ye,Qc,Ya,Qj,Qb,Qm,QC,Qu,Wf,Qhs,Qsq,Qx,QDU,Z4,Qad],[54,42482070,7598340,953269746,23093046,147941775,248839110,800234688,(-100952525),18955404,3990992,62309979,748311,332432905,161187570]⟩,⟨[Ye,Qc,Ya,Qj,Qb,Qnt,Qe,Qi,QC,Qz,Qu,Wf,Qhs,Wfz,WkK],[16,12587280,2251360,102042924,6842384,139684720,25372384,7849360,51227620,47759280,110394852,(-50453205),5616416,1995496,58515060]⟩,⟨[Ye,Qc,Ya,Qb,Qe,Q6,Qi,Qz,Wf,Qhs,Qsq,Wfz,Qnh,WxK,Zv1],[18580,14616978900,2614391800,7945718420,29463680920,76580936280,206497841300,154151849900,(-14099649955),6522063080,2483488888,2316135508,209300110620,7448198220,124877152240]⟩,⟨[Ye,Qc,Ya,Qb,Qe,Qi,QC,Qz,Wf,Qhs,Qsq,Qnh,WxK,WpQ,Qd4],[412,324122460,57972520,176191388,653338888,1258125812,3320836008,1757803856,1009037631,144622712,113972072,10229589844,239148172,1709581080,6338646276]⟩,⟨[Ye,Qc,Ya,Qh,Qa,Qb,Qm,Qu,Wf,Qhs,Qsq,Qx,Wfz,Qnh,Q50],[48,37761840,6754080,238636111,93552876,20527152,131503800,398239440,(-45899206),16849248,3492118,55386648,748311,176454096,143277840]⟩,⟨[Ye,Qc,Ya,Qa,Qb,Qe,Qi,Wm,Qz,Wf,Qhs,Qsq,Wfz,Qnh,Zv1],[1940,1526207700,272977400,12905384220,829639060,3076401560,31000341340,9439210440,16095510700,(-710535215),680990440,58873484,153643664,13355242860,9871954220]⟩,⟨[Ye,Qc,Ya,Qb,Qe,Qi,QC,Qz,Wf,Qhs,Qsq,Qnh,WpQ,WF5,XN],[206,162061230,28986260,88095694,326669444,629062906,1660418004,878901928,(-287811969),72311356,56986036,1945471784,854790540,119574086,3169323138]⟩,⟨[Ye,Qc,Ya,Qh,Qa,Qb,Qnt,Qm,Qz,Qu,Wf,Qhs,Qx,WpQ,QT9],[2,W5A,281420,10826594,13456497,855298,5413897,5348469,130856,16462454,(-1983685),702052,2176921,5413897,498874]⟩,⟨[Ye,Qc,Ya,Qo,Qj,Qb,Qg,We,Qm,QC,Qu,Yh,QcY,QtA,QRy],[2,W5A,281420,266055706,326065369,855298,498874,4615554,3171548,216740581,71255704,5479325,(-12942335),702052,5479325]⟩,⟨[Ye,Qc,Ya,Qo,Qj,Qw,Qv,Qb,Qwz,QC,Qz,Qu,QcY,QtA,QCi],[18,14160690,2532780,133785361,390594640,13910947,10832962,7697682,2904092,50188850,41385055,278157630,(-39519089),6318468,1585774]⟩,⟨[Ye,Qc,Ya,Qo,Qj,Qb,Qe,Qm,XA,QC,Qz,Qu,QcY,QtA,Qsq],[6,Zal,844260,22214510,92166414,W7Q,7244844,2269800,7483110,19716540,2943510,79319802,(-10939795),WUJ,498874]⟩,⟨[Ye,Qc,Ya,Qo,Qj,Qb,Qwz,We,QaR,QC,Qz,Qu,Yh,QkP,Qpb],[12,9440460,1688520,89213857,223442266,5131788,614583,41367516,792887,83675410,16949514,152493774,614583,21060146,4212312]⟩,⟨[Yf,Ya,Qh,Qa,Qb,Qf,Qg,Qe,Qi,Qt,WK,QIi,Qgq,We5,Qzc],[1,140710,13709902,3955872,376104,51545,249437,1585774,18984397,16387130,8076592,786705,8267129,351026,5530870]⟩,⟨[Yf,Qh,Qa,Qk,Qf,Qg,Qm,Qt,QIi,Qgq,Qq,Wf,Qpb,Qd,Qzc],[3,51061397,14851027,6948280,Zs8,748311,WCF,6923331,WU7,40954571,9931691,1140086,Wy0,422130,W7D]⟩,⟨[Yf,Ya,Qh,Qa,Qk,Qf,Qg,Qm,Qt,QIi,Qq,QxC,Wf,Qpb,Qe2],[3,422130,51061397,39520229,6948280,Zs8,748311,WCF,6923331,WU7,9931691,W7D,1140086,Wy0,16285369]⟩]
private theorem YL:FQ.allOk 14 Y1=true:=by decide +kernel
private abbrev Y2:List FQ.C:=[⟨[Yf,Ya,Qh,Qa,Qk,Qf,Qg,Qe,Qi,Qt,QIi,QxC,Qip,QpM,WPy],[3,422130,24844337,Z5t,6948280,Zs8,748311,WCF,417047,ZkN,WU7,8383833,16285369,2019148,Wy0]⟩,⟨[Yf,Qc,Qa,Qb,Qg,Qe,Qi,WK,Wm,Qy,Za,Yi,QlE,Qr,XN],[1,786705,3955872,427649,249437,1585774,Zs8,650,13709902,(-3966720),3581316,140710,351026,16593310,8230577]⟩,⟨[Yf,Qc,Qh,Qa,Qb,Qg,Qe,Qy,Za,Yi,QlE,Qr,Qad,QD,Qe0],[1,786705,13709902,17666424,427649,249437,1585774,9743182,3581316,140710,351026,16593310,5479325,5479325,13710552]⟩,⟨[Yf,Qc,Qh,Qk,Qf,Qg,Qe,Q6,QU,Za,Yi,QlE,Qr,QD,XM],[3,WU7,Z07,4668108,5951055,748311,WCF,W7D,2280172,10743948,422130,Wy0,ZkN,WJb,Z5t]⟩,⟨[Yf,Qc,Qh,Qa,Qb,Qg,WK,Xq,Qy,Za,Yi,QlE,Qr,Qaj,W8],[1,786705,13709902,3955872,427649,249437,Zs8,5479325,4263857,3581316,140710,351026,16593310,13710552,1585774]⟩,⟨[Yf,Qc,Qh,Qa,Qk,Qf,Qg,Qe,QU,Za,Yi,QlE,QY,QD,VZ],[3,WU7,Z07,Z5t,4668108,5951055,748311,WCF,2280172,10743948,422130,Wy0,ZkN,WJb,W7D]⟩,⟨[Yf,Qc,Qh,Qa,Qk,Qf,Qg,Qe,Qi,Qt,Za,QlV,Zf,QgF,Qyl],[3,WU7,Z07,Z5t,6948280,Zs8,748311,WCF,417047,ZkN,10743948,1140086,422130,Wy0,W7D]⟩,⟨[Yf,Qc,Qh,Qa,Qk,Qf,Qg,Qe,Za,Qbg,Qd,QUg,QD,Qo8,Qr],[3,WU7,41129706,Z5t,6948280,Zs8,748311,WCF,10743948,1140086,422130,Wy0,WJb,W7D,ZkN]⟩,⟨[Yf,Qa,Qj,Qb,Qg,Qe,QA,WeL,Wxd,QgF,Qww,Zf,QD,Qlu,XGI],[2,18870394,32663196,855298,498874,3171548,16462454,6113692,524470,702052,(-1983685),281420,10958650,27419804,32923608]⟩,⟨[Yf,Qh,Qa,Qb,Qg,Qe,WeL,Wxd,QgF,Qww,Zf,Qr,QD,Qlu,WOM],[4,32922308,70665696,1710596,997748,6343096,12227384,1048940,1404104,4263857,562840,66373240,21917300,21917300,32924908]⟩,⟨[Yf,Qh,Qk,Qf,Qg,Qe,WeL,Wxd,QgF,Qww,Zf,Qr,QD,Qlu,XM],[3,Z07,6948280,Zs8,748311,WCF,9170538,786705,Wy0,1140086,422130,ZkN,WJb,W7D,Z5t]⟩,⟨[Yf,Qh,Qa,Qk,Qf,Qg,We,WeL,Wxd,QgF,Qww,Zf,Qr,W8,QPl],[3,Z07,Z5t,6948280,Zs8,748311,WJb,9170538,786705,Wy0,1140086,422130,ZkN,WCF,W7D]⟩]
private theorem YM:FQ.allOk 14 Y2=true:=by decide +kernel
private abbrev Y4:List FQ.C:=[⟨[Ye,Qc,Ya,Qa,Qw,Qb,Qe,Qi,Wm,WFQ,Qz,Qu,Wf,Qhs,QDU,WFJ],[2,W5A,281420,13780851,21203345,855298,3171548,28814911,9579409,19954960,15097076,1496234,(-4478055),702052,249437,19954960]⟩,⟨[Ye,Qc,Ya,Qb,Qe,WFI,Qi,Wm,QC,Qz,Qu,Wf,Qhs,QDU,Zv1,W1a],[4,3146820,562840,1710596,6343096,36048333,13094858,4313830,29689976,15349164,2992468,(-8956110),1404104,498874,39909920,36048333]⟩,⟨[Yc,Ya,Qh,Qa,Qj,Qv,Qk,Qf,Qg,Qe,XA,QrY,QhQ,V9,We5,Wj4],[15,2110650,205648530,73935084,41798323,46610981,59410602,65825337,3741555,23786610,W74,11800575,106096047,2238861,5265390,74007606]⟩,⟨[Yc,Qh,Qa,Qj,Qv,Qk,Qf,Qg,Qe,XA,QrY,QhQ,Wf,Qpb,Qd,Wj4],[15,205648530,73935084,41798323,46610981,59410602,65825337,3741555,23786610,W74,11800575,106096047,18035031,5265390,2110650,74007606]⟩,⟨[Yc,Ya,Qh,Qa,Qp,Qb,Qwz,Qm,Qt,XA,QrY,Qmc,Qip,ZJ,QNj,Qhs],[2,281420,23546998,49436568,29568814,855298,498874,3171548,3118932,498874,W5A,5589222,3373932,22448942,2981433,702052]⟩,⟨[Yc,Ya,Qh,Qa,Qb,Qwz,Qm,Qt,XA,QrY,Qq,Qmc,Qip,ZJ,QbC,Qpb],[2,281420,53115812,49436568,855298,498874,3171548,3118932,498874,W5A,29568814,5589222,3373932,22448942,2981433,702052]⟩,⟨[Yf,Qc,Qh,Qa,Qk,Qf,Qg,Qe,Qi,Qt,Qgq,QU,Zf,Zv2,Qpd,Qpi],[3,WU7,41129706,4919336,4668108,5951055,748311,WCF,417047,ZkN,38594456,2280172,422130,12334601,Wy0,12334601]⟩,⟨[Yf,Qc,Qh,Qa,Qk,Qf,Qg,Qe,Qi,Qt,Qgq,QU,Zv4,Qd,QeR,Qpi],[3,WU7,41129706,4919336,4668108,5951055,748311,WCF,417047,ZkN,38594456,2280172,12334601,422130,Wy0,12334601]⟩,⟨[Yf,Qc,Qh,Qa,Qk,Qf,Qg,Qe,Qi,Qt,Qgq,QU,Zv5,Xg,QlE,Qpi],[3,WU7,41129706,4919336,4668108,5951055,748311,WCF,417047,ZkN,38594456,2280172,12334601,422130,Wy0,12334601]⟩,⟨[Yf,Qh,Qa,Qk,Qf,Qg,Qe,Qm,Wm,QIi,QU,Ww,.le (.sub QT Qkb) QS,Qe2,.le (.add Q0a Qzo) QP,Qpi],[3,32050743,13346847,4668108,5951055,748311,1077816,3679506,9078963,WU7,2280172,8427511,422130,5941623,Wy0,3581364]⟩,⟨[Yc,Qc,Ya,Qh,Qj,Qk,Qf,Qg,Qm,XA,QhQ,QgI,XS,Qbu,QcY,XFq],[7,5506935,984970,66052820,18220999,59170290,2330845,1746059,11100418,5384813,45533402,29916494,3822121,(-35301307),9180772,2457182]⟩,⟨[Yc,Qc,Ya,Qh,Qa,Qj,Qv,Qk,Qg,Qe,QhQ,QgI,Qbu,Qg6,QET,QD],[5,3933525,703550,46607731,2703249,4800566,2727423,41745313,W4G,WZu,31431824,ZFJ,(WHt),ZrC,W6c,W74]⟩,⟨[Yc,Qc,Ya,Qh,Qa,Qj,Qk,Qf,Qg,We,QhQ,Qbu,Qg6,QET,W8,QES],[5,3933525,703550,XBg,Xtl,4800566,19803534,ZFJ,W4G,W74,31431824,(WHt),ZrC,W6c,WZu,W7D]⟩,⟨[Yc,Qc,Qh,Qj,Qv,Qk,Qf,Qg,Qe,QhQ,Qbu,QlV,Zf,QgF,QD,Qyw],[3,WU7,65774734,22596362,Z5t,16811126,18094073,748311,WCF,48433128,(-29588538),6071509,422130,Wy0,WJb,Xtl]⟩,⟨[Yc,Qc,Qh,Qa,Qj,Qk,Qf,Qg,We,QhQ,Qbu,QlV,Zf,QgF,W8,QES],[5,3933525,XBg,Xtl,4800566,19803534,ZFJ,W4G,W74,31431824,(WHt),ZrC,703550,W6c,WZu,W7D]⟩,⟨[Yc,Qc,Qh,Qa,Qk,Qf,Qg,Qe,QhQ,Qbu,Qbg,Qd,QUg,QD,QY,Qjf],[5,3933525,XBg,Xtl,19803534,ZFJ,W4G,WZu,31431824,(WHt),ZrC,703550,W6c,W74,(-4800566),(WHt)]⟩,⟨[Yc,Qc,Qh,Qa,Qj,Qk,Qf,Qg,We,QhQ,Qbu,Qbg,Qd,QUg,W8,QES],[5,3933525,XBg,Xtl,4800566,19803534,ZFJ,W4G,W74,31431824,(WHt),ZrC,703550,W6c,WZu,W7D]⟩,⟨[Yc,Qc,Ya,Qh,Qp,Qb,QnD,Qbu,QA,Zg,QbC,QtA,QCi,Qr,W1y,QD],[2,W5A,281420,12281896,8567676,855298,12643538,40424984,5969910,37438448,6972425,702052,498874,739304,5808184,17586278]⟩,⟨[Yc,Qc,Ya,Qh,Qp,Qb,Qwz,We,Qbu,Qa7,Zg,QbC,QtA,QCi,Qr,Qo8],[90,70803450,12663900,645077034,196779440,38488410,14520460,413850550,54164810,267324668,1499946732,197595445,31592340,WZu,1296618460,652134298]⟩,⟨[Yc,Qc,Ya,Qh,Qp,Qb,Qwz,XA,QnD,Qbu,QA,Zg,QbC,QtA,Qr,WFx],[6,Zal,844260,64158070,10862496,W7Q,1496622,4615554,16604720,46695228,20651598,48459472,8944299,WUJ,1475418,9514644]⟩,⟨[Yc,Qc,Ya,Qh,Qj,Qb,Qm,Qq,Qbu,Zg,QbC,QtA,Qx,QRM,Wbg,VuY],[10,7867050,1407100,1095413904,463377494,4276490,W74,629310594,520903060,1077619280,201817195,3510260,11538885,329004290,19189877,35885384]⟩,⟨[Yc,Qc,Ya,Qv,Qm,QnD,Qbu,Zg,QbC,QtA,Qx,QZR,Wbg,VaI,Qr,WP],[538,423247290,75701980,2861823028,1473938425,466395464,2331627620,4724421392,873109615,188851988,620792013,3454765906,33949835,66297436,5472434874,230075162]⟩,⟨[Yc,Qc,Ya,Qh,Qv,Qb,Qm,QnD,Qbu,Zg,QbC,QtA,Qx,VaI,Qr,Qa3],[6,Zal,844260,60317633,WJb,42739101,WJb,ZFJ,49387362,32495504,5951055,WUJ,6923331,1496622,99559860,40173207]⟩,⟨[Yc,Qc,Ya,Qh,Qa,Qb,Qe,Qbu,QA,Zg,QbC,QtA,Wbg,QY,Qjf,QD],[6,Zal,844260,82259412,20708444,W7Q,9514644,25458764,53861038,72405424,13434165,WUJ,748311,(-115884292),17975654,32875950]⟩,⟨[Yc,Qc,Ya,Qh,Qa,Qb,Qm,QnD,Qa7,Zg,QbC,QtA,Qx,Xe8,Qr,Qan],[30,23601150,4221300,250911794,13663950,12829470,82189875,12471850,94286022,434696168,67170825,10530780,34616655,3741555,572630400,109003572]⟩,⟨[Yc,Qc,Ya,Qh,Qb,Qm,Qq,QnD,Qbu,Zg,QbC,QtA,Qx,Quk,Qbm,ZvF],[6,Zal,844260,39393238,W7Q,WJb,97357090,55840344,157094412,112315344,20917275,WUJ,6923331,17909730,2202770,1496622]⟩,⟨[Yc,Qc,Ya,Qp,Qb,Qm,Qq,QnD,Qbu,Zg,QbC,QtA,Qx,Quk,Qbm,ZvF],[6,Zal,844260,39393238,W7Q,WJb,57963852,55840344,157094412,112315344,20917275,WUJ,6923331,17909730,2202770,1496622]⟩,⟨[Yc,Qc,Ya,Qh,Qb,Qwz,Qt,XA,Qq,QnD,Qbu,QA,Zg,Qpb,Qgn,QCi],[162,127446210,22795020,1906622232,69279138,26136828,351048624,131294122,485497114,702382348,2073349580,430069090,1917342960,56866212,355671801,14271966]⟩,⟨[Yc,Qc,Ya,Qh,Qj,Qv,Qb,Qm,Qbu,QA,Zg,Qpb,Qgn,Qx,QZR,Wbg],[6,Zal,844260,40842524,53758960,2732790,W7Q,WJb,25458764,33152594,72405424,WUJ,13434165,6923331,20708444,748311]⟩,⟨[Yc,Qc,Ya,Qh,Qa,Qb,Qe,Qi,Qt,Qbu,QA,Qa7,Zg,Qpb,Qgn,Xe8],[6,Zal,844260,79249978,2732790,W7Q,9514644,3992342,36868292,(-7483110),19414447,16470937,72405424,WUJ,13434165,748311]⟩,⟨[Yc,Qc,Ya,Qh,Qb,Qm,Qq,QnD,Qbu,Zg,Qpb,Qgn,Qx,Quk,Qbm,ZvF],[6,Zal,844260,39393238,W7Q,WJb,97357090,55840344,157094412,112315344,WUJ,20917275,6923331,17909730,2202770,1496622]⟩,⟨[Yc,Qc,Ya,Qp,Qb,Qm,Qq,QnD,Qbu,Zg,Qpb,Qgn,Qx,Quk,Qbm,ZvF],[6,Zal,844260,39393238,W7Q,WJb,57963852,55840344,157094412,112315344,WUJ,20917275,6923331,17909730,2202770,1496622]⟩]
private theorem YN:FQ.allOk 15 Y4=true:=by decide +kernel
private abbrev Y5:List FQ.C:=[⟨[Yc,Ya,Qh,Qa,Qj,Qk,Qf,Qg,Qm,XA,QgI,Qbu,QJm,Qgf,QgF,QLr],[5,703550,47726603,3822121,8646861,40626441,1118872,W4G,WZu,3846295,20822907,(WHt),(-35365349),(-3933525),W6c,ZrC]⟩,⟨[Yc,Ya,Qh,Qa,Qj,Qk,Qf,Qg,Qm,XA,QgI,Qbu,QJm,Qgf,QgF,QJj],[5,703550,47726603,3822121,8646861,40626441,1118872,W4G,WZu,3846295,20822907,(WHt),(-35365349),(-3933525),W6c,ZrC]⟩,⟨[Yc,Ya,Qh,Qa,Qv,Qb,Qg,Qm,XA,QnD,Qbu,QJm,Qgf,QgF,Qr,Qg1],[6,844260,60317633,40173207,11822421,W7Q,1496622,9514644,4615554,ZFJ,49387362,27775274,(-4720230),WUJ,94944306,5951055]⟩,⟨[Yc,Ya,Qh,Qa,Qk,Qf,Qg,Qe,Qbu,QJm,Qgf,QgF,QY,Qjf,QD,QLr],[5,703550,XBg,Xtl,19803534,ZFJ,W4G,WZu,(WHt),(-35365349),(-3933525),W6c,(-4800566),(WHt),W74,ZrC]⟩,⟨[Yc,Ya,Qh,Qa,Qk,Qf,Qg,Qe,Qbu,QJm,Qgf,QgF,QY,Qjf,QD,QJj],[5,703550,XBg,Xtl,19803534,ZFJ,W4G,WZu,(WHt),(-35365349),(-3933525),W6c,(-4800566),(WHt),W74,ZrC]⟩,⟨[Yc,Ya,Qh,Qa,Qb,Qe,Qwz,Qbu,QA,QJm,Qgf,QgF,QY,Qjf,QD,Qg1],[6,844260,80762790,5742224,W7Q,9514644,1496622,13485788,53861038,43739242,(-4720230),WUJ,(-115884292),11989166,32875950,8944299]⟩,⟨[Yc,Ya,Qh,Qa,Qj,Qk,Qf,Qg,Qm,XA,QgI,Qbu,QA4,Qj9,QgF,QNh],[5,703550,47726603,3822121,8646861,40626441,1118872,W4G,WZu,3846295,20822907,(WHt),(-34054174),1311175,W6c,ZrC]⟩,⟨[Yc,Qa,Qb,Qe,Qwz,Qq,Qbu,QA4,Qj9,QgF,Qww,Zf,QY,Qjf,QD,QPl],[2,46807862,855298,3171548,498874,26940108,22448942,51011576,524470,702052,(-2981433),281420,6246512,21950068,10958650,53861038]⟩,⟨[Yc,Ya,Qh,Qb,Qwz,Qm,Qt,XA,Qq,QnD,Qbu,QA,QA4,Qj9,QgF,QRP],[18,2532780,225061698,7697682,4489866,28543932,1475418,13354856,32095682,49322354,139102072,62938406,135937956,Zal,6318468,26832897]⟩,⟨[Yc,Ya,Qh,Qa,Qk,Qf,Qg,Qm,XA,QrY,QnD,QgI,Qbu,QA,Qg2,QgF],[24,3377040,257186194,123394146,84770835,182469,5986488,38058576,18462216,3026176,24425483,47425971,7388262,47335866,15854744,8424624]⟩]
private theorem YO:FQ.allOk 15 Y5=true:=by decide +kernel
private abbrev Y7:List FQ.C:=[⟨[Yc,Qc,Qh,Qa,Qj,Qv,Qk,Qf,Qg,Qe,XA,QhQ,QU,Zf,Qnu,Qpd,QJD],[30,23601150,411297060,147870168,83596646,93221962,46681080,59510550,7483110,47573220,54793250,188590944,72140124,4221300,37003803,10530780,37003803]⟩,⟨[Yc,Qc,Qh,Qa,Qj,Qv,Qk,Qf,Qg,Qe,XA,QhQ,QU,Qof,Qd,QeR,QJD],[30,23601150,411297060,147870168,83596646,93221962,46681080,59510550,7483110,47573220,54793250,188590944,72140124,37003803,4221300,10530780,37003803]⟩,⟨[Yc,Qc,Qh,Qa,Qj,Qv,Qk,Qf,Qg,Qe,XA,QhQ,QU,Qog,Xg,QlE,QJD],[30,23601150,411297060,147870168,83596646,93221962,46681080,59510550,7483110,47573220,54793250,188590944,72140124,37003803,4221300,10530780,37003803]⟩,⟨[Yc,Qh,Qa,Qj,Qv,Qk,Qf,Qg,Qe,XA,Wm,QrY,QU,.le (.sub Q0 Qkb) QS,QhB,VaU,QJD],[9,121008792,43408920,22381291,27331835,14004324,17853165,2244933,14271966,15644533,2380326,7080345,21165972,1266390,60801237,3159234,10744092]⟩,⟨[Yk,Qa,Qk,Qf,Qg,WFQ,Yj,QEJ,QdF,QgF,Qww,Zf,Qr,QD,Qlu,WFJ,Qki],[5,65774734,6093632,8231877,W4G,Z07,Z07,48205238,1311175,W6c,(-843274),703550,50039042,11538885,XBg,Z07,WZu]⟩,⟨[Yk,Qh,Qa,Qb,Qg,Qe,WFQ,Yj,QEJ,QdF,QgF,Qww,Zf,Qr,QD,WFJ,ZQ1],[2,27419804,35332848,855298,498874,3171548,16462454,16462454,39038600,524470,702052,(-1983685),281420,33186620,10958650,16462454,43883558]⟩,⟨[Yk,Qh,Qa,Qb,Qg,Qe,WPC,Yj,QEJ,QdF,QgF,Qww,Zf,Qr,QD,W1a,WOM],[8,109679216,141331392,3421192,1995496,12686192,21917300,(-21917300),(-19379832),2097880,2808208,14007039,1125680,132746480,43834600,21917300,87767116]⟩]
private theorem YR:FQ.allOk 16 Y7=true:=by decide +kernel
end ProximityPrize.SubmissionBinaryLower
namespace ProximityPrize.SubmissionBinaryLower.ube.ubf
set_option autoImplicit false
set_option maxHeartbeats 70000000
set_option maxRecDepth 7200
theorem uCXe:MixRules62 .skip 32 ⟨18094073,17666424,-16593310,3967370,9743182,-13709952,-4263857,0,786705,50,249437,1585774,-3581316,0,0,140710,351026⟩ 0:=by
 constructor
 ·intro k r e w a H c b v i p T u z L xT yT yW h lev hb0 hz cost mix
  norm_num[ubJ] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have d2:=h.q.hc
  have d3:=h.bi
  have d4:=h.q.hX
  have d5:=h.q.hv.1
  have d6:=h.pay.pole.1
  have d7:=h.q.hi
  have d8:=h.q.he.1
  have d9:=h.q.hr
  have e0:=h.pay.pos
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ez,ezr,erz,kz,kwz,az,ar⟩:=h.noG hz
  change Zero45 _ _ _ _ _ at cost
  rcases cost with ⟨I,K,a4,c0⟩|⟨I,K⟩|⟨I,K⟩|⟨I,K⟩|⟨I,K⟩
  ·exact jnp13 YT 0 d2 d7 d3 e0 d6 un ue ezr erz kwz I a4 c0
  ·rcases h.noGPay with D|⟨D,U⟩|D
   ·rcases h.ucJ with ⟨F,l⟩|⟨F,l⟩|⟨F,l,a1,V⟩|⟨F,l,a1,V⟩|⟨F,l,a1,V⟩|⟨F,l,a1,V⟩|⟨F,l,a1,V⟩;exact jnp14 YL 0 d2 d4 d8 d5 d9 h.q.ha d3 e0 ezr erz I K D l;exact jnp14 YL 1 d2 d4 d8 d5 h.so h.limit e0 ut ez I K D F l;exact jnp14 YL 2 d2 d4 d8 d5 d9 d3 h.limit ut erz I K D F V;exact jnp14 YL 3 d2 d4 d5 d3 h.limit d6 un ez ezr erz I K D V;exact jnp14 YL 4 d2 d4 d5 d9 d3 ut ezr erz I K D F a1 V;exact jnp14 YL 5 d2 d4 d5 d3 h.limit d6 ut ez ezr erz I K D V;exact jnp14 YL 6 d2 d4 d5 d3 h.limit d6 ut ez ezr erz I K D V
   ·exact jnp14 YL 7 d2 d4 d8 d5 d9 h.q.ha d3 e0 h.pay.floor ezr erz I K U
   ·rcases h.ucJ with ⟨F,l⟩|⟨F,l⟩|⟨F,l,a1,V⟩|⟨F,l,a1,V⟩|⟨F,l,a1,V⟩|⟨F,l,a1,V⟩|⟨F,l,a1,V⟩
    ·exact jnp14 YL 8 d2 d4 d8 d5 h.q.ha d3 av ez ezr erz I K D l
    ·exact jnp14 YL 9 d2 d4 d7 d3 h.limit d6 un uv ez ezr I K D l
    ·exact jnp14 YL 10 d2 d4 d8 d7 d5 d9 d3 h.limit ut erz I K F V
    ·exact jnp14 YL 11 d2 d4 d7 d3 h.limit d6 un ue ez ezr erz I K V
    ·exact jnp14 YL 12 d2 d4 d5 h.q.ha d3 re ut ue erz I K F a1 V
    ·obtain N|N:=step53 p 62
     ·rcases h.vCases with S|⟨S,a8,a9,b8,b4,c4⟩
      ·obtain Q|Q:=step53 w 0;exact jnp14 YL 13 d2 d4 d9 d3 re ut I K D F V N S Q;obtain W|W:=step53 e 0;exact jnp14 YL 14 d2 d4 h.q.hv.2 d3 h.limit ut I K F V N S Q W;exact jnp14 YL 15 d2 d4 d5 d3 ut ez erz I K D F V N W
      ·obtain ⟨ve,vr,vw,_⟩:=hz.hv S
       exact jLb fun A=>FQ.f8 YS 0 d8 h.q.hv.2 I D V N S a8 vr
     ·obtain S|S:=step53 a 2;obtain Q|Q:=ubS (ubj a) (by decide) 0;exact jnp15 YN 0 d2 d4 d7 d9 d3 d6 un ue ay ezr erz I K V Q;exact jnp15 YN 1 d2 d4 d3 d6 h.oddLimit un ue ez ezr erz I K V S Q;obtain Q|Q:=step53 e 0;exact jnp14 YL 16 d2 d4 d3 h.limit ut erz I K D F V N S Q;obtain W|W:=step53 p 88;obtain B|B:=step53 w 0;exact jLb fun A=>FQ.f8 YS 1 d5 ez I D S Q W B;exact jnp14 YL 17 d2 d4 d5 d3 ut ez erz I K D F V Q B;exact jnp13 YT 1 d2 d4 d7 d3 re ut ez erz I K F Q W
    ·obtain N|N:=step53 k 8;exact jnp14 YL 18 d2 d4 d5 d3 h.limit d6 un ez ezr erz I K V N;obtain S|S:=step53 p 87;obtain Q|Q:=step53 a 2;exact jnp14 YL 19 d2 d4 d3 d6 re un ezr I K D V N S Q;obtain W|W:=step53 r 1;exact jnp14 YL 20 d2 d4 d3 d6 un ez ezr I K D N S Q W;exact jnp14 YL 21 d2 d4 h.q.he.2 d7 d3 ut erz I K D F V N W;obtain Q|Q:=step53 a 2;exact jnp14 YL 22 d2 d4 d7 d3 d6 un ue ezr I K D V N Q;obtain W|W:=step53 p 88;obtain B|B:=step53 w 0;exact jnp14 YL 23 d2 d4 d3 d6 un ez ezr I K D N Q W B;exact jnp13 YT 2 d2 d4 h.q.he.2 d7 d3 ut erz I K F N S B;exact jnp14 YL 24 d2 d4 h.q.he.2 d7 d3 h.limit ut ezr erz I K F Q W
  ·rcases h.noGPay with D|⟨D,U⟩|D;exact jnp14 YL 25 d2 d4 d8 d5 d3 e0 um ut ez erz az I K D;exact jnp14 YL 26 d2 d4 d8 d5 d9 h.q.ha d3 h.pay.floor ez ezr erz I K U;exact jnp14 YL 27 d2 d4 d8 d5 d3 d6 ut av ez ezr erz I K D
  ·exact jnp14 YL 28 d2 d4 d8 d5 d3 h.pay.floor um rb ez ezr erz az I K
  ·exact jnp13 YT 3 d2 d4 h.q.he.2 d7 d3 e0 ut uk ez kz kwz I K
 ·intro k r e w a H G c b v i p T u z L xT yT yW h lev hb0 hg ie hw hf hp cost mix
  norm_num[ubJ] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have d2:=h.q.he.2
  have d3:=h.q.hi
  have d6:=h.pay.pos
  have d8:=h.pay.pole.1
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ef,gr,her,lf⟩:=h.outside hg hw hf
  obtain ⟨cost,more⟩:=cost
  rcases cost with ⟨I,K⟩|⟨I,K⟩|⟨I,K,a4⟩|⟨I,K,a4⟩|⟨I,K⟩;rcases hf with D|D;exact jnp14 YL 29 h.q.hX d2 d3 h.bi h.so d6 d8 un uv uk cm hg K D;exact jnp15 YN 2 h.q.hX d2 d3 h.q.hv.1 h.q.ha h.b0 h.so d6 d8 av cm hg I K D;rcases h.far1 hg more I with D|D;rcases hf with F|F;exact jnp14 YL 30 d2 d3 h.b0 h.so d6 ut uv cm hg ie I K D F;exact jnp15 YN 3 d2 d3 h.q.hv.1 h.q.ha h.b0 h.so d6 d8 av cm hg I K D F;exact jnp14 YL 31 h.q.hX d2 d3 h.b0 h.so d6 ut uv cm ie gr I K D;exact jnp14 YM 0 h.q.hX d2 d3 h.b0 h.so d6 d8 un uv cm gr her I a4;exact jnp15 YN 4 h.q.hX d2 d3 h.q.hv.2 h.bi h.pay.floor ut uv av cm gr her hw I a4;exact jnp15 YN 5 h.q.hX d2 d3 h.bi h.pay.floor ut uv av cm ie gr her hw I K
 ·intro k r e w a H G c b v i p T u z L xT yT yW h lev hg ie hk hs hv hL hX cost mix
  norm_num[ubJ] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have d2:=h.q.he.2
  have d3:=h.pay.pos
  have d4:=h.q.hi
  have d5:=h.pay.pole.1
  have d6:=h.q.hc
  have d9:=h.q.hv.1
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have rv:2*v≤r:=h.twoV73 hv
  obtain ⟨M,nu,lmu,xmu,nuq,rest,eqn⟩:=cost
  obtain J|J:=h.step hg
  ·specialize eqn J
   simp only[Mode53.spec,ubL,ubM] at eqn
   rcases eqn with ⟨O,j⟩|⟨O,j,o,a3⟩|⟨O,j,o,a3⟩|⟨O,j,o⟩
   ·rcases nu with D|D;exact jnp16 YR 0 d6 d2 d4 d9 h.q.ha h.b0 h.so d3 d5 av hg hs hX O j D;exact jnp15 YN 6 d6 d2 d4 h.b0 h.so d3 d5 un uv hg hs hX O j D
   ·rcases nu with D|D;exact jnp16 YR 1 d6 d2 d4 d9 h.q.ha h.b0 h.so d3 d5 av hg hs O o a3 D;exact jnp15 YN 7 d6 d2 d4 h.b0 h.so d3 d5 un uv hg hs O o a3 D
   ·rcases nu with D|D;exact jnp16 YR 2 d6 d2 d4 d9 h.q.ha h.b0 h.so d3 d5 av hg hs O o a3 D;exact jnp15 YN 8 d6 d2 d4 h.b0 h.so d3 d5 un uv hg hs O o a3 D
   ·rcases h.vCases with D|⟨D,U,s,a0,a5,b5⟩
    ·obtain F|F:=step53 w 0;exact jnp14 YM 1 d6 d4 h.bi d3 d5 un uk ue hk J j o D F;rcases h.uCases with N|⟨N,a6,b1,b6,b2⟩;obtain S|S:=step53 i 0;obtain Q|Q:=step53 k 0;exact jLb fun A=>FQ.f5 Jh 0 d9 h.b0 h.so F S Q;exact jnp14 YM 2 d6 d2 d4 h.bi d3 d5 hk J j o D F N Q;exact jnp14 YM 3 d6 d2 h.b0 h.so d3 d5 re hs J j o D N S;exact jnp14 YM 4 d6 d2 d4 h.bi d3 uk ur hk J j o D N a6
    ·have vr:=hv D
     obtain F|F:=h.byR74 0;exact jLb fun A=>FQ.f2 YV 0 d2 vr F;exact jnp14 YM 5 d6 d2 d4 h.b0 h.so d3 d5 hs J j o D b5 F
  ·have y:=rest (by omega)
   simp only[Mode53.spec,ubL,ubM] at y
   rcases nu with D|D;exact jnp16 YR 3 d2 d4 d9 h.q.ha h.b0 h.so d3 d5 av ue cm hs xmu J y D;exact jnp15 YN 9 d2 d4 h.b0 h.so d3 d5 ut ue cm hs rv xmu J y D
 ·intro k r e w a H G c b v i p T u z L xT yT yW h lev hb0 high cost restY mainY pw85
  norm_num[ubJ] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have d2:=h.q.he.2
  have d3:=h.q.hX
  have d4:=h.q.hi
  have d5:=h.b0
  have d6:=h.q.hc
  have d7:=h.q.hv.1
  have d8:=h.so
  have d9:=h.pay.pos
  have e0:=h.bi
  have e1:=h.pay.pole.1
  have e2:=h.q.hv.2
  have e3:=h.q.ha
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have hg:=high.hi
  have ie:=high.src
  have hw:r+1≤w:=high.hw
  obtain ⟨lm,la,lb⟩:=h.peak high
  obtain ⟨rest,hb2,hb3,one,se⟩:=cost
  rcases h.bucket hg with J|⟨J,a2⟩|⟨J,a2⟩|⟨J,a2⟩
  ·have extra:=mainY J
   simp only[Main,ubq,skipSpec] at extra
   specialize one J
   simp only[Main,Mode53.spec,ubL,ubM] at one
   rcases one with ⟨O,j,o,a3⟩|⟨O,j,o⟩|⟨O,j,o⟩|⟨O,j⟩|⟨O,j,o,a3⟩|⟨O,j,o⟩|⟨O,j,o,_⟩|⟨O,j⟩
   ·exact jLb fun A=>FQ.f8 YS 2 d7 e2 e3 d5 d8 hg hw high.eq O
   ·exact jLb fun A=>FQ.f8 YS 3 d7 e2 e3 d5 d8 hg hw high.eq O
   ·exact jnp15 YN 10 d6 d3 d2 d7 d5 d8 d9 ut av hg la hw high.eq O o
   ·rcases h.uCases with D|⟨D,U,s,a0,a5⟩;exact jnp15 YN 11 d6 d3 d2 d4 d7 e3 d5 d9 e1 hg la high.eq O j D;exact jnp15 YN 12 d6 d3 d2 d4 d7 d5 d8 d9 um hg high.eq O j U s
   ·rcases h.uCases with D|⟨D,U,s,a0,a5⟩;obtain F|F:=h.byR74 12;exact jnp15 YN 13 d6 d2 d7 e3 d5 d8 d9 e1 hg high.eq O o a3 D F;exact jnp14 YM 6 d6 d2 d4 d5 d8 d9 e1 un uv J O o a3 F;exact jnp15 YN 14 d6 d2 d4 d7 d5 d8 d9 um hg high.eq O o a3 U s
   ·rcases h.uCases with D|⟨D,U,s,a0,a5⟩;obtain F|F:=step53 r 22;obtain N|N:=h.byR74 10;exact jLb fun A=>FQ.f9 YW 0 d2 d7 e2 e3 d5 d8 hg high.eq O N;exact jLb fun A=>FQ.f9 YW 1 d7 e3 d5 d8 hg ie high.eq O F N;rcases h.vCases with N|⟨N,a6,b1,b6,b2,b7⟩;exact jnp14 YM 7 d6 d2 d4 d5 d8 d9 e1 J O j o D F N;exact jnp15 YN 15 d6 d2 d4 d5 d8 d9 e1 hg high.eq O j o D N a6;exact jnp15 YN 16 d6 d2 d4 d7 d5 d8 d9 um hg high.eq O j o U s
   ·clear * - O extra
    rcases extra with _|_|_|_|_|_|⟨_,_,_,bad⟩|_ <;> first | contradiction | omega
   ·rcases se J O with ⟨eq7,y7⟩|ge8
    ·simp only at y7
     rcases h.ubv high with ⟨D,U⟩|⟨D,U,s,a0⟩|⟨D,U,s,a0⟩|⟨D,U,s,a0,a5⟩|⟨D,U,s,a0,a5⟩;rcases h.vCases with F|⟨F,l,a1,V,b3,b9⟩;obtain N|N:=h.byT74 6;rcases h.uCases with S|⟨S,a8,a9,b8,b4⟩;exact jnp15 YN 17 d6 d3 d2 e2 e0 lm high.eq high.w2 J O y7 U F N S;obtain Q|Q:=step53 r 22;exact jLb fun A=>FQ.f6 YU 0 d7 e2 hg ie lm a9 Q;exact jnp15 YN 18 d6 d3 d2 e2 e0 h.pay.floor um high.eq high.w5 J O y7 U F Q;exact jnp15 YN 19 d6 d3 d2 e2 e0 h.pay.floor av lm high.eq high.w2 J O y7 F N;exact jLb fun A=>FQ.f1 YY 0 D b3;obtain F|F:=step53 p 213;exact jnp15 YN 20 d6 d3 d2 d7 e0 ut ie high.eq J O y7 D U a0 F;rcases h.vCases with N|⟨N,a6,b1,b6,b2,b7⟩;obtain S|S:=step53 b 0;exact jnp15 YN 21 d6 d3 e3 ut lm high.eq J O y7 D s a0 F N S;exact jnp15 YN 22 d6 d3 d2 e3 e0 ut lm high.eq J O y7 D F N S;exact jnp15 YN 23 d6 d3 d2 d4 e0 e1 high.eq high.w2 J O y7 a0 N a6 b7;rcases h.vCases with F|⟨F,l,a1,V,b3,b9⟩;obtain N|N:=step53 r 21;exact jLb fun A=>FQ.f6 YU 1 d2 e3 hg lm U F N;obtain S|S:=h.byR74 10;exact jLb fun A=>FQ.f2 YV 1 d2 N S;exact jnp15 YN 24 d6 d3 d2 d4 e0 ut lm high.w5 J O y7 D a0 F S;exact jLb fun A=>FQ.f6 YU 2 d2 d4 high.w2 s F l;exact jnp15 YN 25 d6 d3 d2 e0 ut ie lm high.eq J O y7 D U s a0;exact jnp15 YN 26 d6 d3 e2 e0 ut ie lm high.eq J O y7 D U s a0
    ·rcases h.ubv high with ⟨D,U⟩|⟨D,U,s,a0⟩|⟨D,U,s,a0⟩|⟨D,U,s,a0,a5⟩|⟨D,U,s,a0,a5⟩;exact jnp15 YN 27 d6 d3 d2 e0 h.pay.floor uv av ie lm high.eq high.w2 J j ge8 U;exact jnp15 YN 28 d6 d3 d2 d7 e3 e0 ut high.eq high.w2 J j ge8 D s a0;exact jnp15 YN 29 d6 d3 d2 d4 e0 e1 un uv high.eq high.w2 high.w5 J j ge8 a0;exact jnp15 YN 30 d6 d3 d2 e0 ut ie lm high.eq J j ge8 D U s a0;exact jnp15 YN 31 d6 d3 e2 e0 ut ie lm high.eq J j ge8 D U s a0
  ·have y:=rest (by omega)
   simp only[Mode53.spec,ubL,ubM] at y
   rcases h.vCases with D|⟨D,U,s,a0,a5,b5⟩;rcases hb2 J with F|⟨F,l⟩|F;exact jnp15 YO 0 d3 d2 d4 d7 d5 d8 d9 ut av la high.eq J a2 y F;exact jnp15 YO 1 d3 d2 d4 d7 d5 d8 d9 ut av la high.eq J a2 y F;exact jnp15 YO 2 d3 d2 d4 e3 e0 d9 ut av lm high.eq J a2 y D F;rcases hb2 J with F|⟨F,l⟩|F;exact jnp15 YO 3 d3 d2 d4 d5 d8 d9 e1 high.eq J a2 y D U b5 F;exact jnp15 YO 4 d3 d2 d4 d5 d8 d9 e1 high.eq J a2 y D U b5 F;exact jnp15 YO 5 d3 d2 d4 e0 e1 h.pay.floor high.eq high.w2 J a2 y D U b5 F
  ·have y:=rest (by omega)
   simp only[Mode53.spec,ubL,ubM] at y
   rcases hb3 J with D|⟨D,U,s⟩|D;exact jnp15 YO 6 d3 d2 d4 d7 d5 d8 d9 ut av la high.eq J a2 y D;rcases h.vCases with F|⟨F,l,a1,V,b3,b9⟩;rcases h.uCases with N|⟨N,a6,b1,b6,b2⟩;obtain S|S:=h.byR74 31;exact jLb fun A=>FQ.f6 YU 3 d2 d7 e2 e3 lm J S;obtain Q|Q:=ubS (ubj a) (by decide) 0;rcases h.ubv high with ⟨W,a7⟩|⟨W,a7,c1,c2⟩|⟨W,a7,c1,c2⟩|⟨W,a7,c1,c2,c7⟩|⟨W,a7,c1,c2,c7⟩;obtain B|B:=h.byT74 0;exact jLb fun A=>FQ.f2 YV 2 N W B;exact jnp16 YR 4 d4 d5 d8 d9 ay high.eq J a2 y D s F N S Q B;obtain B|B:=step53 r 64;exact jnp14 YM 8 d4 d7 e0 d9 e1 high.w2 J a2 y D s N S B;exact jnp16 YR 5 d2 d4 e0 d9 e1 ay high.eq J a2 y D s F N Q B;obtain B|B:=step53 k 64;exact jLb fun A=>FQ.f10 Ji 0 d7 d5 d8 ay high.eq J D S Q a7 B;exact jnp14 YM 9 d2 d4 e0 d9 e1 J a2 y D s F N S B;exact jLb fun A=>FQ.f8 YS 4 d7 ay ie lm high.eq Q a7;exact jLb fun A=>FQ.f8 YS 4 d7 ay ie lm high.eq Q a7;obtain W|W:=step53 k 64;obtain B|B:=step53 i 0;exact jLb fun A=>FQ.f9 YW 2 d7 d5 d8 ya high.eq J D Q W B;exact jnp14 YM 10 d2 d5 d8 d9 e1 J a2 y D s F N S B;exact jnp16 YR 6 d2 d4 e0 d9 e1 ya high.eq J a2 y D s F N Q W;obtain S|S:=h.byR74 32;exact jLb fun A=>FQ.f6 YU 4 d2 d7 e2 lm J b1 S;exact jnp14 YM 11 d2 d4 d5 d8 d9 um J a2 y D s F a6 S;obtain N|N:=h.byR74 32;exact jLb fun A=>FQ.f7 YX 0 d2 e2 high.eq high.w2 J F l N;exact jnp15 YO 7 d4 e0 e1 h.pay.floor ie high.eq J a2 y D s F l b9 N;exact jnp15 YO 8 d3 d2 e0 h.pay.floor ut uv av ie lm high.eq high.w2 J a2 y D
  ·have y:=rest (by omega)
   simp only[Mode53.spec,ubL,ubM] at y
   exact jnp15 YO 9 d3 d2 d4 d5 d8 d9 ut av cm lm la high.eq high.w2 a2 y
end ProximityPrize.SubmissionBinaryLower.ube.ubf
