import ProximityPrize.SubmissionBinaryLower.FarkasCore
import ProximityPrize.SubmissionBinaryLower.Extra53
import ProximityPrize.SubmissionBinaryLower.AffineZero68
import ProximityPrize.SubmissionBinaryLower.Rates85EdgePrice70
import ProximityPrize.SubmissionBinaryLower.Rates85PayCore85
import ProximityPrize.SubmissionBinaryLower.Rates85TMoveShape69
set_option Elab.async false
set_option linter.all false
private abbrev _c:=ProximityPrize.SubmissionBinaryLower.FQ.C.mk
private def ab:Int:=192256
private def ai:Int:=96128
private def aj:Int:=384512
private def ak:Int:=227008
private def ap:Int:=200384
private def aA:Int:=452608
private def al:Int:=10641
private def am:Int:=34048
private def ao:Int:=10896
private def aq:Int:=68096
private def aI:Int:=130880
private def aJ:Int:=104256
private def aw:Int:=34752
private def aL:Int:=261760
private def aM:Int:=396544
private def aN:Int:=253632
private def aP:Int:=340480
private def aQ:Int:=260352
private def aB:Int:=17376
private def aC:Int:=18963
private def aD:Int:=16026
private def aR:Int:=204288
private def aS:Int:=454016
private def aF:Int:=26064
private def aG:Int:=17735
private def aH:Int:=13130
private def aT:Int:=520704
private def aK:Int:=18160
private def aU:Int:=392640
private def aV:Int:=288384
private def aW:Int:=328448
private def aX:Int:=849152
private def aO:Int:=52128
private def aY:Int:=165632
private def aZ:Int:=100192
private def a_:Int:=576768
private def ba:Int:=676864
open ProximityPrize.SubmissionBinaryLower.uiD
namespace ProximityPrize.SubmissionBinaryLower
section
set_option maxHeartbeats 70000000
set_option maxRecDepth 8000
private def Yr:FQ.R:=.le Qhe ZUQ
private def Yd:FQ.R:=.lt (.add (.add (.add (.add (.add (.add (.add (.add (.mul 96128 WN) (.mul (-261760) QJ)) (.mul 59208 QH)) (.mul 71672 WD)) (.mul (-130880) QF)) (.mul (-36920) WO)) (.mul 3632 QQ)) (.mul 3547 Q8)) (.mul 2626 Q4)) Qn
private def Ye:FQ.R:=.lt (.add (.add (.add (.add (.add (.add (.add (.add (.mul 192256 WN) (.mul (-520704) QJ)) (.mul 116764 QH)) (.mul 143588 WD)) (.mul (-260352) QF)) (.mul (-75492) WO)) (.mul 8688 QQ)) (.mul 6321 Q8)) (.mul 5342 Q4)) Qn
private def Yt:FQ.R:=.le (.sub QS XT) QJX
private def Yu:FQ.R:=.le XT QS
private def Yo:FQ.R:=.le QH (.sub QS VS)
private def Yv:FQ.R:=.eq QS Q1
private def Yb:FQ.R:=.lt (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.mul 96128 WN) (.mul (-261760) QJ)) (.mul 59208 QH)) (.mul 71672 WD)) (.mul (-130880) QF)) (.mul (-36920) WO)) (.mul 3632 QQ)) (.mul 261760 QF)) (.mul (-37822) Q8)) (.mul 3547 Q4)) (.mul 2626 QS)) Qn
private def Ym:FQ.R:=.le Qfu Q4
private def Yw:FQ.R:=.le QH WQE
private def Yx:FQ.R:=.le (.add (.k 91) Q1) QW
private def Yc:FQ.R:=.lt (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.mul 192256 WN) (.mul (-520704) QJ)) (.mul 116764 QH)) (.mul 143588 WD)) (.mul (-260352) QF)) (.mul (-75492) WO)) (.mul 8688 QQ)) (.mul 520704 QF)) (.mul (-73362) Q8)) (.mul 6321 Q4)) (.mul 5342 QS)) Qn
private def Yh:FQ.R:=.le (.add (.sub QS VS) Q1) QH
private def Yi:FQ.R:=.le Xhg XI
private def Yj:FQ.R:=.le XT QP
private def Yp:FQ.R:=.le QP QaG
private def Yg:FQ.R:=.le (.sub QP QaG) Q4
private def Yq:FQ.R:=.le QP QhC
private def Yy:FQ.R:=.le QP (.sub Qfu QaG)
private def Yz:FQ.R:=.le QW (.k 91)
private def YA:FQ.R:=.le (.add QD2 QSp) QS
private def YB:FQ.R:=.le Qcs Qi4
private def YC:FQ.R:=.le QS (.add Q1 Qcs)
private def Yk:FQ.R:=.le (.sub QK QaG) Q4
private def YF:FQ.R:=.le (.mul 4 (.sub (.sub (.add QP XL) Q9) QW)) QT
private def YG:FQ.R:=.le (.add QD2 Qzo) QS
private def YH:FQ.R:=.le (.sub QT QaG) Q4
private abbrev Jw:List FQ.C:=[_c [Zh,Vi] [1,1],_c [Vi,Zh] [1,1]]
private theorem Jp:ucx.ucv 1 Jw=true:=by decide +kernel
private abbrev Jx:List FQ.C:=[_c [Vi,WP,Wkv] [1,2,1],_c [Qjd,Vi,Qgx] [1,1,1]]
private theorem Jt:ucx.ucv 2 Jx=true:=by decide +kernel
private abbrev JG:List FQ.C:=[_c [QLD,Yr,Qc3,Vl5] [1,1,1,-1],_c [QLD,Qc3,Yr,Vl6] [1,1,1,-1],_c [QLD,Qc3,Yr,XFU] [1,1,1,1],_c [Wfv,QNd] [1,1]]
private theorem Jq:ucx.ucv 3 JG=true:=by decide +kernel
private abbrev JH:List FQ.C:=[_c [QqH,WpC,Qd4,VtT,ZdV,Vd,VaW] [12,1,10,10,2,-6,6],_c [QqH,Zu4,VbJ,Qw,VsE,VrL,XGw] [4,3,2,3,3,1,8],_c [Qa,XFZ,XGx,Xo,Vd,ZH] [1,1,1,2,-3,1],_c [Qmn,Vcr,Vb1,QK9,Vd] [-5,1,1,1,1],_c [Zvx,ZH,ZvZ,XE9,Qkr] [1,-5,1,1,1],_c [Qmn,WPt,XGy,Xd7,ZH] [-5,1,1,1,1]]
private theorem Jm:ucx.ucv 6 JH=true:=by decide +kernel
private abbrev JI:List FQ.C:=[_c [Zh,Qk,Va6,QnE,Wz,VcR,Va1,Vaj] [12,4,12,4,28,12,4,-1]]
private theorem Jv:ucx.ucv 7 JI=true:=by decide +kernel
private abbrev JJ:List FQ.C:=[_c [Qa,WpC,XE4,Qo,W0U,Qi,XE3,XfC,QuO] [14,1,2,6,6,2,6,10,12],_c [WE7,WwF,Qw,Q2r,Qo,ZdF,Wz,XEi,WaV] [5,-1,2,6,14,2,1,1,2],_c [Qa,Qk,W0T,Zue,Qo,Qf9,ZuM,Zun,QuO] [14,1,6,1,2,5,2,-1,2],_c [Xfr,Qnf,Q2r,Qo,Wz,Va2,QM,WaV,X97] [20,-4,24,56,4,8,8,8,-1],_c [QqH,QsL,Va5,QaB,VsC,.le Q9 Wk7,VrO,Qj,VtX] [8,4,2,9,6,12,2,12,9],_c [Qa,Qnf,W0A,W1r,W1C,W1M,W0V] [3,2,1,2,1,1,3],_c [Qa,WPt,ZeI,XEo,XEv,XFa,WPI] [3,2,1,2,1,3,1],_c [Qa,Qnf,W0A,W0V,W1r,W1M,W1C] [3,2,1,3,2,1,1]]
private theorem Jk:ucx.ucv 8 JJ=true:=by decide +kernel
private abbrev JK:List FQ.C:=[_c [QqH,WpC,ZdK,WO2,.le (.add (.sub QbQ Qe6) Q9) WbU,QM,Qi,Vsw,Qcu,.le XMT ZUQ] [12,1,6,6,2,2,14,6,10,10],_c [Qq7,VlX,WO1,Qa,.le WkX Q9,Qj,.eq QW (.sub (.add Vc QF) Q3),QLg,.le ZUL Zhg,VuH] [2,1,6,14,6,2,-6,12,6,16],_c [Xe,WpM,Va0,Qcu,Vni,Qo,Vob,Wp6,Qk,Vl2] [2,-2,2,4,2,2,2,4,8,1]]
private theorem Jr:ucx.ucv 9 JK=true:=by decide +kernel
private abbrev JL:List FQ.C:=[_c [Yd,Qp,Q6,WK,Qc,Qf,Qj,Wr,Qlm,Qg,Qe] [1,ak,aI,aw,3632,ai,349760,-59208,ak,3547,2626],_c [Yd,Wr,Qr,Qdc,Qz,Qc,Qb,Qg3,Q6,Qg,Qe] [1,36920,ak,ai,aB,3632,ai,ai,113504,3547,2626],_c [Yd,Wr,Zv,Qr,Qc,Qb,Qdc,QD,Qdx,Qg,Qe] [1,36920,aI,aL,3632,ai,ai,aw,aw,3547,2626],_c [Yd,Z4,Wr,Qu,QC,Qc,Qb,Qj,Wm,Qg,Qe] [1,aI,-59208,ai,aI,3632,ai,61376,aw,3547,2626],_c [Yd,Wr,Qz,QC,Qc,Qb,Qj,Qf,Qaj,Qg,Qe] [3,14632,ap,ab,ao,ab,ab,ai,296512,al,7878],_c [Yd,Qp,Q6,Qc,Qf,Qj,Wr,WK,Qg,Qe,Qlm] [1,ak,aI,3632,ai,349760,-59208,aw,3547,2626,ak],_c [Yd,Wr,Qr,Qz,Qc,Qb,Qg3,Qdc,Q6,Qg,Qe] [1,36920,ak,aB,3632,ai,ai,ai,113504,3547,2626],_c [Yd,Wr,Qu,Z4,Qc,Qb,QC,Qj,Wm,Qg,Qe] [1,-59208,ai,aI,3632,ai,aI,61376,aw,3547,2626],_c [Yd,QC,Qj,Qc,Qb,Qu,Qp,Qw,Qz,Wxp,Xel,Zd] [1,aB,61376,3632,ai,ai,78752,aB,aB,3547,2626,-14802],_c [Yd,QC,Qj,Qc,Qb,Qu,Qp,Qw,Qz,Wxp,Vbv,Qb0] [1,aB,61376,3632,ai,ai,78752,aB,aB,3547,2626,-14802],_c [Yd,QC,Qw,Qc,Qb,Qu,Qp,Qz,Wxp,Vbt,Qj,QeL] [1,aB,aB,3632,ai,ai,78752,aB,3547,2626,61376,14802],_c [Yd,QC,WQ,Qc,Qb,WY,WK,Wxp,W1g,Qt,QdG] [3,aU,aJ,ao,aV,ab,ai,al,7878,8128,30120],_c [Ye,Qp,Q6,WK,Qc,Qf,Qj,Wr,Qlm,Qg,Qe] [1,aA,aQ,aq,8688,ab,700928,-116764,aA,6321,5342],_c [Ye,Wr,Qr,Qdc,Qz,Qc,Qb,Qg3,Q6,Qg,Qe] [1,75492,aA,ab,am,8688,ab,ab,226304,6321,5342],_c [Ye,Wr,Zv,Qr,Qc,Qb,Qdc,QD,Qdx,Qg,Qe] [1,75492,aQ,aT,8688,ab,ab,aq,aq,6321,5342],_c [Ye,Z4,Wr,Qu,QC,Qc,Qb,Qj,Wm,Qg,Qe] [1,aQ,-116764,ab,aQ,8688,ab,124160,aq,6321,5342],_c [Ye,Wr,Qz,QC,Qc,Qb,Qj,Qf,Qaj,Qg,Qe] [3,34220,aM,aj,aF,aj,aj,ab,588800,aC,aD],_c [Ye,Qp,Q6,Qc,Qf,Qj,Wr,WK,Qg,Qe,Qlm] [1,aA,aQ,8688,ab,700928,-116764,aq,6321,5342,aA],_c [Ye,Wr,Qr,Qz,Qc,Qb,Qg3,Qdc,Q6,Qg,Qe] [1,75492,aA,am,8688,ab,ab,ab,226304,6321,5342],_c [Ye,Wr,Qu,Z4,Qc,Qb,QC,Qj,Wm,Qg,Qe] [1,-116764,ab,aQ,8688,ab,aQ,124160,aq,6321,5342],_c [Ye,QC,Qj,Qc,Qb,Qu,Qp,Qw,Qz,Wxp,Xel,Zd] [1,am,124160,8688,ab,ab,158208,am,am,6321,5342,-29191],_c [Ye,QC,Qj,Qc,Qb,Qu,Qp,Qw,Qz,Wxp,Vbv,Qb0] [1,am,124160,8688,ab,ab,158208,am,am,6321,5342,-29191],_c [Ye,QC,Qw,Qc,Qb,Qu,Qp,Qz,Wxp,Vbt,Qj,QeL] [1,am,am,8688,ab,ab,158208,am,6321,5342,124160,29191],_c [Ye,QC,WQ,Qc,Qb,WY,WK,Wxp,W1g,Qt,QdG] [3,781056,aR,aF,a_,aj,ab,aC,aD,12032,59613]]
private theorem Jg:ucx.ucv 11 JL=true:=by decide +kernel
private abbrev JM:List FQ.C:=[_c [Yd,Qf,Qc,Qb,Qj,Qz,Yt,Wr,Qg,Qe,QC,Wff] [3,ai,ao,ab,ab,ap,148256,14632,al,7878,ab,148256],_c [Yd,Qdc,Zv,Wr,Qc,Qb,Qr,Qdx,QZX,Yu,Qg,Qe] [1,ai,aI,36920,3632,ai,aL,aw,aB,aB,3547,2626],_c [Yd,Wr,Yo,QC,QaB,Qp,Qc,Qb,Qa,Qt,Qg,Qe,Yv] [1,-155336,ai,aI,ak,ai,3632,ai,ak,aw,3547,2626,ai],_c [Yb,WK,QNm,Qq,Qa,Qf,Qc,Qb,Qp,Qas,ZdB,Z1,QcT] [1,aw,40160,aI,109248,5408,3632,90720,109248,3547,2626,45152,42498],_c [Yb,Qf,Zd,Qc,Qb,Qq,QNm,Qt,Qas,Qm3,Qj,QcT] [3,ai,3658,ao,ab,aU,ap,aJ,al,7878,ai,287302],_c [Yb,Qcc,Zd,WEX,Qp,Qr,Qfb,Qb,Qf,QD,Qas,Qm3,ZSC] [3,ao,3658,593024,ab,208512,102570,ab,ai,aJ,al,7878,aU],_c [Yb,Qcc,Zd,Qf,Qq,Wqc,Qfb,Qb,Qa,Qo,Qas,Qm3,QD] [3,ao,3658,ai,400768,ap,102570,ab,208512,ab,al,7878,aJ],_c [Yb,Qf,Qq,Qe7,Qv6,Qb,Qo,Qa,Qc,Qe,Wbf,We,QnI] [3,ai,400768,86918,113466,ab,78790,208512,ao,al,7878,aJ,19976],_c [Yb,ZJ,Qq,Qh,Qe7,Qv6,Qb,Qcc,Qa,Qt,Qas,Wbf,QeL] [1,ai,ak,95566,562,34190,ai,3632,ak,aw,3547,2626,22680],_c [Yb,ZJ,Qq,Qh,Qe7,Qv6,Qb,Qcc,Qt,Qa,Qas,Ql1,QGx] [1,ai,ak,95566,562,34190,ai,3632,aw,ak,3547,2626,14802],_c [Yb,ZJ,Qq,Qh,Qe7,Qv6,Qb,Qt,Qcc,Qa,Qas,Qm3,Qbl] [1,ai,ak,95566,562,34190,ai,aw,3632,ak,3547,2626,14802],_c [Yb,Qw,Q6,Xq,Qq,Qfb,Qb,Qf,Qa,Qy,Qcc,Ym,Qyq] [3,140128,8128,aO,400768,60006,ab,ai,156384,14632,ao,al,7878],_c [Yb,Qb,Qw,Q6,Xq,Qq,Qfb,Qa,Qf,Qy,Qcc,Qy8,Qyq] [3,ab,140128,8128,aO,400768,102570,156384,ai,14632,ao,al,7878],_c [Yb,QD,Yw,Qpe,Qfb,Qcc,Qf,Qj,Qk,Qas,QJx,Qq,QeZ] [1,aw,296512,aY,34190,3632,aI,558272,aw,3547,2626,296512,-23490],_c [Yb,Qpe,Qr,Qb,Qfb,Qcc,VmN,QD,Qas,QJx,Qo,QeZ] [1,aw,aL,ai,34190,3632,ai,aw,3547,2626,aY,9230],_c [Yb,Z4,Qr,Qfb,Qb,Qcc,QnE,Qf,QD,Qas,QNb,Qp,Qdw] [3,aU,208512,102570,ab,ao,ap,ai,aJ,al,7878,ab,3658],_c [Yb,Qo,QnE,QD,Qfb,Qb,Qr,Qcc,QZf,Qas,QNb,Qdw] [1,aI,aw,aw,34190,ai,aL,3632,ai,3547,2626,9230],_c [Yb,Yx,Qf,Qt,Qfb,Qcc,Qq,Qo,Qb,Qaj,Qas,QNb,Qdw] [3,ap,ai,208512,102570,ao,ab,ap,ab,aJ,al,7878,3658],_c [Yb,Qp,Qcc,QIk,QpO,ZdA,Qfb,Qb,We,Qe,Ql1,Qr,Qav] [5,480640,aK,846656,ai,1116544,555462,480640,173760,aG,aH,828160,-74010],_c [Yb,QfQ,Qo,Qav,Qcc,Qfb,Qb,Qr,Qxl,QD,Qe,Ql1] [1,aw,aY,9230,3632,34190,ai,aL,ai,aw,3547,2626],_c [Yb,QH4,Qcc,QpO,Qa,Qfb,Qb,Qq,Qr,We,Qe,Ql1,Qav] [5,269888,aK,ai,635904,555462,480640,1116544,ab,173760,aG,aH,-74010],_c [Ye,Qf,Qc,Qb,Qj,Qz,Yt,Wr,Qg,Qe,QC,Wff] [3,ab,aF,aj,aj,aM,294400,34220,aC,aD,aj,294400],_c [Ye,Qdc,Zv,Wr,Qc,Qb,Qr,Qdx,QZX,Yu,Qg,Qe] [1,ab,aQ,75492,8688,ab,aT,aq,am,am,6321,5342]]
private theorem Jh:ucx.ucv 12 JM=true:=by decide +kernel
private abbrev JN:List FQ.C:=[_c [Ye,Wr,Yo,QC,QaB,Qp,Qc,Qb,Qa,Qt,Qg,Qe,Yv] [1,-309020,ab,aQ,aA,ab,8688,ab,aA,aq,6321,5342,ab],_c [Yc,WK,QNm,Qq,Qa,Qf,Qc,Qb,Qp,Qas,ZdB,Z1,QcT] [1,aq,79484,aQ,214800,11388,8688,180868,214800,6321,5342,89996,85606],_c [Yc,Qf,Zd,Qc,Qb,Qq,QNm,Qt,Qas,Qm3,Qj,QcT] [3,ab,8555,aF,aj,781056,aM,aR,aC,aD,ab,573002],_c [Yc,Qcc,Zd,WEX,Qp,Qr,Qfb,Qb,Qf,QD,Qas,Qm3,ZSC] [3,aF,8555,1177600,aj,408576,194022,aj,ab,aR,aC,aD,781056],_c [Yc,Qcc,Zd,Qf,Qq,Wqc,Qfb,Qb,Qa,Qo,Qas,Qm3,QD] [3,aF,8555,ab,793088,aM,194022,aj,408576,aj,aC,aD,aR],_c [Yc,Qf,Qq,Qe7,Qv6,Qb,Qo,Qa,Qc,Qe,Wbf,We,QnI] [3,ab,793088,176458,220086,aj,164426,408576,aF,aC,aD,aR,39523],_c [Yc,ZJ,Qq,Qh,Qe7,Qv6,Qb,Qcc,Qa,Qt,Qas,Wbf,QeL] [1,ab,aA,188834,3422,64674,ab,8688,aA,aq,6321,5342,45217],_c [Yc,ZJ,Qq,Qh,Qe7,Qv6,Qb,Qcc,Qt,Qa,Qas,Ql1,QGx] [1,ab,aA,188834,3422,64674,ab,8688,aq,aA,6321,5342,29191],_c [Yc,ZJ,Qq,Qh,Qe7,Qv6,Qb,Qt,Qcc,Qa,Qas,Qm3,Qbl] [1,ab,aA,188834,3422,64674,ab,aq,8688,aA,6321,5342,29191],_c [Yc,Qb,Qw,Q6,Xq,Qq,Qfb,Qa,Qf,Qy,Qcc,Qy8,Qyq] [3,aj,282368,12032,102144,793088,194022,306432,ab,34220,aF,aC,aD],_c [Yc,QD,Yw,Qpe,Qfb,Qcc,Qf,Qj,Qk,Qas,QJx,Qq,QeZ] [1,aq,588800,aW,64674,8688,aQ,1109504,aq,6321,5342,588800,-46215],_c [Yc,Qpe,Qr,Qb,Qfb,Qcc,VmN,QD,Qas,QJx,Qo,QeZ] [1,aq,aT,ab,64674,8688,ab,aq,6321,5342,aW,18873],_c [Yc,Z4,Qr,Qfb,Qb,Qcc,QnE,Qf,QD,Qas,QNb,Qp,Qdw] [3,781056,408576,194022,aj,aF,aM,ab,aR,aC,aD,aj,8555],_c [Yc,Qo,QnE,QD,Qfb,Qb,Qr,Qcc,QZf,Qas,QNb,Qdw] [1,aQ,aq,aq,64674,ab,aT,8688,ab,6321,5342,18873],_c [Yc,Yx,Qf,Qt,Qfb,Qcc,Qq,Qo,Qb,Qaj,Qas,QNb,Qdw] [3,aM,ab,408576,194022,aF,aj,aM,aj,aR,aC,aD,8555],_c [Yc,Qp,Qcc,QIk,QpO,ZdA,Qfb,Qb,We,Qas,QjR,Qr,Qbl] [5,961280,43440,1686272,ab,2219008,1092394,961280,aP,31605,26710,1642240,145955],_c [Yc,WaM,Qo,WaA,Qcc,Qfb,Qb,Qr,QfQ,QD,Qas,QjR] [1,ab,aW,18873,8688,64674,ab,aT,aq,aq,6321,5342],_c [Yc,QH4,Qcc,QpO,Qa,Qfb,Qb,Qq,Qr,We,Qas,QjR,Qbl] [5,532736,43440,ab,1257728,1092394,961280,2219008,aj,aP,31605,26710,145955]]
private theorem Ji:ucx.ucv 12 JN=true:=by decide +kernel
private abbrev Jy:List FQ.C:=[_c [Yd,Qf,Yh,QC,Wr,Qc,Qb,Qyx,Yi,Yj,Qg,Qe,Qu,Qz] [5,ai,aj,aj,280728,aK,aj,9248,ab,9248,aG,aH,ab,77632],_c [Yd,Yi,QC,Wr,Yj,Qc,Qb,Qu,Qyx,Qf,Qg,Qe,Qz,Yh] [5,ab,aj,280728,9248,aK,aj,ab,9248,ai,aG,aH,77632,aj],_c [Yd,Yi,QC,Wr,Qc,Qb,Qu,Qo,Qyx,Yj,Qg,Qe,Qf,Yh] [3,aI,aL,137384,ao,aL,208512,77632,aO,aO,al,7878,26624,aL],_c [Yd,Yi,QC,Wr,Qc,Qb,Qf,Qo,Qu,Qyx,Yj,Qg,Qe,Yh] [3,aI,aL,137384,ao,aL,26624,77632,208512,aO,aO,al,7878,aL],_c [Yb,V9,QUa,Qq,Qf,Ql,Qc,Qb,Qo,Qj,QdR,Qas,ZdB,QcT] [5,104,ap,aS,ak,142464,aK,aN,ap,111168,57920,aG,aH,211658],_c [Yb,QcT,Zd,Qq,Ww3,Qf,Qc,Qb,Qo,QUa,Qt,Qas,Qm3,Qj] [5,211658,39494,aS,ap,ak,aK,aN,ap,ap,173760,aG,aH,ak],_c [Yb,Qj,Zd,QpE,Ql,QUa,Qq,Qb,Qf,Qo,QdR,Qas,Qm3,Q5T] [5,111168,39494,-18160,142464,ap,aS,aN,ak,ap,57920,aG,aH,-229818],_c [Yb,QH7,Qo,Qf,Ql,QUa,Zd,Qb,Qq,Qj,QdR,Qas,Qm3,QWh] [15,aK,601152,681024,427392,601152,118482,760896,1362048,333504,173760,53205,39390,-671294],_c [Yb,Zd,Qo,Qf,Ql,Qh3,QUa,Qb,Qq,Qj,QdR,Qas,Qm3,XFV] [5,39494,ap,ak,142464,aK,ap,aN,aS,111168,57920,aG,aH,211658],_c [Yb,Qy,Qj,QIf,Qc,Qb,Qq,Qt,Yp,QDM,Yg,Qf,QcT] [3,14632,ai,aZ,ao,ab,aU,aJ,89551,7878,al,ai,287302],_c [Yb,Qf,Ym,Qy,Qc,Qb,Qt,Qq,QDM,Yp,QIf,Qj,QcT] [3,ai,al,14632,ao,ab,aJ,aU,7878,aZ,aZ,ai,329866],_c [Yb,Qf,Qy,We,QIf,Qc,Qb,Qq,Qt,Qbc,Yq,QcT,Qir] [3,ai,14632,ai,aZ,ao,ab,aU,8128,7878,aZ,287302,al],_c [Yb,Qf,Qy,QIf,Qfb,Qb,Qq,Qt,Qbc,Yg,Qcc,Qj,Yy] [3,ai,14632,aZ,60006,ab,aU,aJ,7878,al,ao,ai,89551],_c [Yb,Qf,Qy,Qc,Qb,Qq,Qt,Qbc,Yq,QcT,Ym,QIf,Qj] [3,ai,14632,ao,ab,aU,aJ,7878,aZ,329866,al,aZ,ai],_c [Yb,Qf,Qy,Yy,Qfb,Qb,Qq,Qt,Qcc,QIf,Yg,Qj,Qyq] [3,ai,14632,89551,60006,ab,aU,aJ,ao,aZ,al,ai,7878],_c [Yb,XS,QdR,Qi,QHU,Qf,Qc,Qq,Qj,QcT,QcL,Qe,Vnv,Qb0] [3,ak,aJ,208512,61376,aY,ao,aS,681024,217798,-165632,al,7878,69098],_c [Yb,QcL,QHU,QdR,Qj,Qc,Qp,Qj5,QcT,Wxw,Qi,Qas,QJx,QeZ] [1,-130880,48064,82816,109440,3632,ai,82816,223938,178944,213696,3547,2626,29934],_c [Yb,Qpe,QcL,Qa,Wqv,Qfb,Qb,QeZ,Qq,Qo,Qas,QJx,QD,Qcc] [1,ak,ai,aL,ai,226446,ai,-14802,aL,ai,3547,2626,aw,3632],_c [Yb,WjY,Qq,QD,Qf,QeZ,Qfb,Qb,QcL,Qcc,Qas,QJx,Qa,QM7] [1,63408,aI,aw,32720,1558,30126,63408,-2032,3632,3547,2626,65440,2032],_c [Yb,QcT,Qf,QcL,Ww3,Qt,Qc,Qb,QeZ,Qo,Qq,Qj,Qas,QJx] [5,211658,ak,-200384,ap,173760,aK,aN,39494,ap,aS,ak,aG,aH],_c [Yb,Qb,QcL,Qf,Qo,Qj,Qc,Qq,QcT,QdR,Qi,Qe,Qty,QpB] [5,aN,-200384,ak,ap,aN,aK,aS,211658,ap,427392,aG,aH,39494],_c [Yb,Qj,Qf,QPJ,Ql,QcL,Qc,Qh,QcT,Qq,QdR,Qas,QNb,Qdw] [1,326592,ai,aN,180672,-192256,3632,61376,346690,ab,11584,3547,2626,33262],_c [Yb,Qq,QcL,Qa,Qf,Qye,Qc,QY,Qb,QcT,QD,Qas,QNb,Qdw] [5,654400,-200384,ap,ak,-200384,aK,-253632,aN,211658,173760,aG,aH,39494],_c [Yb,QcL,Qf,Ww3,Qj,Qc,Yz,Qq,QcT,Qb,We,Qas,QNb,Qdw] [1,-100192,65440,aZ,aI,3632,aZ,aI,162562,30688,aw,3547,2626,17918],_c [Yb,Qcc,Qt,QpO,Qfb,Qb,Qq,QM7,QH4,Qa,ZSs,Qe,Ql1,Qav] [5,aK,ab,ai,555462,480640,1116544,9248,269888,635904,9248,aG,aH,-74010],_c [Yb,Qc,Qp,Ql,QcT,QA,Qle,Qb,Qj,QpR,QdR,Qe,Ql1,Qav] [5,aK,689152,150592,88906,480640,69504,480640,1360832,723904,57920,aG,aH,-74010],_c [Yb,QZ1,Qcc,QcL,Qq,QfQ,Qfb,Qb,Qle,Qh,QD,Qe,Ql1,Qav] [3,496896,ao,785280,785280,aJ,626090,aV,aL,26624,aJ,al,7878,-168630],_c [Yb,Qr,Qcc,Qp,ZdA,QIk,Qfb,Qb,QcL,Qle,We,Qe,Ql1,Qav] [3,496896,ao,aV,593024,488768,294826,aV,aV,ai,aJ,al,7878,-44406],_c [Yb,QdR,Qp,QZm,Qle,Qc,Qb,QcT,Qh,Qi,Qe,Ql1,QpR,Qav] [3,536832,248448,aV,82816,ao,aV,217798,493952,1506240,al,7878,681024,-44406],_c [Yb,QcL,QA,QY,Qa,Qfb,Qb,Qq,Qcc,Qt,Qe,Ql1,Qye,Qav] [3,61376,ak,-619648,aY,225322,aV,aU,ao,aJ,al,7878,61376,-44406],_c [Yb,Qa,Qle,Qq,QcL,Qfb,Qb,Qcc,QA,QdR,Qas,QjR,Qt,Qbl] [27,1490688,742400,4276160,2037184,2027898,2595456,98064,558272,190016,95769,70902,368256,399654],_c [Yb,Qkv,Qq,Qle,Qa,QcL,Qfb,Qb,Qcc,QA,QdR,Qas,Qm3,Qt] [27,399654,4276160,742400,1490688,2037184,2027898,2595456,98064,558272,190016,95769,70902,368256]]
private theorem Je:ucx.ucv 13 Jy=true:=by decide +kernel
private abbrev Jz:List FQ.C:=[_c [Yb,Qj,QcL,Qo,QpE,Ql,Q2H,Qb,Qq,Qf,QdR,Qas,Qty,Q5T] [5,111168,-200384,ap,-18160,142464,39494,aN,aS,ak,57920,aG,aH,-229818],_c [Yb,Qf,Qj,QdR,QpE,QcL,Qo,Qb,Q5T,Qq,Qi,Qe,Qty,Q2c] [5,ak,aN,ap,-18160,-200384,ap,aN,-229818,aS,427392,aG,aH,39494],_c [Yb,Qob,Qa,Qle,QpE,QcL,Qq,Qb,Q5T,QA,QdR,Qas,Qty,Qt] [27,399654,1490688,742400,-98064,2037184,4276160,2595456,2027898,558272,190016,95769,70902,368256],_c [Yb,Qj,QH7,Qo,Q2G,Ql,QcL,Qb,Qq,Qf,QdR,Qas,Qty,QWh] [15,333504,aK,601152,118482,427392,-601152,760896,1362048,681024,173760,53205,39390,-671294],_c [Yb,QH7,Qj,QdR,Qo,QcL,QA,Qb,Qq,Ql,Qf,Qe,Qty,QWh] [3,3632,177284,aw,136028,-57040,78988,199572,256612,22288,88812,al,7878,-7878],_c [Yb,Q2A,QWh,Qa,Qle,Qq,QcL,Qb,Qcc,QA,QdR,Qas,Qty,Qt] [27,399654,2027898,1490688,742400,4276160,2037184,2595456,98064,558272,190016,95769,70902,368256],_c [Yb,Qa,QcL,Qo,Ql,Qh3,Qle,Qb,Qq,Qf,QdR,Qas,Qty,XFV] [3,99174,21948,36854,61782,ao,39494,199572,395280,88812,aw,al,7878,614],_c [Ye,Qf,Yh,QC,Wr,Qc,Qb,Qyx,Yi,Yj,Qg,Qe,Qu,Qz] [5,ab,769024,769024,569716,43440,769024,22016,aj,22016,31605,26710,aj,148224],_c [Ye,Yi,QC,Wr,Yj,Qc,Qb,Qu,Qyx,Qf,Qg,Qe,Qz,Yh] [5,aj,769024,569716,22016,43440,769024,aj,22016,ab,31605,26710,148224,769024],_c [Ye,Yi,QC,Wr,Qc,Qb,Qu,Qo,Qyx,Yj,Qg,Qe,Qf,Yh] [1,86784,173568,94180,8688,173568,136192,49408,am,am,6321,5342,18688,173568],_c [Ye,Yi,QC,Wr,Qc,Qb,Qf,Qo,Qu,Qyx,Yj,Qg,Qe,Yh] [1,86784,173568,94180,8688,173568,18688,49408,136192,am,am,6321,5342,173568],_c [Yc,V9,QUa,Qq,Qf,Ql,Qc,Qb,Qo,Qj,QdR,Qas,ZdB,QcT] [15,657,Wzi,Zm6,WTe,aX,130320,W5s,Wzi,ba,aP,94815,80130,1278834],_c [Yc,QcT,Zd,Qq,Ww3,Qf,Qc,Qb,Qo,QUa,Qt,Qas,Qm3,Qj] [5,426278,80349,905216,aM,aA,43440,508672,aM,aM,aP,31605,26710,aA],_c [Yc,Qj,Zd,QpE,Ql,QUa,Qq,Qb,Qf,Qo,QdR,Qas,Qm3,Q5T] [15,ba,241047,-130320,aX,Wzi,Zm6,W5s,WTe,Wzi,aP,94815,80130,-1409154],_c [Yc,QH7,Qo,Qf,Ql,QUa,Zd,Qb,Qq,Qj,QdR,Qas,Qm3,QWh] [15,43440,Wzi,WTe,aX,Wzi,241047,W5s,Zm6,ba,aP,94815,80130,-1365714],_c [Yc,Zd,Qo,Qf,Ql,Qh3,QUa,Qb,Qq,Qj,QdR,Qas,Qm3,XFV] [15,241047,Wzi,WTe,aX,130320,Wzi,W5s,Zm6,ba,aP,94815,80130,1278834]]
private theorem Jj:ucx.ucv 13 Jz=true:=by decide +kernel
private abbrev JA:List FQ.C:=[_c [Yc,Qf,Qy,QIf,Qc,Qb,Qq,Qt,Yp,QDM,Yg,Qj,QcT] [3,ab,34220,198272,aF,aj,781056,aR,179309,aD,aC,ab,573002],_c [Yc,Qf,Qy,QIf,Qc,Qb,Qq,Qt,Qbc,Yq,QcT,Qj,Qir] [3,ab,34220,198272,aF,aj,781056,aR,aD,198272,573002,ab,aC],_c [Yc,Qf,Qy,.le QP QkV,Qc,Qb,Qq,Qt,QcT,QIf,Yg,Qj,Qyq] [3,ab,34220,179309,aF,aj,781056,aR,573002,198272,aC,ab,aD],_c [Yc,Qf,Qy,Wm,QIf,Qq,Qb,Qo,Qcc,YA,Qw,Yg,Qa,Wkh] [3,ab,34220,aR,67041,793088,aj,ab,aF,aD,58174,aC,70206,74142],_c [Yc,XS,QdR,Qi,QHU,Qf,Qc,Qq,Qj,QcT,QcL,Qe,Vnv,Qb0] [3,aA,aR,408576,124160,aW,aF,905216,WTe,436810,-328448,aC,aD,138731],_c [Yc,QcL,QHU,QdR,Qj,Qc,Qp,Qj5,QcT,Wxw,Qi,Qas,QJx,QeZ] [1,-260352,ai,164224,220288,8688,ab,164224,447342,356480,424576,6321,5342,59929],_c [Yc,Qpe,QcL,Qa,Wqv,Qfb,Qb,QeZ,Qq,Qo,Qas,QJx,QD,Qcc] [1,aA,ab,aT,ab,449186,ab,-29191,aT,ab,6321,5342,aq,8688],_c [Yc,WjY,Qq,QD,Qf,QeZ,Qfb,Qb,QcL,Qcc,Qas,QJx,Qa,QM7] [1,127168,aQ,aq,65088,3353,58658,127168,-3008,8688,6321,5342,130176,3008],_c [Yc,QcT,Qf,QcL,Ww3,Qt,Qc,Qb,QeZ,Qo,Qq,Qj,Qas,QJx] [5,426278,aA,-396544,aM,aP,43440,508672,80349,aM,905216,aA,31605,26710],_c [Yc,Qb,QcL,Qf,Qo,Qj,Qc,Qq,QcT,QdR,Qi,Qe,Qty,QpB] [5,508672,-396544,aA,aM,508672,43440,905216,426278,aM,aX,31605,26710,80349],_c [Yc,Qj,Qf,QPJ,Ql,QcL,Qc,Qh,QcT,Qq,QdR,Qas,QNb,Qdw] [3,1966592,a_,W5s,1085440,-1153536,aF,372480,2086986,1153536,aq,aC,aD,200811],_c [Yc,Qq,QcL,Qa,Qf,Qye,Qc,QY,Qb,QcT,QD,Qas,QNb,Qdw] [5,1301760,-396544,aM,aA,-396544,43440,-508672,508672,426278,aP,31605,26710,80349],_c [Yc,QcL,Qf,Ww3,Qj,Qc,Yz,Qq,QcT,Qb,We,Qas,QNb,Qdw] [1,-198272,130176,198272,aQ,8688,198272,aQ,323182,62080,aq,6321,5342,35897],_c [Yc,Qcc,Qt,QpO,Qfb,Qb,Qq,QM7,QH4,Qa,ZSs,Qas,QjR,Qbl] [5,43440,aj,ab,1092394,961280,2219008,22016,532736,1257728,22016,31605,26710,145955],_c [Yc,Qc,Qp,Ql,QcT,QA,QpR,Qb,Qle,Qj,QdR,Qas,QjR,Qbl] [15,130320,4109568,885248,533874,2883840,4313856,2883840,408576,8174848,aP,94815,80130,437865],_c [Yc,WkJ,Qcc,QcL,Qq,QfQ,Qfb,Qb,Qle,Qh,QD,Qas,QjR,Qbl] [1,aW,8688,aT,aT,aq,411810,ab,173568,18688,aq,6321,5342,111303],_c [Yc,Qr,Qcc,Qp,ZdA,QIk,Qfb,Qb,QcL,Qle,We,Qas,QjR,Qbl] [3,985344,aF,a_,1177600,973312,578534,a_,a_,ab,aR,aC,aD,87573],_c [Yc,Qle,Qp,QZm,QdR,Qc,Qb,QcT,Qh,Qi,Qas,QjR,QpR,Qbl] [3,164224,492672,a_,1069440,aF,a_,436810,989312,3004032,aC,aD,WTe,87573],_c [Yc,Qq,QA,Qcc,QY,Qfb,Qb,Qa,QcL,Qt,Qas,QjR,Qye,Qbl] [3,781056,aA,aF,-1233664,442342,a_,aW,124160,aR,aC,aD,124160,87573],_c [Yc,Qkv,Qq,Qle,Qa,QcL,Qfb,Qb,Qcc,QA,QdR,Qas,Qm3,Qt] [27,788157,8511488,1481984,2956032,4081408,3981078,5190912,234576,1109504,364544,170667,144234,744960],_c [Yc,Qj,QcL,Qo,QpE,Ql,Q2H,Qb,Qq,Qf,QdR,Qas,Qty,Q5T] [15,ba,-1189632,Wzi,-130320,aX,241047,W5s,Zm6,WTe,aP,94815,80130,-1409154],_c [Yc,Qf,Qj,QdR,QpE,QcL,Qo,Qb,Q5T,Qq,Qi,Qe,Qty,Q2c] [5,aA,508672,aM,-43440,-396544,aM,508672,-469718,905216,aX,31605,26710,80349],_c [Yc,Qob,Qa,Qle,QpE,QcL,Qq,Qb,Q5T,QA,QdR,Qas,Qty,Qt] [27,788157,2956032,1481984,-234576,4081408,8511488,5190912,3981078,1109504,364544,170667,144234,744960],_c [Yc,Qj,QH7,Qo,Q2G,Ql,QcL,Qb,Qq,Qf,QdR,Qas,Qty,QWh] [15,ba,43440,Wzi,241047,aX,-1189632,W5s,Zm6,WTe,aP,94815,80130,-1365714],_c [Yc,QH7,Qj,QdR,Qo,QcL,QA,Qb,Qq,Ql,Qf,Qe,Qty,QWh] [3,8688,360350,aq,270066,-109368,160698,401622,510990,41272,175146,aC,aD,-16026],_c [Yc,Q2A,QWh,Qa,Qle,Qq,QcL,Qb,Qcc,QA,QdR,Qas,Qty,Qt] [27,788157,3981078,2956032,1481984,8511488,4081408,5190912,234576,1109504,364544,170667,144234,744960],_c [Yc,QdR,QcL,Qo,Qa,Qh3,Qle,Qb,Qq,Qf,Qi,Qas,Qty,Qcc] [1,63239,17110,63198,26824,8238,26783,133874,223937,58382,121621,6321,5342,450]]
private theorem Jf:ucx.ucv 13 JA=true:=by decide +kernel
private abbrev JB:List FQ.C:=[_c [Yd,Yo,Wr,YB,Qr,Qc,Qb,YC,QC,Qst,Qv1,Qg,Qe,Qu,Qdx] [1,30688,-89896,30688,65440,3632,ai,30688,65440,aB,aB,3547,2626,65440,ai],_c [Yb,Qf,Qy,QIf,Qc,Qb,Qq,Qt,QLE,QDM,Yg,Qpj,Qj,QcT] [3,ai,14632,al,ao,ab,aU,aJ,89551,7878,al,89551,ai,287302],_c [Yb,Ym,Qo,Qf,Ql,QWA,Qc,Qb,Qj,QdR,Qq,QDM,QLE,Qy,QcT] [5,aG,ap,ak,142464,50096,aK,aN,111168,57920,aS,aH,50096,157976,282598],_c [Yb,Qy,Qo,Qf,Ql,Qc,Qb,Qq,Qj,QdR,Qbc,QR5,QcT,QWA,Qir] [5,157976,ap,ak,142464,aK,aN,aS,111168,57920,aH,50096,211658,50096,aG],_c [Yb,Qo,Ym,Ql,QWA,Qc,Qb,Qj,QdR,Qbc,Qq,QcT,QR5,Qy,Qf] [5,ap,aG,142464,50096,aK,aN,111168,57920,aH,aS,282598,50096,157976,ak],_c [Yb,Qy,Qo,Qf,Ql,Qw,Qfb,Qb,Qq,Qa,QdR,Qcc,QWA,Yk,Qyq] [1,14336,27792,36772,2604,43148,5814,59356,103088,29544,11584,3632,3547,3547,2626],_c [Yb,Qf,Qy,Wm,QIf,Qq,Qb,Qo,Qcc,Qw,VaT,Yg,Qpj,Qa,Wkh] [3,ai,14632,aJ,al,400768,ab,ai,ao,27578,7878,al,23634,35706,34530],_c [Yb,QcL,Qr,Qo,Qfb,Qb,QZm,Qcc,Qst,Qv1,Qe,Ql1,QfQ,Qav] [1,48064,aL,aY,130318,ai,48064,3632,aB,aB,3547,2626,82816,-14802],_c [Yb,Qcc,Ql,Qle,Qfb,Qb,Qh,Zt,Qr,Qst,Qv1,Qe,Ql1,QcL,Qav] [3,ao,aO,113504,225322,aV,4624,170256,955536,aO,aO,al,7878,aV,-44406],_c [Yb,Qo,QcT,QDT,Qr,Qc,Qb,QcL,Qxl,Qst,Qv1,Qe,Ql1,Qav] [1,aY,31682,aw,aL,3632,ai,-34752,aY,aB,aB,3547,2626,26606],_c [Yb,Qxl,QcL,Qq,QDT,Qav,Qc,Qb,Qr,Qst,Qv1,Qe,Ql1,Qa,QcT] [1,aY,-34752,aY,aw,26606,3632,ai,ai,aB,aB,3547,2626,aY,31682]]
private theorem Jl:ucx.ucv 14 JB=true:=by decide +kernel
private abbrev JC:List FQ.C:=[_c [Ye,Yo,Wr,YB,Qr,Qc,Qb,YC,QC,Qst,Qv1,Qg,Qe,Qu,Qdx] [1,62080,-178844,62080,130176,8688,ab,62080,130176,am,am,6321,5342,130176,ab],_c [Yc,Qy,Qo,Qf,Ql,QWA,Qc,Qb,Qq,Qj,QdR,QLE,QDM,Yk,QcT] [15,964188,Wzi,WTe,aX,297408,130320,W5s,Zm6,ba,aP,202593,80130,94815,1278834],_c [Yc,Qy,Qo,Qf,Ql,QWA,Qc,Qb,Qq,Qj,QdR,Qbc,QR5,QcT,Qir] [15,964188,Wzi,WTe,aX,297408,130320,W5s,Zm6,ba,aP,80130,297408,1278834,94815],_c [Yc,Qy,Qo,Qf,Ql,QWL,Qc,Qb,Qq,Qj,QdR,QcT,QWA,Yk,Qyq] [15,964188,Wzi,WTe,aX,202593,130320,W5s,Zm6,ba,aP,1278834,297408,94815,80130],_c [Yc,Qy,Qo,Qf,Ql,QWA,Qj,Qb,Qq,Qcc,QdR,VaT,Qe,Yk,Wkh] [15,964188,Wzi,WTe,aX,297408,ba,W5s,Zm6,130320,aP,80130,37797,57018,1409154]]
private theorem Js:ucx.ucv 14 JC=true:=by decide +kernel
private abbrev JD:List FQ.C:=[_c [Yc,QZm,Qr,Qcc,Qo,Qfb,Qb,QcL,Qst,Qv1,Qas,QjR,QfQ,Qbl] [1,ai,aT,8688,aW,256930,ab,ai,am,am,6321,5342,164224,29191],_c [Yc,Qcc,Ql,Qle,Qfb,Qb,Qh,Zt,Qr,Qst,Qv1,Qas,QjR,QcL,Qbl] [3,aF,102144,226304,442342,a_,11008,339456,1901568,102144,102144,aC,aD,a_,87573],_c [Yc,Qo,QcT,QDT,Qc,Qb,QcL,WaM,Qst,Qv1,Qas,QjR,Qr,WaA] [1,aW,62830,aq,8688,ab,-68096,aW,am,am,6321,5342,aT,52921],_c [Yc,QcL,Qq,QDT,WaM,Qc,Qb,WaA,Qr,Qst,Qv1,Qas,QjR,Qa,QcT] [1,-68096,aW,aq,aW,8688,ab,52921,ab,am,am,6321,5342,aW,62830]]
private theorem Ju:ucx.ucv 14 JD=true:=by decide +kernel
private abbrev JE:List FQ.C:=[_c [Yb,Qy,Qo,Qf,Ql,QWA,Qc,Qb,Qq,Qj,QdR,QfT,QDM,Yk,YF,QcT] [5,157976,ap,ak,142464,aG,aK,aN,aS,111168,57920,32361,aH,aG,32361,211658],_c [Yb,Qf,Qy,QIf,Qv,QtH,Qc,Qb,Qj,Qq,Qo,QDM,QfT,Yg,XA,QcT] [10,439828,287576,35470,242364,89551,36320,521452,208148,950596,358204,26260,89551,35470,115840,480068],_c [Yb,Qy,Qo,Qf,Ql,QWA,Qj,Qb,Qq,Qcc,QdR,Qe,YG,Yk,YF,Wkh] [5,157976,ap,ak,142464,10706,111168,aN,aS,aK,57920,7029,aH,10706,39390,229818],_c [Yb,Qcc,Qy,QIf,Qv,QtH,Qf,Qb,Qa,Qq,Qo,YA,Qw,YH,XA,Wkh] [1,3632,14336,7878,2604,3547,36772,59356,13788,103088,27792,2626,27392,3547,11584,25698],_c [Yb,Qcc,Qy,QIf,Qv,QtH,Qf,Qb,Qj,Qq,Qo,YH,YG,Yg,XA,Wkh] [7,25424,209920,14058,182580,65917,312188,360708,150012,652492,263668,10771,18382,14058,81088,344238],_c [Yb,Qh,Qcc,Wqr,Qle,QZ1,Qfb,Qb,Wfm,QcL,QiK,Qpf,Qe,Ql1,Qq,Qav] [3,aI,ao,aO,aL,444768,521834,aV,aO,733152,aO,aO,al,7878,785280,-155598],_c [Yb,Qh,QZ1,Qle,QcL,Qfb,Qb,Qcc,Wqr,Wfm,QiK,Qpf,Qe,Ql1,Qq,Qav] [3,aI,444768,aL,733152,521834,aV,ao,aO,aO,aO,aO,al,7878,785280,-155598],_c [Yc,Qh,Wqr,QcL,Qle,Qfb,Qb,WkJ,Qcc,Wfm,QiK,Qpf,Qas,QjR,Qq,Qbl] [1,86784,am,486656,173568,343714,ab,294400,8688,am,am,am,6321,5342,aT,102791],_c [Yc,Qh,Qcc,WkJ,Qle,Qfb,Qb,QcL,Wqr,Wfm,QiK,Qpf,Qas,QjR,Qq,Qbl] [1,86784,8688,294400,173568,343714,ab,486656,am,am,am,am,6321,5342,aT,102791]]
private theorem Jo:ucx.ucv 15 JE=true:=by decide +kernel
end
end ProximityPrize.SubmissionBinaryLower
namespace ProximityPrize.SubmissionBinaryLower.ube.ubf
set_option autoImplicit false
set_option maxHeartbeats 70000000
set_option maxRecDepth 7200
theorem Kby:MixRules62 .psi 128 ⟨96128,0,-261760,59208,71672,-130880,-36920,0,3632,261760,0,0,-37822,0,3547,0,2626⟩ 0:=by
 constructor
 ·intro k r e w a H c b v i p T u z L xT yT yW h lev hb0 hz cost mix
  norm_num[ubJ] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have c7:=h.q.hc
  have c8:=h.bi
  have d0:=h.q.hv.1
  have d1:=h.q.hv.2
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ez,ezr,erz,kz,kwz,az,ar⟩:=h.noG hz
  simp only[Zero,ubq,psiSpec] at mix
  change Zero45 _ _ _ _ _ at cost
  rcases cost with ⟨K,O,a6,l⟩|⟨K,O⟩|⟨K,O⟩|⟨K,O⟩|⟨K,O⟩
  ·rcases h.ucJ with ⟨D,V⟩|⟨D,V⟩|⟨D,V,o,a2⟩|⟨D,V,o,a2⟩|⟨D,V,o,a2⟩|⟨D,V,o,a2⟩|⟨D,V,o,a2⟩
   ·obtain F|F:=h.byT74 0
    ·exact x5E Jh 0 h.so c7 c8 d0 ezr F K O l ez D
    ·obtain I|I:=step53 k (-1)
     ·exact x6l Jg 0 d1 re uk c7 h.so d0 K I O l
     ·rcases h.vCases with Q|⟨Q,b4,b5,b6,b7,c4⟩
      ·obtain S|S:=step53 r 0;exact x6l Jg 1 K Q I ezr c7 c8 S re O l;rcases h.uCases with B|⟨B,b8,a7,b9,a9⟩;obtain s|s:=step53 e 0;exact x6l Jg 2 K s Q c7 c8 I B S O l;exact x6l Jg 3 s K erz ez c7 c8 d0 ue O l;exact x6l Jg 4 K ezr ez c7 c8 d0 h.so B O l
      ·obtain ⟨ve,vr,vw,_⟩:=hz.hv Q
       exact x5V Jp 0 b7 D
   ·obtain F|F:=step53 k (-1)
    ·exact x6l Jg 5 d1 re c7 h.so d0 K uk O l F
    ·rcases h.vCases with I|⟨I,j,a4,a8,b1,c0⟩
     ·obtain Q|Q:=step53 r 0;exact x6l Jg 6 K I ezr c7 c8 Q F re O l;obtain S|S:=ubS (ubj a) (by decide) 0;exact x5y Jl 0 V K S I c7 c8 ay ez D ut O l erz Q;obtain B|B:=step53 e 0;exact x5E Jh 1 F B K c7 c8 I Q D ut O l;exact x6l Jg 7 K erz B c7 c8 ez d0 ue O l
     ·obtain ⟨ve,vr,vw,_⟩:=hz.hv I
      exact x5E Jh 2 K V ez vr d1 c7 c8 h.q.hi uv O l j
   ·exact x5x Je 0 h.so V ez K c7 c8 D o ut O l erz ezr
   ·exact x5x Je 1 o ez K ut c7 c8 erz D h.so O l ezr V
   ·exact x5x Je 1 o ez K ut c7 c8 erz D h.so O l ezr V
   ·exact x5x Je 2 o ez K c7 c8 erz h.q.he.1 D ut O l h.so V
   ·exact x5x Je 3 o ez K c7 c8 h.so h.q.he.1 erz D ut O l V
  ·exact x6l Jg 8 ez d0 c7 c8 erz d1 h.q.hr ezr h.q.hL O K
  ·exact x6l Jg 9 ez d0 c7 c8 erz d1 h.q.hr ezr h.q.hL O K
  ·exact x6l Jg 10 ez h.q.hr c7 c8 erz d1 ezr h.q.hL O d0 K
  ·exact x6l Jg 11 ez kwz c7 c8 kz uk h.q.hL O uv K
 ·intro k r e w a H G c b v i p T u z L xT yT yW h lev hb0 hg ie hw hf hp cost mix
  norm_num[ubJ] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have c7:=h.bi
  have c8:=h.so
  have c9:=h.q.hL
  have d0:=h.q.hv.1
  have d1:=h.q.he.2
  have d2:=h.q.he.1
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ef,gr,bl,lf⟩:=h.outside hg hw hf
  simp only[ubq,psiSpec] at mix
  obtain ⟨cost,more⟩:=cost
  rcases cost with ⟨K,O⟩|⟨K,O⟩|⟨K,O,a6⟩|⟨K,O,a6⟩|⟨K,O⟩;rcases hf with D|D;exact x5E Jh 3 uk D ie h.q.hi c8 h.q.hc c7 h.q.hv.2 c9 O h.q.hK hg;exact x5x Je 4 K D ie c8 h.q.ha h.q.hc c7 d2 d0 av c9 O hg;rcases hf with D|D;exact x5E Jh 4 c8 K h.q.hc c7 ie D uv c9 O d0 hg;obtain F|F:=h.byR74 70;obtain I|I:=step53 r 140;exact x5I Jk 0 d0 K c8 h.q.ha h.q.hv.2 h.b0 D I hg;rcases h.vCases with Q|⟨Q,b4,b5,b6,b7,c4⟩;rcases h.bucket hg with S|⟨S,c2⟩|⟨S,c2⟩|⟨S,c2⟩;rcases h.uCases with B|⟨B,b8,a7,b9,a9⟩;exact x5E Jh 5 cm K I h.q.hv.2 Q S c7 c8 B c9 O F;exact x5O Jr 0 hg K h.q.hv.2 a7 c8 h.b0 d0 D d1 F;exact x5G Jq 0 gr F d1 S;exact x5G Jq 1 gr d1 F S;exact x5G Jq 2 gr d1 F S;exact x5J Jm 0 hg K d1 F b6 b4 D;rcases h.bucket hg with I|⟨I,j⟩|⟨I,j⟩|⟨I,j⟩;rcases h.uCases with Q|⟨Q,b4,b5,b6,b7⟩;exact x5E Jh 6 cm K c8 ie F I c7 h.q.hi d2 c9 O Q;exact x5x Je 5 hg K ie b5 c8 h.q.hc c7 d2 D uv c9 O d0;exact x5x Je 6 d0 K j h.q.ha D ie c7 c8 d2 av c9 O I;exact x5x Je 7 j d2 c8 h.q.ha D K c7 ie d0 av c9 O I;exact x5x Je 8 K d2 c8 h.q.ha j D c7 ie d0 av c9 O I;rcases id hp with D|⟨D,V⟩|D;exact x5G Jq 3 D K;exact x5E Jh 7 c8 ie bl gr c7 d2 h.q.hi h.q.hc V a6 um K;exact x5E Jh 8 hw ie d1 bl gr c7 cm h.q.hi uv c9 a6 D;exact x5E Jh 9 hw ie d1 bl gr c7 cm uv h.q.hi c9 a6 K;exact x5E Jh 10 hw ie d1 bl gr c7 uv cm h.q.hi c9 O K
 ·intro k r e w a H G c b v i p T u z L xT yT yW h lev hg ie hk hs hv hL hX cost mix
  norm_num[ubJ] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have c7:=h.so
  have c8:=h.bi
  have c9:=h.q.hv.1
  have d0:=h.q.he.1
  have d1:=h.q.hc
  have d2:=h.q.ha
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have rv:2*v<=r:=h.twoV73 hv
  obtain ⟨R,bj,be,xmu2,bf,bo,bm⟩:=mix
  obtain ⟨M,nu,lmu,xmu,nuq,rest,eqn⟩:=cost
  obtain N|N:=h.step hg
  ·specialize bm N
   simp only[ubq,psiSpec] at bm
   specialize eqn N
   simp only[Mode53.spec,ubL,ubM] at eqn
   rcases eqn with ⟨J,U⟩|⟨J,U,W,a0⟩|⟨J,U,W,a0⟩|⟨J,U,W⟩;obtain D|D:=bj;rcases nu with F|F;exact x5z Jo 0 hk d0 c7 d2 D d1 c8 ie c9 av J U be F hg;exact x5x Je 9 hk c9 F d1 c8 ie uv J U lmu c7 hg;rcases uca bf with F|⟨F,a1⟩;rcases nu with I|I;exact x5z Jo 1 c7 hk D d2 I d1 c8 c9 ie d0 U J be av hg;exact x5y Jl 1 c7 hk D d1 c8 ie uv J U be I c9 hg;rcases nu with I|I;exact x5y Jl 2 F d0 c7 d2 I d1 c8 c9 av ie U J hk hg;exact x5x Je 10 c7 F hk d1 c8 uv ie U J I c9 hg;obtain D|D:=bj;rcases nu with F|F;exact x5y Jl 3 hk d0 c7 d2 d1 c8 ie c9 av a0 J hg F U;exact x5x Je 11 c7 hk um F d1 c8 ie uv a0 J hg U;rcases uca bf with F|⟨F,a1⟩;exact x5x Je 12 c7 hk D N c8 ie uv a0 be cm c9 F;rcases nu with I|I;exact x5y Jl 4 d0 F d2 I d1 c8 c9 av a0 ie hg J hk c7;exact x5x Je 13 c7 hk d1 c8 ie uv a0 J hg F I c9;obtain D|D:=bj;exact x5y Jl 5 hk d0 c7 d2 h.q.hr N c8 ie h.q.hi av cm D be a0;rcases uca bf with F|⟨F,a1⟩;exact x5x Je 14 c7 hk F N c8 ie uv cm D be c9 a0;exact x5E Jh 11 h.q.hr re ur ie N c8 c7 h.q.hi hk cm F a0;exact x5E Jh 12 c8 h.q.hr re ur ie N h.q.hi c7 hk cm J W
  ·have y2:=bo (by omega)
   simp only[ubq,psiSpec] at y2
   have y:=rest (by omega)
   simp only[Mode53.spec,ubL,ubM] at y
   obtain D|D:=bj;rcases nu with F|F;exact x5z Jo 2 hk d0 c7 d2 D c9 c8 ie cm av hL y be F N;exact x5z Jo 3 cm hk F d2 D c7 c8 h.q.hi ie d0 y h.q.hr be av N;rcases nu with F|F;exact x5z Jo 4 cm hk D d2 F c7 c8 c9 ie d0 lmu y be av N;exact x5y Jl 6 c7 hk ue D ie c8 d0 cm h.q.hr y be F h.q.hi N
 ·intro k r e w a H G c b v i p T u z L xT yT yW h lev hb0 high cost restY mainY pw85
  norm_num[ubJ] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have c7:=h.bi
  have c8:=h.q.hv.1
  have c9:=h.so
  have d0:=h.q.hL
  have d1:=h.q.he.1
  have d2:=h.q.hi
  have d3:=h.q.hv.2
  have d4:=h.q.hc
  have d5:=h.q.ha
  have d6:=h.q.he.2
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have hg:=high.hi
  have ie:=high.src
  have hw:r+1<=w:=high.hw
  obtain ⟨lm,la,lb⟩:=h.peak high
  obtain ⟨rest,bt,bq,one,se⟩:=cost
  rcases h.bucket hg with N|⟨N,a3⟩|⟨N,a3⟩|⟨N,a3⟩
  ·have extra:=mainY N
   simp only[Main,ubq,psiSpec] at extra
   specialize one N
   simp only[Main,Mode53.spec,ubL,ubM] at one
   rcases one with ⟨J,U,W,a0⟩|⟨J,U,W⟩|⟨J,U,W⟩|⟨J,U⟩|⟨J,U,W,a0⟩|⟨J,U,W⟩|⟨J,U,W,_⟩|⟨J,U⟩
   ·exact x5I Jk 1 hw high.eq h.b0 d3 c8 c9 d5 J hg
   ·exact x5I Jk 2 c8 d5 d3 J h.b0 hw c9 high.eq hg
   ·exact x5x Je 15 hw av un la c9 d4 ie c8 hg high.eq U W J
   ·obtain D|D:=h.byR74 57;obtain F|F:=step53 k 69;exact x5I Jk 3 F high.eq d3 c8 d5 c9 h.b0 hg J;exact x5x Je 16 high.eq la av c8 d4 d3 F hg D un d0 U J;rcases h.uCases with F|⟨F,a1,a5,b2,b3⟩;rcases h.ueM high with ⟨I,j⟩|I|⟨I,j,a4,a8⟩|⟨I,j,a4,a8⟩;obtain Q|Q:=h.byT74 0;exact x5N Jt 0 I F Q;obtain S|S:=step53 k 70;exact x5E Jh 13 F S D N cm c9 c8 h.b0 d0 U ie J;rcases h.vCases with B|⟨B,b8,a7,b9,a9,c6⟩;exact x5E Jh 14 D B c7 N cm S F d0 U d1 J;exact x5V Jp 0 a9 I;exact x5x Je 17 D high.eq d2 I N c7 J ie d1 d0 U F cm;obtain Q|Q:=ubS (ubj a) (by decide) 0;exact x5N Jt 1 ay j Q;obtain S|S:=step53 r 116;exact x5O Jr 1 c9 J j c8 ie h.b0 high.eq hg D S;exact x5x Je 18 S ie F c9 J N c7 high.eq cm d0 U d2 j;exact x5O Jr 2 d3 high.eq c9 d6 hw h.b0 a4 hg c8 J;exact x5x Je 19 hg c9 high.eq a5 uv d4 c7 J d1 ie c8 d0 U
   ·exact x5x Je 20 c7 high.eq c9 d1 c8 d4 ie hg av un U a0 J
   ·obtain D|D:=step53 r 89;exact x5x Je 21 c8 c9 D d5 high.eq d4 d6 hg ie av d0 W J;rcases h.uCases with F|⟨F,a1,a5,b2,b3⟩;rcases h.vCases with I|⟨I,j,a4,a8,b1,c0⟩;obtain Q|Q:=step53 k 83;obtain S|S:=step53 e 0;exact x5Q Jv 0 S h.b0 ie D c8 Q c9 J;exact x5E Jh 15 S I N c7 cm D c9 F d0 W d3 J;exact x5E Jh 16 d1 D F N c7 I cm Q d0 W J;exact x5x Je 22 ie high.eq d2 c9 j d4 I c7 hg F d0 W J;obtain I|I:=step53 r 91;exact x5x Je 23 high.eq c9 a5 c8 d4 I ie hg c7 um d0 W J;exact x5E Jh 17 I c9 uv N cm ie d1 c7 F d0 W J
   ·rcases h.ubv high with ⟨D,V⟩|⟨D,V,o,a2⟩|⟨D,V,o,a2⟩|⟨D,V,o,a2,c5⟩|⟨D,V,o,a2,c5⟩;rcases h.cash67 with F|⟨F,a1⟩;exact x5V Jp 1 D F;rcases h.vCases with I|⟨I,j,a4,a8,b1,c0⟩;obtain Q|Q:=h.byT74 0;obtain S|S:=h.byR74 43;obtain B|B:=step53 r 86;exact x5I Jk 4 hg d3 ie D av B lm c8 Q;exact x5E Jh 18 d3 cm S high.w5 B N c7 um U W I J;exact x5x Je 24 cm uv high.w5 N c7 ie D S d2 Q U W J;obtain S|S:=h.byR74 42;exact x5x Je 25 d4 d3 d5 hg high.w2 lm c7 c8 S av U W J;rcases h.uCases with B|⟨B,b8,a7,b9,a9⟩;obtain s|s:=step53 k 106;exact x5x Je 26 s cm high.eq ie S N c7 lm d6 B U W J;exact x5E Jh 19 S d1 J cm N c7 I s B U W;obtain s|s:=h.byR74 43;obtain c1|c1:=step53 r 86;exact x5J Jm 1 hg a7 S c8 ie lm c1;exact x5x Je 27 I cm d3 c1 s N c7 high.eq lm um U W J;exact x5E Jh 20 s cm high.w5 d2 N c7 ie I um U W J;exact x5V Jp 0 b1 D;obtain F|F:=h.byR74 42;exact x5x Je 28 av d3 V lm d4 c7 hg d6 un U W F J;rcases h.vCases with I|⟨I,j,a4,a8,b1,c0⟩;exact x5y Jl 7 high.eq I d1 N c7 V cm D ut U W F J;exact x5x Je 29 high.eq high.w2 I d2 N c7 ie cm uv U W j J;rcases h.vCases with F|⟨F,a1,a5,b2,b3,c3⟩;exact x5y Jl 8 cm d5 lm N c7 d6 V F D ut U W high.eq J;exact x5J Jm 2 d2 o high.w2 d6 F a1;rcases h.vCases with F|⟨F,a1,a5,b2,b3,c3⟩;obtain I|I:=ubS (ubj a) (by decide) 0;exact x5I Jk 5 c8 high.eq lm V I ay ie;obtain Q|Q:=step53 k 106;exact x5z Jo 5 d6 cm ya lm Q N c7 I high.eq D ut U W ie J;exact x5y Jl 9 d1 hg V F d4 c7 high.eq Q D ut U W J;exact x5J Jm 3 F high.w2 V ie a1;rcases h.vCases with F|⟨F,a1,a5,b2,b3,c3⟩;obtain I|I:=ubS (ubj a) (by decide) 0;exact x5I Jk 6 c8 V ay high.eq lm ie I;obtain Q|Q:=step53 k 106;exact x5z Jo 6 d6 Q lm high.eq N c7 cm ya I D ut U W ie J;exact x5y Jl 10 Q high.eq ie V J d4 c7 F D ut U W d2 hg;exact x5J Jm 4 V F high.w2 ie a1
   ·rcases se N J with ⟨eq7,y7⟩|ge8
    ·simp only at y7
     exact x5x Je 30 d2 lm ie high.eq N c7 cm high.w2 av d0 y7 uv J
    ·exact x5x Je 31 ge8 ie lm d2 high.eq N c7 cm high.w2 av d0 U uv
  ·have y:=rest (by omega)
   simp only[Mode53.spec,ubL,ubM] at y
   have y2:=restY (by omega)
   simp only[ubq,psiSpec] at y2
   rcases bt N with D|⟨D,V⟩|D;exact x5x Jj 0 c8 high.eq d1 a3 d5 D c7 ie c9 av d0 y N;exact x5x Jj 1 c9 c8 av a3 high.eq d1 c7 N ie un V y D;exact x5x Jj 2 D d2 lm a3 high.eq ie c7 N high.w2 av d0 y uv
  ·have y:=rest (by omega)
   simp only[Mode53.spec,ubL,ubM] at y
   have y2:=restY (by omega)
   simp only[ubq,psiSpec] at y2
   rcases bq N with D|⟨D,V,o⟩|D;exact x5x Jj 3 c8 a3 d1 D d5 high.eq c7 ie c9 av d0 y N;exact x5x Jj 4 a3 c8 av d1 high.eq high.w2 c7 ie d5 c9 V y N;exact x5x Jj 5 D N d2 lm ie high.eq c7 cm high.w2 av d0 y uv
  ·have y:=rest (by omega)
   simp only[Mode53.spec,ubL,ubM] at y
   have y2:=restY (by omega)
   simp only[ubq,psiSpec] at y2
   exact x5x Jj 6 d2 high.eq d1 d5 a3 lm c7 ie c9 av d0 y N
theorem Kbz:MixRules62 .skip 128 ⟨192256,0,-520704,116764,143588,-260352,-75492,0,8688,520704,0,0,-73362,0,6321,0,5342⟩ 0:=by
 constructor
 ·intro k r e w a H c b v i p T u z L xT yT yW h lev hb0 hz cost mix
  norm_num[ubJ] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have c7:=h.q.hc
  have c8:=h.bi
  have d0:=h.q.hv.1
  have d1:=h.q.hv.2
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ez,ezr,erz,kz,kwz,az,ar⟩:=h.noG hz
  change Zero45 _ _ _ _ _ at cost
  rcases cost with ⟨K,O,a6,l⟩|⟨K,O⟩|⟨K,O⟩|⟨K,O⟩|⟨K,O⟩
  ·rcases h.ucJ with ⟨D,V⟩|⟨D,V⟩|⟨D,V,o,a2⟩|⟨D,V,o,a2⟩|⟨D,V,o,a2⟩|⟨D,V,o,a2⟩|⟨D,V,o,a2⟩
   ·obtain F|F:=h.byT74 0
    ·exact x5E Jh 21 h.so c7 c8 d0 ezr F K O l ez D
    ·obtain I|I:=step53 k (-1)
     ·exact x6l Jg 12 d1 re uk c7 h.so d0 K I O l
     ·rcases h.vCases with Q|⟨Q,b4,b5,b6,b7,c4⟩
      ·obtain S|S:=step53 r 0;exact x6l Jg 13 K Q I ezr c7 c8 S re O l;rcases h.uCases with B|⟨B,b8,a7,b9,a9⟩;obtain s|s:=step53 e 0;exact x6l Jg 14 K s Q c7 c8 I B S O l;exact x6l Jg 15 s K erz ez c7 c8 d0 ue O l;exact x6l Jg 16 K ezr ez c7 c8 d0 h.so B O l
      ·obtain ⟨ve,vr,vw,_⟩:=hz.hv Q
       exact x5V Jp 0 b7 D
   ·obtain F|F:=step53 k (-1)
    ·exact x6l Jg 17 d1 re c7 h.so d0 K uk O l F
    ·rcases h.vCases with I|⟨I,j,a4,a8,b1,c0⟩
     ·obtain Q|Q:=step53 r 0;exact x6l Jg 18 K I ezr c7 c8 Q F re O l;obtain S|S:=ubS (ubj a) (by decide) 0;exact x5y Js 0 V K S I c7 c8 ay ez D ut O l erz Q;obtain B|B:=step53 e 0;exact x5E Jh 22 F B K c7 c8 I Q D ut O l;exact x6l Jg 19 K erz B c7 c8 ez d0 ue O l
     ·obtain ⟨ve,vr,vw,_⟩:=hz.hv I
      exact x5E Ji 0 K V ez vr d1 c7 c8 h.q.hi uv O l j
   ·exact x5x Jj 7 h.so V ez K c7 c8 D o ut O l erz ezr
   ·exact x5x Jj 8 o ez K ut c7 c8 erz D h.so O l ezr V
   ·exact x5x Jj 8 o ez K ut c7 c8 erz D h.so O l ezr V
   ·exact x5x Jj 9 o ez K c7 c8 erz h.q.he.1 D ut O l h.so V
   ·exact x5x Jj 10 o ez K c7 c8 h.so h.q.he.1 erz D ut O l V
  ·exact x6l Jg 20 ez d0 c7 c8 erz d1 h.q.hr ezr h.q.hL O K
  ·exact x6l Jg 21 ez d0 c7 c8 erz d1 h.q.hr ezr h.q.hL O K
  ·exact x6l Jg 22 ez h.q.hr c7 c8 erz d1 ezr h.q.hL O d0 K
  ·exact x6l Jg 23 ez kwz c7 c8 kz uk h.q.hL O uv K
 ·intro k r e w a H G c b v i p T u z L xT yT yW h lev hb0 hg ie hw hf hp cost mix
  norm_num[ubJ] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have c7:=h.bi
  have c8:=h.so
  have c9:=h.q.hL
  have d0:=h.q.hv.1
  have d1:=h.q.he.2
  have d2:=h.q.he.1
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ef,gr,be,lf⟩:=h.outside hg hw hf
  obtain ⟨cost,more⟩:=cost
  rcases cost with ⟨K,O⟩|⟨K,O⟩|⟨K,O,a6⟩|⟨K,O,a6⟩|⟨K,O⟩;rcases hf with D|D;exact x5E Ji 1 uk D ie h.q.hi c8 h.q.hc c7 h.q.hv.2 c9 O h.q.hK hg;exact x5x Jj 11 K D ie c8 h.q.ha h.q.hc c7 d2 d0 av c9 O hg;rcases hf with D|D;exact x5E Ji 2 c8 K h.q.hc c7 ie D uv c9 O d0 hg;obtain F|F:=h.byR74 70;obtain I|I:=step53 r 140;exact x5I Jk 0 d0 K c8 h.q.ha h.q.hv.2 h.b0 D I hg;rcases h.vCases with Q|⟨Q,b4,b5,b6,b7,c4⟩;rcases h.bucket hg with S|⟨S,c2⟩|⟨S,c2⟩|⟨S,c2⟩;rcases h.uCases with B|⟨B,b8,a7,b9,a9⟩;exact x5E Ji 3 cm K I h.q.hv.2 Q S c7 c8 B c9 O F;exact x5O Jr 0 hg K h.q.hv.2 a7 c8 h.b0 d0 D d1 F;exact x5G Jq 0 gr F d1 S;exact x5G Jq 1 gr d1 F S;exact x5G Jq 2 gr d1 F S;exact x5J Jm 0 hg K d1 F b6 b4 D;rcases h.bucket hg with I|⟨I,j⟩|⟨I,j⟩|⟨I,j⟩;rcases h.uCases with Q|⟨Q,b4,b5,b6,b7⟩;exact x5E Ji 4 cm K c8 ie F I c7 h.q.hi d2 c9 O Q;exact x5x Jj 12 hg K ie b5 c8 h.q.hc c7 d2 D uv c9 O d0;exact x5x Jj 13 d0 K j h.q.ha D ie c7 c8 d2 av c9 O I;exact x5x Jj 14 j d2 c8 h.q.ha D K c7 ie d0 av c9 O I;exact x5x Jj 15 K d2 c8 h.q.ha j D c7 ie d0 av c9 O I;rcases id hp with D|⟨D,V⟩|D;exact x5G Jq 3 D K;exact x5E Ji 5 c8 ie be gr c7 d2 h.q.hi h.q.hc V a6 um K;exact x5E Ji 6 hw ie d1 be gr c7 cm h.q.hi uv c9 a6 D;exact x5E Ji 7 hw ie d1 be gr c7 cm uv h.q.hi c9 a6 K;exact x5E Ji 8 hw ie d1 be gr c7 uv cm h.q.hi c9 O K
 ·intro k r e w a H G c b v i p T u z L xT yT yW h lev hg ie hk hs hv hL hX cost mix
  norm_num[ubJ] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have c9:=h.q.hv.1
  have d1:=h.q.he.1
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have rv:2*v<=r:=h.twoV73 hv
  obtain ⟨M,nu,lmu,xmu,nuq,rest,eqn⟩:=cost
  obtain N|N:=h.step hg
  ·specialize eqn N
   simp only[Mode53.spec,ubL,ubM] at eqn
   rcases eqn with ⟨J,U⟩|⟨J,U,W,a0⟩|⟨J,U,W,a0⟩|⟨J,U,W⟩;rcases nu with D|D;exact x5y Js 1 hk d1 h.so h.q.ha D h.q.hc h.bi ie c9 av J U lmu hg;exact x5x Jf 0 h.so hk D h.q.hc h.bi ie uv J U lmu c9 hg;rcases nu with D|D;exact x5y Js 2 hk d1 h.so h.q.ha D h.q.hc h.bi ie c9 av a0 J hg U;exact x5x Jf 1 h.so hk D h.q.hc h.bi ie uv a0 J hg c9 U;rcases nu with D|D;exact x5y Js 3 hk d1 h.so h.q.ha J h.q.hc h.bi ie c9 av hg D lmu a0;exact x5x Jf 2 h.so hk J h.q.hc h.bi ie uv hg D lmu c9 a0;exact x5E Ji 9 h.bi h.q.hr re ur ie N h.q.hi h.so hk cm J W
  ·have y:=rest (by omega)
   simp only[Mode53.spec,ubL,ubM] at y
   rcases nu with D|D;exact x5y Js 4 hk d1 h.so h.q.ha D c9 h.bi ie cm av y hL lmu N;exact x5x Jf 3 h.so hk ue D ie h.bi d1 cm y h.q.hr lmu h.q.hi N
 ·intro k r e w a H G c b v i p T u z L xT yT yW h lev hb0 high cost restY mainY pw85
  norm_num[ubJ] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have c7:=h.q.hL
  have c8:=h.bi
  have c9:=h.q.hv.1
  have d0:=h.so
  have d1:=h.q.he.1
  have d2:=h.q.hi
  have d3:=h.q.hv.2
  have d4:=h.q.hc
  have d5:=h.q.ha
  have d6:=h.q.he.2
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have hg:=high.hi
  have ie:=high.src
  have hw:r+1<=w:=high.hw
  obtain ⟨lm,la,lb⟩:=h.peak high
  obtain ⟨rest,bf,bj,one,se⟩:=cost
  rcases h.bucket hg with N|⟨N,a3⟩|⟨N,a3⟩|⟨N,a3⟩
  ·have extra:=mainY N
   simp only[Main,ubq,skipSpec] at extra
   specialize one N
   simp only[Main,Mode53.spec,ubL,ubM] at one
   rcases one with ⟨J,U,W,a0⟩|⟨J,U,W⟩|⟨J,U,W⟩|⟨J,U⟩|⟨J,U,W,a0⟩|⟨J,U,W⟩|⟨J,U,W,_⟩|⟨J,U⟩
   ·exact x5I Jk 1 hw high.eq h.b0 d3 c9 d0 d5 J hg
   ·exact x5I Jk 2 c9 d5 d3 J h.b0 hw d0 high.eq hg
   ·exact x5x Jf 4 hw av un la d0 d4 ie c9 hg high.eq U W J
   ·obtain D|D:=h.byR74 57;obtain F|F:=step53 k 69;exact x5I Jk 3 F high.eq d3 c9 d5 d0 h.b0 hg J;exact x5x Jf 5 high.eq la av c9 d4 d3 F hg D un c7 U J;rcases h.uCases with F|⟨F,a1,a5,b2,b3⟩;rcases h.ueM high with ⟨I,j⟩|I|⟨I,j,a4,a8⟩|⟨I,j,a4,a8⟩;obtain Q|Q:=h.byT74 0;exact x5N Jt 0 I F Q;obtain S|S:=step53 k 70;exact x5E Ji 10 F S D N cm d0 c9 h.b0 c7 U ie J;rcases h.vCases with B|⟨B,b8,a7,b9,a9,c6⟩;exact x5E Ji 11 D B c8 N cm S F c7 U d1 J;exact x5V Jp 0 a9 I;exact x5x Jf 6 D high.eq d2 I N c8 J ie d1 c7 U F cm;obtain Q|Q:=ubS (ubj a) (by decide) 0;exact x5N Jt 1 ay j Q;obtain S|S:=step53 r 116;exact x5O Jr 1 d0 J j c9 ie h.b0 high.eq hg D S;exact x5x Jf 7 S ie F d0 J N c8 high.eq cm c7 U d2 j;exact x5O Jr 2 d3 high.eq d0 d6 hw h.b0 a4 hg c9 J;exact x5x Jf 8 hg d0 high.eq a5 uv d4 c8 J d1 ie c9 c7 U
   ·exact x5x Jf 9 c8 high.eq d0 d1 c9 d4 ie hg av un U a0 J
   ·obtain D|D:=step53 r 89;exact x5x Jf 10 c9 d0 D d5 high.eq d4 d6 hg ie av c7 W J;rcases h.uCases with F|⟨F,a1,a5,b2,b3⟩;rcases h.vCases with I|⟨I,j,a4,a8,b1,c0⟩;obtain Q|Q:=step53 k 83;obtain S|S:=step53 e 0;exact x5Q Jv 0 S h.b0 ie D c9 Q d0 J;exact x5E Ji 12 S I N c8 cm D d0 F c7 W d3 J;exact x5E Ji 13 d1 D F N c8 I cm Q c7 W J;exact x5x Jf 11 ie high.eq d2 d0 j d4 I c8 hg F c7 W J;obtain I|I:=step53 r 91;exact x5x Jf 12 high.eq d0 a5 c9 d4 I ie hg c8 um c7 W J;exact x5E Ji 14 I d0 uv N cm ie d1 c8 F c7 W J
   ·clear*- J extra
    rcases extra with _|_|_|_|_|_|⟨_,_,_,bad⟩|_ <;> first|contradiction|omega
   ·rcases se N J with ⟨eq7,y7⟩|ge8
    ·simp only at y7
     rcases h.ubv high with ⟨D,V⟩|⟨D,V,o,a2⟩|⟨D,V,o,a2⟩|⟨D,V,o,a2,c5⟩|⟨D,V,o,a2,c5⟩;rcases h.cash67 with F|⟨F,a1⟩;exact x5V Jp 1 D F;rcases h.vCases with I|⟨I,j,a4,a8,b1,c0⟩;obtain Q|Q:=h.byT74 0;obtain S|S:=h.byR74 43;obtain B|B:=step53 r 86;exact x5I Jk 4 hg d3 ie D av B lm c9 Q;exact x5E Ji 15 d3 cm S high.w5 B N c8 um c7 y7 I J;exact x5x Jf 13 cm uv high.w5 N c8 ie D S d2 Q c7 y7 J;obtain S|S:=h.byR74 42;exact x5x Jf 14 d4 d3 d5 hg high.w2 S c8 lm c9 av c7 y7 J;rcases h.uCases with B|⟨B,b8,a7,b9,a9⟩;obtain s|s:=step53 k 138;exact x5x Jf 15 s cm high.eq ie S N c8 lm d6 B c7 y7 J;exact x5E Ji 16 s d1 eq7 cm N c8 I S B c7 y7;obtain s|s:=h.byR74 43;obtain c1|c1:=step53 r 86;exact x5J Jm 1 hg a7 S c9 ie lm c1;exact x5x Jf 16 I cm d3 c1 s N c8 high.eq lm um c7 y7 J;exact x5E Ji 17 s cm high.w5 d2 N c8 ie I um c7 y7 J;exact x5V Jp 0 b1 D;obtain F|F:=h.byR74 42;exact x5x Jf 17 lm d3 V av d4 c8 hg d6 un c7 y7 F J;rcases h.vCases with I|⟨I,j,a4,a8,b1,c0⟩;exact x5y Ju 0 V I cm d1 N c8 high.eq D ut c7 y7 F J;exact x5x Jf 18 ie high.w2 cm I N c8 d2 high.eq uv c7 y7 j J;rcases h.vCases with F|⟨F,a1,a5,b2,b3,c3⟩;exact x5y Ju 1 cm d5 lm N c8 d6 V F D ut c7 y7 high.eq J;exact x5J Jm 2 d2 o high.w2 d6 F a1;rcases h.vCases with F|⟨F,a1,a5,b2,b3,c3⟩;obtain I|I:=ubS (ubj a) (by decide) 0;exact x5I Jk 7 c9 high.eq lm ie V ay I;obtain Q|Q:=step53 k 138;exact x5z Jo 7 d6 ya high.eq lm N c8 Q cm I D ut c7 y7 ie J;exact x5y Ju 2 d1 hg V d4 c8 high.eq Q D ut c7 y7 F eq7;exact x5J Jm 5 F V high.w2 ie a1;rcases h.vCases with F|⟨F,a1,a5,b2,b3,c3⟩;obtain I|I:=ubS (ubj a) (by decide) 0;exact x5I Jk 6 c9 V ay high.eq lm ie I;obtain Q|Q:=step53 k 138;exact x5z Jo 8 d6 cm Q lm N c8 high.eq ya I D ut c7 y7 ie J;exact x5y Ju 3 high.eq ie V Q d4 c8 eq7 F D ut c7 y7 d2 hg;exact x5J Jm 5 F V high.w2 ie a1
    ·exact x5x Jf 19 ge8 ie lm d2 high.eq N c8 cm high.w2 av c7 U uv
  ·have y:=rest (by omega)
   simp only[Mode53.spec,ubL,ubM] at y
   rcases bf N with D|⟨D,V⟩|D;exact x5x Jf 20 c9 high.eq d1 a3 d5 D c8 ie d0 av c7 y N;exact x5x Jf 21 d0 c9 av a3 high.eq d1 c8 N ie un V y D;exact x5x Jf 22 D d2 lm a3 high.eq ie c8 N high.w2 av c7 y uv
  ·have y:=rest (by omega)
   simp only[Mode53.spec,ubL,ubM] at y
   rcases bj N with D|⟨D,V,o⟩|D;exact x5x Jf 23 c9 a3 d1 D d5 high.eq c8 ie d0 av c7 y N;exact x5x Jf 24 a3 c9 av d1 high.eq high.w2 c8 ie d5 d0 V y N;exact x5x Jf 25 D N d2 lm ie high.eq c8 cm high.w2 av c7 y uv
  ·have y:=rest (by omega)
   simp only[Mode53.spec,ubL,ubM] at y
   exact x5x Jf 26 av high.eq d1 d2 a3 lm c8 ie d0 un c7 y cm
end ProximityPrize.SubmissionBinaryLower.ube.ubf
