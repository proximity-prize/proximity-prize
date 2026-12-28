import ProximityPrize.SubmissionBinaryLower.FarkasCore
import ProximityPrize.SubmissionBinaryLower.Extra53
import ProximityPrize.SubmissionBinaryLower.AffineZero68
import ProximityPrize.SubmissionBinaryLower.BinPack01
import ProximityPrize.SubmissionBinaryLower.Rates85PayCore85
import ProximityPrize.SubmissionBinaryLower.Rates85TMoveShape69
set_option linter.all false
set_option Elab.async false
set_option maxHeartbeats 24000000
set_option maxRecDepth 12000
section
open ProximityPrize.SubmissionBinaryLower.uiD
private theorem jLb {a b:ℤ} (u:a<b→False):b≤a:=Int.not_lt.mp u
namespace ProximityPrize.SubmissionBinaryLower
private def Jg:FQ.R:=.eq Q3 (.sub WQs QW)
private def Yq:FQ.R:=.lt (.add (.add (.add (.add (.add (.add (.add (.add (.add WqN (.mul 5365409 QH)) (.mul 6920154 WD)) QWZ) (.mul (-3297484) WO)) (.mul 150898 QQ)) QdB) QiO) (.mul 327308 QS)) (.mul 253499 QP)) Qn
private def Yb:FQ.R:=.lt (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add WqN (.mul 5365409 QH)) (.mul 6920154 WD)) QWZ) (.mul (-3297484) WO)) (.mul 150898 QQ)) QgU) QdB) (.mul (-3590669) QT)) QiO) (.mul 327308 QS)) (.mul 253499 QP)) Qn
private abbrev UN:List FQ.C:=[⟨[Zh,Vi],[1,1]⟩]
private theorem UF:FQ.allOk 1 UN=true:=by decide +kernel
private abbrev UO:List FQ.C:=[⟨[QbV,Vi,Qgx],[1,1,1]⟩]
private theorem UK:FQ.allOk 2 UO=true:=by decide +kernel
private abbrev UZ:List FQ.C:=[⟨[Wp6,.le XK QiB,.le QiB QH],[1,1,1]⟩]
private theorem UL:FQ.allOk 4 UZ=true:=by decide +kernel
private abbrev U1:List FQ.C:=[⟨[Xo,Qa,Qdm,Qll,Qax,Vd],[2,1,1,1,(-3),1]⟩,⟨[Qa,Qgw,Zdh,Qax,Vbq,XFw,Wbr],[1,1,(-1),(-1),1,1,3]⟩,⟨[Xo,Qa,Qdm,Qax,Vd,Qll],[2,1,1,(-3),1,1]⟩,⟨[Qew,Qdm,Qax,Vd,Qk9],[1,1,(-5),1,1]⟩]
private theorem Uz:FQ.allOk 6 U1=true:=by decide +kernel
private abbrev U2:List FQ.C:=[⟨[Qc3,Wfd,WqF,.eq QJW QW,.le W2c WkY,.le WlB (.mul 2 Wk7),QA6,QnH],[20,27,24,(-3),12,20,(-12),4]⟩,⟨[Xo,Qo,WeV,Qoq,Qdm,Qgt,.le QAh (.add (.sub ZWf QF) Qhn)],[80,24,7,14,3,12,17]⟩]
private theorem UC:FQ.allOk 7 U2=true:=by decide +kernel
private abbrev U3:List FQ.C:=[⟨[Xo,Xe,QGc,Qdm,.eq QF XT,Qax,QRw,.le (.sub Xkf QH) (.mul 2 (.neg QFe)),.le Q3 W2O],[3,1,(-1),1,1,(-5),(-1),3,2]⟩]
private theorem UD:FQ.allOk 8 U3=true:=by decide +kernel
private abbrev U4:List FQ.C:=[⟨[Qj,Qp,Qc,Qk,Qb8,Qmq,QPK,Qf9,Jg,X99],[14,6,1,2,2,2,2,5,(-1),1]⟩,⟨[Qj,Qp,Qc,Qk,Qb8,Qmq,QPK,Qf9,Jg,Xdl],[14,6,1,2,2,1,2,5,(-1),1]⟩,⟨[Qa,Qgw,Q5Q,ZeL,.eq Q9 V5,.le (.mul 11 QF) QpY,Qax,Vn,VsW,.le Xgl (.mul 4 WbG)],[16,24,4,8,8,3,(-56),(-8),17,12]⟩]
private theorem UE:FQ.allOk 9 U4=true:=by decide +kernel
private abbrev U6:List FQ.C:=[⟨[Yq,Qc,Qa,Qj,Qb,Qe,Qi,Qs,Qz,Qu,WY,Wr,Qd,Ql],[1,150898,7013133,1201,Qs2,20,10003622670,Xt,3622670,8662292,601,(-5364808),327308,253499]⟩]
private theorem UM:FQ.allOk 13 U6=true:=by decide +kernel
private abbrev U7:List FQ.C:=[⟨[Yq,Qc,W2,Qo,Qa,Qw,Qb,Qe,Qi,Qs,Zi,Qz,Qu,Qfa,Qa9],[4,603592,Zjp,2,28052532,2402,Qmy,80,40014485876,ZP,193,14488278,Z6C,(-5365409),Zh3]⟩,⟨[Yq,Qc,W2,Qo,Qa,Qb,Qe,Qi,Qs,Zi,Qz,Qu,WJ,Qxd,QuQ],[4,603592,Zjp,2,28052532,Qmy,80,40014490680,ZP,1309618,14490680,34649170,2402,(-5365409),Zh3]⟩,⟨[Yq,Qc,W2,Qo,Qa,Qb,Qe,Qi,Qs,Zi,Qz,Qu,WJ,QNg,Qca],[4,603592,Zjp,2,28052532,Qmy,80,40014490680,ZP,2619043,14490680,34649170,2402,5365409,Zh3]⟩,⟨[Yq,Qc,W2,Qa,Qb,Qf,Qe,Qi,Qs,Zi,QC,WY,WQ,QJC,QpN],[2,301796,654616,31350850,26310727,5040823,40,19992754660,VO,1284467,W7B,2203317,12286163,1939083,506998]⟩]
private theorem UI:FQ.allOk 14 U7=true:=by decide +kernel
private abbrev UP:List FQ.C:=[⟨[Yb,Qc,W2,Qh,Qa,Z1,Qb,Qf,Qe,Qi,Qs,Qt,Zi,QcW,QRB,Qph],[1,150898,327308,WgQ,3390463,7896405,15420279,255496,20,10019925271,Xt,23547941,796367,4165663,253499,3878166]⟩,⟨[Yb,Qc,W2,Qh,Qa,Qb,Qf,Qe,Qi,Qs,Qt,Zi,QcW,Qfa,Qca,Qph],[4,603592,Zjp,49139648,13561852,51152576,11550524,80,40037586924,ZP,52077604,23832695,37719732,409853,Zh3,26041204]⟩,⟨[Yb,Qc,W2,Qh,Qa,Qb,Qf,Qe,Qi,Qs,Qt,Qfa,Qca,.le (.mul 2 XgG) QwU,Q2V,VH],[2,301796,654616,11549222,19801528,25576288,5775262,40,20018793462,VO,26038802,3460077,506998,13020602,17380007,7181338]⟩,⟨[Yb,Qh,Qa,Qb,Qf,Qe,Qi,Qs,Qt,Qc9,Zi,Qmc,QgR,WPe,Q6w,Qd],[4,36857528,39603056,51152576,11550524,80,40037586924,ZP,52077604,603592,1732858,13759084,12282120,2632135,Zh3,Zjp]⟩,⟨[Yb,W2,Qh,Qa,Qb,Qe,Qi,Qs,Qt,Qc9,Zi,Qmc,QgR,ZJ,Q6w,QNg],[4,Zjp,48408052,Zbr,Qmy,80,40083789020,ZP,WjF,603592,8831023,13759084,731596,Z6C,Zh3,8407397]⟩,⟨[Yb,W2,Qh,Qa,Qb,Qe,Qi,Qs,Qt,Qc9,Zi,Qmc,QgR,ZJ,ZSd,Qa9],[4,Zjp,48408052,Zbr,Qmy,80,40083789020,ZP,WjF,603592,21589833,13759084,731596,Z6C,5365409,Zh3]⟩,⟨[Yb,W2,Qh,Qa,Qb,Qe,Qi,Qs,Qt,Qc9,Zi,Qmc,QgR,ZJ,Quj,Qca],[4,Zjp,48408052,Zbr,Qmy,80,40083789020,ZP,WjF,603592,24208683,13759084,731596,Z6C,5365409,Zh3]⟩,⟨[Yb,Qc,Qa,Qw,Qb,Qe,Q6,Qi,Qs,Zi,Qy,VH,QiI,QqL,Qr,XN],[1,150898,WcF,651,Qs2,20,WgQ,9996377330,Xt,54,(-5365409),3590669,327308,253499,QQx,8662893]⟩,⟨[Yb,Qc,Qh,Qj,Qf,Qe,Qi,Qs,Zi,QU,VH,QiI,QqL,Qad,Qb2,WP],[3,452694,Xwo,51697429,20971570,60,29989131990,VD,162,10380231,10772007,981924,760497,42219811,25846913,26055755]⟩,⟨[Yb,Qc,Qh,Qb,Qf,Qe,Q6,Qi,Qs,Zi,Qy,VH,QiI,QqL,Qr,Qa3],[1,150898,5774611,22688908,2887631,20,6510301,9996377330,Xt,54,409853,3590669,327308,253499,13019401,9900764]⟩,⟨[Yb,Qc,Qh,Qa,Qb,Qe,Qi,Qs,Zi,Qy,VH,QiI,QqL,Qr,Qad,Qe0],[1,150898,WgQ,WcF,Qs2,20,9996377330,Xt,54,6920154,3590669,327308,253499,QQx,3622670,12285563]⟩,⟨[Yb,Qc,Qh,Qa,Qb,Qe,Qg,Zi,Qy,VH,QiI,QqL,QY,QD,VZ,QkC],[1,150898,8662242,WcF,Qs2,20,Xt,54,3297484,3590669,327308,253499,QQx,3622670,3622670,8662893]⟩,⟨[Yb,Qc,Qh,Qa,Qp,Qb,Qe,Qt,Zi,QA,Qa7,VH,Qbp,Qd,Qa9,X7],[12,WUi,127258052,121314712,37157116,Qs6,240,Z79,999598,53552486,10080446,ZO0,(-16096227),Woj,WnS,Vk]⟩,⟨[Yb,Qc,W2,Qh,Qa,Qp,Qb,Qe,Qt,Zi,QA,Qa7,VH,Quj,QuQ,X7],[12,WUi,Woj,127258052,121314712,37157116,Qs6,240,Z79,1000177,53552486,10080446,ZO0,W5K,WnS,Vk]⟩,⟨[Yb,Qc,W2,Qh,Qa,Qb,Qe,Qi,Qs,Qt,Zi,QA,Qa7,VH,Qca,Wko],[12,WUi,Woj,127258052,84157596,Qs6,240,120037157116,Vk,80629156,4928452,53552486,10080446,ZO0,WnS,W5K]⟩,⟨[Yb,W2,Qh,Qa,Qb,Qe,Qi,Qs,Qt,Qc9,Zi,QA,Qa7,QhZ,Qai,WO9],[12,Woj,127258052,84157596,Qs6,240,120037157116,Vk,80629156,WUi,13974315,53552486,10080446,81599036,WnS,W5K]⟩]
private theorem UA:FQ.allOk 15 UP=true:=by decide +kernel
private abbrev UQ:List FQ.C:=[⟨[Yb,Qc,W2,Qh,Qa,Z1,Qb,Qf,Qe,Qi,Qs,Qt,QV,Zi,QcW,QRB,Qz2],[1,150898,327308,WgQ,7268629,140073,11542113,4133662,20,10012168939,Xt,4157111,3878166,796367,4165663,253499,3878166]⟩,⟨[Yb,Qc,W2,Qh,Qa,QR,Qb,Qf,Qe,Qi,Qs,Zi,QcW,Qfa,Qca,Qz2,Qr],[20,WK2,WDz,Q8K,W5e,Q5B,W7i,Wwh,400,199927546600,QbE,1978057,ZO8,W5p,Wu5,Q5B,156223204]⟩,⟨[Yb,W2,Qh,Qa,Qb,Qf,Qe,Qi,Qs,Qt,QV,Zi,Qfa,Qca,Qz2,Qq5,Qgf],[20,WDz,Q8K,W5e,W7i,Wwh,400,WAv,QbE,Wpl,Q5B,92447821,W5p,Wu5,Q5B,(-87451804),(-3017960)]⟩,⟨[Yb,W2,Qh,Qa,Qb,Qf,Qe,Qi,Qs,Qt,QV,Zi,Qfa,Qca,Qz2,QhZ,Qj9],[60,19638480,737094720,437798616,689165028,251381472,1200,600720051084,QOB,234298776,234370836,530644995,45209601,15209940,234370836,(-259337452),WK2]⟩]
private theorem Ut:FQ.allOk 16 UQ=true:=by decide +kernel
private abbrev UR:List FQ.C:=[⟨[Yb,W2,Qh,Qa,Qb,Qf,Qe,Qi,Qs,Qt,QV,Zi,Qfa,Qca,Qz2,QEZ,QIc],[20,WDz,Q8K,W5e,W7i,Wwh,400,WAv,QbE,Wpl,Q5B,267351429,W5p,Wu5,Q5B,ZO8,WK2]⟩,⟨[Yb,Qc,W2,Qh,Qa,Qb,Qf,Qe,Qi,Qs,QV,QcW,Qfa,Qca,Qz2,QtD,.le Qaq (.mul 2 (.k 79))],[28,4225144,9164624,422077128,173066184,305990428,132931272,560,280367263676,WIJ,156232812,211926892,28907773,7097972,156232812,88678831,Wpl]⟩,⟨[Yb,W2,Qh,Qa,Qb,Qf,Qe,Qi,Qs,Qt,QV,Qc9,Qfa,Qca,Qz2,.le (.mul 2 ZwJ) Qaq,Wxy],[6,1963848,51846521,52525042,73289093,20765557,120,60063259928,QaY,54038009,10319313,905388,2334665,1520994,10319313,21862951,23455829]⟩,⟨[Yb,Qc,W2,Qh,Qa,Qb,Qf,Qe,Qi,Qs,QV,QcW,Qfa,Qca,Qz2,QH3,.le QW (.k 177)],[28,4225144,9164624,343977536,173066184,305990428,132931272,560,280367263676,WIJ,156232812,211926892,28907773,7097972,156232812,88678831,Wpl]⟩,⟨[Yb,W2,Qh,Qa,Qb,Qf,Qe,Qi,Qs,Qt,QV,Qc9,Qfa,Qca,Qz2,.le ZTj QW,WPL],[6,1963848,73709472,52525042,73289093,20765557,120,60063259928,QaY,54038009,10319313,905388,2334665,1520994,10319313,21862951,23455829]⟩,⟨[Yb,Qc,W2,Qh,Qa,Qb,Qf,Qe,Qi,Qs,Qt,QV,QcW,Qfa,Qca,Qz2,Wfl],[20,WK2,WDz,Q8K,W5e,W7i,Wwh,400,WAv,QbE,Wpl,Q5B,ZO8,W5p,Wu5,Q5B,1978057]⟩,⟨[Yb,W2,Qh,Qa,Qb,Qf,Qe,Qi,Qs,Qt,QV,Qc9,Zi,Qfa,Qca,Qz2,QH6],[20,WDz,Q8K,W5e,W7i,Wwh,400,WAv,QbE,Wpl,Q5B,WK2,89429861,W5p,Wu5,Q5B,87451804]⟩,⟨[Yb,Qc,Qh,Qa,Qb,Qf,Qe,Qi,Qs,Qt,Zi,QcW,Qy,Qd,QZY,Q2y,Qeh],[2,301796,ZGv,6780926,25576288,5775262,40,20018793462,VO,26038802,9814575,18859866,819706,654616,6510301,506998,6510301]⟩,⟨[Yb,Qc,Qh,Qa,Qb,Qf,Qe,Qi,Qs,Qt,Zi,QcW,Qy,WPN,Qyo,Q2D,Qeh],[2,301796,ZGv,6780926,25576288,5775262,40,20018793462,VO,26038802,8162492,18859866,819706,6510301,654616,506998,6510301]⟩,⟨[Yb,Qc,Qh,Qa,Qb,Qf,Qe,Qi,Qs,Qt,Zi,QcW,Qy,QCy,Q2X,QqL,Qeh],[2,301796,ZGv,6780926,25576288,5775262,40,20018793462,VO,26038802,5201177,18859866,819706,654616,5855685,506998,6510301]⟩,⟨[Yb,Qh,Qa,Qb,Qf,Qe,Qi,Qs,Qt,Qc9,Zi,QU,Ww,QCy,QH6,ZQ7,Qeh],[2,ZGv,15040455,25986141,5365409,40,20001454698,VO,8700038,301796,1168390,409853,8669382,654616,1822898,506998,2175610]⟩,⟨[Yb,Qc,Qh,Qj,Qp,Qf,Qe,Qi,Qs,Zi,QcW,ZB,XS,V1,Qxd,Qd,QWw],[4,603592,23408388,60847236,11239576,11240580,80,39985509320,ZP,1732858,37099844,25731260,50532688,(-25731260),13120511,Zjp,Zh3]⟩,⟨[Yb,Qc,W2,Qh,Qa,Qb,Qf,Qe,Qi,Qs,Qt,V1,VH,QvQ,QbY,.le WkU (.mul 2 (.neg Q6X)),Q2V],[12,WUi,Woj,69295332,118809168,153457728,Z6C,240,120112760772,Vk,156232812,(-26041204),(-8994380),1229559,WnS,26041204,16873921]⟩,⟨[Yb,Qc,W2,Qh,Qa,Qb,Qf,Qe,Qi,Qs,Qt,QV,QcW,V1,QvQ,QbY,QtD],[20,WK2,WDz,Q8K,W5e,W7i,Wwh,400,WAv,QbE,Wpl,Q5B,ZO8,(XOt),W5p,Wu5,2258203]⟩,⟨[Yb,Qc,W2,Qh,Qa,Qb,Qe,Qi,Qs,QV,Zi,QcW,ZB,V1,QvQ,QbY,.le (.mul 2 (.add (.neg Q6X) Q1)) WkU],[12,WUi,Woj,161900016,55181040,55178028,240,120043457628,Vk,28976556,20242487,93831884,66465636,(-68459956),17136591,WnS,26982236]⟩,⟨[Yb,Qc,Qh,Qa,Qb,Qf,Qe,Qi,Qs,Qt,QV,Zi,QcW,V1,Waz,Qd,Qai],[20,WK2,Q8K,W5e,W7i,Wwh,400,WAv,QbE,Wpl,Q5B,8944436,ZO8,(XOt),W5p,WDz,Wu5]⟩,⟨[Yb,Qc,W2,Qh,Qa,Qb,Qf,Qe,Qi,Qs,Qt,QV,Zi,QcW,V1,Qif,Qmr],[20,WK2,WDz,Q8K,W5e,W7i,Wwh,400,WAv,QbE,Wpl,Q5B,2538349,ZO8,(XOt),W5p,Wu5]⟩,⟨[Yb,Qc,Qa,QR,Qb,Qe,Qg,Qs,Zi,QhO,V1,VH,Qbp,Qd,Qa9,QdA,Qr],[36,5432328,81742696,170730092,564327900,720,179934791940,65208060,2998794,20168704,100820084,250229436,(-48288681),11783088,9125964,211044064,673473236]⟩,⟨[Yb,Qc,Qh,Qa,Qb,Qe,Qg,Zi,V1,QA,VH,Qbp,Qd,Qa9,QY,X4,QD],[12,WUi,147418944,104318488,Qs6,240,Vk,999598,20160892,Wwh,ZO0,(-16096227),Woj,WnS,(-40336196),20160892,Z79]⟩,⟨[Yb,Qc,Qh,Qa,QR,Qb,Qe,Qg,Qs,Zi,QhO,V1,VH,Qbp,Qd,Qa9,Qr],[12,WUi,105522032,62421576,Z3o,Qs6,240,X6f,Z3o,999598,41896912,103954716,ZO0,(-16096227),Woj,WnS,Z5s]⟩,⟨[Yb,Qc,Qa,Qb,Qe,Qg,Qs,Zi,Qq,QhO,V1,VH,Qbp,Qd,Qa9,QeS,Qbm],[12,WUi,40687812,Qs6,240,X6f,Z3o,999598,211050832,63632932,147426756,ZO0,(-16096227),Woj,WnS,Z79,83788268]⟩,⟨[Yb,Qc,W2,Qa,QR,Qb,Qe,Qg,Qs,Zi,QhO,V1,VH,Quj,QuQ,QdA,Qr],[36,5432328,11783088,81742696,170730092,564327900,720,179934791940,65208060,3000531,20168704,100820084,250229436,48288681,9125964,211044064,673473236]⟩,⟨[Yb,Qc,W2,Qh,Qa,Qb,Qe,Qg,Zi,V1,QA,VH,Quj,QuQ,QY,X4,QD],[12,WUi,Woj,147418944,104318488,Qs6,240,Vk,1000177,20160892,Wwh,ZO0,W5K,WnS,(-40336196),20160892,Z79]⟩,⟨[Yb,Qc,W2,Qh,Qa,QR,Qb,Qe,Qg,Qs,Zi,QhO,V1,VH,Quj,QuQ,Qr],[12,WUi,Woj,105522032,62421576,Z3o,Qs6,240,X6f,Z3o,1000177,41896912,103954716,ZO0,W5K,WnS,Z5s]⟩,⟨[Yb,Qc,W2,Qa,Qb,Qe,Qg,Qs,Zi,Qq,QhO,V1,VH,Quj,QuQ,QeS,Qbm],[12,WUi,Woj,40687812,Qs6,240,X6f,Z3o,1000177,211050832,63632932,147426756,ZO0,W5K,WnS,Z79,83788268]⟩,⟨[Yb,W2,Qh,Qa,Qb,Qf,Qe,Qi,Qs,Qt,QV,Zi,V1,Qq5,Qgf,Qai,Wqk],[20,WDz,Q8K,W5e,W7i,Wwh,400,WAv,QbE,Wpl,Q5B,17518705,(XOt),(-87451804),(-3017960),Wu5,W5p]⟩,⟨[Yb,Qh,Qa,Qb,Qf,Qe,Qi,Qs,Qt,QV,Zi,V1,Qq5,Qgf,Qai,WjN,Qd],[20,Q8K,W5e,W7i,Wwh,400,WAv,QbE,Wpl,Q5B,8994998,(XOt),(-87451804),(-3017960),Wu5,W5p,WDz]⟩,⟨[Yb,W2,Qh,Qa,QR,Qb,Qe,QV,Zi,QhO,V1,Qq5,Qgf,Qai,Qlj,Qr,X7],[12,Woj,105522032,62421576,7245340,Qs6,240,14490680,806765,41896912,103954716,81599036,(-1810776),WnS,W5K,280348420,Vk]⟩,⟨[Yb,W2,Qa,QR,Qb,Qe,Qg,Qs,Zi,QhO,V1,Qq5,Qgf,Qai,Qlj,Qr,QdA],[36,11783088,81742696,170730092,564327900,720,179934791940,65208060,2420295,20168704,100820084,244797108,(-5432328),9125964,48288681,673473236,211044064]⟩,⟨[Yb,W2,Qh,Qa,Qb,Qe,Qg,Qs,Zi,QhO,V1,Qq5,Qgf,Qai,Qlj,Qr,.le WkU QsX],[12,Woj,69295332,84157596,Qs6,240,X6f,Z3o,806765,Z6C,89464036,81599036,(-1810776),WnS,W5K,Z5s,14490680]⟩,⟨[Yb,W2,Qh,Qp,Qb,Qe,Qg,Qs,Zi,QhO,V1,Qq5,Qgf,Qai,Qlj,Qr,QeS],[12,Woj,40313972,2786484,Qs6,240,X6f,Z3o,806765,63632932,147426756,81599036,(-1810776),WnS,W5K,292052616,Z79]⟩,⟨[Yb,W2,Qh,Qa,Qb,Qe,Qg,V1,QA,Qq5,Qgf,Qai,QY,X4,QD,.le (.mul 4 WQj) QUA,Wxy],[3,981924,69047190,36810440,47027325,60,VD,(-325186),10217638,9668941,(-452694),760497,32839223,15771041,10868010,W5K,22601297]⟩]
private theorem Us:FQ.allOk 16 UR=true:=by decide +kernel
private abbrev US:List FQ.C:=[⟨[Yb,W2,Qh,Qa,Qb,Qe,Qg,V1,QA,Qq5,Qgf,Qai,Qlj,QY,X4,QD,QH3],[12,Woj,147418944,104318488,Qs6,240,Vk,20160892,Wwh,81599036,(-1810776),WnS,W5K,(-40336196),20160892,Z79,806765]⟩,⟨[Yb,W2,Qa,Qb,Qe,Qg,Zi,Qq,V1,Qq5,Qgf,Qai,Qlj,QY,X4,QD,.le (.mul 2 (.add (.neg QFe) Q1)) WRP],[4,Zjp,97358280,Qmy,80,ZP,56131471,34654176,Z6C,(-731596),(-603592),Zh3,5365409,63625524,Z6C,14490680,Wwh]⟩,⟨[Yb,W2,Qh,Qa,Qb,Qf,Qe,Qi,Qs,Qt,QV,Qc9,Zi,V1,QhZ,Qai,WFy],[20,WDz,Q8K,W5e,W7i,Wwh,400,WAv,QbE,Wpl,Q5B,WK2,11533347,(XOt),(-87451804),Wu5,W5p]⟩,⟨[Yb,Qh,Qa,Qb,Qf,Qe,Qi,Qs,Qc9,Zi,ZB,V1,QA,QhZ,Qai,Qne,Qd],[16,196548984,132368618,230634694,20158490,320,159942037280,WZx,2414368,2407712,9608,(-9608),78111602,55017120,4055984,(-11377587),5236928]⟩,⟨[Yb,W2,Qh,Qa,Qb,Qf,Qe,Qi,Qs,Qt,QV,Zi,V1,QA,QEZ,QIc,Qai],[2,654616,ZGv,15597945,25986141,5365409,40,20007927178,VO,3791328,3793730,656062,(-3793730),5023289,406122,301796,506998]⟩]
private theorem UG:FQ.allOk 16 US=true:=by decide +kernel
private abbrev UT:List FQ.C:=[⟨[Yb,Qc,Qh,Qa,Qb,Qf,Qe,Qi,Qs,Qt,QV,Zi,QcW,QU,Qd,Wbq,Q2y,QLt],[20,WK2,Q8K,115793138,259861410,53654090,400,WAv,QbE,Wpl,Q5B,39553041,ZO8,30139734,WDz,19530903,Wu5,19530903]⟩,⟨[Yb,Qc,Qh,Qa,Qb,Qf,Qe,Qi,Qs,Qt,QV,Zi,QcW,QU,Wqy,Qyo,Q2D,QLt],[20,WK2,Q8K,115793138,259861410,53654090,400,WAv,QbE,Wpl,Q5B,68604318,ZO8,30139734,19530903,WDz,Wu5,19530903]⟩,⟨[Yb,Qc,Qh,Qa,Qb,Qf,Qe,Qi,Qs,Qt,QV,Zi,QcW,QU,QNp,Zez,QqL,QLt],[20,WK2,Q8K,115793138,259861410,53654090,400,WAv,QbE,Wpl,Q5B,84563275,ZO8,30139734,WDz,12984743,Wu5,19530903]⟩,⟨[Yb,Qh,Qa,Qb,Qf,Qe,Qi,Qs,Qt,QV,Qc9,Zi,QU,Qd,QNp,QH6,ZuH,QLt],[20,Q8K,115793138,259861410,53654090,400,WAv,QbE,Wpl,Q5B,WK2,152354745,30139734,2225197,4320963,87451804,Wu5,19530903]⟩]
private theorem Uw:FQ.allOk 17 UT=true:=by decide +kernel
end ProximityPrize.SubmissionBinaryLower
namespace ProximityPrize.SubmissionBinaryLower.ube.ubf
set_option autoImplicit false
set_option maxHeartbeats 70000000
set_option maxRecDepth 7200
theorem uD0U {P:ℤ} (hp0:128≤P):Rules53 .g P ⟨31351801,15676026,-24569925,5365409,6920154,-12284962,-3297484,0,150898,50,0,5000000000,-3590669,20,327308,0,253499⟩:=by
 constructor
 ·intro k r e w a H c b v i p T u z L xT yT h lev hb0 hz cost
  have hmin:128≤H:=by unfold ubJ at lev;split at lev<;>omega
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have h4:4∣k-r+w:=by have :=dvd_trans h.hd hb0;omega
  have hwke:2∣k+w-e:=by have:=h.q.hp;omega
  obtain ⟨ez,ezr,erz,kz,kwz,az,ar⟩:=h.noG hz
  change Zero45 _ _ _ _ _ at cost
  rcases cost with ⟨S,U,c0,f3⟩|⟨S,U⟩|⟨S,U⟩|⟨S,U⟩|⟨S,U⟩;exact jnp13 UM 0 h.q.hc h.q.hi h.q.hv.1 h.bi h.cz un ut ezr erz kz S U f3;exact jnp14 UI 0 h.q.hc h.q.hL h.q.he.1 h.q.hi h.q.hr h.bi h.cz un ut hmin ezr erz S U;exact jnp14 UI 1 h.q.hc h.q.hL h.q.he.1 h.q.hi h.bi h.cz un ut hmin ezr erz hz.hw S U;exact jnp14 UI 2 h.q.hc h.q.hL h.q.he.1 h.q.hi h.bi h.cz un ut hmin ezr erz hz.hw S U;exact jnp14 UI 3 h.q.hc h.q.hL h.q.hi h.bi h.so h.cz un ut hmin ez kz kwz S U
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hb0 hg ie hw hf hp cost
  have hmin:128≤H:=by unfold ubJ at lev;split at lev<;>omega
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have k5:=h.q.he.2
  have k6:=h.q.hi
  have k7:=h.bi
  have k8:=h.cz
  have k9:=h.q.hL
  have l0:=h.so
  have l1:=h.q.hc
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have h4:4∣k-r+w:=by have :=dvd_trans h.hd hb0;omega
  have hwke:2∣k+w-e:=by have:=h.q.hp;omega
  obtain ⟨ef,gr,her,lf⟩:=h.outside hg hw hf
  obtain ⟨cost,more⟩:=cost
  rcases cost with ⟨S,U⟩|⟨S,U⟩|⟨S,U,c0⟩|⟨S,U,c0⟩|⟨S,U⟩;rcases hf with D|D;exact jnp15 UA 0 l1 k9 k5 k6 h.q.hK k7 l0 k8 un ut uv hmin hg U D;exact jnp16 Ut 0 l1 k9 k5 k6 h.q.hK k7 l0 k8 un ut uv av hmin hg U D;rcases hf with D|D;exact jnp15 UA 1 l1 k9 k5 k6 k7 l0 k8 un ut uv hmin hg S U D;rcases h.far1 hg more S with I|I;obtain W|W:=ubV hwke (by decide) 86;rcases h.vCases with Q|⟨Q,e8,h5,h6,k1,k2⟩;exact jnp16 Ut 1 l1 k9 k5 k6 h.q.ha k7 l0 k8 un ut hmin hg S U D Q;exact jLb fun A=>FQ.f7 UC 0 k5 hmin hg S D W e8 h6;obtain Q|Q:=h.byH74 8;rcases h.bucket hg with V|⟨V,b3⟩|⟨V,b3⟩|⟨V,b3⟩;exact jnp15 UA 2 l1 k9 k5 k6 k7 l0 k8 un ut uv S U W Q V;exact jnp16 Ut 2 k9 k5 k6 k7 l0 k8 un ut uv av hmin S U D V b3;exact jnp16 Ut 3 k9 k5 k6 k7 l0 k8 un ut uv av hmin S U D V b3;exact jnp16 Us 0 k9 k5 k6 k7 l0 k8 un ut uv av hmin S U D V b3;obtain V|V:=h.byR74 79;exact jnp16 Us 1 l1 k9 k5 k6 k7 l0 k8 un ut av hg S U D Q V;obtain B|B:=h.byH74 9;exact jnp16 Us 2 k9 k5 k6 k7 l0 k8 un ut uv av cm S U D V B;obtain l|l:=step53 r 177;exact jnp16 Us 3 l1 k9 k5 k6 k7 l0 k8 un ut av hg S U D B l;obtain j|j:=h.byH74 10;exact jnp16 Us 4 k9 k5 k6 k7 l0 k8 un ut uv av cm S U D l j;exact jnp16 Us 5 l1 k9 k5 k6 k7 l0 k8 un ut uv av hg S U D j;exact jnp16 Us 6 k9 k5 k6 k7 l0 k8 un ut uv av cm hmin S U D I;rcases hp with D|⟨D,K⟩|D;exact jLb fun A=>FQ.f4 UL 0 hmin S D;exact jnp15 UA 3 k5 k6 k7 l0 k8 un ut uv cm hmin gr her S c0 K;exact jnp15 UA 4 k9 k5 k6 k7 k8 un ut uv cm hmin gr her hw c0 D;exact jnp15 UA 5 k9 k5 k6 k7 k8 un ut uv cm hmin gr her hw S c0;exact jnp15 UA 6 k9 k5 k6 k7 k8 un ut uv cm hmin gr her hw S U
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hg ie hk hs hv hL hX cost
  have hmin:128≤H:=by unfold ubJ at lev;split at lev<;>omega
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have k5:=h.q.he.2
  have k6:=h.cz
  have k7:=h.q.hi
  have k8:=h.bi
  have k9:=h.q.hc
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have rv:2*v≤r:=h.twoV73 hv
  obtain ⟨M,nu,lmu,xmu,nuq,rest,eqn⟩:=cost
  obtain F|F:=h.step hg
  ·specialize eqn F
   simp only[Mode53.spec,ubL,ubM] at eqn
   rcases eqn with ⟨J,O⟩|⟨J,O,N,a9⟩|⟨J,O,N,a9⟩|⟨J,O,N⟩
   ·rcases nu with D|D;exact jnp17 Uw 0 k9 k5 k7 k8 h.so k6 un ut uv av hmin hg hs hL J O D;exact jnp16 Us 7 k9 k5 k7 k8 h.so k6 un ut uv hmin hg hk hL J O D
   ·rcases nu with D|D;exact jnp17 Uw 1 k9 k5 k7 k8 h.so k6 un ut uv av hmin hg hs J O a9 D;exact jnp16 Us 8 k9 k5 k7 k8 h.so k6 un ut uv hmin hg hk J O a9 D
   ·rcases nu with D|D;exact jnp17 Uw 2 k9 k5 k7 k8 h.so k6 un ut uv av hmin hg hs lmu J a9 D;exact jnp16 Us 9 k9 k5 k7 k8 h.so k6 un ut uv hmin hg hk lmu J a9 D
   ·rcases h.vCases with D|⟨D,K,o,b1,c7,h7⟩
    ·obtain I|I:=step53 w 0;exact jnp15 UA 7 k9 k7 h.q.hr k8 k6 re un ut hmin hk F J N D I;obtain W|W:=step53 k 0;obtain Q|Q:=step53 b 0;exact jnp15 UA 8 k9 k5 h.q.hv.1 h.so k6 un ut hmin hs F J N I W Q;exact jnp15 UA 9 k9 k5 k8 h.so k6 re un ut hmin hk F J N D Q;exact jnp15 UA 10 k9 k5 k7 k8 k6 un ut hmin hk F J N D I W
    ·have vr:=hv D
     obtain I|I:=h.byR74 0;exact jLb fun A=>FQ.f2 UK 0 k5 vr I;obtain W|W:=step53 k 2;exact jLb fun A=>FQ.f6 Uz 1 k7 ie hk D b1 I W;exact jnp15 UA 11 k9 k5 k7 k8 k6 h.pay.pole.1 hmin hk F J N D h7 I W
  ·have y:=rest (by omega)
   simp only[Mode53.spec,ubL,ubM] at y
   rcases nu with D|D;exact jnp17 Uw 3 k5 k7 k8 h.so k6 un ut uv av cm hmin hs hL lmu F y D;exact jnp16 Us 10 k5 k7 k8 h.so k6 un ut uv cm hmin hs rv lmu F y D
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hb0 high cost
  have hmin:128≤H:=by unfold ubJ at lev;split at lev<;>omega
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have k5:=h.q.hi
  have k6:=h.cz
  have k7:=h.bi
  have k8:=h.q.he.2
  have k9:=h.q.hL
  have l0:=h.q.hc
  have l1:=h.pay.pole.1
  have l2:=h.so
  have l3:=h.q.ha
  have l4:=h.q.hv.2
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have h4:4∣k-r+w:=by have :=dvd_trans h.hd hb0;omega
  have hwke:2∣k+w-e:=by have:=h.q.hp;omega
  have hg:=high.hi
  have ie:=high.src
  have hw:r+1≤w:=high.hw
  obtain ⟨lm,la,lb⟩:=h.peak high
  have g4:16∣G:=dvd_trans h.hd h.hg
  have hgap:4∣w-r-a+2*e:=by have:=h.q.hp;have:=high.eq;omega
  have htri:2∣3*r-2*G-e:=by have:=h.q.hp;omega
  have hkpe:4∣k+a+2*e:=by omega
  have hgre:2∣w-2*r-a+3*e:=by have:=h.q.hp;omega
  have hrp:2∣r-G-e:=by have:=h.q.hp;omega
  obtain ⟨rest,hb2,hb3,one,se⟩:=cost
  rcases h.bucket hg with F|⟨F,a0⟩|⟨F,a0⟩|⟨F,a0⟩
  ·specialize one F
   simp only[Main,Mode53.spec,ubL,ubM] at one
   rcases one with ⟨J,O,N,a9⟩|⟨J,O,N⟩|⟨J,O,N⟩|⟨J,O⟩|⟨J,O,N,a9⟩|⟨J,O,N⟩|⟨J,O,N,_⟩|⟨J,O⟩
   ·exact jLb fun A=>FQ.f9 UE 0 h.q.hv.1 l4 l3 h.b0 l2 hmin hg hw high.eq J
   ·exact jLb fun A=>FQ.f9 UE 1 h.q.hv.1 l4 l3 h.b0 l2 hmin hg hw high.eq J
   ·exact jnp16 Us 11 l0 k8 h.q.hv.1 l4 l2 k6 un ut hmin hg la hw high.eq J O N
   ·obtain D|D:=ubV hgre (by decide) (-46);obtain I|I:=h.byH74 8;exact jnp16 Us 12 l0 k9 k8 k5 k7 l2 k6 un ut uv high.eq F J O D I;exact jnp16 Us 13 l0 k9 k8 k5 k7 l2 k6 un ut uv av hg high.eq J O I;exact jnp16 Us 14 l0 k9 k8 k5 k7 k6 un ut av hmin hg la high.eq J O D
   ·exact jnp16 Us 15 l0 k8 k5 k7 l2 k6 un ut uv av hmin hg high.eq J O a9
   ·exact jnp16 Us 16 l0 k9 k8 k5 k7 l2 k6 un ut uv av hmin hg high.eq J N
   ·rcases h.ubv high with ⟨D,K⟩|⟨D,K,o,b1⟩|⟨D,K,o,b1⟩|⟨D,K,o,b1,c7⟩|⟨D,K,o,b1,c7⟩;exact jnp15 UA 12 l0 k8 k5 l4 k7 k6 uv hmin high.w2 high.w5 F J O N D;rcases h.vCases with I|⟨I,s,b7,b8,b6,a5⟩;exact jnp16 Us 17 l0 k5 l3 k7 k6 l1 ut hmin lm high.eq F J O N o I;exact jnp16 Us 18 l0 k8 k5 k7 k6 l1 hmin high.eq high.w2 F J O N I s a5;rcases h.vCases with I|⟨I,s,b7,b8,b6,a5⟩;exact jnp16 Us 19 l0 k8 k5 l3 k7 k6 l1 ut hmin lm high.eq F J O N I;exact jLb fun A=>FQ.f6 Uz 0 k8 k5 high.w2 o I s;exact jnp16 Us 20 l0 k5 k7 k6 l1 ut hmin ie lm high.eq F J O N K o;exact jnp16 Us 20 l0 k5 k7 k6 l1 ut hmin ie lm high.eq F J O N K o
   ·rcases se F J with ⟨eq7,y7⟩|ge8
    ·try simp only at y7
     rcases h.ubv high with ⟨D,K⟩|⟨D,K,o,b1⟩|⟨D,K,o,b1⟩|⟨D,K,o,b1,c7⟩|⟨D,K,o,b1,c7⟩;exact jnp15 UA 13 l0 k9 k8 k5 l4 k7 k6 uv hmin high.w2 high.w5 F J y7 D;rcases h.vCases with I|⟨I,s,b7,b8,b6,a5⟩;exact jnp16 Us 21 l0 k9 k5 l3 k7 k6 l1 ut hmin lm high.eq F J y7 o I;exact jnp16 Us 22 l0 k9 k8 k5 k7 k6 l1 hmin high.eq high.w2 F J y7 I s a5;rcases h.vCases with I|⟨I,s,b7,b8,b6,a5⟩;exact jnp16 Us 23 l0 k9 k8 k5 l3 k7 k6 l1 ut hmin lm high.eq F J y7 I;exact jLb fun A=>FQ.f6 Uz 0 k8 k5 high.w2 o I s;exact jnp16 Us 24 l0 k9 k5 k7 k6 l1 ut hmin ie lm high.eq F J y7 K o;exact jnp16 Us 24 l0 k9 k5 k7 k6 l1 ut hmin ie lm high.eq F J y7 K o
    ·exact jnp15 UA 14 l0 k9 k8 k5 k7 k6 un ut uv hmin high.w2 high.w5 F O ge8
  ·have y:=rest (by omega)
   simp only[Mode53.spec,ubL,ubM] at y
   rcases hb2 F with D|⟨D,K⟩|D;exact jnp16 Us 25 k9 k8 k5 k7 l2 k6 un ut uv av hmin high.eq F a0 y D;exact jnp16 Us 26 k8 k5 k7 l2 k6 un ut uv av hmin high.eq F a0 y D K;rcases h.vCases with I|⟨I,s,b7,b8,b6,a5⟩;rcases h.ubv high with ⟨W,a3⟩|⟨W,a3,c1,d0⟩|⟨W,a3,c1,d0⟩|⟨W,a3,c1,d0,f5⟩|⟨W,a3,c1,d0,f5⟩;exact jnp16 Us 27 k9 k8 k5 l3 k7 k6 av hmin lm high.eq F a0 y D I W;exact jnp16 Us 28 k9 k5 l3 k7 k6 l1 ut hmin lm high.eq F a0 y D I c1;obtain Q|Q:=ubV hgre (by decide) 1;exact jnp16 Us 29 k9 k8 k5 k7 k6 l1 ut hmin lm high.eq F a0 y D I Q;exact jLb fun A=>FQ.f7 UC 1 k8 l3 lm high.eq high.w2 a3 Q;exact jnp16 Us 30 k9 k8 l4 k7 k6 l1 ut hmin lm high.eq F a0 y D I a3;exact jnp16 Us 30 k9 k8 l4 k7 k6 l1 ut hmin lm high.eq F a0 y D I a3;rcases h.ubv high with ⟨W,a3⟩|⟨W,a3,c1,d0⟩|⟨W,a3,c1,d0⟩|⟨W,a3,c1,d0,f5⟩|⟨W,a3,c1,d0,f5⟩;exact jLb fun A=>FQ.f1 UF 0 b6 W;obtain Q|Q:=ubV hrp (by decide) (-43);obtain V|V:=h.byH74 8;exact jLb fun A=>FQ.f8 UD 0 k8 l4 high.eq high.w2 F I s Q V;obtain B|B:=ubV hkpe (by decide) 52;exact jLb fun A=>FQ.f9 UE 2 k5 ie high.eq high.w2 F D I s V B;obtain l|l:=h.byH74 9;exact jnp16 Us 31 k9 k8 k5 k7 k6 l1 high.eq high.w2 F a0 y I s a5 B l;exact jnp16 UG 0 k9 k8 k5 k7 k6 l1 high.eq high.w2 F a0 y D I s a5 l;exact jnp16 UG 1 k9 k5 k7 k6 l1 hmin ie high.eq F a0 y D I s a5 Q;exact jLb fun A=>FQ.f6 Uz 2 k8 k5 high.w2 I s c1;exact jLb fun A=>FQ.f6 Uz 3 ie high.w2 I s a3;exact jLb fun A=>FQ.f6 Uz 3 ie high.w2 I s a3
  ·have y:=rest (by omega)
   simp only[Mode53.spec,ubL,ubM] at y
   rcases hb3 F with D|⟨D,K,o⟩|D;exact jnp16 UG 2 k9 k8 k5 k7 l2 k6 un ut uv av cm hmin high.eq F y D;exact jnp16 UG 3 k8 k5 k7 l2 k6 un ut cm hmin la high.eq high.w2 F y D K;exact jnp15 UA 15 k9 k8 k5 k7 k6 un ut uv cm hmin high.w2 high.w5 F y D
  ·have y:=rest (by omega)
   simp only[Mode53.spec,ubL,ubM] at y
   exact jnp16 UG 4 k9 k8 k5 k7 l2 k6 un ut uv av hmin high.eq high.w2 F a0 y
end ProximityPrize.SubmissionBinaryLower.ube.ubf
end
section
open ProximityPrize.SubmissionBinaryLower.uiD
section ProofsCompactGate64b71
namespace ProximityPrize.SubmissionBinaryLower
section
set_option maxHeartbeats 70000000
set_option maxRecDepth 8000
private def Yf:FQ.R:=.lt (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add ZTf (.mul 13077904 QH)) (.mul 36938096 WD)) XJx) (.mul (-16088039) WO)) (.mul 5399506 QQ)) ZVH) (.mul 60427028 Q4)) QUE) (.mul 1513831 QP)) (.mul 1043618 QK)) Qn
private def Yc:FQ.R:=.lt (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add ZTf (.mul 13077904 QH)) (.mul 36938096 WD)) XJx) (.mul (-16088039) WO)) (.mul 5399506 QQ)) (.mul 66301602 QF)) ZVH) (.mul 60427028 Q4)) (.mul (-13928056) QS)) QSl) (.mul 1513831 QK)) (.mul 1043618 QT)) Qn
private abbrev YY:List FQ.C:=[⟨[Zh,Vi],[1,1]⟩]
private theorem Yz:FQ.allOk 1 YY=true:=by decide +kernel
private abbrev YZ:List FQ.C:=[⟨[QoM,QoV],[1,1]⟩]
private theorem YA:FQ.allOk 3 YZ=true:=by decide +kernel
private abbrev Y0:List FQ.C:=[⟨[W9,Qk,Qlb,Qla,ZH,Vd],[2,1,1,1,-3,1]⟩]
private theorem Y8:FQ.allOk 6 Y0=true:=by decide +kernel
private abbrev Y1:List FQ.C:=[⟨[Qa,Qk,Qub,WOR,.eq Zgp QAj,.le XgB QF,QrD,QD],[28,4,4,12,-1,4,12,12]⟩,⟨[Qa,Xn,Qj,Qli,Q5U,Q5R,Q6d,QZ2],[3,3,5,6,1,-1,1,9]⟩,⟨[W9,QsL,Qli,WeR,WfK,QLC,QY,Vd],[3,1,2,-1,1,3,-5,-1]⟩]
private theorem YF:FQ.allOk 7 Y1=true:=by decide +kernel
private abbrev Y2:List FQ.C:=[⟨[Qa,Xn,Qj,Wz,QaN,QdO,Qec,QbG,QHI],[14,6,1,2,2,2,5,-1,1]⟩,⟨[Qa,Xn,Qj,Wz,QaN,QdO,Qec,QbG,QHJ],[14,6,1,2,2,2,5,-1,1]⟩,⟨[Qa,Xn,Qj,Wz,QaN,QdO,QbG,VrE,.le QW (.k 37)],[56,24,4,8,8,8,-4,-1,20]⟩,⟨[Qa,Xn,Qj,Wz,QaN,QdO,QbG,WjP,WkN],[14,6,6,2,2,12,-6,1,10]⟩,⟨[W9,Qxi,QyY,Qxf,XeW,QHZ,XN,Zwd],[14,4,12,8,3,6,6,12]⟩]
private theorem YB:FQ.allOk 8 Y2=true:=by decide +kernel
private abbrev Y3:List FQ.C:=[⟨[Yf,Qc,Qa,Qb,Qd,Qg,Qe,Qi,Wm,Qz,Qu,WQ,Wr,Ql,Qv],[2,QAq,30400477,Qjs,200,QoE,120854056,2849023,38787091,2881023,58331886,32000,-26123808,QC9,QCZ]⟩,⟨[Yf,Qc,ZE,Qo,Qj,Qw,Qb,Qd,Qe,Qm,QaR,QC,Qu,QeD,Qdq],[2,QAq,QC9,55870668,128160376,5316474,Qjs,200,81812179,24488421,606394,61155142,94715526,12602892,QCZ]⟩,⟨[Yf,Qc,ZE,Qh,Qa,Qb,Qd,Qg,Qe,Qm,QC,WY,WQ,QeM,Qaw],[2,QAq,QC9,94237954,33281500,Qjs,200,QoE,QxO,QQq,5762046,58331886,Zpo,12207340,QCZ]⟩]
private theorem YG:FQ.allOk 14 Y3=true:=by decide +kernel
private abbrev Y4:List FQ.C:=[⟨[Yf,Qc,ZE,Qo,Qj,Qb,Qd,Qg,Qe,Qm,QC,Qu,Qkw,QZ,WF,QgX],[2,QAq,QC9,1015015396,1238571977,Qjs,200,QoE,QxO,QQq,827332883,266832456,QQq,-48239066,QCZ,QQq]⟩,⟨[Yf,Qc,ZE,Qo,Qj,Qp,QB,Qb,Qd,Wy,Qz,Qu,QZ,WF,W8,QjU],[1,5399506,1513831,40947595,133697938,19965676,2402064,QGZ,100,2145891,2658237,83741403,-12365386,1043618,44054390,909591]⟩,⟨[Yf,Qc,ZE,Qo,Qj,QB,Qb,Qd,Wy,QC,Qz,Qu,QZ,WF,W8,QjU],[1,5399506,1513831,60913271,133697938,2402064,QGZ,100,2145891,19965676,2658237,83741403,-12365386,1043618,44054390,909591]⟩,⟨[Yf,Qc,ZE,Qa,Qb,Qd,ZR,Qe,Qi,Qt,QC,Qz,QZ,WF,Qe3,Qlc],[4,Xr8,6055324,117993864,QvH,400,171239232,241708112,14531936,3898988,146919472,47016588,-72563547,4174472,1212788,189431052]⟩,⟨[Yf,Qc,ZE,Qo,Qa,Qj,Qw,Qb,Qd,ZR,Qe,Qm,Qu,QZ,WF,QxB],[2,QAq,QC9,17455301,3729016,85197054,5316474,Qjs,200,QvN,QxO,QQq,112907346,WR1,QCZ,909591]⟩,⟨[Yf,Qc,ZE,Qo,Qa,Qw,Qb,Qd,ZR,Qe,Qm,Qu,WJ,QZ,WF,QGl],[2,QAq,QC9,15788369,3729016,5316474,Qjs,200,QvN,QxO,QQq,70308819,42598527,WR1,QCZ,909591]⟩,⟨[Yf,Qc,ZE,Qo,Qa,Qj,Qw,Qb,Qd,ZR,Qe,Qm,Qu,QZ,WF,QJu],[2,QAq,QC9,3811436,3729016,30621594,23508294,Qjs,200,QvN,QxO,QQq,76523706,WR1,QCZ,909591]⟩,⟨[Yf,Qc,ZE,Qo,Qa,Qj,Qw,Qb,Qd,Qe,Qm,Qu,QZ,WF,QkF,Qxo],[4,Xr8,6055324,3074917,25649852,61243188,65208408,QvH,400,ZlI,Zpo,153047412,-31269724,4174472,909591,909591]⟩,⟨[Yf,Qc,ZE,Qo,Qa,Qj,Qw,Qb,Qd,ZR,Qe,Qm,Qu,QZ,WF,QHY],[4,Xr8,6055324,13686812,7458032,61243188,47016588,QvH,400,QNO,ZlI,Zpo,153047412,-31269724,4174472,303197]⟩,⟨[Yf,Qc,ZE,Qo,Qa,Qj,Qw,Qb,Qd,ZR,Qe,Qm,Qu,QZ,WF,QHX],[8,43196048,12110648,51629384,14916064,170997896,94033176,Wl1,800,QNO,X2E,83400228,330350584,-62539448,8348944,303197]⟩,⟨[Yf,Qc,ZE,Qo,Qa,Qj,Qw,Qb,Qd,Qe,Qm,Qu,QZ,WF,QPE,QGl],[2,QAq,QC9,58386896,12824926,85197054,5316474,Qjs,200,QxO,QQq,112907346,WR1,QCZ,QvN,909591]⟩,⟨[Yf,Qc,ZE,Qo,Qa,Qj,Qw,Qb,Qd,Qe,Qm,Qu,QZ,WF,QPE,QJu],[2,QAq,QC9,3811436,12824926,30621594,23508294,Qjs,200,QxO,QQq,76523706,WR1,QCZ,QvN,909591]⟩,⟨[Yf,Qc,ZE,Qo,Qa,Qj,Qw,Qb,Qd,Qe,Qm,Qu,QZ,WF,QPE,QHY],[4,Xr8,6055324,13686812,19585912,61243188,47016588,QvH,400,ZlI,Zpo,153047412,-31269724,4174472,QNO,303197]⟩,⟨[Yf,Qc,ZE,Qo,Qa,Qj,Qw,Qb,Qd,Qe,Qm,Qu,QZ,WF,QPE,QHX],[8,43196048,12110648,51629384,27043944,170997896,94033176,Wl1,800,X2E,83400228,330350584,-62539448,8348944,QNO,303197]⟩,⟨[Yf,Qc,ZE,Qj,QB,Qb,Qd,Qe,Q6,Qm,Wm,Qu,QZ,WF,Qf7,QxA],[2,QAq,QC9,48941414,64000,Qjs,200,101836507,6103413,19017549,3665016,85683616,WR1,QCZ,Xoc,909591]⟩,⟨[Yf,Qc,ZE,Qo,Qa,Qj,Qw,Qb,Qd,ZR,Qe,Qm,Qu,QZ,WF,QGl],[2,QAq,QC9,58386896,3729016,85197054,5316474,Qjs,200,QvN,QxO,QQq,112907346,WR1,QCZ,909591]⟩,⟨[Yf,Qc,ZE,Qo,Qa,Qj,Qw,Qb,Qd,Qe,Qm,Qu,QZ,WF,Qc2,Qxo],[22,118789132,33304282,192008311,68306906,482372094,258591234,30000014,2200,1100043989,229350627,914528046,-171983482,22959596,Q8S,ZNW]⟩,⟨[Yf,Qc,ZE,Qo,Qa,Qj,Qw,Qb,Qd,Qe,Qm,Qu,QZ,WF,QhI,Qxo],[20,107990120,30276620,188196875,37290160,488134140,235082940,27272740,2000,1000039990,208500570,856196160,-156348620,20872360,Q8S,6367137]⟩,⟨[Yf,Qc,ZE,Qo,Qj,Qp,QB,Qb,Qd,Wy,Qz,Qu,Vh,Qe1,W8,QjU],[1,5399506,1513831,40947595,133697938,19965676,2402064,QGZ,100,2145891,2658237,83741403,-12365386,1043618,44054390,909591]⟩,⟨[Yf,Qc,ZE,Qa,Qb,Qd,ZR,Qe,Qm,Qt,QaR,QC,Qz,Vh,Qe1,Qlc],[4,Xr8,6055324,67056768,QvH,400,189431052,191366650,21234550,34218688,1212788,189367052,10632948,-72563547,4174472,189431052]⟩,⟨[Yf,Qc,ZE,Qo,Qa,Qj,Qw,Qb,Qd,ZR,Qe,Qm,Qu,Vh,Qe1,QxB],[2,QAq,QC9,17455301,3729016,85197054,5316474,Qjs,200,QvN,QxO,QQq,112907346,WR1,QCZ,909591]⟩,⟨[Yf,Qc,ZE,Qh,Qa,Qj,Qb,Qd,ZR,Qe,Qi,Qz,Qu,Vh,Qe1,QkF],[2,QAq,QC9,Xoc,21920836,41254542,Qjs,200,WKB,120854056,Zpo,Zpo,40140066,WR1,QCZ,909591]⟩,⟨[Yf,Qc,ZE,Qj,QB,Qb,Qd,Qe,Q6,Qm,Wm,Qu,Vh,Qe1,Qf7,QxA],[2,QAq,QC9,48941414,64000,Qjs,200,101836507,6103413,19017549,3665016,85683616,WR1,QCZ,Xoc,909591]⟩,⟨[Yf,Qc,ZE,Qh,Qa,Qb,Qd,ZR,Qe,Qi,QC,Qz,Qu,Vh,Qe1,Qc2],[2,QAq,QC9,290947,80721304,Qjs,200,72767280,120854056,5316474,67896378,23508294,3756426,WR1,QCZ,909591]⟩,⟨[Yf,Qc,ZE,Qh,Qa,Qb,Qd,ZR,Qe,Qi,QC,Qz,Qu,Vh,Qe1,QhI],[2,QAq,QC9,18482767,35241754,Qjs,200,63671370,120854056,5316474,31512738,23508294,21948246,WR1,QCZ,909591]⟩,⟨[Yc,Wc,Qa,Qp,Qk,Qf,Ql,Qg,Qe,Qm,WK,Zq,Wu,Qq,Qhk,Xi],[2,QC9,117026316,61305630,4401972,7129246,200,QoE,118476073,2377983,36944148,QAq,80601620,32603204,QCZ,48829360]⟩,⟨[Yc,Qa,Qk,Qf,Ql,Qg,Qe,Qm,Zq,Wu,Qq,VW,Qbs,QZ,QaU,Qv],[2,116596812,16716688,19443962,200,QoE,QxO,QQq,QAq,32040210,44649970,49097310,12046766,3183029,QCZ,QC9]⟩,⟨[Yc,Wc,Qa,Qp,Qk,Qf,Ql,Qg,Qe,Qm,Zq,Qq,VW,QZ,QaU,QaM],[2,QC9,116596812,12046766,16716688,19443962,200,QoE,QxO,QQq,QAq,32603204,61144076,3183029,QCZ,44086976]⟩,⟨[Yc,Wc,Qa,Qk,Ql,Qg,Qe,Qm,Zq,Wu,Qq,XY,VW,Qbs,QeP,QIe],[8,12110648,544163096,47422790,800,ZNW,X2E,83400228,43196048,89272916,256375728,58331886,157501316,67631026,22036697,8348944]⟩,⟨[Yc,Qc,Qo,Qa,Qw,XQ,Qb,Ql,Qg,Qe,Qm,QU,Ww,Wn,QCs,QjY],[2,QAq,32603204,69219568,6124331,6538952,Qjs,200,QoE,QxO,QQq,6366058,48480793,27856112,QC9,QCZ]⟩,⟨[Yc,Qc,Wc,Qj,Qk,Qf,Ql,Qg,Qi,Qm,Wn,Qeb,W1,QM3,QrD,Z4],[12,64794072,18165972,307674916,244193812,260557456,1200,W4e,1200047988,725124336,167136672,-16875247,12523416,510758140,431681052,195619224]⟩,⟨[Yc,Qc,Wc,Qo,Qa,Qb,Ql,Qg,Qe,Qm,Wn,Qeb,W1,QM3,Qr,QDG],[4,Xr8,6055324,65206408,255102908,QvH,400,W9r,ZlI,Zpo,55712224,16088039,4174472,83400228,ZmE,116663772]⟩]
private theorem Yp:FQ.allOk 15 Y4=true:=by decide +kernel
private abbrev Y5:List FQ.C:=[⟨[Yc,Qc,Qo,Qa,Qk,Qf,Ql,Qg,Qe,Qm,Qq,Wn,Qcv,Qv,QbM,QfG],[2,QAq,49097310,116596812,16716688,19443962,200,QoE,QxO,QQq,44649970,27856112,3183029,QC9,QCZ,61144076]⟩]
private theorem Y9:FQ.allOk 15 Y5=true:=by decide +kernel
private abbrev Y6:List FQ.C:=[⟨[Yc,Wc,Qo,Qa,Qj,QR,Qk,Qf,Ql,Qg,Qe,Qm,Zq,Wu,V9,Qhk,Qxn],[10,Xpf,Z02,XUB,21326454,183432228,144727516,158363886,1000,QvN,500019995,104250285,ZLY,281578956,15178643,ZXl,183432228]⟩,⟨[Yc,Wc,Qa,Qp,Qb,Ql,Qe,Zy,Qm,QV,Zq,Qq,VW,Qbs,ZJ,QGz,WA],[1,1513831,95881724,34408982,QGZ,100,51366386,909591,9060642,909591,5399506,25894336,8528550,8683143,40081035,5088658,1043618]⟩,⟨[Yc,Wc,Qa,Qp,Qb,Ql,Qe,Zy,Qm,QV,Zq,Qq,VW,Qbs,ZJ,XU,QaU],[1,1513831,95881724,34408982,QGZ,100,51366386,909591,9060642,909591,5399506,25894336,8528550,8683143,40081035,5088658,1043618]⟩,⟨[Yc,Qc,Qa,Qp,Qk,Qf,Ql,Qg,Qe,Qm,Wu,Qq,QU,Q7,QPG,Qy7,Ql3],[2,QAq,55452736,12046766,10350630,13077904,200,QoE,QxO,QQq,94432040,32603204,6366058,QC9,Xu4,QCZ,Xu4]⟩,⟨[Yc,Qc,Qa,Qp,Qk,Qf,Ql,Qg,Qe,Qm,Wu,Qq,QU,QPH,Qv,QkD,Ql3],[2,QAq,55452736,12046766,10350630,13077904,200,QoE,QxO,QQq,94432040,32603204,6366058,Xu4,QC9,QCZ,Xu4]⟩,⟨[Yc,Qc,Qa,Qp,Qk,Qf,Ql,Qg,Qe,Qm,Wu,Qq,QU,QPI,X2,QjY,Ql3],[2,QAq,55452736,12046766,10350630,13077904,200,QoE,QxO,QQq,94432040,32603204,6366058,Xu4,QC9,QCZ,Xu4]⟩,⟨[Yc,Qo,Qa,XQ,Qk,Qf,Ql,Qg,Qe,Qm,Zq,QU,Ww,Q6B,QaM,VmX,Ql3],[10,Z02,266840510,20240351,11272448,24908818,1000,QvN,500019995,104250285,ZLY,31830290,192586329,Xpf,100501900,ZXl,46446850]⟩,⟨[Yc,Qc,Wc,Qj,QR,Qk,Qf,Ql,Qg,Qe,QV,Wu,Qq,XS,Zs,Vh,Wqa],[6,32397036,9082986,423760000,102291023,154700110,162881932,600,Qu3,362562168,Zpo,204413938,97809612,169659001,-143991137,61824110,6261708]⟩,⟨[Yc,Qc,Wc,Qj,QR,Qk,Qf,Ql,Qg,Qe,Qm,Wu,Qq,Zs,Qeb,W1,WxH],[6,32397036,9082986,382059886,313650138,154700110,162881932,600,Qu3,QMs,62550171,543731940,97809612,-313650138,61824110,6261708,339318002]⟩,⟨[Yc,Qc,Wc,Qa,Qk,Qf,Ql,Qg,Qe,Wu,Qq,Zs,Qeb,W1,QY,X4,QD],[10,ZLY,Xpf,339318002,144727516,158363886,1000,QvN,604270280,227583896,Z02,-183432228,46487183,ZXl,-184342474,-183432228,208500570]⟩,⟨[Yc,Qc,Qj,Qk,Ql,Qg,Qe,Qi,QV,Wu,ZB,Zs,Qf6,Q7,WH,QCz,ZQW],[8,43196048,180018276,249648360,800,ZNW,483416224,279019452,148606636,446346280,130278728,-278885364,69327737,12110648,8348944,260691544,121376724]⟩,⟨[Yc,Qc,Qo,Qa,Qk,Qf,Ql,Qg,QV,Qq,Zs,Wn,Qf6,Q7,WH,QnV,W8],[1,5399506,29182001,35131676,10675017,12038654,100,909591,6950019,6108274,-6950019,28018,2749851,1513831,1043618,18988673,60427028]⟩,⟨[Yc,Qc,Qo,Qa,Qb,Ql,Qg,Qe,Qm,Qq,Zs,Wn,Qf6,Q7,WH,QnV,Zo],[2,QAq,68541272,249977272,Qjs,200,QoE,QxO,QQq,W4D,58331886,144519884,-6538952,QC9,QCZ,158363886,58331886]⟩,⟨[Yc,Qc,Qo,Qa,Qj,Qk,Qf,Ql,Qg,Qe,Qm,Wu,Zs,Qf6,Q7,WH,QkO],[10,ZLY,Z02,XUB,21326454,144727516,158363886,1000,QvN,500019995,104250285,227583896,-183432228,46487183,Xpf,ZXl,183432228]⟩,⟨[Yc,Qc,Qh,Qj,Qp,Qk,Qf,Ql,Qe,Zy,Qm,Wu,Zs,Qf6,Q7,WH,QNl],[2,QAq,350633890,307370398,4458802,151739114,154466388,200,QxO,QoE,QQq,353561800,-190708956,67055878,QC9,QCZ,192528138]⟩,⟨[Yc,Qc,Wc,Qo,Qa,Qb,Ql,QV,Qq,QeJ,Zs,QA,Wn,XU,QdL,W8,Qbr],[1,5399506,1513831,5624709,22286894,QGZ,100,3918049,41622664,26397816,79823354,3918049,67983500,12365386,1043618,44054390,909591]⟩,⟨[Yc,Qc,Wc,Qb,Ql,Qe,Qm,QV,Zs,Wn,XU,QdL,QdA,Qd2,QaK,QaV,Qr],[2,QAq,QC9,Qjs,200,105597523,15256533,3729016,50041210,127938532,15634862,QCZ,44674316,909591,121951836,182676414,74022486]⟩,⟨[Yc,Qc,Wc,Qo,Qa,Qb,Ql,Qe,Qm,Zs,Wn,XU,QdL,Qd2,Vg,Qr,Zo],[2,QAq,QC9,227350730,89348632,Qjs,200,QxO,QQq,94715526,217287164,15634862,QCZ,909591,194747526,W4D,85619616]⟩,⟨[Yc,Qc,Wc,Qa,Qb,Ql,Qe,Qm,Zs,Wn,XU,QdL,Qf0,Vg,Qr,QkO,Vb4],[4,Xr8,6055324,178697264,QvH,400,ZlI,Zpo,75755687,207223598,31269724,4174472,113675365,48468957,ZmE,56111498,QoE]⟩,⟨[Yc,Qc,Wc,Qa,Qb,Ql,Qe,Qm,Zs,Wn,XU,QdL,Qf0,Vg,Qr,QNl,Vb5],[6,32397036,9082986,380268892,ZOO,600,QMs,62550171,155717154,395002644,46904586,6261708,184540922,198954306,423388952,1536038,Q8S]⟩,⟨[Yc,Qc,Wc,Qa,Qb,Ql,Qe,Qq,Zs,Wn,XU,QdL,Qd2,Vg,QY,X4,QD],[2,QAq,QC9,316699362,Qjs,200,120854056,227350730,94715526,217287164,15634862,QCZ,909591,194747526,-104924912,85619616,Zpo]⟩,⟨[Yc,Qc,Wc,Qh,Qa,QR,Qb,Ql,Qe,Qm,Zs,Wn,Qin,QdL,QkE,Qr,Qj5],[8,43196048,12110648,15121744,502929088,10632948,Wl1,800,X2E,83400228,-47016588,17391272,62122045,8348944,W9r,562470552,498645972]⟩,⟨[Yc,Qc,Wc,Qo,Qa,Qb,Ql,Qe,Qm,Qq,QeJ,Zs,Wn,XU,QdL,QeS,QjJ],[2,QAq,QC9,74920788,6370966,Qjs,200,QxO,QQq,W4D,68467828,190991100,135967000,24730772,QCZ,23508294,QoE]⟩,⟨[Yc,Qc,Wc,Qo,Qa,Qb,Ql,QV,Qq,QeJ,Zs,QA,Wn,QaU,Qcw,W8,Qbr],[1,5399506,1513831,5624709,22286894,QGZ,100,3918049,41622664,26397816,79823354,3918049,67983500,1043618,12365386,44054390,909591]⟩,⟨[Yc,Qc,Wc,Qo,Qa,Qj,Qb,Ql,Qe,Qm,Zs,QA,Wn,QaU,Qcw,Qf0,Qd2],[2,QAq,QC9,11899430,45136564,54422454,Qjs,200,QxO,QQq,29799684,44212068,87455480,QCZ,15634862,20703774,909591]⟩,⟨[Yc,Qc,Wc,Qa,Qb,Ql,Qe,Qm,Qt,Qq,Zs,QA,VI,Wn,QaU,Qcw,QkE],[2,QAq,QC9,38844174,Qjs,200,103226697,17627359,6445396,35115158,-9095910,24764271,19447797,87455480,QCZ,15634862,909591]⟩,⟨[Yc,Qc,Wc,Qo,Qa,Qb,Ql,Qe,Qm,Qq,QeJ,Zs,Wn,QaU,Qcw,QeS,QjJ],[2,QAq,QC9,74920788,6370966,Qjs,200,QxO,QQq,W4D,68467828,190991100,135967000,QCZ,24730772,23508294,QoE]⟩,⟨[Yc,Wc,Qo,Qa,Qj,QR,Qk,Qf,Ql,Qg,Qe,QV,QeJ,QA,QbB,Zj,WH],[3,4541493,57824767,81160380,30267798,5909826,15525945,19616856,300,Q8S,181281084,QQq,8919961,28647261,-10094194,-16198518,3130854]⟩,⟨[Yc,Wc,Qo,Qa,Qj,QR,Qk,Qf,Ql,Qg,Qe,Qm,Zs,QcK,Xl,WH,Qxw],[30,45414930,489048060,528905946,63979362,550296684,434182548,475091658,3000,WKB,1500059985,312750855,-550296684,-790741808,ZLY,31308540,139461549]⟩,⟨[Yc,Qo,Qa,Qk,Qf,Ql,Qg,Qe,Qi,QV,Qq,QeJ,QcK,Xl,WH,Qju,Q7],[6,86147854,166358208,50150064,58331886,600,Qu3,362562168,150048000,91716114,42233796,Xu4,-60317840,QAq,6261708,9549087,9082986]⟩,⟨[Yc,Wc,Qo,Qj,Qb,Ql,Qe,Zy,Qm,Qq,QeJ,Zs,QA,QcK,Xl,WH,Qxt],[6,9082986,121990068,111021774,ZOO,600,QMs,Qu3,62550171,21558228,40281138,126300960,114185250,153447680,QAq,6261708,30531948]⟩,⟨[Yc,Wc,Qo,Qa,Qj,QR,Qk,Qf,Ql,Qg,Qe,Qm,Zq,QeJ,QA,Qdj,WH],[6,9082986,115649534,162320760,18835482,53519766,31051890,39233712,600,Qu3,QMs,62550171,12208648,17839922,57294522,20188388,6261708]⟩]
private theorem Yr:FQ.allOk 16 Y6=true:=by decide +kernel
private abbrev Y7:List FQ.C:=[⟨[Yc,Qc,Qo,Qa,Qj,QR,Qk,Qf,Ql,Qg,Qe,Qm,Wu,QU,Q7,Qlv,Qy7,Qm9],[10,ZLY,Z02,XUB,21326454,183432228,51753150,65389520,1000,QvN,500019995,104250285,227583896,92974366,Xpf,Xx8,ZXl,Xx8]⟩,⟨[Yc,Qc,Qo,Qa,Qj,QR,Qk,Qf,Ql,Qg,Qe,QV,Wu,QU,Qlw,Qv,QkD,Qm9],[10,ZLY,Z02,XUB,90826644,113932038,51753150,65389520,1000,QvN,604270280,69500190,227583896,92974366,Xx8,Xpf,ZXl,Xx8]⟩,⟨[Yc,Qc,Qo,Qa,Qj,QR,Qk,Qf,Ql,Qg,Qe,QV,Wu,QU,QsV,X2,QjY,Qm9],[10,ZLY,Z02,XUB,90826644,113932038,51753150,65389520,1000,QvN,604270280,69500190,227583896,92974366,Xx8,Xpf,ZXl,Xx8]⟩,⟨[Yc,Qo,Qa,Qj,QR,Qk,Qf,Ql,Qg,Qe,Qm,Zq,QU,Q7,Q6E,QaM,VmY,Qm9],[10,Z02,XUB,21326454,183432228,51753150,65389520,1000,QvN,500019995,104250285,ZLY,92974366,588793,14549517,281578956,ZXl,Xx8]⟩,⟨[Yc,Qc,Qa,Qk,Ql,Qg,Qi,Qm,XO,Qaa,Wu,ZB,Zs,Qcv,Qv,QbM,Qj0,QfZ],[8,43196048,31411640,233942540,800,ZNW,800031992,483416224,11524092,11524092,156475372,W4D,-133949910,35057101,12110648,8348944,252838634,274165088]⟩]
private theorem YC:FQ.allOk 17 Y7=true:=by decide +kernel
end
end ProximityPrize.SubmissionBinaryLower
namespace ProximityPrize.SubmissionBinaryLower.ube.ubf
set_option autoImplicit false
set_option maxHeartbeats 70000000
set_option maxRecDepth 7200
theorem uCgT:MixRules62 .skip 64 ⟨65139364,63775727,-61212909,13077904,36938096,-50000000,-16088039,0,5399506,66301602,909591,60427028,-13928056,100,0,1513831,1043618⟩ 0:=by
 constructor
 ·intro k r e w a H c b v i p T u z L xT yT yW h lev hb0 hz cost mix
  norm_num[ubJ] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have b9:=h.q.hc
  have c0:=h.bi
  have c1:=h.cz
  have c2:=h.q.hX
  have c3:=h.pay.pole.1
  have c4:=h.q.hi
  have c5:=h.q.hv.1
  have c6:=h.q.he.1
  have c7:=h.q.hr
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ez,ezr,erz,kz,kwz,az,ar⟩:=h.noG hz
  change Zero45 _ _ _ _ _ at cost
  rcases cost with ⟨J,K,a5,b2⟩|⟨J,K⟩|⟨J,K⟩|⟨J,K⟩|⟨J,K⟩;exact jnp14 YG 0 b9 c4 c0 c1 h.pay.pos c3 un ue ezr erz kwz J a5 b2;rcases h.noGPay with D|⟨D,S⟩|D;exact jnp15 Yp 0 b9 c2 c6 c5 c0 c1 h.pay.pos c3 ut ez erz az J K D;exact jnp15 Yp 1 b9 c2 c6 c5 h.q.hv.2 h.q.ha c0 c1 av ezr erz J K D S;rcases h.ucJ with ⟨N,j⟩|⟨N,j⟩|⟨N,j,a1,o⟩|⟨N,j,a1,o⟩|⟨N,j,a1,o⟩|⟨N,j,a1,o⟩|⟨N,j,a1,o⟩;exact jnp15 Yp 2 b9 c2 c6 c5 h.q.ha c0 c1 av ez ezr erz J K N j;exact jnp15 Yp 3 b9 c2 c4 c0 c1 h.limit c3 un uv ez ezr J K D j;exact jnp15 Yp 4 b9 c2 c6 c4 c5 c7 c0 c1 h.limit c3 ut erz J K o;rcases h.zero66 with F|F|F|F;exact jnt1 Yz 0 N F;exact jnt3 YA 0 j F;rcases h.zero67 with I|I|I|⟨I,a2⟩|I|I|I;exact jnt1 Yz 0 N I;exact jnt3 YA 0 j I;exact jnp15 Yp 5 b9 c2 c6 c4 c7 c0 c1 h.limit c3 ut erz hz.hw J K I;exact jnp15 Yp 6 b9 c2 c6 c4 c5 c7 c0 c1 h.limit c3 ut erz J K a2;exact jnp15 Yp 7 b9 c2 c6 c4 c5 c7 c0 c1 c3 ut erz J K o I;exact jnp15 Yp 8 b9 c2 c6 c4 c5 c7 c0 c1 h.limit c3 ut erz J K I;exact jnp15 Yp 9 b9 c2 c6 c4 c5 c7 c0 c1 h.limit c3 ut erz J K I;rcases h.zero67 with I|I|I|⟨I,a2⟩|I|I|I;exact jnt1 Yz 0 N I;exact jnt3 YA 0 j I;exact jnp15 Yp 10 b9 c2 c6 c4 c5 c7 c0 c1 c3 ut erz J K F I;exact jnp15 Yp 11 b9 c2 c6 c4 c5 c7 c0 c1 c3 ut erz J K F a2;exact jnp15 Yp 7 b9 c2 c6 c4 c5 c7 c0 c1 c3 ut erz J K o I;exact jnp15 Yp 12 b9 c2 c6 c4 c5 c7 c0 c1 c3 ut erz J K F I;exact jnp15 Yp 13 b9 c2 c6 c4 c5 c7 c0 c1 c3 ut erz J K F I;exact jnp15 Yp 14 b9 c2 c5 h.q.ha c0 c1 c3 re ut ue erz J K a1 o;rcases h.zero67 with F|F|F|⟨F,l⟩|F|F|F;exact jnt1 Yz 0 N F;exact jnt3 YA 0 j F;exact jnp15 Yp 15 b9 c2 c6 c4 c5 c7 c0 c1 h.limit c3 ut erz J K F;exact jnp15 Yp 6 b9 c2 c6 c4 c5 c7 c0 c1 h.limit c3 ut erz J K l;exact jnp15 Yp 16 b9 c2 c6 c4 c5 c7 c0 c1 c3 ut erz J K o F;exact jnp15 Yp 8 b9 c2 c6 c4 c5 c7 c0 c1 h.limit c3 ut erz J K F;exact jnp15 Yp 9 b9 c2 c6 c4 c5 c7 c0 c1 h.limit c3 ut erz J K F;rcases h.zero67 with F|F|F|⟨F,l⟩|F|F|F;exact jnt1 Yz 0 N F;exact jnt3 YA 0 j F;exact jnp15 Yp 15 b9 c2 c6 c4 c5 c7 c0 c1 h.limit c3 ut erz J K F;exact jnp15 Yp 6 b9 c2 c6 c4 c5 c7 c0 c1 h.limit c3 ut erz J K l;exact jnp15 Yp 17 b9 c2 c6 c4 c5 c7 c0 c1 c3 ut erz J K o F;exact jnp15 Yp 8 b9 c2 c6 c4 c5 c7 c0 c1 h.limit c3 ut erz J K F;exact jnp15 Yp 9 b9 c2 c6 c4 c5 c7 c0 c1 h.limit c3 ut erz J K F;rcases h.ucJ with ⟨D,S⟩|⟨D,S⟩|⟨D,S,B,U⟩|⟨D,S,B,U⟩|⟨D,S,B,U⟩|⟨D,S,B,U⟩|⟨D,S,B,U⟩;exact jnp15 Yp 18 b9 c2 c6 c5 h.q.hv.2 h.q.ha c0 c1 av ezr erz J K D S;exact jnp15 Yp 19 b9 c2 c4 c0 c1 h.limit c3 ut uv rb ez ezr J K S;exact jnp15 Yp 20 b9 c2 c6 c4 c5 c7 c0 c1 h.limit c3 ut erz J K U;exact jnp15 Yp 21 b9 c2 h.q.he.2 c4 c5 c0 c1 h.limit c3 un ezr erz J K U;exact jnp15 Yp 22 b9 c2 c5 h.q.ha c0 c1 c3 re ut ue erz J K B U;exact jnp15 Yp 23 b9 c2 h.q.he.2 c4 c0 c1 h.limit c3 un ez ezr erz J K U;exact jnp15 Yp 24 b9 c2 h.q.he.2 c4 c0 c1 h.limit c3 un ez ezr erz J K U;exact jnp14 YG 1 b9 c2 c6 c5 c7 c0 c1 c3 ut rb ez erz J K;exact jnp14 YG 2 b9 c2 h.q.he.2 c4 c0 c1 h.pay.pos c3 ut ez kz kwz J K
 ·intro k r e w a H G c b v i p T u z L xT yT yW h lev hb0 hg ie hw hf hp cost mix
  norm_num[ubJ] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have b9:=h.q.hi
  have c1:=h.pay.pole.1
  have c4:=h.pay.pos
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ef,gr,her,lf⟩:=h.outside hg hw hf
  obtain ⟨cost,more⟩:=cost
  rcases cost with ⟨J,K⟩|⟨J,K⟩|⟨J,K,a5⟩|⟨J,K,a5⟩|⟨J,K⟩;rcases hf with D|D;exact jnp15 Yp 25 h.q.hX b9 h.q.hv.2 h.b0 h.so h.cz c4 c1 ut uk cm hg ie K D;exact jnp16 Yr 0 h.q.hX h.q.he.1 b9 h.q.hv.1 h.q.ha h.b0 h.so h.cz c4 c1 ut cm hg J K D;rcases h.far1 hg more J with D|D;exact jnp15 Yp 26 b9 h.b0 h.so h.cz c4 c1 ut cm hg ie gr her J K D;exact jnp15 Yp 27 h.q.hX b9 h.q.hv.2 h.b0 h.so h.cz c4 c1 ut cm ie gr J K D;exact jnp15 Yp 28 h.q.hX b9 h.b0 h.cz c4 c1 ut cm hg ie ef gr her J a5;exact jnp16 Yr 1 h.q.hX b9 h.q.hv.2 h.bi h.cz c1 h.pay.floor ut av cm ie gr her hw J a5;exact jnp16 Yr 2 h.q.hX b9 h.q.hv.2 h.bi h.cz c1 h.pay.floor ut av cm ie gr her hw J K
 ·intro k r e w a H G c b v i p T u z L xT yT yW h lev hg ie hk hs hv hL hX cost mix
  norm_num[ubJ] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have b9:=h.q.hi
  have c1:=h.pay.pos
  have c2:=h.pay.pole.1
  have c5:=h.q.hc
  have c6:=h.q.he.1
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have rv:2*v≤r:=h.twoV73 hv
  obtain ⟨M,nu,lmu,xmu,nuq,rest,eqn⟩:=cost
  obtain O|O:=h.step hg
  ·specialize eqn O
   simp only[Mode53.spec,ubL,ubM] at eqn
   rcases eqn with ⟨Q,V⟩|⟨Q,V,W,a0⟩|⟨Q,V,W,a0⟩|⟨Q,V,W⟩;rcases nu with D|D;exact jnp17 YC 0 c5 c6 b9 h.q.hv.1 h.q.ha h.b0 h.so h.cz c1 c2 ut hg hs hX Q V D;exact jnp16 Yr 3 c5 b9 h.q.hv.2 h.b0 h.so h.cz c1 c2 ut hg ie hs hX Q V D;rcases nu with D|D;exact jnp17 YC 1 c5 c6 b9 h.q.hv.1 h.q.ha h.b0 h.so h.cz c1 c2 av hg hs Q W a0 D;exact jnp16 Yr 4 c5 b9 h.q.hv.2 h.b0 h.so h.cz c1 c2 ut hg ie hs Q W a0 D;rcases nu with D|D;exact jnp17 YC 2 c5 c6 b9 h.q.hv.1 h.q.ha h.b0 h.so h.cz c1 c2 av hg hs Q W a0 D;exact jnp16 Yr 5 c5 b9 h.q.hv.2 h.b0 h.so h.cz c1 c2 ut hg ie hs Q W a0 D;exact jnp15 Yp 29 c5 c6 b9 h.q.hr h.q.hs h.bi h.cz c1 c2 ut hs rv O V W
  ·have y:=rest (by omega)
   simp only[Mode53.spec,ubL,ubM] at y
   rcases nu with D|D;exact jnp17 YC 3 c6 b9 h.q.hv.1 h.q.ha h.b0 h.so h.cz c1 c2 ut cm hs hX xmu O y D;exact jnp16 Yr 6 c6 b9 h.q.hs h.b0 h.so h.cz c1 c2 ut cm hs rv xmu O y D
 ·intro k r e w a H G c b v i p T u z L xT yT yW h lev hb0 high cost restY mainY pw85
  norm_num[ubJ] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have b9:=h.cz
  have c0:=h.q.hc
  have c1:=h.pay.pole.1
  have c2:=h.q.hi
  have c3:=h.q.hX
  have c4:=h.b0
  have c5:=h.q.he.1
  have c6:=h.q.hv.1
  have c7:=h.so
  have c8:=h.bi
  have c9:=h.pay.pos
  have d0:=h.q.ha
  have d1:=h.q.hv.2
  have d2:=h.q.he.2
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have hg:=high.hi
  have ie:=high.src
  have hw:r+1≤w:=high.hw
  obtain ⟨lm,la,lb⟩:=h.peak high
  obtain ⟨rest,hb2,hb3,one,se⟩:=cost
  rcases h.bucket hg with O|⟨O,s⟩|⟨O,s⟩|⟨O,s⟩
  ·have extra:=mainY O
   simp only[Main,ubq,skipSpec] at extra
   specialize one O
   simp only[Main,Mode53.spec,ubL,ubM] at one
   rcases one with ⟨Q,V,W,a0⟩|⟨Q,V,W⟩|⟨Q,V,W⟩|⟨Q,V⟩|⟨Q,V,W,a0⟩|⟨Q,V,W⟩|⟨Q,V,W,_⟩|⟨Q,V⟩
   ·exact jnt8 YB 0 c6 d1 d0 c4 c7 hg hw high.eq Q
   ·exact jnt8 YB 1 c6 d1 d0 c4 c7 hg hw high.eq Q
   ·exact jnp16 Yr 7 c0 c3 c6 d0 c4 c7 b9 c9 c1 av hg ie hw high.eq Q W
   ·obtain D|D:=step53 r 57;exact jnp16 Yr 8 c0 c3 c6 d0 c4 c7 b9 c9 c1 ut hg ie high.eq Q V D;rcases h.vCases with N|⟨N,j,a1,o,b6,b3⟩;obtain F|F:=step53 k 35;obtain I|I:=step53 e 0;exact jnt7 YF 0 c6 c4 c7 ie Q D F I;exact jnp15 Yp 30 c0 c3 c6 c4 c7 b9 c9 un ut O Q V D F I;exact jnp15 Yp 31 c0 c3 c5 c2 c8 b9 c9 c1 ut O Q V D N F;exact jnp16 Yr 9 c0 c3 c2 c4 c7 b9 c9 c1 hg ie high.eq Q V N j b3
   ·obtain D|D:=h.byR74 25;obtain N|N:=step53 k 37;exact jnt8 YB 2 c6 d1 d0 c4 c7 hg high.eq Q N;exact jnp16 Yr 10 c0 c6 c4 b9 c9 c1 un av hg la high.eq Q W a0 D N;rcases h.ueM high with ⟨N,j⟩|N|⟨N,j,a1,o⟩|⟨N,j,a1,o⟩;exact jnp16 Yr 11 c0 c5 c2 c4 c7 b9 c9 av ie high.eq O Q W a0 D N;exact jnp16 Yr 12 c0 c5 c2 c8 b9 c9 c1 ut ie high.eq O Q W a0 D N;exact jnp16 Yr 13 c0 c5 c2 c6 c4 c7 b9 c9 c1 ut hg high.eq Q W a0 j;exact jnp16 Yr 14 c0 d2 c6 d1 c4 c7 b9 c1 h.pay.floor ut hg high.eq Q W a0 a1
   ·obtain D|D:=h.byR74 22;obtain N|N:=step53 r 44;exact jnt8 YB 3 c6 d1 d0 c4 c7 hg high.eq Q N;exact jnp17 YC 4 c0 c2 c4 b9 c9 un ut yn ya hg la high.eq Q V W D N;exact jnp15 Y9 0 c0 c5 c2 c4 c7 b9 c9 c1 ut ie O Q V W D
   ·clear * - Q extra
    rcases extra with _|_|_|_|_|_|⟨_,_,_,bad⟩|_ <;> first | contradiction | omega
   ·rcases se O Q with ⟨eq7,y7⟩|ge8
    ·simp only at y7
     rcases h.ubv high with ⟨D,S⟩|⟨D,S,B,U⟩|⟨D,S,B,U⟩|⟨D,S,B,U,a6⟩|⟨D,S,B,U,a6⟩;exact jnp16 Yr 15 c0 c3 c5 c2 c8 b9 av ie lm high.eq high.w2 O Q y7 D S;obtain N|N:=h.byR74 21;obtain F|F:=step53 r 42;exact jnt7 YF 1 c6 d1 d0 hg lm high.eq S F;rcases h.vCases with I|⟨I,a2,b4,b1,b7,b8⟩;exact jnp16 Yr 16 c0 c3 c8 b9 c1 ut av high.eq O Q y7 B U N F I;exact jnt7 YF 2 d2 d1 hg high.eq high.w2 N I a2;rcases h.vCases with F|⟨F,l,a7,a3,a8,b5⟩;rcases h.ueM high with ⟨I,a2⟩|I|⟨I,a2,b4,b1⟩|⟨I,a2,b4,b1⟩;exact jnt1 Yz 0 D I;exact jnp16 Yr 17 c0 c3 c5 c2 c8 b9 c1 ut high.eq O Q y7 U N F I;exact jnp16 Yr 18 c0 c3 c2 c8 b9 c1 ut high.eq O Q y7 S N F a2 b1;exact jnp16 Yr 19 c0 c3 c2 c8 b9 c1 ut high.eq O Q y7 S N F b4 b1;exact jnp16 Yr 20 c0 c3 c2 c8 b9 c1 ie high.eq O Q y7 U N F l b5;rcases h.vCases with N|⟨N,j,a1,o,b6,b3⟩;obtain F|F:=step53 k 69;exact jnt8 YB 4 d2 lm high.eq O Q S N F;exact jnp16 Yr 21 c0 c3 d2 c2 d0 c8 b9 c1 ut high.eq O eq7 y7 U N F;exact jnt6 Y8 0 d2 c2 high.w2 B N j;exact jnp16 Yr 22 c0 c3 c5 c2 c8 b9 c1 ut ie lm high.eq O Q y7 S U;exact jnp16 Yr 22 c0 c3 c5 c2 c8 b9 c1 ut ie lm high.eq O Q y7 S U
    ·rcases h.ubv high with ⟨D,S⟩|⟨D,S,B,U⟩|⟨D,S,B,U⟩|⟨D,S,B,U,a6⟩|⟨D,S,B,U,a6⟩;exact jnp16 Yr 23 c0 c3 c5 c2 c8 b9 av ie lm high.eq high.w2 O V ge8 D S;exact jnp16 Yr 24 c0 c3 c5 c2 c6 c8 b9 c1 ut high.eq high.w2 O V ge8 S U;exact jnp16 Yr 25 c0 c3 c2 c8 b9 c1 ut uv ie high.eq high.w2 high.w5 O V ge8 U;exact jnp16 Yr 26 c0 c3 c5 c2 c8 b9 c1 ut ie lm high.eq O V ge8 S U;exact jnp16 Yr 26 c0 c3 c5 c2 c8 b9 c1 ut ie lm high.eq O V ge8 S U
  ·have y:=rest (by omega)
   simp only[Mode53.spec,ubL,ubM] at y
   exact jnp16 Yr 27 c3 c5 c2 c6 d0 c4 c7 b9 c9 c1 av lm high.w2 O s y
  ·have y:=rest (by omega)
   simp only[Mode53.spec,ubL,ubM] at y
   rcases hb3 O with D|⟨D,S,B⟩|D;exact jnp16 Yr 28 c3 c5 c2 c6 d0 c4 c7 b9 c9 c1 ut high.eq O s y D;exact jnp16 Yr 29 c5 c2 c4 c7 b9 c9 c1 un av ie lm O s y D B;exact jnp16 Yr 30 c3 c5 c6 c8 b9 c1 h.pay.floor ut ie lm high.eq high.w2 O s y D
  ·have y:=rest (by omega)
   simp only[Mode53.spec,ubL,ubM] at y
   exact jnp16 Yr 31 c3 c5 c2 c6 d0 c4 c7 b9 c9 c1 ut cm lm high.w2 s y
end ProximityPrize.SubmissionBinaryLower.ube.ubf
end ProofsCompactGate64b71
end
