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
