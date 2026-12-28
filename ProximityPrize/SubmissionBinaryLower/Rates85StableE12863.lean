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
section ProofsStableE12863
namespace ProximityPrize.SubmissionBinaryLower
private def Yj:FQ.R:=.lt (.add (.add (.add (.add (.add (.add (.add (.add (.add (.mul 324969157 WN) (.mul 162472158 QI)) (.mul (-250649348) QJ)) (.mul 71175335 QH)) (.mul 54149939 WD)) (.mul (-125324674) QF)) (.mul (-71690598) WO)) (.mul 10785068 QcG)) (.mul 18049058 QS)) Xip) Qn
private def Yb:FQ.R:=.lt (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.mul 324969157 WN) (.mul 162472158 QI)) (.mul (-250649348) QJ)) (.mul 71175335 QH)) (.mul 54149939 WD)) (.mul (-125324674) QF)) (.mul (-71690598) WO)) (.mul 10785068 QcG)) (.mul 18049058 QS)) (.mul 107146881 QF)) Xip) (.mul 5026 QP)) Qn
private def Ys:FQ.R:=.le (.mul 128 QBs) XKw
private def YF:FQ.R:=.le (.add (.k 171) Q1) Q9
private abbrev By:List FQ.C:=[⟨[Qa,WP,QBe,Qr],[2,1,1,3]⟩]
private theorem Bd:FQ.allOk 3 By=true:=by decide +kernel
private abbrev BD:List FQ.C:=[⟨[Qc3,QnH,.le Q0e (.mul 128 Qn),Qdc,Q2R],[2,1,1,3,2]⟩]
private theorem J9:FQ.allOk 4 BD=true:=by decide +kernel
private abbrev BE:List FQ.C:=[⟨[Qc3,W0h,ZdH,ZdI,Q2R],[1,2,2,1,1]⟩,⟨[Xe,QLH,Wbr,Qax,Ys],[2,2,2,(-2),1]⟩,⟨[Xe,QLH,XfE,Qax,Ys],[2,2,2,(-2),1]⟩]
private theorem JX:FQ.allOk 5 BE=true:=by decide +kernel
private abbrev BF:List FQ.C:=[⟨[QRv,.le W2R Qhe,Q5P,ZRp,.le Q5 Wk6,.le ZxM Q0e],[1,1,2,1,2,1]⟩,⟨[Qk,WkI,QK4,.le W2R WN,Q5P,Wkq,ZSz],[4,2,1,3,2,1,2]⟩,⟨[Qc3,QPj,QRv,ZH,QnH,.le Q0e W2A,.le Qhe Wli],[5,6,(-3),(-3),1,1,5]⟩]
private theorem JU:FQ.allOk 6 BF=true:=by decide +kernel
private abbrev BG:List FQ.C:=[⟨[Qk,Xe,Qgw,QwJ,WOt,Wke,Vs7,Vuk],[10,4,6,2,8,5,2,10]⟩,⟨[Xo,Xe,Qhj,Qdm,Qax,Vd,W0x,.le Qid QhC],[3,1,(-1),1,(-5),(-1),(-2),3]⟩]
private theorem JV:FQ.allOk 7 BG=true:=by decide +kernel
private abbrev BH:List FQ.C:=[⟨[Qa,QWQ,Qsj,WP,VbJ,ZQE,Qgt,Qll,Wbn],[8,6,3,4,9,6,1,3,6]⟩]
private theorem J6:FQ.allOk 8 BH=true:=by decide +kernel
private abbrev BI:List FQ.C:=[⟨[We,Qa,Qj,Qk,QcZ,QLg,Qmo,Wxq,Vph,WFs],[10,1,7,3,3,8,(-4),5,1,3]⟩,⟨[We,Qj,Qp,QM,Qk,QcZ,QLg,Qmo,.le WD W2U,WFs],[5,7,3,3,1,1,6,(-3),5,1]⟩]
private theorem J2:FQ.allOk 9 BI=true:=by decide +kernel
private abbrev BK:List FQ.C:=[⟨[Yj,Qd,Qa,Qj,Qb,Qf,QE,QX,Qz,Qu,QcE,Wr,W8],[4,72196232,78426100,4800,649986796,1200,4030077,39110195,ZOE,493239742,39110195,(-284698940),80086282544]⟩,⟨[Yj,Qd,Qa,Qb,Qe,Qi,QE,Qz,WQ,Wr,XN],[1,W6e,162471558,Z00,W6M,246619871,W4c,125324674,600,(-71174735),142865933]⟩,⟨[Yj,Qd,Qj,Qf,Qe,Qm,QX,QC,Qu,Wr,Qfh,Qad,QkH],[2,Q1z,2033839916,WBE,WLW,Wiw,Wc4,628416660,303372980,486067190,Wc4,1014193244,681140292]⟩,⟨[Yj,Qd,Qa,Qj,Qb,Qf,Qe,Qm,QX,QC,Wr,Qfh,VZ],[2,Q1z,303372980,5453428,236940088,88053910,WLW,Wiw,Wc4,154536484,12187014,Wc4,96112864]⟩,⟨[Yj,Qd,Qa,Qb,Qe,Qm,QX,QcE,Wr,Qix,Qr,VZ,QeV],[2,Q1z,39211250,WBE,WLW,Wiw,142865333,142866533,(-142349470),1200,ZLo,XXY,121295197]⟩,⟨[Yj,Qd,Qh,Qa,Qb,Qf,Qe,Qm,Wr,Qr,VZ,Qds],[6,Xl0,571460132,403369216,689250128,XZc,120117335385,12088431,144411722,360968624,180487912,WNb]⟩,⟨[Yj,Qd,Qa,Qb,Qe,QE,WY,QY,QD,VU,QaB,XN],[1,W6e,91296823,Z00,W6M,W4c,ZbV,108298678,Wiw,125324674,Z9r,71690598]⟩,⟨[Yj,Qd,Qo,Qa,Qj,Qb,Qi,Qm,QE,QX,Qu,QcE,ZRw],[2,Q1z,1200,39212450,2400,WBE,80078223590,Z7w,Wiw,Xqp,250650548,Xqp,ZbV]⟩,⟨[Yj,Qd,Qh,Qa,Qb,Qf,Qi,Qm,QE,QC,WQ,Xez],[6,Xl0,390979420,583849928,689250128,XZc,Vit,ZiX,WNb,360968624,180487912,162449817]⟩]
private theorem JM:FQ.allOk 12 BK=true:=by decide +kernel
private abbrev BA:List FQ.C:=[⟨[Yb,Qd,Qh,Qa,Qb,Qf,Qi,Qm,Wm,QE,Qbz,WJ,Qr],[2,Q1z,261569,74293768,253818663,ZbV,80114317607,Z7w,36094017,Wc4,10052,72205861,216597356]⟩,⟨[Yb,Qd,Qh,Qa,Qb,Qe,QE,Qbz,QY,Qry,QcA,QD,Xo],[1,W6e,18177793,162472158,Z00,W6M,W4c,5026,XXY,Z9r,71690598,Wiw,72205861]⟩,⟨[Yb,Qd,Qh,Qa,Qb,Qe,QE,Qbz,QY,Qry,QD,V6,Q5Z],[1,W6e,18177793,162472158,Z00,W6M,W4c,5026,XXY,Z9r,Wiw,71690598,ZbV]⟩,⟨[Yb,Qd,Qa,Qb,Qf,Qe,QE,Qbz,Qq,QE7,QY,QD,VZ],[1,W6e,55063108,90806401,71690598,W6M,W4c,5026,35972146,72205861,(-72085190),Wiw,Z9r]⟩,⟨[Yb,Qd,Qh,Qa,Qb,Qi,Qm,Qt,QE,Qbz,QkC,QkH,QPm],[1,W6e,35718452,162472158,Z00,40289761143,W6M,XXY,W4c,5026,142865933,Xqp,35845299]⟩,⟨[Yb,Qd,Qh,Qa,Qb,Qi,Qm,Qt,QE,Qbz,WJ,QkH,WO6],[2,Q1z,71436904,39212450,WBE,80579522286,Z7w,ZLo,Wc4,10052,XZc,Z6G,ZbV]⟩,⟨[Yb,Qd,Qh,Qa,Qb,Qf,Qi,Qm,QE,Qbz,WJ,QkC,Qr],[1,W6e,18177793,73240901,144956340,Xqp,WLW,W6M,W4c,5026,Z9r,36094017,180486712]⟩,⟨[Yb,Qd,Qh,Qa,Qb,Qe,QE,Qbz,QkC,QY,QcA,QD,QPm],[2,Q1z,36355586,324944316,WBE,Z7w,Wc4,10052,180487912,ZLo,Z6G,ZOE,Z9r]⟩,⟨[Yb,Qd,Qh,Qa,Qb,Qi,Qm,Qt,QE,Qbz,QCf,QBn,QPm],[1,W6e,35718452,162472158,Z00,40289761143,W6M,XXY,W4c,5026,142865933,Xqp,35845299]⟩,⟨[Yb,Qd,Qh,Qa,Qb,Qi,Qm,Qt,QE,Qbz,WJ,QBn,WO6],[2,Q1z,71436904,39212450,WBE,80579522286,Z7w,ZLo,Wc4,10052,XZc,Z6G,ZbV]⟩,⟨[Yb,Qd,Qh,Qa,Qb,Qf,Qi,Qm,QE,Qbz,WJ,QCf,Qr],[1,W6e,18177793,73240901,144956340,Xqp,WLW,W6M,W4c,5026,Z9r,36094017,180486712]⟩,⟨[Yb,Qd,Qa,Qb,Qe,QE,Qbz,Qq,QDP,WxE,QY,QcA,QD],[1,W6e,198444304,Z00,W6M,W4c,5026,35972146,Z9r,72205861,214677202,71690598,Wiw]⟩,⟨[Yb,Qd,Qh,Qa,Qb,Qi,Qm,Qt,QE,Qbz,WpS,WFP,QPm],[1,W6e,35718452,162472158,Z00,40289761143,W6M,XXY,W4c,5026,142865933,Xqp,35845299]⟩,⟨[Yb,Qd,Qh,Qa,Qb,Qi,Qm,Qt,QE,Qbz,WJ,WFP,WO6],[2,Q1z,71436904,39212450,WBE,80579522286,Z7w,ZLo,Wc4,10052,XZc,Z6G,ZbV]⟩,⟨[Yb,Qd,Qh,Qa,Qb,Qf,Qi,Qm,Qt,QE,Qbz,WJ,WFq],[2,Q1z,261569,110387785,253818663,ZbV,80294820946,Z7w,216597356,Wc4,10052,72205861,36094017]⟩,⟨[Yb,Qh,Qj,Qc,Qb,Qi,Qm,QE,QwL,Qbz,ZM,QA,QpR,Qhb],[6,1267568560,1924886304,117637350,974981994,Vit,ZiX,WNb,Xl0,265174304,39212450,857195598,1197714252,Xr3]⟩,⟨[Yb,Qd,Qo,Qa,Qb,Qf,Zk,QX,ZM,Q2,Qr,QfQ,Qio,W8],[6,Xl0,165840244,387814809,761455989,Xr3,ZOE,WNb,53322043,216617583,641733114,221584959,219916838,ZiX]⟩,⟨[Yb,Qd,Qh,Qa,Qb,Qf,Qe,Qm,QE,Qbz,W5,Q2,Qr,Qz9],[10,180490580,1290018,551956752,908099664,355894502,200195558975,20147385,107850680,361026084,180487912,(-180487912),360963824,180505739]⟩,⟨[Yb,Qd,Qh,Qa,Qb,Qe,Qm,QE,QX,Q2,Qr,Qio,VmQ,Qz9],[4,72196232,72711172,649888632,649987996,80078223590,ZOE,ZOE,Z6G,Z6G,1002597392,70142532,536382414,125840537]⟩,⟨[Yb,Qd,Qa,Qb,Qe,Qm,QX,Q2,Qr,QfQ,Qio,QaW,QdY,Qhb],[2,Q1z,324944316,WBE,WLW,Wiw,35718452,160725159,ZLo,161362293,321440266,125006707,14148316,ZbV]⟩,⟨[Yb,Qd,Qh,Qa,Qb,Qe,Qm,QX,Q2,Qr,Qio,VmQ,Qby,Qz9],[4,72196232,72711172,649888632,649987996,80078223590,ZOE,Z6G,Z6G,1002597392,70142532,536382414,ZOE,125840537]⟩,⟨[Yb,Qd,Qh,Qa,Qb,Qe,Qm,WX,Qbz,Q2,Qr,Qby,.le Q9 (.k 171),Qhb],[2,Q1z,36355586,324944316,WBE,WLW,Wiw,250650548,501311148,(-250650548),ZLo,272220684,536382414,ZbV]⟩,⟨[Yb,Qd,Qh,Qa,Qj,Qb,Qf,Qe,Qm,QX,Q2,Qio,YF,Qz9],[2,Q1z,36355586,52723632,43142672,188883656,136110342,WLW,Wiw,Wc4,Wc4,43130220,144169296,64935007]⟩,⟨[Yb,Qd,Qa,Qb,Qe,Qm,QX,Q2,Qr,Qio,QaW,QaD,YF,Qhb],[6,Xl0,357680408,974981994,120117335385,12088431,WNb,881372460,1195319818,1762714764,508085782,308576270,840838914,Xr3]⟩,⟨[Yb,Qd,Qa,Qb,Qe,Qm,Q2,Qr,QfQ,Qio,Zt,Q6K,Qby,Qhb],[6,Xl0,1974886604,974981994,120117335385,12088431,857195598,2003922916,1609147242,1714361040,500026828,857195598,WNb,Xr3]⟩,⟨[Yb,Qd,Qh,Qa,Qj,Qb,Qf,Qe,Qm,QX,Qbz,Q2,QrX,Qz9],[2,Q1z,613032770,341062224,331481264,44714360,280279638,WLW,Wiw,Wc4,533546964,(-266768456),288338592,209104303]⟩,⟨[Yb,Qd,Qa,Qb,Qe,Qm,QX,Vl,Qr,QfQ,Qio,WEY,Qhb,Z4],[10,180490580,196062250,1624969990,200195558975,20147385,107850680,XZc,2506493480,110325276,1142877204,107850680,355876675,500011078]⟩,⟨[Yb,Qd,Qh,Qj,Qf,Qe,Qm,QX,Qbz,Qq,XS,Q2,Qh4,Qz9],[2,Q1z,28346314,1123720976,WBE,WLW,Wiw,Wc4,622975684,325043680,44714360,(-311482816),333052952,253818663]⟩]
private theorem JN:FQ.allOk 13 BA=true:=by decide +kernel
private abbrev BB:List FQ.C:=[⟨[Yb,Qd,Qb,Qe,Qm,QX,Qq,ZM,Q2,Qr,QfQ,Qio,Qhb,QZ1],[2,Q1z,WBE,WLW,Wiw,Wc4,120027210,148323842,466541662,381271486,ZOE,339777904,161580233,180809796]⟩,⟨[Yb,Qd,Qb,Qe,Qm,WX,ZM,Q2,Qr,Qio,Qh4,Qby,QIk,Qxl],[2,Q1z,WBE,WLW,Wiw,18438934,108314772,224943289,ZLo,16617438,81562093,40009070,153521279,142350670]⟩,⟨[Yb,Qd,Qo,Qa,Qb,Qe,Qm,QX,Q2,Vl,Qr,Qio,QH4,Qxl],[2,Q1z,44790004,203133256,WBE,WLW,Wiw,Wc4,Wc4,24362212,ZLo,140579068,32421166,142350670]⟩,⟨[Yb,Qa,Qb,Qf,Qi,Qm,QE,ZM,W5,Q2,QA,Qr,Q2f,QeI],[6,294685898,724978532,177048548,Vit,ZiX,WNb,72589301,36477457,181290446,35327137,508483520,(-36100816),(-108294348)]⟩,⟨[Yb,Qa,Qb,Qf,Qi,Qm,QE,ZM,W5,Q2,QA,Qr,QpD,QaF],[6,294685898,724978532,177048548,Vit,ZiX,WNb,72589301,36477457,181290446,35327137,508483520,(-2700),Q1z]⟩,⟨[Yb,Qa,Qb,Qf,Qi,Qm,QE,QwL,ZM,W5,Q2,QA,Qr,VY],[6,294685898,724978532,177048548,Vit,ZiX,WNb,72193532,72589301,36477457,181290446,35327137,508483520,36100816]⟩,⟨[Yb,Qa,Qb,Qf,Qe,QE,QwL,Qq,Q2,QY,Vn,QD,Qz9,Wfp],[6,601168958,707304212,267677782,ZiX,WNb,Xl0,161691574,54162252,271493386,54162252,24176862,54151777,270758332]⟩,⟨[Yb,Qd,Qh,Qa,Qb,Qe,QE,Q2,QA,QY,Vn,QD,Qhb,Qio],[2,Q1z,36355586,146150178,WBE,Z7w,Wc4,106937728,178794138,(-213877856),106937728,ZOE,ZbV,213865404]⟩,⟨[Yb,Qh,Qa,Qb,Qf,Qe,QE,Q2,QA,QY,Vn,QD,Q2f,QeI],[6,109066758,367275199,761455989,Xr3,ZiX,WNb,36111844,180505739,(-72230888),36111844,24176862,(-36100816),(-108294348)]⟩,⟨[Yb,Qa,Qb,Qf,Qe,QE,Qq,Q2,QY,Vn,QD,QpD,QaF,Wqb],[6,980231397,761455989,Xr3,ZiX,WNb,432450459,216617583,217341609,216617583,24176862,361008778,Q1z,541517217]⟩,⟨[Yb,Qh,Qa,Qb,Qf,Qe,QE,QwL,Q2,QA,QY,Vn,QD,VY],[6,109066758,367275199,761455989,Xr3,ZiX,WNb,72193532,36111844,180505739,(-72230888),36111844,24176862,36100816]⟩]
private theorem JQ:FQ.allOk 13 BB=true:=by decide +kernel
end ProximityPrize.SubmissionBinaryLower
namespace ProximityPrize.SubmissionBinaryLower.ube.ubf
set_option autoImplicit false
set_option maxHeartbeats 70000000
set_option maxRecDepth 7200
theorem uDd0:EvenRules53 128 ⟨324969157,162472158,-250649348,71175335,54149939,-125324674,-71690598,10785068,18049058,107146881,0,20000000500,5026,0,0,0,0⟩:=by
 constructor
 ·intro k r e w a H c b v i p T u h lev hb0 hz cost
  norm_num[ubJ] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have e2:=h.q.hc
  have e3:=h.q.hi
  have e4:=h.bi
  have e5:=h.pay.pole.1
  have e6:=h.q.he.2
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ez,ezr,erz,kz,kwz,az,ar⟩:=h.noG hz
  rcases cost with F|F|F
  ·rcases h.ucJ with ⟨I,W⟩|⟨I,W⟩|⟨I,W,a0,a4⟩|⟨I,W,a0,a4⟩|⟨I,W,a0,a4⟩|⟨I,W,a0,a4⟩|⟨I,W,a0,a4⟩
   ·exact jnp12 JM 0 e2 e3 h.q.hv.1 e4 h.so yn ay ezr erz az F I
   ·obtain D|D:=step53 w 0;exact jnp12 JM 1 e2 e3 e4 e5 un yn ezr kwz F D;obtain J|J:=h.byR74 0;exact jnp12 JM 2 e2 h.q.hv.1 h.so e5 ut ay ez erz F W D J;exact jnp12 JM 3 e2 e3 h.q.hv.1 e4 h.so e5 ut ay ez F W J
   ·rcases h.vCases with D|⟨D,Q,a5,a6,b7,c1⟩
    ·obtain J|J:=h.byR74 0;exact jLb fun A=>FQ.f5 JX 0 e6 F W a0 J;obtain K|K:=ubS (ubj a) (by decide) 1;exact jnp12 JM 4 e2 e3 e4 e5 ut ay az F W D J K;exact jnp12 JM 5 e2 e6 e3 e4 h.so e5 ut F D J K
    ·obtain ⟨ve,vr,vw,_⟩:=hz.hv D
     exact jnp12 JM 6 e2 e3 e4 e5 yn kz D c1 ve vr vw
   ·rcases h.vCases with D|⟨D,Q,a5,a6,b7,c1⟩
    ·obtain J|J:=h.byR74 0;exact jLb fun A=>FQ.f5 JX 0 e6 F W a0 J;obtain K|K:=ubS (ubj a) (by decide) 1;exact jnp12 JM 4 e2 e3 e4 e5 ut ay az F W D J K;exact jnp12 JM 5 e2 e6 e3 e4 h.so e5 ut F D J K
    ·obtain ⟨ve,vr,vw,_⟩:=hz.hv D
     exact jnp12 JM 6 e2 e3 e4 e5 yn kz D c1 ve vr vw
   ·rcases h.vCases with D|⟨D,Q,a5,a6,b7,c1⟩
    ·obtain J|J:=h.byR74 0;exact jLb fun A=>FQ.f5 JX 0 e6 F W a0 J;obtain K|K:=ubS (ubj a) (by decide) 1;exact jnp12 JM 4 e2 e3 e4 e5 ut ay az F W D J K;exact jnp12 JM 5 e2 e6 e3 e4 h.so e5 ut F D J K
    ·obtain ⟨ve,vr,vw,_⟩:=hz.hv D
     exact jnp12 JM 6 e2 e3 e4 e5 yn kz D c1 ve vr vw
   ·rcases h.vCases with D|⟨D,Q,a5,a6,b7,c1⟩
    ·obtain J|J:=h.byR74 0;exact jLb fun A=>FQ.f5 JX 0 e6 F W a0 J;obtain K|K:=ubS (ubj a) (by decide) 1;exact jnp12 JM 4 e2 e3 e4 e5 ut ay az F W D J K;exact jnp12 JM 5 e2 e6 e3 e4 h.so e5 ut F D J K
    ·obtain ⟨ve,vr,vw,_⟩:=hz.hv D
     exact jnp12 JM 6 e2 e3 e4 e5 yn kz D c1 ve vr vw
   ·rcases h.vCases with D|⟨D,Q,a5,a6,b7,c1⟩
    ·obtain J|J:=h.byR74 0;exact jLb fun A=>FQ.f5 JX 0 e6 F W a0 J;obtain K|K:=ubS (ubj a) (by decide) 1;exact jnp12 JM 4 e2 e3 e4 e5 ut ay az F W D J K;exact jnp12 JM 5 e2 e6 e3 e4 h.so e5 ut F D J K
    ·obtain ⟨ve,vr,vw,_⟩:=hz.hv D
     exact jnp12 JM 6 e2 e3 e4 e5 yn kz D c1 ve vr vw
  ·exact jnp12 JM 7 e2 h.q.he.1 e3 h.q.hv.1 e4 un ut yn ay erz az F
  ·exact jnp12 JM 8 e2 e6 e3 e4 h.so un ut yn ez kwz F
 ·intro k r e w a H G c b v i p T u h lev hb0 hg ie hw
  norm_num[ubJ] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have e2:=h.q.hc
  have e3:=h.q.hi
  have e4:=h.bi
  have e5:=h.q.he.2
  have e7:=h.pay.pole.1
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain F|F:=step53 k 2;rcases h.vCases with I|⟨I,W,a0,a4,c4,b5⟩;exact jnp13 JN 0 e2 e5 e3 e4 h.so un ut ue yn hg hw I;obtain D|D:=ubV hb0 (by decide) 0;obtain J|J:=step53 w (-1);obtain K|K:=step53 k 1;exact jnp13 JN 1 e2 e5 e3 e4 e7 yn hg I a0 a4 b5 K;exact jnp13 JN 2 e2 e5 e3 e4 e7 yn hg I a0 b5 J K;obtain K|K:=h.byR74 0;exact jLb fun A=>FQ.f4 J9 0 e5 a4 D J K;exact jnp13 JN 3 e2 e3 e4 h.so e7 yn hg ie F I b5 K;exact jLb fun A=>FQ.f5 JX 1 h.q.hv.2 hw F I D;obtain I|I:=h.byR74 0;obtain D|D:=ubV hb0 (by decide) 0;exact jnp13 JN 4 e2 e5 e3 e4 un ut uv yn hg F I D;exact jnp13 JN 5 e2 e5 e3 e4 un ut uv yn hg hw I D;obtain D|D:=step53 k 3;rcases h.vCases with J|⟨J,a2,b4,b9,c9,c5⟩;exact jnp13 JN 6 e2 e5 e3 e4 h.so un ut yn hg hw F J;obtain K|K:=ubV hb0 (by decide) 0;exact jnp13 JN 7 e2 e5 e3 e4 e7 yn hg F J b9 c5 K;exact jLb fun A=>FQ.f5 JX 2 h.q.hv.2 hw D J K;obtain J|J:=h.byR74 1;obtain K|K:=ubV hb0 (by decide) 0;exact jnp13 JN 8 e2 e5 e3 e4 un ut uv yn hg D J K;exact jnp13 JN 9 e2 e5 e3 e4 un ut uv yn hg hw J K;obtain K|K:=step53 k 4;rcases h.vCases with N|⟨N,c6,d3,c7,d4,d0⟩;exact jnp13 JN 10 e2 e5 e3 e4 h.so un ut yn hg hw D N;exact jnp13 JN 11 e2 e3 e4 e7 yn hg ie J K N c7 d0;obtain N|N:=h.byR74 2;obtain O|O:=ubV hb0 (by decide) 0;exact jnp13 JN 12 e2 e5 e3 e4 un ut uv yn hg K N O;exact jnp13 JN 13 e2 e5 e3 e4 un ut uv yn hg hw N O;exact jnp13 JN 14 e2 e5 e3 e4 h.so un ut uv yn hg hw N
 ·intro k r e w a H G c b v i p T u h lev hb0 high
  norm_num[ubJ] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have e2:=h.bi
  have e3:=h.q.hi
  have e4:=h.pay.pole.1
  have e5:=h.q.hc
  have e6:=h.q.he.2
  have e7:=h.so
  have e8:=h.q.hv.1
  have e9:=h.q.he.1
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have hg:=high.hi
  have ie:=high.src
  have hw:r+1≤w:=high.hw
  obtain ⟨lm,la,lb⟩:=h.peak high.toHigh53
  rcases h.vCases with F|⟨F,S,a3,b2,c3,a7⟩
  ·obtain I|I:=h.byR74 42;obtain D|D:=ubV hb0 (by decide) 2;exact jLb fun A=>FQ.f9 J2 1 e6 e8 h.q.hv.2 h.q.ha h.b0 e7 hg high.eq I D;exact jnp13 JN 15 e6 e8 h.q.ha e2 un ut yn cm hg lm high.w2 I D;rcases h.bucket hg with D|⟨D,Q⟩|⟨D,Q⟩|⟨D,Q⟩;rcases h.ubv high.toHigh53 with ⟨J,a2⟩|⟨J,a2,b4,b9⟩|⟨J,a2,b4,b9⟩|⟨J,a2,b4,b9,c9⟩|⟨J,a2,b4,b9,c9⟩;exact jnp13 JN 16 e5 e9 e3 e2 e7 av ay lm high.eq F I D J;obtain K|K:=step53 k 85;obtain N|N:=ubV hb0 (by decide) 2;exact jnp13 JN 17 e5 e6 e3 e2 e7 e4 ut yn hg la high.eq F N;exact jLb fun A=>FQ.f6 JU 0 high.eq I D a2 K N;obtain N|N:=ubS (ubj a) (by decide) 0;obtain O|O:=ubV hb0 (by decide) 2;exact jnp13 JN 18 e5 e6 e3 e2 e4 ut yn ay high.eq F D K O;exact jnp13 JN 19 e5 e3 e2 e4 ut ay high.eq F I D a2 N O;obtain O|O:=step53 w 171;obtain s|s:=ubV hb0 (by decide) 2;exact jnp13 JN 20 e5 e6 e3 e2 e4 ut ay high.eq F D K N s;exact jnp13 JN 21 e5 e6 e3 e2 e4 ut ya hg high.eq F N O s;obtain s|s:=ubV hb0 (by decide) 2;exact jnp13 JN 22 e5 e6 e3 e8 e2 e7 e4 ut ay high.eq D O s;exact jnp13 JN 23 e5 e3 e2 e4 ut ay high.eq F D a2 b4 O s;obtain K|K:=step53 a 2;obtain N|N:=ubS (ubj a) (by decide) 0;exact jLb fun A=>FQ.f8 J6 0 e3 ay high.eq F I D a2 b4 N;obtain O|O:=ubV hb0 (by decide) 2;exact jLb fun A=>FQ.f9 J2 0 e6 e3 e8 h.b0 e7 hg high.eq b4 K O;exact jnp13 JN 24 e5 e3 e2 e4 ut high.eq F I D a2 K N O;obtain N|N:=ubV hb0 (by decide) 2;exact jnp13 JN 25 e5 e6 e3 e8 e2 e7 e4 ut ay hg high.eq b4 N;obtain O|O:=step53 p 373;obtain s|s:=step53 e 0;exact jLb fun A=>FQ.f3 Bd 0 e3 F a2 s;exact jnp13 JN 26 e5 e3 e2 e4 ut ay high.w5 F I D K N s;obtain s|s:=step53 e 0;exact jLb fun A=>FQ.f3 Bd 0 e3 F a2 s;exact jnp13 JN 26 e5 e3 e2 e4 ut ay high.w5 F I D K N s;obtain K|K:=ubS (ubj a) (by decide) 0;exact jLb fun A=>FQ.f6 JU 1 e9 ay high.eq I D a2 K;obtain N|N:=ubV hb0 (by decide) 2;exact jnp13 JN 27 e5 e6 e8 e7 e4 ut ay hg ie hw high.eq a2 N;obtain O|O:=h.byR74 43;obtain s|s:=step53 k 106;exact jnp13 JQ 0 e5 e2 e4 ut ay ie lm high.eq F I D N s;exact jnp13 JQ 1 e5 e2 e4 ut ya lm high.eq F D a2 K O s;obtain s|s:=step53 k 106;exact jLb fun A=>FQ.f7 JV 0 e8 h.q.hv.2 ie high.w5 D N O s;exact jnp13 JQ 2 e5 e9 e3 e2 e4 ut ay high.eq high.w5 F D O s;obtain K|K:=ubS (ubj a) (by decide) 0;exact jLb fun A=>FQ.f6 JU 1 e9 ay high.eq I D a2 K;obtain N|N:=ubV hb0 (by decide) 2;exact jnp13 JN 27 e5 e6 e8 e7 e4 ut ay hg ie hw high.eq a2 N;obtain O|O:=h.byR74 43;obtain s|s:=step53 k 106;exact jnp13 JQ 0 e5 e2 e4 ut ay ie lm high.eq F I D N s;exact jnp13 JQ 1 e5 e2 e4 ut ya lm high.eq F D a2 K O s;obtain s|s:=step53 k 106;exact jLb fun A=>FQ.f7 JV 0 e8 h.q.hv.2 ie high.w5 D N O s;exact jnp13 JQ 2 e5 e9 e3 e2 e4 ut ay high.eq high.w5 F D O s;exact jnp13 JQ 3 e3 e2 e7 un ut yn lm la high.eq high.w2 F D Q;exact jnp13 JQ 4 e3 e2 e7 un ut yn lm la high.eq high.w2 F D Q;exact jnp13 JQ 5 e3 e2 e7 un ut yn cm lm la high.eq high.w2 F Q
  ·obtain I|I:=ubV hb0 (by decide) 2;obtain D|D:=h.byR74 51;exact jLb fun A=>FQ.f6 JU 2 e6 hg high.eq S b2 I D;exact jnp13 JQ 6 e3 e2 e7 e4 yn cm ie high.eq F S a7 I D;rcases h.bucket hg with D|⟨D,Q⟩|⟨D,Q⟩|⟨D,Q⟩;exact jnp13 JQ 7 e5 e6 e3 e2 e4 yn high.eq high.w2 F S a7 I D;exact jnp13 JQ 8 e6 e3 e2 e7 e4 yn high.eq high.w2 F S a7 D Q;obtain J|J:=h.byR74 128;exact jLb fun A=>FQ.f7 JV 1 e6 h.q.hv.2 high.eq high.w2 F S D J;exact jnp13 JQ 9 e3 e2 e7 e4 yn ie high.eq F S a7 D Q J;exact jnp13 JQ 10 e6 e3 e2 e7 e4 yn cm high.eq high.w2 F S a7 Q
end ProximityPrize.SubmissionBinaryLower.ube.ubf
end ProofsStableE12863

section ProofsStationaryG32Bound64
namespace ProximityPrize.SubmissionBinaryLower
private def Yh:FQ.R:=.lt (.add (.add (.add (.add (.add (.add (.add (.add (.add WQb (.mul 7130991 QH)) (.mul 8186014 WD)) WQH) (.mul (-4349901) WO)) (.mul 216028 QQ)) QdB) QiO) (.mul 478639 QS)) (.mul 256891 QP)) Qn
private def Yg:FQ.R:=.lt (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add WQb (.mul 7130991 QH)) (.mul 8186014 WD)) WQH) (.mul (-4349901) WO)) (.mul 216028 QQ)) (.mul 10562446 QF)) QdB) (.mul (-4226529) QK)) QiO) (.mul 478639 QS)) (.mul 256891 QP)) Qn
private def Yd:FQ.R:=.lt (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add WQb (.mul 7130991 QH)) (.mul 8186014 WD)) WQH) (.mul (-4349901) WO)) (.mul 216028 QQ)) (.mul 10562446 QF)) QdB) (.mul (-4226529) QT)) QiO) (.mul 478639 QS)) (.mul 256891 QP)) Qn
private def Yv:FQ.R:=.le (.sub QT QbD) QS
private def Yw:FQ.R:=.le (.add Q0a Qzo) QP
private def Yt:FQ.R:=.le W2x QpY
private def Yl:FQ.R:=.lt (.add (.add (.add (.add (.add XG9 QdB) QiO) XK7) (.mul 2944 QK)) XKQ) Qn
private def Yf:FQ.R:=.lt (.add (.add (.add (.add (.add (.add (.add XG9 (.mul 7981269 QF)) QdB) (.mul (-3741856) QK)) QiO) XK7) (.mul 2944 QT)) XKQ) Qn
private def Ya:FQ.R:=.lt (.add (.add (.add (.add (.add (.add (.add XG9 (.mul 7981269 QF)) QdB) (.mul (-3741856) QT)) QiO) XK7) (.mul 2944 Q0)) XKQ) Qn
private def Yx:FQ.R:=.le (.add (.k 36) Q1) QW
private def Ym:FQ.R:=.lt (.add (.add (.add (.add (.add (.add (.add XG9 (.mul 7981269 QF)) QdB) (.mul (-3741856) QT)) QiO) XK7) (.mul 2944 Wk)) XKQ) Qn
private def Yo:FQ.R:=.lt (.add (.add (.add (.add (.add (.add (.add XG9 (.mul 7981269 QF)) QdB) (.mul (-3741856) QK)) QiO) XK7) (.mul 2944 Q0)) XKQ) Qn
private def Yp:FQ.R:=.lt (.add (.add (.add (.add (.add (.add (.add XG9 (.mul 7981269 QF)) QdB) (.mul (-3741856) Q0)) QiO) XK7) (.mul 2944 Wk)) XKQ) Qn
private def Yq:FQ.R:=.eq Q9 (.sub (.add VC QK) QW)
private def Yy:FQ.R:=.ge (.mul 2 WrM) (.add (.mul 3 (.sub QK Q5)) QF)
private def Yu:FQ.R:=.le (.mul 32 WQd) ZU
private def Yz:FQ.R:=.le (.mul 32 WQe) ZU
private def YA:FQ.R:=.le (.mul 32 WxO) ZU
private abbrev Be:List FQ.C:=[⟨[Zh,Vi],[1,1]⟩]
private theorem Bv:FQ.allOk 1 Be=true:=by decide +kernel
private abbrev Bf:List FQ.C:=[⟨[QbV,Vi,Qgx],[1,1,1]⟩,⟨[.le W17 QI,Ww4,.le Q5 QaX],[1,1,2]⟩]
private theorem J8:FQ.allOk 2 Bf=true:=by decide +kernel
private abbrev Bm:List FQ.C:=[⟨[QZE,QUm],[1,1]⟩]
private theorem Ba:FQ.allOk 3 Bm=true:=by decide +kernel
private abbrev Bo:List FQ.C:=[⟨[Xo,Qb,Qr,QZw,Qa3],[3,2,1,1,2]⟩]
private theorem Bw:FQ.allOk 4 Bo=true:=by decide +kernel
private abbrev Bp:List FQ.C:=[⟨[Wz,WjT,Xdx,ZuX,Xet,ZSE],[2,(-1),(-2),1,1,4]⟩,⟨[ZdU,QMT,ZRa,.le QI (.k 36),Qkr,QmO],[12,1,6,10,(-6),2]⟩]
private theorem Bb:FQ.allOk 5 Bp=true:=by decide +kernel
private abbrev Bq:List FQ.C:=[⟨[Qk,Zei,ZeJ,Qgw,Zdh,We,ZeG],[6,1,6,6,(-7),5,11]⟩,⟨[Qc3,QwE,QRv,X96,W1x,ZH,QnH],[10,12,(-6),1,10,(-6),2]⟩,⟨[Xo,Qk,Xe,Qw,QlY,Zum,Wbk],[5,3,3,3,1,(-4),6]⟩,⟨[Xo,Qk,Xe,Qw,QlY,ZQy,Xff],[5,3,3,3,1,(-4),6]⟩,⟨[Xo,Qa,Qdm,Qax,Vd,Qll],[2,1,1,(-3),1,1]⟩,⟨[Qew,Qdm,Qax,Vd,Qk9],[1,1,(-5),1,1]⟩]
private theorem JY:FQ.allOk 6 Bq=true:=by decide +kernel
private abbrev Br:List FQ.C:=[⟨[Qk,Xe,Wkz,Qew,Zdl,ZQD,Zve,ZSM],[3,2,3,1,1,(-4),3,6]⟩,⟨[Qk,Xe,Qi,QkY,Qhj,ZQD,ZuY,WkG],[3,3,5,1,(-1),(-6),1,9]⟩,⟨[Xo,Qi,QkY,Qhj,Qdm,ZQD,Qgt,WkG],[29,24,7,(-3),3,(-34),12,51]⟩,⟨[Xo,Xe,Qhj,Qdm,ZQD,Qax,Vd,Qqn],[3,1,(-1),1,(-2),(-5),(-1),3]⟩,⟨[Xo,Xe,Qhj,Qdm,W0y,Qax,Vd,ZSw],[3,1,(-1),1,(-2),(-5),(-1),3]⟩]
private theorem J5:FQ.allOk 7 Br=true:=by decide +kernel
private abbrev Bs:List FQ.C:=[⟨[Qj,Qp,Qo,Qk,Qb8,Qud,Qf9,QiQ,ZQq],[14,6,1,2,2,2,5,(-1),1]⟩,⟨[Qj,Qp,Qo,Qk,Qb8,Qud,Qf9,QiQ,ZQr],[14,6,1,2,2,2,5,(-1),1]⟩,⟨[Qk,QWQ,Qew,QA7,Qsj,Qk9,Wbn],[3,1,3,1,2,2,1]⟩,⟨[Qk,Xe,Qgw,QEL,Qtp,Var,Yt,WFX],[12,8,4,4,12,8,3,12]⟩,⟨[Qd4,QEL,Qtp,Var,Yt,WP,QhH,Vup],[14,4,12,8,3,6,6,12]⟩]
private theorem JZ:FQ.allOk 8 Bs=true:=by decide +kernel
private abbrev Bt:List FQ.C:=[⟨[We,Qj,Qk,QcZ,Q6i,Qmo,WEJ,Vcc,Wxq],[7,5,2,2,6,(-3),1,1,3]⟩,⟨[Qd4,Qtp,Var,Yt,WP,VtD,Voj,.le WqS QJ,VuV,VcS],[168,(-44),(-88),9,84,4,4,124,8,164]⟩]
private theorem Bc:FQ.allOk 9 Bt=true:=by decide +kernel
private abbrev Bu:List FQ.C:=[⟨[Yh,Qc,Qb,Qf,Qe,Q6,Qi,QC,Qz,Qu,Wr,Qd,Ql,X7],[1,216028,29683602,2949410,20,2949710,3835513,5898221,3835813,2632662,(-1232171),478639,256891,Xt]⟩,⟨[Yh,Qc,Qo,Qj,Qw,Qf,Qe,Qg,Qs,QC,Wr,Qd,Ql,Qlm],[2,432056,94632714,Xvz,72938250,Qw9,40,XD6,ZJA,ZYU,(-56566222),957278,513782,172836288]⟩,⟨[Yh,Qc,Qa,Qb,Qe,Qg,Q6,Qi,Qz,Wr,Qd,Ql,Qg3,Qdc],[2,432056,ZqW,Qw9,40,VO,1,53593396,Q1s,8699802,957278,513782,22960586,22961784]⟩,⟨[Yh,Qc,Qp,Qb,Qf,Qe,Qg,Qs,Wr,Qd,Ql,Qdx,Qr,Zv],[2,432056,10041334,57612096,7653928,40,XD6,ZJA,1045874,957278,513782,15326154,20608576,30632812]⟩,⟨[Yh,Qc,Qj,Qb,Qe,Qg,Qs,QC,Qu,Wr,Qd,Ql,Qdx,Z4],[2,432056,2353208,Qw9,40,XD6,ZJA,17695262,22961784,(-14261982),957278,513782,7672226,10024234]⟩,⟨[Yh,Qc,Zf,Qj,Qp,Qw,Qb,Qe,Q6,Qi,Qs,Qu,Wf,Qhs],[4,864112,QVf,4706416,35390524,2396,Q0O,80,15342056,X2B,ZP,Z8D,(-7130991),WlS]⟩,⟨[Yh,Qc,Zf,Qj,Qp,Qw,Qb,Qe,Q6,Qi,Qs,Qu,QcY,QtA],[4,864112,QVf,4706416,35390524,2396,Q0O,80,15342056,X2B,ZP,Z8D,(-7130991),WlS]⟩,⟨[Yh,Qc,Zf,Qj,Qp,Qw,Qb,Qe,Q6,Qi,Qs,Qu,QkP,Qpb],[4,864112,QVf,4706416,35390524,2396,Q0O,80,15342056,X2B,ZP,Z8D,7130991,WlS]⟩,⟨[Yh,Qc,Zf,Qa,Qb,Qf,Qe,Qi,Qs,QC,WY,WQ,Qfk,QpN],[2,432056,957278,5265324,57620645,7645379,40,19992327774,VO,30632812,25647,15317605,2551661,513782]⟩]
private theorem J0:FQ.allOk 13 Bu=true:=by decide +kernel
private abbrev Bg:List FQ.C:=[⟨[Yh,Qc,Qa,Qb,Qe,Qg,Wr,Qd,Ql,QwP,QY,Qjf,QD,VU,QaB],[1,216028,WtT,QYc,20,Xt,(-18611883),478639,256891,11480892,Q1s,11480892,ZJA,15316406,26797897]⟩,⟨[Yh,Qc,Qp,Qb,Qf,Qe,Qg,Qs,QC,Qu,Wr,Qd,Ql,QZj,QHT],[6,1296168,20659870,193444864,2353208,120,29988491661,11508339,30072708,61825728,12660242,Znu,1541346,50739772,25369886]⟩,⟨[Yg,Zf,Qh,Qp,Z1,Qb,Qf,Qe,Qi,Qs,Qt,QIi,Qgq,We5,Qzc],[1,478639,4753960,12683744,7679265,31365803,1267209,20,10009044118,Xt,12880231,216028,6196143,256891,5103322]⟩,⟨[Yg,Zf,Qh,Qp,Qb,Qf,Qe,Qi,Qs,Qt,QIi,Qgq,Wf,Qpb,Qzc],[4,QVf,19015840,50734976,115224192,15307856,80,39995220392,ZP,10564844,864112,45262612,522937,WlS,30652308]⟩,⟨[Yg,Zf,Qh,Qp,Qb,Qf,Qe,Qi,Qs,Qt,QIi,QxC,Wf,Qpb,Qe2],[4,QVf,19015840,20082668,115224192,15307856,80,40025872700,ZP,41217152,864112,30652308,522937,WlS,14610304]⟩,⟨[Yg,Qh,Qp,Qb,Qf,Qe,Qi,Qs,Qt,QIi,QxC,Qip,QpM,WPy,Qd],[4,4405536,20082668,115224192,15307856,80,40025872700,ZP,41217152,864112,16042004,14610304,2559755,WlS,QVf]⟩,⟨[Yg,Zf,Qh,Qa,Qb,Qe,Qi,Qs,Qt,QIi,XY,QxC,ZJ,WPy,QkP],[4,QVf,18318288,8440388,129834496,80,40104396584,ZP,119741036,864112,697552,16042004,43133360,WlS,9864907]⟩,⟨[Yg,Zf,Qh,Qa,Qb,Qe,Qi,Qs,Qt,QIi,XY,QxC,ZJ,QNj,Qhs],[4,QVf,18318288,8440388,129834496,80,40104396584,ZP,119741036,864112,697552,16042004,43133360,6782215,WlS]⟩,⟨[Yg,Zf,Qh,Qa,Qb,Qe,Qi,Qs,Qt,QIi,XY,QxC,ZJ,QbC,Qpb],[4,QVf,18318288,8440388,129834496,80,40104396584,ZP,119741036,864112,697552,16042004,43133360,6782215,WlS]⟩,⟨[Yg,Qc,Qb,Qf,Qe,Q6,Qi,Qs,Qy,QU,Za,Qbk,QlE,Qr,Qdc],[1,216028,32512732,120280,20,4753960,XD6,Xt,1836920,797567,4226529,478639,256891,26961423,8727351]⟩,⟨[Yg,Qc,Qh,Qj,Qp,Qb,Qf,Qe,Qi,Qs,Qy,Za,Qbk,QlE,Qyf],[2,432056,9507920,25369886,25367488,49949019,15317005,40,19992327774,VO,16372028,8453058,957278,513782,Z3M]⟩,⟨[Yg,Qc,Qp,Qb,Qf,Qe,Qg,Qq,Qy,Za,Qbk,QlE,QY,QD,VZ],[1,216028,2111550,28806048,3826964,20,Xt,2909117,522937,4226529,478639,256891,10304288,ZJA,7663077]⟩,⟨[Yg,Qc,Zf,Qp,Qb,Qf,Qe,Qi,Qs,Qt,Qq,Za,Qg6,QET,Qxv],[4,864112,QVf,8446200,115224192,15307856,80,40025872700,ZP,41217152,11636468,16906116,522937,WlS,30652308]⟩,⟨[Yg,Qc,Zf,Qp,Qb,Qf,Qe,Qi,Qs,Qt,Qq,Za,Qbg,QUg,QcV],[4,864112,QVf,8446200,115224192,15307856,80,40025872700,ZP,41217152,11636468,16906116,522937,WlS,30652308]⟩,⟨[Yg,Qc,Zf,Qh,Qp,Qb,Qe,Qi,Qs,Qt,QA,QbN,Za,QbC,QtA],[12,2592336,WMK,26468404,106171572,Wit,240,119970097148,Vk,16130504,61322914,15289558,111876580,Xr5,WK8]⟩,⟨[Yg,Qc,Zf,Qh,Qp,Qb,Qe,Qi,Qs,Qt,QA,QbN,Za,Qpb,Qgn],[12,2592336,WMK,26468404,106171572,Wit,240,119970097148,Vk,16130504,61322914,15289558,111876580,WK8,Xr5]⟩,⟨[Yg,Zf,Qh,Qp,Qb,Qe,Qi,Qs,Qt,QA,QbN,WeL,Wxd,QgF,QRP],[12,WMK,26468404,106171572,Wit,240,119970097148,Vk,16130504,61322914,15289558,110148356,864112,WK8,Xr5]⟩,⟨[Yl,Qc,Qa,Qj,Qb,Qe,Qi,Qs,Qz,Qu,WY,Wr,Qd,Qv,Ql],[1,138180,6988788,1201,Qs2,20,10003598325,Xt,3598325,8686637,601,(-5465352),383907,2944,244161]⟩,⟨[Yl,Qc,Zf,QaJ,Qo,Qa,Qb,Qe,Qi,Qs,Wm,Qz,Qu,Wf,Qhs],[4,552720,QKg,11776,2404,27952750,Qmy,80,40014390898,ZP,2402,14390898,WWC,(-5465953),976644]⟩,⟨[Yl,Qc,Zf,QaJ,Qo,Qa,Qb,Qe,Qi,Qs,Wm,Qz,Qu,QcY,QtA],[4,552720,QKg,11776,2404,27952750,Qmy,80,40014390898,ZP,2402,14390898,WWC,(-5465953),976644]⟩,⟨[Yl,Qc,Zf,QaJ,Qo,Qa,Qj,Qb,Qe,Qi,Qs,Qz,Qu,QkP,Qpb],[4,552720,QKg,11776,2404,27955152,4804,Qmy,80,40014393300,ZP,ZCv,WWC,WYj,976644]⟩,⟨[Yl,Qc,Zf,QaJ,Qh,Qa,Qb,Qe,Qi,Qs,QC,WY,WQ,Qfk,QpN],[2,276360,767814,5888,10179026,21171824,QBY,40,19992803350,VO,14390898,17374476,7196650,1944839,488322]⟩]
private theorem JS:FQ.allOk 14 Bg=true:=by decide +kernel
private abbrev Bh:List FQ.C:=[⟨[Yh,Qc,Qb,Qe,Qg,Qs,WFQ,QC,Qu,Wr,Qd,Ql,QwP,Qdx,Qr,WFJ],[2,432056,Qw9,40,XD6,ZJA,5012117,12683145,17949667,(-19274099),957278,513782,5012117,17696460,12683143,5012117]⟩,⟨[Yd,Zf,Qh,Qp,Qv,Qb,Qf,Qe,Qi,Qs,XA,QrY,QhQ,V9,We5,Wj4],[20,ZtS,XcU,W5M,69785012,ZL1,WHR,400,XVP,QbE,W69,ZKo,103703828,2527379,ZaJ,91956924]⟩,⟨[Yd,Zf,Qh,Qp,Qv,Qb,Qf,Qe,Qi,Qs,XA,QrY,QhQ,Wf,Qpb,Wj4],[20,ZtS,XcU,W5M,69785012,ZL1,WHR,400,XVP,QbE,W69,ZKo,103703828,17940839,ZaJ,91956924]⟩,⟨[Yg,Qc,Qh,Qp,Qb,Qf,Qe,Qi,Qs,Qt,Qgq,QU,Qd,Zv2,Qpd,Qpi],[2,432056,9507920,25890425,58135033,7130991,40,19997087259,VO,4759485,22199250,522937,957278,7663077,513782,7663077]⟩,⟨[Yg,Qc,Qh,Qp,Qb,Qf,Qe,Qi,Qs,Qt,Qgq,QU,Zv4,QcB,QeR,Qpi],[2,432056,9507920,25890425,58135033,7130991,40,19997087259,VO,4759485,22199250,522937,7663077,957278,513782,7663077]⟩,⟨[Yg,Qc,Qh,Qp,Qb,Qf,Qe,Qi,Qs,Qt,Qgq,QU,Zv5,QcB,QlE,Qpi],[2,432056,9507920,25890425,58135033,7130991,40,19997087259,VO,4759485,22199250,522937,7663077,957278,513782,7663077]⟩,⟨[Yg,Qh,Qp,Qb,Qf,Qe,Q6,Qi,Qs,QIi,Qy,Ww,Yv,Qe2,Yw,Qpi],[1,3492339,7519291,28806048,3826964,20,1261621,XD6,Xt,216028,522937,3902832,478639,986747,256891,1249312]⟩,⟨[Yd,Qc,Qj,Qp,Qf,Qe,Qi,Qs,QhQ,Qq,QgI,XS,Qbu,QcY,Qd,XFq],[4,864112,358375000,123670392,33281048,80,X2B,ZP,80344884,29609660,48625500,151170576,(-48625500),33822283,QVf,WlS]⟩,⟨[Yd,Qc,Zf,Qh,Qp,Qb,Qf,Qe,Qi,Qs,QhQ,QgI,Qbu,Qg6,QET,QLA],[12,2592336,WMK,6307748,101465156,263238272,4706416,240,119953966644,Vk,72933108,61825728,(-61825728),11873099,WK8,11085956]⟩,⟨[Yd,Qc,Qh,Qp,Qb,Qf,Qe,Qi,Qs,Qt,QhQ,QgI,Qbu,QlV,Qd,QgF],[20,ZKo,3122276,W5M,453511728,15234664,400,199945449652,QbE,W69,99383268,91956924,(Xk6),17940839,ZtS,ZaJ]⟩,⟨[Yd,Qc,Zf,Qj,Qp,Qv,Qe,Qi,Qs,QhQ,Qq,QgI,Qbu,Qbg,QUg,WxG],[4,864112,QVf,258531856,73748820,84608480,80,X2B,ZP,282842892,46250184,Qw9,(-149874504),25502021,WlS,219138532]⟩,⟨[Yd,Qc,Zf,Qh,Qp,Qb,Qf,Qe,XA,Qbu,Zg,Qbg,QUg,Qr,Qo8,X7],[36,7777008,17231004,171142560,211432916,1021673276,153115156,720,46033356,(-46033356),60088332,12378659,9248076,232854300,199148512,XqH]⟩,⟨[Yd,Qc,Zf,Qh,Qa,Qb,Qe,Qi,Qs,Qbu,Zg,Qbg,QUg,Qr,Qo8,QPD],[4,864112,QVf,19015840,XlI,Q0O,80,X2B,ZP,Z8D,108753252,(-7130991),WlS,Xnc,WHR,Z8D]⟩,⟨[Yd,Qc,Zf,Qh,Qj,Qp,Qf,Qe,Qg,Qs,QhQ,Qbu,Qbg,QUg,Qij,QZx],[4,864112,QVf,564484492,650128000,250531052,Q0O,80,19992327774,7672226,674439036,(-345672576),58135033,WlS,ZL1,345672576]⟩,⟨[Yd,Qc,Qh,Qp,Qb,Qe,Qi,Qs,QnD,Qbu,QA,Zg,Va,Qd,Qhs,Qr],[12,2592336,26468404,106171572,Wit,240,119953966644,Vk,Z5M,91737348,46033356,111876580,(-21392973),WMK,WK8,77288736]⟩,⟨[Yd,Qc,Qh,Qp,Qb,Qe,Qg,Qbu,QA,Zg,Va,Qd,Qhs,QY,Qjf,QD],[12,2592336,57047520,75592456,Wit,240,Vk,Z5M,WHR,111876580,(-21392973),WMK,WK8,(-136765076),Z5M,46033356]⟩,⟨[Yd,Zf,Qh,Qp,Qb,Qf,Qe,Qi,Qs,QgI,Qbu,QJm,Qgf,QgF,Qr,QLr],[20,ZtS,3122276,W5M,453511728,15234664,400,199923277740,QbE,91956924,(Xk6),(-103703828),(-4320560),ZaJ,W69,17940839]⟩,⟨[Yd,Qh,Qp,Qb,Qf,Qe,Qi,Qs,QgI,Qbu,QJm,Qgf,QgF,Qr,QJj,Qd],[20,3122276,W5M,453511728,15234664,400,199923277740,QbE,91956924,(Xk6),(-103703828),(-4320560),ZaJ,W69,17940839,ZtS]⟩,⟨[Yd,Zf,Qh,Qp,Qb,Qe,XA,QnD,Qbu,QA,QJm,Qgf,QgF,Qr,Qg1,X7],[12,WMK,11123952,121516024,Wit,240,15344452,Z8D,122426252,15344452,109284244,(-2592336),WK8,169355448,Xr5,Vk]⟩,⟨[Yd,Zf,Qh,Qa,Qb,Qe,Qg,Qs,Qbu,QJm,Qgf,QgF,Qr,Qg1,Qst,QaV],[4,QVf,19015840,XlI,Q0O,80,19992327774,7672226,Z8D,107889140,(-864112),WlS,Xnc,7130991,Z8D,WHR]⟩,⟨[Yd,Zf,Qh,Qb,Qe,Qg,Qs,Qbu,QJm,Qgf,QgF,Qr,Qg1,QRM,QZR,Vmt],[12,WMK,116840410,Wit,240,Vk3,23016678,Z5M,109284244,(-2592336),WK8,351794166,Xr5,91392022,15799566,76612472]⟩,⟨[Yd,Zf,Qh,Qa,Qv,Qe,Qg,Qs,QnD,Qbu,QJm,Qgf,QgF,Qr,Qg1,WP],[12,WMK,3451726,262407894,23016678,240,Vk3,23016678,53595794,137770704,109284244,(-2592336),WK8,367593732,Xr5,Wit]⟩,⟨[Yd,Zf,Qh,Qp,Qb,Qe,Qg,Qs,QnD,Qbu,QJm,Qgf,QgF,Qr,WwS,ZuD],[2,957278,6607986,3433280,Qw9,40,XD6,ZJA,2899934,8699802,13820870,(-432056),513782,57832342,14261982,7672226]⟩,⟨[Yd,Zf,Qh,Qp,Qb,Qf,Qe,Qg,Qbu,QJm,Qgf,QgF,QY,Qjf,QD,QLr],[20,ZtS,XcU,W5M,ZL1,WHR,400,QbE,(Xk6),(-103703828),(-4320560),ZaJ,W69,(Xk6),76722260,17940839]⟩,⟨[Yd,Qh,Qp,Qb,Qf,Qe,Qg,Qbu,QJm,Qgf,QgF,QY,Qjf,QD,QJj,Qd],[20,XcU,W5M,ZL1,WHR,400,QbE,(Xk6),(-103703828),(-4320560),ZaJ,W69,(Xk6),76722260,17940839,ZtS]⟩,⟨[Yd,Zf,Qh,Qp,Qb,Qe,Qg,Qbu,QA,QJm,Qgf,QgF,QY,Qjf,QD,Qg1],[12,WMK,57047520,75592456,Wit,240,Vk,Z5M,WHR,109284244,(-2592336),WK8,(-136765076),Z5M,46033356,Xr5]⟩,⟨[Yd,Zf,Qh,Qp,Qb,Qf,Qe,Qi,Qs,Qt,QgI,Qbu,QA4,Qj9,QgF,QNh],[60,28718340,9366828,485153868,1360535184,45703992,1200,599836348956,QOB,66515736,275870772,(-275870772),(-306790924),ZKo,15413460,53822517]⟩,⟨[Yd,Qh,Qj,Qp,Qb,Qf,Qe,XA,QgI,Qbu,QA4,Qj9,QgF,Qww,Qd,X7],[60,86089088,10206524,485153868,1437257444,122426252,1200,76722260,199148512,(-275870772),(-306790924),ZKo,15413460,53822517,28718340,QOB]⟩,⟨[Yd,Qb,Qf,Qe,Qg,Qs,QgI,Qbu,QA4,Qj9,QgF,Qww,Qd,Qr,QRM,Qlu],[6,185505588,5507082,120,29988491661,11508339,2392701,21396651,67288364,432056,1541346,(-6746595),Znu,152197734,23789352,49920411]⟩,⟨[Yd,Qh,Qb,Qe,Qg,Qs,QnD,QgI,Qbu,QA4,Qj9,QgF,Qww,Qd,Qr,Zt],[12,155036858,299529432,240,Vk3,23016678,15234664,46033356,(-329364),(-12607260),864112,WK8,1623705,WMK,236546094,53085786]⟩,⟨[Yd,Qj,Qp,Qb,Qf,Qe,Qg,Qs,Qq,Qbu,QA4,Qj9,QgF,Qww,Qd,Quk],[12,979831632,209252448,161758728,229837416,240,Vk3,23016678,218823252,(-275870772),(-502751420),864112,WK8,93525735,WMK,275870772]⟩,⟨[Yd,Qh,Qp,Qb,Qe,Qg,Qbu,QA,QA4,Qj9,QgF,Qww,Qd,QY,Qjf,QD],[12,57047520,75592456,Wit,240,Vk,Z5M,WHR,110148356,864112,WK8,(-21392973),WMK,(-136765076),Z5M,46033356]⟩]
private theorem JR:FQ.allOk 15 Bh=true:=by decide +kernel
private abbrev Bi:List FQ.C:=[⟨[Yd,Zf,Qh,Qp,Qb,Qf,Qe,Qi,Qs,QnD,QgI,Qbu,QA,QlD,Qg2,QgF],[6,Znu,10013468,47565162,158532750,5520624,120,Vk3,QaY,2637943,15872349,(-7958520),12664953,1109638,1296168,1541346]⟩,⟨[Yf,Zf,Xf,Qh,Qp,Z1,Qb,Qf,Qe,Qi,Qs,QIi,Qgq,We5,Qzc,WfB],[1,383907,2944,31098669,23404513,7813179,15384422,291353,20,9996401675,Xt,138180,57765632,244161,30684654,26794976]⟩,⟨[Yf,Qc,Zf,Xf,Qh,Qa,Z1,Qb,Qe,Qi,Qs,Qt,We5,Qlu,Za,.le ZU (.mul 32 (.neg QmU))],[4,552720,QKg,11776,2821472,27955152,WWC,Qmy,80,40083886400,ZP,WjF,976644,ZCv,Xo0,291353]⟩,⟨[Yf,Qc,Zf,Xf,Qa,Qb,Qf,Qe,Qi,Qs,Qt,Qq,We5,Qlu,Za,.le (.mul 32 (.add (.neg QmU) Q1)) ZU],[4,552720,QKg,11776,48299648,Xy5,XmL,80,40028792952,ZP,43186252,8761512,976644,XtK,Xo0,2604393]⟩,⟨[Yf,Zf,Xf,Qh,Qa,Z1,Qb,Qf,Qe,Qi,Qs,Qt,We5,Qzc,ZQv,ZQG],[1,383907,2944,4303693,3390463,7813179,15384422,291353,20,10019806188,Xt,23404513,244161,3889678,(-4175680),(-138180)]⟩,⟨[Yf,Zf,Xf,Qh,Qa,Z1,Qb,Qf,Qe,Qi,Qs,Qt,We5,Qzc,WeL,Wxd],[1,383907,2944,4303693,3390463,7813179,15384422,291353,20,10019806188,Xt,23404513,244161,3889678,(-4129620),46060]⟩,⟨[Yf,Zf,Xf,Qh,Qa,Z1,Qb,Qf,Qe,Qi,Qs,Qt,We5,Qzc,QRU,Qg2],[1,383907,2944,4303693,3390463,7813179,15384422,291353,20,10019806188,Xt,23404513,244161,3889678,4037500,138180]⟩,⟨[Yf,Zf,Qh,Qa,Qb,Qf,Qe,Qi,Qs,Qt,QIi,Qgq,Wf,Qpb,QB,Qzc],[4,QKg,Z1y,13561852,Xy5,XmL,80,40037554464,ZP,51947764,552720,37537864,325539,976644,11776,XtK]⟩,⟨[Yf,Qc,Zf,Qh,Qa,Qb,Qe,Qi,Qs,Qt,Wf,Qpb,QB,Yx,Za,WF3],[4,552720,QKg,Z1y,Zbr,Qmy,80,40083886400,ZP,WjF,(-5465953),976644,11776,49142252,Xo0,WWC]⟩,⟨[Yf,Qc,Zf,Qh,Qa,Qb,Qf,Qe,Qi,Qs,Wf,Qpb,QB,Yx,Za,Qr],[4,552720,QKg,Z1y,39538136,Xy5,XmL,80,Vj3,ZP,325539,976644,11776,XtK,Xo0,51947764]⟩,⟨[Yf,Qc,Zf,Qh,Qa,Qb,Qe,Qg,Wf,Qpb,QB,Za,VmA,QY,QD,Vmy],[2,276360,767814,8607386,31352052,QBY,40,VO,3409805,488322,5888,7483712,7196650,Z8X,7196650,24571126]⟩,⟨[Yf,Zf,Xf,Qh,Qa,Qb,Qf,Qe,Qi,Qs,Qt,QIi,QxC,Wf,Qpb,Qe2],[4,QKg,11776,Z1y,39538136,Xy5,XmL,80,40037554464,ZP,51947764,552720,XtK,325539,976644,11561580]⟩,⟨[Yf,Xf,Qh,Qa,Qb,Qf,Qe,Qi,Qs,Qt,QIi,Qgq,QpM,WPy,Qd,Qzc],[4,11776,Z1y,13561852,Xy5,XmL,80,40037554464,ZP,51947764,552720,37537864,2604393,976644,QKg,XtK]⟩,⟨[Yf,Zf,Xf,Qh,Qa,Qb,Qe,Qi,Qs,Qt,QIi,XY,QxC,ZJ,WPy,QkP],[4,QKg,11776,17193368,62639892,62681696,80,40083800784,ZP,98194084,552720,21404,14414704,34663336,976644,8385183]⟩,⟨[Yf,Zf,Xf,Qh,Qa,Qb,Qe,Qi,Qs,Qt,QIi,XY,QxC,ZJ,QNj,Qhs],[4,QKg,11776,17193368,62639892,62681696,80,40083800784,ZP,98194084,552720,21404,14414704,34663336,5455251,976644]⟩,⟨[Yf,Zf,Xf,Qh,Qa,Qb,Qe,Qi,Qs,Qt,QIi,XY,QxC,ZJ,QbC,Qpb],[4,QKg,11776,17193368,62639892,62681696,80,40083800784,ZP,98194084,552720,21404,14414704,34663336,5455251,976644]⟩,⟨[Yf,Qc,Qa,Qw,XQ,Qb,Qe,Qi,Qs,Wm,QU,Za,Qbk,QJA,QlE,Qr],[4,552720,10740380,3295559,WYj,Qmy,80,40002821472,ZP,Z1y,651078,Xo0,QKg,11776,976644,95675388]⟩,⟨[Yf,Qc,Qa,Qb,Qf,Qe,Qg,Qq,Qy,Za,Qbk,QJA,QlE,QY,QD,VZ],[1,138180,12074912,12780029,2895746,20,Xt,2190378,325539,3741856,383907,2944,244161,10796563,3598325,6494071]⟩,⟨[Yf,Qc,Zf,Xf,Qo,Qa,Qb,Qf,Qe,Qi,Qs,Za,Qg6,QET,Qxv,Qr],[4,552720,QKg,11776,8761512,39538136,Xy5,XmL,80,Vj3,ZP,Xo0,325539,976644,XtK,51947764]⟩,⟨[Yf,Qc,Zf,Qa,Qb,Qf,Qe,Qi,Qs,Qt,Qq,Za,Qbg,QB,QUg,QcV],[4,552720,QKg,48299648,Xy5,XmL,80,40028792952,ZP,43186252,8761512,Xo0,325539,11776,976644,XtK]⟩,⟨[Yf,Qc,Zf,Xf,Qh,Qa,Qb,Qe,Qi,Qs,Qt,QA,QbN,Za,Qpb,Qgn],[12,ZDJ,WXA,35328,31288664,83865456,Qs6,240,120038228296,Vk,81408196,53357726,10177826,85613576,WVV,16397859]⟩,⟨[Yf,Zf,Xf,Qh,Qa,Qb,Qe,Qg,Qs,ZQv,ZQG,QgF,Qg1,Qr,QaV,QZ3],[4,QKg,11776,Z1y,Zbr,Qmy,80,19992803350,7196650,14414704,(-552720),976644,WYj,WjF,49142252,WWC]⟩,⟨[Yf,Zf,Xf,Qh,Qa,Qb,Qe,Qi,Qs,Qt,QA,QbN,WeL,Wxd,QgF,QRP],[12,WXA,35328,31288664,83865456,Qs6,240,120038228296,Vk,81408196,53357726,10177826,84508136,552720,WVV,16397859]⟩]
private theorem JT:FQ.allOk 15 Bi=true:=by decide +kernel
private abbrev Bj:List FQ.C:=[⟨[Yd,Qc,Qh,Qp,Qv,Qb,Qf,Qe,Qi,Qs,XA,QhQ,Qy,Qd,Qnu,Qpd,QJD],[20,ZKo,XcU,W5M,69785012,ZL1,WHR,400,XVP,QbE,W69,99383268,71763356,ZtS,Z3M,ZaJ,Z3M]⟩,⟨[Yd,Qc,Qh,Qp,Qv,Qb,Qf,Qe,Qi,Qs,XA,QhQ,Qy,Qof,QcB,QeR,QJD],[20,ZKo,XcU,W5M,69785012,ZL1,WHR,400,XVP,QbE,W69,99383268,71763356,Z3M,ZtS,ZaJ,Z3M]⟩,⟨[Yd,Qc,Qh,Qp,Qv,Qb,Qf,Qe,Qi,Qs,XA,QhQ,Qy,Qog,QcB,QlE,QJD],[20,ZKo,XcU,W5M,69785012,ZL1,WHR,400,XVP,QbE,W69,99383268,71763356,Z3M,ZtS,ZaJ,Z3M]⟩,⟨[Yd,Qh,Qp,Qv,Qb,Qf,Qe,Qi,Qs,XA,QrY,Qy,Qd,QsU,QhB,VaU,QJD],[20,XcU,W5M,69785012,ZL1,WHR,400,XVP,QbE,W69,ZKo,71763356,1997009,7575771,103703828,ZaJ,Z3M]⟩,⟨[Yd,Zf,Qp,Qb,Qe,Qg,Qs,Qq,QnD,Qbu,QJm,Qgf,QgF,Qr,.le (.sub (.sub (.add W3b Wlm) QnZ) Q0f) Q0,WwS,.le Q0 WQE],[10,ZK1,15681313,326330120,200,49980819435,19180565,139585155,33680235,120221270,145826610,(-2160280),2568910,151061642,ZJA,224754430,ZJA]⟩,⟨[Ya,Zf,VB,Qh,Qa,Z1,Qb,Qf,Qe,Qi,Qs,Qt,XA,QrY,QhQ,We5,Wj4],[1,383907,2944,4303693,7280141,33823,11494744,4181031,20,10012026832,Xt,3956123,3889678,138180,4175680,244161,3889678]⟩,⟨[Ya,Zf,Qh,Qj,Qv,Qf,Qe,Qi,Qs,QrY,QhQ,Wf,Qpb,QR,Wj4,.le QH QxD,WP],[6,2303442,25822158,103394858,42146776,62703602,120,59978410050,QaY,829080,62671496,(-307279),1464966,17664,42146776,93840602,31351048]⟩,⟨[Ya,Zf,Qh,Qv,Qb,Qf,Qe,Qi,Qs,QrY,QhQ,Wf,Qpb,QR,Wj4,Qr,Qa3],[20,WDV,Ztq,Q5A,375362408,WZF,400,199928033500,QbE,Zne,83784184,Zj0,WuY,58880,Q5A,XTr,WTq]⟩,⟨[Ya,Zf,Qh,Qa,Qv,Qb,Qe,Qi,Qs,QrY,Wf,Qpb,QR,Wj4,.le QW (.k 36),Qr,.le WkP QH],[4,QKg,Z1y,Zbr,7207352,Qmy,80,Vj3,ZP,552720,5023123,976644,11776,7207352,21404,WjF,41956304]⟩,⟨[Ya,Zf,Qh,Qa,Qb,Qf,Qe,Qi,Qs,Qt,XA,Wf,Qpb,QR,Wj4,QJm,Qgf],[20,WDV,Ztq,WTq,XW0,WZF,400,ZFb,QbE,ZOv,Q5A,Zj0,WuY,58880,Q5A,(-83784184),(-2763600)]⟩,⟨[Ya,Zf,Qh,Qa,Qb,Qf,Qe,Qi,Qs,Qt,XA,Wf,Qpb,QR,Wj4,QA4,Qj9],[20,WDV,Ztq,WTq,XW0,WZF,400,ZFb,QbE,ZOv,Q5A,Zj0,WuY,58880,Q5A,(-82862984),921200]⟩,⟨[Ya,Zf,Qh,Qa,Qb,Qf,Qe,Qi,Qs,Qt,XA,Wf,Qpb,QR,Wj4,QlD,Qg2],[20,WDV,Ztq,WTq,XW0,WZF,400,ZFb,QbE,ZOv,Q5A,Zj0,WuY,58880,Q5A,XCx,Zne]⟩,⟨[Ya,VB,Qh,Qa,Qb,Qf,Qe,Qi,Qs,Qt,XA,QrY,QhQ,QpM,WPy,Qd,Wj4],[20,58880,Ztq,WTq,XW0,WZF,400,ZFb,QbE,ZOv,Q5A,Zne,83784184,33823,WuY,WDV,Q5A]⟩,⟨[Yo,Qc,Qh,Qa,Qb,Qf,Qe,Qi,Qs,Qt,Qgq,QU,Qd,QnX,Zv2,Qpd,Qpi],[2,276360,8607386,6455387,25885597,WYj,40,20018777232,VO,25973882,18492572,325539,767814,5888,6494071,488322,6494071]⟩,⟨[Yo,Qc,Qh,Qa,Qb,Qf,Qe,Qi,Qs,Qt,Qgq,QU,Zv4,QcB,QR,QeR,Qpi],[2,276360,8607386,6455387,25885597,WYj,40,20018777232,VO,25973882,18492572,325539,6494071,767814,5888,488322,6494071]⟩,⟨[Yo,Qc,Qh,Qa,Qb,Qf,Qe,Qi,Qs,Qt,Qgq,QU,Zv5,QcB,QgE,QlE,Qpi],[2,276360,8607386,6455387,25885597,WYj,40,20018777232,VO,25973882,18492572,325539,6494071,767814,5888,488322,6494071]⟩,⟨[Yo,Qh,Qa,Qb,Qf,Qe,Qi,Qs,Qt,QIi,QU,Ww,Yv,.le (.sub QT Qkb) Q0,Qe2,Yw,Qpi],[2,8607386,14966193,25885597,WYj,40,20001755620,VO,8952270,276360,325539,8510806,767814,5888,1747320,488322,2238668]⟩,⟨[Ya,Qc,VB,Qh,Qj,Qf,Qe,Qi,Qs,QhQ,Qq,QgI,XS,Qbu,QcY,Qd,XFq],[4,552720,11776,2820468,61041996,11305500,80,Vj3,ZP,36430176,11304496,25698800,50565148,(-25698800),13036197,QKg,976644]⟩,⟨[Ya,Qc,Zf,VB,Qa,Qb,Qe,Qg,Qq,Qbu,Zg,Qg6,QET,Qxv,QY,Qjf,QD],[4,552720,QKg,11776,129380536,Qmy,80,ZP,66676432,WWC,84465328,(-5465953),976644,WZF,31603268,WWC,ZCv]⟩,⟨[Ya,Qc,Qh,Qa,Qb,Qf,Qe,Qi,Qs,Qt,QhQ,QgI,Qbu,QlV,Qd,QnX,QgF],[20,Zne,8145008,WTq,151695444,5962352,400,200083867184,QbE,XTr,XCx,Q5A,(XOs),Zj0,WDV,58880,WuY]⟩,⟨[Ya,Qc,Zf,Qh,Qa,Qb,Qf,Qe,Qi,Qs,QhQ,QgI,Qbu,Qbg,QR,QUg,Qr],[20,Zne,WDV,8145008,WTq,151695444,5962352,400,199928033500,QbE,XCx,Q5A,(XOs),Zj0,58880,WuY,XTr]⟩,⟨[Ya,Qc,VB,Qh,Qa,Qb,Qe,Qg,Qbu,QA,Zg,Va,Qd,Qhs,QY,Qjf,QD],[12,ZDJ,35328,51644316,104221108,Qs6,240,Vk,20355652,WZF,85613576,(-16397859),WXA,WVV,(-40725716),20355652,43179900]⟩,⟨[Ya,Qc,Zf,VB,Qh,Qa,Qb,Qe,Qg,Qbu,QA,Zg,QbC,QtA,QY,Qjf,QD],[12,ZDJ,WXA,35328,51644316,104221108,Qs6,240,Vk,20355652,WZF,85613576,16397859,WVV,(-40725716),20355652,43179900]⟩,⟨[Ya,Zf,VB,Qh,Qa,Qb,Qf,Qe,Qi,Qs,Qt,QgI,Qbu,QJm,Qgf,QgF,QLr],[20,WDV,58880,8145008,WTq,151695444,5962352,400,200083867184,QbE,XTr,Q5A,(XOs),(-83784184),(-2763600),WuY,Zj0]⟩,⟨[Ya,VB,Qh,Qa,Qb,Qf,Qe,Qi,Qs,Qt,QgI,Qbu,QJm,Qgf,QgF,QJj,Qd],[20,58880,8145008,WTq,151695444,5962352,400,200083867184,QbE,XTr,Q5A,(XOs),(-83784184),(-2763600),WuY,Zj0,WDV]⟩,⟨[Ya,Zf,VB,Qh,Qa,Qv,Qb,Qe,XA,QnD,Qbu,QJm,Qgf,QgF,Qg1,Qr,X7],[12,WXA,35328,9698714,62275506,7196650,Qs6,240,ZCv,41945602,104246856,83955416,(-1658160),WVV,16397859,280445800,Vk]⟩,⟨[Ya,Zf,VB,Qb,Qe,Qg,Qs,Qbu,QJm,Qgf,QgF,Qg1,Qr,QRM,QZR,W1O,QaV],[4,QKg,11776,Qmy,80,19992803350,7196650,76841384,168097472,(-552720),976644,35199407,66927648,45489332,31352052,118933816,91234684]⟩,⟨[Ya,Zf,VB,Qa,Qv,Qb,Qe,Qg,Qs,Qbu,QJm,Qgf,QgF,Qr,QZR,QHR,Z4],[2,767814,5888,17964192,6945290,QBY,40,9996401675,3598325,(-251360),6704632,(-276360),488322,42445920,6693930,10931906,4780474]⟩,⟨[Ya,Zf,VB,Qh,Qa,Qb,Qe,Qg,Qs,QnD,Qbu,QJm,Qgf,QgF,Qr,QHR,Qyg],[6,2303442,17664,12182938,53138496,ZtR,120,29989205025,10794975,13639220,40917660,48900496,(-829080),1464966,147419550,32795718,21589950]⟩,⟨[Ya,Zf,VB,Qo,Qb,Qe,Qg,Qs,Qq,QnD,Qbu,QJm,Qgf,QgF,Qg1,Qr,Quk],[12,WXA,35328,52576792,Qs6,240,59978410050,21589950,2494344,63535552,147426756,83955416,(-1658160),WVV,16397859,292344756,43179900]⟩,⟨[Ya,Zf,VB,Qa,Qb,Qe,Qg,Qq,Qbu,QJm,Qgf,QgF,Qg1,QY,Qjf,QD,Vg],[4,QKg,11776,129380536,Qmy,80,ZP,66676432,WWC,83912608,(-552720),976644,WYj,31603268,WWC,ZCv,WZF]⟩,⟨[Ya,Zf,VB,Qh,Qa,Qb,Qf,Qe,Qi,Qs,Qt,QgI,Qbu,QA4,Qj9,QgF,QNh],[20,WDV,58880,8145008,WTq,151695444,5962352,400,200083867184,QbE,XTr,Q5A,(XOs),(-82862984),921200,WuY,Zj0]⟩]
private theorem JP:FQ.allOk 16 Bj=true:=by decide +kernel
private abbrev Bk:List FQ.C:=[⟨[Ya,Qa,Qb,Qe,Qi,Qs,QnD,QgI,Qbu,QA,QA4,Qj9,QgF,Qd,QnX,Qr,Qlu],[4,27955152,40839288,80,Vj3,ZP,3926653,10931906,848053,1105181,588438,184240,976644,QKg,11776,50131352,2356213]⟩,⟨[Ya,Qa,Qb,Qe,Qg,Qq,Qbu,QA4,Qj9,QgF,Qww,Qd,QnX,QY,Qjf,QD,QPl],[4,129380536,Qmy,80,ZP,66676432,WWC,84096848,184240,976644,(-5465953),QKg,11776,31603268,WWC,ZCv,WZF]⟩,⟨[Ya,Zf,VB,Qh,Qa,Qb,Qf,Qe,Qi,Qs,Qt,XA,Qbu,QlD,Qg2,QgF,.le ZU (.mul 32 QlG)],[20,WDV,58880,Ztq,WTq,XW0,WZF,400,ZFb,QbE,ZOv,Q5A,(XOs),XCx,Zne,WuY,Zj0]⟩,⟨[Ya,Zf,VB,Qh,Qa,Qv,Qb,Qe,Qi,Qs,QnD,QgI,Qbu,Qg2,QgF,Yu,Qr],[8,3071256,23552,2898577,52218701,3691603,82599412,160,79971213400,Qwq,10127573,21403394,5287722,1105440,1953288,230209,110945824]⟩,⟨[Ya,Zf,VB,Qh,Qa,Qb,Qe,Qg,Qbu,QA,Qg2,QgF,Yu,WfC,QY,Qjf,QD],[4,QKg,11776,60021560,20471440,Qmy,80,ZP,(Xk4),Z7V,552720,976644,WYj,42806788,(-70650956),(Xk4),ZCv]⟩,⟨[Ya,Zf,VB,Qa,Qb,Qe,Qi,Qs,Qt,XA,Qq,Qbu,Qg2,QgF,Yu,QZD,.le Q9 (.k 176)],[4,QKg,11776,87147872,Qmy,80,40074410056,ZP,66352220,7483712,24443768,(Xk4),552720,976644,WYj,41658540,Z7V]⟩,⟨[Ya,Zf,VB,Qh,Qa,Qb,Qf,Qe,Qi,Qs,Qt,XA,Qbu,Qg2,QgF,.le ZU (.mul 32 QCE),.le XHP Q9],[2,767814,5888,8607386,10522782,20936915,10414635,40,20007768372,VO,3739454,3741856,(-3741856),276360,488322,2474341,10127573]⟩,⟨[Ya,Zf,VB,Qh,Qa,Qv,Qb,Qe,Qi,Qs,QnD,QgI,Qbu,Qg2,QgF,Yz,Qr],[8,3071256,23552,2898577,52218701,3691603,82599412,160,79971213400,Qwq,10127573,21403394,5287722,1105440,1953288,230209,110945824]⟩,⟨[Ya,Zf,VB,Qh,Qa,Qb,Qe,Qg,Qbu,QA,Qg2,QgF,Yz,.le Qaq (.mul 2 Q6X),QY,Qjf,QD],[4,QKg,11776,60021560,20471440,Qmy,80,ZP,(Xk4),Z7V,552720,976644,WYj,42806788,(-70650956),(Xk4),ZCv]⟩,⟨[Ya,Zf,VB,Qh,Qa,Qb,Qf,Qe,Qi,Qs,Qt,XA,Qbu,Qg2,QgF,.le (.mul 2 Xgy) Qaq,.le ZU (.mul 32 QFb)],[12,WXA,35328,11134024,103646984,145876636,Z7V,240,120127630816,Vk,103457308,22451136,(-22451136),ZDJ,WVV,40510292,4718473]⟩,⟨[Ya,Zf,VB,Qh,Qa,Qv,Qb,Qe,Qi,Qs,QnD,QgI,Qbu,Qg2,QgF,YA,Qr],[8,3071256,23552,2898577,52218701,3691603,82599412,160,79971213400,Qwq,10127573,21403394,5287722,1105440,1953288,230209,110945824]⟩,⟨[Ya,Zf,VB,Qh,Qa,Qb,Qe,Qg,Qbu,QA,Qg2,QgF,YA,.le Qaq (.mul 2 (.k 48)),QY,Qjf,QD],[4,QKg,11776,60021560,20471440,Qmy,80,ZP,(Xk4),Z7V,552720,976644,WYj,42806788,(-70650956),(Xk4),ZCv]⟩,⟨[Ya,Zf,VB,Qh,Qa,Qb,Qf,Qe,Qi,Qs,Qt,XA,Qbu,Qg2,QgF,.le (.mul 2 Xgz) Qaq,.le ZU (.mul 32 QBt)],[12,WXA,35328,11134024,103646984,145876636,Z7V,240,120127630816,Vk,103457308,22451136,(-22451136),ZDJ,WVV,40510292,4718473]⟩,⟨[Ya,Zf,VB,Qh,Qa,Qb,Qf,Qe,Qi,Qs,QgI,Qbu,QA,Qg2,QgF,.le (.mul 32 ZTk) ZU,VoD],[16,6142512,47104,68849480,117211238,185552074,5390630,320,159942426800,WZx,29934848,(-29934848),62954222,2210880,3906576,4201073,29925240]⟩,⟨[Ya,Zf,VB,Qh,Qa,Qb,Qf,Qe,Qi,Qs,Qt,XA,Qbu,Qg2,QgF,XFE,.le ZU (.mul 32 QnZ)],[12,WXA,35328,11134024,103646984,145876636,Z7V,240,120127630816,Vk,103457308,22451136,(-22451136),ZDJ,WVV,40510292,4718473]⟩,⟨[Ya,Zf,VB,Qh,Qa,Qb,Qf,Qe,Qi,Qs,QgI,Qbu,QA,Qg2,QgF,.le (.mul 32 WfS) ZU,.le Qaq (.mul 2 WbG)],[16,6142512,47104,68849480,117211238,185552074,5390630,320,159942426800,WZx,29934848,(-29934848),62954222,2210880,3906576,4201073,29925240]⟩,⟨[Ya,Zf,VB,Qh,Qa,Qb,Qf,Qe,Qi,Qs,Qt,XA,Qbu,Qg2,QgF,.le (.mul 2 WQj) Qaq,.le ZU (.mul 32 QFc)],[12,WXA,35328,11134024,103646984,145876636,Z7V,240,120127630816,Vk,103457308,22451136,(-22451136),ZDJ,WVV,40510292,4718473]⟩,⟨[Ya,Zf,VB,Qh,Qa,Qb,Qf,Qe,Qi,Qs,Qt,XA,QrY,Qbu,QA,QgF,.le (.mul 32 WQf) ZU],[8,3071256,23552,34429544,62484454,104417346,20988854,160,80028862608,Qwq,14405096,14414704,1105440,(-14414704),20946046,1953288,437479]⟩]
private theorem JW:FQ.allOk 16 Bk=true:=by decide +kernel
private abbrev Bl:List FQ.C:=[⟨[Ym,Qc,Qh,Qa,Qb,Qf,Qe,Qi,Qs,Qt,XA,QhQ,QU,Qd,Wbd,Qnu,Qpd,QJD],[20,Zne,Ztq,116506438,258855970,54659530,400,ZFb,QbE,ZOv,Q5A,XCx,29231674,WDV,58880,Xrb,WuY,Xrb]⟩,⟨[Ym,Qc,Qh,Qa,Qb,Qf,Qe,Qi,Qs,Qt,XA,QhQ,QU,Qof,QcB,QO,QeR,QJD],[20,Zne,Ztq,116506438,258855970,54659530,400,ZFb,QbE,ZOv,Q5A,XCx,29231674,Xrb,WDV,58880,WuY,Xrb]⟩,⟨[Ym,Qc,Qh,Qa,Qb,Qf,Qe,Qi,Qs,Qt,XA,QhQ,QU,Qog,QcB,QqI,QlE,QJD],[20,Zne,Ztq,116506438,258855970,54659530,400,ZFb,QbE,ZOv,Q5A,XCx,29231674,Xrb,WDV,58880,WuY,Xrb]⟩,⟨[Ym,Qh,Qa,Qb,Qf,Qe,Qi,Qs,Qt,XA,QrY,Qy,Qd,Wbd,QsU,QhB,VaU,QJD],[20,Ztq,WTq,XW0,WZF,400,ZFb,QbE,ZOv,Q5A,Zne,58463348,2845587,58880,4832553,83784184,WuY,Xrb]⟩,⟨[Yp,Qc,Zf,QgZ,Qh,Qa,Qb,Qe,Qi,Qs,WOY,WPC,QgE,QgI,Yq,Qg6,QET,QLA],[8,1105440,3071256,23552,63206536,27128508,27126500,160,79971213400,Qwq,28781796,28781796,125908444,Z8X,(-77921646),13638019,1953288,77916842]⟩,⟨[Yp,Qc,QgZ,Qh,Qa,Qb,Qe,Qi,Qs,WOY,WPC,Yy,Yq,Qb9,Va,Qd,Qhs,Qr],[12,ZDJ,35328,9698714,62275506,Qs6,240,119956820100,Vk,21589950,21589950,41945602,104246856,85613576,(-16397859),WXA,WVV,Z5s]⟩,⟨[Yp,Qc,Zf,QgZ,Qh,Qa,Qb,Qe,Qi,Qs,WOY,WPC,Yy,Yq,Qb9,QbC,QtA,Qr],[12,ZDJ,WXA,35328,9698714,62275506,Qs6,240,119956820100,Vk,21589950,21589950,41945602,104246856,85613576,16397859,WVV,Z5s]⟩,⟨[Yp,Zf,QgZ,Qa,Qb,Qe,Qg,Qs,WOY,WPC,Yq,QA,WeM,Qa6,QgF,Qr,QHR,Zv],[2,767814,5888,24658122,QBY,40,9996401675,3598325,251360,251360,(-251360),6693930,6704632,(-276360),488322,22364130,10931906,8607386]⟩]
private theorem J1:FQ.allOk 17 Bl=true:=by decide +kernel
end ProximityPrize.SubmissionBinaryLower
namespace ProximityPrize.SubmissionBinaryLower.ube.ubf
set_option autoImplicit false
set_option maxHeartbeats 70000000
set_option maxRecDepth 7200
theorem uDdw:Rules53 .g 32 ⟨35266273,2633261,-30632811,7130991,8186014,-15316406,-4349901,0,216028,10562446,0,5000000000,-4226529,20,478639,0,256891⟩:=by
 constructor
 ·intro k r e w a H c b v i p T u z L xT yT h lev hb0 hz cost
  norm_num[ubJ] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have e2:=h.q.hc
  have e3:=h.cz
  have e4:=h.bi
  have e5:=h.pay.pole.1
  have e7:=h.q.hv.2
  have e8:=h.q.hv.1
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ez,ezr,erz,kz,kwz,az,ar⟩:=h.noG hz
  change Zero45 _ _ _ _ _ at cost
  rcases cost with ⟨B,j,c2,b8⟩|⟨B,j⟩|⟨B,j⟩|⟨B,j⟩|⟨B,j⟩
  ·rcases h.ucJ with ⟨F,S⟩|⟨F,S⟩|⟨F,S,a3,b2⟩|⟨F,S,a3,b2⟩|⟨F,S,a3,b2⟩|⟨F,S,a3,b2⟩|⟨F,S,a3,b2⟩
   ·exact jnp13 J0 0 e2 e4 h.so e3 re un ez ezr erz B j b8 F
   ·obtain I|I:=step53 r 0
    ·obtain D|D:=step53 k (-1);exact jnp13 J0 1 e2 h.q.he.1 e8 h.q.hr h.so e3 e5 ut ez B j b8 D;exact jnp13 J0 2 e2 h.q.hi e4 e3 e5 re un ezr B j b8 I D
    ·rcases h.vCases with D|⟨D,Q,a5,a6,b7,c1⟩
     ·obtain J|J:=ubS (ubj a) (by decide) 0;exact jnp15 JR 0 e2 e4 e3 e5 ut ay ez erz B j b8 S I D J;obtain K|K:=step53 e 0;exact jnp13 J0 3 e2 e7 e4 h.so e3 e5 ut B j b8 I D K;exact jnp13 J0 4 e2 e8 e4 e3 e5 ut ez erz B j b8 I K
     ·obtain ⟨ve,vr,vw,_⟩:=hz.hv D
      exact jnp14 JS 0 e2 h.q.hi e4 e3 e5 B j b8 S D Q c1 ve vr
   ·exact jnp14 JS 1 e2 e7 e4 h.so e3 e5 ut ez erz B j b8 S a3
   ·exact jnp14 JS 1 e2 e7 e4 h.so e3 e5 ut ez erz B j b8 S a3
   ·exact jnp14 JS 1 e2 e7 e4 h.so e3 e5 ut ez erz B j b8 S a3
   ·exact jnp14 JS 1 e2 e7 e4 h.so e3 e5 ut ez erz B j b8 S a3
   ·exact jnp14 JS 1 e2 e7 e4 h.so e3 e5 ut ez erz B j b8 S a3
  ·exact jnp13 J0 5 e2 h.q.hL e8 e7 h.q.hr e4 e3 re un ut erz B j
  ·exact jnp13 J0 6 e2 h.q.hL e8 e7 h.q.hr e4 e3 re un ut erz B j
  ·exact jnp13 J0 7 e2 h.q.hL e8 e7 h.q.hr e4 e3 re un ut erz B j
  ·exact jnp13 J0 8 e2 h.q.hL h.q.hi e4 h.so e3 un ut ez kz kwz B j
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hb0 hg ie hw hf hp cost
  norm_num[ubJ] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have e2:=h.q.he.2
  have e5:=h.q.hL
  have e6:=h.q.hv.2
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ef,gr,her,lf⟩:=h.outside hg hw hf
  obtain ⟨cost,more⟩:=cost
  rcases cost with ⟨B,j⟩|⟨B,j⟩|⟨B,j,c2⟩|⟨B,j,c2⟩|⟨B,j⟩;rcases hf with F|F;exact jnp14 JS 2 e5 e2 e6 h.q.hK h.bi h.so h.cz un ut uv cm hg j F;exact jnp15 JR 1 e5 e2 e6 h.q.ha h.bi h.so h.cz un ut av cm hg B j F;rcases h.far1 hg more B with F|F;rcases hf with I|I;exact jnp14 JS 3 e5 e2 e6 h.bi h.so h.cz un ut uv cm hg B j I;exact jnp15 JR 2 e5 e2 e6 h.q.ha h.bi h.so h.cz un ut av cm hg B j I;exact jnp14 JS 4 e5 e2 e6 h.bi h.so h.cz un ut uv cm gr B j F;rcases hp with F|⟨F,S⟩|F;exact jLb fun A=>FQ.f3 Ba 0 B F;exact jnp14 JS 5 e2 e6 h.bi h.so h.cz un ut uv cm gr her B c2 S;exact jnp14 JS 6 e5 e2 h.q.hi h.bi h.cz un ut uv cm ef gr hw c2 F;exact jnp14 JS 7 e5 e2 h.q.hi h.bi h.cz un ut uv cm ef gr hw B c2;exact jnp14 JS 8 e5 e2 h.q.hi h.bi h.cz un ut uv cm ef gr hw B j
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hg ie hk hs hv hL hX cost
  norm_num[ubJ] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have e5:=h.q.he.2
  have e6:=h.q.hv.2
  have e7:=h.q.hc
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have rv:2*v≤r:=h.twoV73 hv
  obtain ⟨M,nu,lmu,xmu,nuq,rest,eqn⟩:=cost
  obtain U|U:=h.step hg
  ·specialize eqn U
   simp only[Mode53.spec,ubL,ubM] at eqn
   rcases eqn with ⟨V,o⟩|⟨V,o,a1,b3⟩|⟨V,o,a1,b3⟩|⟨V,o,a1⟩
   ·rcases nu with F|F;exact jnp16 JP 0 e7 e5 e6 h.q.ha h.bi h.so h.cz un ut av hg hk hL V o F;exact jnp15 JR 3 e7 e5 e6 h.bi h.so h.cz un ut uv hg hs hL V o F
   ·rcases nu with F|F;exact jnp16 JP 1 e7 e5 e6 h.q.ha h.bi h.so h.cz un ut av hg hk V o b3 F;exact jnp15 JR 4 e7 e5 e6 h.bi h.so h.cz un ut uv hg hs V o b3 F
   ·rcases nu with F|F;exact jnp16 JP 2 e7 e5 e6 h.q.ha h.bi h.so h.cz un ut av hg hk V o b3 F;exact jnp15 JR 5 e7 e5 e6 h.bi h.so h.cz un ut uv hg hs V o b3 F
   ·rcases h.vCases with F|⟨F,S,a3,b2,c3,a7⟩
    ·obtain I|I:=step53 w 1;obtain D|D:=step53 k (-1);exact jLb fun A=>FQ.f6 JY 0 h.q.hv.1 h.q.hs re ie hk I D;exact jnp14 JS 9 e7 h.bi h.so h.cz re un ut hk hs U V a1 F D;exact jnp14 JS 10 e7 e5 h.q.hv.1 e6 h.bi h.so h.cz un ut hk U V a1 I
    ·have vr:=hv F
     obtain I|I:=h.byR74 0;exact jLb fun A=>FQ.f2 J8 0 e5 vr I;exact jnp14 JS 11 e7 e6 h.bi h.so h.cz h.pay.pole.1 ie hk U V a1 F a7 I
  ·have y:=rest (by omega)
   simp only[Mode53.spec,ubL,ubM] at y
   rcases nu with F|F;exact jnp16 JP 3 e5 e6 h.q.ha h.bi h.so h.cz un ut av cm hk hL lmu U y F;exact jnp15 JR 6 e5 e6 h.bi h.so h.cz re un ut cm hk rv lmu U y F
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hb0 high cost
  norm_num[ubJ] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have e2:=h.q.hv.2
  have e3:=h.cz
  have e4:=h.bi
  have e5:=h.q.he.2
  have e6:=h.q.hL
  have e7:=h.so
  have e8:=h.q.hv.1
  have e9:=h.pay.pole.1
  have f0:=h.q.hc
  have g0:=h.q.ha
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have hg:=high.hi
  have ie:=high.src
  have hw:r+1≤w:=high.hw
  obtain ⟨lm,la,lb⟩:=h.peak high
  obtain ⟨rest,hb2,hb3,one,se⟩:=cost
  rcases h.bucket hg with U|⟨U,l⟩|⟨U,l⟩|⟨U,l⟩
  ·specialize one U
   simp only[Main,Mode53.spec,ubL,ubM] at one
   rcases one with ⟨V,o,a1,b3⟩|⟨V,o,a1⟩|⟨V,o,a1⟩|⟨V,o⟩|⟨V,o,a1,b3⟩|⟨V,o,a1⟩|⟨V,o,a1,_⟩|⟨V,o⟩
   ·exact jLb fun A=>FQ.f8 JZ 0 e8 e2 g0 h.b0 e7 hg hw high.eq V
   ·exact jLb fun A=>FQ.f8 JZ 1 e8 e2 g0 h.b0 e7 hg hw high.eq V
   ·exact jnp15 JR 7 f0 e8 e2 e7 e3 un ut hg ie la hw high.eq V o a1
   ·obtain F|F:=h.byR74 14;exact jnp15 JR 8 f0 e6 e5 e2 e4 e7 e3 un ut hg la high.eq V o F;exact jnp14 JS 12 f0 e6 e2 e4 e7 e3 un ut uv ie U V o F
   ·exact jnp15 JR 9 f0 e5 e2 e4 e7 e3 un ut uv hg la high.eq V o b3
   ·obtain F|F:=h.byR74 11;rcases h.vCases with I|⟨I,W,a0,a4,c4,b5⟩;obtain D|D:=step53 r 22;exact jnp15 JR 10 f0 e6 e8 e2 g0 e3 un ut hg ie la high.eq V a1 D;rcases h.ueM high with ⟨J,a2⟩|J|⟨J,a2,b4,b9⟩|⟨J,a2,b4,b9⟩;exact jnp15 JR 11 f0 e6 e5 e2 e4 e7 e3 av high.eq U V a1 I D J;exact jnp15 JR 12 f0 e6 e5 h.q.hi e4 e3 un ut high.eq U V a1 I D J;exact jnp15 JR 13 f0 e6 e5 e8 e2 e7 e3 e9 ut hg high.eq V a1 F a2;exact jLb fun A=>FQ.f9 Bc 0 e5 e8 h.b0 e7 hg high.eq V F b4;exact jLb fun A=>FQ.f6 JY 1 e5 hg high.eq V F W a4;exact jnp14 JS 13 f0 e6 e2 e4 e7 e3 un ut uv ie U V a1 F
   ·rcases h.vCases with F|⟨F,S,a3,b2,c3,a7⟩;exact jnp15 JR 14 f0 e5 e2 e4 e3 un ut lm high.eq high.w2 U V o a1 F;exact jnp15 JR 15 f0 e5 e2 e4 e3 e9 high.eq high.w2 U V o a1 F S a7
   ·rcases se U V with ⟨eq7,y7⟩|ge8
    ·simp only at y7
     exact jnp14 JS 14 f0 e6 e5 e2 e4 e3 un ut uv high.w2 high.w5 U V y7
    ·exact jnp14 JS 15 f0 e6 e5 e2 e4 e3 un ut uv high.w2 high.w5 U o ge8
  ·have y:=rest (by omega)
   simp only[Mode53.spec,ubL,ubM] at y
   rcases h.vCases with F|⟨F,S,a3,b2,c3,a7⟩;rcases hb2 U with I|⟨I,W⟩|I;exact jnp15 JR 16 e6 e5 e2 e4 e7 e3 un ut la high.eq U l y F I;exact jnp15 JR 17 e5 e2 e4 e7 e3 un ut la high.eq U l y F I W;rcases h.ubv high with ⟨D,Q⟩|⟨D,Q,a5,a6⟩|⟨D,Q,a5,a6⟩|⟨D,Q,a5,a6,b7⟩|⟨D,Q,a5,a6,b7⟩;exact jnp15 JR 18 e6 e5 e2 e4 e3 av lm high.eq high.w2 U l y F I D;obtain J|J:=h.byR74 20;exact jLb fun A=>FQ.f6 JY 2 e5 e8 e2 g0 lm U J;obtain K|K:=step53 a 0;obtain N|N:=step53 r 42;exact jLb fun A=>FQ.f5 Bb 0 g0 high.eq U Q J N;exact jnp15 JR 19 e6 e5 h.q.hi e4 e3 e9 ut high.eq U l y F I K N;exact jnp15 JR 20 e6 e5 e4 e3 e9 ut high.eq U l y F I Q a5 K;obtain J|J:=step53 b 0;exact jnp15 JR 21 e6 e5 h.q.hi g0 e3 e9 ut lm high.eq U l y F I J;exact jLb fun A=>FQ.f4 Bw 0 e5 e4 F Q J;obtain J|J:=ubS (ubj a) (by decide) 0;exact jLb fun A=>FQ.f8 JZ 2 e8 ay ie lm high.eq Q J;obtain K|K:=step53 k 44;exact jLb fun A=>FQ.f8 JZ 3 e8 e2 ie lm high.eq U I K;obtain N|N:=step53 p 70;exact jnp16 JP 4 e6 e2 e4 e3 e9 ut ie lm high.eq U l y F a6 K N;obtain O|O:=step53 r 43;exact jLb fun A=>FQ.f7 J5 0 e8 e2 ya ie lm U J O;exact jnp15 JR 22 e6 e5 e2 e4 e3 e9 ut lm high.eq U l y F K O;obtain J|J:=ubS (ubj a) (by decide) 0;exact jLb fun A=>FQ.f8 JZ 2 e8 ay ie lm high.eq Q J;obtain K|K:=step53 k 44;exact jLb fun A=>FQ.f8 JZ 3 e8 e2 ie lm high.eq U I K;obtain N|N:=step53 p 70;exact jnp16 JP 4 e6 e2 e4 e3 e9 ut ie lm high.eq U l y F a6 K N;obtain O|O:=step53 r 43;exact jLb fun A=>FQ.f7 J5 0 e8 e2 ya ie lm U J O;exact jnp15 JR 22 e6 e5 e2 e4 e3 e9 ut lm high.eq U l y F K O;rcases hb2 U with I|⟨I,W⟩|I;exact jnp15 JR 23 e6 e5 e2 e4 e7 e3 e9 high.eq U l y F S a7 I;exact jnp15 JR 24 e5 e2 e4 e7 e3 e9 high.eq U l y F S a7 I W;exact jnp15 JR 25 e6 e5 e2 e4 e3 e9 high.eq high.w2 U l y F S a7 I
  ·have y:=rest (by omega)
   simp only[Mode53.spec,ubL,ubM] at y
   rcases hb3 U with F|⟨F,S,a3⟩|F;exact jnp15 JR 26 e6 e5 e2 e4 e7 e3 un ut uv la high.eq U l y F;rcases h.vCases with I|⟨I,W,a0,a4,c4,b5⟩;rcases h.ubv high with ⟨D,Q⟩|⟨D,Q,a5,a6⟩|⟨D,Q,a5,a6⟩|⟨D,Q,a5,a6,b7⟩|⟨D,Q,a5,a6,b7⟩;exact jnp15 JR 27 e5 e8 e2 e4 e7 e3 av la high.eq U l y F S D;obtain J|J:=h.byR74 31;exact jLb fun A=>FQ.f6 JY 3 e5 e8 e2 g0 lm U J;exact jnp15 JR 28 e4 e7 e3 e9 ut la high.eq U l y F S I Q J;exact jnp15 JR 29 e5 e4 e3 e9 ut lm la high.eq U l y F S I Q;exact jnp15 JR 30 e8 e2 e4 e7 e3 e9 ut ie high.eq U l y F S Q;exact jnp15 JR 30 e8 e2 e4 e7 e3 e9 ut ie high.eq U l y F S Q;exact jnp15 JR 31 e5 e2 e4 e3 e9 high.eq high.w2 U l y F S I W b5;exact jnp14 JS 16 e6 e5 e2 e4 e3 un ut uv high.w2 high.w5 U l y F
  ·have y:=rest (by omega)
   simp only[Mode53.spec,ubL,ubM] at y
   exact jnp15 JT 0 e6 e5 e2 e4 e7 e3 un ut lm la high.eq high.w2 U l y
theorem uDdv:Rules53 .g 32 ⟨31351801,15676026,-24569925,5465953,6819610,-12284962,-3221285,0,138180,7981269,0,5000000000,-3741856,20,383907,2944,244161⟩:=by
 constructor
 ·intro k r e w a H c b v i p T u z L xT yT h lev hb0 hz cost
  norm_num[ubJ] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ez,ezr,erz,kz,kwz,az,ar⟩:=h.noG hz
  change Zero45 _ _ _ _ _ at cost
  rcases cost with ⟨B,j,c2,b8⟩|⟨B,j⟩|⟨B,j⟩|⟨B,j⟩|⟨B,j⟩;exact jnp14 JS 17 h.q.hc h.q.hi h.q.hv.1 h.bi h.cz un ut ezr erz kz B j c2 b8;exact jnp14 JS 18 h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hi h.bi h.cz un ut ue ezr erz B j;exact jnp14 JS 19 h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hi h.bi h.cz un ut ue ezr erz B j;exact jnp14 JS 20 h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hi h.q.hv.1 h.bi h.cz un ut ezr erz B j;exact jnp14 JS 21 h.q.hc h.q.hL h.q.hX h.q.he.2 h.q.hi h.bi h.cz un ut ez kz kwz B j
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hb0 hg ie hw hf hp cost
  norm_num[ubJ] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have e2:=h.cz
  have e3:=h.q.he.2
  have e4:=h.bi
  have e5:=h.q.hL
  have e6:=h.q.hi
  have e7:=h.so
  have e8:=h.q.hX
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ef,gr,her,lf⟩:=h.outside hg hw hf
  obtain ⟨cost,more⟩:=cost
  rcases cost with ⟨B,j⟩|⟨B,j⟩|⟨B,j,c2⟩|⟨B,j,c2⟩|⟨B,j⟩;rcases hf with F|F;obtain I|I:=h.byR74 31;exact jnp15 JT 1 e5 e8 e3 h.q.hv.2 h.q.hK e4 e7 e2 un ut cm hg j F I;rcases h.bucket hg with D|⟨D,Q⟩|⟨D,Q⟩|⟨D,Q⟩;obtain J|J:=ubV hb0 (by decide) (-9);exact jnp15 JT 2 h.q.hc e5 e8 e3 e6 h.q.hK e4 e2 un ut uv j I D J;exact jnp15 JT 3 h.q.hc e5 e8 e6 e4 e7 e2 un ut uv ie j I D J;exact jnp15 JT 4 e5 e8 e3 e6 h.q.hK e4 e7 e2 un ut uv j F D Q;exact jnp15 JT 5 e5 e8 e3 e6 h.q.hK e4 e7 e2 un ut uv j F D Q;exact jnp15 JT 6 e5 e8 e3 e6 h.q.hK e4 e7 e2 un ut uv j F D Q;exact jnp16 JP 5 e5 e8 e3 e6 h.q.hK e4 e7 e2 un ut uv av cm hg j F;rcases h.far1 hg more B with F|F;rcases hf with I|I;exact jnp15 JT 7 e5 e3 e6 e4 e7 e2 un ut uv cm hg B j F I;obtain D|D:=step53 r 36;rcases h.vCases with J|⟨J,a2,b4,b9,c9,c5⟩;obtain K|K:=step53 k 14;obtain N|N:=step53 b 0;exact jnp16 JP 6 e5 e3 h.q.hv.1 h.q.ha e7 e2 un ut cm hg B j F I K N;exact jnp16 JP 7 e5 e3 h.q.ha e4 e7 e2 un ut cm hg B j F I J N;exact jnp16 JP 8 e5 e3 e6 h.q.ha e4 e2 un ut cm B j F I D J K;exact jLb fun A=>FQ.f5 Bb 1 hg B I D a2 b9;rcases h.bucket hg with J|⟨J,a2⟩|⟨J,a2⟩|⟨J,a2⟩;obtain K|K:=step53 w 28;exact jnp15 JT 8 h.q.hc e5 e3 e6 e4 e2 un ut uv B j F D J K;rcases h.vCases with N|⟨N,c6,d3,c7,d4,d0⟩;exact jnp15 JT 9 h.q.hc e5 e3 e6 e4 e7 e2 un ut B j F D J N;obtain O|O:=step53 k 16;exact jLb fun A=>FQ.f2 J8 1 K c7 O;exact jnp15 JT 10 h.q.hc e5 e3 e6 e4 e2 h.pay.pole.1 B j F J K N d0 O;exact jnp16 JP 9 e5 e3 e6 e4 e7 e2 un ut uv av B j F I J a2;exact jnp16 JP 10 e5 e3 e6 e4 e7 e2 un ut uv av B j F I J a2;exact jnp16 JP 11 e5 e3 e6 e4 e7 e2 un ut uv av B j F I J a2;exact jnp15 JT 11 e5 e8 e3 e6 e4 e7 e2 un ut uv cm gr B j F;rcases hp with F|⟨F,S⟩|F;exact jLb fun A=>FQ.f3 Ba 0 B F;rcases hf with I|I;exact jnp15 JT 12 e8 e3 e6 e4 e7 e2 un ut uv cm hg B c2 S I;exact jnp16 JP 12 e8 e3 e6 e4 e7 e2 un ut uv av cm hg B c2 S I;exact jnp15 JT 13 e5 e8 e3 e6 e4 e2 un ut uv cm ef gr hw c2 F;exact jnp15 JT 14 e5 e8 e3 e6 e4 e2 un ut uv cm ef gr hw B c2;exact jnp15 JT 15 e5 e8 e3 e6 e4 e2 un ut uv cm ef gr hw B j
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hg ie hk hs hv hL hX cost
  norm_num[ubJ] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have e2:=h.q.hi
  have e5:=h.q.he.2
  have e7:=h.q.hc
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have rv:2*v≤r:=h.twoV73 hv
  obtain ⟨M,nu,lmu,xmu,nuq,rest,eqn⟩:=cost
  obtain U|U:=h.step hg
  ·specialize eqn U
   simp only[Mode53.spec,ubL,ubM] at eqn
   rcases eqn with ⟨V,o⟩|⟨V,o,a1,b3⟩|⟨V,o,a1,b3⟩|⟨V,o,a1⟩
   ·rcases nu with F|F;exact jnp17 J1 0 e7 e5 e2 h.bi h.so h.cz un ut uv av hg hs hL hX V o F;exact jnp16 JP 13 e7 e5 e2 h.bi h.so h.cz un ut uv hg hs hL hX V o F
   ·rcases nu with F|F;exact jnp17 J1 1 e7 e5 e2 h.bi h.so h.cz un ut uv av hg hs V o a1 b3 F;exact jnp16 JP 14 e7 e5 e2 h.bi h.so h.cz un ut uv hg hs V o a1 b3 F
   ·rcases nu with F|F;exact jnp17 J1 2 e7 e5 e2 h.bi h.so h.cz un ut uv av hg hs V o a1 b3 F;exact jnp16 JP 15 e7 e5 e2 h.bi h.so h.cz un ut uv hg hs V o a1 b3 F
   ·rcases h.vCases with F|⟨F,S,a3,b2,c3,a7⟩
    ·exact jnp15 JT 16 e7 e2 h.q.hr h.q.hs h.bi h.cz un ut ue hs U V o a1 F
    ·have vr:=hv F
     obtain I|I:=h.byR74 0;exact jLb fun A=>FQ.f2 J8 0 e5 vr I;exact jnp15 JT 17 e7 e2 h.bi h.so h.cz h.pay.pole.1 ie hk U V o a1 F a7 I
  ·have y:=rest (by omega)
   simp only[Mode53.spec,ubL,ubM] at y
   rcases nu with F|F;exact jnp17 J1 3 e5 e2 h.bi h.so h.cz un ut uv av cm hk hL hX lmu U y F;exact jnp16 JP 16 e5 e2 h.bi h.so h.cz un ut uv cm hs rv lmu xmu U y F
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hb0 high cost
  norm_num[ubJ] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have e2:=h.cz
  have e3:=h.bi
  have e4:=h.q.hi
  have e5:=h.q.he.2
  have e6:=h.q.hX
  have e7:=h.q.hL
  have e8:=h.so
  have e9:=h.pay.pole.1
  have f0:=h.q.hc
  have g0:=h.q.ha
  have g1:=h.q.hv.2
  have g2:=h.q.hv.1
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have hg:=high.hi
  have ie:=high.src
  have hw:r+1≤w:=high.hw
  obtain ⟨lm,la,lb⟩:=h.peak high
  obtain ⟨rest,hb2,hb3,one,se⟩:=cost
  rcases h.bucket hg with U|⟨U,l⟩|⟨U,l⟩|⟨U,l⟩
  ·specialize one U
   simp only[Main,Mode53.spec,ubL,ubM] at one
   rcases one with ⟨V,o,a1,b3⟩|⟨V,o,a1⟩|⟨V,o,a1⟩|⟨V,o⟩|⟨V,o,a1,b3⟩|⟨V,o,a1⟩|⟨V,o,a1,_⟩|⟨V,o⟩
   ·exact jLb fun A=>FQ.f8 JZ 0 g2 g1 g0 h.b0 e8 hg hw high.eq V
   ·exact jLb fun A=>FQ.f8 JZ 1 g2 g1 g0 h.b0 e8 hg hw high.eq V
   ·exact jnp16 JP 17 f0 e6 e5 g2 e8 e2 un ut hg ie la hw high.eq V o a1
   ·obtain F|F:=h.byR74 14;exact jnp17 J1 4 f0 e7 e6 e5 e4 e3 e2 un ut yn ya hg la high.eq V o F;rcases h.vCases with I|⟨I,W,a0,a4,c4,b5⟩;exact jnp15 JT 18 f0 e7 e6 h.q.he.1 e4 e3 e8 e2 un ut U V o F I;exact jnp16 JP 18 f0 e7 e6 e4 e3 e2 e9 ie high.eq U V o F I W b5
   ·exact jnp16 JP 19 f0 e5 e4 e3 e8 e2 un ut uv hg la high.eq V o a1 b3
   ·obtain F|F:=h.byR74 11;rcases h.vCases with I|⟨I,W,a0,a4,c4,b5⟩;exact jnp16 JP 20 f0 e7 e5 e4 e3 e8 e2 un ut hg la high.eq V o a1 I;exact jLb fun A=>FQ.f6 JY 1 e5 hg high.eq V F W a4;exact jnp15 JT 19 f0 e7 e4 e3 e8 e2 un ut uv ie U V o a1 F
   ·rcases h.vCases with F|⟨F,S,a3,b2,c3,a7⟩;exact jnp17 J1 5 f0 e6 e5 e4 e3 e2 un ut yn ya lm high.eq U V o a1 F;exact jnp16 JP 21 f0 e6 e5 e4 e3 e2 e9 high.eq high.w2 U V o a1 F S a7
   ·rcases se U V with ⟨eq7,y7⟩|ge8
    ·simp only at y7
     rcases h.vCases with F|⟨F,S,a3,b2,c3,a7⟩;exact jnp17 J1 6 f0 e7 e6 e5 e4 e3 e2 un ut yn ya lm high.eq U V y7 F;exact jnp16 JP 22 f0 e7 e6 e5 e4 e3 e2 e9 high.eq high.w2 U V y7 F S a7
    ·exact jnp15 JT 20 f0 e7 e6 e5 e4 e3 e2 un ut uv high.w2 high.w5 U o ge8
  ·have y:=rest (by omega)
   simp only[Mode53.spec,ubL,ubM] at y
   rcases hb2 U with F|⟨F,S⟩|F;exact jnp16 JP 23 e7 e6 e5 e4 e3 e8 e2 un ut uv la high.eq U l y F;exact jnp16 JP 24 e6 e5 e4 e3 e8 e2 un ut uv la high.eq U l y F S;rcases h.vCases with I|⟨I,W,a0,a4,c4,b5⟩;rcases h.ubv high with ⟨D,Q⟩|⟨D,Q,a5,a6⟩|⟨D,Q,a5,a6⟩|⟨D,Q,a5,a6,b7⟩|⟨D,Q,a5,a6,b7⟩;exact jnp16 JP 25 e7 e6 e5 e4 g0 e3 e2 av lm high.eq U l y F I D;obtain J|J:=step53 k 45;obtain K|K:=step53 r 42;exact jLb fun A=>FQ.f7 J5 1 g2 g1 g0 lm high.eq U Q K;exact jnp16 JP 26 e7 e6 e3 e2 e9 ut high.eq U l y F I Q a5 J K;obtain K|K:=step53 e 0;exact jnp17 J1 7 e7 e6 e4 e3 e2 e9 ut yn ya high.eq high.w2 U l y I J K;exact jnp16 JP 27 e7 e6 e4 g0 e3 e2 e9 ut high.eq U l y I a5 J K;obtain J|J:=step53 k 45;exact jLb fun A=>FQ.f8 JZ 4 e5 lm high.eq U F I Q J;obtain K|K:=step53 p 32;obtain N|N:=step53 w 85;exact jLb fun A=>FQ.f9 Bc 1 e5 high.eq U F I a5 a6 J K N;exact jnp16 JP 28 e7 e6 e5 e4 e3 e2 e9 ut lm high.eq U l y I J N;obtain N|N:=step53 r 42;exact jLb fun A=>FQ.f7 J5 2 e5 g0 lm high.eq high.w2 U Q N;obtain O|O:=step53 w 85;exact jnp15 JT 21 e7 e6 e5 e4 e3 e2 e9 ut U l y F I N O;exact jnp16 JP 28 e7 e6 e5 e4 e3 e2 e9 ut lm high.eq U l y I J O;exact jnp16 JP 29 e7 e6 h.q.he.1 e3 e2 e9 ut ie lm high.eq U l y F I Q;exact jnp16 JP 29 e7 e6 h.q.he.1 e3 e2 e9 ut ie lm high.eq U l y F I Q;rcases h.ubv high with ⟨D,Q⟩|⟨D,Q,a5,a6⟩|⟨D,Q,a5,a6⟩|⟨D,Q,a5,a6,b7⟩|⟨D,Q,a5,a6,b7⟩;exact jLb fun A=>FQ.f1 Bv 0 c4 D;obtain J|J:=h.byR74 21;exact jLb fun A=>FQ.f7 J5 3 e5 g1 high.eq high.w2 U I W J;exact jnp16 JP 30 e7 e6 e4 e3 e2 e9 ie high.eq U l y F I W b5 J;exact jLb fun A=>FQ.f6 JY 4 e5 e4 high.w2 I W a5;exact jLb fun A=>FQ.f6 JY 5 ie high.w2 I W Q;exact jLb fun A=>FQ.f6 JY 5 ie high.w2 I W Q
  ·have y:=rest (by omega)
   simp only[Mode53.spec,ubL,ubM] at y
   rcases hb3 U with F|⟨F,S,a3⟩|F;exact jnp16 JP 31 e7 e6 e5 e4 e3 e8 e2 un ut uv la high.eq U l y F;rcases h.vCases with I|⟨I,W,a0,a4,c4,b5⟩;obtain D|D:=h.byR74 31;exact jLb fun A=>FQ.f6 JY 3 e5 g2 g1 g0 lm U D;exact jnp16 JW 0 e4 e3 e2 un ut lm la high.eq high.w2 U l y S a3 I D;obtain D|D:=h.byR74 32;exact jLb fun A=>FQ.f7 J5 4 e5 g1 high.eq high.w2 U I W D;exact jnp16 JW 1 e4 e3 e2 e9 ie high.eq U l y F S a3 I W b5 D;exact jnp15 JT 22 e7 e6 e5 e4 e3 e2 un ut uv high.w2 high.w5 U l y F
  ·have y:=rest (by omega)
   simp only[Mode53.spec,ubL,ubM] at y
   obtain F|F:=ubV hb0 (by decide) 21;exact jnp16 JW 2 e7 e6 e5 e4 e3 e8 e2 un ut uv av high.eq U l y F;obtain I|I:=h.byR74 44;rcases h.vCases with D|⟨D,Q,a5,a6,b7,c1⟩;exact jnp16 JW 3 e7 e6 e5 e4 g0 e3 e2 un ut lm la high.eq l y F D;exact jnp16 JW 4 e7 e6 e5 e4 e3 e2 e9 high.eq high.w2 l y F I D Q c1;obtain D|D:=ubV hb0 (by decide) 22;obtain J|J:=step53 w 176;exact jnp16 JW 5 e7 e6 e4 e3 e2 un ut uv av ie high.eq l y F I J;exact jnp16 JW 6 e7 e6 e5 e4 e3 e8 e2 un ut uv av high.eq l y D J;obtain J|J:=h.byR74 46;rcases h.vCases with K|⟨K,b6,d5,d6,e0,e1⟩;exact jnp16 JW 7 e7 e6 e5 e4 g0 e3 e2 un ut lm la high.eq l y D K;exact jnp16 JW 8 e7 e6 e5 e4 e3 e2 e9 high.eq high.w2 l y D J K b6 e1;obtain K|K:=ubV hb0 (by decide) 23;exact jnp16 JW 9 e7 e6 e5 e4 e3 e8 e2 un ut uv av high.eq l y J K;obtain N|N:=h.byR74 48;rcases h.vCases with O|⟨O,d1,d7,d8,d9,d2⟩;exact jnp16 JW 10 e7 e6 e5 e4 g0 e3 e2 un ut lm la high.eq l y K O;exact jnp16 JW 11 e7 e6 e5 e4 e3 e2 e9 high.eq high.w2 l y K N O d1 d2;obtain O|O:=ubV hb0 (by decide) 24;exact jnp16 JW 12 e7 e6 e5 e4 e3 e8 e2 un ut uv av high.eq l y N O;obtain s|s:=h.byR74 50;exact jnp16 JW 13 e7 e6 e5 e4 e3 e8 e2 un ut la high.eq high.w2 l y O s;obtain a8|a8:=ubV hb0 (by decide) 25;exact jnp16 JW 14 e7 e6 e5 e4 e3 e8 e2 un ut uv av high.eq l y s a8;obtain b1|b1:=h.byR74 52;exact jnp16 JW 15 e7 e6 e5 e4 e3 e8 e2 un ut la high.eq high.w2 l y a8 b1;obtain a9|a9:=ubV hb0 (by decide) 26;exact jnp16 JW 16 e7 e6 e5 e4 e3 e8 e2 un ut uv av high.eq l y b1 a9;exact jnp16 JW 17 e7 e6 e5 e4 e3 e8 e2 un ut uv av cm high.eq high.w2 y a9
end ProximityPrize.SubmissionBinaryLower.ube.ubf
end ProofsStationaryG32Bound64
