import ProximityPrize.SubmissionBinaryLower.FarkasCore
import ProximityPrize.SubmissionBinaryLower.Extra53
import ProximityPrize.SubmissionBinaryLower.AffineZero68
import ProximityPrize.SubmissionBinaryLower.Rates85PayCore85
import ProximityPrize.SubmissionBinaryLower.Rates85TMoveShape69
set_option Elab.async false
set_option linter.all false
noncomputable section
open ProximityPrize.SubmissionBinaryLower.FQ renaming f14 → q0
open ProximityPrize.SubmissionBinaryLower.FQ renaming f11 → w0
open ProximityPrize.SubmissionBinaryLower.FQ renaming f13 → j0
private def qA1:Int:=3166186045
private def qA2:Int:=33550609
private def qA3:Int:=67107218
open ProximityPrize.SubmissionBinaryLower.uiD
private theorem jLb {a b:ℤ} (u:a<b→False):b≤a:=Int.not_lt.mp u
private theorem jXf {p:Prop} (u:False):p:=False.elim u
section UnitAffineLocal8x68
section
set_option maxHeartbeats 70000000
set_option maxRecDepth 6800
namespace ProximityPrize.SubmissionBinaryLower
private def Yj:FQ.R:=.lt (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.mul 1714412510 WN) (.mul 1583548609 QI)) (.mul (-3339644586) QJ)) (.mul 720463233 QH)) (.mul 949376561 WD)) (.mul (-1669823793) QF)) (.mul (-993948078) WO)) (.mul 33550609 QcG)) (.mul 318072363 QS)) (.mul 27592211 QP)) (.mul 6000 Q4)) Qn
private def Yk:FQ.R:=.le Qdv QK
private def Ye:FQ.R:=.lt (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.mul 1714412510 WN) (.mul 1583548609 QI)) (.mul (-3339644586) QJ)) (.mul 720463233 QH)) (.mul 949376561 WD)) (.mul (-1669823793) QF)) (.mul (-993948078) WO)) (.mul 33550609 QcG)) (.mul 318072363 QS)) (.mul 2531130729 QF)) (.mul 27592211 QP)) (.mul 6000 Q4)) (.mul 6000 QK)) Qn
private def YW:FQ.R:=.le Qh7 (.mul 1024 Qn)
private def YX:FQ.R:=.le Qdv QQ
private def YY:FQ.R:=.le Q3n (.mul 1024 Zn)
private def Yh:FQ.R:=.eq QK Qdv
private def YZ:FQ.R:=.le (.add (.k 682) Q1) QW
private def Yl:FQ.R:=.le (.mul 1024 Q25) Qh7
private def YG:FQ.R:=.le Qaq WQ5
private def Yr:FQ.R:=.le Qh7 (.mul 1024 Zn)
private def Y0:FQ.R:=.le (.mul 2 (.add (.k 409) Q1)) Qaq
private def Y1:FQ.R:=.le QH (.k 614)
private def Y2:FQ.R:=.le (.add (.k 614) Q1) QH
private def Y3:FQ.R:=.le (.mul 2 Xgw) Qid
private def Y4:FQ.R:=.le (.mul 1024 Q25) WGG
private def Y5:FQ.R:=.le (.add (.k 854) Q1) QH
private def Y6:FQ.R:=.le Qaq (.mul 2 (.k 345))
private def Y7:FQ.R:=.le (.mul 2 (.add (.k 345) Q1)) Qaq
private def Y8:FQ.R:=.le ZUN Qvo
private def Y9:FQ.R:=.eq QK Qvl
private def Ja:FQ.R:=.eq QK QW6
private def Jb:FQ.R:=.le (.sub QK Qdv) QS
private abbrev Uu:List FQ.C:=[⟨[Vi,Zh],[1,1]⟩]
private theorem Uq:FQ.allOk 1 Uu=true:=by decide +kernel
private abbrev UJ:List FQ.C:=[⟨[Qtw,QGC,Zh],[1,1,2]⟩,⟨[Vi,Qgx,Qjd],[1,1,1]⟩]
private theorem Up:FQ.allOk 2 UJ=true:=by decide +kernel
private abbrev UK:List FQ.C:=[⟨[Qa,QBe,WP,Qr],[2,1,1,3]⟩,⟨[XM,QBe,WP,Qc3],[2,1,1,3]⟩]
private theorem Um:FQ.allOk 3 UK=true:=by decide +kernel
private abbrev UL:List FQ.C:=[⟨[Qa3,QZw,Qb,Qr,Xo],[2,1,2,1,3]⟩,⟨[Qa,Qgt,.le (.mul 2 (.add (.k 342) Q1)) Qid,WP,.le QJ (.k 686)],[2,1,3,1,3]⟩]
private theorem Un:FQ.allOk 4 UL=true:=by decide +kernel
private abbrev UM:List FQ.C:=[⟨[W0h,ZdH,ZdI,Q2R,Qc3],[2,2,1,1,1]⟩,⟨[Qax,Xe,.le (.mul 1024 QBs) XKw,Wbr,QLH],[-2,2,1,2,2]⟩]
private theorem Ur:FQ.allOk 5 UM=true:=by decide +kernel
private abbrev UN:List FQ.C:=[⟨[Qax,Vd,Qew,Qk9,Qdm],[-5,1,1,1,1]⟩]
private theorem Us:FQ.allOk 6 UN=true:=by decide +kernel


private abbrev Uv:List FQ.C:=[⟨[QlY,Xe,Qew,Qk,Qw,Vnq,.le QJ (.k 682)],[1,2,1,3,3,4,6]⟩,⟨[Qmo,QcZ,Qp,Qk,Qj,QM,YX,YY,.le WD WQ5,We],[-3,1,3,1,7,3,6,1,5,5]⟩,⟨[Qhj,QkY,Xe,Qew,Qk,QZv,Qk9,ZSx],[3,2,4,2,6,2,3,3]⟩,⟨[.eq Q3 Qvl,QlY,Xe,Qk,Qw,ZSx,Xo],[-4,1,3,3,3,6,5]⟩,⟨[XEr,QlY,Xe,Qk,Qw,ZSx,Xo],[-4,1,3,3,3,6,5]⟩]
private theorem Uh:FQ.allOk 11 Uv=true:=by decide +kernel
private abbrev Uw:List FQ.C:=[⟨[QlY,Xe,Qk,Qw,.le Wln Q3,ZSx,Xo],[1,3,3,3,4,6,5]⟩,⟨[Qax,Qhj,Vd,Xe,QZv,ZSx,Xo,Qdm],[-5,-1,-1,1,2,3,3,1]⟩,⟨[Qmo,QcZ,Qnk,Qk,Qj,YX,Wfg,.le (.mul 2 (.add (.k 409) Q1)) WD,YY,.le QW (.k 820)],[-3,1,3,1,7,6,3,3,1,8]⟩,⟨[Qhj,W0v,Qa,Qgt,Y3,Qll,WP,We],[3,6,8,1,9,3,4,6]⟩,⟨[.eq QQ Qdv,QDD,QhH,Y4,Vs1,Zef,Wbo,Zh,WP,.le QJ (.k 853)],[60,3,13,45,9,18,9,73,13,90]⟩,⟨[QT5,QZv,.le XKp WD,VbX,.le Qhe (.mul 2 (.k 343)),Wkz,Zh,Qc3],[-5,6,5,1,9,5,5,7]⟩,⟨[W0v,QhH,Y4,.le (.mul 2 (.add (.k 343) Q1)) QjD,QwJ,Zh,WP,.le QJ (.k 854)],[8,2,5,2,2,6,2,10]⟩,⟨[Qhj,W0v,.le (.add (.k 1371) Q1) QW,Qgt,Q2O,Zh,WP,.le Q3 QxD],[12,36,27,2,3,11,2,12]⟩,⟨[WES,Qkr,Vmb,.le (.add (.k 1228) Q1) QJ,QmO,.le ZUO (.mul 1024 Zn)],[2,2,4,5,1,1]⟩,⟨[Qax,Qhj,Vd,W0v,Qa,Y3,Qll,Qdm],[-1,2,5,4,5,6,3,1]⟩]
private theorem Uo:FQ.allOk 11 Uw=true:=by decide +kernel
private abbrev Ux:List FQ.C:=[⟨[Wr,Qz,QC,Qf,Qu,QE,Qd,Ql,Qj,W8,QcE,Qb,QX,Yj],[-7598529172,135178206,1046837612,523514812,18855869698,329346509,3816868356,331106532,1047257636,805286616,73260799,1046852000,73260799,12]⟩,⟨[QC,Qf,Qu,QE,Qe,Qd,Ql,Qj,Qw,WY,Qm,.le QH (.k (-1)),Yj],[1613479232,ZmZ,1726168354,Wi7,Wr9,Q9O,WMG,4495342960,172584768,2530952492,WhM,1613481630,2]⟩,⟨[Wr,.le (.add (.k (-1)) Q1) QH,QE,Qa,Qe,Qd,Ql,Qm,Qb,Qr,Qg3,Q6,Yj],[1987896156,3428822622,Wi7,3167097218,Wr9,Q9O,WMG,WhM,ZmZ,6679289172,3428790620,3339647586,2]⟩,⟨[Wr,QC,Qdx,Qu,Qe,Qd,Ql,Qm,QdY,Qb,Qr,Qfh,QX,Yj],[-1616376686,86275184,261757406,3253372402,Wr9,Q9O,WMG,WhM,108349002,ZmZ,86269184,175450220,175450220,2]⟩,⟨[Wr,QC,Qdx,Qu,Qe,Qd,Ql,Qj,Qby,Qm,QkH,Qb,Yj],[-1440926466,261725404,261757406,3428822622,Wr9,Q9O,WMG,440081476,Wi7,WhM,350900440,ZmZ,2]⟩,⟨[Wr,QC,Qf,Qu,Qe,Qd,Ql,VZ,Qm,Qb,Qr,Qfh,QX,Yj],[-4000568240,322115152,261757406,9299891994,WBJ,WAn,W5V,396935612,WDB,523426000,68938752,WcZ,WcZ,6]⟩,⟨[Wr,QY,VU,Vn,QE,Qa,Qe,Qd,Ql,QaB,Qb,Qfh,QD,Yj],[-2434874544,3339644586,1669823793,1714411311,qA2,1583548609,qA3,X0k,W77,3384251105,130863901,1714411311,WhM,1]⟩,⟨[Wr,QC,Qf,Qix,QjH,Qk,Qe,Qd,Ql,Qj,Qm,Qb2,QX,Yj],[12599910178,10018942758,6768472606,13605997970,6903650812,5983289200,WBJ,WAn,W5V,17054965666,WDB,10220253606,WcZ,6]⟩,⟨[Wr,Qe0,Qf,Qa,Qe,Qd,Ql,VZ,Qm,QcE,Qr,Qh,QX,Yj],[1591965918,2509436780,ZmZ,2509439178,Wr9,Q9O,WMG,306787204,WhM,Wi7,5632377964,3032860382,Wi7,2]⟩,⟨[QY,VU,QE,Qa,Qe,Qd,Ql,QaB,WY,Qb,QD,XN,Yj],[1898718120,1669823793,qA2,863085376,qA3,X0k,W77,949376561,720463233,130863901,WhM,993948078,1]⟩,⟨[Wr,Qf,Qa,Qk,Qe,Qd,Ql,VZ,Qm,QcE,Qr,Qh,QX,Yj],[2266460974,3294620186,7194,2509436780,WBJ,WAn,W5V,3429798392,WDB,WcZ,6859386772,6589144366,WcZ,6]⟩]
private theorem Ug:FQ.allOk 13 Ux=true:=by decide +kernel
private abbrev Uy:List FQ.C:=[⟨[Wr,Qe0,Qa,Qe,Qd,Ql,VZ,Qm,QcE,Qb,Qr,Qh,QX,Yj],[1853693720,3294620186,3032894782,Wr9,Q9O,WMG,Z8v,WhM,Wi7,ZmZ,6679289172,3294588184,Wi7,2]⟩,⟨[Wr,QC,Qe0,Qf,Qix,Qu,Qe,Qd,Ql,Qm,Qv2,Qb,QX,Yj],[-51198042836,19648043296,14053603508,6019153274,31204205666,188535280722,7036138305,40077117738,2590829026,1419371163,442894780,10469698252,4227376734,126]⟩,⟨[Wr,QC,Qe0,Qf,Qix,Qu,Qk,Qe,Qd,Qm,Qzd,Qh,QX,Yj],[3605577082,3152954492,2605652236,1520354454,5593060656,5401747604,735171048,WBJ,WAn,WDB,Xb7,1050357497,WcZ,6]⟩,⟨[Qch,QC,Qf,Qu,Qe,Qd,Qo,.le Qdv Qh7,Qm,QcE,Qb,WJ,QX,Yj],[WMG,2569346108,65309442,1924352648,Wr9,Q9O,1209235592,875891479,WhM,122285640,196418360,1726183432,Wi7,2]⟩,⟨[QC,Qf,WQ,QE,Qa,Qk,Qe,Qd,Ql,.le Qh7 (.k (-1024)),WK,Qh,Yj],[6502814636,3383763220,3116334118,WcZ,3386487712,2598579814,402643308,WAn,W5V,2848129683,135178206,3516128122,6]⟩]
private theorem Ut:FQ.allOk 13 Uy=true:=by decide +kernel
private abbrev UB:List FQ.C:=[⟨[Qf,Qq,QE,Qk,Qe,Qd,Ql,Qw,Qo,Yk,Xq,Qr,WJ,Ye],[720463233,22527303,Wi7,458735431,134214436,Q9O,WMG,608790498,1700086569,12000,WhM,3774908937,1267432923,2]⟩,⟨[QY,Qf,Qq,QE,Qa,Qk,Qe,Qd,Ql,Qry,Yk,YW,QD,Ye],[384911804,1142940874,1722613872,Wi7,1722616270,881213072,134214436,Q9O,WMG,1053797840,12000,422477641,Z8v,2]⟩,⟨[Qch,QkC,Qq,Zk,QE,Qa,Qe,Qd,Qi,Yk,YW,QkH,Qb,Qh,Ye],[W77,2045517843,3312052375,W77,qA2,4040242443,qA3,X0k,60246932,6000,552158461,154940361,130863901,2578093589,1]⟩,⟨[Qch,Qq,Zk,QE,Qa,Qd,Qi,Yk,.le (.mul 1024 QBs) Qh7,W1u,QkH,Qb,Qh,WJ,Ye],[230445705,39845289327,230445705,402607308,21151745653,3816868356,18337395,72000,5915634398,33553609,3469857564,1570366812,32749017954,25351500732,12]⟩,⟨[Qf,Qq,QE,Qa,Qk,Qe,Qd,Ql,Yk,VZ,Qm,XfG,WJ,Ye],[5045818334,13213172524,335506090,10326180176,3737179324,558423675,3180723630,275922110,60000,4600103164,112648505,2887004338,4893662446,10]⟩,⟨[QCf,Qf,Qq,Zk,QE,Qa,Qe,Qd,Ql,Yk,Qb,Qh,WJ,QX,Ye],[1893960597,133714551,9461545853,WhM,78122126,11096632895,201321654,954217089,Xb7,18000,258877152,6877625045,2848129683,WhM,3]⟩,⟨[Yh,WW,Vu,Qch,YZ,Qp,Qd,Qi,Yl,Qf3,YG,Qb,Qr,QX,Ye],[12429182140,17104826754,5445108842,64892439,10179932090,4013980785,WAn,871430064,4434175995,100660827,11181147032,ZOz,16023886731,WcZ,6]⟩,⟨[Yh,WW,YZ,QaW,QE,Qe,Qd,Yl,Qm,QaD,Qpk,YG,Qb,Qr,Ye],[4808421172,2404216586,4093963152,1124182298,Wi7,Wr9,Q9O,1272307453,WhM,1004112178,W77,2606655930,ZmZ,5675176994,2]⟩,⟨[Yh,WW,Vu,QE,Qe,Qd,Zt,Yl,Qm,Qqm,YG,Qb,Qr,Qh,Ye],[9064986124,15253065846,5360277392,WcZ,WBJ,WAn,3372546894,X15,WDB,Xb7,3578494422,ZOz,25065947070,6479081416,6]⟩,⟨[WW,Qf,Qp,Qq,QE,Qk,Qd,Ql,Qj,Qi,Qc,Yk,Qm,.le QH (.k 613),Ye],[-949376561,1943324639,3254254471,861306936,qA2,1812460738,X0k,W77,8549215377,Wr9,949376561,1898759122,qA3,qA1,1]⟩,⟨[WW,.le (.add (.k 613) Q1) QH,W5,QE,Qk,Qe,Qd,Ql,Qc,Yk,Yr,Qm,.le Qaq (.mul 2 (.k 409)),Qr,Ye],[-3347883348,5062291062,1714412510,134202436,2905369416,223369470,1272289452,110368844,1633470838,6695790696,2804631575,Z8v,5159640254,6500928304,4]⟩,⟨[Qf,Qq,QE,Qk,Qd,Ql,Qj,Qi,Qo,Yk,Y0,Qki,Y1,Ye],[993948078,1267431724,qA2,863084177,X0k,W77,1903579450,Wr9,543251773,6000,949376561,qA3,1267432923,1]⟩,⟨[Yh,WW,Y2,QE,Qa,Qd,Ql,Qi,Qo,Yr,Qki,Qb,Qr,QX,Ye],[178262068,89143034,6768502210,Z8v,6334194436,1272289452,110368844,446738940,3445227744,1943324639,268428872,523455604,13358578344,89143034,4]⟩,⟨[WW,Qf,Qq,Qk,Qd,Ql,Qo,Yk,W8,Qqh,Yr,Qr,We,QX,Ye],[-632278704,1353700442,632276306,1091972640,Q9O,WMG,1090337566,1264569408,134214436,699379922,633237209,632211098,Z8v,Wi7,2]⟩,⟨[Qf,Qq,QE,Qk,Qd,Ql,Qj,Qi,Qo,Yk,Y0,Qm,Y1,Ye],[993948078,1267431724,qA2,863084177,X0k,W77,1903579450,Wr9,543251773,6000,949376561,qA3,1267432923,1]⟩,⟨[Yh,WW,Y2,QE,Qa,Qe,Qd,Ql,Qo,Yr,Qm,Qb,Qr,Qcu,Ye],[178262068,89143034,6768502210,134202436,6334194436,223369470,1272289452,110368844,3445227744,1943324639,Z8v,523455604,13358578344,89143034,4]⟩,⟨[VmP,Qf,Qa,Qk,Qe,Qd,Ql,Qo,Yk,Qby,Yr,Qm,Qr,Ye],[1053797840,1142940874,2398,881213072,Wr9,Q9O,WMG,1722613872,12000,Wi7,422477641,WhM,2107525676,2]⟩,⟨[WW,Qch,Qf,Qp,Qk,Qe,Qd,Qj,Yk,Yr,Qm,QrX,Qh,QX,Ye],[-3650536080,WMG,3838131162,2250642108,3576403360,Wr9,Q9O,7151055864,7301084160,2896930241,WhM,3772821720,5767845146,Wi7,2]⟩,⟨[Yh,WW,Vu,Qch,Qq,Qd,Qi,Qo,Yl,QbN,Qf3,Qb,Qr,QX,Ye],[13096658768,12098752044,3776417272,64892439,4013980785,WAn,871430064,7500904561,4434175995,1001214942,100660827,ZOz,16023886731,WcZ,6]⟩,⟨[Yh,WW,QaW,Qa,Qe,Qd,Qo,Yl,QZC,Qm,Qpk,Qb,Qr,QX,Ye],[4875522390,2437767195,2094743867,2008224356,Wr9,Q9O,1215829054,1272307453,1587959049,WhM,W77,ZmZ,6679289172,Wi7,2]⟩,⟨[Yh,WW,Qa,Qe,Qd,Zt,Yl,QZC,Qm,QaD,ZvJ,Qb,Qr,QX,Ye],[14626567170,7313301585,8456331176,WBJ,WAn,7500060655,X15,4763877147,WDB,6284231601,Xb7,ZOz,21253696570,WcZ,6]⟩,⟨[Yh,WW,Qa,Qe,Qd,Zt,Yl,QZC,Qm,Qss,QeV,WP,Qr,QX,Ye],[30506095692,15253065846,30414219278,WBJ,WAn,10146648742,X15,28583169930,WDB,Xb7,15879528522,ZOz,31840048918,16080832176,6]⟩,⟨[Yh,WW,W0M,Qe,Qd,Qds,Qm,QbN,Qss,.le Qaq (.mul 2 (.k 342)),WX,Zh,WP,Qr,Ye],[5211767684,-7508912018,17812304342,781793145,4453013082,6047165774,157707907,5057418930,193145477,14447315884,5577457248,1671610464,1832094614,50617933744,14]⟩]
private theorem Uk:FQ.allOk 14 UB=true:=by decide +kernel
private abbrev UC:List FQ.C:=[⟨[Yh,WW,.le (.add (.k 686) Q1) QW,Qa,Qe,Qd,Zt,Yl,Qm,Qss,Vcl,WP,Qr,QX,Ye],[30506095692,15253065846,28583169930,11358772658,WBJ,WAn,618925432,X15,WDB,Xb7,15879528522,ZOz,22312325608,16080832176,6]⟩,⟨[Yh,WW,Y5,Qa,Qe,Qd,Zt,Qm,QbN,Qss,Vcm,WP,Qr,QX,Ye],[57252773340,1995587682,68704602462,53405525444,3015487845,17175907602,14447315884,608301927,13315480494,744989697,7633751766,7066650654,209687917468,9445484652,54]⟩,⟨[WW,Qa,Qe,Qd,Yk,Yl,XFF,Qm,Qss,Y6,WX,WP,Qr,.le Q9 (.k 1371),Ye],[-5062293460,3373640598,Wr9,Q9O,10124598920,1272307453,4853472568,WhM,W77,618925432,4786371350,ZmZ,7231133392,10146648742,2]⟩,⟨[Yh,WW,Vr1,Y5,Qe,Qd,Qm,QbN,Qss,Y6,Zh,WP,Qr,QX,Ye],[5211767684,-7508912018,6047165774,17812304342,781793145,4453013082,157707907,5057418930,193145477,14447315884,1671610464,1832094614,50617933744,469708526,14]⟩,⟨[Yh,WW,Qa,Qe,Qd,Zt,Yl,Y7,Qm,Qss,.le Qvo ZUR,WP,Qr,QX,Ye],[30506095692,15253065846,30414219278,WBJ,WAn,10146648742,X15,28583169930,WDB,Xb7,15879528522,ZOz,31840048918,16080832176,6]⟩,⟨[Yh,WW,Z4,Qe,Qd,Yl,Y8,Qm,QbN,Qss,Zh,WP,Qr,QX,Ye],[11450649072,-626473004,8208591836,WBJ,WAn,X15,10328,WDB,3175907770,Xb7,5758617056,ZOz,21693400176,201293326,6]⟩,⟨[Yh,Z4,.le (.add (.k 3248) Q1) QP,Qa,Qe,Qd,Yl,Y7,Y8,Qm,QbN,WP,Qr,Ye],[13715230488,18453822056,275922110,11990,558423675,3180723630,3602316165,2983107452,335506090,112648505,3428822622,1308639010,33396445860,10]⟩,⟨[Yh,WW,Vu,Qq,Qe,Qd,Qo,Yl,Qm,QbN,QIg,Qb,Qr,QX,Ye],[15865402832,12617891556,3862940524,13165920774,WBJ,WAn,5527700914,5472455019,WDB,1520354454,W5V,ZOz,6871946742,WcZ,6]⟩,⟨[QuG,Y9,WW,Vu,Qf,QE,Qa,Qk,Qe,Ql,Qo,Qm,Qr,QA,Ye],[-1908434178,-636244730,1908338172,ZMS,XWt,WcZ,7194,XRQ,WBJ,W5V,5803954340,WDB,3816466332,1893960597,6]⟩,⟨[Ja,WW,Vu,Qf,QE,Qa,Qk,Qe,Ql,Qo,Qmb,Qm,Qr,QA,Ye],[-100004,1908338172,ZMS,XWt,WcZ,7194,XRQ,WBJ,W5V,5803954340,Q9O,WDB,3816466332,1893960597,6]⟩,⟨[WW,Vu,Qf,QE,Qa,Qk,Qe,Ql,Qo,Qm,WPl,Jb,Qr,QA,Ye],[1908338172,ZMS,XWt,WcZ,7194,XRQ,WBJ,W5V,5803954340,WDB,636244730,1272189448,3816466332,1893960597,6]⟩,⟨[QY,WW,Vn,Qf,Qq,QE,Qa,Qk,Qe,Qd,Ql,Yk,QD,.le Q9 (.k 1228),Ye],[2074822368,-1898753122,-1898753122,720463233,1722613872,Wi7,2990049193,458735431,134214436,Q9O,WMG,3797518244,Z8v,qA1,2]⟩,⟨[Yh,QY,WW,Vn,Qq,QE,Qa,Qe,Qd,Yl,QZC,Qpk,Qb,QD,Ye],[9065010124,-2915515350,4532511062,4256588952,9594804522,Wi7,11603028878,134214436,Q9O,1272307453,7872190650,W77,ZmZ,Z8v,2]⟩,⟨[QuG,Y9,QY,WW,Vn,Qf,Qq,QE,Qa,Qk,Qe,Ql,QD,QA,Ye],[-1908434178,-636244730,-6440277076,ZMS,ZMS,XWt,5167841616,WcZ,5803961534,XRQ,402643308,W5V,135178206,qA1,6]⟩,⟨[Ja,QY,WW,Vn,Qf,Qq,QE,Qa,Qk,Qe,Ql,Qmb,QD,QA,Ye],[-100004,-6440277076,ZMS,ZMS,XWt,5167841616,WcZ,5803961534,XRQ,402643308,W5V,Q9O,135178206,qA1,6]⟩,⟨[QY,WW,Vn,Qf,Qq,QE,Qa,Qk,Qe,Ql,WPl,Jb,QD,QA,Ye],[-6440277076,ZMS,ZMS,XWt,5167841616,WcZ,5803961534,XRQ,402643308,W5V,636244730,1272189448,135178206,qA1,6]⟩]
private theorem Ul:FQ.allOk 14 UC=true:=by decide +kernel












end ProximityPrize.SubmissionBinaryLower
end
namespace ProximityPrize.SubmissionBinaryLower.ube.ubf
set_option autoImplicit false
set_option maxHeartbeats 70000000
set_option maxRecDepth 7200
theorem uBXu:EvenRules53 1024 ⟨1714412510,1583548609,-3339644586,720463233,949376561,-1669823793,-993948078,33550609,318072363,2531130729,27592211,6000,6000,0,0,0,0⟩:=by
 constructor
 ·intro k r e w a H c b v i p T u h lev hb0 hz cost
  norm_num[ubJ] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have g3:=h.q.hc
  have g5:=h.pay.pole.1
  have g6:=h.pay.pos
  have g7:=h.so
  have g8:=h.bi
  have g9:=h.q.hi
  have h0:=h.q.hv.1
  have h2:=h.q.he.2
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ez,ezr,erz,kz,kwz,az,ar⟩:=h.noG hz
  rcases cost with A|A|A
  ·rcases h.ucJ with ⟨F,Q⟩|⟨F,Q⟩|⟨F,Q,a7,a2⟩|⟨F,Q,a7,a2⟩|⟨F,Q,a7,a2⟩|⟨F,Q,a7,a2⟩|⟨F,Q,a7,a2⟩
   ·exact jLb fun D=>j0 Ug 0 A ezr ez g7 erz yn g3 g6 h0 F az g8 ay D
   ·obtain J|J:=step53 k (-1)
    ·exact jLb fun D=>j0 Ug 1 ez g7 erz yn g5 g3 g6 h0 h.q.hr kz ut J D
    ·rcases h.vCases with I|⟨I,a8,d1,d4,d7,d3⟩
     ·obtain K|K:=step53 r 0;exact jLb fun D=>j0 Ug 2 A J yn g9 g5 g3 g6 ut g8 I K re D;obtain U|U:=ubS (ubj a) (by decide) 0;exact jLb fun D=>j0 Ug 3 A ez K erz g5 g3 g6 ut U g8 I Q ay D;obtain V|V:=h.byR74 0;exact jLb fun D=>j0 Ug 4 A ez K erz g5 g3 g6 h0 U ut V g8 D;exact jLb fun D=>j0 Ug 5 A ez g7 erz g5 g3 g6 V ut g8 I Q ay D
     ·obtain ⟨ve,vr,vw,_⟩:=hz.hv I
      exact jLb fun D=>j0 Ug 6 A I ve a8 yn g9 g5 g3 g6 vr g8 Q d3 D
   ·obtain J|J:=step53 k 0
    ·exact jLb fun D=>j0 Ug 7 A ez g7 Q a7 h.b0 g5 g3 g6 h0 ut J ay D
    ·rcases h.vCases with I|⟨I,a8,d1,d4,d7,d3⟩
     ·obtain K|K:=h.byR74 0;exact jnt5 Ur 0 A Q a7 K h2;exact jLb fun D=>j0 Ug 8 A J g7 g9 g5 g3 g6 K ut az I h2 ay D
     ·obtain ⟨ve,vr,vw,_⟩:=hz.hv I
      exact jLb fun D=>j0 Ug 9 I ve yn g9 g5 g3 g6 vr kz g8 d3 vw D
   ·obtain J|J:=step53 k 0
    ·exact jLb fun D=>j0 Ug 7 A ez g7 Q a7 h.b0 g5 g3 g6 h0 ut J ay D
    ·rcases h.vCases with I|⟨I,a8,d1,d4,d7,d3⟩
     ·obtain K|K:=h.byR74 0;exact jnt5 Ur 0 A Q a7 K h2;exact jLb fun D=>j0 Ug 10 A g7 g9 h.b0 g5 g3 g6 K ut az I h2 ay D
     ·obtain ⟨ve,vr,vw,_⟩:=hz.hv I
      exact jLb fun D=>j0 Ug 9 I ve yn g9 g5 g3 g6 vr kz g8 d3 vw D
   ·obtain J|J:=step53 k 0
    ·exact jLb fun D=>j0 Ug 7 A ez g7 Q a7 h.b0 g5 g3 g6 h0 ut J ay D
    ·rcases h.vCases with I|⟨I,a8,d1,d4,d7,d3⟩
     ·obtain K|K:=h.byR74 0;exact jnt5 Ur 0 A Q a7 K h2;exact jLb fun D=>j0 Ut 0 A J g9 g5 g3 g6 K ut az g8 I h2 ay D
     ·obtain ⟨ve,vr,vw,_⟩:=hz.hv I
      exact jLb fun D=>j0 Ug 9 I ve yn g9 g5 g3 g6 vr kz g8 d3 vw D
   ·obtain J|J:=step53 k 0;exact jLb fun D=>j0 Ug 7 A ez g7 Q a7 h.b0 g5 g3 g6 h0 ut J ay D;exact jLb fun D=>j0 Ut 1 A ez J g7 Q erz g5 g3 g6 ut a2 g8 ay D
   ·obtain J|J:=step53 k 0;exact jLb fun D=>j0 Ug 7 A ez g7 Q a7 h.b0 g5 g3 g6 h0 ut J ay D;exact jLb fun D=>j0 Ut 2 A ez J g7 Q erz h.b0 g5 g3 ut a2 h2 ay D
  ·exact jLb fun D=>j0 Ut 3 h.pay.floor ez g7 erz g5 g3 h.q.he.1 A ut az g8 hz.hw ay D
  ·exact jLb fun D=>j0 Ut 4 ez g7 kwz yn g9 h.b0 g5 g3 g6 A uk h2 D
 ·intro k r e w a H G c b v i p T u h lev hb0 hg ie hw
  norm_num[ubJ] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have g5:=h.pay.pole.1
  have g8:=h.pay.pos
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain A|A:=step53 k 2;rcases h.vCases with F|⟨F,Q,a7,a2,d5,c4⟩;exact jLb fun D=>q0 Uk 0 h.so ie yn h.b0 g5 h.q.hc g8 h.q.hr h.q.he.1 hg ur F hw D;obtain J|J:=ubV hb0 (by decide) 0;exact jLb fun D=>q0 Uk 1 F h.so ie yn h.q.hi h.b0 g5 h.q.hc g8 a7 hg J c4 D;exact jnt5 Ur 1 F h.q.hv.2 J A hw;obtain F|F:=h.byR74 0;obtain J|J:=ubV hb0 (by decide) 0;exact jLb fun D=>q0 Uk 2 h.pay.floor A ie av yn h.q.hi g5 h.q.hc un hg J F h.bi h.q.he.2 D;exact jLb fun D=>q0 Uk 3 h.pay.floor ie av yn h.q.hi h.q.hc un hg J rb F h.bi h.q.he.2 hw D;obtain J|J:=step53 k 3;exact jLb fun D=>q0 Uk 4 h.so ie yn h.q.hi h.b0 g5 h.q.hc g8 hg F ut J hw D;exact jLb fun D=>q0 Uk 5 J h.so ie av yn h.q.hi g5 h.q.hc g8 hg h.bi h.q.he.2 hw ay D
 ·intro k r e w a H G c b v i p T u h lev hb0 high
  norm_num[ubJ] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have g3:=h.q.hc
  have g5:=h.pay.pole.1
  have g6:=h.q.hi
  have g7:=h.b0
  have g8:=h.so
  have g9:=h.pay.pos
  have h0:=h.q.he.1
  have h1:=h.q.hv.1
  have h2:=h.bi
  have h3:=h.q.hv.2
  have h5:=h.q.he.2
  have h6:=h.q.ha
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have hg:=high.hi
  have ie:=high.src
  have hw:r+1≤w:=high.hw
  obtain ⟨lm,la,lb⟩:=h.peak high.toHigh53
  obtain A|A:=h.byR74 341
  ·obtain F|F:=step53 r 682;exact jXf (w0 (x6:=0) (x7:=0) (x8:=0) (x9:=0) (x10:=0) Uh 0 lm h3 ie h1 h6 hg F);rcases h.vCases with J|⟨J,B,d0,c7,d6,e1⟩;rcases h.bucket hg with I|⟨I,a8⟩|⟨I,a8⟩|⟨I,a8⟩;obtain K|K:=ubV hb0 (by decide) 2;exact jXf (w0 (x9:=0) (x10:=0) Uh 1 high.eq g8 h3 g7 h1 h6 hg K A h5);rcases h.ubv high.toHigh53 with ⟨U,b6⟩|⟨U,b6,c9,c1⟩|⟨U,b6,c9,c1⟩|⟨U,b6,c9,c1,e4⟩|⟨U,b6,c9,c1,e4⟩;rcases h.cash67 with V|⟨V,e6⟩;exact jnt1 Uq 0 U V;exact jLb fun D=>q0 Uk 6 I high.eq lm h.pay.floor F h3 g3 un K e6 A h2 J ay D;exact jLb fun D=>q0 Uk 7 I high.eq F b6 yn g5 g3 K ut c9 c1 A h2 J D;exact jLb fun D=>q0 Uk 8 I high.eq lm yn g5 g3 b6 K ut c1 A h2 J h5 D;exact jXf (w0 (x7:=0) (x8:=0) (x9:=0) (x10:=0) Uh 2 high.eq lm h3 ie h1 hg b6 A);exact jXf (w0 (x7:=0) (x8:=0) (x9:=0) (x10:=0) Uh 2 high.eq lm h3 ie h1 hg b6 A);exact jXf (w0 (x6:=0) (x7:=0) (x8:=0) (x9:=0) (x10:=0) Uh 3 I lm h3 h1 h6 A h5);exact jXf (w0 (x6:=0) (x7:=0) (x8:=0) (x9:=0) (x10:=0) Uh 4 I lm h3 h1 h6 A h5);exact jXf (w0 (x6:=0) (x7:=0) (x8:=0) (x9:=0) (x10:=0) Uo 0 lm h3 h1 h6 I A h5);exact jXf (w0 (x7:=0) (x8:=0) (x9:=0) (x10:=0) Uo 1 J high.eq B h3 hg A h5 high.w2)
  ·rcases h.vCases with F|⟨F,Q,a7,a2,d5,c4⟩
   ·rcases h.bucket hg with J|⟨J,B⟩|⟨J,B⟩|⟨J,B⟩
    ·obtain I|I:=ubV hb0 (by decide) 2;obtain K|K:=h.byR74 409;obtain U|U:=step53 k 613;exact jLb fun D=>q0 Uk 9 high.eq g8 h3 ie yn g7 g3 g9 h1 un h6 hg ut U D;exact jLb fun D=>q0 Uk 10 high.eq U la yn g7 g5 g3 g9 h6 hg I ut K F D;rcases h.ueM high.toHigh53 with ⟨U,b6⟩|U|⟨U,b6,c9,c1⟩|⟨U,b6,c9,c1⟩;rcases h.uCases with V|⟨V,e6,e7,g1,g2⟩;obtain l|l:=h.byT74 0;exact jnt2 Up 0 U l V;obtain a0|a0:=step53 k 614;exact jLb fun D=>q0 Uk 11 g8 ie yn g7 g3 g9 h1 un h0 hg K l a0 D;exact jLb fun D=>q0 Uk 12 J high.eq a0 yn g6 g3 g9 un h0 I l h2 F ay D;exact jLb fun D=>q0 Uk 13 high.eq g8 ie g7 g3 g9 h0 hg U e7 I F um ay D;obtain V|V:=step53 k 614;exact jLb fun D=>q0 Uk 14 g8 ie yn g7 g3 g9 h1 un h0 hg K ut V D;exact jLb fun D=>q0 Uk 15 J high.eq V yn g6 g5 g3 g9 h0 I ut h2 F U D;obtain V|V:=ubS (ubj a) (by decide) 0;exact jnt2 Up 1 b6 V ay;obtain l|l:=step53 r 820;exact jXf (w0 (x9:=0) (x10:=0) Uo 2 high.eq g8 ie g7 h1 hg b6 K I l);exact jLb fun D=>q0 Uk 16 l g8 g6 g7 g5 g3 g9 h0 hg V I ut F D;exact jLb fun D=>q0 Uk 17 high.eq h.pay.floor g8 h3 g7 g5 g3 h1 hg I ut c9 h5 ay D;rcases h.ubv high.toHigh53 with ⟨K,a6⟩|⟨K,a6,c5,b5⟩|⟨K,a6,c5,b5⟩|⟨K,a6,c5,b5,e0⟩|⟨K,a6,c5,b5,e0⟩;rcases h.cash67 with U|⟨U,b6⟩;exact jnt1 Uq 0 K U;exact jLb fun D=>q0 Uk 18 J high.eq lm h.pay.floor ie g3 un h0 I high.w5 b6 h2 F ay D;exact jLb fun D=>q0 Uk 19 J high.eq a6 g6 g5 g3 h0 I A ut b5 h2 F ay D;rcases h.ueM high.toHigh53 with ⟨U,b6⟩|U|⟨U,b6,c9,c1⟩|⟨U,b6,c9,c1⟩;exact jnt1 Uq 0 U K;exact jXf (w0 (x7:=0) (x8:=0) (x9:=0) (x10:=0) Uo 3 high.eq J g6 a6 A c5 F U);exact jLb fun D=>q0 Uk 20 J high.eq g6 g5 g3 a6 I A ut c9 c1 h2 F ay D;obtain V|V:=step53 b 0;obtain l|l:=step53 i 0;obtain a0|a0:=ubS (ubj a) (by decide) 1;exact jLb fun D=>q0 Uk 21 J high.eq g6 g5 g3 a6 I A ut c1 a0 V F ay D;obtain a1|a1:=h.byR74 342;obtain o|o:=step53 k 853;exact jXf (w0 (x9:=0) (x10:=0) Uo 4 J lm a6 I a0 high.w5 ya l F o);exact jLb fun D=>q0 Uk 22 J high.eq o g5 g3 a0 ut high.w5 c1 a1 ya l V F D;obtain o|o:=step53 r 686;exact jnt4 Un 1 g6 a6 a1 F o;obtain a3|a3:=ubS (ubj a) (by decide) 3;exact jLb fun D=>q0 Ul 0 J high.eq o g6 g5 g3 a6 I ut c1 a3 V F ay D;obtain a5|a5:=h.byR74 343;exact jXf (w0 (x7:=0) (x8:=0) (x9:=0) (x10:=0) Uo 5 high.eq hg a3 high.w5 a5 ya l h5);obtain b1|b1:=step53 k 854;exact jXf (w0 (x7:=0) (x8:=0) (x9:=0) (x10:=0) Uo 6 J a6 I a5 high.w5 l F b1);obtain b9|b9:=h.byR74 345;obtain b2|b2:=step53 a 14;obtain b3|b3:=ubS (ubj a) (by decide) 6;exact jLb fun D=>q0 Ul 1 J high.eq b1 g6 g5 g3 a6 ut high.w5 c1 b3 V F ay D;obtain c0|c0:=step53 w 1371;exact jLb fun D=>q0 Ul 2 high.eq g6 g5 g3 hg I b3 ut c1 b9 ya V F c0 D;exact jXf (w0 (x7:=0) (x8:=0) (x9:=0) (x10:=0) Uo 7 high.eq J c0 a6 high.w5 l F b2);exact jLb fun D=>q0 Ul 3 J high.eq b2 b1 g5 g3 ut high.w5 c1 b9 l V F ay D;obtain b2|b2:=ubS (ubj a) (by decide) 8;exact jLb fun D=>q0 Ul 4 J high.eq g6 g5 g3 a6 I b9 ut c1 b2 V F ay D;obtain b3|b3:=step53 p 3248;obtain c0|c0:=step53 e 0;exact jnt3 Um 0 g6 a6 F c0;exact jLb fun D=>q0 Ul 5 J high.eq c0 g5 g3 I b2 ut high.w5 c1 l V F ay D;obtain c0|c0:=step53 e 0;exact jnt3 Um 0 g6 a6 F c0;exact jLb fun D=>q0 Ul 6 J c0 b3 g6 g5 g3 I b9 b2 ut high.w5 V F D;exact jnt3 Um 1 l a6 F h5;exact jnt4 Un 0 V a6 h2 F h5;exact jLb fun D=>q0 Ul 7 J high.eq lm ie g5 g3 h0 I ut high.w5 b5 h2 F ay D;exact jLb fun D=>q0 Ul 7 J high.eq lm ie g5 g3 h0 I ut high.w5 b5 h2 F ay D
    ·exact jLb fun D=>q0 Ul 8 B J high.eq lm g8 yn g6 g7 g5 g9 h0 ut F high.w2 D
    ·exact jLb fun D=>q0 Ul 9 J high.eq lm g8 yn g6 g7 g5 g9 h0 B ut F high.w2 D
    ·exact jLb fun D=>q0 Ul 10 high.eq lm g8 yn g6 g7 g5 g9 h0 ut B cm F high.w2 D
   ·rcases h.bucket hg with J|⟨J,B⟩|⟨J,B⟩|⟨J,B⟩;obtain I|I:=ubV hb0 (by decide) 2;obtain K|K:=step53 w 1228;exact jLb fun D=>q0 Ul 11 F high.eq Q g8 ie yn g6 g7 g5 g3 g9 hg c4 K D;exact jXf (w0 (x5:=0) (x6:=0) (x7:=0) (x8:=0) (x9:=0) (x10:=0) Uo 8 high.eq Q J K a2 I);rcases h.ubv high.toHigh53 with ⟨K,a6⟩|⟨K,a6,c5,b5⟩|⟨K,a6,c5,b5⟩|⟨K,a6,c5,b5,e0⟩|⟨K,a6,c5,b5,e0⟩;exact jnt1 Uq 0 K d5;exact jLb fun D=>q0 Ul 12 J F high.eq Q ie yn g6 g5 g3 I A b5 h2 c4 D;exact jXf (w0 (x7:=0) (x8:=0) (x9:=0) (x10:=0) Uo 9 F high.eq Q J g6 A c5 high.w2);exact jnt6 Us 0 F Q ie a6 high.w2;exact jnt6 Us 0 F Q ie a6 high.w2;exact jLb fun D=>q0 Ul 13 B J F high.eq Q g8 ie yn g6 g7 g5 g9 c4 high.w2 D;exact jLb fun D=>q0 Ul 14 J F high.eq Q g8 ie yn g6 g7 g5 g9 B c4 high.w2 D;exact jLb fun D=>q0 Ul 15 F high.eq Q g8 ie yn g6 g7 g5 g9 B cm c4 high.w2 D
end ProximityPrize.SubmissionBinaryLower.ube.ubf

end UnitAffineLocal8x68

section UnitLocalP64At2048x65
namespace ProximityPrize.SubmissionBinaryLower.ube.ubf
set_option autoImplicit false
set_option maxHeartbeats 70000000
set_option maxRecDepth 7200
theorem uBWw {P:ℤ} (hp0:2048≤P):Rules53 .p P ⟨1793853387,1771819788,-1759797004,422834632,952206974,-1375034586,-356308689,0,90682351,10,25016586,168849749,-459144313,3480327786,18571672,37128190,45580176⟩:=by
 constructor
 ·intro k r e w a H c b v i p T u z L xT yT h lev hb0 hz cost
  have hmin:2048≤H:=by unfold ubJ at lev;split at lev<;>omega
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have h4:4∣k-r+w:=by have :=dvd_trans h.hd hb0;omega
  have hwke:2∣k+w-e:=by have:=h.q.hp;omega
  obtain ⟨ez,ezr,erz,kz,kwz,az,ar⟩:=h.noG hz
  simp only[Mode53.zero,Zero,Mode53.spec] at cost
  rcases cost with ⟨W,j,b7,e2⟩|⟨W,j,b7,e2,e8⟩|⟨W,j⟩|⟨W,j,b7⟩|⟨W,j⟩|⟨W,j,b7⟩|⟨W,j,b7⟩|⟨W,j⟩
  ·linarith only[h.q.hc,h.q.hi,h.bi,h.cz,h.pay.pos,h.pay.pole.1,un,ue,ezr,erz,kwz,W,j,b7,e2]
  ·linarith only[h.q.hc,h.q.hi,h.bi,h.pay.pos,h.pay.pole.1,un,ue,hmin,ezr,erz,kwz,W,j,b7,e2,e8]
  ·rcases h.noGPay with A|⟨A,s⟩|A
   ·linarith only[h.q.he.1,h.q.hv.1,h.q.hv.2,h.b0,h.so,hmin,az,hz.hw,W,A]
   ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hr,h.bi,h.cz,h.pay.floor,av,hmin,ez,ezr,erz,W,j,s]
   ·rcases h.ucJ with ⟨F,Q⟩|⟨F,Q⟩|⟨F,Q,a7,a2⟩|⟨F,Q,a7,a2⟩|⟨F,Q,a7,a2⟩|⟨F,Q,a7,a2⟩|⟨F,Q,a7,a2⟩
    ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.bi,h.cz,av,hmin,ezr,erz,W,j,A,Q]
    ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hi,h.bi,h.cz,h.limit,h.pay.pole.1,un,uv,hmin,ez,ezr,W,j,A,Q]
    ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hi,h.q.hv.1,h.bi,h.cz,h.limit,ut,hmin,ezr,erz,hz.hw,W,j,F,a2]
    ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.2,h.q.hi,h.q.hv.1,h.bi,h.cz,h.limit,h.pay.pole.1,un,hmin,ezr,erz,W,j,a2]
    ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hv.1,h.q.ha,h.bi,h.cz,re,ut,ue,hmin,erz,W,j,F,a7,a2]
    ·rcases h.vCases with J|⟨J,B,d0,c7,d6,e1⟩
     ·obtain I|I:=step53 p 10139;rcases h.neg hz with K|⟨K,a6⟩;obtain U|U:=step53 a 3;linarith only[h.q.hc,h.q.hL,h.q.hX,h.bi,h.cz,h.limit,ut,hmin,ez,W,j,F,a2,J,I,K,U];linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.2,h.q.hi,h.bi,h.cz,h.limit,ut,hmin,erz,W,j,F,a2,J,U];linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.2,h.q.hi,h.bi,h.cz,h.limit,re,ut,hmin,W,j,F,a2,J,K];obtain K|K:=h.byH74 128;linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hi,h.bi,h.cz,h.limit,re,ut,erz,W,j,F,a2,J,I,K];linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.2,h.q.hi,h.bi,h.cz,h.limit,re,ut,erz,W,j,F,a2,J,K]
     ·obtain ⟨ve,vr,vw,_⟩:=hz.hv J
      linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hi,h.bi,h.cz,h.pay.pole.1,hmin,W,j,a2,J,B,e1,ve,vr,vw]
    ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.2,h.q.hi,h.bi,h.cz,h.limit,h.pay.pole.1,un,hmin,ez,ezr,erz,W,j,a2]
  ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.bi,h.pay.floor,um,rb,hmin,ez,ezr,erz,az,W,j,b7]
  ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.bi,h.cz,h.pay.floor,um,rb,hmin,ez,ezr,erz,az,W,j]
  ·linarith only[h.q.hc,h.q.hL,h.q.he.2,h.q.hi,h.bi,h.cz,h.pay.pos,ut,uk,hmin,ez,kz,kwz,W,j,b7]
  ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.2,h.q.hi,h.bi,h.pay.pos,ut,uk,hmin,ez,kz,kwz,W,j,b7]
  ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.2,h.q.hi,h.bi,h.cz,h.pay.pos,ut,uk,hmin,ez,kz,kwz,W,j]
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hb0 hg ie hw hf hp cost
  have hmin:2048≤H:=by unfold ubJ at lev;split at lev<;>omega
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have h4:4∣k-r+w:=by have :=dvd_trans h.hd hb0;omega
  have hwke:2∣k+w-e:=by have:=h.q.hp;omega
  obtain ⟨ef,gr,her,lf⟩:=h.outside hg hw hf
  simp only[Mode53.far,Mode53.spec] at cost
  rcases ucN cost hp with ⟨W,j⟩|⟨W,j,b7⟩|⟨W,j,b7⟩|⟨W,j⟩;rcases hf with A|A;linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.2,h.q.hi,h.q.hv.2,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,uv,uk,hmin,hg,j,A];linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.2,h.q.hi,h.q.hv.1,h.q.ha,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,av,hmin,hg,W,j,A];linarith only[h.q.hL,h.q.hX,h.q.he.2,h.q.hi,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,un,uv,cm,hmin,gr,her,j,b7];rcases hf with A|A;linarith only[h.q.hc,h.q.hX,h.q.he.2,h.q.hi,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,un,uv,hmin,hg,W,j,b7,A];rcases h.vCases with F|⟨F,Q,a7,a2,d5,c4⟩;linarith only[h.q.hX,h.q.he.2,h.q.hi,h.b0,h.cz,h.pay.pos,h.pay.pole.1,ut,av,cm,hmin,ef,her,W,j,b7,A,F];obtain J|J:=step53 r 2049;linarith only[hmin,hg,W,A,Q,a2,J];obtain I|I:=h.byR74 1024;linarith only[h.q.he.2,J,I];obtain K|K:=ubV hwke (by decide) 1537;linarith only[h.q.hX,h.q.he.2,h.q.hi,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,cm,W,j,b7,A,F,Q,c4,I,K];obtain U|U:=h.byR74 1025;linarith only[her,W,K,U];obtain V|V:=ubV h4 (by decide) 256;linarith only[h.q.hX,h.q.he.2,h.q.hi,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,cm,W,j,b7,A,F,Q,c4,U,V];obtain l|l:=h.byH74 128;linarith only[W,V,l];obtain a0|a0:=step53 r 2065;linarith only[hg,W,A,Q,a2,l,a0];obtain a1|a1:=h.byR74 1032;linarith only[h.q.he.2,a0,a1];obtain o|o:=ubV hwke (by decide) 1549;linarith only[h.q.hX,h.q.he.2,h.q.hi,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,cm,W,j,b7,A,F,Q,c4,a1,o];obtain a3|a3:=h.byR74 1033;linarith only[her,W,o,a3];obtain a5|a5:=ubV h4 (by decide) 258;linarith only[h.q.hX,h.q.he.2,h.q.hi,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,cm,W,j,b7,A,F,Q,c4,a3,a5];linarith only[h.q.hc,h.q.hX,h.q.he.2,h.q.hi,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,hg,W,j,b7,A,F,Q,c4,a5];linarith only[h.q.hL,h.q.hX,h.q.he.2,h.q.hi,h.bi,h.cz,h.pay.pole.1,h.pay.floor,uv,av,cm,hmin,ie,gr,her,hw,W,j]
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hg ie hk hs hv hL hX cost
  have hmin:2048≤H:=by unfold ubJ at lev;split at lev<;>omega
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have rv:2*v≤r:=h.twoV73 hv
  obtain ⟨M,nu,lmu,xmu,nuq,rest,eqn⟩:=cost
  obtain O|O:=h.step hg
  ·specialize eqn O
   simp only[Mode53.spec,ubL,ubM] at eqn
   rcases eqn with ⟨N,S⟩|⟨N,S,a4,c2⟩|⟨N,S,a4,c2⟩|⟨N,S,a4⟩
   ·rcases nu with A|A;linarith only[h.q.hc,h.q.he.2,h.q.hi,h.q.hv.1,h.bi,h.cz,h.pay.pos,h.pay.pole.1,un,av,hmin,hg,hk,hs,hL,hX,N,S,A];linarith only[h.q.hc,h.q.he.2,h.q.hi,h.bi,h.cz,h.pay.pos,ut,uv,hmin,hg,ie,hk,hs,hL,xmu,N,S,A]
   ·rcases nu with A|A;linarith only[h.q.hc,h.q.he.2,h.q.hi,h.q.hv.1,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,un,av,hmin,hg,hk,xmu,N,S,c2,A];linarith only[h.q.hc,h.q.he.2,h.q.hi,h.q.hv.2,h.b0,h.so,h.cz,h.pay.pos,ut,uv,hmin,hg,hk,N,S,a4,c2,A]
   ·rcases nu with A|A;linarith only[h.q.hc,h.q.he.2,h.q.hi,h.q.hv.1,h.bi,h.cz,h.pay.pos,h.pay.pole.1,un,av,hmin,hg,hk,hs,lmu,N,a4,c2,A];linarith only[h.q.hc,h.q.he.2,h.q.hi,h.bi,h.cz,h.pay.pos,h.pay.pole.1,un,uv,hmin,hg,hk,hs,lmu,xmu,N,c2,A]
   ·rcases h.vCases with A|⟨A,s,a9,b4,d9,e5⟩
    ·obtain F|F:=step53 w 0;linarith only[h.q.hc,h.q.hi,h.bi,h.cz,h.pay.pos,h.pay.pole.1,un,uk,ue,hmin,hk,O,N,S,a4,A,F];rcases h.uCases with J|⟨J,B,d0,c7,d6⟩;obtain I|I:=step53 i 0;obtain K|K:=step53 k 0;linarith only[h.q.hv.1,h.b0,h.so,F,I,K];linarith only[h.q.hc,h.q.he.2,h.q.hi,h.bi,h.cz,h.pay.pos,h.pay.pole.1,hmin,hk,O,N,S,a4,A,F,J,K];linarith only[h.q.hc,h.q.he.2,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,re,hmin,hs,O,N,S,a4,A,J,I];linarith only[h.q.hc,h.q.he.2,h.q.hi,h.bi,h.cz,h.pay.pos,uk,ur,hmin,hk,O,N,S,a4,A,J,B]
    ·have vr:=hv A
     obtain F|F:=h.byR74 0;linarith only[h.q.he.2,vr,F];linarith only[h.q.hc,h.q.he.2,h.q.hi,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,hmin,hs,O,N,S,a4,A,e5,F]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,ubL,ubM] at y
   rcases nu with A|A;linarith only[h.q.he.2,h.q.hi,h.q.hv.1,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,un,av,cm,hmin,hk,hX,lmu,xmu,O,y,A];linarith only[h.q.he.2,h.q.hi,h.b0,h.so,h.cz,h.pay.pos,ut,uv,ue,cm,hmin,hs,rv,lmu,xmu,O,y,A]
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hb0 high cost
  have hmin:2048≤H:=by unfold ubJ at lev;split at lev<;>omega
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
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
  rcases h.bucket hg with O|⟨O,b8⟩|⟨O,b8⟩|⟨O,b8⟩
  ·specialize one O
   simp only[Main,Mode53.spec,ubL,ubM] at one
   rcases one with ⟨N,S,a4,c2⟩|⟨N,S,a4⟩|⟨N,S,a4⟩|⟨N,S⟩|⟨N,S,a4,c2⟩|⟨N,S,a4⟩|⟨N,S,a4,_⟩|⟨N,S⟩
   ·linarith only[h.q.hv.1,h.q.hv.2,h.q.ha,h.b0,h.so,hmin,hg,hw,high.eq,N]
   ·linarith only[h.q.hv.1,h.q.hv.2,h.q.ha,h.b0,h.so,hmin,hg,hw,high.eq,N]
   ·linarith only[h.q.hc,h.q.hX,h.q.he.2,h.q.hv.1,h.b0,h.so,h.cz,h.pay.pos,ut,av,hmin,hg,la,hw,high.eq,N,S,a4]
   ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.2,h.q.hi,h.q.hv.1,h.b0,h.so,h.cz,h.pay.pos,ut,av,hmin,hg,la,high.eq,N,S]
   ·linarith only[h.q.hc,h.q.he.2,h.q.hi,h.q.hv.1,h.b0,h.so,h.cz,h.pay.pos,ut,av,hmin,hg,la,high.eq,N,S,a4,c2]
   ·linarith only[h.q.hc,h.q.hL,h.q.he.2,h.q.hi,h.q.hv.1,h.b0,h.so,h.cz,h.pay.pos,ut,av,hmin,hg,la,high.eq,N,S,a4]
   ·linarith only[h.q.hc,h.q.hX,h.q.he.2,h.q.hv.2,h.bi,h.cz,h.pay.floor,ut,uv,av,hmin,lm,high.eq,high.w2,O,N,S,a4]
   ·rcases se O N with ⟨eq7,y7⟩|ge8
    ·try simp only at y7
     rcases h.ubv high with ⟨A,s⟩|⟨A,s,a9,b4⟩|⟨A,s,a9,b4⟩|⟨A,s,a9,b4,d9⟩|⟨A,s,a9,b4,d9⟩
     ·rcases h.vCases with F|⟨F,Q,a7,a2,d5,c4⟩;obtain J|J:=step53 T 1519;linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.2,h.q.hv.2,h.bi,h.cz,av,hmin,lm,high.eq,high.w2,O,N,S,s,F,J];obtain I|I:=ubV h4 (by decide) 896;linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.2,h.q.hv.2,h.bi,h.cz,h.pay.floor,av,lm,high.eq,high.w2,O,N,S,F,J,I];obtain K|K:=ubV hkpe (by decide) 555;linarith only[h.q.he.1,h.q.hv.1,h.q.ha,ie,lm,high.eq,O,N,I,K];obtain U|U:=ubV hgap (by decide) 342;linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.2,h.q.hv.2,h.bi,h.cz,h.pay.floor,av,lm,high.eq,O,N,S,s,F,I,U];obtain V|V:=ubV hkpe (by decide) 556;linarith only[h.q.he.2,h.q.hv.1,h.q.hv.2,h.q.ha,lm,high.eq,O,N,U,V];obtain l|l:=h.byR74 684;linarith only[h.q.he.2,hg,high.eq,eq7,U,V,l];obtain a0|a0:=ubV hgap (by decide) 343;linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.2,h.q.hv.2,h.bi,h.cz,h.pay.floor,av,lm,high.eq,O,N,S,s,F,l,a0];obtain a1|a1:=ubV hwke (by decide) 2488;linarith only[h.q.he.2,h.q.hv.1,h.q.hv.2,h.q.ha,lm,high.eq,O,N,a0,a1];obtain o|o:=ubV hkpe (by decide) 558;linarith only[h.q.hv.1,h.q.ha,ie,lm,high.eq,O,N,a0,a1,o];obtain a3|a3:=ubV hrp (by decide) (-345);obtain a5|a5:=step53 k 2237;linarith only[h.q.he.2,h.q.hv.1,h.q.hv.2,h.q.ha,lm,high.eq,O,N,a3,a5];obtain b1|b1:=h.byH74 129;linarith only[h.q.he.2,h.q.ha,high.eq,eq7,a3,a5,b1];obtain b9|b9:=ubV hgap (by decide) 347;linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.2,h.q.hv.2,h.bi,h.cz,h.pay.floor,av,lm,high.eq,O,N,S,s,F,b1,b9];obtain b2|b2:=ubV hwke (by decide) 2517;linarith only[h.q.he.2,h.q.hv.1,h.q.hv.2,h.q.ha,lm,high.eq,O,N,b9,b2];obtain b3|b3:=h.byT74 386;linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.2,h.q.hv.2,h.bi,h.cz,av,lm,high.eq,O,N,S,s,F,b9,b2,b3];obtain c0|c0:=ubV hkpe (by decide) 565;linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.2,h.q.hv.1,h.q.hv.2,h.bi,h.cz,h.pay.floor,av,lm,high.eq,high.w2,O,N,S,b3,c0];obtain d8|d8:=h.byR74 695;linarith only[h.q.he.2,hg,high.eq,eq7,b9,c0,d8];obtain d2|d2:=ubV hkpe (by decide) 566;linarith only[h.q.hc,h.q.hL,h.q.hX,h.bi,h.cz,h.pay.floor,av,ie,lm,high.eq,high.w2,O,N,S,s,F,d8,d2];obtain c8|c8:=ubV hgap (by decide) 349;linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.2,h.q.hv.2,h.bi,h.cz,h.pay.floor,av,lm,high.eq,O,N,S,s,F,d2,c8];obtain c6|c6:=h.byT74 388;linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.2,h.q.hv.1,h.q.hv.2,h.bi,h.cz,av,lm,high.eq,high.w2,O,N,S,s,c8,c6];obtain c3|c3:=ubV hkpe (by decide) 568;linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.2,h.q.hv.1,h.q.hv.2,h.bi,h.cz,h.pay.floor,av,high.eq,high.w2,O,N,S,c8,c6,c3];linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.2,h.q.hv.2,h.bi,h.cz,h.pay.floor,av,lm,high.eq,high.w2,O,N,S,s,F,c3];linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.2,h.q.hv.2,h.bi,h.cz,h.pay.floor,av,lm,high.eq,O,N,S,s,F,o,a3];linarith only[A,d5]
     ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.2,h.q.hv.1,h.q.ha,h.bi,h.cz,ut,hmin,high.eq,high.w2,O,N,S,A,a9,b4]
     ·rcases h.vCases with F|⟨F,Q,a7,a2,d5,c4⟩;obtain J|J:=step53 r 1365;linarith only[h.q.he.2,h.q.ha,hmin,hg,lm,s,F,J];obtain I|I:=ubV hkpe (by decide) 555;linarith only[h.q.hi,h.q.ha,high.eq,high.w2,O,N,s,F,J,I];obtain K|K:=ubV hwke (by decide) 2477;linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.2,h.q.hi,h.bi,h.cz,ut,lm,high.eq,O,N,S,A,b4,F,I,K];obtain U|U:=ubV hgap (by decide) 342;linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.2,h.q.hi,h.bi,h.cz,ut,lm,high.eq,O,N,S,A,b4,F,K,U];obtain V|V:=ubV hkpe (by decide) 557;obtain l|l:=step53 b 0;linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.2,h.q.ha,h.cz,ut,lm,high.eq,O,N,S,A,b4,F,U,V,l];linarith only[h.q.he.2,h.bi,s,F,l];obtain l|l:=ubV hgap (by decide) 343;linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.2,h.q.hi,h.bi,h.cz,ut,lm,high.eq,O,N,S,A,b4,F,V,l];obtain a0|a0:=ubV hwke (by decide) 2490;obtain a1|a1:=ubV htri (by decide) (-1);linarith only[h.q.he.2,h.q.ha,lm,s,F,a1];linarith only[h.q.he.2,high.eq,O,N,l,a0,a1];obtain a1|a1:=ubV htri (by decide) (-1);linarith only[h.q.he.2,h.q.ha,lm,s,F,a1];linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.2,h.q.hi,h.bi,h.cz,ut,lm,high.eq,O,N,S,A,b4,F,l,a1];linarith only[h.q.he.2,h.q.hi,high.w2,a9,F,Q]
     ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hv.2,h.bi,h.cz,ut,hmin,ie,lm,high.eq,O,N,S,A,s,a9,b4]
     ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.2,h.bi,h.cz,ut,hmin,ie,lm,high.eq,O,N,S,A,s,a9,b4]
    ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.2,h.q.hv.2,h.bi,h.cz,h.pay.floor,ut,uv,av,hmin,lm,high.eq,high.w2,O,S,ge8]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,ubL,ubM] at y
   rcases hb2 O with A|⟨A,s⟩|A;linarith only[h.q.hL,h.q.hX,h.q.he.2,h.q.hi,h.q.hv.1,h.b0,h.so,h.cz,h.pay.pos,ut,av,hmin,la,high.eq,O,b8,y,A];linarith only[h.q.hX,h.q.he.2,h.q.hi,h.q.hv.1,h.b0,h.so,h.cz,h.pay.pos,ut,av,hmin,la,high.eq,O,b8,y,A,s];linarith only[h.q.hL,h.q.hX,h.q.he.2,h.q.hv.2,h.bi,h.cz,h.pay.floor,ut,uv,av,hmin,lm,high.eq,high.w2,O,b8,y,A]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,ubL,ubM] at y
   rcases hb3 O with A|⟨A,s,a9⟩|A;linarith only[h.q.hL,h.q.hX,h.q.he.2,h.q.hi,h.q.hv.1,h.b0,h.so,h.cz,h.pay.pos,ut,av,cm,hmin,la,high.eq,O,y,A];linarith only[h.q.he.2,h.q.hi,h.q.hv.1,h.b0,h.cz,h.pay.pos,ut,av,cm,hmin,lm,la,high.eq,O,y,A,s,a9];linarith only[h.q.hL,h.q.hX,h.q.he.2,h.bi,h.cz,h.pay.floor,ut,uv,av,cm,hmin,ie,lm,high.eq,high.w2,O,y,A]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,ubL,ubM] at y
   linarith only[h.q.hL,h.q.hX,h.q.he.2,h.q.hi,h.b0,h.cz,h.pay.pos,h.pay.pole.1,ut,av,cm,hmin,lm,la,high.eq,high.w2,b8,y]
end ProximityPrize.SubmissionBinaryLower.ube.ubf
end UnitLocalP64At2048x65

section UnitPointG128Skip63
namespace ProximityPrize.SubmissionBinaryLower.ube.ubf
set_option autoImplicit false
set_option maxHeartbeats 70000000
set_option maxRecDepth 7200
theorem uCXa:MixRules62 .skip 128 ⟨18490982,17534051,-16468080,3636100,9971401,-13606901,-4108910,0,1096271,50,247563,2127729,-3905088,20,34415,366767,296353⟩ 0:=by
 constructor
 ·intro k r e w a H c b v i p T u z L xT yT yW h lev hb0 hz cost mix
  norm_num[ubJ] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ez,ezr,erz,kz,kwz,az,ar⟩:=h.noG hz
  change Zero45 _ _ _ _ _ at cost
  rcases cost with ⟨W,j,b7,e2⟩|⟨W,j⟩|⟨W,j⟩|⟨W,j⟩|⟨W,j⟩
  ·linarith only[h.q.hc,h.q.hi,h.bi,h.cz,h.pay.pos,h.pay.pole.1,un,ue,ezr,erz,kz,W,j,b7,e2]
  ·rcases h.noGPay with A|⟨A,s⟩|A
   ·linarith only[h.q.he.1,h.q.hv.1,h.q.hv.2,h.b0,h.so,az,hz.hw,W,A]
   ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hv.1,h.q.hr,h.bi,h.cz,h.pay.floor,ez,ezr,erz,az,hz.hw,W,j,s]
   ·rcases h.ucJ with ⟨F,Q⟩|⟨F,Q⟩|⟨F,Q,a7,a2⟩|⟨F,Q,a7,a2⟩|⟨F,Q,a7,a2⟩|⟨F,Q,a7,a2⟩|⟨F,Q,a7,a2⟩
    ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hv.1,h.q.hr,h.bi,h.cz,ez,ezr,erz,az,hz.hw,W,j,A,Q]
    ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.2,h.q.hi,h.bi,h.cz,h.limit,h.pay.pole.1,un,ez,ezr,W,j,A,Q]
    ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hi,h.q.hv.1,h.q.hr,h.bi,h.cz,h.limit,ut,erz,W,j,F,a2]
    ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.2,h.q.hi,h.q.hv.1,h.bi,h.cz,h.limit,h.pay.pole.1,un,ezr,erz,W,j,a2]
    ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hv.1,h.q.ha,h.bi,h.cz,h.pay.pole.1,ut,ue,ezr,erz,W,j,a7,a2]
    ·obtain J|J:=step53 p 539
     ·rcases h.vCases with I|⟨I,a8,d1,d4,d7,d3⟩
      ·rcases h.neg hz with K|⟨K,a6⟩;obtain U|U:=step53 a 3;linarith only[h.q.hc,h.q.hL,h.q.hX,h.bi,h.cz,h.limit,ut,ez,W,j,F,a2,J,I,K,U];linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.2,h.q.hi,h.bi,h.cz,h.limit,ut,erz,W,j,F,a2,I,U];linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.2,h.bi,h.cz,h.limit,h.pay.pole.1,ut,ue,ez,W,j,a2,I,K]
      ·obtain ⟨ve,vr,vw,_⟩:=hz.hv I
       linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hi,h.bi,h.cz,h.pay.pole.1,W,j,a2,J,I,a8,d3,ve,vr]
     ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hi,h.q.hv.1,h.bi,h.cz,h.limit,h.pay.pole.1,un,ezr,erz,W,j,a2,J]
    ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.2,h.q.hi,h.bi,h.cz,h.limit,h.pay.pole.1,un,ez,ezr,erz,W,j,a2]
  ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.bi,h.cz,um,ut,rb,ez,ezr,erz,W,j]
  ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.bi,h.cz,um,ut,rb,ez,ezr,erz,W,j]
  ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.2,h.q.hi,h.b0,h.so,h.cz,h.pay.pos,ut,uk,ez,kwz,W,j]
 ·intro k r e w a H G c b v i p T u z L xT yT yW h lev hb0 hg ie hw hf hp cost mix
  norm_num[ubJ] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ef,gr,her,lf⟩:=h.outside hg hw hf
  obtain ⟨cost,more⟩:=cost
  rcases cost with ⟨W,j⟩|⟨W,j⟩|⟨W,j,b7⟩|⟨W,j,b7⟩|⟨W,j⟩;rcases hf with A|A;linarith only[h.q.hL,h.q.hX,h.q.he.2,h.q.hi,h.q.hv.2,h.bi,h.so,h.cz,h.pay.pos,h.pay.pole.1,un,uk,cm,hg,j,A];linarith only[h.q.hL,h.q.hX,h.q.he.2,h.q.hi,h.q.hv.1,h.q.ha,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,av,cm,hg,W,j,A];rcases hf with A|A;linarith only[h.q.hL,h.q.hX,h.q.he.2,h.q.hi,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,un,uv,cm,hg,W,j,A];linarith only[h.q.hL,h.q.hX,h.q.he.2,h.q.hi,h.q.hv.1,h.q.ha,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,av,cm,hg,W,j,A];linarith only[h.q.hL,h.q.hX,h.q.he.2,h.q.hi,h.q.hv.2,h.b0,h.so,h.cz,h.pay.pos,ut,uv,cm,gr,her,W,b7];linarith only[h.q.hL,h.q.hX,h.q.he.2,h.q.hi,h.q.hv.2,h.bi,h.cz,h.pay.pole.1,h.pay.floor,uv,av,cm,gr,her,hw,W,b7];linarith only[h.q.hL,h.q.hX,h.q.he.2,h.q.hi,h.q.hv.2,h.bi,h.cz,h.pay.pole.1,h.pay.floor,uv,av,cm,gr,her,hw,W,j]
 ·intro k r e w a H G c b v i p T u z L xT yT yW h lev hg ie hk hs hv hL hX cost mix
  norm_num[ubJ] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have rv:2*v≤r:=h.twoV73 hv
  obtain ⟨M,nu,lmu,xmu,nuq,rest,eqn⟩:=cost
  obtain O|O:=h.step hg
  ·specialize eqn O
   simp only[Mode53.spec,ubL,ubM] at eqn
   rcases eqn with ⟨N,S⟩|⟨N,S,a4,c2⟩|⟨N,S,a4,c2⟩|⟨N,S,a4⟩
   ·rcases nu with A|A;linarith only[h.q.hc,h.q.he.2,h.q.hi,h.q.hv.1,h.q.ha,h.b0,h.so,h.cz,h.pay.pos,ut,av,hg,hs,hL,hX,N,S,A];linarith only[h.q.hc,h.q.he.2,h.q.hi,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,un,uv,hg,hs,hL,hX,N,S,A]
   ·rcases nu with A|A;linarith only[h.q.hc,h.q.he.2,h.q.hi,h.q.hv.1,h.q.ha,h.b0,h.so,h.cz,h.pay.pos,ut,av,hg,hs,N,S,a4,c2,A];linarith only[h.q.hc,h.q.he.2,h.q.hi,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,un,uv,hg,hs,N,S,a4,c2,A]
   ·rcases nu with A|A;linarith only[h.q.hc,h.q.he.2,h.q.hi,h.q.hv.1,h.q.ha,h.b0,h.so,h.cz,h.pay.pos,ut,av,hg,hs,N,S,a4,c2,A];linarith only[h.q.hc,h.q.he.2,h.q.hi,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,un,uv,hg,hs,N,S,a4,c2,A]
   ·rcases h.vCases with A|⟨A,s,a9,b4,d9,e5⟩
    ·obtain F|F:=step53 w 0;linarith only[h.q.hc,h.q.hi,h.bi,h.cz,h.pay.pos,re,ut,ur,ue,hk,O,N,S,a4,A,F];rcases h.uCases with J|⟨J,B,d0,c7,d6⟩;obtain I|I:=step53 i 0;obtain K|K:=step53 k 0;linarith only[h.q.hv.1,h.b0,h.so,F,I,K];linarith only[h.q.hc,h.q.he.2,h.q.hi,h.bi,h.cz,h.pay.pos,h.pay.pole.1,hk,O,N,S,a4,A,F,J,K];linarith only[h.q.hc,h.q.he.2,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,re,hs,O,N,S,a4,A,J,I];linarith only[h.q.hc,h.q.he.2,h.q.hi,h.bi,h.cz,h.pay.pos,uk,ur,hk,O,N,S,a4,A,J,B]
    ·have vr:=hv A
     obtain F|F:=h.byR74 0;linarith only[h.q.he.2,vr,F];linarith only[h.q.hc,h.q.he.2,h.q.hi,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,hs,O,N,S,a4,A,e5,F]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,ubL,ubM] at y
   rcases nu with A|A;linarith only[h.q.he.2,h.q.hi,h.q.hv.1,h.q.ha,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,av,cm,hs,hL,lmu,xmu,O,y,A];linarith only[h.q.he.2,h.q.hi,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,ut,ue,cm,hs,rv,lmu,xmu,O,y,A]
 ·intro k r e w a H G c b v i p T u z L xT yT yW h lev hb0 high cost restY mainY pw85
  norm_num[ubJ] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have hg:=high.hi
  have ie:=high.src
  have hw:r+1≤w:=high.hw
  obtain ⟨lm,la,lb⟩:=h.peak high
  obtain ⟨rest,hb2,hb3,one,se⟩:=cost
  rcases h.bucket hg with O|⟨O,b8⟩|⟨O,b8⟩|⟨O,b8⟩
  ·have extra:=mainY O
   simp only[Main,ubq,skipSpec] at extra
   specialize one O
   simp only[Main,Mode53.spec,ubL,ubM] at one
   rcases one with ⟨N,S,a4,c2⟩|⟨N,S,a4⟩|⟨N,S,a4⟩|⟨N,S⟩|⟨N,S,a4,c2⟩|⟨N,S,a4⟩|⟨N,S,a4,_⟩|⟨N,S⟩
   ·linarith only[h.q.hv.1,h.q.hv.2,h.q.ha,h.b0,h.so,hg,hw,high.eq,N]
   ·linarith only[h.q.hv.1,h.q.hv.2,h.q.ha,h.b0,h.so,hg,hw,high.eq,N]
   ·linarith only[h.q.hc,h.q.hX,h.q.he.2,h.q.hv.1,h.b0,h.cz,h.pay.pos,h.pay.pole.1,ut,av,hg,la,hw,high.eq,N,S,a4]
   ·obtain A|A:=step53 r 115;obtain F|F:=step53 i 0;linarith only[h.q.hv.1,h.q.ha,h.b0,h.so,hg,high.eq,N,A,F];obtain J|J:=step53 r 114;linarith only[h.q.hv.1,h.q.hv.2,h.q.ha,h.b0,h.so,hg,high.eq,N,J];rcases h.uCases with I|⟨I,a8,d1,d4,d7⟩;obtain K|K:=ubS (ubj a) (by decide) 0;obtain U|U:=step53 a 0;linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.2,h.bi,h.cz,h.pay.pos,h.pay.pole.1,un,av,high.eq,O,N,S,F,J,U];linarith only[h.q.hv.1,h.q.hv.2,h.b0,h.so,hg,high.eq,N,A,U];linarith only[h.q.hv.1,h.q.hv.2,h.b0,h.so,ya,hg,high.eq,N,A,K];linarith only[h.q.hv.1,h.q.hv.2,h.b0,h.so,hg,high.eq,N,A,d1];rcases h.vCases with F|⟨F,Q,a7,a2,d5,c4⟩;rcases h.uCases with J|⟨J,B,d0,c7,d6⟩;rcases h.ueM high with ⟨I,a8⟩|I|⟨I,a8,d1,d4⟩|⟨I,a8,d1,d4⟩;obtain K|K:=h.byR74 57;linarith only[h.q.he.2,A,K];linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.2,h.q.hi,h.b0,h.so,h.cz,h.pay.pos,O,N,S,F,J,I,K];obtain K|K:=h.byR74 57;linarith only[h.q.he.2,A,K];linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hi,h.bi,h.cz,h.pay.pos,h.pay.pole.1,high.eq,O,N,S,A,F,J,I,K];obtain K|K:=ubS (ubj a) (by decide) 0;linarith only[ay,a8,K];obtain U|U:=step53 r 116;linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.2,h.q.hv.1,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,ya,hg,high.eq,N,S,J,K,U];linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.2,h.q.hi,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,O,N,S,F,J,U];linarith only[h.q.he.2,h.q.hv.1,h.q.hv.2,h.b0,h.so,hg,hw,high.eq,N,d1];linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.2,h.q.hi,h.q.hv.1,h.b0,h.so,h.cz,h.pay.pos,um,hg,high.eq,N,S,B,d0];obtain J|J:=step53 r 116;linarith only[hg,high.eq,N,Q,a2,J];linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.2,h.q.hi,h.bi,h.cz,h.pay.pos,h.pay.pole.1,high.eq,O,N,S,F,Q,c4,J]
   ·obtain A|A:=step53 r 102;linarith only[h.q.hc,h.q.he.2,h.q.hv.1,h.b0,h.cz,h.pay.pos,h.pay.pole.1,ut,av,hg,la,high.eq,N,S,a4,c2,A];rcases h.uCases with F|⟨F,Q,a7,a2,d5⟩;rcases h.vCases with J|⟨J,B,d0,c7,d6,e1⟩;linarith only[h.q.hc,h.q.he.2,h.q.hi,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,O,N,S,a4,c2,A,F,J];linarith only[h.q.hc,h.q.he.2,h.q.hi,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,hg,high.eq,N,S,a4,c2,F,J,B];linarith only[h.q.hc,h.q.he.2,h.q.hi,h.q.hv.1,h.b0,h.so,h.cz,h.pay.pos,um,hg,high.eq,N,S,a4,c2,Q,a7]
   ·obtain A|A:=h.byR74 44;linarith only[h.q.hc,h.q.hL,h.q.he.2,h.q.hv.1,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,un,av,hg,high.eq,N,S,a4,A];linarith only[h.q.hc,h.q.hL,h.q.he.2,h.q.hi,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,un,av,hg,high.eq,N,S,a4,A]
   ·clear * - N extra
    rcases extra with _|_|_|_|_|_|⟨_,_,_,bad⟩|_ <;> first | contradiction | omega
   ·rcases se O N with ⟨eq7,y7⟩|ge8
    ·simp only at y7
     rcases h.ubv high with ⟨A,s⟩|⟨A,s,a9,b4⟩|⟨A,s,a9,b4⟩|⟨A,s,a9,b4,d9⟩|⟨A,s,a9,b4,d9⟩;linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.2,h.q.hv.2,h.bi,h.cz,h.pay.floor,uv,av,lm,high.eq,high.w2,O,N,y7,s];obtain F|F:=step53 p 1013;linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hv.1,h.q.hv.2,h.bi,h.cz,ut,high.eq,O,N,y7,A,s,a9,b4,F];linarith only[h.q.hc,h.q.hL,h.q.hX,h.bi,h.cz,h.pay.pole.1,un,av,lm,high.eq,high.w2,O,N,y7,a9,b4,F];rcases h.vCases with F|⟨F,Q,a7,a2,d5,c4⟩;obtain J|J:=step53 r 85;linarith only[h.q.he.2,h.q.ha,hg,lm,s,F,J];obtain I|I:=h.byR74 42;linarith only[h.q.he.2,J,I];linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.2,h.q.hi,h.bi,h.cz,ut,lm,high.w5,O,N,y7,A,b4,F,I];linarith only[h.q.he.2,h.q.hi,high.w2,a9,F,Q];linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hv.2,h.bi,h.cz,ut,ie,lm,high.eq,O,N,y7,A,s,a9,b4];linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hv.2,h.bi,h.cz,ut,ie,lm,high.eq,O,N,y7,A,s,a9,b4]
    ·rcases h.ubv high with ⟨A,s⟩|⟨A,s,a9,b4⟩|⟨A,s,a9,b4⟩|⟨A,s,a9,b4,d9⟩|⟨A,s,a9,b4,d9⟩;linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.2,h.q.hv.2,h.bi,h.cz,h.pay.floor,uv,av,lm,high.eq,high.w2,O,S,ge8,s];linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.2,h.q.hv.1,h.q.ha,h.bi,h.cz,ut,high.eq,high.w2,O,S,ge8,A,a9,b4];linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.2,h.q.hi,h.bi,h.cz,h.pay.pole.1,ut,uv,high.eq,high.w2,high.w5,O,S,ge8,b4];linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.2,h.bi,h.cz,ut,ie,lm,high.eq,O,S,ge8,A,s,a9,b4];linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hv.2,h.bi,h.cz,ut,ie,lm,high.eq,O,S,ge8,A,s,a9,b4]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,ubL,ubM] at y
   rcases hb2 O with A|⟨A,s⟩|A;linarith only[h.q.hL,h.q.hX,h.q.he.2,h.q.hi,h.q.hv.1,h.b0,h.cz,h.pay.pos,h.pay.pole.1,ut,av,la,high.eq,O,b8,y,A];linarith only[h.q.hX,h.q.he.2,h.q.hi,h.q.hv.1,h.b0,h.cz,h.pay.pos,h.pay.pole.1,ut,av,la,high.eq,O,b8,y,A,s];linarith only[h.q.hL,h.q.hX,h.q.he.2,h.q.hv.2,h.bi,h.cz,h.pay.pole.1,h.pay.floor,ut,av,lm,high.eq,high.w2,O,b8,y,A]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,ubL,ubM] at y
   rcases hb3 O with A|⟨A,s,a9⟩|A;linarith only[h.q.hL,h.q.hX,h.q.he.2,h.q.hi,h.q.hv.1,h.b0,h.cz,h.pay.pos,h.pay.pole.1,ut,av,la,high.eq,O,b8,y,A];obtain F|F:=h.byR74 127;linarith only[h.q.he.2,h.q.hv.1,h.q.hv.2,h.q.ha,lm,O,F];rcases h.vCases with J|⟨J,B,d0,c7,d6,e1⟩;rcases h.uCases with I|⟨I,a8,d1,d4,d7⟩;rcases h.ueM high with ⟨K,a6⟩|K|⟨K,a6,c5,b5⟩|⟨K,a6,c5,b5⟩;obtain U|U:=h.byT74 0;linarith only[I,K,U];linarith only[h.q.he.2,h.q.hi,h.b0,h.so,h.cz,h.pay.pos,O,b8,y,A,s,a9,F,J,I,U];rcases h.ubv high with ⟨U,b6⟩|⟨U,b6,c9,c1⟩|⟨U,b6,c9,c1⟩|⟨U,b6,c9,c1,e4⟩|⟨U,b6,c9,c1,e4⟩;linarith only[h.q.hi,h.b0,h.so,h.cz,h.pay.pos,high.eq,O,b8,y,A,s,a9,F,J,I,K,U];obtain V|V:=step53 r 256;linarith only[h.q.hi,h.q.hv.1,h.bi,h.cz,h.pay.pos,h.pay.pole.1,high.w2,O,b8,y,A,s,a9,F,I,V];linarith only[h.q.he.2,h.q.hi,h.bi,h.cz,h.pay.pos,h.pay.pole.1,high.eq,O,b8,y,A,s,a9,J,I,K,V];obtain V|V:=step53 k 256;linarith only[h.q.hv.1,h.b0,h.so,high.eq,O,A,F,K,b6,V];linarith only[h.q.he.2,h.q.hi,h.bi,h.cz,h.pay.pos,h.pay.pole.1,O,b8,y,A,s,a9,F,J,I,V];linarith only[h.q.hv.1,ie,lm,high.eq,K,b6];linarith only[h.q.hv.1,ie,lm,high.eq,K,b6];linarith only[h.q.hi,h.bi,h.so,h.cz,h.pay.pos,h.pay.pole.1,high.eq,O,b8,y,A,s,a9,J,I,a6,c5];obtain U|U:=ubS (ubj a) (by decide) 0;linarith only[ay,a6,U];obtain V|V:=step53 k 256;obtain l|l:=step53 i 0;linarith only[h.q.hv.1,h.b0,h.so,high.eq,O,A,a6,V,l];linarith only[h.q.he.2,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,O,b8,y,A,s,a9,F,J,I,l];linarith only[h.q.he.2,h.q.hi,h.bi,h.cz,h.pay.pos,h.pay.pole.1,high.eq,O,b8,y,A,s,a9,J,I,a6,V];linarith only[h.q.he.2,h.q.hi,h.q.hv.1,h.b0,h.so,h.cz,h.pay.pos,um,high.eq,O,b8,y,A,s,a9,a8,d1];obtain I|I:=h.byR74 128;linarith only[h.q.he.2,h.q.hv.2,high.eq,high.w2,O,J,B,I];linarith only[h.q.hi,h.bi,h.cz,h.pay.pole.1,h.pay.floor,ie,high.eq,O,b8,y,A,s,a9,J,B,e1,I];linarith only[h.q.hL,h.q.hX,h.q.he.2,h.q.hv.2,h.bi,h.cz,h.pay.pole.1,h.pay.floor,ut,av,lm,high.eq,high.w2,O,b8,y,A]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,ubL,ubM] at y
   linarith only[h.q.hL,h.q.hX,h.q.he.2,h.q.hi,h.b0,h.cz,h.pay.pos,h.pay.pole.1,ut,av,cm,lm,la,high.eq,high.w2,b8,y]
end ProximityPrize.SubmissionBinaryLower.ube.ubf
end UnitPointG128Skip63
