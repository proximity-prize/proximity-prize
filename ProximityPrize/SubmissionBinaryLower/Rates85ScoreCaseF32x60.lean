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
private def YD:FQ.R:=.le (.mul 4 (.sub (.sub (.add QQ VC) Q9) QW)) Wk
private def YZ:FQ.R:=.eq QS Q0
private def Yr:FQ.R:=.le VC QCF
private def Yv:FQ.R:=.le Qg5 QK
private def Yf:FQ.R:=.ge (.mul 2 WrM) ZwV
private def Je:FQ.R:=.le (.sub QNx Q65) QT
private def Yd:FQ.R:=.le WbY QS
private def Yz:FQ.R:=.le (.mul (-15) Wk) QT
private def Jf:FQ.R:=.lt (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.mul 1058394806 WN) (.mul 690672626 QI)) (.mul (-864746004) QJ)) (.mul 139702363 QH)) (.mul 580286906 WD)) (.mul (-243166492) QF)) (.mul (-264625114) WO)) (.mul (-143172484) QcG)) (.mul 32878831 QS)) Qf8) (.mul 52025431 QP)) (.mul 18486171 QK)) (.mul 1826602 QT)) Qn
private def Ya:FQ.R:=.lt (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.mul 1058394806 WN) (.mul 690672626 QI)) (.mul (-864746004) QJ)) (.mul 139702363 QH)) (.mul 580286906 WD)) (.mul (-243166492) QF)) (.mul (-264625114) WO)) (.mul (-143172484) QcG)) (.mul 32878831 QS)) Qf8) (.mul (-128742713) Q0)) (.mul 52025431 QP)) (.mul 18486171 QK)) (.mul 1826602 QT)) Qn
private def Jg:FQ.R:=.le (.add VC QQ) QIp
private def Yh:FQ.R:=.eq WI QbD
private def YB:FQ.R:=.le WyH QK
private def JQ:FQ.R:=.le (.mul (-10) WI) QT
private def JR:FQ.R:=.le Wk Qcd
private def JS:FQ.R:=.le ZT8 QT
private def Jh:FQ.R:=.le (.mul 6 WI) QT
private def JT:FQ.R:=.le Wk QAk
private def Yk:FQ.R:=.eq Q0 Wk
private def Y2:FQ.R:=.le (.mul 30 Wk) QT
private def Ji:FQ.R:=.le Qcd Q0
private def YC:FQ.R:=.le (.add (.mul (-6) WI) QNz) QT
private def JU:FQ.R:=.le Zhc QS
private def Y3:FQ.R:=.eq Q0 QAk
private def YW:FQ.R:=.le (.mul (-3) Wk) QT
private def Y4:FQ.R:=.le (.mul (-12) Wk) QT
private def Jj:FQ.R:=.le ZUh QT
private abbrev B8:List FQ.C:=[⟨[Vl7,.le Vp Q5,.eq Q5 QI],[(-1),1,1]⟩]
private theorem B1:FQ.allOk 2 B8=true:=by decide +kernel
private abbrev Ug:List FQ.C:=[⟨[QZa,Qc3,.le QF Q3,QRv,.eq QJW QxJ,W1x,ZH,QnH],[(-7),10,12,(-6),1,10,(-6),2]⟩]
private theorem B3:FQ.allOk 7 Ug=true:=by decide +kernel
private abbrev Uk:List FQ.C:=[⟨[Jf,Qb,Qw,Qo,Qe,Qi,QE,Qd,Ql,Qz,Qu,WY,Qv,QB,QaE],[2,735444360,2542236,99008294,ZP3,53548452,181,WvH,WSq,56091050,529250228,279404726,WWV,WWP,286345149]⟩]
private theorem BY:FQ.allOk 15 Uk=true:=by decide +kernel
private abbrev B9:List FQ.C:=[⟨[Jf,Qb9,Qb,Qw,Qo,Qe,Qi,QE,Qd,Ql,QjZ,Qz,Qu,.le Q0 ZU,Qbb,QaE],[4,(-7),1470888720,5084472,756826040,Vhn,107096904,362,131515324,208101724,73944684,112182100,1617309908,73944691,7306408,572690298]⟩,⟨[Jf,Qb9,Qa,Qb,Qh,Qe,Wm,Qd,Ql,QjZ,QC,WY,ZR6,Qeg,QaE],[2,(-55154971),53548814,735444360,315517236,ZP3,58633648,WvH,WSq,WWV,112182100,808654954,92127313,WWP,Znr]⟩]
private theorem BX:FQ.allOk 16 B9=true:=by decide +kernel
private abbrev Ua:List FQ.C:=[⟨[Ya,Qcg,Qa,Qb,Qe,Qi,Qt,WX,Yd,Ql,ZS,XY,QiM,QuJ,ZR7,Je,.le (.add QQ VC) WbC,QaE],[5,(-321104016),774284780,1279426648,23568275160,1940408892,2086993012,215099623,164394155,260127155,92430855,559184252,49120164,656648208,58275968,9133010,215099623,500762797]⟩,⟨[Ya,Qcg,Qa,Qb,Qh,Qf,Qe,Qi,Qt,Yd,Ql,ZS,QuJ,ZR7,Je,.le (.sub (.add VC QW) Q5) Zfb,QaE],[12,(-884788167),1042128788,2795356252,1524069400,1617309908,X5P,3555910528,3907712416,XwY,XAz,Xsl,1393928504,436028047,Xse,575183292,Z1v]⟩,⟨[Ya,Qcg,Qa,Qb,Qp,Qh,Qf,Qe,Qt,Qd,Ql,ZS,QuJ,XFS,Yz,QaE,Qgd],[12,(-256485241),4400766330,2795356252,3555910528,1721342386,1617309908,X5P,351801888,XwY,XAz,Xsl,1196655518,W9C,Xse,Z1v,772456278]⟩,⟨[Ya,Qcg,Qa,Qb,Qp,Qc,Qe,Qt,WX,Yd,Ql,ZS,XY,QuJ,XFS,Yz,QaE,Jg],[2,(-59461538),1063773395,509314651,766339524,12280041,ZP3,58633648,83583841,WvH,WSq,WWV,226129709,260203275,43213673,WWP,202761127,95863882]⟩,⟨[Ya,Qcg,Qa,Qb,Qp,Qh,Qe,Qt,Qd,Ql,QUw,XY,QT3,Qv,Yz,QaE,Qgd],[8,(-587399646),3214280480,2133122486,3448813624,1136676982,37709240256,234534592,263030648,416203448,1056437388,808654954,124922751,147889368,14612816,1145379872,1043189546]⟩,⟨[Ya,Qcg,Qa,Qb,Qp,Qc,Qe,Qt,WX,Yd,Ql,XY,QuJ,QT3,Qv,Yz,QaE,Jg],[2,(-53220207),1063773395,509314651,766339524,12280041,ZP3,58633648,83583841,WvH,WSq,226129709,260203275,43213673,WWV,WWP,202761127,95863882]⟩,⟨[Ya,Qcg,Qa,Qb,Qh,Qe,Qi,Qt,Qd,Ql,ZS,QUw,ZJ,XY,Yz,QaE,Qgd],[2,(-47416194),191212216,XAh,346630621,ZP3,1112048908,1170682556,WvH,WSq,WWV,139186596,249845502,XR1,WWP,Znr,198336011]⟩,⟨[Ya,Qcg,Qa,Qb,Qh,Qe,Qi,Qt,WX,Qd,Ql,ZS,ZJ,XY,QuJ,Yz,QaE,Jg],[2,(-106565609),647033653,XAh,148294610,ZP3,1112048908,1170682556,128742713,WvH,WSq,WWV,378588215,XR1,198336011,WWP,157602255,128742713]⟩,⟨[Ya,Qcg,Qj,Qp,Qh,Qf,Qe,Qm,WX,Yd,Ql,Qy,QZG,Zvq,Yk,Qcl,W0G,QZV],[1,80810759,794086934,187944218,544966551,367722180,4698996620,14658412,143172484,32878831,52025431,XAh,18486171,1826602,95863882,143172484,698839063,301800059]⟩,⟨[Ya,Qcg,Qa,Qb,Qf,Qe,Qm,Yd,Ql,QU,QZG,Zvq,Yk,QaE,Qr,QdV,.le Q9 Qqo],[2,161621518,376924252,XAh,XR1,9397993240,29316824,WvH,WSq,50775446,WWV,WWP,191727764,Znr,967580772,486332984,237221527]⟩,⟨[Ya,Qcg,Qb,Qh,Qf,Qe,Qm,Yd,Ql,QU,QZG,Zvq,Yk,QaE,Qr,QdV,.le W14 Q9],[6,484864554,Ws3,753848504,Woo,28193979720,87950472,ZEY,WnU,529250590,WgJ,Wl3,575183292,Wjw,1395045308,705150448,419108175]⟩,⟨[Ya,Qcg,Qb,Q6,Qf,Qe,Qi,Wm,Yd,Ql,QU,QCt,Y2,Yk,QaE,Qr,XN],[2,(-62),XAh,109408732,XR1,ZP3,318290604,376924252,WvH,WSq,50775446,WWV,WWP,191727764,Znr,967580772,237221527]⟩,⟨[Ya,Qcg,Qb,Qh,Q6,Qf,Qe,Qm,Yd,Ql,Qy,QCt,Y2,Yk,QaE,Qad,Zh],[1,(-31),151535679,241895193,1271299,216186501,4698996620,14658412,32878831,52025431,292670639,18486171,1826602,95863882,143172484,244232026,28045344]⟩]
private theorem BU:FQ.allOk 17 Ua=true:=by decide +kernel
private abbrev Ub:List FQ.C:=[⟨[Ya,Qcg,Qb,Qh,Q6,Qf,Qe,Qm,Yd,Ql,Qy,QCt,Y2,Yk,QaE,Qr,XM],[3,(-93),698839063,237221527,X4n,404327477,14096989860,43975236,98636493,156076293,W9C,55458513,5479806,287591646,429517452,976928104,404328020]⟩,⟨[Ya,Qcg,Qa,Qb,Qh,Qf,Qe,Wm,WX,Yd,Ql,QU,Ww,QCt,Y2,Yk,Vn,QaB],[6,(-186),1961277039,Ws3,1283098008,Woo,WBf,ZkV,Wjw,ZEY,WnU,W9C,976928104,WgJ,Wl3,575183292,Wjw,1549796658]⟩,⟨[Ya,Qcg,Qb,Qh,Qf,Qe,Qt,Qd,Ql,QUw,Qgk,XS,QA,W5,.le (.mul (-10) Wk) QT,VlS,Qv,QaE],[4,(-257566088),266206758,549865458,359080942,Vhn,117267296,131515324,208101724,330630168,(-422800510),359081666,53547728,422800510,7306408,251238363,73944684,572689936]⟩,⟨[Ya,Qcg,Qb,Qh,Qf,Qe,Qt,WX,Qd,Ql,ZS,QUw,Qgk,XS,W5,YW,VlT,QaE],[4,(-117397217),159111302,496317730,359080942,Vhn,117267296,26773864,131515324,208101724,73944684,491273352,(-503122102),385855530,476348238,7306408,278012227,545916072]⟩,⟨[Ya,Qcg,Qa,Qb,Qh,Qf,Qe,Qt,WX,Qd,Ql,QUw,QA,Yf,W5,.le (.mul 0 Wk) QT,QT3,Qv],[12,(-538677962),2795314806,3144266802,2217870280,1077242826,X5P,351801888,Z1v,XwY,XAz,873284876,1333466448,604549358,95578266,Xse,167303457,Xsl]⟩,⟨[Ya,Qcg,Qa,Qb,Qh,Qf,Qe,Qt,WX,Qd,Ql,ZS,QUw,Qgk,Yf,W5,.le (.mul (-13) Wk) QT,QCb],[4,(-473433799),931771602,159111302,442964216,359080942,Vhn,117267296,572689936,131515324,208101724,73944684,1476398468,(-888977632),53353514,476348238,7306408,278012227]⟩,⟨[Ya,Qcg,Qa,Qb,Qh,Qf,Qe,Qt,WX,Qd,Ql,QUw,QA,Yf,W5,ZD,Q2e,Qv],[12,(-160232600),2795314806,3144266802,2217870280,1077242826,X5P,351801888,Z1v,XwY,XAz,873284876,1333466448,604549358,95578266,Xse,167303457,Xsl]⟩,⟨[Ya,Qcg,Qk,Qj,Qh,Qf,Qe,Qm,WX,Qd,Ql,ZS,QUw,Qgk,W5,YW,Qu8,Qhu],[6,(-900217543),932246222,1235103044,1209887776,73210232,28193979720,87950472,Wjw,ZEY,WnU,WgJ,4010982600,(-2391719439),1532684535,Wl3,593393839,1283573359]⟩,⟨[Ya,Qcg,Qa,Qk,Qj,Qe,Qm,WX,Qd,Ql,ZS,QUw,Qgk,W5,YW,Qu8,Qan,QdY],[2,31458436,354489104,145705894,32808500,9397993240,29316824,72495300,WvH,WSq,WWV,768655428,(-513070427),440575127,WWP,150436382,45757857,213849668]⟩,⟨[Ya,Qcg,Qa,Qb,Qj,Qh,Qf,Qe,Qm,WX,Qd,Ql,ZS,QUw,Qgk,YW,Qu8,Qby],[20,(-5720639),4818918552,2857176616,694147856,4863329840,4497266984,93979932400,293168240,5405251412,657576620,1040508620,369723420,8235648564,(-5405251412),36532040,1550121677,2541801732]⟩,⟨[Ya,Qcg,Qa,Qb,Qh,Qf,Qe,Qt,WX,Qd,Ql,ZS,QUw,Qgk,QA,YW,Qu8,QcV],[4,460156403,1249975992,793603388,336257188,677285332,Vhn,117267296,572689936,131515324,208101724,73944684,630409020,(-572689936),158143848,7306408,198940303,636408780]⟩,⟨[Ya,Qcg,Qb,Qc,Qh,Qe,Zk,WX,Qd,Ql,QUw,Qgk,QA,Yf,Y4,Qjv,Qv,Qhu],[36,(-11290647950),13237998480,4802414052,19978633168,169691581152,351801888,5154209424,1183637916,1872915516,4535812412,6861025608,7694763564,5723150324,65757672,(-1257321267),665502156,16947789780]⟩,⟨[Ya,Qcg,Qa,Qb,Qe,Qm,WX,Yd,Ql,Qgk,Yf,Yk,Y4,Qjv,Qv,Qr,Qan,QeV],[20,896862866,3239649472,7354443600,93979932400,293168240,2487253508,657576620,1040508620,8086549540,3524601016,3991972656,36532040,(-698511815),369723420,17294920080,1338728824,376196172]⟩,⟨[Ya,Qcg,Qa,Qb,Qh,Qe,Qm,WX,Yd,Ql,QcI,Yf,Yk,Y4,Qjv,Qv,Qr,Qds],[60,13130950,5284890318,22063330800,920857198,281939797200,879504720,11895818622,1972729860,3121525860,4851929724,3965272874,9298460320,109596120,(-2095535445),1109170260,51884760240,3305469582]⟩,⟨[Ya,Qcg,Qa,Qb,Qh,Qe,Qm,WX,Yd,Ql,QA,QcI,Yk,Y4,Qjv,Qv,QY,Vn],[12,2626190,3436141788,4412666160,2563335164,56387959440,ZkV,Z1v,XwY,XAz,3965272874,177331370,1859692064,Xse,(-419107089),Xsl,(-5484139448),Z1v]⟩,⟨[Ya,Qcg,Qa,Qb,Qp,Qh,Qe,Qt,WX,Yd,Ql,ZS,Qgk,QA,QcI,Yk,.le (.mul (-9) Wk) QT,W0p],[12,(-260404519),6190549492,4412666160,4472477512,845265356,X5P,351801888,Z1v,XwY,XAz,Xsl,(-1718069808),1388168162,1036366274,1859692064,Xse,(-419107089)]⟩,⟨[Ya,Qcg,Qa,Qb,Qh,Qe,Qi,Qt,WX,Yd,Ql,ZS,QA,QcI,Yf,Yk,Yz,Q6t],[12,(-547996264),1718071980,4412666160,845265356,X5P,5617857384,5969659272,Z1v,XwY,XAz,Xsl,1101823194,750021306,572689936,1859692064,Xse,Woo]⟩,⟨[Ya,Qcg,Qa,Qb,Qp,Qh,Qf,Qe,Qt,WX,Ql,ZS,QA,QcI,Yf,.eq Q0 Qao,YZ,Jj],[6,(-198871046),1851833963,Ws3,573690884,981442130,Woo,WBf,ZkV,Wjw,WnU,WgJ,690613960,95605927,Znr,(-187772872),(-197272986),Wl3]⟩,⟨[Ya,Qcg,Qa,Qb,Qp,Qh,Qf,Qe,Qt,WX,Ql,ZS,QA,QcI,Yf,.eq Q0 QIt,Yr,Jj],[6,(-189370932),1851833963,Ws3,573690884,981442130,Woo,WBf,ZkV,Wjw,WnU,WgJ,690613960,95605927,Znr,(-122015210),WvH,Wl3]⟩,⟨[Ya,Qcg,Qa,Qb,Qh,Qf,Qe,Qi,Qt,WX,Yd,Ql,ZS,QA,QcI,Yf,QRW,Jj],[6,(-564916676),1278143079,Ws3,981442130,Woo,WBf,573690884,749591828,Wjw,9500114,WnU,WgJ,690613960,95605927,Znr,187772872,Wl3]⟩]
private theorem BV:FQ.allOk 17 Ub=true:=by decide +kernel
private abbrev Ud:List FQ.C:=[⟨[Ya,Yh,Qa,Qb,Qh,Qf,Qe,Qi,Wm,WX,Qd,Ql,ZeD,QU,Ww,YB,Qkl,JQ,YD],[2,(-207086228),137160127,XAh,197445418,XR1,ZP3,230253918,288887566,Znr,WvH,WSq,315204510,225297611,134746056,WWV,34613900,WWP,71586242]⟩,⟨[Ya,Yh,Qb,Qp,Qh,Qf,Qe,Qi,Qt,Qd,Ql,ZeD,QU,YB,Qkl,JQ,QaE,QbU],[6,(-594781449),Ws3,565447723,XSz,Woo,WBf,1212507541,1388408485,ZEY,WnU,1196655518,W9C,WgJ,381360923,Wl3,Wjw,X4n]⟩,⟨[Ya,Yh,Qa,Qb,Qh,Qf,Qe,Qi,Wm,WX,Qd,Ql,ZeD,QU,Ww,YB,JR,JS,YD],[2,(-201697960),137160127,XAh,197445418,XR1,ZP3,230253918,288887566,Znr,WvH,WSq,315204510,225297611,134746056,WWV,34613900,WWP,71586242]⟩,⟨[Ya,Yh,Qb,Qp,Qh,Qf,Qe,Qi,Qt,Qd,Ql,ZeD,QU,JR,ZRY,JS,QaE,QbU],[6,(-412014448),Ws3,565447723,XSz,Woo,WBf,1212507541,1388408485,ZEY,WnU,1196655518,W9C,X4n,WgJ,Wl3,Wjw,X4n]⟩,⟨[Ya,Yh,Qa,Qb,Qh,Qf,Qe,Qi,Wm,WX,Qd,Ql,ZeD,QU,Ww,YB,Jh,QaE,YD],[6,(-69720576),411480381,Ws3,1007703054,Woo,WBf,275394954,451295898,443668104,ZEY,WnU,114879930,537437233,681149368,WgJ,Wl3,415366800,WgJ]⟩,⟨[Ya,Yh,Qb,Qp,Qh,Qe,Qm,Qd,Ql,ZeD,Qy,YB,JT,Jh,QaE,QbU,Qr,WfL],[2,(-272022783),735444360,58633286,486332984,9397993240,29316824,WvH,WSq,1477091778,(-279404726),WWV,396671959,WWP,Znr,433644301,1670858722,808654954]⟩,⟨[Ya,Yh,Qa,Qb,Qh,Qf,Qe,Qt,WX,Qd,Ql,ZeD,QU,Ww,YB,JT,Jh,QbU,Vn],[6,(-421959483),323529909,Ws3,XSz,Woo,WBf,ZkV,Wjw,ZEY,WnU,2854839870,W9C,888977632,WgJ,795907011,Wl3,906824037,Wjw]⟩,⟨[Ya,Yh,Qa,Qb,Qh,Q6,Qf,Qe,Wm,WX,Qd,Ql,QU,Ww,YB,Ji,YC,QaE,YD],[6,(-929854122),906067575,Ws3,788510814,494587194,Woo,WBf,ZkV,662860344,ZEY,WnU,610501313,535021208,WgJ,553264410,Wl3,196174560,165715086]⟩,⟨[Ya,Yh,Qa,Qb,Qp,Qh,Qf,Qe,Qt,JU,Ql,QU,YB,Ji,YC,QaE,QbU,.le Wk (.sub Qg5 WI)],[6,(-127969283),1212507541,Ws3,1777955264,XSz,Woo,WBf,ZkV,ZEY,WnU,W9C,WgJ,87677052,Wl3,Wjw,X4n,326562863]⟩,⟨[Ya,Yh,Qa,Qb,Qh,Qf,Qe,Qt,Ql,QU,Ww,Ji,YC,QaE,QbU,Yv,Qsp,YZ],[6,(-109596432),323529909,Ws3,XSz,Woo,WBf,ZkV,WnU,W9C,888977632,87677052,Wl3,Wjw,47789133,WgJ,7008927,(-197272986)]⟩,⟨[Ya,Yh,Qb,Q6,Qf,Qe,Qi,Wm,Ql,QU,YC,QaE,Yv,Qsp,Y3,Yr,Qr,XN],[6,(-498),Ws3,328226196,Woo,WBf,954871812,1130772756,WnU,152326338,Wl3,Wjw,WgJ,54798060,(-21919390),WvH,2902742316,711664581]⟩,⟨[Ya,Yh,Qb,Qh,Q6,Qf,Qe,Qm,Ql,Qy,YC,QaE,Yv,Qsp,Y3,Yr,Qad,Zh],[3,(-249),454607037,725685579,3813897,648559503,14096989860,43975236,156076293,878011917,5479806,429517452,55458513,27399030,(-10959695),32878831,732696078,84136032]⟩,⟨[Ya,Yh,Qb,Qh,Q6,Qf,Qe,Qm,Ql,Qy,YC,QaE,Yv,Qsp,Y3,Yr,Qr,XM],[3,(-249),698839063,237221527,X4n,404327477,14096989860,43975236,156076293,W9C,5479806,429517452,55458513,27399030,(-10959695),32878831,976928104,404328020]⟩,⟨[Ya,Yh,Qa,Qb,Qh,Qf,Qe,Wm,WX,Ql,QU,Ww,YC,Yv,Qsp,Y3,Yr,Vn,QaB],[6,(-498),1961277039,Ws3,1283098008,Woo,WBf,ZkV,Wjw,WnU,W9C,976928104,Wl3,WgJ,54798060,(-21919390),WvH,Wjw,1549796658]⟩,⟨[Ya,Yh,Qa,Qb,Qh,Qf,Qe,Qt,JU,Ql,QU,Ww,YC,QaE,QbU,Yv,Qsp,.le Quu QS],[6,(-175354602),323529909,Ws3,XSz,Woo,WBf,ZkV,109595934,WnU,W9C,888977632,Wl3,Wjw,47789133,WgJ,7008927,87677052]⟩]
private theorem BZ:FQ.allOk 18 Ud=true:=by decide +kernel
end ProximityPrize.SubmissionBinaryLower
namespace ProximityPrize.SubmissionBinaryLower.ube.ubf
set_option autoImplicit false
set_option maxHeartbeats 70000000
set_option maxRecDepth 7200
theorem uDNe:Rules53 .f 32 ⟨1058394806,690672626,-864746004,139702363,580286906,-243166492,-264625114,-143172484,32878831,0,0,5000000000,-128742713,52025431,18486171,0,1826602⟩:=by
 constructor
 ·intro k r e w a H c b v i p T u z L xT yT h lev hb0 hz cost
  have A:=h.pay.pole.1
  have B:=h.oddLimit
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  norm_num[ubJ] at lev
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ez,ezr,erz,kz,kwz,az,ar⟩:=h.noG hz
  change udL _ _ _ _ _ at cost
  rcases cost with ⟨t,l,x,y⟩|⟨t,y⟩|⟨t,y⟩
  ·exact jnp15 BY 0 h.bi h.q.hr h.q.he.1 A un yn h.q.hc h.cz ezr erz kz l y B
  ·exact jnp16 BX 0 lev h.bi h.q.hr h.q.he.1 A un yn h.q.hc h.cz h.q.hL ezr erz t y B
  ·have low:4*(k-r+w)≤ -H:=by have:=h.q.hH;omega
   exact jnp16 BX 1 lev h.q.hi h.bi h.q.he.2 A ue h.q.hc h.cz h.q.hL ez kz low y B
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hb0 hg ie hw hf hp cost
  have A:=h.pay.pole.1
  have B:=h.oddLimit
  have D:=h.q.he.2
  have F:=h.q.hi
  have I:=h.q.hL
  have J:=h.q.hv.2
  have K:=h.bi
  have M:=h.cz
  have N:=h.q.hc
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  norm_num[ubJ] at lev
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ef,gr,her,lf⟩:=h.outside hg hw hf
  obtain ⟨qf,fx⟩:=cost
  change FarP45 _ _ _ at qf
  rcases qf with ⟨t,y⟩|⟨t,y⟩
  ·rcases fx (by have:=h.q.hH;omega) with x|x
   ·exact jnp17 BU 0 lev F K A un uv ya cm M I ef gr her t y x B
   ·exact jnp17 BU 1 lev F K D h.so A un uv cm M I her t y x B
  ·rcases hp with a1|⟨a1,l⟩|a1;rcases hf with s0|s0;exact jnp17 BU 2 lev F K J D h.so A uv N M I her a1 y B s0;exact jnp17 BU 3 lev F K J h.q.ha A uv ya cm M I ef her a1 y B s0;rcases hf with s0|s0;exact jnp17 BU 4 lev F K J D A uv N M hg ef a1 l y B s0;exact jnp17 BU 5 lev F K J h.q.ha A uv ya cm M ef her a1 l y B s0;rcases hf with s0|s0;exact jnp17 BU 6 lev F K D A un uv N M I hg hw ef y B s0;exact jnp17 BU 7 lev F K D A un uv ya N M I hw ef her y B s0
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
  have R:=h.vCases
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  norm_num[ubJ] at lev
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have rv:2*v≤r:=h.twoV73 hv
  obtain ⟨M,nu,lmu,xmu,nuq,rest,eqn⟩:=cost
  obtain g|g:=h.step hg
  ·specialize eqn g
   simp only[Mode53.spec,ubL,ubM] at eqn
   rcases eqn with ⟨t,y⟩|⟨t,l,x,y⟩|⟨t,l,x,y⟩|⟨l,x,y⟩
   ·rcases nu with s0|s0;exact jnp18 BZ 0 lev F I D J A un ue ya N K hg hs rv lmu t y s0;exact jnp18 BZ 1 lev I Q D J A un uv N K hg hs lmu t y B s0
   ·rcases nu with s0|s0;exact jnp18 BZ 2 lev F I D J A un ue ya N K hg hs rv lmu t y s0;exact jnp18 BZ 3 lev I Q D J A un uv N K hg hs t l y B s0
   ·rcases nu with s0|s0
    ·exact jnp18 BZ 4 lev F I D J A un ue ya N K hg hs rv lmu y B s0
    ·rcases R with s1|⟨s1,s11,s12,s13,s14,s15⟩
     ·obtain s2|s2:=step53 w 10;exact jnp18 BZ 5 lev I Q D A ut N K hg hk lmu t y B s0 s1 s2;obtain s3|s3:=h.byR74 7;exact jnp17 BU 8 lev h.q.hv.1 Q D J A ut ya cm K hk l y g h.limit s2 s3;obtain s4|s4:=step53 w 11;exact jnp17 BU 9 lev F I J A ut cm K hs l y g B s1 s3 s4;exact jnp17 BU 10 lev I D J A ut cm K hs l y g B s1 s3 s4
     ·have s16:1≤e:=by have:=F;omega
      have s17:=hv s1
      exact jnp18 BZ 6 lev F I D J A uv ya N K hg hs rv lmu t y s0 s11
   ·rcases R with s0|⟨s0,s01,s02,s03,s04,s05⟩
    ·obtain s1|s1:=step53 w 0;exact jnp17 BU 11 lev I re J A un ue cm K hs l y g B s0 s1;obtain s2|s2:=step53 i 0;exact jnp17 BU 12 lev I D re J A ut cm K hk l y g B s1 s2;exact jnp17 BV 0 lev I D re J A ut cm K hk l y g B s0 s2
    ·have s06:1≤e:=by have:=F;omega
     have s07:=hv s0
     exact jnp17 BV 1 lev F I D J A ue ya cm K hs rv l y g s01 s07
  ·have y:=rest (by have:=h.q.hH;omega)
   simp only[Mode53.spec,ubL,ubM] at y
   rcases nu with s0|s0
   ·exact jnp18 BZ 7 lev F I D re J A ue ya N K hs rv lmu g y B s0
   ·rcases uca nuq with s1|⟨s1,s11⟩
    ·exact jnp18 BZ 8 lev F I Q D J A uv cm K hs lmu g y B s0 s1
    ·rcases h.bucket hg with s2|⟨s2,s21⟩|⟨s2,s21⟩|⟨s2,s21⟩
     ·exact jLb fun O=>FQ.f2 B1 0 lev g s2
     ·exact jnp18 BZ 9 lev F I D J A uv K hs rv g y B s0 s1 s11 s21
     ·rcases R with s3|⟨s3,s31,s32,s33,s34,s35⟩
      ·obtain s4|s4:=step53 w 0;exact jnp18 BZ 10 lev I re J A un ue K hs y B s1 s11 s2 s21 s3 s4;obtain s5|s5:=step53 i 0;exact jnp18 BZ 11 lev I D re J A ut K hk y B s1 s11 s2 s21 s4 s5;exact jnp18 BZ 12 lev I D re J A ut K hk y B s1 s11 s2 s21 s3 s5
      ·have s36:1≤e:=by have:=F;omega
       have s37:=hv s3
       exact jnp18 BZ 13 lev F I D J A ue ya K hs rv y s1 s11 s2 s21 s31 s37
     ·exact jnp18 BZ 14 lev F I D J A uv cm K hs rv y B s0 s1 s11 s21
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hb0 high cost
  have A:=h.pay.pole.1
  have B:=h.q.he.2
  have D:=h.q.hi
  have F:=h.q.hL
  have I:=h.cz
  have J:=h.q.hc
  have K:=h.oddLimit
  have M:=h.bi
  have N:=h.so
  have Q:=h.q.hv.1
  have R:=h.q.hv.2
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
   ·exact jnp17 BV 2 lev M B N A uv J I hg high.eq hw high.w2 la y t l K
   ·exact jnp17 BV 3 lev M B N A uv ya J I F hg high.eq hw la y t K
   ·exact jnp17 BV 4 lev D M B N A uv ya J I hg high.w2 lm la y t l
   ·exact jnp17 BV 5 lev D M B N A uv ya J I F hg high.eq lm la y t
   ·exact jnp17 BV 6 lev D M B N A uv ya J I hg high.w2 lm la y t l
   ·obtain s0|s0:=h.byR74 11
    ·rcases h.vCases with s1|⟨s1,s11,s12,s13,s14,s15⟩
     ·obtain s2|s2:=h.byR74 10;exact jnp17 BV 7 lev h.b0 Q B N A ut ya J I F hg high.eq la y t s2;obtain s3|s3:=ubS (ubj a) (by decide) 0;exact jnp17 BV 8 lev D h.b0 Q A ut ya J I F hg high.eq la y t s2 s3;exact jnp17 BV 9 lev D M Q B N A ut ya J I F hg high.eq y t s3
     ·have s16:1≤e:=by have:=D;omega
      exact jLb fun O=>FQ.f7 B3 0 lev B hg high.eq t s0 s11 s13
    ·exact jnp17 BV 10 lev D M B N A uv ya J I F hg high.eq high.w2 y t s0
   ·rcases h.vCases with s0|⟨s0,s01,s02,s03,s04,s05⟩
    ·obtain s1|s1:=h.byR74 10;exact jnp17 BV 11 lev M h.q.ha B A av ya J I hg high.eq high.w2 lm y t l s1;obtain s2|s2:=ubS (ubj a) (by decide) 1;exact jnp17 BV 12 lev D M A ut ya cm I high.eq lm g y t l s0 s1 s2;exact jnp17 BV 13 lev D M B A ut ya cm I high.w5 lm g y t l s0 s2
    ·have s06:1≤e:=by have:=D;omega
     exact jnp17 BV 14 lev D M B A ut ya cm I high.w2 high.w5 g y t l s0 s01
   ·rcases se g t with ⟨eq7,y7⟩|ge8
    ·simp only at y7
     exact jnp17 BV 15 lev D M R B A uv ya cm I F high.eq high.w2 high.w5 g y7 eq7
    ·exact jnp17 BV 16 lev D M B A un uv ya cm I F high.w2 high.w5 lm g y ge8
  ·have y:=rest (by have:=h.q.hH;omega)
   simp only[Mode53.spec,ubL,ubM] at y
   have top:=hb2 g
   exact jnp17 BV 17 lev D M R B N A uv ya I F high.w2 high.w5 lm g cg y
  ·have y:=rest (by have:=h.q.hH;omega)
   simp only[Mode53.spec,ubL,ubM] at y
   have top:=hb3 g
   exact jnp17 BV 18 lev D M R B N A uv ya I F high.w2 high.w5 lm g cg y
  ·have y:=rest (by have:=h.q.hH;omega)
   simp only[Mode53.spec,ubL,ubM] at y
   exact jnp17 BV 19 lev D M B N A un uv ya cm I F high.w2 high.w5 lm cg y
end ProximityPrize.SubmissionBinaryLower.ube.ubf
