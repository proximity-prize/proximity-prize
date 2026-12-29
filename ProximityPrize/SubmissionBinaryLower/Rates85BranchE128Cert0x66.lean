import Mathlib.Tactic.Linarith
import ProximityPrize.SubmissionBinaryLower.FarkasCore
import ProximityPrize.SubmissionBinaryLower.Extra53
import ProximityPrize.SubmissionBinaryLower.AffineZero68
import ProximityPrize.SubmissionBinaryLower.Rates85EdgePrice70
import ProximityPrize.SubmissionBinaryLower.Rates85PayCore85
import ProximityPrize.SubmissionBinaryLower.Rates85TMoveShape69
set_option Elab.async false
set_option linter.all false
noncomputable section
open ProximityPrize.SubmissionBinaryLower.uiD
private theorem jLb {a b:ℤ} (u:a<b→False):b≤a:=Int.not_lt.mp u
section ProofsBranchE128Cert0x66
namespace ProximityPrize.SubmissionBinaryLower
private def Yz:FQ.R:=.le (.mul 128 QBs) XKw
private def Y1:FQ.R:=.le Xil W2A
private def YE:FQ.R:=.le QH (.k 255)
private def Yy:FQ.R:=.le Q0e W2A
private def Y2:FQ.R:=.le QH Wk7
private def YF:FQ.R:=.le Qid QhC
private def YG:FQ.R:=.eq QQ QkV
private abbrev Rd:List FQ.C:=[⟨[Zh,Vi],[1,1]⟩]
private theorem Rr:FQ.allOk 1 Rd=true:=by decide +kernel
private abbrev Re:List FQ.C:=[⟨[Qjd,Vi,Qgx],[1,1,1]⟩,⟨[QbV,WEZ,Vor],[1,1,1]⟩,⟨[QbV,.le W19 Q5,.le WN (.mul 2 QSe)],[1,1,1]⟩,⟨[QbV,Vr8,Vop],[1,1,1]⟩,⟨[QbV,XdR,Wbh],[1,1,1]⟩]
private theorem UM:FQ.allOk 2 Re=true:=by decide +kernel
private abbrev Rj:List FQ.C:=[⟨[Qc3,QnH,.le Q0e (.mul 128 Qn),Qdc,Q2R],[2,1,1,3,2]⟩,⟨[Xo,Qb,Qr,QZw,Qa3],[3,2,1,1,2]⟩]
private theorem UU:FQ.allOk 4 Rj=true:=by decide +kernel
private abbrev Rk:List FQ.C:=[⟨[Qk,Xe,QLH,Wbr,Yz],[2,2,2,2,1]⟩,⟨[Xe,QLH,Wbr,Qax,Yz],[2,2,2,(-2),1]⟩,⟨[Xe,QLH,XfE,Qax,Yz],[2,2,2,(-2),1]⟩,⟨[Qc3,W0h,ZdH,ZdI,Q2R],[1,2,2,1,1]⟩,⟨[Qk,Xe,QLH,Qr,Yz],[2,2,2,2,1]⟩,⟨[Qc3,VrK,VrH,QCl,Zh,.le Qhe QhC],[5,1,(-4),3,3,6]⟩,⟨[Qj,Qp,Qk,WaQ,VaN,YE],[7,3,1,1,1,2]⟩]
private theorem UL:FQ.allOk 5 Rk=true:=by decide +kernel
private abbrev Rl:List FQ.C:=[⟨[Qk,Zei,ZeJ,Qgw,We,ZeG,.le (.mul 128 Wbz) WGG],[12,2,12,12,10,22,7]⟩,⟨[Xo,Qk,Xe,Qw,QlY,ZQx,Vox],[5,3,3,3,1,(-4),6]⟩,⟨[Xo,Qw,QPj,QlY,WP,Qgt,WFY],[7,6,8,2,3,3,12]⟩,⟨[Qj,QPj,QRv,Zvy,WEZ,.le QH W2k,Yy],[2,4,(-2),2,2,2,1]⟩,⟨[Xo,Qk,Xe,Wxl,Q5P,.le ZwE QW,.le Qid (.mul 2 QFe)],[2,5,5,1,4,5,4]⟩,⟨[Qj,QPj,QRv,Zvy,WEZ,.le QH (.k 174),Yy],[2,4,(-2),2,2,2,1]⟩,⟨[Qk,Xe,Qew,Wxl,Q5P,.le XHO QW,.le QJ (.k 89)],[5,3,2,1,4,5,4]⟩,⟨[Qc3,QPj,QRv,ZH,QnH,Yy,.le Qhe Wli],[5,6,(-3),(-3),1,1,5]⟩,⟨[Xo,Qa,Qdm,Qll,Qax,Vd],[2,1,1,1,(-3),1]⟩,⟨[Qew,Qdm,Qk9,Qax,Vd],[1,1,1,(-5),1]⟩]
private theorem UJ:FQ.allOk 6 Rl=true:=by decide +kernel
private abbrev Rm:List FQ.C:=[⟨[We,Qj,Qp,Qk,QcZ,.le Q3n (.mul 128 Qn),VaC,WPI],[2,7,3,1,1,1,3,2]⟩,⟨[Qk,Xe,Qmq,Qew,QkY,Qhj,Qk9,Xfg],[6,4,2,2,2,3,3,3]⟩,⟨[Qk,Xe,Qgw,QwJ,.le W2R QjD,WOt,WFY,Wke],[10,4,6,2,2,8,10,5]⟩,⟨[Qj,ZeI,Qmq,QT5,Zvy,Vt0,WEZ,Yy],[4,2,4,(-2),4,2,6,3]⟩,⟨[Qk,Xe,Qgw,QwJ,WOt,XGw,.le (.mul 2 WQi) QjD,Wke],[10,4,6,2,8,10,2,5]⟩,⟨[Qk,Xe,Qew,QkY,Qhj,W0x,VaN,Vun],[3,2,1,1,3,2,3,3]⟩,⟨[Xo,Xe,Qhj,Qdm,Qax,Vd,W0x,YF],[3,1,(-1),1,(-5),(-1),(-2),3]⟩,⟨[Qj,Qp,Qk,QcZ,Vpf,Qnk,Qlm,.le (.mul 128 Wbz) Q3n],[14,4,2,2,2,2,6,1]⟩,⟨[Qk,Qew,QkY,Qhj,We,Qk9],[3,3,1,2,1,2]⟩,⟨[Xo,Qk,Xe,Wkz,Zdl,W0x,VbA,YF],[5,3,3,3,1,(-4),3,6]⟩,⟨[Xo,Xe,Qhj,Qdm,W0x,Qax,Vd,YF],[3,1,(-1),1,(-2),(-5),(-1),3]⟩]
private theorem UH:FQ.allOk 7 Rm=true:=by decide +kernel
private abbrev Rn:List FQ.C:=[⟨[Qj,Qp,Qo,Qk,Qb8,Qf9,QiQ,Y1,Vas],[14,6,1,2,2,5,(-1),2,(-2)]⟩,⟨[Qj,Qp,Qo,Qk,Qb8,Qf9,QiQ,Y1,Zed],[14,6,1,2,2,5,(-1),2,2]⟩,⟨[Qa,QWQ,Qsj,WP,Qgt,Qll,ZQE,VbJ,Wbn],[8,6,3,4,1,3,6,9,6]⟩,⟨[Qk,QWQ,Qew,QA7,Qsj,Qk9,Wbn],[3,1,3,1,2,2,1]⟩,⟨[Qk,Xe,QWQ,Qew,QA7,Qsj,Vas,VaN,VoF],[3,2,3,1,1,6,8,6,3]⟩]
private theorem UR:FQ.allOk 8 Rn=true:=by decide +kernel
private abbrev Ro:List FQ.C:=[⟨[We,Qj,Qp,QM,Qk,QcZ,QLg,Qmo,WFs,.le WD Zx6],[5,7,3,3,1,1,6,(-3),1,5]⟩,⟨[Qj,QM,Qk,QcZ,QLg,Qnk,Qmo,WFs,Vuy,Vs8],[7,3,1,1,6,3,(-3),1,8,3]⟩,⟨[We,Qa,Qj,Qk,QcZ,QLg,Qmo,Wxq,Vph,WFs],[10,1,7,3,3,8,(-4),5,1,3]⟩,⟨[Qj,Qp,Qk,QcZ,QLg,Qnk,Qmo,WPu,.le QH Wk6,WFs],[14,4,2,2,4,2,(-2),2,2,1]⟩,⟨[Qj,Qp,Qk,QcZ,QLg,Qnk,Qmo,WPu,Y2,WFs],[14,4,2,2,4,2,(-2),2,2,1]⟩,⟨[Qj,Qk,QcZ,Qmo,YG,.le XKm WD,QnY,.le (.mul 128 QZ5) Q3n,QH0,XGC],[20,8,8,14,28,36,14,11,12,38]⟩,⟨[We,Qj,Qk,QcZ,Qmo,YG,Wfg,Wxq,Zh,XGC],[2,11,3,3,(-2),(-4),1,1,7,6]⟩,⟨[We,Qj,Qk,QcZ,Qmo,YG,Wxq,XM,.le QF (.k 513),.le Q3n (.mul 128 QgG)],[4,2,1,1,(-2),(-4),2,1,1,1]⟩]
private theorem UN:FQ.allOk 9 Ro=true:=by decide +kernel
private abbrev Rp:List FQ.C:=[⟨[Qj,Qp,Qk,QcZ,WkM,QcT,Qnk,QZb,WPu,Zet,WFs],[21,4,3,3,1,8,5,(-4),5,1,3]⟩,⟨[Qj,Qk,QcZ,WkM,Qnk,QZb,Qfb,.le XHO QF,Y2,.le (.mul 2 WQi) WD,Vua],[7,1,1,3,3,3,6,4,2,3,3]⟩,⟨[Qj,Qp,Qk,QcZ,ZvV,Qnk,QZb,WPu,QWh,Zvf,YE],[21,8,3,3,1,1,(-2),1,(-4),1,6]⟩]
private theorem US:FQ.allOk 10 Rp=true:=by decide +kernel
end ProximityPrize.SubmissionBinaryLower
namespace ProximityPrize.SubmissionBinaryLower.ube.ubf
set_option autoImplicit false
set_option maxHeartbeats 70000000
set_option maxRecDepth 7200
theorem uCrM:EvenRules53 128 ⟨17638632,2515766,-30528739,8939157,6325813,-2047446,-8699225,1186881,2111747,50,0,5000000000,14939,0,0,0,0⟩:=by
 constructor
 ·intro k r e w a H c b v i p T u h lev hb0 hz cost
  norm_num[ubJ] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have e8:=h.q.hc
  have e9:=h.bi
  have f0:=h.pay.pole.1
  have g0:=h.q.hv.2
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ez,ezr,erz,kz,kwz,az,ar⟩:=h.noG hz
  rcases cost with I|I|I
  ·rcases h.ucJ with ⟨K,O⟩|⟨K,O⟩|⟨K,O,W,a0⟩|⟨K,O,W,a0⟩|⟨K,O,W,a0⟩|⟨K,O,W,a0⟩|⟨K,O,W,a0⟩
   ·linarith only[e8,h.q.hv.1,g0,h.q.hr,e9,h.so,yn,ez,ezr,I,K]
   ·obtain D|D:=step53 k (-1)
    ·linarith only[e8,h.q.hv.1,g0,h.q.hr,h.so,f0,ut,yn,ez,I,D]
    ·rcases h.vCases with F|⟨F,S,t,a2,c1,c5⟩
     ·obtain J|J:=step53 r 0;linarith only[e8,h.q.hi,e9,f0,re,ut,yn,I,D,F,J];obtain M|M:=ubS (ubj a) (by decide) 0;linarith only[e8,h.q.hi,e9,f0,ut,ay,erz,I,O,F,J,M];linarith only[e8,e9,h.so,f0,ut,ay,ez,I,O,D,F,M]
     ·obtain ⟨ve,vr,vw,_⟩:=hz.hv F
      linarith only[e8,h.q.hi,e9,f0,yn,I,O,F,S,c5,ve,vr]
   ·linarith only[e8,g0,e9,h.so,f0,ut,yn,ay,ez,I,O,W]
   ·linarith only[e8,g0,e9,h.so,f0,ut,yn,ay,ez,I,O,W]
   ·linarith only[e8,g0,e9,h.so,f0,ut,yn,ay,ez,I,O,W]
   ·linarith only[e8,g0,e9,h.so,f0,ut,yn,ay,ez,I,O,W]
   ·linarith only[e8,g0,e9,h.so,f0,ut,yn,ay,ez,I,O,W]
  ·linarith only[e8,h.q.he.1,h.q.hv.1,g0,e9,un,ut,yn,ay,erz,az,I]
  ·linarith only[e8,h.q.hv.1,g0,e9,h.so,un,ut,yn,ez,kwz,I]
 ·intro k r e w a H G c b v i p T u h lev hb0 hg ie hw
  norm_num[ubJ] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have e8:=h.q.hc
  have e9:=h.bi
  have f0:=h.q.he.2
  have g0:=h.q.hv.2
  have g2:=h.q.hi
  have g3:=h.pay.pole.1
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain I|I:=step53 k 2;rcases h.vCases with K|⟨K,O,W,a0,d8,d5⟩;obtain D|D:=ubV hb0 (by decide) 0;obtain F|F:=step53 w 1;obtain J|J:=step53 k (-1);obtain M|M:=ubV hb0 (by decide) (-1);linarith only[e8,f0,g0,h.q.hK,e9,h.so,un,ut,yn,hg,K,M];exact jLb fun A=>FQ.f6 UJ 0 h.q.hv.1 h.q.hs re ie F J M;obtain M|M:=step53 b 0;linarith only[e8,g2,h.so,re,un,ut,yn,hg,hw,K,J,M];linarith only[e8,e9,re,un,ut,yn,hg,ie,K,F,J,M];obtain J|J:=h.byR74 0;exact jLb fun A=>FQ.f7 UH 0 f0 h.q.hv.1 g0 h.b0 h.so D F J;linarith only[e8,h.q.hv.1,g0,e9,h.so,un,ut,yn,hg,ie,D,J];exact jLb fun A=>FQ.f5 UL 0 h.q.hv.1 g0 hw I D;obtain D|D:=ubV hb0 (by decide) 0;obtain F|F:=step53 w (-1);obtain J|J:=step53 k 1;linarith only[e8,f0,g2,e9,g3,yn,hg,K,W,a0,d5,J];linarith only[e8,f0,g2,e9,g3,yn,hg,K,W,d5,F,J];obtain J|J:=h.byR74 0;exact jLb fun A=>FQ.f4 UU 0 f0 a0 D F J;linarith only[e8,g0,e9,h.so,g3,yn,hg,ie,I,K,d5,J];exact jLb fun A=>FQ.f5 UL 1 g0 hw I K D;obtain K|K:=h.byR74 0;obtain D|D:=ubV hb0 (by decide) 0;linarith only[e8,f0,g2,e9,un,ut,uv,yn,hg,I,K,D];linarith only[e8,f0,g0,e9,un,ut,uv,yn,hg,hw,K,D];obtain D|D:=step53 k 3;rcases h.vCases with F|⟨F,S,t,a2,c1,c5⟩;linarith only[e8,f0,g0,e9,h.so,un,ut,yn,hg,hw,I,F];obtain J|J:=ubV hb0 (by decide) 0;linarith only[e8,f0,g2,e9,g3,yn,hg,I,F,a2,c5,J];exact jLb fun A=>FQ.f5 UL 2 g0 hw D F J;obtain F|F:=h.byR74 1;obtain J|J:=ubV hb0 (by decide) 0;linarith only[e8,f0,g2,e9,un,ut,uv,yn,hg,D,F,J];linarith only[e8,f0,g0,e9,un,ut,uv,yn,hg,hw,F,J];obtain J|J:=step53 k 4;rcases h.vCases with M|⟨M,d1,d6,d4,e4,e1⟩;linarith only[e8,f0,g0,e9,h.so,un,ut,yn,hg,hw,D,M];linarith only[e8,g2,e9,g3,yn,hg,ie,F,J,M,d4,e1];obtain M|M:=h.byR74 2;linarith only[e8,f0,g0,e9,un,ut,uv,yn,hg,hw,J,M];linarith only[e8,g0,e9,h.so,un,ut,uv,yn,hg,ie,hw,M]
 ·intro k r e w a H G c b v i p T u h lev hb0 high
  norm_num[ubJ] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have e8:=h.q.hv.2
  have e9:=h.q.hv.1
  have f0:=h.so
  have g0:=h.pay.pole.1
  have g1:=h.bi
  have g2:=h.q.he.2
  have g3:=h.q.hc
  have g5:=h.b0
  have g6:=h.q.hi
  have g8:=h.q.he.1
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have hg:=high.hi
  have ie:=high.src
  have hw:r+1≤w:=high.hw
  obtain ⟨lm,la,lb⟩:=h.peak high.toHigh53
  rcases h.vCases with I|⟨I,a5,e2,d7,e3,c7⟩
  ·rcases h.ubv high.toHigh53 with ⟨K,O⟩|⟨K,O,W,a0⟩|⟨K,O,W,a0⟩|⟨K,O,W,a0,d8⟩|⟨K,O,W,a0,d8⟩
   ·linarith only[e8,g1,f0,av,yn,cm,hg,ie,lm,la,high.eq,I,K]
   ·obtain D|D:=ubV hb0 (by decide) 2;obtain F|F:=step53 r 102;obtain J|J:=h.byR74 50;exact jLb fun A=>FQ.f9 UN 0 g2 e9 e8 h.q.ha g5 f0 hg high.eq D J;exact jLb fun A=>FQ.f9 UN 1 e9 h.q.ha g5 f0 hg ie high.eq D F J;rcases h.bucket hg with J|⟨J,o⟩|⟨J,o⟩|⟨J,o⟩;rcases h.ueM high.toHigh53 with ⟨M,d1⟩|M|⟨M,d1,d6,d4⟩|⟨M,d1,d6,d4⟩;exact jLb fun A=>FQ.f1 Rr 0 K M;obtain N|N:=ubV hb0 (by decide) 1;linarith only[g3,e9,e8,f0,g0,ut,yn,hg,ie,la,hw,high.eq,N];linarith only[g3,g2,g1,f0,g0,ut,yn,high.eq,I,F,J,M,N];obtain N|N:=ubS (ubj a) (by decide) 0;exact jLb fun A=>FQ.f2 UM 0 ay d1 N;obtain Q|Q:=step53 k 76;linarith only[g3,g2,e9,e8,g1,f0,g0,ut,hg,high.eq,d1,N,Q];linarith only[g3,g2,g1,f0,g0,ut,ay,high.eq,I,D,J,N,Q];linarith only[g3,g2,g6,e9,g5,f0,g0,ut,ay,hg,high.eq,D,d6];linarith only[e9,e8,f0,g0,ut,yn,ie,la,hw,high.eq,D,J,o];exact jLb fun A=>FQ.f8 UR 0 e9 e8 h.q.ha g5 f0 hw high.eq D J;exact jLb fun A=>FQ.f8 UR 1 e9 e8 h.q.ha g5 f0 hw high.eq D J;rcases h.bucket hg with F|⟨F,S⟩|⟨F,S⟩|⟨F,S⟩;linarith only[g3,g2,e8,g1,g0,ut,yn,high.eq,high.w2,I,O,D,F];linarith only[e8,g1,f0,g0,ut,yn,la,high.eq,I,O,W,F,S];obtain J|J:=h.byR74 127;exact jLb fun A=>FQ.f6 UJ 1 g2 e9 e8 h.q.ha lm F J;obtain M|M:=ubS (ubj a) (by decide) 0;obtain N|N:=step53 r 256;linarith only[e9,g1,g0,ut,yn,ie,lm,la,high.w2,F,S,J,N];obtain Q|Q:=ubV hb0 (by decide) 7;linarith only[e9,e8,g1,f0,g0,ut,yn,ie,la,high.eq,F,S,Q];linarith only[g2,g6,g1,g0,ut,ay,high.eq,I,F,S,M,N,Q];obtain N|N:=step53 k 255;linarith only[g2,e9,e8,g1,f0,g0,ut,ya,high.eq,F,S,M,N];linarith only[e8,g1,g0,ut,high.eq,I,O,W,F,S,J,M,N];linarith only[g2,e8,g1,f0,g0,ut,yn,cm,la,high.eq,I,O,S]
   ·obtain D|D:=step53 b 0;obtain F|F:=step53 r 85;exact jLb fun A=>FQ.f6 UJ 2 g2 h.q.ha hg lm I O F;rcases h.bucket hg with J|⟨J,o⟩|⟨J,o⟩|⟨J,o⟩;obtain M|M:=h.byR74 42;exact jLb fun A=>FQ.f2 UM 1 g2 F M;obtain N|N:=step53 a 2;obtain Q|Q:=ubS (ubj a) (by decide) 0;exact jLb fun A=>FQ.f8 UR 2 g6 ay high.eq I O W J M Q;obtain U|U:=ubV hb0 (by decide) 2;exact jLb fun A=>FQ.f9 UN 2 g2 g6 e9 g5 f0 hg high.eq W N U;linarith only[g3,g6,g0,ut,high.eq,I,O,D,J,M,N,Q,U];obtain Q|Q:=ubV hb0 (by decide) 2;linarith only[g3,g2,g6,e9,g5,f0,g0,ut,ay,hg,high.eq,W,Q];linarith only[g3,g6,g0,ut,ay,lm,high.eq,I,O,D,J,N,Q];linarith only[g2,f0,g0,ut,yn,lm,la,high.eq,I,O,D,J,o];obtain M|M:=step53 a 0;linarith only[g2,g0,ut,yn,lm,la,high.eq,I,O,D,J,o,M];linarith only[g2,f0,g0,ut,yn,lm,high.eq,I,O,D,J,o,M];linarith only[g2,f0,g0,ut,yn,cm,lm,la,high.eq,I,O,D,o];exact jLb fun A=>FQ.f4 UU 1 g2 g1 I O D
   ·obtain D|D:=h.byR74 42;exact jLb fun A=>FQ.f7 UH 1 e9 e8 hg ie lm high.eq O D;rcases h.bucket hg with F|⟨F,S⟩|⟨F,S⟩|⟨F,S⟩;obtain J|J:=ubS (ubj a) (by decide) 1;obtain M|M:=step53 k 85;obtain N|N:=ubV hb0 (by decide) 2;exact jLb fun A=>FQ.f10 US 0 e9 e8 g5 f0 ay hg ie high.eq O J N;exact jLb fun A=>FQ.f7 UH 2 e9 e8 ie high.w5 D F M N;obtain N|N:=ubV hb0 (by decide) 2;exact jLb fun A=>FQ.f7 UH 3 g8 ay hg high.eq O J M N;linarith only[g3,g1,g0,ut,ay,ie,lm,high.eq,I,D,F,J,N];obtain M|M:=step53 k 85;obtain N|N:=ubV hb0 (by decide) 2;exact jLb fun A=>FQ.f9 UN 3 e9 e8 g5 f0 hg ie high.eq O M N;exact jLb fun A=>FQ.f7 UH 2 e9 e8 ie high.w5 D F M N;obtain N|N:=step53 w 173;obtain Q|Q:=ubV hb0 (by decide) 2;exact jLb fun A=>FQ.f6 UJ 3 g8 hg high.eq O M N Q;linarith only[g3,e8,g1,g0,ut,ya,ie,high.eq,high.w5,I,F,J,Q];obtain Q|Q:=h.byR74 43;exact jLb fun A=>FQ.f6 UJ 4 g2 e9 e8 high.w5 F N Q;obtain U|U:=step53 w 174;obtain B|B:=ubV hb0 (by decide) 2;exact jLb fun A=>FQ.f6 UJ 5 g8 hg high.eq O M U B;linarith only[g3,g1,g0,ut,ay,ie,high.eq,high.w5,I,F,Q,U,B];obtain B|B:=step53 k 86;obtain j|j:=step53 r 89;exact jLb fun A=>FQ.f6 UJ 6 e9 e8 ie high.w5 F U j;obtain V|V:=h.byR74 44;exact jLb fun A=>FQ.f2 UM 2 g2 j V;obtain s|s:=ubS (ubj a) (by decide) 4;exact jLb fun A=>FQ.f10 US 1 e9 g5 f0 ay ie high.eq F U B V s;obtain a1|a1:=ubV hb0 (by decide) 2;exact jLb fun A=>FQ.f9 UN 4 e9 e8 g5 f0 hg ie high.eq O B a1;exact jLb fun A=>FQ.f7 UH 4 e9 e8 ie high.w5 F B V a1;obtain j|j:=step53 r 89;exact jLb fun A=>FQ.f6 UJ 6 e9 e8 ie high.w5 F U j;obtain V|V:=h.byR74 44;exact jLb fun A=>FQ.f2 UM 2 g2 j V;obtain s|s:=ubV hb0 (by decide) 2;linarith only[g3,e9,e8,g5,f0,g0,ut,ay,hg,ie,high.eq,O,s];linarith only[g3,e8,g1,g0,ut,ay,ie,high.eq,high.w5,I,F,V,s];linarith only[e9,e8,g1,f0,g0,ut,ay,ie,lm,high.eq,O,F,S];obtain J|J:=ubS (ubj a) (by decide) 0;exact jLb fun A=>FQ.f8 UR 3 e9 ay ie lm high.eq O J;obtain M|M:=step53 k 255;exact jLb fun A=>FQ.f10 US 2 e9 e8 g5 f0 ya ie high.eq O F J M;obtain N|N:=step53 w 513;linarith only[g1,f0,g0,ut,ya,ie,high.eq,I,O,F,S,J,N];obtain Q|Q:=step53 r 257;exact jLb fun A=>FQ.f7 UH 5 e9 e8 ie lm high.eq F N Q;obtain U|U:=h.byR74 128;exact jLb fun A=>FQ.f2 UM 3 g2 Q U;linarith only[e8,g1,f0,g0,ut,ay,ie,high.eq,high.w5,I,F,S,U];linarith only[e9,e8,g1,f0,g0,ut,ay,cm,ie,lm,high.eq,O,S]
   ·obtain D|D:=h.byR74 42;exact jLb fun A=>FQ.f7 UH 1 e9 e8 hg ie lm high.eq O D;rcases h.bucket hg with F|⟨F,S⟩|⟨F,S⟩|⟨F,S⟩;obtain J|J:=ubS (ubj a) (by decide) 1;obtain M|M:=step53 k 85;obtain N|N:=ubV hb0 (by decide) 2;exact jLb fun A=>FQ.f10 US 0 e9 e8 g5 f0 ay hg ie high.eq O J N;exact jLb fun A=>FQ.f7 UH 2 e9 e8 ie high.w5 D F M N;obtain N|N:=ubV hb0 (by decide) 2;exact jLb fun A=>FQ.f7 UH 3 g8 ay hg high.eq O J M N;linarith only[g3,g1,g0,ut,ay,ie,lm,high.eq,I,D,F,J,N];obtain M|M:=step53 k 85;obtain N|N:=ubV hb0 (by decide) 2;exact jLb fun A=>FQ.f9 UN 3 e9 e8 g5 f0 hg ie high.eq O M N;exact jLb fun A=>FQ.f7 UH 2 e9 e8 ie high.w5 D F M N;obtain N|N:=step53 w 173;obtain Q|Q:=ubV hb0 (by decide) 2;exact jLb fun A=>FQ.f6 UJ 3 g8 hg high.eq O M N Q;linarith only[g3,e8,g1,g0,ut,ya,ie,high.eq,high.w5,I,F,J,Q];obtain Q|Q:=h.byR74 43;exact jLb fun A=>FQ.f6 UJ 4 g2 e9 e8 high.w5 F N Q;obtain U|U:=step53 w 174;obtain B|B:=ubV hb0 (by decide) 2;exact jLb fun A=>FQ.f6 UJ 5 g8 hg high.eq O M U B;linarith only[g3,g1,g0,ut,ay,ie,high.eq,high.w5,I,F,Q,U,B];obtain B|B:=step53 k 86;obtain j|j:=step53 r 89;exact jLb fun A=>FQ.f6 UJ 6 e9 e8 ie high.w5 F U j;obtain V|V:=h.byR74 44;exact jLb fun A=>FQ.f2 UM 2 g2 j V;obtain s|s:=ubS (ubj a) (by decide) 4;exact jLb fun A=>FQ.f10 US 1 e9 g5 f0 ay ie high.eq F U B V s;obtain a1|a1:=ubV hb0 (by decide) 2;exact jLb fun A=>FQ.f9 UN 4 e9 e8 g5 f0 hg ie high.eq O B a1;exact jLb fun A=>FQ.f7 UH 4 e9 e8 ie high.w5 F B V a1;obtain j|j:=step53 r 89;exact jLb fun A=>FQ.f6 UJ 6 e9 e8 ie high.w5 F U j;obtain V|V:=h.byR74 44;exact jLb fun A=>FQ.f2 UM 2 g2 j V;obtain s|s:=ubV hb0 (by decide) 2;linarith only[g3,e9,e8,g5,f0,g0,ut,ay,hg,ie,high.eq,O,s];linarith only[g3,e8,g1,g0,ut,ay,ie,high.eq,high.w5,I,F,V,s];linarith only[e9,e8,g1,f0,g0,ut,ay,ie,lm,high.eq,O,F,S];obtain J|J:=ubS (ubj a) (by decide) 0;exact jLb fun A=>FQ.f8 UR 3 e9 ay ie lm high.eq O J;obtain M|M:=step53 k 255;exact jLb fun A=>FQ.f10 US 2 e9 e8 g5 f0 ya ie high.eq O F J M;obtain N|N:=step53 w 513;linarith only[g1,f0,g0,ut,ya,ie,high.eq,I,O,F,S,J,N];obtain Q|Q:=step53 r 257;exact jLb fun A=>FQ.f7 UH 5 e9 e8 ie lm high.eq F N Q;obtain U|U:=h.byR74 128;exact jLb fun A=>FQ.f2 UM 3 g2 Q U;linarith only[e8,g1,f0,g0,ut,ay,ie,high.eq,high.w5,I,F,S,U];linarith only[e9,e8,g1,f0,g0,ut,ay,cm,ie,lm,high.eq,O,S]
  ·obtain K|K:=ubV hb0 (by decide) 2;obtain D|D:=h.byR74 51;exact jLb fun A=>FQ.f6 UJ 7 g2 hg high.eq a5 d7 K D;linarith only[e8,g1,f0,g0,yn,cm,ie,high.eq,I,a5,c7,K,D];rcases h.bucket hg with D|⟨D,l⟩|⟨D,l⟩|⟨D,l⟩;linarith only[g3,g2,e8,g1,g0,yn,high.eq,high.w2,I,a5,c7,K,D];linarith only[g2,e8,g1,f0,g0,yn,high.eq,high.w2,I,a5,c7,D,l];obtain F|F:=h.byR74 128;exact jLb fun A=>FQ.f7 UH 6 g2 e8 high.eq high.w2 I a5 D F;linarith only[g6,g1,f0,g0,yn,ie,high.eq,I,a5,c7,D,l,F];linarith only[g2,e8,g1,f0,g0,yn,cm,high.eq,high.w2,I,a5,c7,l]
theorem uCrN:EvenRules53 128 ⟨420393783,429013406,-499999900,210455547,159160025,-291614635,-209937986,5889071,49984950,50,0,5000000000,184083,0,0,0,0⟩:=by
 constructor
 ·intro k r e w a H c b v i p T u h lev hb0 hz cost
  norm_num[ubJ] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have e8:=h.q.hc
  have e9:=h.b0
  have f0:=h.q.hi
  have g0:=h.so
  have g1:=h.pay.pole.1
  have g2:=h.q.he.2
  have g3:=h.q.hv.1
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ez,ezr,erz,kz,kwz,az,ar⟩:=h.noG hz
  rcases cost with I|I|I;rcases h.ucJ with ⟨K,O⟩|⟨K,O⟩|⟨K,O,W,a0⟩|⟨K,O,W,a0⟩|⟨K,O,W,a0⟩|⟨K,O,W,a0⟩|⟨K,O,W,a0⟩;linarith only[e8,f0,g3,e9,g0,un,yn,ay,erz,az,I,K];obtain D|D:=step53 w 0;linarith only[e8,f0,g3,e9,g1,un,yn,ezr,kwz,I,D];obtain F|F:=h.byR74 0;linarith only[e8,g3,e9,g1,un,ay,ez,erz,kz,O,D,F];linarith only[e8,g2,f0,g3,e9,g0,g1,un,ay,erz,O,F];obtain D|D:=h.byR74 0;exact jLb fun A=>FQ.f5 UL 3 g2 I O W D;obtain F|F:=ubS (ubj a) (by decide) 1;linarith only[e8,f0,e9,g0,g1,un,ay,ez,az,I,D,F];linarith only[e8,g2,f0,g3,e9,g0,g1,un,I,D,F];obtain D|D:=h.byR74 0;exact jLb fun A=>FQ.f5 UL 3 g2 I O W D;obtain F|F:=ubS (ubj a) (by decide) 1;linarith only[e8,f0,e9,g0,g1,un,ay,ez,az,I,D,F];linarith only[e8,g2,f0,g3,e9,g0,g1,un,I,D,F];obtain D|D:=h.byR74 0;exact jLb fun A=>FQ.f5 UL 3 g2 I O W D;obtain F|F:=ubS (ubj a) (by decide) 1;linarith only[e8,f0,e9,g0,g1,un,ay,ez,az,I,D,F];linarith only[e8,g2,f0,g3,e9,g0,g1,un,I,D,F];obtain D|D:=h.byR74 0;exact jLb fun A=>FQ.f5 UL 3 g2 I O W D;obtain F|F:=ubS (ubj a) (by decide) 1;linarith only[e8,f0,e9,g0,g1,un,ay,ez,az,I,D,F];linarith only[e8,g2,f0,g3,e9,g0,g1,un,I,D,F];obtain D|D:=h.byR74 0;exact jLb fun A=>FQ.f5 UL 3 g2 I O W D;obtain F|F:=ubS (ubj a) (by decide) 1;linarith only[e8,f0,e9,g0,g1,un,ay,ez,az,I,D,F];linarith only[e8,g2,f0,g3,e9,g0,g1,un,I,D,F];linarith only[e8,h.q.he.1,f0,g3,e9,g0,un,ut,ay,erz,az,I];linarith only[e8,g2,g3,e9,g0,un,ut,yn,ez,kwz,I]
 ·intro k r e w a H G c b v i p T u h lev hb0 hg ie hw
  norm_num[ubJ] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have e8:=h.q.he.2
  have e9:=h.b0
  have f0:=h.q.hc
  have g0:=h.q.hi
  have g1:=h.so
  have g2:=h.pay.pole.1
  have g3:=h.q.hv.2
  have g5:=h.q.hv.1
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain I|I:=step53 k 2;rcases h.vCases with K|⟨K,O,W,a0,d8,d5⟩;obtain D|D:=step53 k 0;obtain F|F:=step53 i 0;obtain J|J:=ubV hb0 (by decide) (-1);linarith only[f0,e8,g0,h.q.hK,e9,g1,g2,un,yn,hg,K,J];linarith only[f0,g5,e9,g1,g2,un,ue,yn,hg,D,F,J];obtain J|J:=step53 k (-1);obtain M|M:=ubV hb0 (by decide) (-1);linarith only[f0,e8,h.q.hK,e9,g1,g2,un,yn,hg,K,F,M];exact jLb fun A=>FQ.f7 UH 7 g5 g3 e9 g1 re ie J M;obtain M|M:=h.byR74 0;obtain N|N:=ubV hb0 (by decide) 0;linarith only[f0,e8,e9,un,ut,yn,hg,K,F,J,M,N];exact jLb fun A=>FQ.f5 UL 4 g5 g3 hw D N;linarith only[f0,e8,g5,g3,e9,g1,un,ut,yn,hg,D,M];obtain F|F:=h.byR74 0;obtain J|J:=ubV hb0 (by decide) 0;linarith only[f0,e8,g0,e9,un,ut,yn,hg,K,D,F,J];exact jLb fun A=>FQ.f5 UL 0 g5 g3 hw I J;obtain J|J:=step53 k 1;obtain M|M:=step53 w 3;obtain N|N:=step53 i 0;linarith only[f0,e8,g5,e9,g1,un,ut,yn,hg,F,J,N];linarith only[f0,e8,e9,un,ut,yn,hg,K,D,F,M,N];obtain N|N:=step53 r 3;linarith only[f0,e8,e9,un,ut,yn,hg,hw,K,D,M,N];obtain Q|Q:=h.byR74 1;exact jLb fun A=>FQ.f2 UM 4 e8 N Q;linarith only[f0,e8,g5,g3,e9,g1,un,ut,yn,hg,J,Q];obtain M|M:=h.byR74 1;linarith only[f0,e8,g0,e9,un,ut,yn,hg,hw,K,J,M];linarith only[f0,e8,e9,g1,un,ut,yn,hg,hw,I,K,M];obtain D|D:=ubV hb0 (by decide) 0;obtain F|F:=step53 w (-1);obtain J|J:=step53 k 1;linarith only[f0,e8,g0,e9,g2,un,yn,hg,K,W,a0,J];linarith only[f0,e8,g0,e9,g2,un,yn,hg,K,W,F,J];obtain J|J:=h.byR74 0;exact jLb fun A=>FQ.f4 UU 0 e8 a0 D F J;linarith only[f0,e8,g3,e9,g1,g2,un,yn,hg,I,K,J];exact jLb fun A=>FQ.f5 UL 1 g3 hw I K D;obtain K|K:=h.byR74 0;obtain D|D:=ubV hb0 (by decide) 0;linarith only[f0,e8,g0,e9,un,ut,uv,yn,hg,I,K,D];linarith only[f0,e8,g0,e9,un,ut,uv,yn,hg,hw,K,D];obtain D|D:=step53 k 3;rcases h.vCases with F|⟨F,S,t,a2,c1,c5⟩;linarith only[f0,e8,g0,e9,g1,un,ut,yn,hg,hw,I,F];obtain J|J:=ubV hb0 (by decide) 0;linarith only[f0,e8,g0,e9,g2,un,yn,hg,I,F,a2,J];exact jLb fun A=>FQ.f5 UL 2 g3 hw D F J;obtain F|F:=h.byR74 1;obtain J|J:=ubV hb0 (by decide) 0;linarith only[f0,e8,g0,e9,un,ut,uv,yn,hg,D,F,J];linarith only[f0,e8,g0,e9,un,ut,uv,yn,hg,hw,F,J];obtain J|J:=step53 k 4;rcases h.vCases with M|⟨M,d1,d6,d4,e4,e1⟩;linarith only[f0,e8,g0,e9,g1,un,ut,yn,hg,hw,D,M];linarith only[f0,e8,g0,e9,g2,un,yn,hg,F,J,M,d4];obtain M|M:=h.byR74 2;linarith only[f0,e8,g0,e9,un,ut,uv,yn,hg,hw,J,M];linarith only[f0,e8,g0,e9,g1,un,ut,uv,yn,hg,hw,M]
 ·intro k r e w a H G c b v i p T u h lev hb0 high
  norm_num[ubJ] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have e8:=h.b0
  have e9:=h.q.he.2
  have f0:=h.q.hv.1
  have g0:=h.so
  have g1:=h.pay.pole.1
  have g2:=h.q.hi
  have g3:=h.q.hv.2
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have hg:=high.hi
  have ie:=high.src
  have hw:r+1≤w:=high.hw
  obtain ⟨lm,la,lb⟩:=h.peak high.toHigh53
  obtain I|I:=ubV hb0 (by decide) 2;obtain K|K:=h.byR74 50;exact jLb fun A=>FQ.f9 UN 0 e9 f0 g3 h.q.ha e8 g0 hg high.eq I K;linarith only[e9,g2,f0,e8,g0,un,ut,yn,cm,hg,I,K];rcases h.bucket hg with K|⟨K,O⟩|⟨K,O⟩|⟨K,O⟩;rcases h.ubv high.toHigh53 with ⟨D,l⟩|⟨D,l,c4,d2⟩|⟨D,l,c4,d2⟩|⟨D,l,c4,d2,d9⟩|⟨D,l,c4,d2,d9⟩;linarith only[h.q.hc,e9,g2,e8,un,uv,ay,high.eq,high.w2,high.w5,I,K,D];linarith only[h.q.hc,g2,e8,g1,un,yn,lm,high.eq,high.w2,I,K,l,c4];rcases h.vCases with F|⟨F,S,t,a2,c1,c5⟩;linarith only[h.q.hc,e9,g2,e8,g1,un,ay,lm,high.eq,high.w5,I,K,F];exact jLb fun A=>FQ.f6 UJ 8 e9 g2 high.w2 c4 F S;rcases h.vCases with F|⟨F,S,t,a2,c1,c5⟩;linarith only[h.q.hc,e9,e8,g1,un,ay,lm,high.eq,high.w5,I,K,c4,F];exact jLb fun A=>FQ.f6 UJ 9 ie high.w2 l F S;rcases h.vCases with F|⟨F,S,t,a2,c1,c5⟩;linarith only[h.q.hc,e9,e8,g1,un,ay,lm,high.eq,high.w5,I,K,c4,F];exact jLb fun A=>FQ.f6 UJ 9 ie high.w2 l F S;linarith only[e9,f0,h.q.ha,e8,g0,un,ut,yn,lm,high.eq,high.w2,K,O];obtain D|D:=h.byR74 127;exact jLb fun A=>FQ.f6 UJ 1 e9 f0 g3 h.q.ha lm K D;rcases h.vCases with F|⟨F,S,t,a2,c1,c5⟩;rcases h.ueM high.toHigh53 with ⟨J,o⟩|J|⟨J,o,c2,d3⟩|⟨J,o,c2,d3⟩;linarith only[e9,g2,e8,g0,un,ay,lm,high.eq,K,O,D,F,J];obtain M|M:=ubV hb0 (by decide) 7;linarith only[e9,f0,g3,h.q.ha,e8,g0,un,ut,yn,high.eq,K,O,M];rcases h.ubv high.toHigh53 with ⟨N,a3⟩|⟨N,a3,c6,c8⟩|⟨N,a3,c6,c8⟩|⟨N,a3,c6,c8,e0⟩|⟨N,a3,c6,c8,e0⟩;linarith only[g2,e8,g0,un,yn,high.eq,K,O,D,F,J,M,N];obtain Q|Q:=step53 r 256;linarith only[g2,f0,e8,g1,un,yn,high.w2,K,O,D,M,Q];linarith only[e9,g2,e8,g1,un,yn,high.eq,K,O,F,J,M,Q];obtain Q|Q:=step53 k 256;exact jLb fun A=>FQ.f9 UN 5 f0 e8 g0 high.eq K D J M a3 Q;linarith only[g2,e8,g1,un,yn,high.eq,K,O,D,F,J,a3,Q];exact jLb fun A=>FQ.f7 UH 8 f0 ie lm high.eq J a3;exact jLb fun A=>FQ.f7 UH 8 f0 ie lm high.eq J a3;obtain M|M:=ubS (ubj a) (by decide) 0;exact jLb fun A=>FQ.f2 UM 0 ay o M;obtain N|N:=ubV hb0 (by decide) 7;linarith only[e9,f0,g3,e8,g0,g1,un,high.eq,K,O,o,M,N];linarith only[e8,g0,g1,un,ie,high.eq,K,O,F,o,c2,M,N];obtain M|M:=ubS (ubj a) (by decide) 0;exact jLb fun A=>FQ.f2 UM 0 ay o M;obtain N|N:=step53 i 0;obtain Q|Q:=step53 k 256;exact jLb fun A=>FQ.f9 UN 6 e9 f0 e8 g0 high.eq K o c2 N Q;obtain U|U:=h.byR74 128;exact jLb fun A=>FQ.f5 UL 5 e9 lm K o N U;obtain B|B:=step53 w 514;linarith only[e9,g2,e8,g1,un,ay,high.eq,K,O,F,Q,U,B];linarith only[e9,e8,g0,g1,un,ay,high.eq,high.w5,K,O,F,N,B];obtain Q|Q:=step53 w 513;obtain U|U:=ubV hb0 (by decide) 7;exact jLb fun A=>FQ.f9 UN 7 e9 f0 e8 g0 high.eq K c2 N Q U;linarith only[e8,g1,un,ie,K,O,D,F,M,N,Q,U];obtain U|U:=step53 k 255;exact jLb fun A=>FQ.f5 UL 6 f0 g3 e8 g0 Q U;obtain B|B:=ubS (ubj a) (by decide) 1;exact jLb fun A=>FQ.f8 UR 4 f0 g3 ay ie lm high.eq K Q B;obtain j|j:=h.byR74 128;exact jLb fun A=>FQ.f7 UH 9 e9 f0 g3 ya lm K B j;obtain V|V:=step53 w 515;linarith only[e9,e8,g1,un,ay,high.eq,K,O,F,N,U,j,V];linarith only[e9,f0,g3,e8,g0,g1,un,ay,high.eq,high.w5,K,O,V];obtain J|J:=h.byR74 128;exact jLb fun A=>FQ.f7 UH 10 e9 g3 high.eq high.w2 K F S J;linarith only[e9,g2,e8,g0,g1,un,yn,high.eq,K,O,F,S,J];linarith only[e9,f0,e8,g0,un,ut,yn,cm,lm,la,high.eq,high.w2,O]
end ProximityPrize.SubmissionBinaryLower.ube.ubf
end ProofsBranchE128Cert0x66

section ProofsBranchE256Cert0x66
namespace ProximityPrize.SubmissionBinaryLower
private def YX:FQ.R:=.le (.sub (.sub Qe6 XL) Q3) Wli
private def YZ:FQ.R:=.le Wrn QQ
private def YC:FQ.R:=.le Q0e (.mulr Q3 2)
private def YI:FQ.R:=.le QF Wyd
private def Yf:FQ.R:=.le (.sub Zwz QF) Qn
private def YJ:FQ.R:=.le (.sub (.sub Qhn Vc) QW) WGH
private def YK:FQ.R:=.le WGB Q9
private def YM:FQ.R:=.le QF WQX
private def YN:FQ.R:=.le ZUC Q9
private def YP:FQ.R:=.le QF (.mul 16 QBt)
private def YQ:FQ.R:=.le ZUD Q9
private def Yu:FQ.R:=.le XMu WGH
private def Yv:FQ.R:=.le Qqr (.add (.add (.sub (.add QfM Qcm) XK) QlN) Zn)
private def YS:FQ.R:=.le XMv QsX
private def YT:FQ.R:=.le (.sub (.sub Qhn Vc) QW) QsX
private def YU:FQ.R:=.le W2I Q9
private def YA:FQ.R:=.ge (.mul 2 (.sub Qg4 Vc)) (.add XK1 QH)
private def YB:FQ.R:=.le WRf Zw8
private def YW:FQ.R:=.le WRe W2f
private def Yq:FQ.R:=.ge Zya (.add XiD Q3)
private def Yr:FQ.R:=.eq Q8 Qnw
private def Ys:FQ.R:=.le (.mulr QQ 8) Q3n
private abbrev UW:List FQ.C:=[⟨[Zh,Vi],[1,1]⟩]
private theorem Rb:FQ.allOk 1 UW=true:=by decide +kernel
private abbrev UX:List FQ.C:=[⟨[Qjd,Vi,Qgx],[1,1,1]⟩]
private theorem Rc:FQ.allOk 2 UX=true:=by decide +kernel
private abbrev U3:List FQ.C:=[⟨[QbV,QmO,ZRb,Vof],[2,1,3,2]⟩,⟨[Qc3,WP,QBe,XM],[3,1,1,2]⟩]
private theorem UV:FQ.allOk 3 U3=true:=by decide +kernel
private abbrev U4:List FQ.C:=[⟨[W0h,We0,.le QI Zn,.le QD3 WlB],[1,1,1,1]⟩,⟨[Qk,WqA,Yu,.le Zf7 QJ,.le (.mul 2 (.add QNB Q1)) WyF],[2,1,1,1,3]⟩,⟨[Qk,WqA,Yu,.le W2I QJ,.le (.mul 2 (.add (.neg (.k 56)) Q1)) WyF],[2,1,1,1,3]⟩,⟨[Qk,WqA,Yu,.le WGC QJ,.le (.mul 2 (.add (.neg QSf) Q1)) WyF],[2,1,1,1,3]⟩,⟨[Qk,WqA,Yu,.le Wrn QJ,.le (.mul 2 (.add (.neg (.k 48)) Q1)) WyF],[2,1,1,1,3]⟩,⟨[WqA,Qa3,.le XMu QsX,.le WGB QJ,.le (.mul 2 (.add (.neg (.k 51)) Q1)) WyF],[1,2,1,1,3]⟩,⟨[Xo,Qb,Qr,QZw,Qa3],[3,2,1,1,2]⟩]
private theorem UK:FQ.allOk 4 U4=true:=by decide +kernel
private abbrev U5:List FQ.C:=[⟨[Qc3,W0h,ZdH,ZdI,.le WlB Qi4],[1,1,2,1,1]⟩,⟨[Qj,Qk,WaQ,Qdx,Zh,Qb2],[4,1,1,1,3,2]⟩,⟨[Qc3,VrK,QCl,.le (.sub XMd QJ) QsX,Zh],[1,1,3,2,3]⟩]
private theorem UP:FQ.allOk 5 U5=true:=by decide +kernel
private abbrev U6:List FQ.C:=[⟨[Qc3,YC,.le Zys W2f,.le WRf WqO,VuJ],[8,1,2,2,2]⟩,⟨[WqF,QK4,Qa3,YS,.le WGC QW,.le WbB (.mul 4 QSf)],[2,(-3),4,2,2,3]⟩,⟨[WqF,QK4,Qa3,YS,.le ZxT QW,.le WbB (.mul 4 (.k 61))],[2,(-3),4,2,2,3]⟩,⟨[WkI,QK4,Wkq,Wxv,Qa3,.le QAh XMv],[2,1,1,2,2,1]⟩,⟨[Qk,WkI,QK4,Wkq,Wxv,.le WQ1 XMv],[2,2,1,1,2,1]⟩,⟨[Qc3,YC,YW,.le (.mul 4 Ze5) WqO,VcT],[8,1,2,2,2]⟩]
private theorem UO:FQ.allOk 6 U6=true:=by decide +kernel
private abbrev U7:List FQ.C:=[⟨[WkI,WPY,.eq QJ (.sub XIr Q5),Wkq,Wxv,Qa3,.le Wle Q3,.le WbB (.mul 4 Wk4)],[4,2,(-1),2,4,8,2,3]⟩,⟨[Qk,Xe,Qew,QkY,Qhj,Qk9,.le QW (.k 364),.le (.mul 4 WqS) Zw8],[9,5,4,3,6,5,1,2]⟩,⟨[Qc3,WPY,QT5,ZH,QnH,YC,YW,.le WqO (.mul 4 (.k 40))],[2,2,(-1),(-6),2,1,3,2]⟩,⟨[Qk,Qew,QkY,Qhj,We,Qk9],[3,3,1,2,1,2]⟩]
private theorem UQ:FQ.allOk 7 U7=true:=by decide +kernel
private abbrev U8:List FQ.C:=[⟨[Wz,Qk,QsO,QPK,Qew,QA7,Qk9,.le QW (.k 342)],[1,3,4,4,3,1,3,3]⟩,⟨[Qk,Qew,QA7,Qsj,QWg,.le (.sub XMe QH) WGH,Qb2,.le (.add (.k 342) Q1) QW,YI],[3,3,1,3,4,1,3,3,4]⟩,⟨[Qk,Qew,QA7,Qsj,QWg,Qk9,Qb2,.le Xj3 (.mul 2 (.neg (.k 48))),.le QF W2M],[6,6,2,3,1,3,4,3,1]⟩,⟨[Qk,Qew,QA7,Qsj,QWg,Qk9,Qb2,.le Xj3 (.mul 2 (.neg QSf)),YM],[6,6,2,3,1,3,4,3,1]⟩,⟨[Qk,Qew,QA7,Qsj,QWg,Qk9,Qb2,.le Xj3 (.mul 2 (.neg (.k 56))),.le QF ZxU],[6,6,2,3,1,3,4,3,1]⟩,⟨[Qk,Qew,QA7,Qsj,QWg,Qk9,Qb2,.le Xj3 (.mul 2 QNB),YP],[6,6,2,3,1,3,4,3,1]⟩,⟨[Qk,Xe,Qew,QA7,Qsj,QWg,Qk9,.le Xj3 (.mul 2 (.neg (.k 51))),.le QF W2N],[6,4,2,2,3,1,3,3,1]⟩,⟨[Qk,Xe,Qew,QA7,Qsj,QWg,Qk9,.le (.mul 4 WGf) Zw8,YM],[12,8,4,4,9,2,6,3,2]⟩,⟨[Qk,Xe,Qew,QA7,Qsj,QWg,Qk9,.le (.mul 4 XHW) Zw8,.le QF ZUF],[12,8,4,4,9,2,6,3,2]⟩,⟨[Qk,QPK,Qew,QA7,Qk9,Qe0,.le Zf7 QF,.le QW (.k 513)],[3,4,3,1,3,1,4,3]⟩,⟨[Qk,Xe,QA7,Qsj,QWg,.le (.sub XMe QH) QsX,VaN,YP],[3,3,1,3,4,1,3,4]⟩,⟨[Qj,Qp,Qk,QcZ,Vpf,Qnk,Qlm,.le (.mulr Q9 0) Q3n],[14,4,2,2,2,2,6,1]⟩,⟨[Xo,QA7,ZSe,WP,QWg,Qgt,ZdT,YB,YI],[193,2,12,33,40,33,66,60,40]⟩]
private theorem UF:FQ.allOk 8 U8=true:=by decide +kernel
private abbrev U9:List FQ.C:=[⟨[Qw,Qk,Qgw,QDD,QsG,QZQ,QHP,Yf,.le Wle Q9,.le WxN (.mul 4 (.k 57))],[8,24,24,8,18,3,4,12,5,6]⟩,⟨[Qk,Qgw,QDD,QsG,QZQ,QHP,Yf,Qg3,.le Xj5 (.mul 2 (.neg (.k 48))),.le WxN (.mul 4 (.k 61))],[18,18,6,11,1,3,9,4,5,2]⟩,⟨[Qk,Qgw,QDD,QsG,QZQ,QHP,Qg3,YK,Vum],[6,6,2,6,3,4,4,5,6]⟩,⟨[Qk,Qgw,QDD,QsG,QZQ,QHP,Yf,Qg3,.le Xj5 (.mul 2 (.neg (.k 56))),.le WxN (.mul 4 (.k 71))],[18,18,6,11,1,3,9,4,5,2]⟩,⟨[Qk,Qgw,QDD,QsG,QZQ,QHP,Qg3,YN,.le QJ (.k 293)],[6,6,2,6,3,4,4,5,6]⟩,⟨[Qw,Qk,Qgw,QDD,QsG,QZQ,QHP,Yf,.le ZxT Q9,.le WxN (.mul 4 (.k 77))],[8,24,24,8,18,3,4,12,5,6]⟩,⟨[Qk,Qgw,QDD,QsG,QZQ,QHP,Yf,Qg3,.le Xj5 (.mul 2 QNB),.le WxN (.mul 4 (.k 81))],[18,18,6,11,1,3,9,4,5,2]⟩,⟨[Qk,Qgw,QDD,QsG,QZQ,QHP,Qg3,YQ,.le QJ (.k 333)],[6,6,2,6,3,4,4,5,6]⟩,⟨[Qk,ZRA,Qgw,QDD,QsG,QZQ,QHP,Yf,Qdx,.le WxN ZVk],[24,5,24,8,18,3,4,12,8,6]⟩,⟨[Qk,Xe,QWQ,Qew,.eq QW (.sub (.add Vc Q3) QJ),Yv,QHP,VoF,.le (.add (.k 364) Q1) QW,.le Q9 Wye],[5,3,4,2,4,1,12,4,9,12]⟩,⟨[Qk,Xe,Qgw,QDD,QsG,QZQ,QHP,.le Wrn Q9,.le QJ (.k 239)],[6,4,2,2,6,3,4,5,6]⟩,⟨[Qk,Xe,Qgw,QDD,QsG,QZQ,QHP,Yf,.le (.mul 4 WGf) (.add (.sub WbZ QF) Z9),.le WxN (.mul 4 (.k 68))],[36,8,28,12,27,2,6,18,5,4]⟩,⟨[Qk,Xe,Qgw,QDD,QsG,QZQ,QHP,YU,.le QJ (.k 279)],[6,4,2,2,6,3,4,5,6]⟩,⟨[Qk,Qgw,QDD,QsG,QZQ,QHP,Yf,Qdx,YN,.le WxN (.mul 4 (.k 74))],[24,24,8,18,3,4,12,8,5,6]⟩,⟨[Qk,Xe,Qgw,QDD,QsG,QZQ,QHP,Yf,.le (.mul 4 XHW) (.add (.sub WbZ QF) Z9),.le WxN (.mul 4 (.k 78))],[36,8,28,12,27,2,6,18,5,4]⟩,⟨[Qk,QUs,Qew,YA,Yv,QHP,ZdZ,.le (.mul 4 ZwI) Zw8,XfN,Qb2],[33,33,33,1,6,20,33,30,20,80]⟩,⟨[Xo,Qk,Xe,QUs,YA,Yv,QHP,ZdZ,XfN,YB],[47,33,33,33,1,6,20,33,20,30]⟩,⟨[Xo,Qk,Xe,QUs,YA,Yv,QHP,ZdZ,YB,XfN],[47,33,33,33,1,6,20,33,30,20]⟩]
private theorem Uy:FQ.allOk 9 U9=true:=by decide +kernel
private abbrev Ra:List FQ.C:=[⟨[Qj,QM,Qk,QcZ,Vnr,W1V,Qnk,QZb,YX,XM,.le QZ4 (.mul 4 (.k 38))],[23,9,3,3,4,4,11,(-3),1,2,6]⟩,⟨[We,Qj,Qp,QM,Qk,QcZ,W1V,QZb,.le Q3n (.mulr QQ 2),YX,Vnw],[5,21,9,9,3,3,8,(-9),3,5,2]⟩,⟨[Qj,QM,Qk,QcZ,W1V,Qnk,QZb,.le Zys (.add (.sub WlE Q9) XT),.le QZ4 W26,YZ],[14,6,2,2,2,6,(-1),1,4,2]⟩,⟨[Qk,Qgw,QDD,QsG,QZQ,QHP,ZSk,YJ,Qg3,YK,.le Q8 (.k 1988)],[228,228,55,180,60,160,3,10,63,20,3]⟩,⟨[Qk,Qgw,QDD,QsG,QZQ,QHP,ZSk,YJ,Qg3,YQ,.le Q8 (.k 2628)],[228,228,55,180,60,160,3,10,63,20,3]⟩,⟨[Qk,Xe,Qgw,QDD,QsG,QZQ,QHP,ZSk,YT,YU,.le Q8 (.k 2187)],[228,63,165,55,180,60,160,3,10,20,3]⟩,⟨[Qk,Xe,Qgw,QDD,QsG,QZQ,QHP,ZSk,YT,.le Zf7 Q9,.le Q8 (.k 2507)],[228,63,165,55,180,60,160,3,10,20,3]⟩,⟨[Qk,Xe,Wbo,Qgw,.ge (.mul 2 (.sub Qhn XL)) ZTz,WFC,W1p,WwL,Vs1,.le WRf (.add (.sub WbZ QF) Z9),.le WxN (.mul 4 (.k 55))],[99,80,99,19,3,18,20,60,99,50,40]⟩,⟨[Qa,Qj,QM,Qk,Vnr,Yq,QGk,Yr,Ys,QH0,.le QZ4 Qwa],[5,29,45,36,108,3,18,(-12),9,43,54]⟩,⟨[Qa,Qj,QM,Qk,Yq,QGk,Yr,Ys,QH0,Vnw,.le QZ4 (.mul 4 (.k 136))],[5,29,45,36,3,18,(-12),9,43,108,54]⟩,⟨[Qa,Qj,QM,Qk,Yq,QGk,Yr,Ys,QH0,YZ,.le QZ4 (.mul 4 (.k 144))],[5,29,45,36,3,18,(-12),9,43,108,54]⟩,⟨[Qa,Qj,QM,Qk,Yq,QGk,Yr,Ys,QH0,.le WGB QQ,.le QZ4 XiW],[5,29,45,36,3,18,(-12),9,43,108,54]⟩,⟨[Qa,Qj,QM,Qk,Yq,QGk,Yr,Ys,QH0,.le WGC QQ,.le QZ4 (.mul 4 (.k 160))],[5,29,45,36,3,18,(-12),9,43,108,54]⟩]
private theorem UI:FQ.allOk 10 Ra=true:=by decide +kernel
end ProximityPrize.SubmissionBinaryLower
namespace ProximityPrize.SubmissionBinaryLower.ube.ubf
set_option autoImplicit false
set_option maxHeartbeats 70000000
set_option maxRecDepth 7200
theorem uCrO {P:ℤ} (hp0:256≤P):EvenRules53 P ⟨209198476,134746785,-249929761,83484739,62609566,-135876713,-83455838,7869063,20817971,106042699,0,5000000000,50,0,0,0,0⟩:=by
 constructor
 ·intro k r e w a H c b v i p T u h lev hb0 hz cost
  have hmin:256≤H:=by unfold ubJ at lev;split at lev<;>omega
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have e8:=h.q.hc
  have e9:=h.bi
  have f0:=h.pay.pole.1
  have g0:=h.so
  have g1:=h.q.he.2
  have g2:=h.q.hv.1
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have h4:4∣k-r+w:=by have :=dvd_trans h.hd hb0;omega
  have hwke:2∣k+w-e:=by have:=h.q.hp;omega
  obtain ⟨ez,ezr,erz,kz,kwz,az,ar⟩:=h.noG hz
  rcases cost with I|I|I;rcases h.ucJ with ⟨K,O⟩|⟨K,O⟩|⟨K,O,W,a0⟩|⟨K,O,W,a0⟩|⟨K,O,W,a0⟩|⟨K,O,W,a0⟩|⟨K,O,W,a0⟩;linarith only[e8,g2,e9,g0,un,yn,ay,ez,erz,az,I,K];obtain D|D:=step53 e 0;linarith only[e8,h.q.hs,h.b0,e9,g0,f0,un,yn,ezr,I,D];linarith only[e8,g2,e9,g0,f0,un,ay,ez,erz,I,O,D];obtain D|D:=step53 e 0;linarith only[e8,h.b0,e9,g0,f0,un,av,yn,I,O,W,D];obtain F|F:=ubS (ubj a) (by decide) 1;obtain J|J:=step53 r 2;obtain M|M:=ubV hwke (by decide) 0;exact jLb fun A=>FQ.f5 UP 0 g1 I O W M;exact jLb fun A=>FQ.f4 UK 0 I D J M;linarith only[e8,h.q.hi,e9,f0,un,ay,ez,az,I,D,F,J];linarith only[e8,g1,g2,e9,g0,f0,un,ez,erz,I,F];obtain D|D:=step53 e 0;linarith only[e8,h.b0,e9,g0,f0,un,av,yn,I,O,W,D];obtain F|F:=ubS (ubj a) (by decide) 1;obtain J|J:=step53 r 2;obtain M|M:=ubV hwke (by decide) 0;exact jLb fun A=>FQ.f5 UP 0 g1 I O W M;exact jLb fun A=>FQ.f4 UK 0 I D J M;linarith only[e8,h.q.hi,e9,f0,un,ay,ez,az,I,D,F,J];linarith only[e8,g1,g2,e9,g0,f0,un,ez,erz,I,F];obtain D|D:=step53 e 0;linarith only[e8,h.b0,e9,g0,f0,un,av,yn,I,O,W,D];obtain F|F:=ubS (ubj a) (by decide) 1;obtain J|J:=step53 r 2;obtain M|M:=ubV hwke (by decide) 0;exact jLb fun A=>FQ.f5 UP 0 g1 I O W M;exact jLb fun A=>FQ.f4 UK 0 I D J M;linarith only[e8,h.q.hi,e9,f0,un,ay,ez,az,I,D,F,J];linarith only[e8,g1,g2,e9,g0,f0,un,ez,erz,I,F];obtain D|D:=step53 e 0;linarith only[e8,h.b0,e9,g0,f0,un,av,yn,I,O,W,D];obtain F|F:=ubS (ubj a) (by decide) 1;obtain J|J:=step53 r 2;obtain M|M:=ubV hwke (by decide) 0;exact jLb fun A=>FQ.f5 UP 0 g1 I O W M;exact jLb fun A=>FQ.f4 UK 0 I D J M;linarith only[e8,h.q.hi,e9,f0,un,ay,ez,az,I,D,F,J];linarith only[e8,g1,g2,e9,g0,f0,un,ez,erz,I,F];obtain D|D:=step53 e 0;linarith only[e8,h.b0,e9,g0,f0,un,av,yn,I,O,W,D];obtain F|F:=ubS (ubj a) (by decide) 1;obtain J|J:=step53 r 2;obtain M|M:=ubV hwke (by decide) 0;exact jLb fun A=>FQ.f5 UP 0 g1 I O W M;exact jLb fun A=>FQ.f4 UK 0 I D J M;linarith only[e8,h.q.hi,e9,f0,un,ay,ez,az,I,D,F,J];linarith only[e8,g1,g2,e9,g0,f0,un,ez,erz,I,F];linarith only[e8,h.q.he.1,g2,h.q.hv.2,e9,g0,un,ut,ay,hmin,erz,az,I];linarith only[e8,g1,h.q.hi,e9,g0,un,ut,yn,hmin,ez,kwz,I]
 ·intro k r e w a H G c b v i p T u h lev hb0 hg ie hw
  have hmin:256≤H:=by unfold ubJ at lev;split at lev<;>omega
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have h4:4∣k-r+w:=by have :=dvd_trans h.hd hb0;omega
  have hwke:2∣k+w-e:=by have:=h.q.hp;omega
  obtain I|I:=ubV hb0 (by omega) 0;obtain K|K:=step53 w (-1);obtain D|D:=ubV hb0 (by omega) (-1);linarith only[h.q.hc,h.q.he.2,h.q.hv.2,h.q.hK,h.bi,h.so,un,ut,uv,yn,hmin,hg,D];linarith only[h.q.hc,h.q.hi,h.bi,un,ut,uv,ue,yn,hmin,hg,ie,K,D];rcases h.vCases with D|⟨D,l,c4,d2,d9,e5⟩;linarith only[h.q.hc,h.q.hi,h.q.hs,h.bi,h.so,re,un,ut,yn,hmin,hg,I,D];linarith only[h.q.hc,h.q.he.2,h.q.hv.2,h.bi,h.so,h.pay.pole.1,un,yn,hmin,hg,I,K,D];linarith only[h.q.hc,h.q.he.2,h.q.hv.2,h.bi,h.so,un,ut,uv,yn,hmin,hg,hw,I]
 ·intro k r e w a H G c b v i p T u h lev hb0 high
  have hmin:256≤H:=by unfold ubJ at lev;split at lev<;>omega
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have e8:=h.q.hv.1
  have e9:=h.bi
  have f0:=h.pay.pole.1
  have g0:=h.q.hc
  have g1:=h.q.hv.2
  have g2:=h.q.he.2
  have g3:=h.q.he.1
  have g5:=h.so
  have g6:=h.q.hi
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have h4:4∣k-r+w:=by have :=dvd_trans h.hd hb0;omega
  have hwke:2∣k+w-e:=by have:=h.q.hp;omega
  have hg:=high.hi
  have ie:=high.src
  have hw:r+1≤w:=high.hw
  obtain ⟨lm,la,lb⟩:=h.peak high.toHigh53
  have g4:16∣G:=dvd_trans h.hd h.hg
  have hgap:4∣w-r-a+2*e:=by have:=h.q.hp;have:=high.eq;omega
  have htri:2∣3*r-2*G-e:=by have:=h.q.hp;omega
  have hkpe:4∣k+a+2*e:=by omega
  have hgre:2∣w-2*r-a+3*e:=by have:=h.q.hp;omega
  have hrp:2∣r-G-e:=by have:=h.q.hp;omega
  rcases h.vCases with I|⟨I,a5,e2,d7,e3,c7⟩
  ·obtain K|K:=ubV hb0 (by omega) 2
   ·obtain D|D:=ubV htri (by decide) 51;obtain F|F:=step53 i 0;linarith only[g0,e8,h.q.ha,h.b0,un,ut,yn,hmin,hg,la,high.eq,K,D,F];obtain J|J:=ubV hkpe (by decide) 38;exact jLb fun A=>FQ.f10 UI 0 e8 h.q.ha h.b0 g5 hmin hg ie high.eq D F J;obtain M|M:=h.byH74 16;linarith only[g2,e9,g5,un,ut,yn,cm,hg,high.eq,I,K,F,J,M];exact jLb fun A=>FQ.f10 UI 1 g2 e8 g1 h.q.ha h.b0 g5 hg high.eq K D M;obtain F|F:=ubV hkpe (by decide) 39;linarith only[g0,g6,h.q.ha,e9,g5,un,ut,yn,hg,la,I,K,D,F];obtain J|J:=h.byH74 16;linarith only[g2,g6,e9,g5,un,ut,ay,cm,hg,high.eq,I,K,F,J];obtain M|M:=ubV hgap (by decide) 27;linarith only[g0,g3,g6,e9,g5,un,ut,yn,hg,high.eq,I,K,J,M];obtain N|N:=ubV hkpe (by decide) 42;obtain Q|Q:=h.byH74 17;linarith only[g2,e8,g1,h.q.ha,g5,un,ut,yn,cm,hg,high.eq,K,M,Q];exact jLb fun A=>FQ.f10 UI 2 e8 h.q.ha h.b0 g5 hg ie high.eq M N Q;obtain Q|Q:=h.byH74 17;exact jLb fun A=>FQ.f6 UO 0 g2 K M N Q;linarith only[g0,g2,g6,e8,h.b0,g5,un,ut,yn,hg,la,high.eq,K,Q]
   ·rcases h.bucket hg with D|⟨D,l⟩|⟨D,l⟩|⟨D,l⟩
    ·rcases h.ubv high.toHigh53 with ⟨F,S⟩|⟨F,S,t,a2⟩|⟨F,S,t,a2⟩|⟨F,S,t,a2,c1⟩|⟨F,S,t,a2,c1⟩
     ·linarith only[g0,g3,e9,un,ay,hmin,ie,lm,high.eq,high.w5,I,K,D,F]
     ·linarith only[g0,g6,e9,f0,un,yn,hmin,lm,high.eq,I,K,D,S,t]
     ·linarith only[g0,g2,e9,f0,un,ay,hmin,lm,high.eq,high.w5,I,K,D,S]
     ·obtain J|J:=ubS (ubj a) (by decide) 1
      ·obtain M|M:=ubV htri (by decide) 2
       ·obtain N|N:=step53 e 0
        ·obtain Q|Q:=step53 w 342;exact jLb fun A=>FQ.f8 UF 0 g3 e8 hmin hg ie lm S Q;obtain U|U:=h.byH74 16;exact jLb fun A=>FQ.f8 UF 1 e8 ie lm high.eq D M N Q U;obtain B|B:=ubV hkpe (by decide) 57;exact jLb fun A=>FQ.f9 Uy 0 g3 e8 ie lm high.eq K D S U B;obtain j|j:=h.byH74 17;linarith only[g0,e9,f0,un,ay,ie,lm,high.eq,I,D,M,N,B,j];obtain V|V:=ubV hrp (by decide) (-48);obtain s|s:=ubV hkpe (by decide) 61;exact jLb fun A=>FQ.f9 Uy 1 e8 ie lm high.eq K D S N V s;obtain a1|a1:=h.byH74 18;exact jLb fun A=>FQ.f8 UF 2 e8 ie lm high.eq D S N V a1;obtain a8|a8:=step53 p 1988;exact jLb fun A=>FQ.f10 UI 3 e8 ie lm high.eq K D a2 M N a1 a8;obtain a6|a6:=step53 k 253;exact jLb fun A=>FQ.f9 Uy 2 e8 ie lm high.eq K D N a1 a6;obtain a4|a4:=h.byH74 19;linarith only[g0,g6,e9,f0,un,ay,lm,high.eq,I,D,M,N,a6,a4];obtain a9|a9:=ubV hrp (by decide) (-53);obtain b1|b1:=h.byH74 20;exact jLb fun A=>FQ.f8 UF 3 e8 ie lm high.eq D S N a9 b1;obtain b4|b4:=ubV hrp (by decide) (-56);obtain b8|b8:=ubV hkpe (by decide) 71;exact jLb fun A=>FQ.f9 Uy 3 e8 ie lm high.eq K D S N b4 b8;obtain b5|b5:=h.byH74 21;exact jLb fun A=>FQ.f8 UF 4 e8 ie lm high.eq D S N b4 b5;obtain b6|b6:=step53 k 293;exact jLb fun A=>FQ.f9 Uy 4 e8 ie lm high.eq K D N b5 b6;obtain b7|b7:=h.byH74 22;linarith only[g0,g6,e9,f0,un,ay,lm,high.eq,I,D,M,N,b6,b7];obtain b2|b2:=ubV hkpe (by decide) 77;exact jLb fun A=>FQ.f9 Uy 5 g3 e8 ie lm high.eq K D S b7 b2;obtain b9|b9:=h.byH74 23;linarith only[g0,e9,f0,un,ay,ie,lm,high.eq,I,D,M,N,b2,b9];obtain a7|a7:=ubV hrp (by decide) (-64);obtain c3|c3:=ubV hkpe (by decide) 81;exact jLb fun A=>FQ.f9 Uy 6 e8 ie lm high.eq K D S N a7 c3;obtain b3|b3:=h.byH74 24;exact jLb fun A=>FQ.f8 UF 5 e8 ie lm high.eq D S N a7 b3;obtain c0|c0:=step53 p 2628;exact jLb fun A=>FQ.f10 UI 4 e8 ie lm high.eq K D a2 M N b3 c0;obtain c9|c9:=step53 k 333;exact jLb fun A=>FQ.f9 Uy 7 e8 ie lm high.eq K D N b3 c9;obtain d0|d0:=h.byH74 25;linarith only[g0,g6,e9,f0,un,ay,lm,high.eq,I,D,M,N,c9,d0];linarith only[g0,e9,f0,un,ay,ie,lm,high.eq,I,K,D,M,N,d0];exact jLb fun A=>FQ.f4 UK 1 g3 hg M b9 a7;exact jLb fun A=>FQ.f4 UK 2 g3 hg M b1 b4;exact jLb fun A=>FQ.f4 UK 3 g3 hg M a4 a9;exact jLb fun A=>FQ.f4 UK 4 g3 hg M j V
        ·obtain Q|Q:=ubV hkpe (by decide) 54;exact jLb fun A=>FQ.f9 Uy 8 e8 hmin ie lm high.eq K D S N Q;obtain U|U:=h.byH74 16;linarith only[g0,g2,e9,f0,un,ay,lm,high.eq,I,D,t,J,Q,U];obtain B|B:=step53 w 364;obtain j|j:=ubV hgap (by decide) 45;exact jLb fun A=>FQ.f7 UQ 0 ay hg high.eq S J N U j;exact jLb fun A=>FQ.f7 UQ 1 e8 g1 ie lm high.eq S B j;obtain j|j:=h.byH74 17;exact jLb fun A=>FQ.f9 Uy 9 e8 g1 ay ie high.eq high.w5 D J B j;obtain V|V:=ubV htri (by decide) 1;obtain s|s:=step53 k 239;exact jLb fun A=>FQ.f9 Uy 10 e8 g1 ie lm high.eq K D j s;obtain a1|a1:=h.byH74 18;linarith only[g0,e9,f0,un,ay,lm,high.eq,I,D,t,N,V,s,a1];obtain a8|a8:=ubV hrp (by decide) (-51);obtain a6|a6:=h.byH74 19;exact jLb fun A=>FQ.f8 UF 6 e8 g1 ie lm high.eq D S a8 a6;obtain a4|a4:=ubV hgap (by decide) 53;exact jLb fun A=>FQ.f6 UO 1 hg high.eq N V a6 a4;obtain a9|a9:=ubV hkpe (by decide) 68;exact jLb fun A=>FQ.f9 Uy 11 e8 g1 ie lm high.eq K D S a4 a9;obtain b1|b1:=h.byH74 20;exact jLb fun A=>FQ.f8 UF 7 e8 g1 ie lm high.eq D S a4 b1;obtain b4|b4:=step53 p 2187;exact jLb fun A=>FQ.f10 UI 5 e8 g1 ie lm high.eq K D a2 V b1 b4;obtain b8|b8:=step53 k 279;exact jLb fun A=>FQ.f9 Uy 12 e8 g1 ie lm high.eq K D b1 b8;obtain b5|b5:=h.byH74 21;linarith only[g0,e9,f0,un,ay,lm,high.eq,I,D,t,N,V,b8,b5];obtain b6|b6:=ubV hkpe (by decide) 74;exact jLb fun A=>FQ.f9 Uy 13 e8 ie lm high.eq K D S N b5 b6;obtain b7|b7:=h.byH74 22;linarith only[g0,g2,g1,e9,f0,un,ay,lm,high.eq,I,D,V,b6,b7];obtain b2|b2:=ubV hgap (by decide) 61;exact jLb fun A=>FQ.f6 UO 2 hg high.eq N V b7 b2;obtain b9|b9:=ubV hkpe (by decide) 78;exact jLb fun A=>FQ.f9 Uy 14 e8 g1 ie lm high.eq K D S b2 b9;obtain a7|a7:=h.byH74 23;exact jLb fun A=>FQ.f8 UF 8 e8 g1 ie lm high.eq D S b2 a7;obtain c3|c3:=step53 p 2507;exact jLb fun A=>FQ.f10 UI 6 e8 g1 ie lm high.eq K D a2 V a7 c3;obtain b3|b3:=step53 w 513;exact jLb fun A=>FQ.f8 UF 9 e8 hg ie lm S N a7 b3;obtain c0|c0:=h.byH74 24;exact jLb fun A=>FQ.f8 UF 10 e8 g1 lm high.eq D V b3 c0;linarith only[g0,g1,e9,f0,un,ay,lm,high.eq,I,K,D,N,V,c0];exact jLb fun A=>FQ.f4 UK 5 hg N V a1 a8;exact jLb fun A=>FQ.f6 UO 3 ay high.eq S J N V
       ·exact jLb fun A=>FQ.f6 UO 4 g3 ay high.eq S J M
      ·obtain M|M:=ubV hgap (by decide) 41;linarith only[g0,g3,e9,f0,un,ay,hmin,ie,high.eq,high.w5,I,K,D,M];obtain N|N:=h.byH74 16;obtain Q|Q:=step53 e 0;exact jLb fun A=>FQ.f9 Uy 15 e8 ya ie lm high.w5 D J M N Q;obtain U|U:=ubV hgap (by decide) 42;linarith only[g0,g1,e9,f0,un,ay,hmin,high.eq,high.w5,I,K,D,Q,U];exact jLb fun A=>FQ.f9 Uy 16 g2 e8 g1 ya lm high.w5 D J N U;obtain Q|Q:=ubV hrp (by decide) (-45);obtain U|U:=ubV hkpe (by decide) 58;linarith only[g0,e9,f0,un,ya,ie,high.eq,high.w5,I,K,D,J,Q,U];obtain B|B:=h.byH74 17;linarith only[g0,g2,g1,e9,f0,un,high.eq,high.w5,I,D,J,Q,U,B];linarith only[g0,g3,e9,f0,un,ya,ie,high.eq,high.w5,I,K,D,J,B];linarith only[g0,g3,e9,f0,un,ay,ie,high.eq,high.w5,I,K,D,N,Q]
     ·obtain J|J:=ubS (ubj a) (by decide) 1
      ·obtain M|M:=ubV htri (by decide) 2
       ·obtain N|N:=step53 e 0
        ·obtain Q|Q:=step53 w 342;exact jLb fun A=>FQ.f8 UF 0 g3 e8 hmin hg ie lm S Q;obtain U|U:=h.byH74 16;exact jLb fun A=>FQ.f8 UF 1 e8 ie lm high.eq D M N Q U;obtain B|B:=ubV hkpe (by decide) 57;exact jLb fun A=>FQ.f9 Uy 0 g3 e8 ie lm high.eq K D S U B;obtain j|j:=h.byH74 17;linarith only[g0,e9,f0,un,ay,ie,lm,high.eq,I,D,M,N,B,j];obtain V|V:=ubV hrp (by decide) (-48);obtain s|s:=ubV hkpe (by decide) 61;exact jLb fun A=>FQ.f9 Uy 1 e8 ie lm high.eq K D S N V s;obtain a1|a1:=h.byH74 18;exact jLb fun A=>FQ.f8 UF 2 e8 ie lm high.eq D S N V a1;obtain a8|a8:=step53 p 1988;exact jLb fun A=>FQ.f10 UI 3 e8 ie lm high.eq K D a2 M N a1 a8;obtain a6|a6:=step53 k 253;exact jLb fun A=>FQ.f9 Uy 2 e8 ie lm high.eq K D N a1 a6;obtain a4|a4:=h.byH74 19;linarith only[g0,g6,e9,f0,un,ay,lm,high.eq,I,D,M,N,a6,a4];obtain a9|a9:=ubV hrp (by decide) (-53);obtain b1|b1:=h.byH74 20;exact jLb fun A=>FQ.f8 UF 3 e8 ie lm high.eq D S N a9 b1;obtain b4|b4:=ubV hrp (by decide) (-56);obtain b8|b8:=ubV hkpe (by decide) 71;exact jLb fun A=>FQ.f9 Uy 3 e8 ie lm high.eq K D S N b4 b8;obtain b5|b5:=h.byH74 21;exact jLb fun A=>FQ.f8 UF 4 e8 ie lm high.eq D S N b4 b5;obtain b6|b6:=step53 k 293;exact jLb fun A=>FQ.f9 Uy 4 e8 ie lm high.eq K D N b5 b6;obtain b7|b7:=h.byH74 22;linarith only[g0,g6,e9,f0,un,ay,lm,high.eq,I,D,M,N,b6,b7];obtain b2|b2:=ubV hkpe (by decide) 77;exact jLb fun A=>FQ.f9 Uy 5 g3 e8 ie lm high.eq K D S b7 b2;obtain b9|b9:=h.byH74 23;linarith only[g0,e9,f0,un,ay,ie,lm,high.eq,I,D,M,N,b2,b9];obtain a7|a7:=ubV hrp (by decide) (-64);obtain c3|c3:=ubV hkpe (by decide) 81;exact jLb fun A=>FQ.f9 Uy 6 e8 ie lm high.eq K D S N a7 c3;obtain b3|b3:=h.byH74 24;exact jLb fun A=>FQ.f8 UF 5 e8 ie lm high.eq D S N a7 b3;obtain c0|c0:=step53 p 2628;exact jLb fun A=>FQ.f10 UI 4 e8 ie lm high.eq K D a2 M N b3 c0;obtain c9|c9:=step53 k 333;exact jLb fun A=>FQ.f9 Uy 7 e8 ie lm high.eq K D N b3 c9;obtain d0|d0:=h.byH74 25;linarith only[g0,g6,e9,f0,un,ay,lm,high.eq,I,D,M,N,c9,d0];linarith only[g0,e9,f0,un,ay,ie,lm,high.eq,I,K,D,M,N,d0];exact jLb fun A=>FQ.f4 UK 1 g3 hg M b9 a7;exact jLb fun A=>FQ.f4 UK 2 g3 hg M b1 b4;exact jLb fun A=>FQ.f4 UK 3 g3 hg M a4 a9;exact jLb fun A=>FQ.f4 UK 4 g3 hg M j V
        ·obtain Q|Q:=ubV hkpe (by decide) 54;exact jLb fun A=>FQ.f9 Uy 8 e8 hmin ie lm high.eq K D S N Q;obtain U|U:=h.byH74 16;linarith only[g0,g2,e9,f0,un,ay,lm,high.eq,I,D,t,J,Q,U];obtain B|B:=step53 w 364;obtain j|j:=ubV hgap (by decide) 45;exact jLb fun A=>FQ.f7 UQ 0 ay hg high.eq S J N U j;exact jLb fun A=>FQ.f7 UQ 1 e8 g1 ie lm high.eq S B j;obtain j|j:=h.byH74 17;exact jLb fun A=>FQ.f9 Uy 9 e8 g1 ay ie high.eq high.w5 D J B j;obtain V|V:=ubV htri (by decide) 1;obtain s|s:=step53 k 239;exact jLb fun A=>FQ.f9 Uy 10 e8 g1 ie lm high.eq K D j s;obtain a1|a1:=h.byH74 18;linarith only[g0,e9,f0,un,ay,lm,high.eq,I,D,t,N,V,s,a1];obtain a8|a8:=ubV hrp (by decide) (-51);obtain a6|a6:=h.byH74 19;exact jLb fun A=>FQ.f8 UF 6 e8 g1 ie lm high.eq D S a8 a6;obtain a4|a4:=ubV hgap (by decide) 53;exact jLb fun A=>FQ.f6 UO 1 hg high.eq N V a6 a4;obtain a9|a9:=ubV hkpe (by decide) 68;exact jLb fun A=>FQ.f9 Uy 11 e8 g1 ie lm high.eq K D S a4 a9;obtain b1|b1:=h.byH74 20;exact jLb fun A=>FQ.f8 UF 7 e8 g1 ie lm high.eq D S a4 b1;obtain b4|b4:=step53 p 2187;exact jLb fun A=>FQ.f10 UI 5 e8 g1 ie lm high.eq K D a2 V b1 b4;obtain b8|b8:=step53 k 279;exact jLb fun A=>FQ.f9 Uy 12 e8 g1 ie lm high.eq K D b1 b8;obtain b5|b5:=h.byH74 21;linarith only[g0,e9,f0,un,ay,lm,high.eq,I,D,t,N,V,b8,b5];obtain b6|b6:=ubV hkpe (by decide) 74;exact jLb fun A=>FQ.f9 Uy 13 e8 ie lm high.eq K D S N b5 b6;obtain b7|b7:=h.byH74 22;linarith only[g0,g2,g1,e9,f0,un,ay,lm,high.eq,I,D,V,b6,b7];obtain b2|b2:=ubV hgap (by decide) 61;exact jLb fun A=>FQ.f6 UO 2 hg high.eq N V b7 b2;obtain b9|b9:=ubV hkpe (by decide) 78;exact jLb fun A=>FQ.f9 Uy 14 e8 g1 ie lm high.eq K D S b2 b9;obtain a7|a7:=h.byH74 23;exact jLb fun A=>FQ.f8 UF 8 e8 g1 ie lm high.eq D S b2 a7;obtain c3|c3:=step53 p 2507;exact jLb fun A=>FQ.f10 UI 6 e8 g1 ie lm high.eq K D a2 V a7 c3;obtain b3|b3:=step53 w 513;exact jLb fun A=>FQ.f8 UF 9 e8 hg ie lm S N a7 b3;obtain c0|c0:=h.byH74 24;exact jLb fun A=>FQ.f8 UF 10 e8 g1 lm high.eq D V b3 c0;linarith only[g0,g1,e9,f0,un,ay,lm,high.eq,I,K,D,N,V,c0];exact jLb fun A=>FQ.f4 UK 5 hg N V a1 a8;exact jLb fun A=>FQ.f6 UO 3 ay high.eq S J N V
       ·exact jLb fun A=>FQ.f6 UO 4 g3 ay high.eq S J M
      ·obtain M|M:=ubV hgap (by decide) 41;linarith only[g0,g3,e9,f0,un,ay,hmin,ie,high.eq,high.w5,I,K,D,M];obtain N|N:=h.byH74 16;obtain Q|Q:=step53 e 0;exact jLb fun A=>FQ.f9 Uy 15 e8 ya ie lm high.w5 D J M N Q;obtain U|U:=ubV hgap (by decide) 42;linarith only[g0,g1,e9,f0,un,ay,hmin,high.eq,high.w5,I,K,D,Q,U];exact jLb fun A=>FQ.f9 Uy 16 g2 e8 g1 ya lm high.w5 D J N U;obtain Q|Q:=ubV hrp (by decide) (-45);obtain U|U:=ubV hkpe (by decide) 58;linarith only[g0,e9,f0,un,ya,ie,high.eq,high.w5,I,K,D,J,Q,U];obtain B|B:=h.byH74 17;linarith only[g0,g2,g1,e9,f0,un,high.eq,high.w5,I,D,J,Q,U,B];linarith only[g0,g3,e9,f0,un,ya,ie,high.eq,high.w5,I,K,D,J,B];linarith only[g0,g3,e9,f0,un,ay,ie,high.eq,high.w5,I,K,D,N,Q]
    ·linarith only[g2,g1,e9,g5,un,ut,yn,hmin,lm,la,high.eq,I,D,l]
    ·rcases h.ubv high.toHigh53 with ⟨F,S⟩|⟨F,S,t,a2⟩|⟨F,S,t,a2⟩|⟨F,S,t,a2,c1⟩|⟨F,S,t,a2,c1⟩;linarith only[g2,g1,e9,g5,un,yn,cm,hmin,lm,la,high.eq,I,D,F];obtain J|J:=step53 e 0;linarith only[g6,e8,e9,g5,f0,un,yn,cm,hmin,high.eq,high.w2,D,S,J];linarith only[g1,e9,g5,f0,un,yn,cm,hmin,la,high.eq,I,D,t,J];obtain J|J:=ubV hb0 (by omega) 7;linarith only[g2,g6,e8,h.b0,g5,f0,un,ay,cm,hmin,high.eq,D,t,J];linarith only[g2,e9,g5,f0,un,ay,cm,hmin,lm,high.eq,I,D,S,J];linarith only[g1,e9,g5,f0,un,ay,cm,hmin,ie,lm,high.eq,I,D,S];linarith only[g1,e9,g5,f0,un,ay,cm,hmin,ie,lm,high.eq,I,D,S]
    ·linarith only[g2,g1,e9,g5,un,ut,yn,cm,hmin,lm,la,high.eq,I,l]
  ·obtain K|K:=ubV hb0 (by omega) 2;obtain D|D:=ubV hgap (by decide) 25;linarith only[g0,g6,e9,g5,f0,un,yn,hmin,hg,ie,high.eq,I,a5,D];obtain F|F:=ubV hkpe (by decide) 40;exact jLb fun A=>FQ.f7 UQ 2 g2 hg high.eq a5 d7 K D F;obtain J|J:=h.byH74 16;exact jLb fun A=>FQ.f6 UO 5 g2 K D F J;linarith only[g0,g2,g6,e9,g5,f0,un,yn,hg,high.eq,I,a5,K,J];rcases h.bucket hg with D|⟨D,l⟩|⟨D,l⟩|⟨D,l⟩;linarith only[g0,g2,g6,e9,f0,un,ay,hmin,high.eq,high.w2,I,a5,K,D];linarith only[g2,g6,e9,g5,f0,un,yn,ay,hmin,high.eq,high.w2,I,D,l];linarith only[g2,g6,e9,g5,f0,un,yn,ay,cm,hmin,high.eq,high.w2,I,D];linarith only[g2,g6,e9,g5,f0,un,yn,cm,hmin,high.eq,high.w2,I,a5,l]
theorem uCrP {P:ℤ} (hp0:256≤P):EvenRules53 P ⟨500000450,405834477,-499999900,209798571,158458578,-293101492,-209813294,6888769,51471560,50,0,5000000000,107687,0,0,0,0⟩:=by
 constructor
 ·intro k r e w a H c b v i p T u h lev hb0 hz cost
  have hmin:256≤H:=by unfold ubJ at lev;split at lev<;>omega
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have e8:=h.q.hc
  have e9:=h.q.hv.1
  have f0:=h.pay.pole.1
  have g0:=h.so
  have g1:=h.bi
  have g3:=h.q.hi
  have g5:=h.q.he.2
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have h4:4∣k-r+w:=by have :=dvd_trans h.hd hb0;omega
  have hwke:2∣k+w-e:=by have:=h.q.hp;omega
  obtain ⟨ez,ezr,erz,kz,kwz,az,ar⟩:=h.noG hz
  rcases cost with I|I|I;rcases h.ucJ with ⟨K,O⟩|⟨K,O⟩|⟨K,O,W,a0⟩|⟨K,O,W,a0⟩|⟨K,O,W,a0⟩|⟨K,O,W,a0⟩|⟨K,O,W,a0⟩;linarith only[e8,e9,h.b0,g1,g0,un,yn,ay,erz,az,I,K];obtain D|D:=step53 e 0;linarith only[e8,h.q.hs,h.b0,g1,g0,f0,un,yn,erz,kz,D];linarith only[e8,g3,e9,g1,g0,f0,un,ay,erz,I,O,D];obtain D|D:=ubS (ubj a) (by decide) 1;obtain F|F:=step53 b 0;linarith only[e8,g3,e9,f0,un,ay,erz,az,I,O,D,F];linarith only[e8,e9,g1,g0,f0,un,ay,ez,I,O,W,F];linarith only[e8,g5,e9,h.b0,g1,g0,f0,un,ya,I,O,D];obtain D|D:=ubS (ubj a) (by decide) 1;obtain F|F:=step53 b 0;linarith only[e8,g3,e9,f0,un,ay,erz,az,I,O,D,F];linarith only[e8,e9,g1,g0,f0,un,ay,ez,I,O,W,F];linarith only[e8,g5,e9,h.b0,g1,g0,f0,un,ya,I,O,D];obtain D|D:=ubS (ubj a) (by decide) 1;obtain F|F:=step53 b 0;linarith only[e8,g3,e9,f0,un,ay,erz,az,I,O,D,F];linarith only[e8,e9,g1,g0,f0,un,ay,ez,I,O,W,F];linarith only[e8,g5,e9,h.b0,g1,g0,f0,un,ya,I,O,D];obtain D|D:=ubS (ubj a) (by decide) 1;obtain F|F:=step53 b 0;linarith only[e8,g3,e9,f0,un,ay,erz,az,I,O,D,F];linarith only[e8,e9,g1,g0,f0,un,ay,ez,I,O,W,F];linarith only[e8,g5,e9,h.b0,g1,g0,f0,un,ya,I,O,D];obtain D|D:=ubS (ubj a) (by decide) 1;obtain F|F:=step53 b 0;linarith only[e8,g3,e9,f0,un,ay,erz,az,I,O,D,F];linarith only[e8,e9,g1,g0,f0,un,ay,ez,I,O,W,F];linarith only[e8,g5,e9,h.b0,g1,g0,f0,un,ya,I,O,D];linarith only[e8,h.q.he.1,g3,e9,g1,g0,un,ut,ay,hmin,erz,az,I];linarith only[e8,g5,e9,h.b0,g0,un,ut,yn,hmin,kz,kwz,I]
 ·intro k r e w a H G c b v i p T u h lev hb0 hg ie hw
  have hmin:256≤H:=by unfold ubJ at lev;split at lev<;>omega
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have e8:=h.q.hc
  have e9:=h.q.he.2
  have g2:=h.pay.pole.1
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have h4:4∣k-r+w:=by have :=dvd_trans h.hd hb0;omega
  have hwke:2∣k+w-e:=by have:=h.q.hp;omega
  obtain I|I:=ubV hb0 (by omega) 0;obtain K|K:=step53 w 0;rcases h.vCases with D|⟨D,l,c4,d2,d9,e5⟩;obtain F|F:=ubV hb0 (by omega) (-1);linarith only[e8,e9,h.q.hi,h.q.hK,h.bi,h.so,un,ut,yn,hmin,hg,D,F];linarith only[e8,h.q.hi,h.q.hr,h.bi,re,un,ut,yn,hmin,hg,K,D,F];obtain F|F:=step53 w (-1);obtain J|J:=ubV hb0 (by omega) (-1);linarith only[e8,e9,h.q.hi,h.bi,h.so,g2,un,uk,yn,hmin,hg,D,J];linarith only[e8,e9,h.q.hi,h.bi,g2,un,yn,hmin,hg,D,c4,F,J];obtain J|J:=ubV hwke (by decide) 0;exact jLb fun A=>FQ.f3 UV 0 e9 d2 F J;linarith only[e8,h.q.hi,h.bi,g2,un,yn,hmin,hg,ie,I,K,D,J];obtain D|D:=step53 i 0;obtain F|F:=step53 k 0;exact jLb fun A=>FQ.f5 UP 1 h.q.hv.1 h.b0 h.so K D F;rcases h.vCases with J|⟨J,o,c2,d3,e6,e7⟩;linarith only[e8,e9,h.q.hi,h.bi,h.so,un,ut,yn,hmin,hg,I,F,J];linarith only[e8,e9,h.b0,h.so,g2,un,yn,hmin,hg,I,K,D,J];obtain F|F:=step53 k (-1);obtain J|J:=ubV hb0 (by omega) (-1);linarith only[e8,e9,h.q.hv.2,h.so,un,ut,uk,yn,hmin,hg,K,D,J];exact jLb fun A=>FQ.f8 UF 11 h.q.hv.1 h.q.hv.2 h.b0 h.so re ie F J;linarith only[e8,e9,h.q.hv.2,h.bi,h.so,un,ut,yn,hmin,hg,I,D,F];linarith only[e8,e9,h.b0,h.bi,h.so,un,ut,uv,yn,hmin,hg,hw,I]
 ·intro k r e w a H G c b v i p T u h lev hb0 high
  have hmin:256≤H:=by unfold ubJ at lev;split at lev<;>omega
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have e8:=h.q.he.2
  have e9:=h.pay.pole.1
  have f0:=h.bi
  have g0:=h.q.hi
  have g1:=h.q.hc
  have g2:=h.q.hv.1
  have g3:=h.b0
  have g5:=h.so
  have g6:=h.q.hv.2
  have g7:=h.q.ha
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have h4:4∣k-r+w:=by have :=dvd_trans h.hd hb0;omega
  have hwke:2∣k+w-e:=by have:=h.q.hp;omega
  have hg:=high.hi
  have ie:=high.src
  have hw:r+1≤w:=high.hw
  obtain ⟨lm,la,lb⟩:=h.peak high.toHigh53
  have g4:16∣G:=dvd_trans h.hd h.hg
  have hgap:4∣w-r-a+2*e:=by have:=h.q.hp;have:=high.eq;omega
  have htri:2∣3*r-2*G-e:=by have:=h.q.hp;omega
  have hkpe:4∣k+a+2*e:=by omega
  have hgre:2∣w-2*r-a+3*e:=by have:=h.q.hp;omega
  have hrp:2∣r-G-e:=by have:=h.q.hp;omega
  rcases h.vCases with I|⟨I,a5,e2,d7,e3,c7⟩
  ·obtain K|K:=ubV hb0 (by omega) 2
   ·obtain D|D:=ubV hkpe (by decide) 38;linarith only[g1,h.q.he.1,g2,g7,g3,g5,un,ut,yn,hmin,hg,ie,high.eq,D];obtain F|F:=h.byH74 16;linarith only[e8,g2,g3,g5,un,ut,yn,cm,hg,la,high.eq,K,D,F];linarith only[g1,e8,g2,g7,g3,g5,un,ut,yn,hg,la,high.eq,K,F]
   ·rcases h.bucket hg with D|⟨D,l⟩|⟨D,l⟩|⟨D,l⟩
    ·rcases h.ubv high.toHigh53 with ⟨F,S⟩|⟨F,S,t,a2⟩|⟨F,S,t,a2⟩|⟨F,S,t,a2,c1⟩|⟨F,S,t,a2,c1⟩;linarith only[g1,e8,g6,f0,un,ay,hmin,lm,high.eq,high.w5,I,K,D,F];linarith only[g1,g2,f0,e9,un,yn,hmin,lm,high.eq,high.w2,K,D,S,t];rcases h.ueM high.toHigh53 with ⟨J,o⟩|J|⟨J,o,c2,d3⟩|⟨J,o,c2,d3⟩;exact jLb fun A=>FQ.f1 Rb 0 F J;linarith only[g1,e8,g0,f0,e9,un,yn,hmin,lm,high.eq,I,K,D,J];linarith only[g1,g0,f0,e9,un,ay,hmin,high.eq,I,K,D,S,o,c2];obtain M|M:=step53 b 0;obtain N|N:=ubV hgap (by decide) 42;linarith only[g1,e8,g0,e9,un,ay,hmin,high.eq,high.w5,I,K,D,M,N];obtain Q|Q:=ubV hkpe (by decide) 55;linarith only[g1,e8,g0,e9,un,ay,lm,high.eq,I,K,D,M,N,Q];obtain U|U:=h.byH74 16;exact jLb fun A=>FQ.f8 UF 12 e8 lm high.w5 I D S o N U;linarith only[g1,e8,g0,e9,un,ay,lm,high.eq,high.w5,I,K,D,M,U];exact jLb fun A=>FQ.f4 UK 6 e8 f0 I S M;obtain J|J:=ubS (ubj a) (by decide) 1;obtain M|M:=ubV hkpe (by decide) 54;linarith only[g1,f0,e9,un,ay,hmin,ie,lm,high.eq,I,K,D,S,M];linarith only[g1,e8,f0,e9,un,ay,lm,high.eq,I,K,D,t,J,M];obtain M|M:=ubV hgap (by decide) 42;linarith only[g1,e8,g6,f0,e9,un,ay,hmin,high.eq,high.w5,I,K,D,M];obtain N|N:=ubV hkpe (by decide) 55;exact jLb fun A=>FQ.f10 UI 7 g2 g6 ya ie lm high.w5 K D J M N;obtain Q|Q:=h.byH74 16;exact jLb fun A=>FQ.f9 Uy 17 e8 g2 g6 ya lm high.w5 D J M Q;linarith only[g1,e8,g6,f0,e9,un,ya,high.eq,high.w5,I,K,D,J,Q];obtain J|J:=ubS (ubj a) (by decide) 1;obtain M|M:=ubV hkpe (by decide) 54;linarith only[g1,f0,e9,un,ay,hmin,ie,lm,high.eq,I,K,D,S,M];linarith only[g1,e8,f0,e9,un,ay,lm,high.eq,I,K,D,t,J,M];obtain M|M:=ubV hgap (by decide) 42;linarith only[g1,e8,g6,f0,e9,un,ay,hmin,high.eq,high.w5,I,K,D,M];obtain N|N:=ubV hkpe (by decide) 55;exact jLb fun A=>FQ.f10 UI 7 g2 g6 ya ie lm high.w5 K D J M N;obtain Q|Q:=h.byH74 16;exact jLb fun A=>FQ.f9 Uy 17 e8 g2 g6 ya lm high.w5 D J M Q;linarith only[g1,e8,g6,f0,e9,un,ya,high.eq,high.w5,I,K,D,J,Q]
    ·linarith only[e8,g0,g3,g5,un,ut,yn,hmin,lm,la,high.eq,I,D,l]
    ·obtain F|F:=ubV hb0 (by omega) 7;linarith only[e8,g2,g7,g3,g5,un,ut,yn,cm,hmin,la,high.eq,D,F];rcases h.ueM high.toHigh53 with ⟨J,o⟩|J|⟨J,o,c2,d3⟩|⟨J,o,c2,d3⟩;linarith only[e8,g0,f0,g5,un,ay,cm,hmin,lm,high.eq,I,D,F,J];obtain M|M:=ubV htri (by decide) 0;rcases h.ubv high.toHigh53 with ⟨N,a3⟩|⟨N,a3,c6,c8⟩|⟨N,a3,c6,c8⟩|⟨N,a3,c6,c8,e0⟩|⟨N,a3,c6,c8,e0⟩;linarith only[e8,g5,un,yn,cm,hmin,lm,la,high.eq,I,D,F,M,N];linarith only[e9,un,yn,cm,hmin,lm,la,high.eq,high.w2,I,D,F,a3,c6];obtain Q|Q:=step53 i 0;obtain U|U:=ubV hkpe (by decide) 128;exact jLb fun A=>FQ.f10 UI 8 g0 g2 g7 g3 hmin lm la D F a3 U;obtain B|B:=h.byH74 16;linarith only[e8,f0,e9,un,yn,lm,high.eq,I,D,l,M,Q,U,B];obtain j|j:=ubV hkpe (by decide) 136;exact jLb fun A=>FQ.f10 UI 9 g0 g2 g7 g3 lm la D F a3 B j;obtain V|V:=h.byH74 17;linarith only[e8,f0,e9,un,yn,lm,high.eq,I,D,l,M,Q,j,V];obtain s|s:=ubV hkpe (by decide) 144;exact jLb fun A=>FQ.f10 UI 10 g0 g2 g7 g3 lm la D F a3 V s;obtain a1|a1:=h.byH74 18;linarith only[e8,f0,e9,un,yn,lm,high.eq,I,D,l,M,Q,s,a1];obtain a8|a8:=ubV hkpe (by decide) 152;exact jLb fun A=>FQ.f10 UI 11 g0 g2 g7 g3 lm la D F a3 a1 a8;obtain a6|a6:=h.byH74 19;linarith only[e8,f0,e9,un,yn,lm,high.eq,I,D,l,M,Q,a8,a6];obtain a4|a4:=ubV hkpe (by decide) 160;exact jLb fun A=>FQ.f10 UI 12 g0 g2 g7 g3 lm la D F a3 a6 a4;obtain a9|a9:=h.byH74 20;linarith only[e8,f0,e9,un,yn,lm,high.eq,I,D,l,M,Q,a4,a9];linarith only[e8,g3,e9,un,yn,cm,lm,la,high.eq,I,D,M,Q,a9];exact jLb fun A=>FQ.f3 UV 1 e8 I a3 Q;exact jLb fun A=>FQ.f7 UQ 3 g2 ie lm high.eq J a3;exact jLb fun A=>FQ.f7 UQ 3 g2 ie lm high.eq J a3;linarith only[e8,g0,f0,un,ut,yn,cm,hmin,high.eq,I,D,F,J,M];linarith only[f0,g5,e9,un,ay,cm,hmin,ie,high.eq,I,D,F,o,c2];obtain M|M:=ubV hb0 (by omega) 8;obtain N|N:=ubS (ubj a) (by decide) 0;exact jLb fun A=>FQ.f2 Rc 0 ay o N;obtain Q|Q:=ubV htri (by decide) 1;obtain U|U:=step53 i 0;exact jLb fun A=>FQ.f5 UP 2 e8 lm o Q U;linarith only[e8,g5,e9,un,cm,hmin,lm,high.eq,I,D,F,o,N,U];linarith only[e8,g0,g2,g3,g5,e9,un,cm,hmin,D,M,N,Q];linarith only[e8,g6,f0,e9,un,ay,cm,hmin,lm,high.eq,high.w5,I,D,M]
    ·linarith only[e8,g0,g3,g5,un,ut,ay,cm,hmin,lm,la,high.eq,I,l]
  ·obtain K|K:=ubV hb0 (by omega) 2;linarith only[g1,e8,g0,g3,g5,e9,un,yn,hmin,hg,high.eq,I,a5,K];rcases h.bucket hg with D|⟨D,l⟩|⟨D,l⟩|⟨D,l⟩;linarith only[g1,e8,g0,f0,e9,un,yn,hmin,high.eq,high.w2,I,a5,K,D];linarith only[e8,g0,g3,g5,e9,un,ay,hmin,high.eq,high.w2,I,a5,D,l];linarith only[e8,g0,g3,g5,e9,un,ay,cm,hmin,high.eq,high.w2,I,a5,D];linarith only[e8,g0,g3,g5,e9,un,yn,cm,hmin,high.eq,high.w2,I,a5,l]
end ProximityPrize.SubmissionBinaryLower.ube.ubf
end ProofsBranchE256Cert0x66
