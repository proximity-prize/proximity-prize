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

section ProofsBranchE32Cert2x66
namespace ProximityPrize.SubmissionBinaryLower
private def Yo:FQ.R:=.le (.mul 32 QBs) XKw
private def Yr:FQ.R:=.le QJ Qa1
private def Ys:FQ.R:=.le Q3n (.mul 32 QgG)
private abbrev Jf:List FQ.C:=[⟨[Qjd,Vi,Qgx],[1,1,1]⟩,⟨[QbV,VaP,XF6],[1,1,1]⟩]
private theorem Y2:FQ.allOk 2 Jf=true:=by decide +kernel
private abbrev Jk:List FQ.C:=[⟨[.le W18 QI,Vcz,.le Q5 Wk5,.le (.mul 32 QZ5) ZUO],[2,2,2,1]⟩]
private theorem Y6:FQ.allOk 3 Jk=true:=by decide +kernel
private abbrev Jl:List FQ.C:=[⟨[Qc3,QnH,.le Q0e (.mul 32 Qn),Qdc,Q2R],[2,1,1,3,2]⟩,⟨[Qa,WP,Yr,Qgt,.le (.mul 2 Xgv) Qid],[2,1,3,1,3]⟩]
private theorem Jc:FQ.allOk 4 Jl=true:=by decide +kernel
private abbrev Jm:List FQ.C:=[⟨[Qc3,W0h,ZdH,ZdI,Q2R],[1,2,2,1,1]⟩,⟨[Qk,Xe,QLH,Qr,Yo],[2,2,2,2,1]⟩,⟨[Qk,Xe,QLH,Wbr,Yo],[2,2,2,2,1]⟩,⟨[Xe,QLH,Wbr,Qax,Yo],[2,2,2,(-2),1]⟩,⟨[Xe,QLH,XfE,Qax,Yo],[2,2,2,(-2),1]⟩]
private theorem YX:FQ.allOk 5 Jm=true:=by decide +kernel
private abbrev Jo:List FQ.C:=[⟨[Xo,Qk,Xe,Qw,QlY,ZQy,Xff],[5,3,3,3,1,(-4),6]⟩]
private theorem Jd:FQ.allOk 6 Jo=true:=by decide +kernel
private abbrev Jp:List FQ.C:=[⟨[Xo,Qi,QkY,Qhj,Qdm,W0y,Qgt,Xff],[80,24,7,(-3),3,(-34),12,51]⟩,⟨[Qk,Xe,Qew,QkY,Qhj,W0y,Yr,Qk9],[6,1,5,2,3,(-2),3,3]⟩,⟨[Qk,Xe,Qew,QkY,Qhj,W0y,Zuz,Vo0],[3,2,1,1,3,2,3,3]⟩,⟨[Xo,Xe,Qhj,Qdm,Qax,Vd,W0y,ZSw],[3,1,(-1),1,(-5),(-1),(-2),3]⟩]
private theorem Y3:FQ.allOk 7 Jp=true:=by decide +kernel
private abbrev Jq:List FQ.C:=[⟨[Qk,Qgw,Qtp,ZQF,WOM,.le XLR (.sub Zwz QF),.le QJ Wk5,.le (.mul 32 QZ5) WGG],[3,2,1,2,1,1,2,1]⟩]
private theorem YZ:FQ.allOk 8 Jq=true:=by decide +kernel
private abbrev Jr:List FQ.C:=[⟨[We,Qj,Qp,QM,Qk,QcZ,Q6i,Qmo,W1D,Zvk],[5,7,3,3,1,1,6,(-3),5,1]⟩,⟨[We,Qj,Qp,Qk,QcZ,Qmo,Vat,Wfg,.le WD Qkb,Ys],[5,7,3,1,1,(-3),(-6),3,5,1]⟩,⟨[We,Qj,Qk,QcZ,Qmo,Vat,Wfg,Wxq,Zwb,Zh],[2,11,3,3,(-2),(-4),1,1,6,7]⟩,⟨[We,Qj,Qk,QcZ,Qmo,Vat,Wxq,XM,.le QF W2j,Ys],[4,2,1,1,(-2),(-4),2,1,1,1]⟩]
private theorem Y0:FQ.allOk 9 Jr=true:=by decide +kernel
end ProximityPrize.SubmissionBinaryLower
namespace ProximityPrize.SubmissionBinaryLower.ube.ubf
set_option autoImplicit false
set_option maxHeartbeats 70000000
set_option maxRecDepth 7200
theorem uCrQ:EvenRules53 32 ⟨500000450,391308685,-499999900,193693297,154320520,-348013218,-195069341,20374585,36911204,50,0,5000000000,3476224,0,0,0,0⟩:=by
 constructor
 ·intro k r e w a H c b v i p T u h lev hb0 hz cost
  norm_num[ubJ] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have e2:=h.q.hc
  have e3:=h.q.hi
  have e4:=h.so
  have e5:=h.pay.pole.1
  have e6:=h.q.he.2
  have e7:=h.q.hv.1
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ez,ezr,erz,kz,kwz,az,ar⟩:=h.noG hz
  rcases cost with F|F|F;rcases h.ucJ with ⟨I,O⟩|⟨I,O⟩|⟨I,O,W,a1⟩|⟨I,O,W,a1⟩|⟨I,O,W,a1⟩|⟨I,O,W,a1⟩|⟨I,O,W,a1⟩;linarith only[e2,e3,e7,h.bi,e4,yn,ay,ezr,erz,az,F,I];obtain D|D:=step53 w 0;linarith only[e2,e3,e7,h.bi,e5,un,yn,ezr,kwz,F,D];obtain J|J:=h.byR74 0;linarith only[e2,e7,e4,e5,ut,ay,ez,erz,F,O,D,J];linarith only[e2,e6,e3,h.b0,e4,e5,ut,ay,ez,F,O,J];obtain D|D:=h.byR74 0;exact jLb fun A=>FQ.f5 YX 0 e6 F O W D;obtain J|J:=ubS (ubj a) (by decide) 1;linarith only[e2,e3,h.bi,e4,e5,ut,ay,ez,az,F,D,J];linarith only[e2,e6,e3,e7,h.b0,e4,e5,ut,F,D,J];obtain D|D:=h.byR74 0;exact jLb fun A=>FQ.f5 YX 0 e6 F O W D;obtain J|J:=ubS (ubj a) (by decide) 1;linarith only[e2,e3,h.bi,e4,e5,ut,ay,ez,az,F,D,J];linarith only[e2,e6,e3,e7,h.b0,e4,e5,ut,F,D,J];obtain D|D:=h.byR74 0;exact jLb fun A=>FQ.f5 YX 0 e6 F O W D;obtain J|J:=ubS (ubj a) (by decide) 1;linarith only[e2,e3,h.bi,e4,e5,ut,ay,ez,az,F,D,J];linarith only[e2,e6,e3,e7,h.b0,e4,e5,ut,F,D,J];obtain D|D:=h.byR74 0;exact jLb fun A=>FQ.f5 YX 0 e6 F O W D;obtain J|J:=ubS (ubj a) (by decide) 1;linarith only[e2,e3,h.bi,e4,e5,ut,ay,ez,az,F,D,J];linarith only[e2,e6,e3,e7,h.b0,e4,e5,ut,F,D,J];obtain D|D:=h.byR74 0;exact jLb fun A=>FQ.f5 YX 0 e6 F O W D;obtain J|J:=ubS (ubj a) (by decide) 1;linarith only[e2,e3,h.bi,e4,e5,ut,ay,ez,az,F,D,J];linarith only[e2,e6,e3,e7,h.b0,e4,e5,ut,F,D,J];linarith only[e2,h.q.he.1,e3,e7,h.bi,un,ut,yn,ay,erz,az,F];linarith only[e2,e6,e3,e7,h.bi,e4,un,ut,yn,kz,F]
 ·intro k r e w a H G c b v i p T u h lev hb0 hg ie hw
  norm_num[ubJ] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have e2:=h.q.hc
  have e3:=h.q.he.2
  have e4:=h.bi
  have e5:=h.q.hi
  have e7:=h.q.hv.1
  have e9:=h.q.hv.2
  have f0:=h.pay.pole.1
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain F|F:=step53 k 2;rcases h.vCases with I|⟨I,O,W,a1,c3,b2⟩;obtain D|D:=step53 k 0;obtain J|J:=step53 i 0;obtain K|K:=ubV hb0 (by decide) (-1);linarith only[e2,e3,e5,h.q.hK,e4,h.so,un,ut,yn,hg,I,K];linarith only[e2,e7,h.b0,h.so,un,ut,ue,yn,hg,D,J,K];obtain K|K:=ubV hb0 (by decide) 0;obtain N|N:=step53 k (-1);linarith only[e2,e3,e7,e9,h.b0,h.so,re,un,ut,yn,hg,N];linarith only[e2,e3,e4,h.so,un,ut,yn,hg,I,J,K,N];exact jLb fun A=>FQ.f5 YX 1 e7 e9 hw D K;obtain J|J:=h.byR74 0;obtain K|K:=ubV hb0 (by decide) 0;linarith only[e2,e3,e5,e4,un,ut,yn,hg,I,D,J,K];exact jLb fun A=>FQ.f5 YX 2 e7 e9 hw F K;obtain K|K:=step53 k 1;obtain N|N:=step53 w 3;linarith only[e2,e3,e7,h.b0,h.so,un,ut,yn,hg,J,K,N];linarith only[e2,e3,h.b0,h.so,un,ut,yn,hg,hw,I,K,N];obtain N|N:=h.byR74 1;linarith only[e2,e3,e5,e4,un,ut,yn,hg,hw,I,K,N];linarith only[e2,e3,e7,h.b0,h.so,un,ut,yn,hg,hw,F,N];obtain D|D:=ubV hb0 (by decide) 0;obtain J|J:=step53 w (-1);obtain K|K:=step53 k 1;linarith only[e2,e3,e5,e4,f0,yn,hg,I,W,a1,b2,K];linarith only[e2,e3,e5,e4,f0,yn,hg,I,W,b2,J,K];obtain K|K:=h.byR74 0;exact jLb fun A=>FQ.f4 Jc 0 e3 a1 D J K;linarith only[e2,e3,e9,h.b0,h.so,f0,yn,hg,F,I,b2,K];exact jLb fun A=>FQ.f5 YX 3 e9 hw F I D;obtain I|I:=h.byR74 0;obtain D|D:=ubV hb0 (by decide) 0;linarith only[e2,e3,e5,e4,un,ut,uv,yn,hg,F,I,D];linarith only[e2,e3,e5,e4,un,ut,uv,yn,hg,hw,I,D];obtain D|D:=step53 k 3;rcases h.vCases with J|⟨J,a7,b6,c7,e0,d6⟩;linarith only[e2,e3,e5,e4,h.so,un,ut,yn,hg,hw,F,J];obtain K|K:=ubV hb0 (by decide) 0;linarith only[e2,e3,e5,e4,f0,yn,hg,F,J,c7,d6,K];exact jLb fun A=>FQ.f5 YX 4 e9 hw D J K;obtain J|J:=h.byR74 1;obtain K|K:=ubV hb0 (by decide) 0;linarith only[e2,e3,e5,e4,un,ut,uv,yn,hg,D,J,K];linarith only[e2,e3,e5,e4,un,ut,uv,yn,hg,hw,J,K];obtain K|K:=step53 k 4;rcases h.vCases with N|⟨N,c0,c8,c6,d2,d4⟩;linarith only[e2,e3,e5,e4,h.so,un,ut,yn,hg,hw,D,N];linarith only[e2,e3,e5,e4,f0,yn,hg,J,K,N,c6,d4];obtain N|N:=h.byR74 2;linarith only[e2,e3,e5,e4,un,ut,uv,yn,hg,hw,K,N];linarith only[e2,e3,e5,e4,h.so,un,ut,uv,yn,hg,hw,N]
 ·intro k r e w a H G c b v i p T u h lev hb0 high
  norm_num[ubJ] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have e2:=h.q.he.2
  have e3:=h.so
  have e4:=h.q.hi
  have e5:=h.q.hv.1
  have e6:=h.bi
  have e7:=h.pay.pole.1
  have e8:=h.b0
  have e9:=h.q.hv.2
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have hg:=high.hi
  have ie:=high.src
  have hw:r+1≤w:=high.hw
  obtain ⟨lm,la,lb⟩:=h.peak high.toHigh53
  rcases h.vCases with F|⟨F,a0,a8,c4,c9,c2⟩;obtain I|I:=h.byR74 10;obtain D|D:=ubV hb0 (by decide) 2;exact jLb fun A=>FQ.f9 Y0 0 e2 e5 e9 h.q.ha e8 e3 hg high.eq I D;linarith only[e2,e5,h.q.ha,e6,un,ut,yn,cm,hg,lm,high.w2,I,D];rcases h.bucket hg with D|⟨D,l⟩|⟨D,l⟩|⟨D,l⟩;obtain J|J:=ubV hb0 (by decide) 2;obtain K|K:=h.byR74 12;linarith only[h.q.hc,e2,e5,h.q.ha,e8,e3,un,ut,yn,hg,high.eq,J,K];linarith only[h.q.hc,e2,e4,e8,e3,un,ut,ay,high.eq,F,D,J,K];linarith only[h.q.hc,e2,e4,e6,un,ut,ay,high.eq,high.w5,F,I,D,J];linarith only[e2,e4,e8,e3,un,ut,yn,lm,la,high.eq,F,D,l];obtain J|J:=step53 r 64;rcases h.ubv high.toHigh53 with ⟨K,a3⟩|⟨K,a3,b4,c1⟩|⟨K,a3,b4,c1⟩|⟨K,a3,b4,c1,d0⟩|⟨K,a3,b4,c1,d0⟩;linarith only[e2,e8,e3,av,yn,lm,la,high.eq,F,D,l,J,K];obtain N|N:=h.byR74 31;exact jLb fun A=>FQ.f6 Jd 0 e2 e5 e9 h.q.ha lm D N;linarith only[e5,e8,e7,ut,yn,ie,lm,la,high.w2,D,l,J,N];obtain N|N:=h.byR74 31;exact jLb fun A=>FQ.f7 Y3 0 e2 h.q.ha lm high.eq high.w2 D a3 N;exact jLb fun A=>FQ.f4 Jc 1 e4 F J a3 N;exact jLb fun A=>FQ.f7 Y3 1 e5 e9 ie lm high.eq D J a3;exact jLb fun A=>FQ.f7 Y3 1 e5 e9 ie lm high.eq D J a3;rcases h.ueM high.toHigh53 with ⟨K,a3⟩|K|⟨K,a3,b4,c1⟩|⟨K,a3,b4,c1⟩;linarith only[e2,e4,e6,e3,av,ay,lm,high.eq,F,D,l,J,K];obtain N|N:=ubV hb0 (by decide) 7;linarith only[e2,e4,e5,e8,e3,un,ut,yn,la,high.eq,D,l,N];linarith only[e2,e4,e6,un,ut,yn,high.eq,F,D,l,J,K,N];obtain N|N:=ubS (ubj a) (by decide) 0;exact jLb fun A=>FQ.f2 Y2 0 ay a3 N;obtain U|U:=h.byR74 32;obtain Q|Q:=step53 k 63;obtain S|S:=ubV hb0 (by decide) 7;exact jLb fun A=>FQ.f9 Y0 1 e2 e5 e9 e8 e3 high.eq D a3 U S;exact jLb fun A=>FQ.f8 YZ 0 e5 ie high.eq D J b4 Q S;linarith only[e2,e6,e7,ut,high.eq,F,D,l,a3,b4,N,U,Q];linarith only[e2,e4,e6,e3,e7,ut,ay,high.eq,F,D,l,b4,U];obtain N|N:=ubS (ubj a) (by decide) 0;exact jLb fun A=>FQ.f2 Y2 0 ay a3 N;obtain U|U:=step53 k 64;obtain Q|Q:=step53 i 0;exact jLb fun A=>FQ.f9 Y0 2 e2 e5 e8 e3 high.eq D a3 b4 U Q;obtain S|S:=step53 w 129;obtain V|V:=step53 k 63;obtain a6|a6:=ubV hb0 (by decide) 7;exact jLb fun A=>FQ.f9 Y0 3 e2 e5 e8 e3 high.eq D b4 Q S a6;exact jLb fun A=>FQ.f3 Y6 0 J S V a6;linarith only[e2,e6,e7,ut,F,D,l,J,N,Q,S,V];obtain V|V:=step53 r 65;exact jLb fun A=>FQ.f7 Y3 2 e5 e9 ie lm high.eq D S V;obtain a6|a6:=h.byR74 32;exact jLb fun A=>FQ.f2 Y2 1 e2 V a6;linarith only[e2,e5,e9,e8,e3,e7,ut,ay,high.eq,D,l,U,a6];obtain Q|Q:=h.byR74 32;obtain S|S:=step53 b 0;linarith only[e2,e7,ut,lm,high.eq,F,D,l,a3,N,U,Q,S];linarith only[e2,e6,e7,ut,lm,high.eq,F,D,l,N,U,Q,S];obtain S|S:=step53 w 130;linarith only[e2,e4,e6,e7,ut,ay,high.eq,F,D,l,U,Q,S];linarith only[e2,e6,e3,e7,ut,ay,high.eq,high.w5,F,D,l,U,S];linarith only[e2,e4,e8,e3,un,ut,yn,cm,lm,la,high.eq,F,l];obtain I|I:=ubV hb0 (by decide) 2;linarith only[e2,e4,e8,e3,e7,yn,cm,hg,high.eq,F,a0,c2,I];rcases h.bucket hg with D|⟨D,l⟩|⟨D,l⟩|⟨D,l⟩;linarith only[h.q.hc,e2,e4,e6,e7,yn,high.eq,high.w2,F,a0,c2,I,D];linarith only[e2,e4,e6,e3,e7,yn,high.eq,high.w2,F,a0,c2,D,l];obtain J|J:=h.byR74 32;exact jLb fun A=>FQ.f7 Y3 3 e2 e9 high.eq high.w2 F a0 D J;linarith only[e2,e4,e6,e3,e7,yn,high.eq,F,a0,c2,D,l,J];linarith only[e2,e4,e6,e3,e7,yn,cm,high.eq,high.w2,F,a0,c2,l]
end ProximityPrize.SubmissionBinaryLower.ube.ubf
end ProofsBranchE32Cert2x66
