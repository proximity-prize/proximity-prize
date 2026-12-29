import Mathlib.Tactic.Linarith
import ProximityPrize.SubmissionBinaryLower.FarkasCore
import ProximityPrize.SubmissionBinaryLower.Extra53
import ProximityPrize.SubmissionBinaryLower.AffineZero68
import ProximityPrize.SubmissionBinaryLower.Rates85CompatibleRows67
import ProximityPrize.SubmissionBinaryLower.Rates85EdgePrice70
import ProximityPrize.SubmissionBinaryLower.Rates85Ledger65_s4_joint_01
import ProximityPrize.SubmissionBinaryLower.Rates85LongDueShort70
import ProximityPrize.SubmissionBinaryLower.Rates85MoreEdge72row1_72315
import ProximityPrize.SubmissionBinaryLower.Rates85MoreEdge72row2_72046
import ProximityPrize.SubmissionBinaryLower.Rates85PayCore85
import ProximityPrize.SubmissionBinaryLower.Rates85TZThree66
set_option Elab.async false
set_option linter.all false
noncomputable section
section
set_option maxHeartbeats 70000000
set_option maxRecDepth 6800
namespace ProximityPrize.SubmissionBinaryLower
open AP73
@[reducible] private noncomputable def c6:List FQ.C:=[pc73 [jjK,xKc] [1,1],pc73 [jQN,Ie,xrd] [4,1,1],pc73 [jQN,Ie,xrf] [4,1,1],pc73 [jQN,Ie,xrj] [4,1,1],pc73 [jL1,GJ,CQ,AH,A7,A4,A0,jEo,jwA,AY] [1,-6,2,6,2,14,6,12,10,10],pc73 [jL1,GJ,CQ,Kb,A7,A4,A0,jEo,jwB,jwC] [1,-6,2,6,2,14,6,12,6,16],pc73 [xKg,jCv,Jb,jCw,jcA,jwD,N3] [1,-6,-6,2,12,10,10],pc73 [xyN,KI,CE,A7,AJ,xyO,Ci] [-4,1,3,3,3,6,5],pc73 [Ke,xyP,Rf,CE,Jc,A7,xyQ,wFv] [12,8,4,8,4,12,3,12],pc73 [xyN,KI,CE,A7,WC,jjz,Ci] [-4,1,3,3,3,6,5],pc73 [Ke,xyP,Rf,SW,xyQ,Cc,C2,wFx] [36,24,12,4,9,28,4,36],pc73 [xyR,D1,Cd,AH,A7,A4,AX,XN,xyS] [1,-6,2,6,2,14,6,12,10],pc73 [xyT,GJ,CQ,Kb,A7,A4,ZO,jEo,xyU,xyV] [1,-6,2,6,2,14,6,12,6,16],pc73 [jL1,GJ,CQ,Kb,A7,A4,ZO,jEo,jk2,AP] [-1,-4,8,24,8,56,4,8,20,24],pc73 [xyW,Up,xyX,jD6,jk3,xyY] [1,-4,4,4,8,8],pc73 [xyZ,xLf,xya,A2,ZL,AF,xyb,xLg,xyc,xyd,xLh] [-10,60,120,48,2,105,100,1,4,1,55],pc73 [xye,jEu,xyf,jjj,QH,A7,AF,jL9,jQb,xyg,xyh,xyi] [-139,316,584,92,292,292,16,80,8,32,236,8]]
private theorem k6:FQ.allOk 11 c6=true:=by decide +kernel
end ProximityPrize.SubmissionBinaryLower
end
namespace ProximityPrize.SubmissionBinaryLower.ube.ubf
open FQ
set_option autoImplicit false
set_option maxHeartbeats 70000000
set_option maxRecDepth 7200
theorem uBX4:MixRules62 .psi 512 ⟨1640378946,1206922565,-1733098001,337863939,1035582910,-1373430849,-252113106,0,27831230,5000,27906776,41546485,-559187399,100,56034455,0,4790453⟩ 48656917:=by
 constructor
 ·intro k r e w a H c b v i p T u z L xT yT yW h lev hb0 hz cost mix
  norm_num[ubJ] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  apply Int.not_lt.mp
  intro ζ
  have A:=h.q.hv.1
  have B:=h.q.hc
  have C:=h.q.hL
  have F:=h.q.hr
  have P:=h.limit
  have Q:=h.q.hv.2
  have R:=h.bi
  have S:=h.q.he.1
  have U:=h.cz
  have d:=h.pay.pole.1
  have l:=h.q.he.2
  have m:=h.q.hi
  have y:=hz.hw
  have A1:=h.pay.floor
  have A2:=h.pay.pos
  obtain ⟨ez,ezr,erz,kz,kwz,az,ar⟩:=h.noG hz
  simp only[Zero,ubq,psiSpec] at mix
  change Zero45 _ _ _ _ _ at cost
  rcases cost with ⟨E,M,A9,A5⟩|⟨E,M⟩|⟨E,M⟩|⟨E,M⟩|⟨E,M⟩
  ·rcases uqn (mix) E (by decide) with ⟨j,A0,A3,A4⟩|⟨j,A0,A3,A4,A6⟩;linarith only[E,ezr,erz,ue,kwz,m,d,U,M,A5,A4,un,B,A2,R,ζ];linarith only[E,ezr,erz,ue,kwz,m,d,M,A5,un,B,A2,A4,A6,R,ζ]
  ·rcases h.noGPay with j|⟨j,A0⟩|j
   ·linarith only[E,j,h.so,Q,h.b0,A,S,az,y]
   ·rcases h.cash67 with J|⟨J,f⟩;linarith only[j,J];rcases uhz (mix) E (by decide) with ⟨g,G⟩|⟨g,G,s⟩;obtain V|V:=h.byT74 258;linarith only[E,A1,ezr,erz,C,U,h.q.ha,A,F,B,G,M,f,V,R,y,ζ];linarith only[E,A1,ezr,ez,erz,C,U,h.q.ha,A,F,B,G,M,V,R,y,ζ];linarith only[E,A1,ezr,Q,av,erz,C,A,F,S,B,G,M,s,f,R,ζ]
   ·rcases h.ucJ with ⟨J,f⟩|⟨J,f⟩|⟨J,f,n,W⟩|⟨J,f,n,W⟩|⟨J,f,n,W⟩|⟨J,f,n,W⟩|⟨J,f,n,W⟩
    ·rcases h.cash67 with g|⟨g,G⟩;linarith only[J,g];rcases uhz (mix) E (by decide) with ⟨V,t⟩|⟨V,t,A7⟩;linarith only[E,ezr,ez,erz,C,U,A,F,B,t,M,G,j,az,R,y,ζ];linarith only[E,ezr,ez,erz,C,A,F,B,t,M,A7,G,j,az,R,y,ζ]
    ·rcases uhz (mix) E (by decide) with ⟨g,G⟩|⟨g,G,s⟩;linarith only[E,ezr,ez,C,m,d,U,un,B,G,M,j,R,P,f,l,ζ];linarith only[E,ezr,ez,C,m,d,un,B,G,M,s,j,R,P,f,l,ζ]
    ·rcases uhz (mix) E (by decide) with ⟨g,G⟩|⟨g,G,s⟩;rcases h.ucM with V|V|V|V|⟨V,t⟩|V|V|V;linarith only[V,J];linarith only[f,V];linarith only[E,ez,n,erz,C,U,A,F,B,G,M,ut,W,R,J,V,ζ];linarith only[E,ez,erz,C,V,U,A,F,S,B,G,M,ut,R,J,P,ζ];linarith only[E,Q,erz,C,t,U,A,F,B,G,M,ut,R,J,P,re,ζ];linarith only[E,Q,n,erz,C,V,U,A,F,S,B,G,M,ut,R,J,ζ];linarith only[E,Q,erz,C,V,U,A,F,B,G,M,ut,R,J,P,re,ζ];linarith only[E,Q,erz,C,V,U,A,F,S,B,G,M,ut,R,J,P,ζ];linarith only[E,Q,erz,C,A,F,S,B,G,M,s,ut,W,R,J,P,ζ]
    ·rcases uhz (mix) E (by decide) with ⟨g,G⟩|⟨g,G,s⟩;rcases h.zero66 with V|V|V|V;linarith only[V,J];linarith only[f,V];rcases h.ucM with D|D|D|D|⟨D,o⟩|D|D|D;linarith only[D,J];linarith only[f,D];rcases h.zero67 with x|x|x|⟨x,A8⟩|x|x|x;linarith only[x,J];linarith only[f,x];linarith only[E,ezr,erz,C,x,U,F,B,G,M,ut,W,R,J,D,V,ζ];linarith only[E,ezr,erz,C,A8,U,F,B,G,M,ut,W,R,J,D,V,ζ];linarith only[E,ezr,erz,C,x,U,F,B,G,M,ut,W,R,J,D,V,ζ];linarith only[E,ezr,erz,C,x,U,F,B,G,M,ut,W,R,J,D,V,ζ];linarith only[E,ezr,erz,C,x,U,F,B,G,M,ut,W,R,J,D,V,ζ];linarith only[E,Q,erz,C,D,U,A,F,S,B,G,M,ut,R,J,P,ζ];linarith only[E,Q,erz,C,o,D,U,F,B,G,M,ut,R,J,P,V,ζ];linarith only[E,Q,erz,C,D,U,A,F,B,G,M,ut,W,R,J,V,ζ];linarith only[E,Q,erz,C,D,U,A,F,B,G,M,ut,R,J,P,V,ζ];linarith only[E,Q,erz,C,D,U,A,F,S,B,G,M,ut,R,J,P,ζ];linarith only[E,ezr,erz,C,m,d,U,A,un,B,G,M,W,R,V,l,ζ];linarith only[E,ezr,ez,erz,C,d,A,un,B,G,M,s,W,R,P,l,ζ]
    ·rcases uhz (mix) E (by decide) with ⟨g,G⟩|⟨g,G,s⟩;linarith only[E,ez,Q,n,erz,C,U,A,F,B,G,M,ut,W,R,J,ζ];linarith only[E,ez,Q,n,erz,C,A,F,B,G,M,s,ut,W,R,J,ζ]
    ·rcases uhz (mix) E (by decide) with ⟨g,G⟩|⟨g,G,s⟩;rcases h.zero67 with V|V|V|⟨V,t⟩|V|V|V;linarith only[V,J];linarith only[f,V];rcases h.ucM with D|D|D|D|⟨D,o⟩|D|D|D;linarith only[D,J];linarith only[f,D];linarith only[E,erz,C,V,U,A,F,S,B,G,M,ut,W,R,J,D,ζ];linarith only[E,Q,erz,C,D,U,A,F,S,B,G,M,ut,R,J,P,ζ];linarith only[E,ez,erz,C,o,U,A,F,S,B,G,M,ut,R,J,P,ζ];linarith only[E,ez,erz,C,D,U,A,F,S,B,G,M,ut,W,R,J,ζ];linarith only[E,ez,erz,C,D,U,A,F,S,B,G,M,ut,R,J,P,ζ];linarith only[E,ez,erz,C,D,U,A,F,S,B,G,M,ut,R,J,P,ζ];rcases h.ucM with D|D|D|D|⟨D,o⟩|D|D|D;linarith only[D,J];linarith only[f,D];linarith only[E,ezr,erz,C,t,V,U,F,B,G,M,ut,R,J,D,re,ζ];linarith only[E,ez,erz,C,D,U,A,F,S,B,G,M,ut,R,J,P,ζ];linarith only[E,ez,Q,erz,C,o,U,A,F,B,G,M,ut,R,J,P,ζ];linarith only[E,Q,erz,C,D,U,A,F,S,B,G,M,ut,W,R,J,ζ];linarith only[E,ez,Q,erz,C,D,U,A,F,B,G,M,ut,R,J,P,ζ];linarith only[E,Q,erz,C,D,U,A,F,S,B,G,M,ut,R,J,P,ζ];linarith only[E,Q,erz,C,V,U,A,F,B,G,M,ut,W,R,J,y,ζ];rcases h.ucM with D|D|D|D|⟨D,o⟩|D|D|D;linarith only[D,J];linarith only[f,D];linarith only[E,ezr,erz,C,V,U,F,B,G,M,ut,W,R,J,D,re,ζ];linarith only[E,ez,erz,C,D,U,A,F,S,B,G,M,ut,R,J,P,ζ];linarith only[E,ez,Q,erz,C,o,U,A,F,B,G,M,ut,R,J,P,ζ];linarith only[E,Q,erz,C,D,U,A,F,B,G,M,ut,W,R,J,y,ζ];linarith only[E,ez,Q,erz,C,D,U,A,F,B,G,M,ut,R,J,P,ζ];linarith only[E,Q,erz,C,D,U,A,F,S,B,G,M,ut,R,J,P,ζ];rcases h.ucM with D|D|D|D|⟨D,o⟩|D|D|D;linarith only[D,J];linarith only[f,D];linarith only[E,ezr,erz,C,V,U,F,B,G,M,ut,W,R,J,D,re,ζ];linarith only[E,ez,erz,C,D,U,A,F,S,B,G,M,ut,R,J,P,ζ];linarith only[E,ez,Q,erz,C,o,U,A,F,B,G,M,ut,R,J,P,ζ];linarith only[E,Q,erz,C,D,U,A,F,S,B,G,M,ut,W,R,J,ζ];linarith only[E,ez,Q,erz,C,D,U,A,F,B,G,M,ut,R,J,P,ζ];linarith only[E,Q,erz,C,D,U,A,F,S,B,G,M,ut,R,J,P,ζ];linarith only[E,ezr,ez,C,m,d,un,B,G,M,s,j,W,R,P,l,ζ]
    ·rcases uhz (mix) E (by decide) with ⟨g,G⟩|⟨g,G,s⟩;rcases h.zero67 with V|V|V|⟨V,t⟩|V|V|V;linarith only[V,J];linarith only[f,V];rcases h.ucM with D|D|D|D|⟨D,o⟩|D|D|D;linarith only[D,J];linarith only[f,D];linarith only[E,erz,C,V,U,A,F,S,B,G,M,ut,W,R,J,D,ζ];linarith only[E,Q,erz,C,D,U,A,F,S,B,G,M,ut,R,J,P,ζ];linarith only[E,ez,erz,C,o,U,A,F,S,B,G,M,ut,R,J,P,ζ];linarith only[E,ez,erz,C,D,U,A,F,S,B,G,M,ut,W,R,J,ζ];linarith only[E,ez,erz,C,D,U,A,F,S,B,G,M,ut,R,J,P,ζ];linarith only[E,ez,erz,C,D,U,A,F,S,B,G,M,ut,R,J,P,ζ];rcases h.ucM with D|D|D|D|⟨D,o⟩|D|D|D;linarith only[D,J];linarith only[f,D];linarith only[E,ezr,erz,C,t,U,F,B,G,M,ut,W,R,J,D,re,ζ];linarith only[E,ez,erz,C,D,U,A,F,S,B,G,M,ut,R,J,P,ζ];linarith only[E,ez,Q,erz,C,o,U,A,F,B,G,M,ut,R,J,P,ζ];linarith only[E,Q,erz,C,D,U,A,F,S,B,G,M,ut,W,R,J,ζ];linarith only[E,ez,Q,erz,C,D,U,A,F,B,G,M,ut,R,J,P,ζ];linarith only[E,Q,erz,C,D,U,A,F,S,B,G,M,ut,R,J,P,ζ];linarith only[E,Q,erz,C,V,U,A,F,S,B,G,M,ut,W,R,J,ζ];rcases h.ucM with D|D|D|D|⟨D,o⟩|D|D|D;linarith only[D,J];linarith only[f,D];linarith only[E,ezr,erz,C,V,U,F,B,G,M,ut,W,R,J,D,re,ζ];linarith only[E,ez,erz,C,D,U,A,F,S,B,G,M,ut,R,J,P,ζ];linarith only[E,ez,Q,erz,C,o,U,A,F,B,G,M,ut,R,J,P,ζ];linarith only[E,Q,erz,C,D,U,A,F,S,B,G,M,ut,W,R,J,ζ];linarith only[E,ez,Q,erz,C,D,U,A,F,B,G,M,ut,R,J,P,ζ];linarith only[E,Q,erz,C,D,U,A,F,S,B,G,M,ut,R,J,P,ζ];rcases h.ucM with D|D|D|D|⟨D,o⟩|D|D|D;linarith only[D,J];linarith only[f,D];linarith only[E,ezr,erz,C,V,U,F,B,G,M,ut,W,R,J,D,re,ζ];linarith only[E,ez,erz,C,D,U,A,F,S,B,G,M,ut,R,J,P,ζ];linarith only[E,ez,Q,erz,C,o,U,A,F,B,G,M,ut,R,J,P,ζ];linarith only[E,Q,erz,C,D,U,A,F,S,B,G,M,ut,W,R,J,ζ];linarith only[E,ez,Q,erz,C,D,U,A,F,B,G,M,ut,R,J,P,ζ];linarith only[E,Q,erz,C,D,U,A,F,S,B,G,M,ut,R,J,P,ζ];linarith only[E,ezr,ez,erz,C,m,d,un,B,G,M,s,W,R,P,l,ζ]
  ·rcases h.noGPay with j|⟨j,A0⟩|j
   ·linarith only[E,j,h.so,Q,h.b0,A,S,az,y]
   ·rcases h.cash67 with J|⟨J,f⟩
    ·linarith only[j,J]
    ·obtain ⟨g,G⟩:=ugc (mix) E (by decide)
     linarith only[E,A1,ezr,ez,av,erz,C,U,A,F,S,B,G,M,f,R,ζ]
   ·rcases h.ucJ with ⟨J,f⟩|⟨J,f⟩|⟨J,f,n,W⟩|⟨J,f,n,W⟩|⟨J,f,n,W⟩|⟨J,f,n,W⟩|⟨J,f,n,W⟩
    ·rcases h.cash67 with g|⟨g,G⟩
     ·linarith only[J,g]
     ·obtain ⟨V,t⟩:=ugc (mix) E (by decide)
      linarith only[E,ezr,ez,erz,C,U,A,F,B,t,M,G,j,az,R,y,ζ]
    ·obtain ⟨g,G⟩:=ugc (mix) E (by decide)
     linarith only[E,ezr,ez,C,m,d,U,un,B,G,M,j,R,P,f,l,ζ]
    ·obtain ⟨g,G⟩:=ugc (mix) E (by decide)
     linarith only[E,Q,erz,C,U,A,F,S,B,G,M,ut,W,R,J,P,ζ]
    ·obtain ⟨g,G⟩:=ugc (mix) E (by decide)
     linarith only[E,ezr,ez,erz,C,d,U,A,un,B,G,M,W,R,P,l,ζ]
    ·obtain ⟨g,G⟩:=ugc (mix) E (by decide)
     linarith only[E,ez,Q,n,erz,C,U,A,F,B,G,M,ut,W,R,J,ζ]
    ·obtain ⟨g,G⟩:=ugc (mix) E (by decide)
     linarith only[E,ezr,ez,C,m,d,U,un,B,G,M,j,W,R,P,l,ζ]
    ·obtain ⟨g,G⟩:=ugc (mix) E (by decide)
     linarith only[E,ezr,ez,erz,C,m,d,U,un,B,G,M,W,R,P,l,ζ]
  ·rcases h.noGPay with j|⟨j,A0⟩|j
   ·linarith only[j,h.so,Q,h.b0,A,S,E,az,y]
   ·rcases h.cash67 with J|⟨J,f⟩
    ·linarith only[j,J]
    ·obtain ⟨g,G⟩:=ugT (mix) E (by decide)
     linarith only[A1,ezr,ez,erz,C,U,h.q.ha,A,F,B,M,G,E,f,R,y,ζ]
   ·rcases h.ucJ with ⟨J,f⟩|⟨J,f⟩|⟨J,f,n,W⟩|⟨J,f,n,W⟩|⟨J,f,n,W⟩|⟨J,f,n,W⟩|⟨J,f,n,W⟩
    ·rcases h.cash67 with g|⟨g,G⟩
     ·linarith only[J,g]
     ·obtain ⟨V,t⟩:=ugT (mix) E (by decide)
      linarith only[ezr,ez,erz,C,U,A,F,B,M,t,E,G,j,az,R,y,ζ]
    ·obtain ⟨g,G⟩:=ugT (mix) E (by decide)
     linarith only[ezr,ez,C,m,d,U,un,B,M,G,E,j,R,P,f,l,ζ]
    ·obtain ⟨g,G⟩:=ugT (mix) E (by decide)
     linarith only[Q,erz,C,U,A,F,S,B,M,G,ut,E,W,R,J,P,ζ]
    ·obtain ⟨g,G⟩:=ugT (mix) E (by decide)
     linarith only[ezr,ez,erz,C,d,U,A,un,B,M,G,E,W,R,P,l,ζ]
    ·obtain ⟨g,G⟩:=ugT (mix) E (by decide)
     linarith only[ez,Q,n,erz,C,U,A,F,B,M,G,ut,E,W,R,J,ζ]
    ·obtain ⟨g,G⟩:=ugT (mix) E (by decide)
     linarith only[ezr,ez,C,m,d,U,un,B,M,G,E,j,W,R,P,l,ζ]
    ·obtain ⟨g,G⟩:=ugT (mix) E (by decide)
     linarith only[ezr,ez,erz,C,m,d,U,un,B,M,G,E,W,R,P,l,ζ]
  ·rcases uqo (mix) E (by decide) with ⟨j,A0,A3⟩|⟨j,A0,A3⟩|⟨j,A0⟩;linarith only[ez,uv,C,kwz,m,U,B,A2,A3,kz,ut,M,E,R,uk,ζ];linarith only[ez,uv,C,kwz,m,B,A2,A0,A3,kz,ut,M,E,R,uk,ζ];linarith only[ez,A0,uv,C,kwz,m,U,B,A2,kz,ut,M,j,R,uk,ζ]

 ·intro k r e w a H G c b v i p T u z L xT yT yW h lev hb0 hg ie hw hf hp cost mix
  norm_num[ubJ] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  apply Int.not_lt.mp
  intro ζ
  have A:=h.pay.pole.1
  have C:=h.q.he.2
  have D:=h.pay.pos
  have F:=h.q.hL
  have Q:=h.q.hv.2
  have V:=h.q.hi
  have W:=h.cz
  have d:=h.bi
  have f:=h.so
  have g:=h.q.hv.1
  have t:=h.q.ha
  have x:=h.pay.floor
  obtain ⟨ef,gr,her,lf⟩:=h.outside hg hw hf
  simp only[ubq,psiSpec] at mix
  obtain ⟨cost,more⟩:=cost
  rcases cost with ⟨B,M⟩|⟨B,M⟩|⟨B,M,o⟩|⟨B,M,o⟩|⟨B,M⟩
  ·rcases hf with E|E;rcases ulh (ucN mix hp) B (by decide) with ⟨J,U⟩|⟨J,U,j⟩;linarith only[M,U,f,Q,uv,F,V,A,W,D,hg,E,cm,d,uk,C,ζ];linarith only[M,f,Q,uv,F,J,A,W,D,hg,j,ut,E,cm,d,C,ζ];rcases ulh (ucN mix hp) B (by decide) with ⟨J,U⟩|⟨J,U,j⟩;linarith only[M,U,E,f,av,F,V,A,W,g,un,D,hg,B,cm,d,C,ζ];linarith only[M,E,f,av,F,V,A,W,t,g,D,hg,j,B,cm,d,C,ζ]
  ·rcases hf with E|E
   ·rcases h.far1 hg more B with J|J
    ·obtain ⟨P,R,s⟩:=uet (ucN mix hp) B (by decide)
     linarith only[B,f,Q,uv,F,A,W,D,hg,M,s,ut,E,cm,d,C,ζ]
    ·rcases h.bucket hg with P|⟨P,R⟩|⟨P,R⟩|⟨P,R⟩
     ·linarith only[P,J]
     ·obtain ⟨l,m,S⟩:=uet (ucN mix hp) B (by decide)
      linarith only[B,R,f,Q,uv,F,A,W,D,M,S,J,ut,E,d,C,ζ]
     ·obtain ⟨l,m,S⟩:=uet (ucN mix hp) B (by decide)
      linarith only[B,P,f,Q,uv,F,A,W,D,M,S,R,ut,E,d,C,ζ]
     ·obtain ⟨l,m,S⟩:=uet (ucN mix hp) B (by decide)
      linarith only[B,f,ie,uv,F,A,W,D,M,S,ut,P,R,E,d,C,ζ]
   ·rcases h.far1 hg more B with J|J
    ·obtain ⟨P,R,s⟩:=uet (ucN mix hp) B (by decide)
     linarith only[B,E,f,av,F,V,A,W,t,g,D,hg,M,s,cm,d,C,ζ]
    ·rcases h.bucket hg with P|⟨P,R⟩|⟨P,R⟩|⟨P,R⟩
     ·linarith only[P,J]
     ·obtain ⟨l,m,S⟩:=uet (ucN mix hp) B (by decide)
      linarith only[B,R,E,f,av,F,V,A,W,t,g,D,M,S,J,d,C,ζ]
     ·obtain ⟨l,m,S⟩:=uet (ucN mix hp) B (by decide)
      linarith only[B,P,E,f,av,F,V,A,W,t,g,D,M,S,R,d,C,ζ]
     ·obtain ⟨l,m,S⟩:=uet (ucN mix hp) B (by decide)
      linarith only[B,E,f,av,F,V,A,W,t,g,D,M,S,P,R,d,C,ζ]
  ·rcases id hp with E|⟨E,n⟩|E;linarith only[B,E];rcases umh (ucN mix hp) B (by decide) with ⟨J,U,j⟩|⟨J,U⟩;linarith only[her,f,Q,uv,V,A,W,n,D,j,B,o,cm,d,gr,C,ζ];exact f11 (x3:=0) (x4:=0) (x5:=0) (x6:=0) (x7:=0) (x8:=0) (x9:=0) (x10:=0) k6 0 E J;rcases umh (ucN mix hp) B (by decide) with ⟨J,U,j⟩|⟨J,U⟩;exact f11 (x3:=0) (x4:=0) (x5:=0) (x6:=0) (x7:=0) (x8:=0) (x9:=0) (x10:=0) k6 0 J E;linarith only[x,her,Q,av,uv,F,V,A,W,U,E,o,cm,d,gr,C,hw,ζ]
  ·obtain ⟨E,n⟩:=uqh (ucN mix hp) B (by decide)
   linarith only[x,her,Q,av,uv,F,V,A,W,o,n,B,cm,d,gr,C,hw,ζ]
  ·obtain ⟨E,n⟩:=uqi (ucN mix hp) B (by decide)
   linarith only[x,her,Q,av,uv,F,h.b0,A,W,M,n,B,cm,d,gr,C,hw,ζ]

 ·intro k r e w a H G c b v i p T u z L xT yT yW h lev hg ie hk hs hv hL hX cost mix
  norm_num[ubJ] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  apply Int.not_lt.mp
  intro ζ
  have A:=h.pay.pos
  have B:=h.pay.pole.1
  have C:=h.q.he.2
  have J:=h.q.hi
  have Q:=h.q.hc
  have U:=h.cz
  have V:=h.bi
  have W:=h.so
  have o:=h.q.hv.1
  have A6:=h.q.ha
  have rv:2*v≤r:=h.twoV73 hv
  obtain ⟨R,nu2,lmu2,xmu2,nuq2,rest2,eqn2⟩:=mix
  obtain ⟨M,nu,lmu,xmu,nuq,rest,eqn⟩:=cost
  obtain F|F:=h.step hg
  ·specialize eqn2 F
   simp only[ubq,psiSpec] at eqn2
   specialize eqn F
   simp only[Mode53.spec,ubL,ubM] at eqn
   obtain ⟨U67,nu,lmu,xmu,nuq,um67,ur67⟩:=uq7 nu lmu xmu nuq nu2 lmu2 xmu2 nuq2
   have nu2:=nu
   have lmu2:=lmu
   have xmu2:=xmu
   have nuq2:=nuq
   rcases uz3 eqn eqn2 um67 ur67 (by decide) with ⟨⟨f,g⟩,eqn2⟩|⟨⟨f,g,j,A1⟩,eqn2⟩|⟨⟨f,g,j,A1⟩,eqn2⟩|⟨⟨f,g,j⟩,eqn2⟩
   ·obtain D|D:=nu2
    ·obtain ⟨P,A2⟩:=eqn2
     linarith only[W,av,J,B,U,hL,A6,o,Q,A,hg,A2,g,hs,D,V,P,C,ζ]
    ·rcases uca nuq2 with S|⟨S,l⟩
     ·obtain ⟨E,n⟩:=eqn2
      linarith only[W,ie,uv,J,U,hL,Q,A,hg,n,g,ut,hs,D,V,E,C,ζ]
     ·obtain ⟨E,n⟩:=eqn2
      exact f11 (x2:=0) (x3:=0) (x4:=0) (x5:=0) (x6:=0) (x7:=0) (x8:=0) (x9:=0) (x10:=0) k6 1 hg l E
   ·obtain D|D:=nu2
    ·obtain ⟨P,A2,d,A4⟩:=eqn2
     linarith only[W,av,J,B,U,A6,o,Q,A,hg,A4,g,A1,hs,D,V,P,C,ζ]
    ·rcases uca nuq2 with S|⟨S,l⟩
     ·obtain ⟨E,n,A3,s⟩:=eqn2
      linarith only[W,ie,uv,J,U,Q,A,hg,s,g,A1,ut,hs,D,V,E,C,ζ]
     ·obtain ⟨E,n,A3,s⟩:=eqn2
      exact f11 (x2:=0) (x3:=0) (x4:=0) (x5:=0) (x6:=0) (x7:=0) (x8:=0) (x9:=0) (x10:=0) k6 2 hg l E
   ·obtain D|D:=nu2
    ·obtain ⟨P,A2,d,A4⟩:=eqn2
     linarith only[W,av,J,B,U,A6,o,Q,A,hg,A4,g,hs,D,A1,V,P,C,ζ]
    ·rcases uca nuq2 with S|⟨S,l⟩
     ·obtain ⟨E,n,A3,s⟩:=eqn2
      linarith only[F,W,ie,uv,J,U,Q,A,s,g,ut,hs,A1,D,V,S,C,ζ]
     ·obtain ⟨E,n,A3,s⟩:=eqn2
      exact f11 (x2:=0) (x3:=0) (x4:=0) (x5:=0) (x6:=0) (x7:=0) (x8:=0) (x9:=0) (x10:=0) k6 3 hg l E
   ·obtain D|D:=nu2
    ·obtain ⟨P,A2,d⟩:=eqn2
     linarith only[F,W,av,ue,J,B,U,un,Q,A,rv,hs,D,d,j,lmu2,V,C,ζ]
    ·obtain ⟨P,A2,d⟩:=eqn2
     rcases h.vCases with E|⟨E,n,A3,s,B0,A5⟩
     ·obtain x|x:=step53 w 0;linarith only[F,hk,ue,J,B,U,Q,A,f,d,j,V,E,uk,re,x,ζ];rcases h.uCases with m|⟨m,A7,A8,B1,B2⟩;obtain A0|A0:=step53 i 0;linarith only[F,x,W,B,U,o,Q,A,hs,f,d,j,A0,V,m,C,ζ];linarith only[F,hk,A0,W,B,U,Q,A,f,d,j,V,E,m,C,re,ζ];rcases h.cash67 with A0|⟨A0,A9⟩;linarith only[A7,A0];linarith only[F,hk,h.q.hv.2,ue,U,Q,A,m,A8,f,d,j,A9,V,E,uk,C,ζ]
     ·have vr:=hv E
      rcases uca nuq2 with x|⟨x,B3⟩;linarith only[F,E,W,h.q.hv.2,B,U,Q,A,hs,f,d,j,D,V,x,A5,C,ζ];obtain m|m:=h.byR74 0;linarith only[vr,m,C];linarith only[F,E,W,J,B,U,Q,A,m,hs,f,d,j,V,A5,C,ζ]
  ·have y2:=rest2 (by clear * - F;omega)
   simp only[ubq,psiSpec] at y2
   have y:=rest (by clear * - F;omega)
   simp only[Mode53.spec,ubL,ubM] at y
   obtain D|D:=nu2;rcases nu with S|S;linarith only[y2,y,W,av,J,B,U,hL,A6,o,A,F,hs,D,S,cm,lmu2,V,C,ζ];linarith only[y2,y,W,av,J,B,U,A6,o,A,F,hs,D,S,cm,lmu2,lmu,V,C,ζ];rcases uca nuq2 with S|⟨S,l⟩;rcases nu with P|P;linarith only[y2,y,W,ie,av,J,B,U,un,A,F,hs,P,D,cm,lmu,V,S,C,ζ];linarith only[y2,y,W,ie,uv,B,U,A,F,ut,hs,D,P,cm,lmu2,V,S,C,ζ];rcases nu with P|P;linarith only[y2,y,W,av,ue,J,B,U,un,A,F,rv,hs,P,l,cm,lmu,V,C,ζ];linarith only[y2,y,W,uv,ue,J,U,A,F,rv,ut,hs,S,l,P,cm,V,C,ζ]

 ·intro k r e w a H G c b v i p T u z L xT yT yW h lev hb0 high cost restY mainY pw85
  norm_num[ubJ] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  apply Int.not_lt.mp
  intro ζ
  have A:=h.q.he.2
  have B:=high.eq
  have E:=h.q.hv.1
  have J:=h.q.hL
  have Q:=h.cz
  have R:=h.q.hc
  have U:=h.q.hv.2
  have d:=h.bi
  have g:=h.pay.floor
  have n:=h.pay.pos
  have o:=high.w2
  have t:=h.q.hi
  have A2:=h.pay.pole.1
  have A3:=h.q.ha
  have A6:=h.so
  have B1:=h.b0
  have hg:=high.hi
  have ie:=high.src
  have hw:r+1≤w:=high.hw
  obtain ⟨lm,la,lb⟩:=h.peak high
  obtain ⟨rest,hb2,hb3,one,se⟩:=cost
  rcases h.bucket hg with F|⟨F,s⟩|⟨F,s⟩|⟨F,s⟩
  ·have extra:=mainY F
   simp only[Main,ubq,psiSpec] at extra
   specialize one F
   simp only[Main,Mode53.spec,ubL,ubM] at one
   rcases one with ⟨D,l,A0,C0⟩|⟨D,l,A0⟩|⟨D,l,A0⟩|⟨D,l⟩|⟨D,l,A0,C0⟩|⟨D,l,A0⟩|⟨D,l,A0,_⟩|⟨D,l⟩
   ·linarith only[D,B,A6,U,hw,B1,E,A3,hg]
   ·linarith only[D,B,A6,U,hw,B1,E,A3,hg]
   ·obtain ⟨C,S,j⟩:=uqj (extra) D (by decide)
    linarith only[D,B,A6,av,hw,la,B1,Q,l,E,R,n,hg,j,A0,ut,A,ζ]
   ·obtain ⟨C,S⟩:=uqk (extra) D (by decide)
    rcases h.uCases with P|⟨P,M,x,A4,B7⟩;linarith only[D,B,av,la,J,t,B1,A2,Q,A3,R,n,hg,S,l,P,A,ζ];linarith only[D,B,A6,uv,J,t,Q,R,n,M,x,hg,S,l,d,um,A,ζ]
   ·obtain ⟨C,S,j,f⟩:=uql (extra) D (by decide)
    linarith only[D,B,A6,av,la,t,B1,Q,l,E,R,n,hg,f,C0,ut,A,ζ]
   ·obtain ⟨C,S,j⟩:=uqm (extra) D (by decide)
    rcases h.uCases with P|⟨P,M,x,A4,B7⟩;obtain V|V:=step53 r 358;obtain W|W:=h.byR74 178;exact f11 (x9:=0) (x10:=0) k6 4 D B A6 U B1 E A3 hg W A;exact f11 (x9:=0) (x10:=0) k6 5 D B A6 ie B1 E A3 hg W V;rcases h.vCases with W|⟨W,B0,B8,B4,B2,B5⟩;linarith only[D,F,B,V,A6,la,J,t,A2,Q,R,n,A0,j,W,P,A,ζ];obtain m|m:=h.byR74 179;exact f11 (x6:=0) (x7:=0) (x8:=0) (x9:=0) (x10:=0) k6 6 D B B0 B4 hg m A;linarith only[D,F,B0,W,B,g,ie,J,t,A2,Q,R,A0,j,m,d,P,ζ];linarith only[D,B,A6,uv,J,t,Q,R,n,M,x,hg,A0,j,d,um,A,ζ]
   ·rcases h.ubv high with ⟨C,S⟩|⟨C,S,j,f⟩|⟨C,S,j,f⟩|⟨C,S,j,f,B3⟩|⟨C,S,j,f,B3⟩
    ·rcases h.cash67 with P|⟨P,M⟩
     ·linarith only[C,P]
     ·obtain ⟨V,A1,B6,_⟩:=uiO (extra) D (by decide)
      rcases h.vCases with W|⟨W,B0,B8,B4,B2,B5⟩;obtain m|m:=h.byT74 174;linarith only[D,F,B,lm,g,av,Q,l,A3,R,B6,A0,M,m,d,W,A,ζ];linarith only[D,F,B,lm,g,U,av,Q,l,E,R,B6,A0,m,d,A,o,ζ];linarith only[C,B2]
    ·obtain ⟨P,M,x,_⟩:=uiO (extra) D (by decide)
     obtain V|V:=step53 p 1653;linarith only[D,F,B,U,S,Q,l,E,R,x,A0,ut,j,f,d,C,V,ζ];linarith only[D,F,B,V,av,A2,Q,l,un,R,x,A0,j,f,d,A,o,ζ]
    ·obtain ⟨P,M,x,_⟩:=uiO (extra) D (by decide)
     rcases h.vCases with V|⟨V,A1,B6,C1,C2,C3⟩;linarith only[D,F,B,lm,Q,l,A3,R,S,x,A0,ut,f,d,C,V,A,ζ];linarith only[V,A1,t,j,A,o]
    ·obtain ⟨P,M,x,_⟩:=uiO (extra) D (by decide)
     linarith only[D,F,B,lm,ie,Q,l,E,R,x,A0,ut,S,f,d,C,A,ζ]
    ·obtain ⟨P,M,x,_⟩:=uiO (extra) D (by decide)
     linarith only[D,F,B,lm,ie,Q,l,E,R,x,A0,ut,S,f,d,C,A,ζ]
   ·rcases se F D with ⟨eq7,y7⟩|ge8
    ·simp only at y7
     rcases h.ubv high with ⟨C,S⟩|⟨C,S,j,f⟩|⟨C,S,j,f⟩|⟨C,S,j,f,B3⟩|⟨C,S,j,f,B3⟩
     ·rcases h.cash67 with P|⟨P,M⟩
      ·linarith only[C,P]
      ·obtain ⟨V,A1⟩:=ued (extra) D (by decide)
       linarith only[F,B,lm,g,U,av,uv,J,Q,R,A1,y7,D,M,d,A,o,ζ]
     ·obtain ⟨P,M⟩:=ued (extra) D (by decide)
      linarith only[F,B,U,J,Q,E,R,M,y7,ut,D,j,f,d,C,A,o,ζ]
     ·obtain ⟨P,M⟩:=ued (extra) D (by decide)
      linarith only[F,B,lm,ie,J,Q,R,M,y7,ut,high.w5,D,f,d,C,A,o,ζ]
     ·obtain ⟨P,M⟩:=ued (extra) D (by decide)
      linarith only[F,B,lm,ie,J,Q,E,R,M,y7,ut,D,S,f,d,C,A,ζ]
     ·obtain ⟨P,M⟩:=ued (extra) D (by decide)
      linarith only[F,B,lm,ie,J,Q,E,R,M,y7,ut,D,S,f,d,C,A,ζ]
    ·rcases h.ubv high with ⟨C,S⟩|⟨C,S,j,f⟩|⟨C,S,j,f⟩|⟨C,S,j,f,B3⟩|⟨C,S,j,f,B3⟩
     ·rcases h.cash67 with P|⟨P,M⟩
      ·linarith only[C,P]
      ·obtain ⟨V,A1⟩:=ued (extra) D (by decide)
       linarith only[F,B,lm,g,U,av,uv,J,Q,R,l,A1,ge8,M,d,A,o,ζ]
     ·obtain ⟨P,M⟩:=ued (extra) D (by decide)
      linarith only[F,B,U,J,Q,E,R,l,M,ut,ge8,j,f,d,C,A,o,ζ]
     ·obtain ⟨P,M⟩:=ued (extra) D (by decide)
      linarith only[F,B,lm,ie,J,Q,R,l,M,ut,high.w5,ge8,f,d,C,A,o,ζ]
     ·obtain ⟨P,M⟩:=ued (extra) D (by decide)
      linarith only[F,B,lm,ie,J,Q,E,R,l,M,ut,ge8,S,f,d,C,A,ζ]
     ·obtain ⟨P,M⟩:=ued (extra) D (by decide)
      linarith only[F,B,lm,ie,J,Q,E,R,l,M,ut,ge8,S,f,d,C,A,ζ]
  ·have y:=rest (by clear * - F;omega)
   simp only[Mode53.spec,ubL,ubM] at y
   have y2:=restY (by clear * - F;omega)
   simp only[ubq,psiSpec] at y2
   rcases hb2 F with C|⟨C,S⟩|C;linarith only[F,B,s,A6,av,la,J,t,B1,Q,E,n,y2,y,ut,C,A,ζ];linarith only[C,F,B,s,A6,av,la,t,B1,Q,S,E,n,y2,y,ut,A,ζ];rcases h.ubv high with ⟨P,M⟩|⟨P,M,x,A4⟩|⟨P,M,x,A4⟩|⟨P,M,x,A4,B7⟩|⟨P,M,x,A4,B7⟩;rcases h.cash67 with V|⟨V,A1⟩;linarith only[P,V];rcases h.vCases with W|⟨W,B0,B8,B4,B2,B5⟩;obtain m|m:=h.byR74 340;exact f11 (x6:=0) (x7:=0) (x8:=0) (x9:=0) (x10:=0) k6 7 F lm U E A3 m A;rcases h.uCases with A5|⟨A5,C5,C4,C6,C7⟩;obtain A8|A8:=step53 T 355;obtain A7|A7:=h.byT74 88;obtain B9|B9:=step53 p 286;obtain A9|A9:=step53 b 0;linarith only[F,B,s,lm,g,J,Q,y2,y,C,m,A1,A7,A9,W,A5,B9,ζ];linarith only[F,B,s,lm,A9,J,Q,y2,y,C,m,A1,A7,d,W,A5,A,ζ];obtain A9|A9:=step53 b 0;linarith only[F,B,s,lm,g,J,t,Q,y2,y,C,m,A1,A9,W,A5,A,ζ];linarith only[F,B,s,lm,A9,B9,J,Q,y2,y,C,m,A1,d,W,A5,A,ζ];linarith only[un,A7,A8];obtain A7|A7:=step53 k 724;exact f11 (x8:=0) (x9:=0) (x10:=0) k6 8 B F lm U ie E C A7;linarith only[F,B,s,lm,g,A8,A7,J,Q,y2,y,C,m,d,W,A5,A,ζ];obtain A8|A8:=h.byR74 341;exact f11 (x6:=0) (x7:=0) (x8:=0) (x9:=0) (x10:=0) k6 9 F lm U E C4 A8 A;linarith only[F,B,s,g,U,ie,J,Q,y2,y,C,A8,high.w5,A1,d,W,um,ζ];linarith only[P,B2];obtain V|V:=h.byR74 340;exact f11 (x6:=0) (x7:=0) (x8:=0) (x9:=0) (x10:=0) k6 7 F lm U E A3 V A;rcases h.vCases with W|⟨W,B0,B8,B4,B2,B5⟩;obtain m|m:=step53 a 0;linarith only[F,B,s,lm,J,Q,y2,y,C,V,ut,A4,d,P,m,W,o,ζ];linarith only[F,B,s,m,J,M,Q,y2,y,C,ut,x,A4,d,P,W,A,ζ];linarith only[F,B0,W,B,s,U,J,A2,Q,y2,y,C,A4,d,B5,A,o,ζ];rcases h.vCases with V|⟨V,A1,B6,C1,C2,C3⟩;obtain W|W:=step53 b 0;obtain m|m:=step53 i 0;obtain A5|A5:=step53 k 725;exact f11 (x8:=0) (x9:=0) (x10:=0) k6 10 B F lm M C m V A5;linarith only[F,B,s,lm,A5,J,t,Q,A3,y2,y,ut,A4,W,P,V,A,ζ];linarith only[m,M,V,A];linarith only[W,M,d,V,A];linarith only[V,A1,t,x,A,o];linarith only[F,B,s,lm,ie,J,Q,E,y2,y,C,ut,M,A4,d,P,A,ζ];linarith only[F,B,s,lm,ie,J,Q,E,y2,y,C,ut,M,A4,d,P,A,ζ]
  ·have y:=rest (by clear * - F;omega)
   simp only[Mode53.spec,ubL,ubM] at y
   have y2:=restY (by clear * - F;omega)
   simp only[ubq,psiSpec] at y2
   rcases hb3 F with C|⟨C,S,j⟩|C;linarith only[F,B,A6,av,la,J,t,B1,Q,E,n,y2,y,s,ut,C,A,ζ];linarith only[C,F,B,lm,A6,av,la,t,B1,Q,S,n,y2,y,s,ut,A,ζ];linarith only[F,B,lm,g,U,av,J,A2,Q,A3,y2,y,C,s,d,A,o,ζ]
  ·have y:=rest (by clear * - F;omega)
   simp only[Mode53.spec,ubL,ubM] at y
   have y2:=restY (by clear * - F;omega)
   simp only[ubq,psiSpec] at y2
   linarith only[B,lm,A6,av,la,J,t,Q,n,y2,y,ut,F,s,d,A,o,ζ]
theorem uBX3:MixRules62 .psi 512 ⟨1642020581,1206375063,-1732580043,337305552,1035715074,-1373004627,-254772275,0,32756540,2746014253,27899027,41732139,-560333261,100,56523228,0,5323562⟩ 47722381:=by
 constructor
 ·intro k r e w a H c b v i p T u z L xT yT yW h lev hb0 hz cost mix
  norm_num[ubJ] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  apply Int.not_lt.mp
  intro ζ
  have A:=h.q.hv.1
  have B:=h.q.hc
  have C:=h.q.hL
  have F:=h.q.hr
  have M:=h.q.hv.2
  have P:=h.limit
  have R:=h.q.he.1
  have S:=h.bi
  have U:=h.cz
  have d:=h.pay.pole.1
  have l:=h.q.he.2
  have m:=h.q.hi
  have A0:=hz.hw
  have A1:=h.pay.pos
  have A3:=h.pay.floor
  obtain ⟨ez,ezr,erz,kz,kwz,az,ar⟩:=h.noG hz
  simp only[Zero,ubq,psiSpec] at mix
  change Zero45 _ _ _ _ _ at cost
  rcases cost with ⟨E,Q,A9,A5⟩|⟨E,Q⟩|⟨E,Q⟩|⟨E,Q⟩|⟨E,Q⟩
  ·rcases uqn (mix) E (by decide) with ⟨j,y,A2,A4⟩|⟨j,y,A2,A4,A6⟩;linarith only[E,ezr,erz,ue,kwz,m,d,U,Q,A5,A4,un,B,A1,S,ζ];linarith only[E,ezr,erz,ue,kwz,m,d,Q,A5,un,B,A1,A4,A6,S,ζ]
  ·rcases h.noGPay with j|⟨j,y⟩|j
   ·linarith only[E,j,h.so,M,h.b0,A,R,az,A0]
   ·rcases h.cash67 with J|⟨J,f⟩;linarith only[j,J];rcases uhz (mix) E (by decide) with ⟨g,G⟩|⟨g,G,s⟩;linarith only[E,A3,ezr,M,av,erz,C,U,A,F,R,B,G,Q,f,S,ζ];linarith only[E,A3,ezr,M,av,erz,C,A,F,R,B,G,Q,s,f,S,ζ]
   ·rcases h.ucJ with ⟨J,f⟩|⟨J,f⟩|⟨J,f,n,W⟩|⟨J,f,n,W⟩|⟨J,f,n,W⟩|⟨J,f,n,W⟩|⟨J,f,n,W⟩
    ·rcases h.cash67 with g|⟨g,G⟩;linarith only[J,g];rcases uhz (mix) E (by decide) with ⟨V,t⟩|⟨V,t,A7⟩;linarith only[E,ezr,ez,erz,C,U,A,F,B,t,Q,G,j,az,S,A0,ζ];linarith only[E,ezr,ez,erz,C,A,F,B,t,Q,A7,G,j,az,S,A0,ζ]
    ·rcases uhz (mix) E (by decide) with ⟨g,G⟩|⟨g,G,s⟩;linarith only[E,ezr,ez,C,m,d,U,un,B,G,Q,j,S,P,f,l,ζ];linarith only[E,ezr,ez,C,m,d,un,B,G,Q,s,j,S,P,f,l,ζ]
    ·rcases uhz (mix) E (by decide) with ⟨g,G⟩|⟨g,G,s⟩;rcases h.ucM with V|V|V|V|⟨V,t⟩|V|V|V;linarith only[V,J];linarith only[f,V];linarith only[E,ez,n,erz,C,U,A,F,B,G,Q,ut,W,S,J,V,ζ];linarith only[E,ez,erz,C,V,U,A,F,R,B,G,Q,ut,S,J,P,ζ];linarith only[E,M,erz,C,t,U,A,F,B,G,Q,ut,S,J,P,re,ζ];linarith only[E,M,n,erz,C,V,U,A,F,R,B,G,Q,ut,S,J,ζ];linarith only[E,M,erz,C,V,U,A,F,B,G,Q,ut,S,J,P,re,ζ];linarith only[E,M,erz,C,V,U,A,F,R,B,G,Q,ut,S,J,P,ζ];linarith only[E,M,erz,C,A,F,R,B,G,Q,s,ut,W,S,J,P,ζ]
    ·rcases uhz (mix) E (by decide) with ⟨g,G⟩|⟨g,G,s⟩;rcases h.zero66 with V|V|V|V;linarith only[V,J];linarith only[f,V];rcases h.ucM with D|D|D|D|⟨D,o⟩|D|D|D;linarith only[D,J];linarith only[f,D];rcases h.zero67 with x|x|x|⟨x,A8⟩|x|x|x;linarith only[x,J];linarith only[f,x];linarith only[E,ezr,erz,C,x,U,F,B,G,Q,ut,W,S,J,D,V,ζ];linarith only[E,ezr,erz,C,A8,U,F,B,G,Q,ut,W,S,J,D,V,ζ];linarith only[E,ezr,erz,C,x,U,F,B,G,Q,ut,W,S,J,D,V,ζ];linarith only[E,ezr,erz,C,x,U,F,B,G,Q,ut,W,S,J,D,V,ζ];linarith only[E,ezr,erz,C,x,U,F,B,G,Q,ut,W,S,J,D,V,ζ];linarith only[E,M,erz,C,D,U,A,F,R,B,G,Q,ut,S,J,P,ζ];linarith only[E,M,erz,C,o,D,U,F,B,G,Q,ut,S,J,P,V,ζ];linarith only[E,M,erz,C,D,U,A,F,B,G,Q,ut,W,S,J,V,ζ];linarith only[E,M,erz,C,D,U,A,F,B,G,Q,ut,S,J,P,V,ζ];linarith only[E,M,erz,C,D,U,A,F,R,B,G,Q,ut,S,J,P,ζ];linarith only[E,ezr,erz,C,m,d,U,A,un,B,G,Q,W,S,V,l,ζ];linarith only[E,ezr,ez,erz,C,d,A,un,B,G,Q,s,W,S,P,l,ζ]
    ·rcases uhz (mix) E (by decide) with ⟨g,G⟩|⟨g,G,s⟩;linarith only[E,ez,M,n,erz,C,U,A,F,B,G,Q,ut,W,S,J,ζ];linarith only[E,ez,M,n,erz,C,A,F,B,G,Q,s,ut,W,S,J,ζ]
    ·rcases uhz (mix) E (by decide) with ⟨g,G⟩|⟨g,G,s⟩;rcases h.zero67 with V|V|V|⟨V,t⟩|V|V|V;linarith only[V,J];linarith only[f,V];rcases h.ucM with D|D|D|D|⟨D,o⟩|D|D|D;linarith only[D,J];linarith only[f,D];linarith only[E,erz,C,V,U,A,F,R,B,G,Q,ut,W,S,J,D,ζ];linarith only[E,M,erz,C,D,U,A,F,R,B,G,Q,ut,S,J,P,ζ];linarith only[E,ez,erz,C,o,U,A,F,R,B,G,Q,ut,S,J,P,ζ];linarith only[E,ez,erz,C,D,U,A,F,R,B,G,Q,ut,W,S,J,ζ];linarith only[E,ez,erz,C,D,U,A,F,R,B,G,Q,ut,S,J,P,ζ];linarith only[E,ez,erz,C,D,U,A,F,R,B,G,Q,ut,S,J,P,ζ];rcases h.ucM with D|D|D|D|⟨D,o⟩|D|D|D;linarith only[D,J];linarith only[f,D];linarith only[E,ezr,erz,C,t,V,U,F,B,G,Q,ut,S,J,D,re,ζ];linarith only[E,ez,erz,C,D,U,A,F,R,B,G,Q,ut,S,J,P,ζ];linarith only[E,ez,M,erz,C,o,U,A,F,B,G,Q,ut,S,J,P,ζ];linarith only[E,M,erz,C,D,U,A,F,R,B,G,Q,ut,W,S,J,ζ];linarith only[E,ez,M,erz,C,D,U,A,F,B,G,Q,ut,S,J,P,ζ];linarith only[E,M,erz,C,D,U,A,F,R,B,G,Q,ut,S,J,P,ζ];linarith only[E,M,erz,C,V,U,A,F,B,G,Q,ut,W,S,J,A0,ζ];rcases h.ucM with D|D|D|D|⟨D,o⟩|D|D|D;linarith only[D,J];linarith only[f,D];linarith only[E,ezr,erz,C,V,U,F,B,G,Q,ut,W,S,J,D,re,ζ];linarith only[E,ez,erz,C,D,U,A,F,R,B,G,Q,ut,S,J,P,ζ];linarith only[E,ez,M,erz,C,o,U,A,F,B,G,Q,ut,S,J,P,ζ];linarith only[E,M,erz,C,D,U,A,F,B,G,Q,ut,W,S,J,A0,ζ];linarith only[E,ez,M,erz,C,D,U,A,F,B,G,Q,ut,S,J,P,ζ];linarith only[E,M,erz,C,D,U,A,F,R,B,G,Q,ut,S,J,P,ζ];rcases h.ucM with D|D|D|D|⟨D,o⟩|D|D|D;linarith only[D,J];linarith only[f,D];linarith only[E,ezr,erz,C,V,U,F,B,G,Q,ut,W,S,J,D,re,ζ];linarith only[E,ez,erz,C,D,U,A,F,R,B,G,Q,ut,S,J,P,ζ];linarith only[E,ez,M,erz,C,o,U,A,F,B,G,Q,ut,S,J,P,ζ];linarith only[E,M,erz,C,D,U,A,F,R,B,G,Q,ut,W,S,J,ζ];linarith only[E,ez,M,erz,C,D,U,A,F,B,G,Q,ut,S,J,P,ζ];linarith only[E,M,erz,C,D,U,A,F,R,B,G,Q,ut,S,J,P,ζ];linarith only[E,ezr,ez,C,m,d,un,B,G,Q,s,j,W,S,P,l,ζ]
    ·rcases uhz (mix) E (by decide) with ⟨g,G⟩|⟨g,G,s⟩;rcases h.zero67 with V|V|V|⟨V,t⟩|V|V|V;linarith only[V,J];linarith only[f,V];rcases h.ucM with D|D|D|D|⟨D,o⟩|D|D|D;linarith only[D,J];linarith only[f,D];linarith only[E,erz,C,V,U,A,F,R,B,G,Q,ut,W,S,J,D,ζ];linarith only[E,M,erz,C,D,U,A,F,R,B,G,Q,ut,S,J,P,ζ];linarith only[E,ez,erz,C,o,U,A,F,R,B,G,Q,ut,S,J,P,ζ];linarith only[E,ez,erz,C,D,U,A,F,R,B,G,Q,ut,W,S,J,ζ];linarith only[E,ez,erz,C,D,U,A,F,R,B,G,Q,ut,S,J,P,ζ];linarith only[E,ez,erz,C,D,U,A,F,R,B,G,Q,ut,S,J,P,ζ];rcases h.ucM with D|D|D|D|⟨D,o⟩|D|D|D;linarith only[D,J];linarith only[f,D];linarith only[E,ezr,erz,C,t,U,F,B,G,Q,ut,W,S,J,D,re,ζ];linarith only[E,ez,erz,C,D,U,A,F,R,B,G,Q,ut,S,J,P,ζ];linarith only[E,ez,M,erz,C,o,U,A,F,B,G,Q,ut,S,J,P,ζ];linarith only[E,M,erz,C,D,U,A,F,R,B,G,Q,ut,W,S,J,ζ];linarith only[E,ez,M,erz,C,D,U,A,F,B,G,Q,ut,S,J,P,ζ];linarith only[E,M,erz,C,D,U,A,F,R,B,G,Q,ut,S,J,P,ζ];linarith only[E,M,erz,C,V,U,A,F,R,B,G,Q,ut,W,S,J,ζ];rcases h.ucM with D|D|D|D|⟨D,o⟩|D|D|D;linarith only[D,J];linarith only[f,D];linarith only[E,ezr,erz,C,V,U,F,B,G,Q,ut,W,S,J,D,re,ζ];linarith only[E,ez,erz,C,D,U,A,F,R,B,G,Q,ut,S,J,P,ζ];linarith only[E,ez,M,erz,C,o,U,A,F,B,G,Q,ut,S,J,P,ζ];linarith only[E,M,erz,C,D,U,A,F,R,B,G,Q,ut,W,S,J,ζ];linarith only[E,ez,M,erz,C,D,U,A,F,B,G,Q,ut,S,J,P,ζ];linarith only[E,M,erz,C,D,U,A,F,R,B,G,Q,ut,S,J,P,ζ];rcases h.ucM with D|D|D|D|⟨D,o⟩|D|D|D;linarith only[D,J];linarith only[f,D];linarith only[E,ezr,erz,C,V,U,F,B,G,Q,ut,W,S,J,D,re,ζ];linarith only[E,ez,erz,C,D,U,A,F,R,B,G,Q,ut,S,J,P,ζ];linarith only[E,ez,M,erz,C,o,U,A,F,B,G,Q,ut,S,J,P,ζ];linarith only[E,M,erz,C,D,U,A,F,R,B,G,Q,ut,W,S,J,ζ];linarith only[E,ez,M,erz,C,D,U,A,F,B,G,Q,ut,S,J,P,ζ];linarith only[E,M,erz,C,D,U,A,F,R,B,G,Q,ut,S,J,P,ζ];linarith only[E,ezr,ez,erz,C,m,d,un,B,G,Q,s,W,S,P,l,ζ]
  ·rcases h.noGPay with j|⟨j,y⟩|j
   ·linarith only[E,j,h.so,M,h.b0,A,R,az,A0]
   ·rcases h.cash67 with J|⟨J,f⟩
    ·linarith only[j,J]
    ·obtain ⟨g,G⟩:=ugc (mix) E (by decide)
     linarith only[E,A3,ezr,ez,av,erz,C,U,A,F,R,B,G,Q,f,S,ζ]
   ·rcases h.ucJ with ⟨J,f⟩|⟨J,f⟩|⟨J,f,n,W⟩|⟨J,f,n,W⟩|⟨J,f,n,W⟩|⟨J,f,n,W⟩|⟨J,f,n,W⟩
    ·rcases h.cash67 with g|⟨g,G⟩
     ·linarith only[J,g]
     ·obtain ⟨V,t⟩:=ugc (mix) E (by decide)
      linarith only[E,ezr,ez,erz,C,U,A,F,B,t,Q,G,j,az,S,A0,ζ]
    ·obtain ⟨g,G⟩:=ugc (mix) E (by decide)
     linarith only[E,ezr,ez,C,m,d,U,un,B,G,Q,j,S,P,f,l,ζ]
    ·obtain ⟨g,G⟩:=ugc (mix) E (by decide)
     linarith only[E,M,erz,C,U,A,F,R,B,G,Q,ut,W,S,J,P,ζ]
    ·obtain ⟨g,G⟩:=ugc (mix) E (by decide)
     linarith only[E,ezr,ez,erz,C,d,U,A,un,B,G,Q,W,S,P,l,ζ]
    ·obtain ⟨g,G⟩:=ugc (mix) E (by decide)
     linarith only[E,ez,M,n,erz,C,U,A,F,B,G,Q,ut,W,S,J,ζ]
    ·obtain ⟨g,G⟩:=ugc (mix) E (by decide)
     linarith only[E,ezr,ez,C,m,d,U,un,B,G,Q,j,W,S,P,l,ζ]
    ·obtain ⟨g,G⟩:=ugc (mix) E (by decide)
     linarith only[E,ezr,ez,erz,C,m,d,U,un,B,G,Q,W,S,P,l,ζ]
  ·rcases h.noGPay with j|⟨j,y⟩|j
   ·linarith only[j,h.so,M,h.b0,A,R,E,az,A0]
   ·rcases h.cash67 with J|⟨J,f⟩
    ·linarith only[j,J]
    ·obtain ⟨g,G⟩:=ugT (mix) E (by decide)
     linarith only[A3,ezr,ez,erz,C,U,h.q.ha,A,F,B,Q,G,E,f,S,A0,ζ]
   ·rcases h.ucJ with ⟨J,f⟩|⟨J,f⟩|⟨J,f,n,W⟩|⟨J,f,n,W⟩|⟨J,f,n,W⟩|⟨J,f,n,W⟩|⟨J,f,n,W⟩
    ·rcases h.cash67 with g|⟨g,G⟩
     ·linarith only[J,g]
     ·obtain ⟨V,t⟩:=ugT (mix) E (by decide)
      linarith only[ezr,ez,erz,C,U,A,F,B,Q,t,E,G,j,az,S,A0,ζ]
    ·obtain ⟨g,G⟩:=ugT (mix) E (by decide)
     linarith only[ezr,ez,C,m,d,U,un,B,Q,G,E,j,S,P,f,l,ζ]
    ·obtain ⟨g,G⟩:=ugT (mix) E (by decide)
     linarith only[M,erz,C,U,A,F,R,B,Q,G,ut,E,W,S,J,P,ζ]
    ·obtain ⟨g,G⟩:=ugT (mix) E (by decide)
     linarith only[ezr,ez,erz,C,d,U,A,un,B,Q,G,E,W,S,P,l,ζ]
    ·obtain ⟨g,G⟩:=ugT (mix) E (by decide)
     linarith only[ez,M,n,erz,C,U,A,F,B,Q,G,ut,E,W,S,J,ζ]
    ·obtain ⟨g,G⟩:=ugT (mix) E (by decide)
     linarith only[ezr,ez,C,m,d,U,un,B,Q,G,E,j,W,S,P,l,ζ]
    ·obtain ⟨g,G⟩:=ugT (mix) E (by decide)
     linarith only[ezr,ez,erz,C,m,d,U,un,B,Q,G,E,W,S,P,l,ζ]
  ·rcases uqo (mix) E (by decide) with ⟨j,y,A2⟩|⟨j,y,A2⟩|⟨j,y⟩;linarith only[ez,uv,C,kwz,m,U,B,A1,A2,kz,ut,Q,E,S,uk,ζ];linarith only[ez,uv,C,kwz,m,B,A1,y,A2,kz,ut,Q,E,S,uk,ζ];linarith only[ez,y,uv,C,kwz,m,U,B,A1,kz,ut,Q,j,S,uk,ζ]

 ·intro k r e w a H G c b v i p T u z L xT yT yW h lev hb0 hg ie hw hf hp cost mix
  norm_num[ubJ] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  apply Int.not_lt.mp
  intro ζ
  have B:=h.pay.pos
  have D:=h.q.he.1
  have E:=h.q.hL
  have M:=h.pay.pole.1
  have P:=h.q.hi
  have V:=h.cz
  have W:=h.bi
  have d:=h.so
  have f:=h.q.hv.1
  have s:=h.q.ha
  have t:=h.pay.floor
  obtain ⟨ef,gr,her,lf⟩:=h.outside hg hw hf
  simp only[ubq,psiSpec] at mix
  obtain ⟨cost,more⟩:=cost
  rcases cost with ⟨A,J⟩|⟨A,J⟩|⟨A,J,n⟩|⟨A,J,n⟩|⟨A,J⟩
  ·rcases hf with C|C;rcases ulh (ucN mix hp) A (by decide) with ⟨F,U⟩|⟨F,U,g⟩;linarith only[J,U,d,h.q.hv.2,ie,uv,E,P,M,V,B,hg,C,cm,W,uk,ζ];linarith only[J,d,ie,E,F,P,V,D,B,hg,g,ut,C,cm,W,um,ζ];rcases ulh (ucN mix hp) A (by decide) with ⟨F,U⟩|⟨F,U,g⟩;linarith only[J,U,C,d,av,E,P,M,V,f,un,D,B,hg,A,cm,W,ζ];linarith only[J,C,d,av,E,P,M,V,s,f,D,B,hg,g,A,cm,W,ζ]
  ·rcases hf with C|C
   ·rcases h.far1 hg more A with F|F
    ·obtain ⟨Q,R,o⟩:=uet (ucN mix hp) A (by decide)
     linarith only[A,d,ie,E,P,V,D,B,hg,J,o,ut,C,cm,W,um,ζ]
    ·rcases h.bucket hg with Q|⟨Q,R⟩|⟨Q,R⟩|⟨Q,R⟩
     ·linarith only[Q,F]
     ·obtain ⟨j,l,S⟩:=uet (ucN mix hp) A (by decide)
      linarith only[A,R,d,ie,E,P,V,D,B,J,S,F,ut,C,W,um,ζ]
     ·obtain ⟨j,l,S⟩:=uet (ucN mix hp) A (by decide)
      linarith only[A,Q,d,ie,E,P,V,D,B,J,S,R,ut,C,W,um,ζ]
     ·obtain ⟨j,l,S⟩:=uet (ucN mix hp) A (by decide)
      linarith only[A,d,ie,E,P,V,D,B,J,S,ut,Q,R,C,W,um,ζ]
   ·rcases h.far1 hg more A with F|F
    ·obtain ⟨Q,R,o⟩:=uet (ucN mix hp) A (by decide)
     linarith only[A,C,d,av,E,P,M,V,s,f,D,B,hg,J,o,cm,W,ζ]
    ·rcases h.bucket hg with Q|⟨Q,R⟩|⟨Q,R⟩|⟨Q,R⟩
     ·linarith only[Q,F]
     ·obtain ⟨j,l,S⟩:=uet (ucN mix hp) A (by decide)
      linarith only[A,R,C,d,av,E,P,M,V,s,f,D,B,J,S,F,W,ζ]
     ·obtain ⟨j,l,S⟩:=uet (ucN mix hp) A (by decide)
      linarith only[A,Q,C,d,av,E,P,M,V,s,f,D,B,J,S,R,W,ζ]
     ·obtain ⟨j,l,S⟩:=uet (ucN mix hp) A (by decide)
      linarith only[A,C,d,av,E,P,M,V,s,f,D,B,J,S,Q,R,W,ζ]
  ·rcases id hp with C|⟨C,m⟩|C;linarith only[A,C];rcases umh (ucN mix hp) A (by decide) with ⟨F,U,g⟩|⟨F,U⟩;linarith only[d,ie,h.b0,V,m,D,B,hg,g,A,ut,n,cm,W,gr,um,ζ];exact f11 (x3:=0) (x4:=0) (x5:=0) (x6:=0) (x7:=0) (x8:=0) (x9:=0) (x10:=0) k6 0 C F;rcases umh (ucN mix hp) A (by decide) with ⟨F,U,g⟩|⟨F,U⟩;exact f11 (x3:=0) (x4:=0) (x5:=0) (x6:=0) (x7:=0) (x8:=0) (x9:=0) (x10:=0) k6 0 F C;linarith only[t,her,ie,av,uv,E,h.b0,V,U,ut,C,n,cm,W,gr,um,hw,ζ]
  ·obtain ⟨C,m⟩:=uqh (ucN mix hp) A (by decide)
   linarith only[t,ie,av,uv,E,h.b0,V,hg,n,m,ut,A,cm,W,gr,um,hw,ζ]
  ·obtain ⟨C,m⟩:=uqi (ucN mix hp) A (by decide)
   linarith only[t,ie,av,uv,E,P,V,hg,J,m,ut,A,cm,W,gr,um,hw,ζ]

 ·intro k r e w a H G c b v i p T u z L xT yT yW h lev hg ie hk hs hv hL hX cost mix
  norm_num[ubJ] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  apply Int.not_lt.mp
  intro ζ
  have A:=h.pay.pos
  have B:=h.pay.pole.1
  have C:=h.q.he.1
  have E:=h.q.hi
  have U:=h.so
  have V:=h.cz
  have W:=h.bi
  have d:=h.q.hc
  have m:=h.q.ha
  have s:=h.q.hv.1
  have rv:2*v≤r:=h.twoV73 hv
  obtain ⟨R,nu2,lmu2,xmu2,nuq2,rest2,eqn2⟩:=mix
  obtain ⟨M,nu,lmu,xmu,nuq,rest,eqn⟩:=cost
  obtain P|P:=h.step hg
  ·specialize eqn2 P
   simp only[ubq,psiSpec] at eqn2
   specialize eqn P
   simp only[Mode53.spec,ubL,ubM] at eqn
   obtain ⟨U67,nu,lmu,xmu,nuq,um67,ur67⟩:=uq7 nu lmu xmu nuq nu2 lmu2 xmu2 nuq2
   have nu2:=nu
   have lmu2:=lmu
   have xmu2:=xmu
   have nuq2:=nuq
   rcases uz3 eqn eqn2 um67 ur67 (by decide) with ⟨⟨x,S⟩,eqn2⟩|⟨⟨x,S,A0,j⟩,eqn2⟩|⟨⟨x,S,A0,j⟩,eqn2⟩|⟨⟨x,S,A0⟩,eqn2⟩
   ·obtain D|D:=nu2
    ·obtain ⟨F,l⟩:=eqn2
     linarith only[U,av,E,B,V,hL,m,s,C,d,A,hg,l,S,hs,D,W,F,ζ]
    ·rcases uca nuq2 with J|⟨J,f⟩
     ·obtain ⟨Q,g⟩:=eqn2
      linarith only[U,ie,E,V,hL,C,d,A,hg,g,S,ut,hs,D,W,Q,um,ζ]
     ·obtain ⟨Q,g⟩:=eqn2
      exact f11 (x2:=0) (x3:=0) (x4:=0) (x5:=0) (x6:=0) (x7:=0) (x8:=0) (x9:=0) (x10:=0) k6 1 hg f Q
   ·obtain D|D:=nu2
    ·obtain ⟨F,l,n,A1⟩:=eqn2
     linarith only[U,av,E,B,V,m,s,C,d,A,hg,A1,S,j,hs,D,W,F,ζ]
    ·rcases uca nuq2 with J|⟨J,f⟩
     ·obtain ⟨Q,g,A2,o⟩:=eqn2
      linarith only[U,ie,E,V,C,d,A,hg,o,S,j,ut,hs,D,W,Q,um,ζ]
     ·obtain ⟨Q,g,A2,o⟩:=eqn2
      exact f11 (x2:=0) (x3:=0) (x4:=0) (x5:=0) (x6:=0) (x7:=0) (x8:=0) (x9:=0) (x10:=0) k6 2 hg f Q
   ·obtain D|D:=nu2
    ·obtain ⟨F,l,n,A1⟩:=eqn2
     linarith only[U,av,E,B,V,m,s,C,d,A,hg,A1,S,hs,D,j,W,F,ζ]
    ·rcases uca nuq2 with J|⟨J,f⟩
     ·obtain ⟨Q,g,A2,o⟩:=eqn2
      linarith only[P,U,ie,E,V,C,d,A,o,S,ut,hs,j,D,W,J,um,ζ]
     ·obtain ⟨Q,g,A2,o⟩:=eqn2
      exact f11 (x2:=0) (x3:=0) (x4:=0) (x5:=0) (x6:=0) (x7:=0) (x8:=0) (x9:=0) (x10:=0) k6 3 hg f Q
   ·obtain D|D:=nu2
    ·obtain ⟨F,l,n⟩:=eqn2
     linarith only[P,U,ie,E,B,V,m,un,C,d,A,ur,hs,D,n,A0,lmu2,W,ζ]
    ·obtain ⟨F,l,n⟩:=eqn2
     linarith only[P,U,ie,E,B,V,un,C,d,A,ur,hs,x,n,A0,W,ζ]
  ·have y2:=rest2 (by clear * - P;omega)
   simp only[ubq,psiSpec] at y2
   have y:=rest (by clear * - P;omega)
   simp only[Mode53.spec,ubL,ubM] at y
   obtain D|D:=nu2;rcases nu with J|J;linarith only[y2,y,U,av,E,B,V,hL,m,s,C,A,P,hs,D,J,cm,lmu2,W,ζ];linarith only[y2,y,U,av,E,B,V,m,s,C,A,P,hs,D,J,cm,lmu2,lmu,W,ζ];rcases uca nuq2 with J|⟨J,f⟩;rcases nu with F|F;linarith only[y2,y,U,ie,av,E,B,V,un,C,A,P,hs,F,D,cm,lmu,W,J,ζ];linarith only[y2,y,U,ie,E,V,C,A,P,ut,hs,D,F,cm,lmu2,W,J,um,ζ];rcases nu with F|F;linarith only[y2,y,U,ie,av,E,B,V,m,C,A,P,ur,hs,F,D,cm,lmu,W,ζ];linarith only[y2,y,U,ie,E,B,V,un,C,A,P,ur,hs,J,D,F,cm,W,ζ]

 ·intro k r e w a H G c b v i p T u z L xT yT yW h lev hb0 high cost restY mainY pw85
  norm_num[ubJ] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  apply Int.not_lt.mp
  intro ζ
  have A:=high.eq
  have B:=h.q.he.1
  have D:=h.q.hv.1
  have E:=h.q.hc
  have P:=h.cz
  have R:=h.q.hL
  have U:=h.q.hi
  have V:=h.pay.pole.1
  have W:=h.pay.pos
  have g:=h.bi
  have o:=high.w2
  have t:=h.pay.floor
  have A2:=h.so
  have A7:=h.b0
  have A9:=h.q.ha
  have B0:=high.w5
  have B7:=h.q.hv.2
  have hg:=high.hi
  have ie:=high.src
  have hw:r+1≤w:=high.hw
  obtain ⟨lm,la,lb⟩:=h.peak high
  obtain ⟨rest,hb2,hb3,one,se⟩:=cost
  rcases h.bucket hg with F|⟨F,A1⟩|⟨F,A1⟩|⟨F,A1⟩
  ·have extra:=mainY F
   simp only[Main,ubq,psiSpec] at extra
   specialize one F
   simp only[Main,Mode53.spec,ubL,ubM] at one
   rcases one with ⟨C,d,l,B6⟩|⟨C,d,l⟩|⟨C,d,l⟩|⟨C,d⟩|⟨C,d,l,B6⟩|⟨C,d,l⟩|⟨C,d,l,_⟩|⟨C,d⟩
   ·linarith only[C,A,A2,B7,hw,A7,D,A9,hg]
   ·linarith only[C,A,A2,B7,hw,A7,D,A9,hg]
   ·obtain ⟨J,S,s⟩:=uqj (extra) C (by decide)
    linarith only[C,A,A2,ie,av,hw,la,A7,V,P,d,D,E,W,hg,s,l,ζ]
   ·obtain ⟨J,S⟩:=uqk (extra) C (by decide)
    obtain Q|Q:=h.byR74 230;obtain f|f:=step53 r 460;exact f11 (x8:=0) (x9:=0) (x10:=0) k6 11 C A A2 B7 A7 D A9 hg f;linarith only[C,A,f,A2,av,la,R,A7,P,D,E,W,hg,S,d,ut,Q,ζ];rcases h.uCases with f|⟨f,A0,x,B8,B9⟩;linarith only[C,F,A2,ie,R,U,V,P,B,E,W,S,d,Q,g,f,ζ];obtain j|j:=step53 r 462;exact f11 (x9:=0) (x10:=0) k6 12 C A A2 ie A7 D x hg Q j;linarith only[C,F,j,A2,uv,R,U,P,B,E,W,f,A0,S,d,g,ζ]
   ·obtain ⟨J,S,s,m⟩:=uql (extra) C (by decide)
    linarith only[C,A,A2,av,la,U,A7,V,P,d,D,B,E,W,hg,m,B6,ζ]
   ·obtain ⟨J,S,s⟩:=uqm (extra) C (by decide)
    obtain Q|Q:=step53 r 358;obtain f|f:=h.byR74 178;exact f11 (x9:=0) (x10:=0) k6 4 C A A2 B7 A7 D A9 hg f h.q.he.2;exact f11 (x9:=0) (x10:=0) k6 5 C A A2 ie A7 D A9 hg f Q;rcases h.uCases with f|⟨f,A0,x,B8,B9⟩;obtain j|j:=h.byR74 179;rcases h.vCases with n|⟨n,B3,B4,C0,C1,C4⟩;linarith only[C,A,Q,la,R,U,A7,V,P,E,W,hg,l,s,j,n,f,ζ];exact f11 (x6:=0) (x7:=0) (x8:=0) (x9:=0) (x10:=0) k6 6 C A B3 C0 hg j h.q.he.2;obtain n|n:=step53 w 666;linarith only[C,F,ie,R,U,V,P,B,E,W,l,s,j,g,f,n,ζ];linarith only[C,F,n,A2,ie,R,A7,V,P,D,B,E,W,l,s,f,ζ];obtain j|j:=step53 k 333;obtain n|n:=step53 e 0;exact f11 (x9:=0) (x10:=0) k6 13 C A A2 ie A7 D x hg j n;linarith only[C,A,n,A2,R,A7,P,D,E,W,A0,x,hg,l,s,j,um,ζ];rcases h.fix with n|⟨n,B3,B4⟩;linarith only[A0,n];rcases h.cash67 with A3|⟨A3,C2⟩;linarith only[A0,A3];obtain A4|A4:=step53 r 360;exact f11 (x5:=0) (x6:=0) (x7:=0) (x8:=0) (x9:=0) (x10:=0) k6 14 C A j x hg A4;linarith only[C,F,A,j,A4,R,U,P,B,E,W,l,s,C2,g,B3,um,ζ]
   ·rcases h.ubv high with ⟨J,S⟩|⟨J,S,s,m⟩|⟨J,S,s,m⟩|⟨J,S,s,m,B2⟩|⟨J,S,s,m,B2⟩
    ·rcases h.cash67 with Q|⟨Q,M⟩
     ·linarith only[J,Q]
     ·obtain ⟨f,A0,x,_⟩:=uiO (extra) C (by decide)
      obtain j|j:=h.byR74 170
      ·linarith only[C,F,A,lm,t,ie,av,P,d,A9,E,x,l,M,j,g,o,ζ]
      ·rcases h.uCases with n|⟨n,B3,B4,C0,C1⟩
       ·obtain A3|A3:=h.byT74 170
        ·obtain A4|A4:=step53 p 658
         ·obtain A6|A6:=step53 a 1
          ·exact f11 (x10:=0) k6 15 C A F U un B j M A3 A4 A6
          ·rcases ubS (show (a-a%2)%2=0 by clear * - a;omega) (by decide) (0) with A8|A8
           ·linarith only[A6,A8,ay]
           ·obtain B5|B5:=step53 k 426;linarith only[C,A,F,lm,ie,D,un,B0,M,A3,B5,A4];linarith only[C,F,A,B5,ie,U,P,d,B,E,x,l,M,A3,g,n,A4,ζ]
         ·obtain A6|A6:=step53 k 426;linarith only[C,F,A,ie,P,d,D,E,x,l,j,B0,M,A3,g,A6,n,ζ];linarith only[C,F,A,A6,ie,U,P,d,B,E,x,l,j,M,A3,g,n,ζ]
        ·obtain A4|A4:=step53 k 426;linarith only[C,F,A,t,ie,P,d,D,E,x,l,j,B0,M,g,A4,n,ζ];obtain A6|A6:=step53 T 686;obtain A8|A8:=h.byT74 171;linarith only[C,F,A,A4,ie,U,P,d,B,E,x,l,j,M,A8,g,n,ζ];linarith only[un,A8,A6];obtain A8|A8:=h.byT74 171;linarith only[A6,A8,n];linarith only[C,F,A,t,A4,ie,U,P,d,B,E,x,l,j,A8,g,n,ζ]
       ·obtain A3|A3:=h.byR74 171;linarith only[C,F,A,lm,t,ie,uv,P,d,E,B4,x,l,M,A3,g,um,ζ];linarith only[C,F,A,t,ie,uv,P,d,B,E,n,x,l,A3,B0,M,g,ζ]
    ·obtain ⟨Q,M,A5,_⟩:=uiO (extra) C (by decide)
     obtain f|f:=h.byR74 170;linarith only[C,F,A,ie,P,d,A9,D,E,A5,l,ut,m,f,g,J,o,ζ];obtain j|j:=step53 p 1679;linarith only[C,F,A,ie,S,U,P,d,E,A5,l,f,ut,m,g,J,j,ζ];linarith only[C,F,A,j,ie,S,U,P,d,B,E,A5,l,f,ut,g,J,ζ]
    ·obtain ⟨Q,M,A5,_⟩:=uiO (extra) C (by decide)
     rcases h.vCases with f|⟨f,A0,x,B8,B9,C5⟩;linarith only[C,F,A,lm,U,P,d,A9,E,S,A5,l,ut,m,g,J,f,ζ];linarith only[f,A0,U,s,h.q.he.2,o]
    ·obtain ⟨Q,M,A5,_⟩:=uiO (extra) C (by decide)
     linarith only[C,F,A,lm,ie,P,d,D,B,E,A5,l,ut,S,m,g,J,ζ]
    ·obtain ⟨Q,M,A5,_⟩:=uiO (extra) C (by decide)
     linarith only[C,F,A,lm,ie,P,d,D,B,E,A5,l,ut,S,m,g,J,ζ]
   ·rcases se F C with ⟨eq7,y7⟩|ge8
    ·simp only at y7
     rcases h.ubv high with ⟨J,S⟩|⟨J,S,s,m⟩|⟨J,S,s,m⟩|⟨J,S,s,m,B2⟩|⟨J,S,s,m,B2⟩
     ·rcases h.cash67 with Q|⟨Q,M⟩
      ·linarith only[J,Q]
      ·obtain ⟨f,A0⟩:=ued (extra) C (by decide)
       linarith only[F,A,lm,t,ie,av,R,U,P,B,E,A0,y7,C,M,g,o,ζ]
     ·obtain ⟨Q,M⟩:=ued (extra) C (by decide)
      linarith only[F,A,ie,R,S,P,D,B,E,M,y7,ut,C,m,g,J,o,ζ]
     ·obtain ⟨Q,M⟩:=ued (extra) C (by decide)
      linarith only[F,lm,ie,R,U,P,E,S,M,y7,ut,B0,C,m,g,J,o,ζ]
     ·obtain ⟨Q,M⟩:=ued (extra) C (by decide)
      linarith only[F,A,lm,ie,R,P,D,B,E,M,y7,ut,C,S,m,g,J,ζ]
     ·obtain ⟨Q,M⟩:=ued (extra) C (by decide)
      linarith only[F,A,lm,ie,R,P,D,B,E,M,y7,ut,C,S,m,g,J,ζ]
    ·rcases h.ubv high with ⟨J,S⟩|⟨J,S,s,m⟩|⟨J,S,s,m⟩|⟨J,S,s,m,B2⟩|⟨J,S,s,m,B2⟩
     ·rcases h.cash67 with Q|⟨Q,M⟩
      ·linarith only[J,Q]
      ·obtain ⟨f,A0⟩:=ued (extra) C (by decide)
       linarith only[F,A,lm,t,ie,av,R,U,P,B,E,d,A0,ge8,M,g,o,ζ]
     ·obtain ⟨Q,M⟩:=ued (extra) C (by decide)
      linarith only[F,A,ie,R,S,P,D,B,E,d,M,ut,ge8,m,g,J,o,ζ]
     ·obtain ⟨Q,M⟩:=ued (extra) C (by decide)
      linarith only[F,lm,ie,R,U,P,E,S,d,M,ut,B0,ge8,m,g,J,o,ζ]
     ·obtain ⟨Q,M⟩:=ued (extra) C (by decide)
      linarith only[F,A,lm,ie,R,P,D,B,E,d,M,ut,ge8,S,m,g,J,ζ]
     ·obtain ⟨Q,M⟩:=ued (extra) C (by decide)
      linarith only[F,A,lm,ie,R,P,D,B,E,d,M,ut,ge8,S,m,g,J,ζ]
  ·have y:=rest (by clear * - F;omega)
   simp only[Mode53.spec,ubL,ubM] at y
   have y2:=restY (by clear * - F;omega)
   simp only[ubq,psiSpec] at y2
   rcases hb2 F with J|⟨J,S⟩|J;linarith only[F,A,A1,A2,av,la,R,U,A7,V,P,D,B,W,y2,y,J,ζ];linarith only[J,F,A,A1,A2,av,la,U,A7,V,P,S,D,B,W,y2,y,ζ];rcases h.ubv high with ⟨Q,M⟩|⟨Q,M,A5,B1⟩|⟨Q,M,A5,B1⟩|⟨Q,M,A5,B1,C3⟩|⟨Q,M,A5,B1,C3⟩;rcases h.cash67 with f|⟨f,A0⟩;linarith only[Q,f];linarith only[F,A,A1,lm,t,ie,av,R,U,P,B,y2,y,J,A0,g,o,ζ];linarith only[F,A,A1,ie,R,M,P,D,B,y2,y,J,ut,B1,g,Q,o,ζ];linarith only[F,A1,lm,ie,R,U,P,M,y2,y,J,ut,B0,B1,g,Q,o,ζ];linarith only[F,A,A1,lm,ie,R,P,D,B,y2,y,J,ut,M,B1,g,Q,ζ];linarith only[F,A,A1,lm,ie,R,P,D,B,y2,y,J,ut,M,B1,g,Q,ζ]
  ·have y:=rest (by clear * - F;omega)
   simp only[Mode53.spec,ubL,ubM] at y
   have y2:=restY (by clear * - F;omega)
   simp only[ubq,psiSpec] at y2
   rcases hb3 F with J|⟨J,S,s⟩|J;linarith only[F,A,A2,av,la,R,U,A7,V,P,D,B,W,y2,y,A1,J,ζ];linarith only[F,A,lm,A2,av,la,U,V,P,S,B,W,y2,y,A1,g,o,ζ];linarith only[F,A,lm,t,ie,av,R,V,P,A9,B,y2,y,J,A1,g,o,ζ]
  ·have y:=rest (by clear * - F;omega)
   simp only[Mode53.spec,ubL,ubM] at y
   have y2:=restY (by clear * - F;omega)
   simp only[ubq,psiSpec] at y2
   linarith only[A,lm,A2,av,la,R,U,V,P,B,W,y2,y,F,A1,g,o,ζ]
end ProximityPrize.SubmissionBinaryLower.ube.ubf
