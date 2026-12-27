import ProximityPrize.SubmissionBinaryLower.Narrow73
import ProximityPrize.SubmissionBinaryLower.AffineZero68
import ProximityPrize.SubmissionBinaryLower.Extra53
import ProximityPrize.SubmissionBinaryLower.FarkasCore
set_option Elab.async false
set_option linter.all false
private abbrev _P:=@ProximityPrize.SubmissionBinaryLower.FQ.S.P
section ProofsTrialPrice73
namespace ProximityPrize.SubmissionBinaryLower.B6430Wall1R.Point39
set_option autoImplicit false
set_option maxHeartbeats 49000000
set_option maxRecDepth 7200
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
theorem payTrial32x73:TrialRules73 .skip 32 ⟨10471424,10471424,-26581760,6355916,6934964,-13290880,-4115508,0,2941961,10465536,0,27219722240,-3681406,1069804,519175,0,0⟩ 0 534902:=by
 constructor
 ·intro k r e w a H c b v i p T u z L xT yT yW yJ h lev hb0 hz cost mix jetCost jzero
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have F9:=h.pay.pole.1;have G4:=h.q.he.2;have G7:=h.q.hc;have G8:=h.q.hL;have G9:=h.q.hi;have Y5:=h.cz;have Y7:=h.b0;have Y8:=h.so
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ez,ezr,erz,kz,kwz,az,ar⟩:=h.noG hz
  simp only[Zero,trialSpec73] at jetCost
  change Zero45 _ _ _ _ _ at cost
  rcases cost with ⟨q1,q3,q4,w9⟩|⟨q1,q3⟩|⟨q1,q3⟩|⟨q1,q3⟩|⟨q1,q3⟩
  ·rcases (Narrow73.zero0 jetCost q1 (by decide)) with ⟨q0,q6,q8,y6⟩|⟨q0,q6,q8,y6,x9⟩
   ·linarith only[q1,erz,ezr,G7,F9,un,Y5,q3,y6]
   ·linarith only[q1,erz,ezr,G7,F9,un,q3,x9,y6]
  ·rcases (Narrow73.zero1 jetCost q1 (by decide)) with ⟨q0,q6⟩|⟨q0,q6,q8⟩
   ·linarith only[erz,G7,ezr,F9,un,Y5,G8,q6,q1]
   ·linarith only[q6,erz,G7,ezr,F9,un,G8,q8,q1]
  ·rcases (Narrow73.zero2 jetCost q1 (by decide)) with ⟨q0,q6⟩
   ·linarith only[ezr,G7,erz,F9,un,Y5,G8,q6,q1]
  ·rcases (Narrow73.zero3 jetCost q1 (by decide)) with ⟨q0,q6⟩
   ·linarith only[ezr,G7,erz,F9,un,Y5,G8,q6,q1]
  ·rcases (Narrow73.zero4 jetCost q1 (by decide)) with ⟨q0,q6,q8⟩|⟨q0,q6,q8⟩|⟨q0,q6⟩
   ·rcases splitGap53 h.q.hp (by decide) (3) with q2|q2
    ·linarith only[q2,h.q.hv.1,kwz,ez,q1]
    ·rcases h.vCases with q7|⟨q7,t2,x6,m3,x7,m4⟩
     ·rcases h.zeros60 with ⟨y1,w1⟩|⟨y1,w1⟩|⟨y1,w1,x3,k8⟩|⟨y1,w1,x3,k8⟩|⟨y1,w1,x3,k8⟩|⟨y1,w1,x3,k8⟩|⟨y1,w1,x3,k8⟩
      ·linarith only[G4,q2,q7,G7,Y7,y1,Y8,uk,Y5,G8,q8,q1]
      ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (0) with y0|y0
       ·linarith only[Y8,ay,q2,q7,G7,Y7,w1,G9,F9,ut,Y5,G8,y0,q8,q0]
       ·rcases step53 k (0) with y5|y5
        ·rcases step53 r (8) with y2|y2
         ·linarith only[q2,y2,G7,q7,F9,ut,Y5,G8,kz,q8,q1]
         ·linarith only[h.q.hv.1,Y8,ez,y2,G7,Y7,y5,F9,ut,Y5,G8,q8,q0]
        ·linarith only[G9,q2,G7,y5,q7,F9,ut,Y5,G8,ez,q8,q1]
      ·linarith only[G4,w1,G7,Y7,x3,Y8,F9,ut,Y5,G8,q7,q8,q1]
      ·linarith only[w1,G4,Y8,G7,Y7,x3,F9,ut,Y5,G8,q7,q8,q1]
      ·linarith only[G4,w1,G7,Y7,x3,Y8,F9,ut,Y5,G8,q7,q8,q1]
      ·linarith only[G4,Y8,ez,w1,G7,Y7,x3,F9,ut,Y5,G8,G9,q8,q1]
      ·linarith only[G4,Y8,ez,w1,G7,Y7,x3,F9,ut,Y5,G8,G9,q8,q1]
     ·obtain ⟨ve,vr,vw,_⟩:=hz.hv q7
      rcases h.neg hz with y1|⟨y1,w1⟩
      ·linarith only[y1,kz,ve,G7,q7,h.q.hv.2,F9,ut,Y5,G8,q8,q1]
      ·linarith only[h.q.hv.2,w1,kz,G9,G7,ve,F9,ut,Y5,G8,q8,q1]
   ·linarith only[q6,Y8,G4,kwz,ez,G7,Y7,G9,F9,ut,G8,q8,q1]
   ·linarith only[ez,kwz,G4,G7,G9,kz,F9,ut,Y5,G8,q6,q0]
 ·intro k r e w a H G c b v i p T u z L xT yT yW yJ h lev hb0 hg ie hw hf hp cost mix jetCost
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have F9:=h.pay.pole.1;have G4:=h.q.he.2;have G8:=h.q.hL;have G9:=h.q.hi
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ef,gr,her,lf⟩:=h.outside hg hw hf
  simp only[trialSpec73] at jetCost
  obtain ⟨cost,more⟩:=cost
  rcases cost with ⟨q1,q3⟩|⟨q1,q3⟩|⟨q1,q3,q4⟩|⟨q1,q3,q4⟩|⟨q1,q3⟩
  ·linarith only[G4,h.b0,q1,ie,her,gr,G9,h.so,F9,ut,h.cz,G8,jetCost,cm]
  ·linarith only[h.so,q1,h.q.hv.2,G9,her,gr,h.b0,ie,F9,ut,h.cz,G8,jetCost,cm]
  ·linarith only[h.so,ie,G4,her,gr,h.b0,cm,G9,F9,ut,h.cz,G8,jetCost,ef]
  ·linarith only[hw,ie,G4,her,gr,ut,cm,F9,G9,h.cz,G8,jetCost,q1]
  ·linarith only[hw,ie,G4,her,gr,F9,cm,G9,ut,h.cz,G8,jetCost,q1]
 ·intro k r e w a H G c b v i p T u z L xT yT yW yJ h lev hg ie hk hs hv hL hX cost mix jetCost jlog
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have F9:=h.pay.pole.1;have G4:=h.q.he.2;have G6:=h.q.hv.2;have G7:=h.q.hc;have G9:=h.q.hi;have Y5:=h.cz;have Y7:=h.b0;have Y8:=h.so
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have rv:2*v≤r:=by have :=h.q.hv;have :=h.q.hr;by_cases t:v=1<;>[have :=hv t;skip]<;>omega
  obtain ⟨N,nu3,lmu3,xmu3,nuq3,rest3,eqn3⟩:=jetCost
  obtain ⟨M,nu,lmu,xmu,nuq,rest,eqn⟩:=cost
  rcases h.step hg with q5|q5
  ·specialize eqn3 q5
   simp only[trialSpec73] at eqn3
   specialize eqn q5
   simp only[Mode53.spec,gSpec45,pSpec45] at eqn
   rcases eqn with ⟨wax0,wax1⟩|⟨wax0,wax1,wax2,wax3⟩|⟨wax0,wax1,wax2,wax3⟩|⟨wax0,wax1,wax2⟩
   ·rcases eqn3 with ⟨q0,q6⟩|⟨q0,q6,q8,y6⟩|⟨q0,q6,q8,y6⟩|⟨q0,q6,q8⟩
    ·rcases nu3 with q2|q2
     ·linarith only[hk,G6,Y8,q2,G7,Y7,G4,av,F9,un,Y5,q0,q6,lmu3,hg]
     ·linarith only[Y8,hk,G6,G9,q2,G7,Y7,G4,F9,ut,Y5,q0,q6,lmu3,hg]
    ·rcases nu3 with q2|q2
     ·linarith only[hk,G6,Y8,q2,G7,Y7,G4,av,F9,un,Y5,hg,q0,y6,q6]
     ·linarith only[Y8,hk,G6,G9,q2,G7,Y7,G4,F9,ut,Y5,hg,q0,y6,q6]
    ·rcases nu3 with q2|q2
     ·linarith only[hk,G6,Y8,q0,G7,Y7,G4,av,F9,un,Y5,hg,q2,y6,lmu3]
     ·linarith only[Y8,hk,G6,G9,q0,G7,Y7,G4,F9,ut,Y5,hg,q2,y6,lmu3]
    ·rcases nu3 with q2|q2
     ·linarith only[hk,G6,Y8,rv,q2,G7,Y7,G4,av,F9,un,Y5,q8,hg,lmu3]
     ·rcases nu with q7|q7
      ·linarith only[Y8,hk,G6,q7,G7,Y7,av,G4,F9,un,Y5,q8,wax0,hg,q0]
      ·linarith only[Y8,hk,G6,G9,G7,Y7,G4,F9,ut,Y5,q8,wax0,hg,q7,q0]
   ·rcases eqn3 with ⟨q0,q6⟩|⟨q0,q6,q8,y6⟩|⟨q0,q6,q8,y6⟩|⟨q0,q6,q8⟩
    ·rcases nu3 with q2|q2
     ·linarith only[hk,G6,Y8,q2,G7,Y7,G4,av,F9,un,Y5,hg,q6,q0,wax1]
     ·linarith only[Y8,hk,G6,G9,q2,G7,Y7,G4,F9,ut,Y5,hg,q6,q0,wax1]
    ·rcases nu3 with q2|q2
     ·linarith only[hk,G6,Y8,q2,G7,Y7,G4,av,F9,un,Y5,q0,hg,y6,wax1]
     ·linarith only[Y8,hk,G6,G9,q2,G7,Y7,G4,F9,ut,Y5,q0,hg,y6,wax1]
    ·rcases nu3 with q2|q2
     ·linarith only[hk,G6,Y8,q0,G7,Y7,G4,av,F9,un,Y5,q2,hg,y6,lmu3]
     ·linarith only[Y8,hk,G6,G9,q0,G7,Y7,G4,F9,ut,Y5,q2,hg,y6,lmu3]
    ·rcases nu3 with q2|q2
     ·linarith only[hk,G6,Y8,rv,q2,G7,Y7,G4,av,F9,un,Y5,q8,hg,lmu3]
     ·rcases nu with q7|q7
      ·linarith only[Y8,hk,G6,q7,G7,Y7,av,G4,F9,un,Y5,q8,hg,wax0,q0]
      ·linarith only[Y8,hk,G6,G9,G7,Y7,G4,F9,ut,Y5,q8,hg,wax0,q7,q0]
   ·rcases eqn3 with ⟨q0,q6⟩|⟨q0,q6,q8,y6⟩|⟨q0,q6,q8,y6⟩|⟨q0,q6,q8⟩
    ·rcases nu3 with q2|q2
     ·linarith only[hk,G6,Y8,G7,Y7,G4,av,F9,un,Y5,hg,q2,wax1,q6,q0]
     ·linarith only[Y8,hk,G6,G9,G7,Y7,G4,F9,ut,Y5,hg,q2,wax1,q6,q0]
    ·rcases nu3 with q2|q2
     ·linarith only[hk,G6,Y8,G7,Y7,G4,av,F9,un,Y5,hg,q2,wax1,y6,q0]
     ·linarith only[Y8,hk,G6,G9,G7,Y7,G4,F9,ut,Y5,hg,q2,wax1,y6,q0]
    ·rcases nu3 with q2|q2
     ·linarith only[hk,G6,Y8,q0,G7,Y7,G4,av,F9,un,Y5,hg,q2,y6,lmu3]
     ·linarith only[Y8,hk,G6,G9,q0,G7,Y7,G4,F9,ut,Y5,hg,q2,y6,lmu3]
    ·rcases nu3 with q2|q2
     ·linarith only[hk,G6,Y8,rv,q2,G7,Y7,G4,av,F9,un,Y5,q8,hg,lmu3]
     ·rcases nu with q7|q7
      ·linarith only[Y8,hk,G6,q7,G7,Y7,av,G4,F9,un,Y5,q8,q0,wax0,hg]
      ·linarith only[Y8,hk,G6,G9,G7,Y7,G4,F9,ut,Y5,q8,q0,wax0,hg,q7]
   ·rcases eqn3 with ⟨q0,q6⟩|⟨q0,q6,q8,y6⟩|⟨q0,q6,q8,y6⟩|⟨q0,q6,q8⟩
    ·rcases nu3 with q2|q2
     ·linarith only[hk,G6,Y8,q2,G7,Y7,G4,av,F9,un,Y5,hg,wax0,q6,q0]
     ·linarith only[Y8,hk,G6,G9,q2,G7,Y7,G4,F9,ut,Y5,hg,wax0,q6,q0]
    ·rcases nu3 with q2|q2
     ·linarith only[hk,G6,Y8,q2,G7,Y7,G4,av,F9,un,Y5,hg,wax0,y6,q0]
     ·linarith only[Y8,hk,G6,G9,q2,G7,Y7,G4,F9,ut,Y5,hg,wax0,y6,q0]
    ·rcases nu3 with q2|q2
     ·linarith only[hk,G6,Y8,q2,G7,Y7,G4,av,F9,un,Y5,hg,wax0,y6,q0]
     ·linarith only[Y8,hk,G6,G9,q2,G7,Y7,G4,F9,ut,Y5,hg,wax0,y6,q0]
    ·rcases nu3 with q2|q2
     ·linarith only[hk,G6,Y8,rv,q2,G7,Y7,G4,av,F9,un,Y5,q8,hg,lmu3]
     ·rcases nu with q7|q7
      ·linarith only[Y8,hk,G6,q7,G7,Y7,av,G4,F9,un,Y5,rv,q8,lmu,hg]
      ·rcases nearDiv53 nuq3 with y1|⟨y1,w1⟩
       ·linarith only[Y8,hk,G6,G9,q2,q5,Y7,G4,F9,ut,Y5,q8,wax0,y1,cm]
       ·rcases h.vCases with y0|⟨y0,x4,p4,p2,p5,p6⟩
        ·linarith only[re,y0,hk,q5,h.q.hK,h.q.hs,F9,ut,Y5,q8,wax0,cm]
        ·have vr:=hv y0
         rcases nearDiv53 nuq with y5|⟨y5,u0⟩
         ·linarith only[Y8,G6,hk,q5,Y7,G9,G4,F9,ut,Y5,q8,wax0,y5,cm,q7]
         ·rcases splitGap53 h.q.hp (by decide) (0) with y2|y2
          ·linarith only[vr,G4,y2]
          ·linarith only[y2,ie,G9,q5,Y7,Y8,F9,ut,Y5,q8,wax0,hk,cm,G4]
  ·have y3:=rest3 (by omega)
   simp only[trialSpec73] at y3
   have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   rcases nu3 with q0|q0
   ·linarith only[hk,G6,Y8,rv,q0,av,Y7,G4,cm,F9,un,Y5,y3,lmu3,q5]
   ·rcases nu with q2|q2
    ·linarith only[cm,hk,G6,rv,q2,Y8,Y7,G4,F9,un,Y5,lmu,av,y3,q5]
    ·rcases h.bucket hg with q7|⟨q7,t2⟩|⟨q7,t2⟩|⟨q7,t2⟩
     ·linarith only[q7,q5]
     ·linarith only[Y8,hk,G6,G9,q0,G4,Y7,t2,F9,ut,Y5,rv,lmu3,y3,q5]
     ·rcases nearDiv53 nuq3 with y1|⟨y1,w1⟩
      ·linarith only[Y8,t2,G6,G9,q0,hk,Y7,G4,F9,ut,Y5,y1,lmu3,y3,q7]
      ·rcases nearDiv53 nuq with y0|⟨y0,x4⟩
       ·linarith only[Y8,y1,G6,G9,t2,Y7,G4,F9,ut,Y5,hk,y0,y3,q2,q7]
       ·rcases h.vCases with y5|⟨y5,u0,n2,n3,n4,n5⟩
        ·linarith only[y1,re,y5,h.q.hK,h.q.hs,F9,ut,Y5,t2,y3,hk,q7]
        ·have vr:=hv y5
         rcases splitGap53 h.q.hp (by decide) (0) with y2|y2
         ·linarith only[vr,G4,y2]
         ·linarith only[y1,y2,ie,G9,Y7,Y8,F9,ut,Y5,hk,t2,y3,G4,q7]
     ·linarith only[Y8,hk,G6,G9,t2,q0,Y7,G4,F9,ut,Y5,rv,lmu3,y3,cm]
 ·intro k r e w a H G c b v i p T u z L xT yT yW yJ h lev hb0 high cost restY mainY restJ mainJ jlog
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have F9:=h.pay.pole.1;have G4:=h.q.he.2;have G5:=h.q.hv.1;have G6:=h.q.hv.2;have G7:=h.q.hc;have G8:=h.q.hL;have G9:=h.q.hi;have Y1:=h.q.ha;have Y5:=h.cz;have Y7:=h.b0;have Y8:=h.so
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have hg:=high.hi
  have ie:=high.src
  have hw:r+1≤w:=high.hw
  obtain ⟨lm,la,lb⟩:=h.peak high
  obtain ⟨rest,hb2,hb3,one,se⟩:=cost
  rcases h.bucket hg with q5|⟨q5,w7⟩|⟨q5,w7⟩|⟨q5,w7⟩
  ·have extraJ:=mainJ q5
   simp only[Main,trialSpec73] at extraJ
   have extra:=mainY q5
   simp only[Main,TSpec62,skipSpec] at extra
   specialize one q5
   simp only[Main,Mode53.spec,gSpec45,pSpec45] at one
   rcases one with ⟨wax0,wax1,wax2,wax3⟩|⟨wax0,wax1,wax2⟩|⟨wax0,wax1,wax2⟩|⟨wax0,wax1⟩|⟨wax0,wax1,wax2,wax3⟩|⟨wax0,wax1,wax2⟩|⟨wax0,wax1,wax2,_⟩|⟨wax0,wax1⟩
   ·linarith only[hw,high.eq,Y7,G6,G5,Y8,Y1,wax0,hg]
   ·linarith only[G5,hw,G6,Y1,Y8,Y7,wax0,high.eq,hg]
   ·rcases (Narrow73.main2 extraJ wax0 (by decide)) with ⟨q0,q6,q8⟩
    ·linarith only[high.eq,Y8,av,G6,un,G7,Y7,F9,hg,la,Y5,wax1,q8,wax0]
   ·rcases (Narrow73.main3 extraJ wax0 (by decide)) with ⟨q0,q6⟩
    ·rcases splitGap53 h.q.hp (by decide) (14) with q2|q2
     ·rcases h.vCases with q7|⟨q7,t2,x6,m3,x7,m4⟩
      ·rcases splitGap53 h.q.hp (by decide) (13) with y1|y1
       ·linarith only[y1,high.eq,G6,G5,Y1,Y8,Y7,G4,hg,wax0]
       ·rcases step53 r (28) with y0|y0
        ·linarith only[G5,high.eq,y1,Y1,ie,Y8,hg,y0,Y7,wax0]
        ·rcases step53 k (17) with y5|y5
         ·rcases step53 i (0) with y2|y2
          ·linarith only[y2,G5,Y8,y5,y0,Y7,wax0]
          ·rcases h.highCash64 high with ⟨y8,x5⟩|y8|⟨y8,x5,p3,p7⟩|⟨y8,x5,p3,p7⟩
           ·linarith only[G6,Y8,y2,av,y1,G7,y8,cm,ie,Y7,Y5,G8,high.eq,q6,wax0]
           ·linarith only[G6,y2,F9,cm,y0,q5,y1,high.eq,ut,Y5,G8,y8,q6,wax0]
           ·linarith only[G5,high.eq,G4,x5,G6,Y7,Y8,hg,q2,wax0]
           ·linarith only[G5,high.eq,Y8,G4,Y7,p3,hg,q2,wax0]
         ·linarith only[G9,y1,F9,la,G7,Y7,q7,y5,wax0,high.eq,ut,Y5,G8,q6,G4]
      ·linarith only[high.eq,t2,m3,q2,hg,G4,wax0]
     ·rcases h.vCases with q7|⟨q7,t2,x6,m3,x7,m4⟩
      ·linarith only[q2,h.q.he.1,wax0,q5,Y7,q7,F9,ut,Y5,G8,Y8,q6,cm]
      ·linarith only[q7,ie,high.eq,G9,q2,q5,wax0,F9,ut,Y5,G8,t2,q6,cm]
   ·rcases (Narrow73.main4 extraJ wax0 (by decide)) with ⟨q0,q6,q8,y6⟩
    ·linarith only[av,high.eq,Y7,Y8,G6,G7,G4,hg,F9,un,Y5,wax1,y6,wax0]
   ·rcases (Narrow73.main5 extraJ wax0 (by decide)) with ⟨q0,q6,q8⟩
    ·rcases splitGap53 h.q.hp (by decide) (11) with q2|q2
     ·rcases h.vCases with q7|⟨q7,t2,x6,m3,x7,m4⟩
      ·rcases splitGap53 h.q.hp (by decide) (10) with y1|y1
       ·linarith only[G6,G5,y1,Y1,G4,Y7,hg,Y8,high.eq,wax0]
       ·rcases step53 k (20) with y0|y0
        ·linarith only[ie,G4,y0,q8,q5,Y8,cm,y1,F9,ut,Y5,G8,Y7,wax0]
        ·linarith only[G9,high.eq,q7,G4,q8,G7,Y7,la,y1,F9,ut,Y5,G8,y0,wax0]
      ·linarith only[q2,t2,m3,G4,hg,high.eq,wax0]
     ·linarith only[q2,Y8,G9,q8,q5,Y7,ie,cm,F9,ut,Y5,G8,G6,wax0]
   ·clear * - wax0 extra
    rcases extra with _|_|_|_|_|_|⟨_,_,_,bad⟩|_ <;> first | contradiction | omega
   ·rcases se q5 wax0 with ⟨eq7,y7⟩|ge8
    ·simp only at y7
     rcases extraJ with ⟨q0,q6,q8,y6⟩|⟨q0,q6,q8⟩|⟨q0,q6,q8⟩|⟨q0,q6⟩|⟨q0,q6,q8,y6⟩|⟨q0,q6,q8⟩|⟨q0,q6,q8,_⟩|⟨q0,q6⟩
     ·linarith only[q0,wax0]
     ·linarith only[q0,wax0]
     ·linarith only[q0,wax0]
     ·linarith only[q0,wax0]
     ·linarith only[q0,wax0]
     ·linarith only[q0,wax0]
     ·linarith only[q0,wax0]
     ·linarith only[G9,G6,G4,q5,cm,high.w2,F9,ut,Y5,G8,high.w5,q6,wax0]
    ·rcases (Narrow73.main7 extraJ wax0 (by decide)) with ⟨q0,q6⟩
     ·linarith only[ge8,G4,G6,G9,q5,cm,high.w2,F9,ut,Y5,G8,high.w5,q6]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   have y3:=restJ (by omega)
   simp only[trialSpec73] at y3
   linarith only[av,high.eq,G6,w7,high.w2,Y7,G4,Y8,F9,un,Y5,G8,y3,q5]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   have y3:=restJ (by omega)
   simp only[trialSpec73] at y3
   linarith only[av,w7,G6,high.w2,high.eq,Y7,G4,Y8,F9,un,Y5,G8,y3,q5]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   have y3:=restJ (by omega)
   simp only[trialSpec73] at y3
   linarith only[av,high.eq,G6,high.w2,w7,Y7,G4,Y8,F9,un,Y5,G8,y3,cm]
end ProximityPrize.SubmissionBinaryLower.B6430Wall1R.Point39
end ProofsTrialPrice73
section ProofsStationaryP128Bound64
namespace ProximityPrize.SubmissionBinaryLower
namespace _F960_0
open ProximityPrize.SubmissionBinaryLower.FQ.S
def oh:=a (s (s v7 v4) v16) (m 2 v6)
def oi:=m 4 (a (s v3 v4) v7)
def oj:=a (s (s v2 v0) v5) (m 2 v1)
def ol:=a (a (a (a (a (a (a (m 31351801 (s v0 v1)) (m 15676026 v1)) (m (-24569925) v2)) (m 6014660 v3)) (m 6270902 (s v4 v5))) (m (-3106489) v6)) (m (-3958896) (s v7 v5))) (m 544855 v8)
def om:=a (a (a (a (a (a (a (m 33638215 (s v0 v1)) (m 1819232 v1)) (m (-29684566) v2)) (m 7372929 v3)) (m 7469954 (s v4 v5))) (m (-3691073) v6)) (m (-4841122) (s v7 v5))) (m 652177 v8)
def oo:=a (s (s v7 (m 2 v4)) v16) (m 3 v6)
def op:=s (s v4 v15) v6
def oq:=a (s (s v4 v2) v7) (m 2 v3)
def os:=a (a v3 v16) (m 2 v6)
def ot:=a (s (s v2 (m 2 v0)) v5) (m 3 v1)
def ou:=m 2 v14
def ov:=s (s v0 v3) v1
def ow:=s (a (m 3 v6) v2) (m 2 v0)
def ox:=m 2 v15
def oy:=m 5000000000 v9
def oz:=s (a v0 v3) v2
def oA:=s (a v3 v7) v6
def oB:=m (-2) v14
def oC:=m 16 (a (k 10) z1)
def oD:=m 3 v14
def oE:=s (a (a (s (m 2 v4) v7) z1) v6) v16
def oF:=m 16 (a (k 8) z1)
def oG:=m 16 (a (k 9) z1)
def oH:=s (a (a (s (m 2 v2) v4) z1) v3) v5
def oI:=m 2 (a (n z1) z1)
def eA:=T (a (a (a (a (a ol oy) (m 746944 v10)) (m 110522 v11)) (m 237265 v12)) (m 306188 v13)) z0
def l:=L z0 v8
def bG:=L z0 v6
def o:=L z0 v0
def dT:=L z0 v4
def c:=L v1 v0
def b:=L z0 v10
def h:=L z0 v5
def e:=L (m 2 v5) v9
def dj:=L (a (a v6 (m 2 v2)) (m 2 v5)) v4
def dh:=L (a v6 (m 2 v2)) (a (s v4 v7) v0)
def dO:=L (m 2 v2) (a v3 v0)
def f:=L z0 v11
def cD:=L z0 v12
def fg:=L z0 v13
def x:=L (k 128) v14
def fh:=L v14 v10
def d0:=L (m 0 v14) v13
def W:=L (n v14) v11
def g:=L oB v12
def gF:=E oi v14
def gG:=L (m (-3) v14) v13
def ie:=L v7 (a v4 v0)
def ig:=L ou oi
def j:=L (m (-6) v14) v13
def z:=L (a v2 v5) z1
def fk:=L (a (a v6 v0) v2) z1
def fl:=L z0 (a (a v3 v7) v0)
def gJ:=E oi (n v14)
def V:=L (n v14) v12
def D:=L oB v13
def h2:=L oi oB
def f7:=L (a (m (-6) v14) (m 1 oi)) v13
def t:=T (a (a (a (a (a (a (a ol (m 50 v6)) oy) (m (-2990960) v15)) (m 746944 v10)) (m 110522 v11)) (m 237265 v12)) (m 306188 v13)) z0
def i:=L v6 z1
def h3:=L (n v0) v3
def d:=L (a (s (m 4 v2) (m 3 v0)) v1) (s (m 2 v3) v7)
def b1:=L v14 v15
def fo:=L (s ox v0) v4
def M:=L (a v2 (m 3 v5)) v16
def ix:=L oi z0
def y:=L (a ox v16) (a v7 v4)
def gK:=L oi v14
def r:=E oi ou
def bI:=L z0 v16
def ci:=L (a v14 v6) v4
def b5:=L v2 z0
def h4:=L (k 128) v3
def bj:=L v3 v4
def bm:=E (m 4 (a (s v0 v1) v2)) (m 2 v3)
def bn:=L (a (m 2 v4) v5) (a v2 v1)
def iy:=L v1 (k 129)
def bg:=E v5 z1
def bo:=L (k 4) (s (m 2 v0) v2)
def f8:=L v2 z1
def o4:=L (k 128) v4
def gL:=E (m 4 (a (s v0 v1) v3)) (m 2 v4)
def o5:=L (a (k 129) z1) v1
def o6:=L oz (m 2 (k 96))
def b6:=L (a v0 v2) v6
def fU:=L v14 (m 16 (k 8))
def b4:=E v15 v14
def iz:=L (m 2 (a (k 96) z1)) oA
def bR:=E v15 ou
def bS:=E v8 v15
def b0:=E v15 oD
def cj:=L ox (m 3 v8)
def cd:=L (m 4 v14) v15
def bY:=L (m 4 v14) v8
def cr:=L oF v14
def iA:=L oF v3
def iB:=L v1 (k 145)
def o7:=L oF v4
def o8:=L (a (k 145) z1) v1
def o9:=L oz (m 2 (k 108))
def h5:=L v14 (m 16 (k 9))
def iC:=L (m 2 (a (k 108) z1)) oA
def d2:=L oG v14
def iD:=L oG v3
def iE:=L v1 (k 161)
def oa:=L oG v4
def ob:=L (a (k 161) z1) v1
def oc:=L oz (m 2 (k 120))
def h6:=L v14 (m 16 (k 10))
def iF:=L (m 2 (a (k 120) z1)) oA
def d9:=L oC v14
def iG:=L oC v3
def iH:=L v1 (k 177)
def od:=L oC v4
def oe:=L (a (k 177) z1) v1
def og:=L oz (m 2 (k 132))
def iI:=L v14 (m 16 (k 11))
def iJ:=L (m 2 (a (k 132) z1)) oA
def dk:=L (m 16 (a (k 11) z1)) v14
def iK:=L (m 16 (a (k 11) z1)) v3
def iL:=L v1 (k 193)
def iM:=L (a (k 193) z1) v4
def iN:=L v14 (m 16 (k 12))
def dU:=L (m 16 (a (k 12) z1)) v14
def iO:=L (m 16 (a (k 12) z1)) v3
def h7:=L v1 (k 209)
def h8:=L (a (k 209) z1) v4
def h9:=L v14 (m 16 (k 13))
def eB:=L (m 16 (a (k 13) z1)) v14
def ha:=L (m 16 (a (k 13) z1)) v3
def hb:=L v1 (k 225)
def hc:=L (a (k 225) z1) v4
def hd:=L v14 (m 16 (k 14))
def eC:=L (m 16 (a (k 14) z1)) v14
def he:=L (m 16 (a (k 14) z1)) v3
def hf:=L v1 (k 241)
def hg:=L (a (k 241) z1) v4
def hh:=L v14 (m 16 (k 15))
def eD:=L (m 16 (a (k 15) z1)) v14
def hi:=L (m 16 (a (k 15) z1)) v3
def hj:=L v1 (k 257)
def hk:=L (a (k 257) z1) v4
def hl:=L v14 (m 16 (k 16))
def hm:=L (m 16 (a (k 16) z1)) v14
def hn:=L (m 16 (a (k 16) z1)) v3
def ho:=L v1 (k 273)
def U:=L (s v15 v14) v8
def hp:=L (a (k 273) z1) v4
def hq:=L v14 (m 16 (k 17))
def hr:=L (m 16 (a (k 17) z1)) v14
def hs:=L (m 16 (a (k 17) z1)) v3
def ht:=L v1 (k 289)
def hu:=L (a (k 289) z1) v4
def hv:=L v14 (m 16 (k 18))
def hw:=L (m 16 (a (k 18) z1)) v14
def hx:=L (m 16 (a (k 18) z1)) v3
def hy:=L v1 (k 305)
def hz:=L (a (k 305) z1) v4
def hA:=L v14 (m 16 (k 19))
def hB:=L (m 16 (a (k 19) z1)) v14
def hC:=L (m 16 (a (k 19) z1)) v3
def hD:=L v1 (k 321)
def hE:=L (a (k 321) z1) v4
def hF:=L v14 (m 16 (k 20))
def hG:=L (m 16 (a (k 20) z1)) v14
def iP:=L v4 (k 337)
def hH:=L (a (k 337) z1) v4
def hI:=L v14 (m 16 (k 21))
def hJ:=L (m 16 (a (k 21) z1)) v14
def iQ:=L v4 (k 353)
def hK:=L (a (k 353) z1) v4
def hL:=L v14 (m 16 (k 22))
def iR:=L (m 16 (a (k 22) z1)) v14
def iS:=L v4 (k 369)
def hM:=L (a (k 369) z1) v4
def hN:=L v14 (m 16 (k 23))
def iT:=L (m 16 (a (k 23) z1)) v14
def iU:=L v4 (k 385)
def hO:=L (a (k 385) z1) v4
def hP:=L v14 (m 16 (k 24))
def hQ:=L (m 16 (a (k 24) z1)) v14
def gV:=L v6 (s (a (s (s (a (s (m 2 v3) v7) (m 4 v0)) (m 4 v2)) v1) v4) v7)
def hR:=L v15 v4
def gW:=L v7 v4
def hS:=L oD oi
def d7:=L (m 3 v7) (s (a (m 2 v4) (m 3 v0)) (m 4 v2))
def hT:=L v17 v14
def gz:=L (m (-4) v14) v13
def eE:=L (m 4 (s (s (a v16 ox) v7) v4)) v17
def cu:=E v3 (s v4 v7)
def fi:=L (s v16 ou) v12
def hU:=L v16 v14
def eF:=L (s (m 4 v15) (m 2 (a v4 v0))) v16
def fj:=L (s v17 ou) v12
def hV:=L v17 ou
def gA:=L ou v11
def gB:=L (m 1 v14) v13
def hW:=L v16 ou
def gC:=L (s v17 v14) v11
def hX:=L v17 oD
def d8:=L (m 6 v14) v13
def gD:=L (s v16 v14) v11
def hY:=L v16 oD
def iV:=L (s (s (m 2 v7) v4) (m 6 v0)) (m 4 v3)
def iW:=L (a v6 v5) (a v4 v0)
def f2:=L (m 4 v14) v11
def f3:=L oD v12
def cv:=L v1 z1
def iX:=L (k 2) v0
def iY:=L (s v0 v1) (m 2 z0)
def A:=L z0 v9
def I:=E v2 z1
def J:=L v5 z0
def hZ:=L (m 2 (a z0 z1)) (s v4 v6)
def gE:=L ou v15
def i0:=L (a oB (m 2 v17)) v13
def i1:=L (m 2 v2) v4
def i2:=L (a oB (m 2 v16)) v13
def bi:=L z0 v2
def w:=L (a v0 v2) z1
def gX:=L z0 v1
def i3:=L (a (s (m 4 v2) (m 3 v0)) v1) (s (m 2 v3) v5)
def gY:=L (k 128) v6
def i4:=L v6 v7
def i5:=L (a v4 z1) v5
def i6:=E v5 (s (a (m 2 v7) v8) v4)
def iZ:=E (m 4 (a (s v3 v4) v5)) (m 0 v6)
def j0:=E (m 4 (a (s v3 v4) v5)) (m 1 v6)
def bV:=L (a v6 v1) (a (a (s (s (a (s (m 2 v3) v7) (m 3 v0)) (m 4 v2)) v1) v16) v0)
def i7:=L (a v4 z1) v7
def B:=E v7 (s (a ox v16) v4)
def i8:=E oi oD
def bZ:=E oi (m 4 v14)
def i9:=L oh (m 4 (k 12))
def j1:=L (m 4 (a (k 12) z1)) oh
def d1:=E v2 (s (a (m 2 v4) v5) v0)
def ia:=E v4 v3
def j2:=L ot (m 2 (n (k 30)))
def j3:=L (s (s v0 v4) v1) (m 2 (n (k 15)))
def ib:=L v3 (m 16 (k 9))
def j4:=L oo (m 2 (n (k 33)))
def ic:=L os (m 4 (k 25))
def j5:=L (m 4 (a (k 25) z1)) os
def j6:=L oh (m 4 (k 17))
def j7:=L (m 4 (a (k 17) z1)) oh
def j8:=L os (m 4 (k 28))
def gZ:=E (m 4 (a (s v0 v1) v3)) (m 4 v4)
def j9:=L (m 4 (a (k 17) z1)) (a (s (s v3 v1) v5) (m 2 v2))
def ja:=L (m 4 (a (k 28) z1)) (a (a v0 v5) (m 2 v2))
def jb:=L v4 (m 16 (k 11))
def jc:=L (m 2 (a (n (k 33)) z1)) oo
def jd:=L (m 2 (a (n (k 15)) z1)) op
def je:=L (m 2 (a (n (k 30)) z1)) oo
def gH:=E oi (m 5 v14)
def ch:=L v7 (s (a (m 2 v4) v0) (m 4 v2))
def di:=L (m 5 v7) (a (a (s (a (m 4 v15) (m 4 v4)) (m 2 v6)) (m 5 v0)) (k 2))
def ih:=E oi (m 6 v14)
def dP:=L (m 7 v14) oi
def gI:=L (k 2) v9
def dQ:=G (m 2 (s (m 3 v4) ox)) (a (m 3 (s v16 v0)) v6)
def b3:=E v16 z1
def h0:=L (k 2) ow
def f4:=L v3 z1
def f5:=L v4 (s (a (m 2 v2) v0) (m 4 v1))
def jf:=L oH (s (a (m 3 v3) v1) (m 2 v0))
def f6:=E v1 z1
def h1:=L oE z0
def jg:=L (a v0 v1) v3
def jh:=L oH z0
def ii:=L (m 8 v14) oi
def ij:=L oi (m 9 v14)
def ik:=E oi (m 10 v14)
def il:=L (m 11 v14) oi
def im:=L oi (m 15 v14)
def bH:=E oi (m 16 v14)
def ji:=L oh (m 4 (k 63))
def fN:=L (a v0 v1) z1
def fO:=E v4 (s (a (m 2 v6) v7) v2)
def fP:=E v6 (m 3 v5)
def fQ:=E v7 z1
def jj:=L (m 4 (a (k 63) z1)) oq
def jk:=L v5 (m 16 (k 8))
def jl:=L oh (m 4 (k 71))
def jm:=L (m 4 (a (k 71) z1)) oq
def jn:=L v5 (m 16 (k 9))
def jo:=L oh (m 4 (k 79))
def jp:=L (m 4 (a (k 79) z1)) oq
def jq:=L v5 (m 16 (k 10))
def jr:=L oh (m 4 (k 87))
def js:=L (m 4 (a (k 87) z1)) oq
def jt:=L v5 (m 16 (k 11))
def ju:=L oh (m 4 (k 95))
def jv:=L (m 4 (a (k 95) z1)) oq
def jw:=L v5 (m 16 (k 12))
def io:=L (m 17 v14) oi
def cN:=T (a (a (a (a (a om oy) (m 876866 v10)) (m 131375 v11)) (m 250773 v12)) (m 376351 v13)) z0
def fR:=L v6 v4
def fm:=E (a (s v3 v4) v7) z0
def jx:=L v3 (n z1)
def jy:=L (a (n z1) z1) v3
def jz:=L v3 (s v14 (m 2 v7))
def jA:=E v14 z1
def jB:=E v6 z0
def jC:=L (k 2) v4
def jD:=L (a (s v14 (m 2 v7)) z1) v3
def jE:=L (a v4 (m 2 v7)) ou
def jF:=L (a (a v4 v0) v1) z1
def jG:=L z0 (a (a v2 v5) v0)
def jH:=L (m 4 (a (s v2 v3) v5)) (m (-2) v6)
def jI:=L (s v3 v4) (m 2 (k 31))
def jJ:=L (m 2 (a (k 31) z1)) (s v4 v6)
def q:=T (a (a (a (a (a (a (a om (m 50 v6)) oy) (m (-3535871) v15)) (m 876866 v10)) (m 131375 v11)) (m 250773 v12)) (m 376351 v13)) z0
def jK:=L (m 16 (a (k 20) z1)) v3
def jL:=L v1 (k 337)
def jM:=L (m 16 (a (k 21) z1)) v3
def jN:=L v1 (k 353)
def jO:=L (m 16 (a (k 22) z1)) v3
def jP:=L v1 (k 369)
def jQ:=L (m 16 (a (k 23) z1)) v3
def jR:=L v1 (k 385)
def jS:=L v5 (a v3 v0)
def jT:=L v6 z0
def ip:=L (a z0 z1) v6
def iq:=L v1 z0
def jU:=L v7 z1
def ir:=L (a z0 z1) v1
def jV:=L (a z1 z1) v7
def it:=L oh (m 4 (k 13))
def jW:=L v4 v5
def jX:=E v3 (s (a (m 2 v5) v6) v1)
def jY:=E v6 z1
def jZ:=L (k 4) (s (m 2 v0) v3)
def l0:=L (m 4 (a (k 12) z1)) (a (s (s v3 v1) v6) (m 2 v2))
def l1:=L v4 (m 16 (k 8))
def l2:=L ot (m 2 (n (k 25)))
def l3:=L (m 4 (a (k 13) z1)) oj
def iu:=L v3 (m 16 (k 8))
def l4:=L oo (m 2 (n (k 28)))
def l5:=L os (m 4 (k 22))
def l6:=L (m 4 (a (k 22) z1)) os
def l7:=L oh (m 4 (k 16))
def l8:=L (m 4 (a (k 16) z1)) oh
def l9:=L (m 4 (a (k 16) z1)) (a (s (s v3 v1) v5) (m 2 v2))
def la:=L (m 4 (a (k 25) z1)) (a (a v0 v5) (m 2 v2))
def lb:=L v4 (m 16 (k 10))
def lc:=L (m 2 (a (n (k 28)) z1)) oo
def ld:=L (m 2 (a (n (k 25)) z1)) oo
def lf:=L op (m 2 (n (k 14)))
def lg:=L (m 2 (a (n (k 25)) z1)) ot
def lh:=L (m 2 (a (n (k 14)) z1)) (s (s v0 v4) v1)
def iv:=L z0 (s v16 v17)
def iw:=L (s v16 v17) v16
def li:=L op (m 2 (n (k 20)))
def lj:=L (m 2 (a (n (k 20)) z1)) op
def cp:=L z0 (s (a (s (m 2 v4) v7) v6) v16)
def cq:=L ow oE
def lk:=L ow z1
def ll:=L oh (m 4 (k 64))
def lm:=L (m 4 (a (k 64) z1)) oh
def ln:=L (s (s (m 3 v4) ox) v6) (m 2 (n z1))
def dR:=E v4 (m 3 v3)
def lo:=L (m 4 (a (k 64) z1)) oj
def dS:=L oI (s (s (m 3 v0) (m 2 v4)) v1)
def lp:=L oh (m 4 (k 72))
def lq:=L (m 4 (a (k 72) z1)) oj
def lr:=L oh (m 4 (k 80))
def ls:=L (m 4 (a (k 80) z1)) oj
def lu:=L v3 (m 16 (k 10))
def lv:=L oh (m 4 (k 88))
def lw:=L (m 4 (a (k 88) z1)) oj
def lx:=L v3 (m 16 (k 11))
def ly:=L oh (m 4 (k 96))
def lz:=L (m 4 (a (k 96) z1)) oj
def lA:=L v3 (m 16 (k 12))
def lB:=L oh (m 4 (k 104))
def lC:=L (m 4 (a (k 104) z1)) oj
def lD:=L v3 (m 16 (k 13))
def lE:=L oh (m 4 (k 112))
def lF:=L (m 4 (a (k 112) z1)) oj
def lG:=L v3 (m 16 (k 14))
def lH:=L oh (m 4 (k 120))
def lI:=L (m 4 (a (k 120) z1)) oj
def lJ:=L v3 (m 16 (k 15))
def lK:=L oh (m 4 (k 128))
def lL:=L (m 4 (a (k 128) z1)) oj
def lM:=L v3 (m 16 (k 16))
def fS:=E v3 (m 3 v2)
def fT:=L oI (s (s (m 3 v0) (m 2 v3)) v1)
def lN:=L ov (m 2 (n (k 137)))
def lO:=L v2 (m 16 (k 17))
def lP:=L ov (m 2 (n (k 145)))
def lQ:=L v2 (m 16 (k 18))
def lR:=L ov (m 2 (n (k 153)))
def lS:=L v2 (m 16 (k 19))
def lT:=L ov (m 2 (n (k 161)))
def lU:=L v2 (m 16 (k 20))
def lV:=L ov (m 2 (n (k 169)))
def lW:=L v2 (m 16 (k 21))
def lX:=L oI (s (s (m 3 v4) ox) v6)
def lY:=L (m 2 (a (n (k 169)) z1)) op
def lZ:=L (m 2 (a (n (k 161)) z1)) op
def o0:=L (m 2 (a (n (k 153)) z1)) op
def o1:=L (m 2 (a (n (k 145)) z1)) op
def o2:=L (m 2 (a (n (k 137)) z1)) op
def o3:=L (k 2) (s (a (m 3 v3) v2) (m 2 v0))
def N:Int:=16909574
def b2:Int:=80402188
def b7:Int:=100000000000
def b8:Int:=17537320
def b9:Int:=2627500
def ba:Int:=7527020
def bb:Int:=1003092
def bc:Int:=1505404
def bd:Int:=3507464
def be:Int:=5015460
def bf:Int:=525500
def bh:Int:=2608708
def bk:Int:=13043540
def bl:Int:=5000000000
def bp:Int:=110522
def bq:Int:=237265
def br:Int:=306188
def bs:Int:=746944
def bt:Int:=17249223
def bu:Int:=544855
def bv:Int:=108227736
def bw:Int:=180070832
def bx:Int:=528151924
def bz:Int:=73820460
def bA:=-80402188
def bB:Int:=1186325
def bC:Int:=1530940
def bD:Int:=25000000000
def bE:Int:=3734720
def bF:Int:=552610
def bJ:Int:=1495480
def bK:Int:=15532195
def bL:Int:=16903579
def bM:Int:=22259118
def bN:Int:=33861894
def bO:Int:=3611234
def bP:Int:=50056072271
def bQ:Int:=56119757
def bT:Int:=10515328
def bU:Int:=2724275
def bW:Int:=20000000000
def bX:Int:=15000000000
def ca:Int:=52576640
def cb:Int:=60000000000
def cc:Int:=9973556
def ce:=-19290456
def cf:Int:=10000000000
def cg:Int:=90086956
def ck:Int:=50728722
def cl:Int:=2240832
def cm:Int:=331566
def cn:Int:=711795
def co:Int:=918564
def cs:Int:=14676630
def ct:Int:=1634565
def cw:Int:=15675775
def cx:Int:=18864348
def cy:Int:=19290456
def cz:Int:=19994742336
def cA:Int:=199947423360
def cB:Int:=30000000000
def cC:Int:=48856204
def cE:=-103130496
def cF:Int:=127275932
def cG:Int:=1493888
def cH:Int:=16718
def cI:Int:=2309315
def cJ:Int:=33276773
def cK:Int:=37053769
def cL:Int:=39989484672
def cM:Int:=9997687994
def cO:Int:=1089710
def cP:Int:=11852763
def cQ:Int:=221044
def cR:Int:=3144058
def cS:Int:=37619
def cT:Int:=3823012
def cU:Int:=407841
def cV:Int:=474530
def cW:Int:=612376
def cX:Int:=8030002
def cY:Int:=9277877
def cZ:Int:=9319317
def d3:=-13043540
def d4:=-21588623
def d5:Int:=20100547
def d6:Int:=5257664
def da:=-2724275
def db:Int:=10522392
def dc:Int:=1576500
def dd:Int:=3009276
def de:Int:=4516212
def df:Int:=7826124
def dg:Int:=8454787
def dl:=-241206564
def dm:Int:=1051000
def dn:Int:=116569506
def dp:Int:=1326264
def dq:Int:=1504638
def dr:Int:=15046380
def ds:Int:=2006184
def dt:Int:=2258106
def du:Int:=22581060
def dv:Int:=2847180
def dw:Int:=300000000000
def dx:Int:=30026879533
def dy:Int:=3010808
def dz:Int:=322830498
def dA:Int:=33815551
def dB:Int:=3674256
def dC:Int:=3913062
def dD:Int:=475783
def dE:Int:=51747669
def dF:Int:=5217416
def dG:Int:=5261196
def dH:Int:=52611960
def dI:Int:=540212496
def dJ:Int:=6538260
def dK:Int:=7014928
def dL:Int:=788250
def dM:Int:=7882500
def dN:Int:=8963328
def dV:=-11412544
def dW:=-296347948
def dX:=-57871368
def dY:=-62041594
def dZ:Int:=101585682
def e0:Int:=10833702
def e1:Int:=11204160
def e2:Int:=129782508
def e3:Int:=14764092
def e4:Int:=150168216813
def e5:Int:=157729920
def e6:Int:=1584455772
def e7:Int:=1657830
def e8:Int:=168359271
def e9:Int:=19947112
def ea:Int:=210199716
def eb:Int:=221461380
def ec:Int:=2312006
def ed:Int:=241206564
def ee:Int:=24396488
def ef:Int:=247885236
def eg:Int:=324683208
def eh:Int:=332971592
def ei:Int:=33819148
def ej:Int:=34228530
def ek:Int:=3558975
def el:Int:=38245962
def em:Int:=43177246
def en:Int:=4592820
def eo:Int:=46596585
def ep:Int:=50710737
def er:Int:=5579489
def es:Int:=610300
def et:Int:=619969386
def eu:Int:=6666628
def ev:Int:=66669898
def ew:Int:=66777354
def ey:Int:=67573734
def ez:Int:=75000000000
def eG:=-5767388
def eH:=-7372929
def eI:Int:=101016734
def eJ:Int:=109068068
def eK:Int:=120117302552
def eL:Int:=143322866
def eM:Int:=1503665
def eN:Int:=16768008
def eO:Int:=17109322
def eP:Int:=17188416
def eQ:Int:=1731003
def eR:Int:=18207864
def eS:Int:=29138800
def eT:Int:=31351550
def eU:Int:=37277268
def eV:Int:=41579276
def eW:Int:=42976630
def eX:Int:=4349237
def eY:Int:=44786434
def eZ:Int:=5767388
def f0:Int:=9661586
def f1:Int:=98539444
def f9:=-1503665
def fa:Int:=12214051
def fb:Int:=44292276
def fc:Int:=7372929
def fd:Int:=8098660
def fe:Int:=84908352
def ff:Int:=8972880
def fp:=-16909574
def fq:Int:=1304354
def fr:Int:=131375
def fs:Int:=1423590
def ft:Int:=173489104
def fu:Int:=1753732
def fv:Int:=1837128
def fw:Int:=250773
def fx:Int:=262750
def fy:Int:=2630598
def fz:Int:=27825548
def fA:Int:=3269130
def fB:Int:=376351
def fC:Int:=40201094
def fD:Int:=447749736
def fE:Int:=4481664
def fF:Int:=501546
def fG:Int:=552589
def fH:Int:=59984227008
def fI:Int:=652177
def fJ:Int:=6581728
def fK:Int:=663132
def fL:Int:=752702
def fM:Int:=876866
def fV:=-1156003
def fW:=-5706272
def fX:Int:=10171392
def fY:Int:=105099858
def fZ:Int:=11129559
def g0:Int:=1129053
def g1:Int:=11404940
def g2:Int:=123942618
def g3:Int:=1276925
def g4:Int:=15772992
def g5:Int:=16859420
def g6:Int:=17114265
def g7:Int:=18054956
def g8:Int:=19122981
def g9:Int:=19152679
def ga:Int:=19428131
def gb:Int:=1956531
def gc:Int:=1983800
def gd:Int:=21215226
def gf:Int:=22261847
def gg:Int:=24428102
def gh:Int:=24846268
def gi:Int:=27080966
def gj:Int:=31545984
def gk:Int:=31818983
def gl:Int:=3333314
def gm:Int:=33334949
def gn:Int:=34828705
def go:Int:=3588931
def gp:Int:=39704068
def gq:Int:=42430452
def gr:Int:=42454176
def gs:Int:=52450588
def gu:Int:=5417246
def gv:Int:=75881624
def gw:Int:=80164906
def gx:Int:=83242898
def gy:Int:=9537092
def gM:Int:=10007902195
def gN:Int:=100112144542
def gO:Int:=126684450
def gP:Int:=166485796
def gQ:Int:=20004621614
def gR:Int:=20024360746
def gS:Int:=39999021764
def gT:Int:=50000000000
def gU:Int:=60038578552
@[reducible] def c0:List FQ.C:=[p [cv,iX,iY] [1,1,1]]
@[reducible] def c1:List FQ.C:=[p [cv,fS,fT,lN,lO] [2,1,1,3,3],p [cv,fS,fT,lP,lQ] [2,1,1,3,3],p [cv,fS,fT,lR,lS] [2,1,1,3,3],p [cv,fS,fT,lT,lU] [2,1,1,3,3],p [cv,fS,fT,lV,lW] [2,1,1,3,3],p [f4,c,o3,b5,ir] [3,2,1,1,2]]
@[reducible] def c2:List FQ.C:=[p [f8,o4,gL,o5,o6] [4,2,-1,4,4],p [f8,gL,o7,o8,o9] [4,-1,2,4,4],p [f8,gL,oa,ob,oc] [4,-1,2,4,4],p [f8,gL,od,oe,og] [4,-1,2,4,4]]
@[reducible] def c3:List FQ.C:=[p [h4,bj,bm,bn,iy,bg,bo] [10,12,1,6,10,-6,2],p [bj,bm,bn,iA,iB,bg,bo] [12,1,6,10,10,-6,2],p [bj,bm,bn,iD,iE,bg,bo] [12,1,6,10,10,-6,2],p [bj,bm,bn,iG,iH,bg,bo] [12,1,6,10,10,-6,2],p [bj,bm,bn,iK,iL,bg,bo] [12,1,6,10,10,-6,2],p [bj,bm,bn,iO,h7,bg,bo] [12,1,6,10,10,-6,2],p [bj,bm,bn,ha,hb,bg,bo] [12,1,6,10,10,-6,2],p [bj,bm,bn,he,hf,bg,bo] [12,1,6,10,10,-6,2],p [bj,bm,bn,hi,hj,bg,bo] [12,1,6,10,10,-6,2],p [bj,bm,bn,hn,ho,bg,bo] [12,1,6,10,10,-6,2],p [bj,bm,bn,hs,ht,bg,bo] [12,1,6,10,10,-6,2],p [bj,bm,bn,hx,hy,bg,bo] [12,1,6,10,10,-6,2],p [bj,bm,bn,hC,hD,bg,bo] [12,1,6,10,10,-6,2],p [d1,ia,j2,j3,ib] [-1,1,1,3,1],p [f8,gZ,j9,ja,jb] [16,1,4,4,4],p [f4,o,f5,jf,f6,bg] [2,1,1,1,-3,1],p [jg,f5,jh,f6,bg] [1,1,1,-5,1],p [h4,bj,bm,bn,bg,bo,iy] [10,12,1,6,-6,2,10],p [bj,bm,bn,bg,bo,iA,iB] [12,1,6,-6,2,10,10],p [bj,bm,bn,bg,bo,iD,iE] [12,1,6,-6,2,10,10],p [bj,bm,bn,bg,bo,iG,iH] [12,1,6,-6,2,10,10],p [bj,bm,bn,bg,bo,iK,iL] [12,1,6,-6,2,10,10],p [bj,bm,bn,bg,bo,iO,h7] [12,1,6,-6,2,10,10],p [bj,bm,bn,bg,bo,ha,hb] [12,1,6,-6,2,10,10],p [bj,bm,bn,bg,bo,he,hf] [12,1,6,-6,2,10,10],p [bj,bm,bn,bg,bo,hi,hj] [12,1,6,-6,2,10,10],p [bj,bm,bn,bg,bo,hn,ho] [12,1,6,-6,2,10,10],p [bj,bm,bn,bg,bo,hs,ht] [12,1,6,-6,2,10,10],p [bj,bm,bn,bg,bo,hx,hy] [12,1,6,-6,2,10,10],p [bj,bm,bn,bg,bo,hC,hD] [12,1,6,-6,2,10,10],p [bj,bm,bn,bg,bo,jK,jL] [12,1,6,-6,2,10,10],p [bj,bm,bn,bg,bo,jM,jN] [12,1,6,-6,2,10,10]]
@[reducible] def c4:List FQ.C:=[p [bj,bm,bn,bg,bo,jO,jP] [12,1,6,-6,2,10,10],p [bj,bm,bn,bg,bo,jQ,jR] [12,1,6,-6,2,10,10],p [d1,ia,l2,l3,iu] [1,2,2,3,2],p [f8,gZ,l9,la,lb] [16,1,4,4,4],p [h4,bj,d1,lg,lh] [1,1,1,1,3],p [cv,d1,dR,lo,dS,iu] [4,3,2,3,2,6],p [cv,d1,dR,dS,lq,ib] [4,3,2,2,3,6],p [cv,d1,dR,dS,ls,lu] [4,3,2,2,3,6],p [cv,d1,dR,dS,lw,lx] [4,3,2,2,3,6],p [cv,d1,dR,dS,lz,lA] [4,3,2,2,3,6],p [cv,d1,dR,dS,lC,lD] [4,3,2,2,3,6],p [cv,d1,dR,dS,lF,lG] [4,3,2,2,3,6],p [cv,d1,dR,dS,lI,lJ] [4,3,2,2,3,6],p [cv,d1,dR,dS,lL,lM] [4,3,2,2,3,6]]
@[reducible] def c5:List FQ.C:=[p [gX,gY,jF,jG,jH,jI] [4,2,4,4,1,4],p [f8,jW,jX,gZ,jY,jZ,l0,l1] [10,2,-1,1,-6,2,5,2]]
@[reducible] def c6:List FQ.C:=[p [f4,fN,fO,f5,fP,f6,fQ,jj,jk] [6,2,1,2,2,-10,-2,3,6],p [f4,fN,fO,f5,fP,f6,fQ,jm,jn] [6,2,1,2,2,-10,-2,3,6],p [f4,fN,fO,f5,fP,f6,fQ,jp,jq] [6,2,1,2,2,-10,-2,3,6],p [f4,fN,fO,f5,fP,f6,fQ,js,jt] [6,2,1,2,2,-10,-2,3,6],p [f4,fN,fO,f5,fP,f6,fQ,jv,jw] [6,2,1,2,2,-10,-2,3,6]]
@[reducible] def c7:List FQ.C:=[p [bi,w,l,gX,i3,gY,i4,i5,i6,iZ] [14,6,1,2,2,2,2,5,-1,1],p [bi,w,l,gX,i3,gY,i4,i5,i6,j0] [14,6,1,2,2,1,2,5,-1,1]]
@[reducible] def c8:List FQ.C:=[p [eA,l,bG,o,dT,c,b,h,e,dj,dh,dO,f,cD,fg] [2,cO,6327627,g1,1199,eT,cG,gQ,cf,4622813,7917792,12029320,cQ,cV,cW],p [cN,l,w,dT,c,d,b,fR,h,dj,fm,f,cD,fg,gI] [3,gb,18970406,9027328,gx,fa,fy,459675,13340592,10613544,cI,394125,752319,g0,bX],p [cN,l,bG,bi,w,d,b,A,h,dj,fm,f,cD,fg,jx] [1,fI,30756742,228305730,61818734,gk,fM,bl,66266798,34447815,-26977861,fr,fw,fB,gx],p [cN,l,dT,c,b,A,fR,e,dh,fm,f,cD,fg,jy,b5] [1,fI,756991,gk,fM,4998685584,1871841,1314416,1819232,3021890,fr,fw,fB,10394819,26046102]]
@[reducible] def c9:List FQ.C:=[p [eA,l,bG,o,dT,c,h,e,x,dj,dh,dO,f,cD,fh,d0] [2,cO,6327627,g1,1199,eT,gQ,cf,cG,4622813,7917792,12029320,cQ,cV,cG,cW],p [eA,l,W,g,bG,o,dT,c,b,h,e,x,dj,dh,gF,gG] [2,cO,cQ,cV,18356947,g1,1199,eT,cG,gQ,cf,98,4622813,e9,-3007330,cW],p [eA,l,W,g,bG,o,dT,c,h,e,x,dj,dh,gF,fh,d0] [2,cO,cQ,cV,18356947,g1,1199,eT,gQ,cf,3331114,4622813,e9,-3007330,cG,cW],p [eA,l,W,g,bG,o,c,b,h,e,x,dj,dh,ie,ig,j] [2,cO,cQ,cV,18356947,g1,eT,cG,20004624012,cf,1170300,4624012,19945913,1199,3007330,cW],p [eA,l,W,o,c,b,h,e,z,x,fk,dO,fl,gJ,V,D] [2,cO,cQ,12993906,eT,cG,19998408636,cf,3032648,1215125,6212978,e9,4624012,3135451,cV,cW],p [eA,l,W,g,o,c,h,e,z,x,fk,dO,fl,gJ,fh,d0] [2,cO,cQ,cV,12993906,eT,19998408636,cf,3032648,3459235,6212978,e9,4624012,3135451,cG,cW],p [eA,l,W,g,o,c,b,h,e,z,x,fk,dO,fl,h2,f7] [2,cO,cQ,cV,12993906,eT,cG,19998408636,cf,3032648,201790,6212978,e9,4624012,2523075,cW],p [cN,l,o,c,b,A,fm,f,cD,fg,jz,I,jA,J,jB,jC] [1,fI,1819232,gk,fM,bl,-19586980,fr,fw,fB,fa,29684566,fa,2628832,3691073,27056934],p [cN,l,bG,w,c,d,b,A,e,dh,fm,f,cD,fg,jD,jE] [1,fI,3384623,8682034,30106198,1712785,fM,4998685584,1314416,7075696,4735875,fr,fw,fB,8683234,4341617],p [cN,l,bG,bi,w,c,d,h,e,x,dj,fm,f,cD,fh,d0] [3,gb,9027328,18974006,18970406,gx,fa,30032314598,bX,fy,d5,cI,394125,752319,fy,g0],p [cN,l,W,g,bG,bi,w,dT,c,b,h,e,x,dh,gF,gG] [4,bh,bf,bb,34091912,20553420,eV,bT,cF,bd,cL,bW,325033,cC,eH,bc],p [cN,l,W,g,bG,bi,w,c,h,e,x,dj,dh,gF,fh,d0] [4,bh,bf,bb,44607240,41584076,eV,cF,40010515328,bW,8348709,bT,cC,eH,bd,bc],p [cN,l,W,g,bG,w,c,b,h,e,x,dj,dh,ie,ig,j] [4,bh,bf,bb,23815202,eV,cF,bd,40010515328,bW,3181750,bT,28064166,20792038,fc,bc],p [cN,l,W,w,c,d,b,h,e,x,fk,dO,fl,gJ,V,D] [2,fq,fx,18665156,55870779,7767187,fu,cz,cf,1465277,7382146,1126541,13024851,3734977,fF,fL],p [cN,l,W,g,w,c,d,h,e,x,fk,dO,fl,gJ,fh,d0] [2,fq,fx,fF,18665156,55870779,7767187,cz,cf,4222867,7382146,1126541,13024851,3734977,fu,fL],p [cN,l,W,g,bG,w,c,d,b,h,e,dO,h2,f7,jJ,fU] [4,bh,bf,bb,2602176,34728136,120424792,6851140,bd,cL,bW,28302784,1622933,bc,17366468,8318242],p [cN,l,W,g,w,h3,c,b,h,e,fk,dO,fl,h2,f7,cr] [2,fq,fx,fF,18665156,7767187,63637966,fu,cz,cf,7382146,16660915,d6,2982275,fL,182496]]
@[reducible] def c10:List FQ.C:=[p [t,l,W,g,i,o,h3,c,d,b,h,e,z,x,b1,f7,fo] [1,bu,bp,bq,3106439,3390464,1771124,12941631,2734144,bs,10011321343,bl,13633349,4679160,7101340,br,5046150],p [t,l,W,g,i,o,c,d,b,h,e,z,x,b1,gK,j,fo] [3,ct,cm,cn,cZ,fX,cK,cc,cl,dx,bX,dA,17103945,gh,dD,co,N],p [t,l,g,i,o,c,d,b,h,e,z,x,b1,r,f,j,fo] [3,ct,cn,cZ,fX,cK,cc,cl,dx,bX,dA,16959728,gh,dD,cm,co,N],p [t,l,g,o,c,d,b,h,e,z,b6,r,f,j,fU,b4,iz] [6,fA,fs,69342446,74107538,e9,fE,gU,cB,gs,15180514,9406353,fK,fv,50628414,17945760,ei],p [t,l,g,o,c,d,b,h,e,z,b6,r,f,j,h5,b4,iC] [6,fA,fs,69342446,74107538,e9,fE,gU,cB,gs,15180514,9406353,fK,fv,50628414,17945760,ei],p [t,l,g,o,c,d,b,h,e,z,b6,r,f,j,h6,b4,iF] [6,fA,fs,69342446,74107538,e9,fE,gU,cB,gs,15180514,9406353,fK,fv,50628414,17945760,ei],p [t,l,g,o,c,d,b,h,e,z,b6,r,f,j,iI,b4,iJ] [6,fA,fs,69342446,74107538,e9,fE,gU,cB,gs,15180514,9406353,fK,fv,50628414,17945760,ei],p [t,l,g,i,o,c,d,b,h,e,z,r,f,j,iM,iN,b4] [3,ct,cn,cZ,gi,cK,cc,cl,dx,bX,dA,dD,cm,co,N,g5,ff],p [t,l,g,i,o,c,d,b,h,e,z,r,f,j,h8,h9,b4] [3,ct,cn,cZ,gi,cK,cc,cl,dx,bX,dA,dD,cm,co,N,g5,ff],p [t,l,g,i,o,c,d,b,h,e,z,r,f,j,hc,hd,b4] [3,ct,cn,cZ,gi,cK,cc,cl,dx,bX,dA,dD,cm,co,N,g5,ff],p [t,l,g,i,o,c,d,b,h,e,z,r,f,j,hg,hh,b4] [3,ct,cn,cZ,gi,cK,cc,cl,dx,bX,dA,dD,cm,co,N,g5,ff],p [t,l,g,i,o,c,d,b,h,e,z,r,f,j,hk,hl,b4] [3,ct,cn,cZ,gi,cK,cc,cl,dx,bX,dA,dD,cm,co,N,g5,ff],p [t,W,g,i,o,c,b,h,e,z,U,x,gV,hR,gW,hS,j] [2,cQ,cV,5944680,30547458,31083352,cG,20043443046,cf,48067058,cO,2685623,268198,4892210,18874320,2873231,cW],p [t,l,o,dT,iV,c,b,h,e,iW,x,d7,b4,f2,f3,d8,b5] [3,ct,7788093,3079262,4510995,47027325,cl,30002383299,bX,cZ,153,951566,ff,cm,cn,co,69903511],p [t,l,o,c,d,b,A,x,b6,cu,b4,f2,f3,d8,I,J,hZ] [3,ct,34671223,cK,cc,cl,bX,153,7590257,1903132,ff,cm,cn,co,26225294,6936018,N],p [t,l,o,c,d,b,h,e,z,b1,b6,bZ,f,V,D,cr,jd] [3,ct,34671223,cK,cc,cl,30019289276,bX,26225294,7936694,7590257,dD,cm,cn,co,3484639,N],p [t,l,g,i,o,c,b,h,e,z,x,ch,di,b4,ih,f,d0] [1,bu,bq,fG,5702470,cw,bs,gM,bl,10214201,448800,go,g3,fd,f9,bp,br],p [t,l,W,g,i,o,w,c,b,z,x,ch,di,b4,dP,j,gI] [1,bu,bp,bq,fG,13604665,7902195,cw,bs,ec,4815,go,g3,fd,eM,br,bl],p [t,l,W,g,i,o,c,b,h,e,z,x,ch,di,b4,j,ii] [1,bu,bp,bq,fG,5702470,cw,bs,gM,bl,10214201,1508480,go,g3,fd,br,eM],p [t,W,g,i,o,c,b,h,e,z,x,ch,di,bR,bS,D,il] [1,bp,bq,fG,5702470,cw,bs,gM,bl,10214201,235277,go,g3,7553805,-544855,br,eM],p [t,W,g,i,o,c,b,h,e,z,U,x,ch,di,b0,D,io] [1,bp,bq,fG,5702470,cw,bs,gM,bl,10214201,bu,1158607,go,g3,7553805,br,eM],p [q,l,W,g,i,w,h3,c,d,b,h,e,z,x,b1,f7,fo] [1,fI,fr,fw,3691023,13023651,2206897,28483265,3335718,fM,10000689211,bl,3318043,5502202,8393229,fB,5964550],p [q,l,W,g,i,w,c,d,b,h,e,z,x,b1,gK,j,fo] [12,df,dc,dd,fb,156283812,eh,cC,db,119972960180,cb,4506164,81372285,118373924,cI,de,b2],p [q,l,g,i,w,c,d,b,h,e,z,x,b1,r,f,j,fo] [12,df,dd,fb,156283812,eh,cC,db,119972960180,cb,4506164,80639470,118373924,cI,dc,de,b2],p [q,l,g,c,b,h,e,x,b6,gV,ci,gW,r,f,j,b5,b4] [4,bh,bb,124247768,bd,cL,bW,79094,1807564,3028164,13543492,36743548,-5858847,bf,bc,104818044,14143484],p [q,l,g,w,c,d,b,A,b6,r,f,j,I,J,fU,b4,iz] [6,dC,dq,19885856,gP,gg,dG,cB,g7,11204931,dL,dt,gr,g4,60183000,gd,fC],p [q,l,g,w,c,d,b,A,b6,r,f,j,I,J,h5,b4,iC] [6,dC,dq,19885856,gP,gg,dG,cB,g7,11204931,dL,dt,gr,g4,60183000,gd,fC],p [q,l,g,w,c,d,b,A,b6,r,f,j,I,J,h6,b4,iF] [6,dC,dq,19885856,gP,gg,dG,cB,g7,11204931,dL,dt,gr,g4,60183000,gd,fC],p [q,l,g,w,c,d,b,A,b6,r,f,j,I,J,iI,b4,iJ] [6,dC,dq,19885856,gP,gg,dG,cB,g7,11204931,dL,dt,gr,g4,60183000,gd,fC],p [q,l,g,i,w,c,d,b,A,r,f,j,I,J,iM,iN,b4] [12,df,dd,fb,gv,eh,cC,db,cb,cI,dc,de,fe,gj,b2,gw,gq],p [q,l,g,i,w,c,d,b,A,r,f,j,I,J,h8,h9,b4] [12,df,dd,fb,gv,eh,cC,db,cb,cI,dc,de,fe,gj,b2,gw,gq],p [q,l,g,i,w,c,d,b,A,r,f,j,I,J,hc,hd,b4] [12,df,dd,fb,gv,eh,cC,db,cb,cI,dc,de,fe,gj,b2,gw,gq]]
@[reducible] def c11:List FQ.C:=[p [q,l,g,i,w,c,d,b,A,r,f,j,I,J,hg,hh,b4] [12,df,dd,fb,gv,eh,cC,db,cb,cI,dc,de,fe,gj,b2,gw,gq],p [q,l,g,i,w,c,d,b,A,r,f,j,I,J,hk,hl,b4] [12,df,dd,fb,gv,eh,cC,db,cb,cI,dc,de,fe,gj,b2,gw,gq],p [q,W,g,i,o,c,b,h,e,z,U,x,gV,hR,gW,hS,j] [4,bf,bb,13744644,4218584,126256484,bd,40104145144,bW,114660472,bh,6416799,1019448,11534776,44778412,6863205,bc],p [q,l,dT,c,b,h,e,jS,x,b6,d7,b4,f2,f3,d8,b5,jT] [3,gb,12727618,95456949,fy,30014232291,bX,22118787,162,31184457,4841122,10607613,394125,752319,g0,38504753,42257526],p [q,l,o,d,b,fR,h,e,x,d7,b4,f2,f3,d8,b5,ip,iq] [6,dC,128544984,22118787,dG,fC,fH,cB,324,cI,gd,dL,dq,dt,80394988,g7,168795111],p [q,l,c,b,fR,h,e,x,cu,b4,f2,f3,d8,b5,jU,ip,ir] [1,fI,33638215,fM,14842883,9997371168,bl,54,eH,3535871,fr,fw,fB,29684566,fa,11151860,1819232],p [q,l,i,bi,w,c,d,b,h,e,x,cu,b4,f2,f3,d8,jV] [2,fq,7382046,26049702,26047302,48795083,14842883,fu,cz,cf,108,14939908,7071742,fx,fF,fL,d5],p [q,l,w,c,d,b,A,x,b6,cu,b4,f2,f3,d8,I,J,hZ] [3,gb,9942928,gx,fa,fy,bX,162,9027478,cI,10607613,394125,752319,g0,21227088,7886496,d5],p [q,l,W,w,c,d,b,h,e,z,x,b1,b6,gH,cD,d0,lj] [12,df,dc,39771712,eh,cC,db,120053362368,cb,fe,24848661,37971736,36109912,cI,dd,de,b2],p [q,l,g,i,w,c,b,h,e,z,x,ch,di,b4,ih,f,d0] [4,bh,bb,gc,eV,cF,bd,gS,bW,gy,2527322,16905474,6390146,gp,eH,bf,bc],p [q,l,W,g,i,w,c,b,h,e,z,x,ch,di,b4,j,ii] [4,bh,bf,bb,gc,eV,cF,bd,gS,bW,gy,7715256,16905474,6390146,gp,bc,fc],p [q,W,g,i,w,c,b,h,e,z,x,ch,di,bR,bS,D,il] [4,bf,bb,gc,eV,cF,bd,gS,bW,gy,1369007,16905474,6390146,37095360,-2608708,bc,fc],p [q,W,g,i,w,c,b,h,e,z,U,x,ch,di,b0,D,io] [4,bf,bb,gc,eV,cF,bd,gS,bW,gy,bh,5902513,16905474,6390146,37095360,bc,fc]]
@[reducible] def c12:List FQ.C:=[p [t,l,W,g,i,o,c,d,b,h,e,z,M,x,b1,ix,f7,y] [5,bU,bF,bB,bK,bN,bQ,bM,bE,bP,bD,bL,N,6753448,cx,2080294,bC,N],p [t,l,W,g,i,o,c,d,b,h,e,z,M,x,b1,gK,j,y] [5,bU,bF,bB,bK,bN,bQ,bM,bE,bP,bD,bL,N,3142214,cx,bO,bC,N],p [t,l,g,bG,o,bI,c,d,b,h,e,x,ci,r,f,j,y,b5] [1,bu,bq,cS,cX,bJ,cP,cT,bs,cM,bl,cH,cR,cU,bp,br,bJ,cY],p [t,g,i,o,c,d,b,h,e,z,M,x,r,f,j,y,bR,bS] [5,bB,bK,bN,bQ,bM,bE,bP,bD,bL,N,ee,bO,bF,bC,N,d4,da],p [t,g,i,o,c,d,b,h,e,z,M,x,r,f,j,y,b0,cj] [15,ek,eo,dZ,e8,ew,e1,e4,ez,ep,ck,e2,e0,e7,en,ck,dY,bU],p [t,g,i,o,c,d,b,h,e,z,M,x,r,f,j,y,cd,bY] [5,bB,bK,bN,bQ,bM,bE,bP,bD,bL,N,ey,bO,bF,bC,N,cx,bU],p [t,l,g,bG,o,bI,c,d,b,h,e,ci,r,f,j,y,cr,b5] [1,bu,bq,cS,cX,bJ,cP,cT,bs,cM,bl,cR,cU,bp,br,bJ,cH,cY],p [t,g,i,o,c,d,b,h,e,z,M,r,f,j,y,cr,bR,bS] [5,bB,bK,bN,bQ,bM,bE,bP,bD,bL,N,bO,bF,bC,N,ee,d4,da],p [t,g,i,o,c,d,b,h,e,z,M,r,f,j,y,cr,b0,cj] [15,ek,eo,dZ,e8,ew,e1,e4,ez,ep,ck,e0,e7,en,ck,e2,dY,bU],p [t,g,i,o,c,d,b,h,e,z,M,r,f,j,y,cr,cd,bY] [5,bB,bK,bN,bQ,bM,bE,bP,bD,bL,N,bO,bF,bC,N,ey,cx,bU],p [t,l,g,bG,o,bI,c,d,b,h,e,ci,r,f,j,y,d2,b5] [1,bu,bq,cS,cX,bJ,cP,cT,bs,cM,bl,cR,cU,bp,br,bJ,cH,cY],p [t,g,i,o,c,d,b,h,e,z,M,r,f,j,y,d2,bR,bS] [5,bB,bK,bN,bQ,bM,bE,bP,bD,bL,N,bO,bF,bC,N,ee,d4,da],p [t,g,i,o,c,d,b,h,e,z,M,r,f,j,y,d2,b0,cj] [15,ek,eo,dZ,e8,ew,e1,e4,ez,ep,ck,e0,e7,en,ck,e2,dY,bU],p [t,g,i,o,c,d,b,h,e,z,M,r,f,j,y,d2,cd,bY] [5,bB,bK,bN,bQ,bM,bE,bP,bD,bL,N,bO,bF,bC,N,ey,cx,bU],p [t,l,g,bG,o,bI,c,d,b,h,e,ci,r,f,j,y,d9,b5] [1,bu,bq,cS,cX,bJ,cP,cT,bs,cM,bl,cR,cU,bp,br,bJ,cH,cY],p [t,g,i,o,c,d,b,h,e,z,M,r,f,j,y,d9,bR,bS] [5,bB,bK,bN,bQ,bM,bE,bP,bD,bL,N,bO,bF,bC,N,ee,d4,da],p [t,g,i,o,c,d,b,h,e,z,M,r,f,j,y,d9,b0,cj] [15,ek,eo,dZ,e8,ew,e1,e4,ez,ep,ck,e0,e7,en,ck,e2,dY,bU],p [t,g,i,o,c,d,b,h,e,z,M,r,f,j,y,d9,cd,bY] [5,bB,bK,bN,bQ,bM,bE,bP,bD,bL,N,bO,bF,bC,N,ey,cx,bU],p [t,l,g,bG,o,bI,c,d,b,h,e,ci,r,f,j,y,dk,b5] [1,bu,bq,cS,cX,bJ,cP,cT,bs,cM,bl,cR,cU,bp,br,bJ,cH,cY],p [t,g,i,o,c,d,b,h,e,z,M,r,f,j,y,dk,bR,bS] [5,bB,bK,bN,bQ,bM,bE,bP,bD,bL,N,bO,bF,bC,N,ee,d4,da],p [t,g,i,o,c,d,b,h,e,z,M,r,f,j,y,dk,b0,cj] [15,ek,eo,dZ,e8,ew,e1,e4,ez,ep,ck,e0,e7,en,ck,e2,dY,bU],p [t,g,i,o,c,d,b,h,e,z,M,r,f,j,y,dk,cd,bY] [5,bB,bK,bN,bQ,bM,bE,bP,bD,bL,N,bO,bF,bC,N,ey,cx,bU],p [t,l,g,bG,o,bI,c,d,b,h,e,ci,r,f,j,y,dU,b5] [1,bu,bq,cS,cX,bJ,cP,cT,bs,cM,bl,cR,cU,bp,br,bJ,cH,cY],p [t,g,i,o,c,d,b,h,e,z,M,r,f,j,y,dU,bR,bS] [5,bB,bK,bN,bQ,bM,bE,bP,bD,bL,N,bO,bF,bC,N,ee,d4,da],p [t,g,i,o,c,d,b,h,e,z,M,r,f,j,y,dU,b0,cj] [15,ek,eo,dZ,e8,ew,e1,e4,ez,ep,ck,e0,e7,en,ck,e2,dY,bU],p [t,g,i,o,c,d,b,h,e,z,M,r,f,j,y,dU,cd,bY] [5,bB,bK,bN,bQ,bM,bE,bP,bD,bL,N,bO,bF,bC,N,ey,cx,bU],p [t,l,g,bG,o,bI,c,d,b,h,e,ci,r,f,j,y,eB,b5] [1,bu,bq,cS,cX,bJ,cP,cT,bs,cM,bl,cR,cU,bp,br,bJ,cH,cY],p [t,g,i,o,c,d,b,h,e,z,M,r,f,j,y,eB,bR,bS] [5,bB,bK,bN,bQ,bM,bE,bP,bD,bL,N,bO,bF,bC,N,ee,d4,da],p [t,g,i,o,c,d,b,h,e,z,M,r,f,j,y,eB,b0,cj] [15,ek,eo,dZ,e8,ew,e1,e4,ez,ep,ck,e0,e7,en,ck,e2,dY,bU],p [t,g,i,o,c,d,b,h,e,z,M,r,f,j,y,eB,cd,bY] [5,bB,bK,bN,bQ,bM,bE,bP,bD,bL,N,bO,bF,bC,N,ey,cx,bU],p [t,l,g,bG,o,bI,c,d,b,h,e,ci,r,f,j,y,eC,b5] [1,bu,bq,cS,cX,bJ,cP,cT,bs,cM,bl,cR,cU,bp,br,bJ,cH,cY],p [t,g,i,o,c,d,b,h,e,z,M,r,f,j,y,eC,bR,bS] [5,bB,bK,bN,bQ,bM,bE,bP,bD,bL,N,bO,bF,bC,N,ee,d4,da]]
@[reducible] def c13:List FQ.C:=[p [t,g,i,o,c,d,b,h,e,z,M,r,f,j,y,eC,b0,cj] [15,ek,eo,dZ,e8,ew,e1,e4,ez,ep,ck,e0,e7,en,ck,e2,dY,bU],p [t,g,i,o,c,d,b,h,e,z,M,r,f,j,y,eC,cd,bY] [5,bB,bK,bN,bQ,bM,bE,bP,bD,bL,N,bO,bF,bC,N,ey,cx,bU],p [t,l,g,bG,o,bI,c,d,b,h,e,ci,r,f,j,y,eD,b5] [1,bu,bq,cS,cX,bJ,cP,cT,bs,cM,bl,cR,cU,bp,br,bJ,cH,cY],p [t,g,i,o,c,d,b,h,e,z,M,r,f,j,y,eD,bR,bS] [5,bB,bK,bN,bQ,bM,bE,bP,bD,bL,N,bO,bF,bC,N,ee,d4,da],p [t,g,i,o,c,d,b,h,e,z,M,r,f,j,y,eD,b0,cj] [15,ek,eo,dZ,e8,ew,e1,e4,ez,ep,ck,e0,e7,en,ck,e2,dY,bU],p [t,g,i,o,c,d,b,h,e,z,M,r,f,j,y,eD,cd,bY] [5,bB,bK,bN,bQ,bM,bE,bP,bD,bL,N,bO,bF,bC,N,ey,cx,bU],p [t,l,g,bG,o,bI,c,d,b,h,e,ci,r,f,j,y,hm,b5] [1,bu,bq,cS,cX,bJ,cP,cT,bs,cM,bl,cR,cU,bp,br,bJ,cH,cY],p [t,g,i,o,c,d,b,h,e,z,M,U,r,f,j,y,hp,hq] [12,dv,eU,f1,eL,eY,dN,eK,cb,eI,cs,dJ,eX,dp,dB,cs,em,eW],p [t,l,g,bG,o,bI,c,d,b,h,e,ci,r,f,j,y,hr,b5] [1,bu,bq,cS,cX,bJ,cP,cT,bs,cM,bl,cR,cU,bp,br,bJ,cH,cY],p [t,g,i,o,c,d,b,h,e,z,M,U,r,f,j,y,hu,hv] [12,dv,eU,f1,eL,eY,dN,eK,cb,eI,cs,dJ,eX,dp,dB,cs,em,eW],p [t,l,g,bG,o,bI,c,d,b,h,e,ci,r,f,j,y,hw,b5] [1,bu,bq,cS,cX,bJ,cP,cT,bs,cM,bl,cR,cU,bp,br,bJ,cH,cY],p [t,g,i,o,c,d,b,h,e,z,M,U,r,f,j,y,hz,hA] [12,dv,eU,f1,eL,eY,dN,eK,cb,eI,cs,dJ,eX,dp,dB,cs,em,eW],p [t,l,g,bG,o,bI,c,d,b,h,e,ci,r,f,j,y,hB,b5] [1,bu,bq,cS,cX,bJ,cP,cT,bs,cM,bl,cR,cU,bp,br,bJ,cH,cY],p [t,g,i,o,c,d,b,h,e,z,M,U,r,f,j,y,hE,hF] [12,dv,eU,f1,eL,eY,dN,eK,cb,eI,cs,dJ,eX,dp,dB,cs,em,eW],p [t,l,g,o,c,d,b,h,e,M,b1,ci,r,f,j,y,hG,iP] [2,cO,cV,11612920,21481984,9869566,cG,gR,cf,f0,13341252,6212878,1927453,cQ,cW,f0,11075908,11042472],p [t,g,i,o,c,d,b,h,e,z,M,U,r,f,j,y,hH,hI] [12,dv,eU,f1,eL,eY,dN,eK,cb,eI,cs,dJ,eX,dp,dB,cs,em,eW],p [t,l,g,o,c,d,b,h,e,M,b1,ci,r,f,j,y,hJ,iQ] [2,cO,cV,11612920,21481984,9869566,cG,gR,cf,f0,13341252,6212878,1927453,cQ,cW,f0,11075908,11042472],p [t,g,i,o,c,d,b,h,e,z,M,U,r,f,j,y,hK,hL] [12,dv,eU,f1,eL,eY,dN,eK,cb,eI,cs,dJ,eX,dp,dB,cs,em,eW],p [t,l,g,o,c,d,b,h,e,M,b1,ci,r,f,j,y,iR,iS] [2,cO,cV,11612920,21481984,9869566,cG,gR,cf,f0,13341252,6212878,1927453,cQ,cW,f0,11075908,11042472],p [t,g,i,o,c,d,b,h,e,z,M,U,r,f,j,y,hM,hN] [12,dv,eU,f1,eL,eY,dN,eK,cb,eI,cs,dJ,eX,dp,dB,cs,em,eW],p [t,l,g,o,c,d,b,h,e,M,b1,ci,r,f,j,y,iT,iU] [2,cO,cV,11612920,21481984,9869566,cG,gR,cf,f0,13341252,6212878,1927453,cQ,cW,f0,11075908,11042472],p [t,g,i,o,c,d,b,h,e,z,M,U,r,f,j,y,hO,hP] [12,dv,eU,f1,eL,eY,dN,eK,cb,eI,cs,dJ,eX,dp,dB,cs,em,eW],p [t,l,g,i,o,c,d,b,h,e,z,M,b1,r,f,j,y,hQ] [5,bU,bB,bK,bN,bQ,bM,bE,bP,bD,bL,N,cx,bO,bF,bC,N,83590],p [t,l,i,o,c,d,b,h,e,z,x,b1,cu,f,fi,hU,gz,eF] [3,ct,cZ,fX,cK,cc,cl,dx,bX,dA,12005430,gh,1903132,cm,cn,7742992,co,dg],p [t,l,i,o,c,d,b,h,e,z,x,b1,cu,hW,gA,cD,gB,eF] [3,ct,cZ,fX,cK,cc,cl,dx,bX,dA,9518390,gh,1903132,dg,cm,cn,co,dg],p [t,l,i,o,c,d,b,h,e,z,x,b1,cu,gD,fi,hY,d8,eF] [3,ct,cZ,fX,cK,cc,cl,dx,bX,dA,6368218,gh,1903132,cm,cn,7411426,co,dg],p [t,i,o,c,d,b,h,e,z,U,x,d7,i1,gD,fi,gE,i2,eF] [3,cZ,20368422,38005335,9021990,cl,30004582341,bX,11518359,ct,3140433,951566,11148596,cm,cn,4183641,co,2880489],p [t,l,g,bi,w,d,b,h,e,x,b1,b6,bV,i7,B,r,f,j] [1,bu,bq,17833137,794182,3683921,bs,cM,bl,cH,9000894,2889488,5995927,13070061,-5995927,3336259,bp,br],p [t,l,W,g,i,o,c,d,b,h,e,z,M,x,b1,B,i8,gG] [5,bU,bF,bB,bK,bN,bQ,bM,bE,bP,bD,bL,N,512566,cx,fp,bO,bC],p [t,l,o,c,d,b,h,e,z,x,b1,b6,B,bZ,f,V,D,i9] [3,ct,34671223,cK,cc,cl,30019289276,bX,26225294,3484639,7936694,7590257,-8454787,dD,cm,cn,co,dg],p [t,l,i,o,c,b,h,e,M,bV,B,b4,bZ,f,V,D,j1,fU] [12,dJ,46515700,49938388,49935376,dN,120027729684,cb,18491252,69086962,-48415517,-60939514,16499501,dp,dv,dB,39162697,15254182],p [t,l,o,c,d,b,h,e,b6,B,b4,bZ,f,V,D,d2,j4,ic] [24,13076520,487172136,296430152,79788448,17926656,239944511856,120000000000,270524408,-27608668,16565704,-9306383,2652528,5694360,7348512,268444,80059256,gs]]
@[reducible] def c14:List FQ.C:=[p [t,l,i,o,c,d,b,h,e,z,B,b4,bZ,f,V,D,j5,h6] [12,dJ,104915564,108323864,148215076,39894224,dN,120107518132,cb,135262204,-33819148,-31746776,10357919,dp,dv,dB,ei,19880592],p [t,l,o,c,d,b,h,e,z,b1,b6,B,bZ,f,V,D,d9,j6] [3,ct,34671223,cK,cc,cl,30019289276,bX,26225294,7936694,7590257,-8454787,dD,cm,cn,co,3484639,dg],p [t,l,o,c,b,h,e,M,b1,b6,bV,B,bZ,f,V,D,j7,j8] [6,fA,34636546,27384526,fE,60006614328,cB,6828788,29261338,7250514,33335062,-23603549,6040873,fK,fs,fv,10141629,6418672],p [t,l,o,c,d,b,h,e,z,b1,b6,bV,B,bZ,f,V,D,dk] [5,bU,35239273,39210183,5349544,bE,50020875744,bD,32435774,cx,1377379,N,fp,bO,bF,bB,bC,171207],p [t,l,i,o,c,b,h,e,M,b1,bV,B,bZ,f,V,D,d2,jc] [36,19614780,139547100,149815164,149806128,26889984,360083189052,180000000000,55473756,261143936,207260886,-184409248,49498503,3978792,8541540,11022768,32562848,78325394],p [t,l,i,o,c,b,h,e,M,b1,bV,B,bZ,f,V,D,cr,je] [36,19614780,139547100,149815164,149806128,26889984,360083189052,180000000000,55473756,261143936,207260886,-184409248,49498503,3978792,8541540,11022768,32562848,78325394],p [t,l,W,i,o,c,d,b,h,e,z,M,x,b1,B,gH,cD,d0] [5,bU,bF,bK,bN,bQ,bM,bE,bP,bD,bL,N,255568,cx,fp,bO,bB,bC],p [t,l,W,g,o,bI,c,b,A,e,x,dQ,B,ch,b4,dP,j,b5] [1,bu,bp,bq,5149881,fG,cw,bs,4998843997,1156003,4815,3106439,8766728,1206828,fd,eM,br,19742613],p [t,l,W,g,i,o,c,b,A,x,B,ch,b4,dP,j,I,b3,J] [1,bu,bp,bq,3106439,8256320,cw,bs,bl,4815,2553850,7419706,fd,eM,br,-5108899,2553850,ec],p [t,l,W,g,o,bI,c,b,A,e,x,dQ,B,b4,dP,j,h0,b5] [1,bu,bp,bq,4948743,1156003,cw,bs,4998843997,1156003,4815,3709853,cc,fd,eM,br,201138,24771063],p [t,l,W,g,bG,o,c,b,A,e,x,dQ,B,b4,dP,j,h1,b5] [1,bu,bp,bq,4071423,1078458,cw,bs,4998843997,1156003,4815,4865856,12285562,fd,eM,br,ec,24569925],p [t,W,g,i,o,c,d,b,h,e,z,M,x,B,bR,bS,D,ij] [5,bF,bB,bK,bN,bQ,bM,bE,bP,bD,bL,N,4689000,fp,d4,da,bC,bO],p [t,g,i,o,c,d,b,h,e,z,M,x,B,bR,bS,D,ik,f] [5,bB,bK,bN,bQ,bM,bE,bP,bD,bL,N,1630376,fp,d4,da,bC,bO,bF],p [t,W,g,i,o,c,d,b,h,e,z,M,U,x,B,b0,D,im] [5,bF,bB,bK,bN,bQ,bM,bE,bP,bD,bL,N,bU,1885944,fp,d4,bC,bO],p [t,o,c,d,b,h,e,U,x,dQ,bV,B,ch,b0,D,f,V,b5] [6,38571713,62323583,4356893,fE,59986127964,cB,fA,16374,4951547,13687087,1167554,4541842,-2794450,fv,fK,fs,57076262],p [t,o,c,b,A,U,x,b6,B,b0,D,bH,f,V,I,b3,J,ji] [1,gn,cw,bs,bl,bu,gf,g9,fV,134099,br,f9,bp,bq,gu,cc,ec,fZ],p [t,o,c,b,A,U,b6,B,b0,D,bH,f,V,I,b3,J,cr,jl] [1,gn,cw,bs,bl,bu,g9,fV,134099,br,f9,bp,bq,gu,cc,ec,gf,fZ],p [t,o,c,b,A,U,b6,B,b0,D,bH,f,V,I,b3,J,d2,jo] [1,gn,cw,bs,bl,bu,g9,fV,134099,br,f9,bp,bq,gu,cc,ec,gf,fZ],p [t,o,c,b,A,U,b6,B,b0,D,bH,f,V,I,b3,J,d9,jr] [1,gn,cw,bs,bl,bu,g9,fV,134099,br,f9,bp,bq,gu,cc,ec,gf,fZ],p [t,o,c,b,A,U,b6,B,b0,D,bH,f,V,I,b3,J,dk,ju] [1,gn,cw,bs,bl,bu,g9,fV,134099,br,f9,bp,bq,gu,cc,ec,gf,fZ],p [t,i,o,c,b,A,U,B,ch,b0,D,bH,f,V,I,b3,J,dU] [1,3106439,8256320,cw,bs,bl,bu,2553850,7419706,7553805,br,f9,bp,bq,-5108899,2553850,ec,2729],p [t,W,g,i,o,c,d,b,h,e,z,M,U,x,B,ch,bY,D] [3,cm,cn,cZ,21761630,38005335,9021990,cl,30010531465,bX,4364173,4367770,237340,1759276,-4367770,7222468,1397225,co],p [q,l,W,g,i,bi,w,bI,c,d,b,h,e,x,b1,ix,f7,y] [20,bk,b9,be,bz,cy,bw,b2,bx,bv,b8,cA,b7,32266416,cg,9722203,ba,b2],p [q,l,W,g,i,bi,w,bI,c,d,b,h,e,x,b1,gK,j,y] [20,bk,b9,be,bz,cy,bw,b2,bx,bv,b8,cA,b7,15017193,cg,bt,ba,b2],p [q,g,i,bi,w,bI,c,d,b,h,e,x,r,f,j,y,bR,bS] [20,be,bz,cy,bw,b2,bx,bv,b8,cA,b7,dn,bt,b9,ba,b2,cE,d3],p [q,g,i,bi,w,bI,c,d,b,h,e,U,x,r,f,j,y,b0] [20,be,bz,cy,bw,b2,bx,bv,b8,cA,b7,bk,206656462,bt,b9,ba,b2,cE],p [q,g,i,bi,w,bI,c,d,b,h,e,x,r,f,j,y,cd,bY] [20,be,bz,cy,bw,b2,bx,bv,b8,cA,b7,dz,bt,b9,ba,b2,cg,bk],p [q,g,i,w,c,d,b,A,x,r,f,j,y,I,b3,J,bR,bS] [20,be,bz,bw,bx,bv,b8,b7,dn,bt,b9,ba,b2,ce,bA,ca,cE,d3],p [q,g,i,w,c,d,b,A,x,r,f,j,y,I,b3,J,b0,cj] [60,dr,eb,dI,e6,eg,dH,dw,et,dE,dM,du,ed,dX,dl,e5,dW,bk],p [q,g,i,w,c,d,b,A,x,r,f,j,y,I,b3,J,cd,bY] [20,be,bz,bw,bx,bv,b8,b7,dz,bt,b9,ba,b2,ce,bA,ca,cg,bk],p [q,g,i,w,c,d,b,A,r,f,j,y,I,b3,J,cr,bR,bS] [20,be,bz,bw,bx,bv,b8,b7,bt,b9,ba,b2,ce,bA,ca,dn,cE,d3],p [q,g,i,w,c,d,b,A,r,f,j,y,I,b3,J,cr,b0,cj] [60,dr,eb,dI,e6,eg,dH,dw,dE,dM,du,ed,dX,dl,e5,et,dW,bk]]
@[reducible] def c15:List FQ.C:=[p [q,g,i,w,c,d,b,A,r,f,j,y,I,b3,J,cr,cd,bY] [20,be,bz,bw,bx,bv,b8,b7,bt,b9,ba,b2,ce,bA,ca,dz,cg,bk],p [q,g,i,w,c,d,b,A,r,f,j,y,I,b3,J,d2,bR,bS] [20,be,bz,bw,bx,bv,b8,b7,bt,b9,ba,b2,ce,bA,ca,dn,cE,d3],p [q,g,i,w,c,d,b,A,r,f,j,y,I,b3,J,d2,b0,cj] [60,dr,eb,dI,e6,eg,dH,dw,dE,dM,du,ed,dX,dl,e5,et,dW,bk],p [q,g,i,w,c,d,b,A,r,f,j,y,I,b3,J,d2,cd,bY] [20,be,bz,bw,bx,bv,b8,b7,bt,b9,ba,b2,ce,bA,ca,dz,cg,bk],p [q,g,i,w,c,d,b,A,r,f,j,y,I,b3,J,d9,bR,bS] [20,be,bz,bw,bx,bv,b8,b7,bt,b9,ba,b2,ce,bA,ca,dn,cE,d3],p [q,g,i,w,c,d,b,A,r,f,j,y,I,b3,J,d9,b0,cj] [60,dr,eb,dI,e6,eg,dH,dw,dE,dM,du,ed,dX,dl,e5,et,dW,bk],p [q,g,i,w,c,d,b,A,r,f,j,y,I,b3,J,d9,cd,bY] [20,be,bz,bw,bx,bv,b8,b7,bt,b9,ba,b2,ce,bA,ca,dz,cg,bk],p [q,g,i,w,c,d,b,A,r,f,j,y,I,b3,J,dk,bR,bS] [20,be,bz,bw,bx,bv,b8,b7,bt,b9,ba,b2,ce,bA,ca,dn,cE,d3],p [q,g,i,w,c,d,b,A,r,f,j,y,I,b3,J,dk,b0,cj] [60,dr,eb,dI,e6,eg,dH,dw,dE,dM,du,ed,dX,dl,e5,et,dW,bk],p [q,g,i,w,c,d,b,A,r,f,j,y,I,b3,J,dk,cd,bY] [20,be,bz,bw,bx,bv,b8,b7,bt,b9,ba,b2,ce,bA,ca,dz,cg,bk],p [q,g,i,w,c,d,b,A,r,f,j,y,I,b3,J,dU,bR,bS] [20,be,bz,bw,bx,bv,b8,b7,bt,b9,ba,b2,ce,bA,ca,dn,cE,d3],p [q,g,i,w,c,d,b,A,r,f,j,y,I,b3,J,dU,b0,cj] [60,dr,eb,dI,e6,eg,dH,dw,dE,dM,du,ed,dX,dl,e5,et,dW,bk],p [q,g,i,w,c,d,b,A,r,f,j,y,I,b3,J,dU,cd,bY] [20,be,bz,bw,bx,bv,b8,b7,bt,b9,ba,b2,ce,bA,ca,dz,cg,bk],p [q,g,i,w,c,d,b,A,r,f,j,y,I,b3,J,eB,bR,bS] [20,be,bz,bw,bx,bv,b8,b7,bt,b9,ba,b2,ce,bA,ca,dn,cE,d3],p [q,g,i,w,c,d,b,A,r,f,j,y,I,b3,J,eB,b0,cj] [60,dr,eb,dI,e6,eg,dH,dw,dE,dM,du,ed,dX,dl,e5,et,dW,bk],p [q,g,i,w,c,d,b,A,r,f,j,y,I,b3,J,eB,cd,bY] [20,be,bz,bw,bx,bv,b8,b7,bt,b9,ba,b2,ce,bA,ca,dz,cg,bk],p [q,g,i,w,c,d,b,A,r,f,j,y,I,b3,J,eC,bR,bS] [20,be,bz,bw,bx,bv,b8,b7,bt,b9,ba,b2,ce,bA,ca,dn,cE,d3],p [q,g,i,w,c,d,b,A,r,f,j,y,I,b3,J,eC,b0,cj] [60,dr,eb,dI,e6,eg,dH,dw,dE,dM,du,ed,dX,dl,e5,et,dW,bk],p [q,g,i,w,c,d,b,A,r,f,j,y,I,b3,J,eC,cd,bY] [20,be,bz,bw,bx,bv,b8,b7,bt,b9,ba,b2,ce,bA,ca,dz,cg,bk],p [q,g,i,w,c,d,b,A,r,f,j,y,I,b3,J,eD,bR,bS] [20,be,bz,bw,bx,bv,b8,b7,bt,b9,ba,b2,ce,bA,ca,dn,cE,d3],p [q,g,i,w,c,d,b,A,r,f,j,y,I,b3,J,eD,b0,cj] [60,dr,eb,dI,e6,eg,dH,dw,dE,dM,du,ed,dX,dl,e5,et,dW,bk],p [q,g,i,w,c,d,b,A,r,f,j,y,I,b3,J,eD,cd,bY] [20,be,bz,bw,bx,bv,b8,b7,bt,b9,ba,b2,ce,bA,ca,dz,cg,bk],p [q,g,i,w,c,d,b,A,U,r,f,j,y,I,b3,J,hp,hq] [4,bb,e3,eS,eJ,eR,bd,bW,bh,eQ,bf,bc,eZ,eN,eG,bT,eP,eO],p [q,g,i,w,c,d,b,A,U,r,f,j,y,I,b3,J,hu,hv] [4,bb,e3,eS,eJ,eR,bd,bW,bh,eQ,bf,bc,eZ,eN,eG,bT,eP,eO],p [q,g,i,w,c,d,b,A,U,r,f,j,y,I,b3,J,hz,hA] [4,bb,e3,eS,eJ,eR,bd,bW,bh,eQ,bf,bc,eZ,eN,eG,bT,eP,eO],p [q,g,i,w,c,d,b,A,U,r,f,j,y,I,b3,J,hE,hF] [4,bb,e3,eS,eJ,eR,bd,bW,bh,eQ,bf,bc,eZ,eN,eG,bT,eP,eO],p [q,g,i,w,c,d,b,A,U,r,f,j,y,I,b3,J,hH,hI] [4,bb,e3,eS,eJ,eR,bd,bW,bh,eQ,bf,bc,eZ,eN,eG,bT,eP,eO],p [q,g,i,w,c,d,b,A,U,r,f,j,y,I,b3,J,hK,hL] [4,bb,e3,eS,eJ,eR,bd,bW,bh,eQ,bf,bc,eZ,eN,eG,bT,eP,eO],p [q,g,i,w,c,d,b,A,U,r,f,j,y,I,b3,J,hM,hN] [4,bb,e3,eS,eJ,eR,bd,bW,bh,eQ,bf,bc,eZ,eN,eG,bT,eP,eO],p [q,g,i,w,c,d,b,A,U,r,f,j,y,I,b3,J,hO,hP] [4,bb,e3,eS,eJ,eR,bd,bW,bh,eQ,bf,bc,eZ,eN,eG,bT,eP,eO],p [q,l,g,i,w,c,d,b,A,b1,r,f,j,y,I,b3,J,hQ] [20,bk,be,bz,bw,bx,bv,b8,b7,cg,bt,b9,ba,b2,ce,bA,ca,395470],p [q,l,i,w,c,d,b,h,e,x,b1,cu,d7,f,fi,hU,gz,eF] [6,dC,22146138,80394988,168738878,22175020,dG,fH,cB,28549353,59186962,112466,2253082,dL,dq,18595909,dt,d5]]
@[reducible] def c16:List FQ.C:=[p [q,l,i,w,c,d,b,h,e,x,b1,cu,d7,hW,gA,cD,gB,eF] [6,dC,22146138,80394988,168738878,22175020,dG,fH,cB,22820474,59186962,112466,2253082,d5,dL,dq,dt,d5],p [q,l,i,w,c,d,b,h,e,x,b1,cu,d7,gD,fi,hY,d8,eF] [6,dC,22146138,80394988,168738878,22175020,dG,fH,cB,15515095,59186962,112466,2253082,dL,dq,17807659,dt,d5],p [q,i,w,c,d,b,fR,h,e,U,x,cu,i1,gD,fi,gE,i2,eF] [3,4990616,25779506,gx,fa,fy,6082453,29992113504,bX,gb,3820836,cI,7208994,394125,752319,4967118,g0,3404550],p [q,l,g,bi,w,d,b,h,e,x,b1,b6,bV,i7,B,r,f,j] [4,bh,bb,362057880,124247768,35415092,bd,cL,bW,79094,77717356,31166328,45930420,149249912,-45930420,33299827,bf,bc],p [q,l,W,g,bi,w,c,d,b,h,e,x,b1,b6,bV,B,i8,gG] [20,bk,b9,be,cy,ft,fD,fz,b8,cA,b7,3099807,cg,fJ,b2,bA,bt,ba],p [q,l,w,c,d,b,h,e,x,b1,b6,B,bZ,f,V,D,it,b5] [12,df,39771712,eh,cC,db,119968454016,cb,16692776,37971736,36109912,-40201094,cI,dc,dd,de,fC,fe],p [q,l,o,c,b,A,x,b6,B,b4,bZ,f,V,D,I,b3,J,i9] [4,bh,100740572,cF,bd,bW,21849660,93463644,-5257664,3628156,eH,bf,bb,bc,25274620,cC,bT,54113868],p [q,l,o,c,b,A,b6,B,b4,bZ,f,V,D,it,I,b3,J,cr] [4,bh,100740572,cF,bd,bW,93463644,-5257664,3628156,eH,bf,bb,bc,54113868,25274620,cC,bT,21849660],p [q,l,c,d,b,h,e,b1,b6,bV,B,bZ,f,V,D,cr,l4,l5] [12,df,276366024,20553420,db,119968454016,cb,32845172,104184408,gr,-37637812,3361431,dc,dd,de,7357748,19277956,24094320],p [q,l,i,w,c,d,b,h,e,z,B,b4,bZ,f,V,D,l6,h5] [24,15652248,249388928,151763248,665943184,97712408,21044784,240106724736,120000000000,169816704,bA,-75943472,24719177,3153000,6018552,9032424,b2,47016636],p [q,l,w,c,d,b,h,e,b1,b6,bV,B,bZ,f,V,D,d2,l7] [4,bh,32125760,92122008,6851140,bd,cL,bW,17374376,2602376,14151392,-15758930,3128337,bf,bb,bc,847128,1607538],p [q,l,bi,w,c,b,h,e,b1,b6,bV,B,bZ,f,V,D,l8,ic] [8,dF,41106840,71028544,156839456,dK,79978969344,40000000000,41599892,12130008,cC,-34943430,8393023,dm,ds,dy,8755890,5156884],p [q,l,bi,w,c,d,b,h,e,b1,b6,bV,B,bZ,f,V,D,d9] [20,bk,cy,ft,fD,fz,b8,cA,b7,cg,fJ,b2,bA,bt,b9,be,ba,1020564],p [q,l,i,bi,w,c,b,h,e,b1,bV,B,bZ,f,V,D,cr,lc] [6,dC,6373146,30830130,62368914,117629592,dG,fH,cB,38156306,36642153,-29685766,7261683,dL,dq,dt,3088724,6956387],p [q,l,i,bi,w,bI,b,h,e,b1,bV,B,bZ,f,V,D,ld,lf] [2,fq,80544110,127906302,59999502,39209864,fu,cz,cf,50899058,gk,-50134694,12223027,fx,fF,fL,20894153,42298588],p [q,l,W,bi,w,c,d,b,h,e,b1,b6,bV,B,gH,cD,d0,cr] [20,bk,b9,cy,ft,fD,fz,b8,cA,b7,cg,fJ,b2,bA,bt,be,ba,1213341],p [q,l,W,g,i,w,c,b,z,x,dQ,B,ch,di,b4,dP,j,gI] [4,bh,bf,bb,gc,eV,cF,bd,bT,342327,489118,1467354,16660915,6145587,gp,fc,bc,bW],p [q,l,W,g,i,w,c,b,A,e,x,B,ch,b4,dP,j,cp,cq] [12,df,dc,dd,54021876,67130260,381827796,db,fH,g4,1026981,38340876,69886860,119112204,22118787,de,28803784,gy],p [q,l,W,g,w,c,b,A,e,x,b6,dQ,B,b4,dP,j,h1,lk] [4,bh,bf,bb,24853632,cF,bd,cz,d6,342327,75175188,23295620,59371532,gp,fc,bc,bT,18709444],p [q,W,g,bi,w,c,d,b,h,e,x,b6,bV,B,bR,bS,D,ij] [20,b9,be,cy,ft,fD,fz,b8,cA,b7,23305525,fJ,b2,bA,cE,d3,ba,bt],p [q,g,bi,w,c,d,b,h,e,x,b6,bV,B,bR,bS,D,ik,f] [20,be,cy,ft,fD,fz,b8,cA,b7,8683802,fJ,b2,bA,cE,d3,ba,bt,b9],p [q,W,g,bi,w,c,d,b,h,e,U,x,b6,bV,B,b0,D,im] [20,b9,be,cy,ft,fD,fz,b8,cA,b7,bk,9897143,fJ,b2,bA,cE,ba,bt],p [q,i,bi,w,c,d,b,M,U,x,bV,B,b0,D,bH,f,V,gI] [60,32831456,110448008,dI,1395825848,136053284,dH,ca,39130620,872640,188629924,dl,-309391488,du,dE,dM,dr,dw],p [q,c,d,b,A,e,U,x,B,b0,D,bH,f,V,cp,cq,b5,ll] [8,ef,eu,dK,cL,bT,dF,ev,er,ej,dy,dV,dm,ds,el,es,ea,cJ],p [q,i,bi,w,bI,b,A,e,U,bV,B,b0,D,bH,f,V,lm,ln] [6,31728412,383718906,179998506,117629592,dG,29992113504,7886496,dC,95456949,-213042909,-198879736,dt,36669081,dL,dq,43632,104951959],p [q,c,d,b,A,e,U,B,b0,D,bH,f,V,cp,cq,b5,cr,lp] [8,ef,eu,dK,cL,bT,dF,er,ej,dy,dV,dm,ds,el,es,ea,ev,cJ],p [q,c,d,b,A,e,U,B,b0,D,bH,f,V,cp,cq,b5,d2,lr] [8,ef,eu,dK,cL,bT,dF,er,ej,dy,dV,dm,ds,el,es,ea,ev,cJ],p [q,c,d,b,A,e,U,B,b0,D,bH,f,V,cp,cq,b5,d9,lv] [8,ef,eu,dK,cL,bT,dF,er,ej,dy,dV,dm,ds,el,es,ea,ev,cJ],p [q,c,d,b,A,e,U,B,b0,D,bH,f,V,cp,cq,b5,dk,ly] [8,ef,eu,dK,cL,bT,dF,er,ej,dy,dV,dm,ds,el,es,ea,ev,cJ],p [q,c,d,b,A,e,U,B,b0,D,bH,f,V,cp,cq,b5,dU,lB] [8,ef,eu,dK,cL,bT,dF,er,ej,dy,dV,dm,ds,el,es,ea,ev,cJ],p [q,c,d,b,A,e,U,B,b0,D,bH,f,V,cp,cq,b5,eB,lE] [8,ef,eu,dK,cL,bT,dF,er,ej,dy,dV,dm,ds,el,es,ea,ev,cJ],p [q,c,d,b,A,e,U,B,b0,D,bH,f,V,cp,cq,b5,eC,lH] [8,ef,eu,dK,cL,bT,dF,er,ej,dy,dV,dm,ds,el,es,ea,ev,cJ]]
@[reducible] def c17:List FQ.C:=[p [q,c,d,b,A,e,U,B,b0,D,bH,f,V,cp,cq,b5,eD,lK] [8,ef,eu,dK,cL,bT,dF,er,ej,dy,dV,dm,ds,el,es,ea,ev,cJ],p [q,i,c,b,A,e,U,B,b0,D,bH,f,V,cp,cq,b5,lX,hJ] [4,16628992,cF,bd,cz,d6,bh,gg,37095360,bc,eH,bf,bb,20789638,3638464,115099800,11647810,58176],p [q,c,d,b,A,e,U,B,b0,D,bH,f,V,cp,cq,b5,hG,lY] [4,g2,gl,bd,cz,d6,bh,ga,g6,bc,fW,bf,bb,g8,305150,fY,gm,cJ],p [q,c,d,b,A,e,U,B,b0,D,bH,f,V,cp,cq,b5,hB,lZ] [4,g2,gl,bd,cz,d6,bh,ga,g6,bc,fW,bf,bb,g8,305150,fY,gm,cJ],p [q,c,d,b,A,e,U,B,b0,D,bH,f,V,cp,cq,b5,hw,o0] [4,g2,gl,bd,cz,d6,bh,ga,g6,bc,fW,bf,bb,g8,305150,fY,gm,cJ],p [q,c,d,b,A,e,U,B,b0,D,bH,f,V,cp,cq,b5,hr,o1] [4,g2,gl,bd,cz,d6,bh,ga,g6,bc,fW,bf,bb,g8,305150,fY,gm,cJ],p [q,c,d,b,A,e,U,B,b0,D,bH,f,V,cp,cq,b5,hm,o2] [4,g2,gl,bd,cz,d6,bh,ga,g6,bc,fW,bf,bb,g8,305150,fY,gm,cJ],p [q,i,w,c,b,A,U,x,B,ch,b0,D,bH,f,V,I,b3,J] [4,e3,28798984,cF,bd,bW,bh,58176,12780292,36075912,37095360,bc,eH,bf,bb,-54364368,12780292,bT],p [q,o,b,A,e,U,x,dQ,bV,B,b0,D,bH,f,V,h0,b5,iq] [36,612152512,31567176,179952681024,47318976,23478372,523584,83476644,94637952,155791980,81490368,13548636,-19037385,4729500,9027828,15079256,705171824,956207484],p [q,bi,w,c,d,b,A,e,U,x,b6,B,b0,D,bH,f,V,h1] [4,293305968,66858696,57389072,69886860,bd,cz,d6,bh,58176,65638096,bA,-149269600,bc,27570501,bf,bb,b2],p [q,W,g,i,w,c,d,b,h,e,U,x,dQ,bV,B,ch,bY,D] [14,1839250,3510822,7633974,127978628,359793594,17548838,12276124,139963196352,70000000000,1336230,10442040,9978683,34061665,-4125616,20290821,7794248,5268914]]
@[reducible] def c18:List FQ.C:=[p [t,l,i,o,c,d,b,h,e,z,M,x,b1,d7,f,V,hT,gz,eE] [10,5448550,31064390,53278852,gO,30073300,7469440,gN,gT,33807158,ei,14653739,37728696,14444936,1105220,2372650,dg,3061880,dg],p [t,l,i,o,c,d,b,h,e,z,M,x,b1,d7,fj,hV,gA,gB,eE] [10,5448550,31064390,53278852,gO,30073300,7469440,gN,gT,33807158,ei,26091442,37728696,14444936,2372650,6082137,1105220,3061880,dg],p [t,l,i,o,c,d,b,h,e,z,M,x,b1,d7,gC,fj,hX,d8,eE] [10,5448550,31064390,53278852,gO,30073300,7469440,gN,gT,33807158,ei,35318705,37728696,14444936,1105220,2372650,4976917,3061880,dg],p [t,i,o,c,d,b,h,e,z,M,U,x,d7,V,gC,fj,gE,i0,eE] [10,31064390,53278852,gO,30073300,7469440,gN,gT,33807158,ei,5448550,70078505,14444936,1146843,1105220,1225807,em,3061880,dg],p [q,l,i,bi,w,bI,c,d,b,h,e,x,b1,cu,f,V,hT,gz,eE] [20,bk,bz,cy,bw,b2,bx,bv,b8,cA,b7,34862869,cg,68996892,b9,be,d5,ba,d5],p [q,l,i,bi,w,bI,c,d,b,h,e,x,b1,cu,fj,hV,gA,gB,eE] [20,bk,bz,cy,bw,b2,bx,bv,b8,cA,b7,62667882,cg,68996892,be,15085087,b9,ba,d5],p [q,l,i,bi,w,bI,c,d,b,h,e,x,b1,cu,gC,fj,hX,d8,eE] [20,bk,bz,cy,bw,b2,bx,bv,b8,cA,b7,85217895,cg,68996892,b9,be,12457587,ba,d5],p [q,i,bi,w,bI,c,d,b,h,e,U,x,cu,V,gC,fj,gE,i0,eE] [20,bz,cy,bw,b2,bx,bv,b8,cA,b7,bk,168101445,68996892,2596453,b9,2419007,103130496,ba,d5],p [q,l,W,i,bi,w,b,h,e,iv,iw,bV,B,b4,gH,cD,d0,li,fU] [2,fq,fx,80544110,127906302,59999502,fu,cz,cf,39209864,39209864,gk,-71028847,-30004905,12223027,fF,fL,104981047,31372980],p [q,l,W,g,i,c,b,A,e,iv,iw,x,dQ,B,b4,dP,j,h0,b5] [4,bh,bf,bb,66981546,cF,bd,cz,d6,d6,d6,342327,18037956,cC,gp,fc,bc,23418470,142156734]]
end _F960_0
private theorem _k0:FQ.allOk 2 _F960_0.c0=true:=by decide +kernel
private theorem _k1:FQ.allOk 4 _F960_0.c1=true:=by decide +kernel
private theorem _k2:FQ.allOk 5 _F960_0.c2=true:=by decide +kernel
private theorem _k3:FQ.allOk 6 _F960_0.c3=true:=by decide +kernel
private theorem _k4:FQ.allOk 6 _F960_0.c4=true:=by decide +kernel
private theorem _k5:FQ.allOk 7 _F960_0.c5=true:=by decide +kernel
private theorem _k6:FQ.allOk 8 _F960_0.c6=true:=by decide +kernel
private theorem _k7:FQ.allOk 9 _F960_0.c7=true:=by decide +kernel
private theorem _k8:FQ.allOk 14 _F960_0.c8=true:=by decide +kernel
private theorem _k9:FQ.allOk 15 _F960_0.c9=true:=by decide +kernel
private theorem _k10:FQ.allOk 16 _F960_0.c10=true:=by decide +kernel
private theorem _k11:FQ.allOk 16 _F960_0.c11=true:=by decide +kernel
private theorem _k12:FQ.allOk 17 _F960_0.c12=true:=by decide +kernel
private theorem _k13:FQ.allOk 17 _F960_0.c13=true:=by decide +kernel
private theorem _k14:FQ.allOk 17 _F960_0.c14=true:=by decide +kernel
private theorem _k15:FQ.allOk 17 _F960_0.c15=true:=by decide +kernel
private theorem _k16:FQ.allOk 17 _F960_0.c16=true:=by decide +kernel
private theorem _k17:FQ.allOk 17 _F960_0.c17=true:=by decide +kernel
private theorem _k18:FQ.allOk 18 _F960_0.c18=true:=by decide +kernel
end ProximityPrize.SubmissionBinaryLower
namespace ProximityPrize.SubmissionBinaryLower.B6430Wall1R.Point39
set_option autoImplicit false
set_option maxHeartbeats 24000000
set_option maxRecDepth 7200
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
theorem stP128high0x64 {P:ℤ} (hp0:128≤P):Rules53 .p P ⟨31351801,15676026,-24569925,6014660,6270902,-3106489,-3958896,0,544855,50,0,5000000000,-2990960,746944,110522,237265,306188⟩:=by
 constructor
 ·intro k r e w a H c b v i p T u z L xT yT h lev hb0 hz cost
  have hmin:128≤H:=by unfold Level53 at lev;split at lev<;>omega
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have G3:=h.q.he.1;have G7:=h.q.hc;have G8:=h.q.hL;have G9:=h.q.hi;have Y2:=h.q.hX;have Y6:=h.bi
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have h4:4∣k-r+w:=by have :=dvd_trans h.hd hb0;omega
  have hwke:2∣k+w-e:=by have:=h.q.hp;omega
  obtain ⟨ez,ezr,erz,kz,kwz,az,ar⟩:=h.noG hz
  simp only[Mode53.zero,Zero,Mode53.spec] at cost
  rcases cost with ⟨q1,q3,q4,w9⟩|⟨q1,q3,q4,w9,k9⟩|⟨q1,q3⟩|⟨q1,q3,q4⟩|⟨q1,q3⟩|⟨q1,q3,q4⟩|⟨q1,q3,q4⟩|⟨q1,q3⟩
  ·exact FQ.g14 _k8 0 G7 G3 G9 h.q.hr Y6 h.cz un ut ezr erz kz q3 q4 w9
  ·exact FQ.g15 _k9 0 G7 G3 G9 h.q.hr Y6 un ut hmin ezr erz kz q3 q4 w9 k9
  ·exact FQ.g15 _k9 1 G7 G8 Y2 G3 G9 h.q.hr Y6 h.cz un ut hmin ezr erz q1 q3
  ·exact FQ.g15 _k9 2 G7 G8 Y2 G3 G9 h.q.hr Y6 un ut hmin ezr erz q1 q3 q4
  ·exact FQ.g15 _k9 3 G7 G8 Y2 G3 G9 Y6 h.cz un ut hmin ezr erz hz.hw q1 q3
  ·exact FQ.g15 _k9 4 G7 G8 G9 Y6 h.cz un ut uv hmin ez kz kwz q1 q3 q4
  ·exact FQ.g15 _k9 5 G7 G8 Y2 G9 Y6 un ut uv hmin ez kz kwz q1 q3 q4
  ·exact FQ.g15 _k9 6 G7 G8 Y2 G9 Y6 h.cz un ut uv hmin ez kz kwz q1 q3
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hb0 hg ie hw hf hp cost
  have hmin:128≤H:=by unfold Level53 at lev;split at lev<;>omega
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have G3:=h.q.he.1;have G4:=h.q.he.2;have G7:=h.q.hc;have G8:=h.q.hL;have G9:=h.q.hi;have Y1:=h.q.ha;have Y2:=h.q.hX;have Y5:=h.cz;have Y6:=h.bi;have Y8:=h.so
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have h4:4∣k-r+w:=by have :=dvd_trans h.hd hb0;omega
  have hwke:2∣k+w-e:=by have:=h.q.hp;omega
  obtain ⟨ef,gr,her,lf⟩:=h.outside hg hw hf
  simp only[Mode53.far,Mode53.spec] at cost
  rcases costs53 cost hp with ⟨q1,q3⟩|⟨q1,q3,q4⟩|⟨q1,q3,q4⟩|⟨q1,q3⟩
  ·rcases hf with q0|q0
   ·exact FQ.g16 _k10 0 G7 G8 Y2 G4 G9 h.q.hK Y6 Y8 Y5 un ut uv hmin hg q3 q0
   ·exact FQ.g17 _k12 0 G7 G8 Y2 G4 G9 Y6 Y8 Y5 un ut uv av hmin hg q1 q3 q0
  ·rcases hf with q0|q0
   ·exact FQ.g16 _k10 1 G7 G8 Y2 G4 G9 Y6 Y8 Y5 un ut uv hmin hg q3 q4 q0
   ·exact FQ.g17 _k12 1 G7 G8 Y2 G4 G9 Y6 Y8 Y5 un ut uv av hmin hg q3 q4 q0
  ·rcases hf with q0|q0
   ·exact FQ.g16 _k10 2 G7 Y2 G4 G9 Y6 Y8 Y5 un ut uv hmin hg q1 q3 q4 q0
   ·rcases step53 r (129) with q2|q2
    ·rcases h.vCases with q7|⟨q7,t2,x6,m3,x7,m4⟩
     ·exact FQ.g17 _k12 2 G7 Y2 G3 G9 Y1 Y6 Y8 Y5 un ut hmin her q1 q3 q4 q0 q7
     ·exact _P fun z=>FQ.f6 _k3 0 hmin hg q1 q0 q2 t2 m3
    ·rcases splitMultiple53 h.hd (by decide) (8) with q7|q7
     ·rcases h.bucket hg with y1|⟨y1,w1⟩|⟨y1,w1⟩|⟨y1,w1⟩
      ·rcases splitMultiple53 hwke (by decide) (96) with y0|y0
       ·exact _P fun z=>FQ.f5 _k2 0 G4 hmin q1 q2 y0
       ·exact FQ.g16 _k10 3 G7 Y2 G9 Y6 Y8 Y5 un ut uv ie q1 q3 q4 q7 y1 y0
      ·exact FQ.g17 _k12 3 Y2 G4 G9 Y6 Y8 Y5 un ut uv av hmin q1 q3 q4 q0 y1 w1
      ·exact FQ.g17 _k12 4 Y2 G4 G9 Y6 Y8 Y5 un ut uv av hmin q1 q3 q4 q0 y1 w1
      ·exact FQ.g17 _k12 5 Y2 G4 G9 Y6 Y8 Y5 un ut uv av hmin q1 q3 q4 q0 y1 w1
     ·rcases step53 r (145) with y1|y1
      ·rcases h.vCases with y0|⟨y0,x4,p4,p2,p5,p6⟩
       ·exact FQ.g17 _k12 6 G7 Y2 G3 G9 Y1 Y6 Y8 Y5 un ut her q1 q3 q4 q0 q7 y0
       ·exact _P fun z=>FQ.f6 _k3 1 hg q1 q0 q7 y1 x4 p2
      ·rcases splitMultiple53 h.hd (by decide) (9) with y0|y0
       ·rcases h.bucket hg with y5|⟨y5,u0⟩|⟨y5,u0⟩|⟨y5,u0⟩
        ·rcases splitMultiple53 hwke (by decide) (108) with y2|y2
         ·exact _P fun z=>FQ.f5 _k2 1 G4 q1 q7 y1 y2
         ·exact FQ.g16 _k10 4 G7 Y2 G9 Y6 Y8 Y5 un ut uv ie q1 q3 q4 y0 y5 y2
        ·exact FQ.g17 _k12 7 Y2 G4 G9 Y6 Y8 Y5 un ut uv av q1 q3 q4 q0 q7 y5 u0
        ·exact FQ.g17 _k12 8 Y2 G4 G9 Y6 Y8 Y5 un ut uv av q1 q3 q4 q0 q7 y5 u0
        ·exact FQ.g17 _k12 9 Y2 G4 G9 Y6 Y8 Y5 un ut uv av q1 q3 q4 q0 q7 y5 u0
       ·rcases step53 r (161) with y5|y5
        ·rcases h.vCases with y2|⟨y2,u1,n6,p8,n7,n8⟩
         ·exact FQ.g17 _k12 10 G7 Y2 G3 G9 Y1 Y6 Y8 Y5 un ut her q1 q3 q4 q0 y0 y2
         ·exact _P fun z=>FQ.f6 _k3 2 hg q1 q0 y0 y5 u1 p8
        ·rcases splitMultiple53 h.hd (by decide) (10) with y2|y2
         ·rcases h.bucket hg with y8|⟨y8,x5⟩|⟨y8,x5⟩|⟨y8,x5⟩
          ·rcases splitMultiple53 hwke (by decide) (120) with y9|y9
           ·exact _P fun z=>FQ.f5 _k2 2 G4 q1 y0 y5 y9
           ·exact FQ.g16 _k10 5 G7 Y2 G9 Y6 Y8 Y5 un ut uv ie q1 q3 q4 y2 y8 y9
          ·exact FQ.g17 _k12 11 Y2 G4 G9 Y6 Y8 Y5 un ut uv av q1 q3 q4 q0 y0 y8 x5
          ·exact FQ.g17 _k12 12 Y2 G4 G9 Y6 Y8 Y5 un ut uv av q1 q3 q4 q0 y0 y8 x5
          ·exact FQ.g17 _k12 13 Y2 G4 G9 Y6 Y8 Y5 un ut uv av q1 q3 q4 q0 y0 y8 x5
         ·rcases step53 r (177) with y8|y8
          ·rcases h.vCases with y9|⟨y9,u2,n9,p9,Q0,Q1⟩
           ·exact FQ.g17 _k12 14 G7 Y2 G3 G9 Y1 Y6 Y8 Y5 un ut her q1 q3 q4 q0 y2 y9
           ·exact _P fun z=>FQ.f6 _k3 3 hg q1 q0 y2 y8 u2 p9
          ·rcases splitMultiple53 h.hd (by decide) (11) with y9|y9
           ·rcases h.bucket hg with t1|⟨t1,k2⟩|⟨t1,k2⟩|⟨t1,k2⟩
            ·rcases splitMultiple53 hwke (by decide) (132) with t0|t0
             ·exact _P fun z=>FQ.f5 _k2 3 G4 q1 y2 y8 t0
             ·exact FQ.g16 _k10 6 G7 Y2 G9 Y6 Y8 Y5 un ut uv ie q1 q3 q4 y9 t1 t0
            ·exact FQ.g17 _k12 15 Y2 G4 G9 Y6 Y8 Y5 un ut uv av q1 q3 q4 q0 y2 t1 k2
            ·exact FQ.g17 _k12 16 Y2 G4 G9 Y6 Y8 Y5 un ut uv av q1 q3 q4 q0 y2 t1 k2
            ·exact FQ.g17 _k12 17 Y2 G4 G9 Y6 Y8 Y5 un ut uv av q1 q3 q4 q0 y2 t1 k2
           ·rcases step53 r (193) with t1|t1
            ·rcases h.vCases with t0|⟨t0,u3,Q2,r0,Q3,Q4⟩
             ·exact FQ.g17 _k12 18 G7 Y2 G3 G9 Y1 Y6 Y8 Y5 un ut her q1 q3 q4 q0 y9 t0
             ·exact _P fun z=>FQ.f6 _k3 4 hg q1 q0 y9 t1 u3 r0
            ·rcases splitMultiple53 h.hd (by decide) (12) with t0|t0
             ·rcases h.bucket hg with t3|⟨t3,k3⟩|⟨t3,k3⟩|⟨t3,k3⟩
              ·exact FQ.g16 _k10 7 G7 Y2 G4 G9 Y6 Y8 Y5 un ut uv q1 q3 q4 t1 t0 t3
              ·exact FQ.g17 _k12 19 Y2 G4 G9 Y6 Y8 Y5 un ut uv av q1 q3 q4 q0 y9 t3 k3
              ·exact FQ.g17 _k12 20 Y2 G4 G9 Y6 Y8 Y5 un ut uv av q1 q3 q4 q0 y9 t3 k3
              ·exact FQ.g17 _k12 21 Y2 G4 G9 Y6 Y8 Y5 un ut uv av q1 q3 q4 q0 y9 t3 k3
             ·rcases step53 r (209) with t3|t3
              ·rcases h.vCases with t5|⟨t5,u4,Q5,r1,Q6,Q7⟩
               ·exact FQ.g17 _k12 22 G7 Y2 G3 G9 Y1 Y6 Y8 Y5 un ut her q1 q3 q4 q0 t0 t5
               ·exact _P fun z=>FQ.f6 _k3 5 hg q1 q0 t0 t3 u4 r1
              ·rcases splitMultiple53 h.hd (by decide) (13) with t5|t5
               ·rcases h.bucket hg with w3|⟨w3,k4⟩|⟨w3,k4⟩|⟨w3,k4⟩
                ·exact FQ.g16 _k10 8 G7 Y2 G4 G9 Y6 Y8 Y5 un ut uv q1 q3 q4 t3 t5 w3
                ·exact FQ.g17 _k12 23 Y2 G4 G9 Y6 Y8 Y5 un ut uv av q1 q3 q4 q0 t0 w3 k4
                ·exact FQ.g17 _k12 24 Y2 G4 G9 Y6 Y8 Y5 un ut uv av q1 q3 q4 q0 t0 w3 k4
                ·exact FQ.g17 _k12 25 Y2 G4 G9 Y6 Y8 Y5 un ut uv av q1 q3 q4 q0 t0 w3 k4
               ·rcases step53 r (225) with w3|w3
                ·rcases h.vCases with t6|⟨t6,u5,Q8,r2,Q9,J0⟩
                 ·exact FQ.g17 _k12 26 G7 Y2 G3 G9 Y1 Y6 Y8 Y5 un ut her q1 q3 q4 q0 t5 t6
                 ·exact _P fun z=>FQ.f6 _k3 6 hg q1 q0 t5 w3 u5 r2
                ·rcases splitMultiple53 h.hd (by decide) (14) with t6|t6
                 ·rcases h.bucket hg with w4|⟨w4,k5⟩|⟨w4,k5⟩|⟨w4,k5⟩
                  ·exact FQ.g16 _k10 9 G7 Y2 G4 G9 Y6 Y8 Y5 un ut uv q1 q3 q4 w3 t6 w4
                  ·exact FQ.g17 _k12 27 Y2 G4 G9 Y6 Y8 Y5 un ut uv av q1 q3 q4 q0 t5 w4 k5
                  ·exact FQ.g17 _k12 28 Y2 G4 G9 Y6 Y8 Y5 un ut uv av q1 q3 q4 q0 t5 w4 k5
                  ·exact FQ.g17 _k12 29 Y2 G4 G9 Y6 Y8 Y5 un ut uv av q1 q3 q4 q0 t5 w4 k5
                 ·rcases step53 r (241) with w4|w4
                  ·rcases h.vCases with t7|⟨t7,u6,J1,r3,J2,J3⟩
                   ·exact FQ.g17 _k12 30 G7 Y2 G3 G9 Y1 Y6 Y8 Y5 un ut her q1 q3 q4 q0 t6 t7
                   ·exact _P fun z=>FQ.f6 _k3 7 hg q1 q0 t6 w4 u6 r3
                  ·rcases splitMultiple53 h.hd (by decide) (15) with t7|t7
                   ·rcases h.bucket hg with w6|⟨w6,k6⟩|⟨w6,k6⟩|⟨w6,k6⟩
                    ·exact FQ.g16 _k10 10 G7 Y2 G4 G9 Y6 Y8 Y5 un ut uv q1 q3 q4 w4 t7 w6
                    ·exact FQ.g17 _k12 31 Y2 G4 G9 Y6 Y8 Y5 un ut uv av q1 q3 q4 q0 t6 w6 k6
                    ·exact FQ.g17 _k13 0 Y2 G4 G9 Y6 Y8 Y5 un ut uv av q1 q3 q4 q0 t6 w6 k6
                    ·exact FQ.g17 _k13 1 Y2 G4 G9 Y6 Y8 Y5 un ut uv av q1 q3 q4 q0 t6 w6 k6
                   ·rcases step53 r (257) with w6|w6
                    ·rcases h.vCases with t9|⟨t9,u7,J4,r4,J5,J6⟩
                     ·exact FQ.g17 _k13 2 G7 Y2 G3 G9 Y1 Y6 Y8 Y5 un ut her q1 q3 q4 q0 t7 t9
                     ·exact _P fun z=>FQ.f6 _k3 8 hg q1 q0 t7 w6 u7 r4
                    ·rcases splitMultiple53 h.hd (by decide) (16) with t9|t9
                     ·rcases h.bucket hg with w8|⟨w8,k7⟩|⟨w8,k7⟩|⟨w8,k7⟩
                      ·exact FQ.g16 _k10 11 G7 Y2 G4 G9 Y6 Y8 Y5 un ut uv q1 q3 q4 w6 t9 w8
                      ·exact FQ.g17 _k13 3 Y2 G4 G9 Y6 Y8 Y5 un ut uv av q1 q3 q4 q0 t7 w8 k7
                      ·exact FQ.g17 _k13 4 Y2 G4 G9 Y6 Y8 Y5 un ut uv av q1 q3 q4 q0 t7 w8 k7
                      ·exact FQ.g17 _k13 5 Y2 G4 G9 Y6 Y8 Y5 un ut uv av q1 q3 q4 q0 t7 w8 k7
                     ·rcases step53 r (273) with w8|w8
                      ·rcases h.vCases with w0|⟨w0,u8,J7,r5,J8,J9⟩
                       ·exact FQ.g17 _k13 6 G7 Y2 G3 G9 Y1 Y6 Y8 Y5 un ut her q1 q3 q4 q0 t9 w0
                       ·exact _P fun z=>FQ.f6 _k3 9 hg q1 q0 t9 w8 u8 r5
                      ·rcases splitMultiple53 h.hd (by decide) (17) with w0|w0
                       ·exact FQ.g17 _k13 7 Y2 G4 G9 Y6 Y8 Y5 un ut uv av cm q1 q3 q4 q0 w8 w0
                       ·rcases step53 r (289) with m5|m5
                        ·rcases h.vCases with m0|⟨m0,r6,F0,r7,F1,F2⟩
                         ·exact FQ.g17 _k13 8 G7 Y2 G3 G9 Y1 Y6 Y8 Y5 un ut her q1 q3 q4 q0 w0 m0
                         ·exact _P fun z=>FQ.f6 _k3 10 hg q1 q0 w0 m5 r6 r7
                        ·rcases splitMultiple53 h.hd (by decide) (18) with m0|m0
                         ·exact FQ.g17 _k13 9 Y2 G4 G9 Y6 Y8 Y5 un ut uv av cm q1 q3 q4 q0 m5 m0
                         ·rcases step53 r (305) with m6|m6
                          ·rcases h.vCases with m1|⟨m1,r8,F3,r9,F4,F5⟩
                           ·exact FQ.g17 _k13 10 G7 Y2 G3 G9 Y1 Y6 Y8 Y5 un ut her q1 q3 q4 q0 m0 m1
                           ·exact _P fun z=>FQ.f6 _k3 11 hg q1 q0 m0 m6 r8 r9
                          ·rcases splitMultiple53 h.hd (by decide) (19) with m1|m1
                           ·exact FQ.g17 _k13 11 Y2 G4 G9 Y6 Y8 Y5 un ut uv av cm q1 q3 q4 q0 m6 m1
                           ·rcases step53 r (321) with m7|m7
                            ·rcases h.vCases with m2|⟨m2,n0,F6,n1,F7,F8⟩
                             ·exact FQ.g17 _k13 12 G7 Y2 G3 G9 Y1 Y6 Y8 Y5 un ut her q1 q3 q4 q0 m1 m2
                             ·exact _P fun z=>FQ.f6 _k3 12 hg q1 q0 m1 m7 n0 n1
                            ·rcases splitMultiple53 h.hd (by decide) (20) with m2|m2
                             ·exact FQ.g17 _k13 13 Y2 G4 G9 Y6 Y8 Y5 un ut uv av cm q1 q3 q4 q0 m7 m2
                             ·rcases step53 r (337) with m8|m8
                              ·exact FQ.g17 _k13 14 G7 Y2 G9 Y6 Y8 Y5 un ut av hg her q1 q3 q4 q0 m2 m8
                              ·rcases splitMultiple53 h.hd (by decide) (21) with m9|m9
                               ·exact FQ.g17 _k13 15 Y2 G4 G9 Y6 Y8 Y5 un ut uv av cm q1 q3 q4 q0 m8 m9
                               ·rcases step53 r (353) with x0|x0
                                ·exact FQ.g17 _k13 16 G7 Y2 G9 Y6 Y8 Y5 un ut av hg her q1 q3 q4 q0 m9 x0
                                ·rcases splitMultiple53 h.hd (by decide) (22) with x1|x1
                                 ·exact FQ.g17 _k13 17 Y2 G4 G9 Y6 Y8 Y5 un ut uv av cm q1 q3 q4 q0 x0 x1
                                 ·rcases step53 r (369) with x2|x2
                                  ·exact FQ.g17 _k13 18 G7 Y2 G9 Y6 Y8 Y5 un ut av hg her q1 q3 q4 q0 x1 x2
                                  ·rcases splitMultiple53 h.hd (by decide) (23) with u9|u9
                                   ·exact FQ.g17 _k13 19 Y2 G4 G9 Y6 Y8 Y5 un ut uv av cm q1 q3 q4 q0 x2 u9
                                   ·rcases step53 r (385) with k0|k0
                                    ·exact FQ.g17 _k13 20 G7 Y2 G9 Y6 Y8 Y5 un ut av hg her q1 q3 q4 q0 u9 k0
                                    ·rcases splitMultiple53 h.hd (by decide) (24) with k1|k1
                                     ·exact FQ.g17 _k13 21 Y2 G4 G9 Y6 Y8 Y5 un ut uv av cm q1 q3 q4 q0 k0 k1
                                     ·exact FQ.g17 _k13 22 G7 Y2 G4 G9 Y6 Y8 Y5 un ut uv av hg q1 q3 q4 q0 k1
  ·exact FQ.g16 _k10 12 G8 Y2 G4 G9 Y6 Y5 un ut uv cm hmin ef gr hw q1 q3
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hg ie hk hs hv hL hX cost
  have hmin:128≤H:=by unfold Level53 at lev;split at lev<;>omega
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have G4:=h.q.he.2;have G7:=h.q.hc;have G9:=h.q.hi;have Y5:=h.cz;have Y6:=h.bi;have Y8:=h.so
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have rv:2*v≤r:=by have :=h.q.hv;have :=h.q.hr;by_cases t:v=1<;>[have :=hv t;skip]<;>omega
  obtain ⟨M,nu,lmu,xmu,nuq,rest,eqn⟩:=cost
  rcases h.step hg with q5|q5
  ·specialize eqn q5
   simp only[Mode53.spec,gSpec45,pSpec45] at eqn
   rcases eqn with ⟨wax0,wax1⟩|⟨wax0,wax1,wax2,wax3⟩|⟨wax0,wax1,wax2,wax3⟩|⟨wax0,wax1,wax2⟩
   ·rcases nu with q0|q0
    ·exact FQ.g18 _k18 0 G7 G4 G9 Y6 Y8 Y5 un ut uv av hmin hg hs hL hX wax0 wax1 q0
    ·exact FQ.g17 _k13 23 G7 G4 G9 Y6 Y8 Y5 un ut uv hmin hg hk hL xmu wax0 wax1 q0
   ·rcases nu with q0|q0
    ·exact FQ.g18 _k18 1 G7 G4 G9 Y6 Y8 Y5 un ut uv av hmin hg hs xmu wax0 wax1 wax3 q0
    ·exact FQ.g17 _k13 24 G7 G4 G9 Y6 Y8 Y5 un ut uv hmin hg hk wax0 wax1 wax2 wax3 q0
   ·rcases nu with q0|q0
    ·exact FQ.g18 _k18 2 G7 G4 G9 Y6 Y8 Y5 un ut uv av hmin hg hs lmu xmu wax0 wax3 q0
    ·exact FQ.g17 _k13 25 G7 G4 G9 Y6 Y8 Y5 un ut uv hmin hg hk lmu xmu wax0 wax3 q0
   ·rcases h.vCases with q0|⟨q0,q6,q8,y6,x9,p0⟩
    ·exact FQ.g16 _k10 13 G7 G9 h.q.hr h.q.hs Y6 Y5 un ut ue hmin hs q5 wax0 wax1 wax2 q0
    ·have vr:=hv q0
     rcases splitGap53 h.q.hp (by decide) (0) with q2|q2
     ·exact _P fun z=>FQ.f2 _k0 0 G4 vr q2
     ·exact FQ.g16 _k10 14 G7 G9 Y6 Y8 Y5 h.pay.pole.1 hmin ie hk q5 wax0 wax1 wax2 q0 p0 q2
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   rcases nu with q0|q0
   ·exact FQ.g18 _k18 3 G4 G9 Y6 Y8 Y5 un ut uv av cm hmin hs hX lmu xmu q5 y q0
   ·exact FQ.g17 _k13 26 G4 G9 Y6 Y8 Y5 un ut uv cm hmin hs rv lmu xmu q5 y q0
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hb0 high cost
  have hmin:128≤H:=by unfold Level53 at lev;split at lev<;>omega
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have F9:=h.pay.pole.1;have G4:=h.q.he.2;have G6:=h.q.hv.2;have G7:=h.q.hc;have G8:=h.q.hL;have G9:=h.q.hi;have Y2:=h.q.hX;have Y5:=h.cz;have Y6:=h.bi;have Y8:=h.so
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
  rcases h.bucket hg with q5|⟨q5,w7⟩|⟨q5,w7⟩|⟨q5,w7⟩
  ·specialize one q5
   simp only[Main,Mode53.spec,gSpec45,pSpec45] at one
   rcases one with ⟨wax0,wax1,wax2,wax3⟩|⟨wax0,wax1,wax2⟩|⟨wax0,wax1,wax2⟩|⟨wax0,wax1⟩|⟨wax0,wax1,wax2,wax3⟩|⟨wax0,wax1,wax2⟩|⟨wax0,wax1,wax2,_⟩|⟨wax0,wax1⟩
   ·exact _P fun z=>FQ.f9 _k7 0 h.q.hv.1 G6 h.q.ha h.b0 Y8 hmin hg hw high.eq wax0
   ·exact _P fun z=>FQ.f9 _k7 1 h.q.hv.1 G6 h.q.ha h.b0 Y8 hmin hg hw high.eq wax0
   ·exact FQ.g17 _k13 27 G7 Y2 h.q.hv.1 G6 Y8 Y5 un ut hmin hg ie la hw high.eq wax0 wax1 wax2
   ·exact FQ.g17 _k13 28 G7 G8 Y2 G4 G9 Y6 Y8 Y5 un ut uv av hmin hg high.eq wax0 wax1
   ·rcases splitMultiple53 hgap (by decide) (12) with q0|q0
    ·exact FQ.g17 _k13 29 G7 G9 Y6 Y8 Y5 un ut uv hmin hg ie high.eq wax0 wax1 wax2 wax3 q0
    ·rcases splitMultiple53 h.hd (by decide) (8) with q2|q2
     ·exact FQ.g17 _k13 30 G7 G4 G9 Y6 Y5 un ut av la high.eq q5 wax0 wax1 wax2 wax3 q0 q2
     ·rcases splitMultiple53 hgre (by decide) (-30) with q7|q7
      ·rcases splitMultiple53 hrp (by decide) (-15) with y1|y1
       ·rcases splitMultiple53 h.hd (by decide) (9) with y0|y0
        ·exact _P fun z=>FQ.f6 _k3 13 high.eq q5 q7 y1 y0
        ·rcases splitMultiple53 hgre (by decide) (-33) with y5|y5
         ·rcases splitMultiple53 hkpe (by decide) (25) with y2|y2
          ·exact FQ.g17 _k13 31 G7 G9 Y6 Y8 Y5 un ut ie high.eq q5 wax0 wax1 wax2 wax3 y0 y5 y2
          ·rcases splitMultiple53 h.hd (by decide) (10) with y8|y8
           ·exact FQ.g17 _k14 0 G7 G4 G9 Y6 Y8 Y5 un ut uv high.eq q5 wax0 wax1 wax2 wax3 y2 y8
           ·rcases splitMultiple53 hgap (by decide) (17) with y9|y9
            ·exact FQ.g17 _k14 1 G7 G9 Y6 Y8 Y5 un ut uv hg ie high.eq wax0 wax1 wax2 wax3 y8 y9
            ·rcases splitMultiple53 hkpe (by decide) (28) with t1|t1
             ·exact FQ.g17 _k14 2 G7 G9 Y6 Y5 un ut av hg ie la high.eq wax0 wax1 wax2 wax3 y9 t1
             ·rcases splitMultiple53 h.hd (by decide) (11) with t0|t0
              ·exact _P fun z=>FQ.f6 _k3 14 G4 wax0 y9 t1 t0
              ·exact FQ.g17 _k14 3 G7 G9 Y6 Y8 Y5 un ut uv hg ie la high.eq wax0 wax1 wax2 wax3 t0
         ·exact FQ.g17 _k14 4 G7 G4 G9 Y6 Y5 un ut av hg la high.eq wax0 wax1 wax2 wax3 y0 y5
       ·exact FQ.g16 _k10 15 G7 G9 Y6 Y8 Y5 un ut uv hg ie wax0 wax1 wax2 wax3 q2 y1
      ·exact FQ.g17 _k14 5 G7 G4 G9 Y6 Y5 un ut av hg la high.eq wax0 wax1 wax2 wax3 q2 q7
   ·exact FQ.g17 _k14 6 G7 G8 G4 G9 Y6 Y8 Y5 un ut uv av hmin hg high.eq wax0 wax1 wax2
   ·exact FQ.g16 _k10 16 G7 Y2 G4 G9 Y6 Y5 un ut uv hmin high.w2 high.w5 q5 wax0 wax1 wax2
   ·rcases se q5 wax0 with ⟨eq7,y7⟩|ge8
    ·try simp only at y7
     rcases h.mains60 high with ⟨q0,q6⟩|⟨q0,q6,q8,y6⟩|⟨q0,q6,q8,y6⟩|⟨q0,q6,q8,y6,x9⟩|⟨q0,q6,q8,y6,x9⟩
     ·exact FQ.g16 _k10 17 G7 G8 Y2 G4 G9 G6 Y6 Y5 uv hmin high.w2 high.w5 q5 wax0 wax1 q0
     ·rcases h.vCases with q2|⟨q2,q9,t8,t4,x8,y4⟩
      ·exact FQ.g17 _k14 7 G7 G8 Y2 G9 h.q.ha Y6 Y5 F9 ut hmin lm high.eq high.w2 q5 wax0 wax1 q2
      ·exact FQ.g17 _k14 8 G7 G8 Y2 G4 G9 Y6 Y5 F9 hmin high.eq high.w2 q5 wax0 wax1 q2 q9 y4
     ·rcases h.vCases with q2|⟨q2,q9,t8,t4,x8,y4⟩
      ·exact FQ.g17 _k14 9 G7 G8 Y2 G9 h.q.ha Y6 Y5 F9 ut hmin lm high.eq q5 wax0 wax1 q6 q2
      ·exact _P fun z=>FQ.f6 _k3 15 G4 G9 high.w2 q8 q2 q9
     ·rcases h.vCases with q2|⟨q2,q9,t8,t4,x8,y4⟩
      ·exact FQ.g17 _k14 10 G7 G8 Y2 h.q.he.1 G9 Y6 Y5 F9 ut hmin lm high.eq q5 wax0 wax1 q6 q2
      ·exact _P fun z=>FQ.f6 _k3 16 ie high.w2 q6 q2 q9
     ·rcases h.vCases with q2|⟨q2,q9,t8,t4,x8,y4⟩
      ·exact FQ.g17 _k14 10 G7 G8 Y2 h.q.he.1 G9 Y6 Y5 F9 ut hmin lm high.eq q5 wax0 wax1 q6 q2
      ·exact _P fun z=>FQ.f6 _k3 16 ie high.w2 q6 q2 q9
    ·exact FQ.g16 _k10 18 G7 G8 Y2 G4 G9 Y6 Y5 un ut uv hmin high.w2 high.w5 q5 wax1 ge8
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   rcases hb2 q5 with q0|⟨q0,q6⟩|q0
   ·exact FQ.g17 _k14 11 G8 Y2 G4 G9 Y6 Y8 Y5 un ut uv av hmin high.eq q5 w7 y q0
   ·exact FQ.g17 _k14 12 Y2 G4 G9 Y6 Y8 Y5 un ut uv av hmin high.eq q5 w7 y q0 q6
   ·exact FQ.g16 _k10 19 G8 Y2 G4 G9 Y6 Y5 un ut uv hmin high.w2 high.w5 q5 w7 y q0
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   rcases hb3 q5 with q0|⟨q0,q6,q8⟩|q0
   ·exact FQ.g17 _k14 13 G8 Y2 G4 G9 Y6 Y8 Y5 un ut uv av cm hmin high.eq q5 y q0
   ·rcases h.vCases with q2|⟨q2,q9,t8,t4,x8,y4⟩
    ·exact FQ.g17 _k14 14 G9 Y6 Y8 Y5 un ut cm hmin lm la high.eq high.w2 q5 y q6 q8 q2
    ·rcases splitMultiple53 hgap (by decide) (63) with q7|q7
     ·exact FQ.g17 _k14 15 G9 Y6 Y5 F9 cm hmin ie high.eq q5 y q0 q6 q8 q2 q9 y4 q7
     ·rcases splitMultiple53 h.hd (by decide) (8) with y1|y1
      ·exact _P fun z=>FQ.f8 _k6 0 G4 G6 high.eq high.w2 q5 q2 q9 q7 y1
      ·rcases splitMultiple53 hgap (by decide) (71) with y0|y0
       ·exact FQ.g17 _k14 16 G9 Y6 Y5 F9 cm ie high.eq q5 y q0 q6 q8 q2 q9 y4 y1 y0
       ·rcases splitMultiple53 h.hd (by decide) (9) with y5|y5
        ·exact _P fun z=>FQ.f8 _k6 1 G4 G6 high.eq high.w2 q5 q2 q9 y0 y5
        ·rcases splitMultiple53 hgap (by decide) (79) with y2|y2
         ·exact FQ.g17 _k14 17 G9 Y6 Y5 F9 cm ie high.eq q5 y q0 q6 q8 q2 q9 y4 y5 y2
         ·rcases splitMultiple53 h.hd (by decide) (10) with y8|y8
          ·exact _P fun z=>FQ.f8 _k6 2 G4 G6 high.eq high.w2 q5 q2 q9 y2 y8
          ·rcases splitMultiple53 hgap (by decide) (87) with y9|y9
           ·exact FQ.g17 _k14 18 G9 Y6 Y5 F9 cm ie high.eq q5 y q0 q6 q8 q2 q9 y4 y8 y9
           ·rcases splitMultiple53 h.hd (by decide) (11) with t1|t1
            ·exact _P fun z=>FQ.f8 _k6 3 G4 G6 high.eq high.w2 q5 q2 q9 y9 t1
            ·rcases splitMultiple53 hgap (by decide) (95) with t0|t0
             ·exact FQ.g17 _k14 19 G9 Y6 Y5 F9 cm ie high.eq q5 y q0 q6 q8 q2 q9 y4 t1 t0
             ·rcases splitMultiple53 h.hd (by decide) (12) with t3|t3
              ·exact _P fun z=>FQ.f8 _k6 4 G4 G6 high.eq high.w2 q5 q2 q9 t0 t3
              ·exact FQ.g17 _k14 20 G4 G9 Y6 Y5 F9 cm high.eq high.w2 q5 y q0 q6 q8 q2 q9 y4 t3
   ·exact FQ.g16 _k10 20 G8 Y2 G4 G9 Y6 Y5 un ut uv cm hmin high.w2 high.w5 q5 y q0
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   exact FQ.g17 _k14 21 G8 Y2 G4 G9 Y6 Y8 Y5 un ut uv av cm hmin high.eq high.w2 w7 y
theorem stP128range0x64 {P:ℤ} (hp0:128≤P):Rules53 .p P ⟨33638215,1819232,-29684566,7372929,7469954,-3691073,-4841122,0,652177,50,0,5000000000,-3535871,876866,131375,250773,376351⟩:=by
 constructor
 ·intro k r e w a H c b v i p T u z L xT yT h lev hb0 hz cost
  have hmin:128≤H:=by unfold Level53 at lev;split at lev<;>omega
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have F9:=h.pay.pole.1;have G3:=h.q.he.1;have G5:=h.q.hv.1;have G6:=h.q.hv.2;have G7:=h.q.hc;have G8:=h.q.hL;have Y2:=h.q.hX;have Y5:=h.cz;have Y6:=h.bi;have Y8:=h.so
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have h4:4∣k-r+w:=by have :=dvd_trans h.hd hb0;omega
  have hwke:2∣k+w-e:=by have:=h.q.hp;omega
  obtain ⟨ez,ezr,erz,kz,kwz,az,ar⟩:=h.noG hz
  simp only[Mode53.zero,Zero,Mode53.spec] at cost
  rcases cost with ⟨q1,q3,q4,w9⟩|⟨q1,q3,q4,w9,k9⟩|⟨q1,q3⟩|⟨q1,q3,q4⟩|⟨q1,q3⟩|⟨q1,q3,q4⟩|⟨q1,q3,q4⟩|⟨q1,q3⟩
  ·rcases h.zeros60 with ⟨q0,q6⟩|⟨q0,q6⟩|⟨q0,q6,q8,y6⟩|⟨q0,q6,q8,y6⟩|⟨q0,q6,q8,y6⟩|⟨q0,q6,q8,y6⟩|⟨q0,q6,q8,y6⟩
   ·exact FQ.g14 _k8 1 G7 G6 h.q.hr Y6 Y8 Y5 re un ezr q1 q3 q4 w9 q0
   ·rcases step53 k (-1) with q2|q2
    ·exact FQ.g14 _k8 2 G7 G3 G5 G6 Y8 Y5 F9 un ezr q1 q3 q4 w9 q2
    ·rcases h.vCases with q7|⟨q7,t2,x6,m3,x7,m4⟩
     ·exact FQ.g14 _k8 3 G7 h.q.hr Y6 Y5 F9 re ut erz q1 q3 q4 w9 q2 q7
     ·obtain ⟨ve,vr,vw,_⟩:=hz.hv q7
      exact FQ.g15 _k9 7 G7 h.q.hi Y6 Y5 F9 q1 q3 q4 w9 q6 q7 t2 m4 ve vr
   ·exact FQ.g15 _k9 8 G7 G3 G6 Y6 Y8 Y5 F9 ut erz q1 q3 q4 w9 q6 q8
   ·exact FQ.g15 _k9 8 G7 G3 G6 Y6 Y8 Y5 F9 ut erz q1 q3 q4 w9 q6 q8
   ·exact FQ.g15 _k9 8 G7 G3 G6 Y6 Y8 Y5 F9 ut erz q1 q3 q4 w9 q6 q8
   ·exact FQ.g15 _k9 8 G7 G3 G6 Y6 Y8 Y5 F9 ut erz q1 q3 q4 w9 q6 q8
   ·exact FQ.g15 _k9 8 G7 G3 G6 Y6 Y8 Y5 F9 ut erz q1 q3 q4 w9 q6 q8
  ·exact FQ.g15 _k9 9 G7 G3 G5 G6 Y6 Y8 un ut hmin ezr q1 q3 q4 w9 k9
  ·exact FQ.g15 _k9 10 G7 G8 Y2 G3 G5 G6 h.q.hr Y6 Y5 un ut hmin erz q1 q3
  ·exact FQ.g15 _k9 11 G7 G8 Y2 G3 G5 G6 Y6 un ut hmin ezr erz q1 q3 q4
  ·exact FQ.g15 _k9 12 G7 G8 Y2 G3 G6 Y6 Y5 un ut hmin ezr erz hz.hw q1 q3
  ·exact FQ.g15 _k9 13 G7 G8 G6 Y6 Y8 Y5 un ut hmin ez kz kwz q1 q3 q4
  ·exact FQ.g15 _k9 14 G7 G8 Y2 G6 Y6 Y8 un ut hmin ez kz kwz q1 q3 q4
  ·rcases splitGap53 h.q.hp (by decide) (31) with q0|q0
   ·exact _P fun z=>FQ.f7 _k5 0 G5 hmin ez kwz q1 q0
   ·rcases splitMultiple53 h.hd (by decide) (8) with q2|q2
    ·exact FQ.g15 _k9 15 G7 G8 Y2 G3 G6 Y6 Y8 Y5 un ut kz q1 q3 q0 q2
    ·exact FQ.g15 _k9 16 G7 G8 Y2 G6 h.q.hK Y6 Y5 un ut ez kz kwz q1 q3 q2
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hb0 hg ie hw hf hp cost
  have hmin:128≤H:=by unfold Level53 at lev;split at lev<;>omega
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have F9:=h.pay.pole.1;have G4:=h.q.he.2;have G5:=h.q.hv.1;have G6:=h.q.hv.2;have G7:=h.q.hc;have G8:=h.q.hL;have Y1:=h.q.ha;have Y2:=h.q.hX;have Y5:=h.cz;have Y6:=h.bi;have Y8:=h.so
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have h4:4∣k-r+w:=by have :=dvd_trans h.hd hb0;omega
  have hwke:2∣k+w-e:=by have:=h.q.hp;omega
  obtain ⟨ef,gr,her,lf⟩:=h.outside hg hw hf
  simp only[Mode53.far,Mode53.spec] at cost
  rcases costs53 cost hp with ⟨q1,q3⟩|⟨q1,q3,q4⟩|⟨q1,q3,q4⟩|⟨q1,q3⟩
  ·rcases hf with q0|q0
   ·exact FQ.g16 _k10 21 G7 G8 Y2 G4 G6 h.q.hK Y6 Y8 Y5 un ut uv hmin hg q3 q0
   ·exact FQ.g17 _k14 22 G7 G8 Y2 G4 G5 G6 Y1 Y6 Y8 Y5 un ut hmin hg q1 q3 q0
  ·rcases hf with q0|q0
   ·exact FQ.g16 _k10 22 G7 G8 Y2 G4 G6 Y6 Y8 Y5 un ut uv hmin hg q3 q4 q0
   ·exact FQ.g17 _k14 23 G7 G8 Y2 G4 G5 G6 Y1 Y6 Y8 Y5 un ut hmin hg q3 q4 q0
  ·rcases hf with q0|q0
   ·exact FQ.g16 _k10 23 G7 Y2 G4 G6 Y6 Y8 Y5 un ut uv hmin hg q1 q3 q4 q0
   ·rcases h.vCases with q2|⟨q2,q9,t8,t4,x8,y4⟩
    ·rcases h.bucket hg with q7|⟨q7,t2⟩|⟨q7,t2⟩|⟨q7,t2⟩
     ·exact FQ.g16 _k10 24 G7 Y2 Y6 Y5 un ut hmin ie ef her hw q1 q3 q4 q2 q7
     ·exact FQ.g17 _k14 24 Y2 G4 G5 G6 Y1 Y6 Y8 Y5 un ut hmin q1 q3 q4 q0 q7 t2
     ·exact FQ.g17 _k14 25 Y2 G4 G5 G6 Y1 Y6 Y8 Y5 un ut cm hmin q1 q3 q4 q0 q7
     ·exact FQ.g17 _k14 26 Y2 G4 G5 G6 Y1 Y6 Y8 Y5 un ut hmin q1 q3 q4 q0 q7 t2
    ·rcases step53 r (129) with q7|q7
     ·exact _P fun z=>FQ.f6 _k3 17 hmin hg q1 q0 q9 t4 q7
     ·rcases splitMultiple53 h.hd (by decide) (8) with y1|y1
      ·rcases h.bucket hg with y0|⟨y0,x4⟩|⟨y0,x4⟩|⟨y0,x4⟩
       ·rcases splitMultiple53 hwke (by decide) (96) with y5|y5
        ·exact _P fun z=>FQ.f5 _k2 0 G4 hmin q1 q7 y5
        ·exact FQ.g16 _k10 25 G7 Y2 G6 Y6 Y8 Y5 F9 ie q1 q3 q4 q2 y4 y1 y0 y5
       ·exact FQ.g17 _k14 27 Y2 G4 G6 Y6 Y8 Y5 F9 hmin q1 q3 q4 q0 q2 q9 y4 y0 x4
       ·exact FQ.g17 _k14 28 Y2 G4 G6 Y6 Y8 Y5 F9 hmin q1 q3 q4 q0 q2 q9 y4 y0 x4
       ·exact FQ.g17 _k14 29 Y2 G4 G6 Y6 Y8 Y5 F9 hmin q1 q3 q4 q0 q2 q9 y4 y0 x4
      ·rcases step53 r (145) with y0|y0
       ·exact _P fun z=>FQ.f6 _k3 18 hg q1 q0 q9 t4 y1 y0
       ·rcases splitMultiple53 h.hd (by decide) (9) with y5|y5
        ·rcases h.bucket hg with y2|⟨y2,u1⟩|⟨y2,u1⟩|⟨y2,u1⟩
         ·rcases splitMultiple53 hwke (by decide) (108) with y8|y8
          ·exact _P fun z=>FQ.f5 _k2 1 G4 q1 y1 y0 y8
          ·exact FQ.g16 _k10 26 G7 Y2 G6 Y6 Y8 Y5 F9 ie q1 q3 q4 q2 y4 y5 y2 y8
         ·exact FQ.g17 _k14 30 Y2 G4 G6 Y6 Y8 Y5 F9 q1 q3 q4 q0 q2 q9 y4 y1 y2 u1
         ·exact FQ.g17 _k14 31 Y2 G4 G6 Y6 Y8 Y5 F9 q1 q3 q4 q0 q2 q9 y4 y1 y2 u1
         ·exact FQ.g17 _k15 0 Y2 G4 G6 Y6 Y8 Y5 F9 q1 q3 q4 q0 q2 q9 y4 y1 y2 u1
        ·rcases step53 r (161) with y2|y2
         ·exact _P fun z=>FQ.f6 _k3 19 hg q1 q0 q9 t4 y5 y2
         ·rcases splitMultiple53 h.hd (by decide) (10) with y8|y8
          ·rcases h.bucket hg with y9|⟨y9,u2⟩|⟨y9,u2⟩|⟨y9,u2⟩
           ·rcases splitMultiple53 hwke (by decide) (120) with t1|t1
            ·exact _P fun z=>FQ.f5 _k2 2 G4 q1 y5 y2 t1
            ·exact FQ.g16 _k10 27 G7 Y2 G6 Y6 Y8 Y5 F9 ie q1 q3 q4 q2 y4 y8 y9 t1
           ·exact FQ.g17 _k15 1 Y2 G4 G6 Y6 Y8 Y5 F9 q1 q3 q4 q0 q2 q9 y4 y5 y9 u2
           ·exact FQ.g17 _k15 2 Y2 G4 G6 Y6 Y8 Y5 F9 q1 q3 q4 q0 q2 q9 y4 y5 y9 u2
           ·exact FQ.g17 _k15 3 Y2 G4 G6 Y6 Y8 Y5 F9 q1 q3 q4 q0 q2 q9 y4 y5 y9 u2
          ·rcases step53 r (177) with y9|y9
           ·exact _P fun z=>FQ.f6 _k3 20 hg q1 q0 q9 t4 y8 y9
           ·rcases splitMultiple53 h.hd (by decide) (11) with t1|t1
            ·rcases h.bucket hg with t0|⟨t0,u3⟩|⟨t0,u3⟩|⟨t0,u3⟩
             ·rcases splitMultiple53 hwke (by decide) (132) with t3|t3
              ·exact _P fun z=>FQ.f5 _k2 3 G4 q1 y8 y9 t3
              ·exact FQ.g16 _k10 28 G7 Y2 G6 Y6 Y8 Y5 F9 ie q1 q3 q4 q2 y4 t1 t0 t3
             ·exact FQ.g17 _k15 4 Y2 G4 G6 Y6 Y8 Y5 F9 q1 q3 q4 q0 q2 q9 y4 y8 t0 u3
             ·exact FQ.g17 _k15 5 Y2 G4 G6 Y6 Y8 Y5 F9 q1 q3 q4 q0 q2 q9 y4 y8 t0 u3
             ·exact FQ.g17 _k15 6 Y2 G4 G6 Y6 Y8 Y5 F9 q1 q3 q4 q0 q2 q9 y4 y8 t0 u3
            ·rcases step53 r (193) with t0|t0
             ·exact _P fun z=>FQ.f6 _k3 21 hg q1 q0 q9 t4 t1 t0
             ·rcases splitMultiple53 h.hd (by decide) (12) with t3|t3
              ·rcases h.bucket hg with t5|⟨t5,u4⟩|⟨t5,u4⟩|⟨t5,u4⟩
               ·exact FQ.g16 _k10 29 G7 Y2 G4 G6 Y6 Y8 Y5 F9 q1 q3 q4 q2 y4 t0 t3 t5
               ·exact FQ.g17 _k15 7 Y2 G4 G6 Y6 Y8 Y5 F9 q1 q3 q4 q0 q2 q9 y4 t1 t5 u4
               ·exact FQ.g17 _k15 8 Y2 G4 G6 Y6 Y8 Y5 F9 q1 q3 q4 q0 q2 q9 y4 t1 t5 u4
               ·exact FQ.g17 _k15 9 Y2 G4 G6 Y6 Y8 Y5 F9 q1 q3 q4 q0 q2 q9 y4 t1 t5 u4
              ·rcases step53 r (209) with t5|t5
               ·exact _P fun z=>FQ.f6 _k3 22 hg q1 q0 q9 t4 t3 t5
               ·rcases splitMultiple53 h.hd (by decide) (13) with w3|w3
                ·rcases h.bucket hg with t6|⟨t6,u5⟩|⟨t6,u5⟩|⟨t6,u5⟩
                 ·exact FQ.g16 _k10 30 G7 Y2 G4 G6 Y6 Y8 Y5 F9 q1 q3 q4 q2 y4 t5 w3 t6
                 ·exact FQ.g17 _k15 10 Y2 G4 G6 Y6 Y8 Y5 F9 q1 q3 q4 q0 q2 q9 y4 t3 t6 u5
                 ·exact FQ.g17 _k15 11 Y2 G4 G6 Y6 Y8 Y5 F9 q1 q3 q4 q0 q2 q9 y4 t3 t6 u5
                 ·exact FQ.g17 _k15 12 Y2 G4 G6 Y6 Y8 Y5 F9 q1 q3 q4 q0 q2 q9 y4 t3 t6 u5
                ·rcases step53 r (225) with t6|t6
                 ·exact _P fun z=>FQ.f6 _k3 23 hg q1 q0 q9 t4 w3 t6
                 ·rcases splitMultiple53 h.hd (by decide) (14) with w4|w4
                  ·rcases h.bucket hg with t7|⟨t7,u6⟩|⟨t7,u6⟩|⟨t7,u6⟩
                   ·exact FQ.g16 _k10 31 G7 Y2 G4 G6 Y6 Y8 Y5 F9 q1 q3 q4 q2 y4 t6 w4 t7
                   ·exact FQ.g17 _k15 13 Y2 G4 G6 Y6 Y8 Y5 F9 q1 q3 q4 q0 q2 q9 y4 w3 t7 u6
                   ·exact FQ.g17 _k15 14 Y2 G4 G6 Y6 Y8 Y5 F9 q1 q3 q4 q0 q2 q9 y4 w3 t7 u6
                   ·exact FQ.g17 _k15 15 Y2 G4 G6 Y6 Y8 Y5 F9 q1 q3 q4 q0 q2 q9 y4 w3 t7 u6
                  ·rcases step53 r (241) with t7|t7
                   ·exact _P fun z=>FQ.f6 _k3 24 hg q1 q0 q9 t4 w4 t7
                   ·rcases splitMultiple53 h.hd (by decide) (15) with w6|w6
                    ·rcases h.bucket hg with t9|⟨t9,u7⟩|⟨t9,u7⟩|⟨t9,u7⟩
                     ·exact FQ.g16 _k11 0 G7 Y2 G4 G6 Y6 Y8 Y5 F9 q1 q3 q4 q2 y4 t7 w6 t9
                     ·exact FQ.g17 _k15 16 Y2 G4 G6 Y6 Y8 Y5 F9 q1 q3 q4 q0 q2 q9 y4 w4 t9 u7
                     ·exact FQ.g17 _k15 17 Y2 G4 G6 Y6 Y8 Y5 F9 q1 q3 q4 q0 q2 q9 y4 w4 t9 u7
                     ·exact FQ.g17 _k15 18 Y2 G4 G6 Y6 Y8 Y5 F9 q1 q3 q4 q0 q2 q9 y4 w4 t9 u7
                    ·rcases step53 r (257) with t9|t9
                     ·exact _P fun z=>FQ.f6 _k3 25 hg q1 q0 q9 t4 w6 t9
                     ·rcases splitMultiple53 h.hd (by decide) (16) with w8|w8
                      ·rcases h.bucket hg with w0|⟨w0,u8⟩|⟨w0,u8⟩|⟨w0,u8⟩
                       ·exact FQ.g16 _k11 1 G7 Y2 G4 G6 Y6 Y8 Y5 F9 q1 q3 q4 q2 y4 t9 w8 w0
                       ·exact FQ.g17 _k15 19 Y2 G4 G6 Y6 Y8 Y5 F9 q1 q3 q4 q0 q2 q9 y4 w6 w0 u8
                       ·exact FQ.g17 _k15 20 Y2 G4 G6 Y6 Y8 Y5 F9 q1 q3 q4 q0 q2 q9 y4 w6 w0 u8
                       ·exact FQ.g17 _k15 21 Y2 G4 G6 Y6 Y8 Y5 F9 q1 q3 q4 q0 q2 q9 y4 w6 w0 u8
                      ·rcases step53 r (273) with w0|w0
                       ·exact _P fun z=>FQ.f6 _k3 26 hg q1 q0 q9 t4 w8 w0
                       ·rcases splitMultiple53 h.hd (by decide) (17) with m5|m5
                        ·exact FQ.g17 _k15 22 Y2 G4 G6 Y6 Y8 Y5 F9 cm q1 q3 q4 q0 q2 q9 y4 w0 m5
                        ·rcases step53 r (289) with m0|m0
                         ·exact _P fun z=>FQ.f6 _k3 27 hg q1 q0 q9 t4 m5 m0
                         ·rcases splitMultiple53 h.hd (by decide) (18) with m6|m6
                          ·exact FQ.g17 _k15 23 Y2 G4 G6 Y6 Y8 Y5 F9 cm q1 q3 q4 q0 q2 q9 y4 m0 m6
                          ·rcases step53 r (305) with m1|m1
                           ·exact _P fun z=>FQ.f6 _k3 28 hg q1 q0 q9 t4 m6 m1
                           ·rcases splitMultiple53 h.hd (by decide) (19) with m7|m7
                            ·exact FQ.g17 _k15 24 Y2 G4 G6 Y6 Y8 Y5 F9 cm q1 q3 q4 q0 q2 q9 y4 m1 m7
                            ·rcases step53 r (321) with m2|m2
                             ·exact _P fun z=>FQ.f6 _k3 29 hg q1 q0 q9 t4 m7 m2
                             ·rcases splitMultiple53 h.hd (by decide) (20) with m8|m8
                              ·exact FQ.g17 _k15 25 Y2 G4 G6 Y6 Y8 Y5 F9 cm q1 q3 q4 q0 q2 q9 y4 m2 m8
                              ·rcases step53 r (337) with m9|m9
                               ·exact _P fun z=>FQ.f6 _k3 30 hg q1 q0 q9 t4 m8 m9
                               ·rcases splitMultiple53 h.hd (by decide) (21) with x0|x0
                                ·exact FQ.g17 _k15 26 Y2 G4 G6 Y6 Y8 Y5 F9 cm q1 q3 q4 q0 q2 q9 y4 m9 x0
                                ·rcases step53 r (353) with x1|x1
                                 ·exact _P fun z=>FQ.f6 _k3 31 hg q1 q0 q9 t4 x0 x1
                                 ·rcases splitMultiple53 h.hd (by decide) (22) with x2|x2
                                  ·exact FQ.g17 _k15 27 Y2 G4 G6 Y6 Y8 Y5 F9 cm q1 q3 q4 q0 q2 q9 y4 x1 x2
                                  ·rcases step53 r (369) with u9|u9
                                   ·exact _P fun z=>FQ.f6 _k4 0 hg q1 q0 q9 t4 x2 u9
                                   ·rcases splitMultiple53 h.hd (by decide) (23) with k0|k0
                                    ·exact FQ.g17 _k15 28 Y2 G4 G6 Y6 Y8 Y5 F9 cm q1 q3 q4 q0 q2 q9 y4 u9 k0
                                    ·rcases step53 r (385) with k1|k1
                                     ·exact _P fun z=>FQ.f6 _k4 1 hg q1 q0 q9 t4 k0 k1
                                     ·rcases splitMultiple53 h.hd (by decide) (24) with p1|p1
                                      ·exact FQ.g17 _k15 29 Y2 G4 G6 Y6 Y8 Y5 F9 cm q1 q3 q4 q0 q2 q9 y4 k1 p1
                                      ·exact FQ.g17 _k15 30 G7 Y2 G4 G6 Y6 Y8 Y5 F9 hg q1 q3 q4 q0 q2 q9 y4 p1
  ·exact FQ.g16 _k11 2 G8 Y2 G4 h.q.hi Y6 Y5 un ut uv cm hmin ef gr hw q1 q3
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hg ie hk hs hv hL hX cost
  have hmin:128≤H:=by unfold Level53 at lev;split at lev<;>omega
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have G4:=h.q.he.2;have G5:=h.q.hv.1;have G6:=h.q.hv.2;have G7:=h.q.hc;have Y5:=h.cz;have Y6:=h.bi;have Y8:=h.so
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have rv:2*v≤r:=by have :=h.q.hv;have :=h.q.hr;by_cases t:v=1<;>[have :=hv t;skip]<;>omega
  obtain ⟨M,nu,lmu,xmu,nuq,rest,eqn⟩:=cost
  rcases h.step hg with q5|q5
  ·specialize eqn q5
   simp only[Mode53.spec,gSpec45,pSpec45] at eqn
   rcases eqn with ⟨wax0,wax1⟩|⟨wax0,wax1,wax2,wax3⟩|⟨wax0,wax1,wax2,wax3⟩|⟨wax0,wax1,wax2⟩
   ·rcases nu with q0|q0
    ·exact FQ.g18 _k18 4 G7 G4 G5 G6 h.q.ha Y6 Y8 Y5 un ut hmin hg hk hL hX wax0 wax1 q0
    ·exact FQ.g17 _k15 31 G7 G4 G6 Y6 Y8 Y5 un ut hmin hg hk hs hL xmu wax0 wax1 q0
   ·rcases nu with q0|q0
    ·exact FQ.g18 _k18 5 G7 G4 G5 G6 h.q.ha Y6 Y8 Y5 un ut hmin hg hk xmu wax0 wax1 wax3 q0
    ·exact FQ.g17 _k16 0 G7 G4 G6 Y6 Y8 Y5 un ut hmin hg hk hs wax0 wax1 wax2 wax3 q0
   ·rcases nu with q0|q0
    ·exact FQ.g18 _k18 6 G7 G4 G5 G6 h.q.ha Y6 Y8 Y5 un ut hmin hg hk lmu xmu wax0 wax3 q0
    ·exact FQ.g17 _k16 1 G7 G4 G6 Y6 Y8 Y5 un ut hmin hg hk hs lmu xmu wax0 wax3 q0
   ·rcases h.vCases with q0|⟨q0,q6,q8,y6,x9,p0⟩
    ·rcases step53 w (1) with q2|q2
     ·rcases step53 e (0) with q7|q7
      ·exact FQ.g16 _k11 3 G7 h.q.hr Y6 Y5 un ut uk hmin ie hs q5 wax0 wax1 wax2 q0 q7
      ·rcases step53 b (0) with y1|y1
       ·exact FQ.g16 _k11 4 G7 h.q.hi Y8 Y5 re un ut hmin hs q5 wax0 wax1 wax2 q0 q7 y1
       ·exact FQ.g16 _k11 5 G7 Y6 Y5 re un ut hmin hk q5 wax0 wax1 wax2 q0 q2 q7 y1
     ·exact FQ.g16 _k11 6 G7 G4 G5 G6 Y6 Y8 Y5 un ut hmin hk q5 wax0 wax1 wax2 q2
    ·have vr:=hv q0
     rcases splitGap53 h.q.hp (by decide) (0) with q2|q2
     ·exact _P fun z=>FQ.f2 _k0 0 G4 vr q2
     ·exact FQ.g16 _k11 7 G7 G6 Y6 Y8 Y5 h.pay.pole.1 hmin ie hk q5 wax0 wax1 wax2 q0 p0 q2
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   rcases nu with q0|q0
   ·exact FQ.g18 _k18 7 G4 G5 G6 h.q.ha Y6 Y8 Y5 un ut cm hmin hk hX lmu xmu q5 y q0
   ·exact FQ.g17 _k16 2 G4 G6 Y6 Y8 Y5 re un ut cm hmin hk rv lmu xmu q5 y q0
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hb0 high cost
  have hmin:128≤H:=by unfold Level53 at lev;split at lev<;>omega
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have F9:=h.pay.pole.1;have G4:=h.q.he.2;have G5:=h.q.hv.1;have G6:=h.q.hv.2;have G7:=h.q.hc;have G8:=h.q.hL;have G9:=h.q.hi;have Y2:=h.q.hX;have Y5:=h.cz;have Y6:=h.bi;have Y8:=h.so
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
  rcases h.bucket hg with q5|⟨q5,w7⟩|⟨q5,w7⟩|⟨q5,w7⟩
  ·specialize one q5
   simp only[Main,Mode53.spec,gSpec45,pSpec45] at one
   rcases one with ⟨wax0,wax1,wax2,wax3⟩|⟨wax0,wax1,wax2⟩|⟨wax0,wax1,wax2⟩|⟨wax0,wax1⟩|⟨wax0,wax1,wax2,wax3⟩|⟨wax0,wax1,wax2⟩|⟨wax0,wax1,wax2,_⟩|⟨wax0,wax1⟩
   ·exact _P fun z=>FQ.f9 _k7 0 G5 G6 h.q.ha h.b0 Y8 hmin hg hw high.eq wax0
   ·exact _P fun z=>FQ.f9 _k7 1 G5 G6 h.q.ha h.b0 Y8 hmin hg hw high.eq wax0
   ·exact FQ.g17 _k16 3 G7 Y2 G5 G6 Y8 Y5 un ut hmin hg ie la hw high.eq wax0 wax1 wax2
   ·exact FQ.g17 _k16 4 G7 G8 Y2 G5 G6 Y6 Y8 Y5 un ut hmin hg ie la high.eq wax0 wax1
   ·rcases splitMultiple53 hgre (by decide) (-25) with q0|q0
    ·rcases splitMultiple53 hgap (by decide) (13) with q2|q2
     ·rcases h.vCases with q7|⟨q7,t2,x6,m3,x7,m4⟩
      ·exact FQ.g17 _k16 5 G7 G6 Y6 Y8 Y5 un ut hmin hg ie high.eq wax0 wax1 wax2 wax3 q2 q7
      ·rcases splitMultiple53 hgap (by decide) (12) with y1|y1
       ·exact FQ.g17 _k16 6 G7 G9 Y6 Y5 F9 hmin ie high.eq q5 wax0 wax1 wax2 wax3 q7 t2 m4 y1
       ·rcases splitMultiple53 h.hd (by decide) (8) with y0|y0
        ·exact _P fun z=>FQ.f7 _k5 1 G4 hg high.eq wax0 t2 m3 y1 y0
        ·exact FQ.g17 _k16 7 G7 G9 Y6 Y5 F9 ie high.eq q5 wax0 wax1 wax2 wax3 q2 q7 t2 m4 y0
     ·rcases splitMultiple53 h.hd (by decide) (8) with q7|q7
      ·exact _P fun z=>FQ.f6 _k4 2 high.eq q5 q0 q2 q7
      ·rcases splitMultiple53 hgre (by decide) (-28) with y1|y1
       ·rcases splitMultiple53 hkpe (by decide) (22) with y0|y0
        ·exact FQ.g17 _k16 8 G7 Y6 Y8 Y5 un ut hg ie la high.eq wax0 wax1 wax2 wax3 q7 y1 y0
        ·rcases splitMultiple53 h.hd (by decide) (9) with y5|y5
         ·exact FQ.g17 _k16 9 G7 G4 G6 Y6 Y8 Y5 un ut uv high.eq q5 wax0 wax1 wax2 wax3 y0 y5
         ·rcases splitMultiple53 hgap (by decide) (16) with y2|y2
          ·exact FQ.g17 _k16 10 G7 G6 Y6 Y8 Y5 un ut hg ie la high.eq wax0 wax1 wax2 wax3 y5 y2
          ·rcases splitMultiple53 hkpe (by decide) (25) with y8|y8
           ·exact FQ.g17 _k16 11 G7 G5 G6 Y6 Y5 un ut hg ie la high.eq wax0 wax1 wax2 wax3 y2 y8
           ·rcases splitMultiple53 h.hd (by decide) (10) with y9|y9
            ·exact _P fun z=>FQ.f6 _k4 3 G4 wax0 y2 y8 y9
            ·exact FQ.g17 _k16 12 G7 G5 G6 Y6 Y8 Y5 un ut hg ie la high.eq wax0 wax1 wax2 wax3 y9
       ·exact FQ.g17 _k16 13 G7 G4 G5 G6 Y6 Y5 un ut hg la high.eq wax0 wax1 wax2 wax3 q7 y1
    ·rcases splitMultiple53 hrp (by decide) (-14) with q2|q2
     ·exact FQ.g17 _k16 14 G7 G4 G5 G6 h.q.ha Y5 un ut hg la high.eq wax0 wax1 wax2 wax3 q0 q2
     ·exact _P fun z=>FQ.f6 _k4 4 hmin hg high.eq q0 q2
   ·rcases splitMultiple53 hrp (by decide) (-20) with q0|q0
    ·rcases splitMultiple53 h.hd (by decide) (8) with q2|q2
     ·exact FQ.g18 _k18 8 G7 G8 G4 G5 G6 Y5 un ut yn ya la high.eq q5 wax0 wax1 wax2 q0 q2
     ·exact FQ.g17 _k16 15 G7 G8 G5 G6 Y6 Y8 Y5 un ut hg ie la high.eq wax0 wax1 wax2 q2
    ·exact FQ.g16 _k11 8 G7 G8 G6 Y6 Y8 Y5 un ut uv hmin hg ie wax0 wax1 wax2 q0
   ·exact FQ.g16 _k11 9 G7 Y2 G4 G6 Y6 Y5 un ut uv hmin high.w2 high.w5 q5 wax0 wax1 wax2
   ·rcases se q5 wax0 with ⟨eq7,y7⟩|ge8
    ·try simp only at y7
     rcases h.mains60 high with ⟨q0,q6⟩|⟨q0,q6,q8,y6⟩|⟨q0,q6,q8,y6⟩|⟨q0,q6,q8,y6,x9⟩|⟨q0,q6,q8,y6,x9⟩
     ·exact FQ.g17 _k16 16 G7 G8 Y2 G4 G6 Y6 Y5 uv hmin lm high.eq high.w2 high.w5 q5 wax0 wax1 q0
     ·exact FQ.g17 _k16 17 G7 G8 Y2 G4 G6 Y6 Y5 F9 ut hmin high.eq high.w2 q5 wax0 wax1 q6 q8
     ·rcases h.vCases with q2|⟨q2,q9,t8,t4,x8,y4⟩
      ·exact FQ.g18 _k18 9 G7 G8 Y2 G4 Y6 Y5 F9 ut yn ya hmin lm high.eq q5 wax0 wax1 q6 q2
      ·exact _P fun z=>FQ.f6 _k3 15 G4 G9 high.w2 q8 q2 q9
     ·exact FQ.g17 _k16 18 G7 G8 Y2 G6 Y6 Y5 F9 ut hmin ie lm high.eq q5 wax0 wax1 q6 q8
     ·exact FQ.g17 _k16 18 G7 G8 Y2 G6 Y6 Y5 F9 ut hmin ie lm high.eq q5 wax0 wax1 q6 q8
    ·exact FQ.g16 _k11 10 G7 G8 Y2 G4 G6 Y6 Y5 un ut uv hmin high.w2 high.w5 q5 wax1 ge8
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   rcases hb2 q5 with q0|⟨q0,q6⟩|q0
   ·exact FQ.g17 _k16 19 G8 Y2 G5 G6 Y6 Y8 Y5 un ut hmin ie la high.eq q5 w7 y q0
   ·exact FQ.g17 _k16 20 Y2 G5 G6 Y6 Y8 Y5 un ut hmin ie la high.eq q5 w7 y q0 q6
   ·exact FQ.g16 _k11 11 G8 Y2 G4 G6 Y6 Y5 un ut uv hmin high.w2 high.w5 q5 w7 y q0
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   rcases hb3 q5 with q0|⟨q0,q6,q8⟩|q0
   ·exact FQ.g17 _k16 21 G8 Y2 G5 G6 Y6 Y8 Y5 un ut cm hmin ie la high.eq q5 y q0
   ·rcases h.mains60 high with ⟨q2,q9⟩|⟨q2,q9,t8,t4⟩|⟨q2,q9,t8,t4⟩|⟨q2,q9,t8,t4,x8⟩|⟨q2,q9,t8,t4,x8⟩
    ·exact FQ.g17 _k16 22 G4 G5 G6 Y6 Y8 Y5 av cm hmin la high.eq q5 y q0 q6 q8 q2
    ·rcases h.vCases with q7|⟨q7,t2,x6,m3,x7,m4⟩
     ·rcases splitMultiple53 hgap (by decide) (64) with y1|y1
      ·exact FQ.g17 _k16 23 Y6 Y8 Y5 F9 ut cm hmin high.eq q5 y q0 q6 q8 q9 t8 q7 y1
      ·rcases splitMultiple53 htri (by decide) (-1) with y0|y0
       ·exact FQ.g17 _k16 24 G4 G5 G6 h.q.ha Y5 F9 ut cm la high.eq q5 y q0 q6 q8 y1 y0
       ·rcases splitMultiple53 h.hd (by decide) (8) with y5|y5
        ·exact _P fun z=>FQ.f6 _k4 5 G4 high.eq q5 y1 y0 y5
        ·rcases splitMultiple53 hgap (by decide) (72) with y2|y2
         ·exact FQ.g17 _k16 25 Y6 Y8 Y5 F9 ut cm high.eq q5 y q0 q6 q8 q9 t8 q7 y5 y2
         ·rcases splitMultiple53 h.hd (by decide) (9) with y8|y8
          ·exact _P fun z=>FQ.f6 _k4 6 G4 high.eq q5 y0 y2 y8
          ·rcases splitMultiple53 hgap (by decide) (80) with y9|y9
           ·exact FQ.g17 _k16 26 Y6 Y8 Y5 F9 ut cm high.eq q5 y q0 q6 q8 q9 t8 q7 y8 y9
           ·rcases splitMultiple53 h.hd (by decide) (10) with t1|t1
            ·exact _P fun z=>FQ.f6 _k4 7 G4 high.eq q5 y0 y9 t1
            ·rcases splitMultiple53 hgap (by decide) (88) with t0|t0
             ·exact FQ.g17 _k16 27 Y6 Y8 Y5 F9 ut cm high.eq q5 y q0 q6 q8 q9 t8 q7 t1 t0
             ·rcases splitMultiple53 h.hd (by decide) (11) with t3|t3
              ·exact _P fun z=>FQ.f6 _k4 8 G4 high.eq q5 y0 t0 t3
              ·rcases splitMultiple53 hgap (by decide) (96) with t5|t5
               ·exact FQ.g17 _k16 28 Y6 Y8 Y5 F9 ut cm high.eq q5 y q0 q6 q8 q9 t8 q7 t3 t5
               ·rcases splitMultiple53 h.hd (by decide) (12) with w3|w3
                ·exact _P fun z=>FQ.f6 _k4 9 G4 high.eq q5 y0 t5 w3
                ·rcases splitMultiple53 hgap (by decide) (104) with t6|t6
                 ·exact FQ.g17 _k16 29 Y6 Y8 Y5 F9 ut cm high.eq q5 y q0 q6 q8 q9 t8 q7 w3 t6
                 ·rcases splitMultiple53 h.hd (by decide) (13) with w4|w4
                  ·exact _P fun z=>FQ.f6 _k4 10 G4 high.eq q5 y0 t6 w4
                  ·rcases splitMultiple53 hgap (by decide) (112) with t7|t7
                   ·exact FQ.g17 _k16 30 Y6 Y8 Y5 F9 ut cm high.eq q5 y q0 q6 q8 q9 t8 q7 w4 t7
                   ·rcases splitMultiple53 h.hd (by decide) (14) with w6|w6
                    ·exact _P fun z=>FQ.f6 _k4 11 G4 high.eq q5 y0 t7 w6
                    ·rcases splitMultiple53 hgap (by decide) (120) with t9|t9
                     ·exact FQ.g17 _k16 31 Y6 Y8 Y5 F9 ut cm high.eq q5 y q0 q6 q8 q9 t8 q7 w6 t9
                     ·rcases splitMultiple53 h.hd (by decide) (15) with w8|w8
                      ·exact _P fun z=>FQ.f6 _k4 12 G4 high.eq q5 y0 t9 w8
                      ·rcases splitMultiple53 hgap (by decide) (128) with w0|w0
                       ·exact FQ.g17 _k17 0 Y6 Y8 Y5 F9 ut cm high.eq q5 y q0 q6 q8 q9 t8 q7 w8 w0
                       ·rcases splitMultiple53 h.hd (by decide) (16) with m5|m5
                        ·exact _P fun z=>FQ.f6 _k4 13 G4 high.eq q5 y0 w0 m5
                        ·rcases splitMultiple53 hrp (by decide) (-137) with m0|m0
                         ·rcases splitMultiple53 h.hd (by decide) (17) with m6|m6
                          ·exact _P fun z=>FQ.f4 _k1 0 G4 q5 y0 m0 m6
                          ·rcases splitMultiple53 hrp (by decide) (-145) with m1|m1
                           ·rcases splitMultiple53 h.hd (by decide) (18) with m7|m7
                            ·exact _P fun z=>FQ.f4 _k1 1 G4 q5 y0 m1 m7
                            ·rcases splitMultiple53 hrp (by decide) (-153) with m2|m2
                             ·rcases splitMultiple53 h.hd (by decide) (19) with m8|m8
                              ·exact _P fun z=>FQ.f4 _k1 2 G4 q5 y0 m2 m8
                              ·rcases splitMultiple53 hrp (by decide) (-161) with m9|m9
                               ·rcases splitMultiple53 h.hd (by decide) (20) with x0|x0
                                ·exact _P fun z=>FQ.f4 _k1 3 G4 q5 y0 m9 x0
                                ·rcases splitMultiple53 hrp (by decide) (-169) with x1|x1
                                 ·rcases splitMultiple53 h.hd (by decide) (21) with x2|x2
                                  ·exact _P fun z=>FQ.f4 _k1 4 G4 q5 y0 x1 x2
                                  ·exact FQ.g17 _k17 1 G4 Y6 Y5 F9 ut cm high.eq q5 y q0 q6 q8 q9 t8 q7 y0 x2
                                 ·exact FQ.g17 _k17 2 Y6 Y8 Y5 F9 ut cm high.eq q5 y q0 q6 q8 q9 t8 q7 x0 x1
                               ·exact FQ.g17 _k17 3 Y6 Y8 Y5 F9 ut cm high.eq q5 y q0 q6 q8 q9 t8 q7 m8 m9
                             ·exact FQ.g17 _k17 4 Y6 Y8 Y5 F9 ut cm high.eq q5 y q0 q6 q8 q9 t8 q7 m7 m2
                           ·exact FQ.g17 _k17 5 Y6 Y8 Y5 F9 ut cm high.eq q5 y q0 q6 q8 q9 t8 q7 m6 m1
                         ·exact FQ.g17 _k17 6 Y6 Y8 Y5 F9 ut cm high.eq q5 y q0 q6 q8 q9 t8 q7 m5 m0
     ·exact FQ.g17 _k17 7 G4 G6 Y6 Y5 F9 cm hmin high.eq high.w2 q5 y q0 q6 q8 q7 t2 m4
    ·rcases h.vCases with q7|⟨q7,t2,x6,m3,x7,m4⟩
     ·rcases step53 b (0) with y1|y1
      ·exact FQ.g17 _k17 8 G9 Y5 F9 ut cm hmin lm la high.eq q5 y q0 q6 q8 q9 q7 y1
      ·exact _P fun z=>FQ.f4 _k1 5 G4 Y6 q9 q7 y1
     ·exact _P fun z=>FQ.f6 _k3 15 G4 G9 high.w2 t8 q7 t2
    ·exact FQ.g17 _k17 9 G5 G6 Y6 Y8 Y5 F9 ut cm hmin ie high.eq q5 y q0 q6 q8 q9
    ·exact FQ.g17 _k17 9 G5 G6 Y6 Y8 Y5 F9 ut cm hmin ie high.eq q5 y q0 q6 q8 q9
   ·exact FQ.g16 _k11 12 G8 Y2 G4 G6 Y6 Y5 un ut uv cm hmin high.w2 high.w5 q5 y q0
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   exact FQ.g17 _k17 10 G8 Y2 G4 G6 Y6 Y8 Y5 un ut cm hmin lm la high.eq high.w2 w7 y
end ProximityPrize.SubmissionBinaryLower.B6430Wall1R.Point39
end ProofsStationaryP128Bound64
