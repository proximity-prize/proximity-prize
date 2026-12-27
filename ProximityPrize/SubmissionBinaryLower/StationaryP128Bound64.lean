import ProximityPrize.SubmissionBinaryLower.TMoveShape69
import ProximityPrize.SubmissionBinaryLower.TLongNarrow68
import ProximityPrize.SubmissionBinaryLower.AffineZero68
import ProximityPrize.SubmissionBinaryLower.Extra53
import ProximityPrize.SubmissionBinaryLower.FarkasCore
open ProximityPrize.SubmissionBinaryLower.JCells73
set_option linter.all false
set_option Elab.async false
private theorem jLb {a b:ℤ} (u:a<b→False):b≤a:=Int.not_lt.mp u
section ProofsTrialPrice73
set_option linter.all false
set_option Elab.async false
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
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ez,ezr,erz,kz,kwz,az,ar⟩:=h.noG hz
  simp only[Zero,trialSpec73] at jetCost
  change Zero45 _ _ _ _ _ at cost
  rcases cost with ⟨F,J,O,c4⟩|⟨F,J⟩|⟨F,J⟩|⟨F,J⟩|⟨F,J⟩
  ·rcases (Narrow73.zero0 jetCost F (by decide)) with ⟨D,S,V,a2⟩|⟨D,S,V,a2,e4⟩;linarith only[F,erz,ezr,h.q.hc,h.pay.pole.1,un,h.cz,J,a2];linarith only[F,erz,ezr,h.q.hc,h.pay.pole.1,un,J,e4,a2]
  ·rcases (Narrow73.zero1 jetCost F (by decide)) with ⟨D,S⟩|⟨D,S,V⟩;linarith only[erz,h.q.hc,ezr,h.pay.pole.1,un,h.cz,h.q.hL,S,F];linarith only[S,erz,h.q.hc,ezr,h.pay.pole.1,un,h.q.hL,V,F]
  ·rcases (Narrow73.zero2 jetCost F (by decide)) with ⟨D,S⟩
   ·linarith only[ezr,h.q.hc,erz,h.pay.pole.1,un,h.cz,h.q.hL,S,F]
  ·rcases (Narrow73.zero3 jetCost F (by decide)) with ⟨D,S⟩
   ·linarith only[ezr,h.q.hc,erz,h.pay.pole.1,un,h.cz,h.q.hL,S,F]
  ·rcases (Narrow73.zero4 jetCost F (by decide)) with ⟨D,S,V⟩|⟨D,S,V⟩|⟨D,S⟩
   ·rcases splitGap53 h.q.hp (by decide) (3) with I|I
    ·linarith only[I,h.q.hv.1,kwz,ez,F]
    ·rcases h.vCases with U|⟨U,a8,e1,c8,e2,c9⟩
     ·rcases h.zeros60 with ⟨l,b8⟩|⟨l,b8⟩|⟨l,b8,d8,h1⟩|⟨l,b8,d8,h1⟩|⟨l,b8,d8,h1⟩|⟨l,b8,d8,h1⟩|⟨l,b8,d8,h1⟩;linarith only[h.q.he.2,I,U,h.q.hc,h.b0,l,h.so,uk,h.cz,h.q.hL,V,F];rcases splitGap53 (remAeps73 a) (by decide) (0) with j|j;linarith only[h.so,ay,I,U,h.q.hc,h.b0,b8,h.q.hi,h.pay.pole.1,ut,h.cz,h.q.hL,j,V,D];rcases step53 k (0) with a1|a1;rcases step53 r (8) with s|s;linarith only[I,s,h.q.hc,U,h.pay.pole.1,ut,h.cz,h.q.hL,kz,V,F];linarith only[h.q.hv.1,h.so,ez,s,h.q.hc,h.b0,a1,h.pay.pole.1,ut,h.cz,h.q.hL,V,D];linarith only[h.q.hi,I,h.q.hc,a1,U,h.pay.pole.1,ut,h.cz,h.q.hL,ez,V,F];linarith only[h.q.he.2,b8,h.q.hc,h.b0,d8,h.so,h.pay.pole.1,ut,h.cz,h.q.hL,U,V,F];linarith only[b8,h.q.he.2,h.so,h.q.hc,h.b0,d8,h.pay.pole.1,ut,h.cz,h.q.hL,U,V,F];linarith only[h.q.he.2,b8,h.q.hc,h.b0,d8,h.so,h.pay.pole.1,ut,h.cz,h.q.hL,U,V,F];linarith only[h.q.he.2,h.so,ez,b8,h.q.hc,h.b0,d8,h.pay.pole.1,ut,h.cz,h.q.hL,h.q.hi,V,F];linarith only[h.q.he.2,h.so,ez,b8,h.q.hc,h.b0,d8,h.pay.pole.1,ut,h.cz,h.q.hL,h.q.hi,V,F]
     ·obtain ⟨ve,vr,vw,_⟩:=hz.hv U
      rcases h.neg hz with l|⟨l,b8⟩;linarith only[l,kz,ve,h.q.hc,U,h.q.hv.2,h.pay.pole.1,ut,h.cz,h.q.hL,V,F];linarith only[h.q.hv.2,b8,kz,h.q.hi,h.q.hc,ve,h.pay.pole.1,ut,h.cz,h.q.hL,V,F]
   ·linarith only[S,h.so,h.q.he.2,kwz,ez,h.q.hc,h.b0,h.q.hi,h.pay.pole.1,ut,h.q.hL,V,F]
   ·linarith only[ez,kwz,h.q.he.2,h.q.hc,h.q.hi,kz,h.pay.pole.1,ut,h.cz,h.q.hL,S,D]
 ·intro k r e w a H G c b v i p T u z L xT yT yW yJ h lev hb0 hg ie hw hf hp cost mix jetCost
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ef,gr,her,lf⟩:=h.outside hg hw hf
  simp only[trialSpec73] at jetCost
  obtain ⟨cost,more⟩:=cost
  rcases cost with ⟨F,J⟩|⟨F,J⟩|⟨F,J,O⟩|⟨F,J,O⟩|⟨F,J⟩;linarith only[h.q.he.2,h.b0,F,ie,her,gr,h.q.hi,h.so,h.pay.pole.1,ut,h.cz,h.q.hL,jetCost,cm];linarith only[h.so,F,h.q.hv.2,h.q.hi,her,gr,h.b0,ie,h.pay.pole.1,ut,h.cz,h.q.hL,jetCost,cm];linarith only[h.so,ie,h.q.he.2,her,gr,h.b0,cm,h.q.hi,h.pay.pole.1,ut,h.cz,h.q.hL,jetCost,ef];linarith only[hw,ie,h.q.he.2,her,gr,ut,cm,h.pay.pole.1,h.q.hi,h.cz,h.q.hL,jetCost,F];linarith only[hw,ie,h.q.he.2,her,gr,h.pay.pole.1,cm,h.q.hi,ut,h.cz,h.q.hL,jetCost,F]
 ·intro k r e w a H G c b v i p T u z L xT yT yW yJ h lev hg ie hk hs hv hL hX cost mix jetCost jlog
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have rv:2*v≤r:=h.twoV73 hv
  obtain ⟨N,nu3,lmu3,xmu3,nuq3,rest3,eqn3⟩:=jetCost
  obtain ⟨M,nu,lmu,xmu,nuq,rest,eqn⟩:=cost
  rcases h.step hg with Q|Q
  ·specialize eqn3 Q
   simp only[trialSpec73] at eqn3
   specialize eqn Q
   simp only[Mode53.spec,gSpec45,pSpec45] at eqn
   rcases eqn with ⟨K,W⟩|⟨K,W,o,a5⟩|⟨K,W,o,a5⟩|⟨K,W,o⟩
   ·rcases eqn3 with ⟨D,S⟩|⟨D,S,V,a2⟩|⟨D,S,V,a2⟩|⟨D,S,V⟩;rcases nu3 with I|I;linarith only[hk,h.q.hv.2,h.so,I,h.q.hc,h.b0,h.q.he.2,av,h.pay.pole.1,un,h.cz,D,S,lmu3,hg];linarith only[h.so,hk,h.q.hv.2,h.q.hi,I,h.q.hc,h.b0,h.q.he.2,h.pay.pole.1,ut,h.cz,D,S,lmu3,hg];rcases nu3 with I|I;linarith only[hk,h.q.hv.2,h.so,I,h.q.hc,h.b0,h.q.he.2,av,h.pay.pole.1,un,h.cz,hg,D,a2,S];linarith only[h.so,hk,h.q.hv.2,h.q.hi,I,h.q.hc,h.b0,h.q.he.2,h.pay.pole.1,ut,h.cz,hg,D,a2,S];rcases nu3 with I|I;linarith only[hk,h.q.hv.2,h.so,D,h.q.hc,h.b0,h.q.he.2,av,h.pay.pole.1,un,h.cz,hg,I,a2,lmu3];linarith only[h.so,hk,h.q.hv.2,h.q.hi,D,h.q.hc,h.b0,h.q.he.2,h.pay.pole.1,ut,h.cz,hg,I,a2,lmu3];rcases nu3 with I|I;linarith only[hk,h.q.hv.2,h.so,rv,I,h.q.hc,h.b0,h.q.he.2,av,h.pay.pole.1,un,h.cz,V,hg,lmu3];rcases nu with U|U;linarith only[h.so,hk,h.q.hv.2,U,h.q.hc,h.b0,av,h.q.he.2,h.pay.pole.1,un,h.cz,V,K,hg,D];linarith only[h.so,hk,h.q.hv.2,h.q.hi,h.q.hc,h.b0,h.q.he.2,h.pay.pole.1,ut,h.cz,V,K,hg,U,D]
   ·rcases eqn3 with ⟨D,S⟩|⟨D,S,V,a2⟩|⟨D,S,V,a2⟩|⟨D,S,V⟩;rcases nu3 with I|I;linarith only[hk,h.q.hv.2,h.so,I,h.q.hc,h.b0,h.q.he.2,av,h.pay.pole.1,un,h.cz,hg,S,D,W];linarith only[h.so,hk,h.q.hv.2,h.q.hi,I,h.q.hc,h.b0,h.q.he.2,h.pay.pole.1,ut,h.cz,hg,S,D,W];rcases nu3 with I|I;linarith only[hk,h.q.hv.2,h.so,I,h.q.hc,h.b0,h.q.he.2,av,h.pay.pole.1,un,h.cz,D,hg,a2,W];linarith only[h.so,hk,h.q.hv.2,h.q.hi,I,h.q.hc,h.b0,h.q.he.2,h.pay.pole.1,ut,h.cz,D,hg,a2,W];rcases nu3 with I|I;linarith only[hk,h.q.hv.2,h.so,D,h.q.hc,h.b0,h.q.he.2,av,h.pay.pole.1,un,h.cz,I,hg,a2,lmu3];linarith only[h.so,hk,h.q.hv.2,h.q.hi,D,h.q.hc,h.b0,h.q.he.2,h.pay.pole.1,ut,h.cz,I,hg,a2,lmu3];rcases nu3 with I|I;linarith only[hk,h.q.hv.2,h.so,rv,I,h.q.hc,h.b0,h.q.he.2,av,h.pay.pole.1,un,h.cz,V,hg,lmu3];rcases nu with U|U;linarith only[h.so,hk,h.q.hv.2,U,h.q.hc,h.b0,av,h.q.he.2,h.pay.pole.1,un,h.cz,V,hg,K,D];linarith only[h.so,hk,h.q.hv.2,h.q.hi,h.q.hc,h.b0,h.q.he.2,h.pay.pole.1,ut,h.cz,V,hg,K,U,D]
   ·rcases eqn3 with ⟨D,S⟩|⟨D,S,V,a2⟩|⟨D,S,V,a2⟩|⟨D,S,V⟩;rcases nu3 with I|I;linarith only[hk,h.q.hv.2,h.so,h.q.hc,h.b0,h.q.he.2,av,h.pay.pole.1,un,h.cz,hg,I,W,S,D];linarith only[h.so,hk,h.q.hv.2,h.q.hi,h.q.hc,h.b0,h.q.he.2,h.pay.pole.1,ut,h.cz,hg,I,W,S,D];rcases nu3 with I|I;linarith only[hk,h.q.hv.2,h.so,h.q.hc,h.b0,h.q.he.2,av,h.pay.pole.1,un,h.cz,hg,I,W,a2,D];linarith only[h.so,hk,h.q.hv.2,h.q.hi,h.q.hc,h.b0,h.q.he.2,h.pay.pole.1,ut,h.cz,hg,I,W,a2,D];rcases nu3 with I|I;linarith only[hk,h.q.hv.2,h.so,D,h.q.hc,h.b0,h.q.he.2,av,h.pay.pole.1,un,h.cz,hg,I,a2,lmu3];linarith only[h.so,hk,h.q.hv.2,h.q.hi,D,h.q.hc,h.b0,h.q.he.2,h.pay.pole.1,ut,h.cz,hg,I,a2,lmu3];rcases nu3 with I|I;linarith only[hk,h.q.hv.2,h.so,rv,I,h.q.hc,h.b0,h.q.he.2,av,h.pay.pole.1,un,h.cz,V,hg,lmu3];rcases nu with U|U;linarith only[h.so,hk,h.q.hv.2,U,h.q.hc,h.b0,av,h.q.he.2,h.pay.pole.1,un,h.cz,V,D,K,hg];linarith only[h.so,hk,h.q.hv.2,h.q.hi,h.q.hc,h.b0,h.q.he.2,h.pay.pole.1,ut,h.cz,V,D,K,hg,U]
   ·rcases eqn3 with ⟨D,S⟩|⟨D,S,V,a2⟩|⟨D,S,V,a2⟩|⟨D,S,V⟩
    ·rcases nu3 with I|I;linarith only[hk,h.q.hv.2,h.so,I,h.q.hc,h.b0,h.q.he.2,av,h.pay.pole.1,un,h.cz,hg,K,S,D];linarith only[h.so,hk,h.q.hv.2,h.q.hi,I,h.q.hc,h.b0,h.q.he.2,h.pay.pole.1,ut,h.cz,hg,K,S,D]
    ·rcases nu3 with I|I;linarith only[hk,h.q.hv.2,h.so,I,h.q.hc,h.b0,h.q.he.2,av,h.pay.pole.1,un,h.cz,hg,K,a2,D];linarith only[h.so,hk,h.q.hv.2,h.q.hi,I,h.q.hc,h.b0,h.q.he.2,h.pay.pole.1,ut,h.cz,hg,K,a2,D]
    ·rcases nu3 with I|I;linarith only[hk,h.q.hv.2,h.so,I,h.q.hc,h.b0,h.q.he.2,av,h.pay.pole.1,un,h.cz,hg,K,a2,D];linarith only[h.so,hk,h.q.hv.2,h.q.hi,I,h.q.hc,h.b0,h.q.he.2,h.pay.pole.1,ut,h.cz,hg,K,a2,D]
    ·rcases nu3 with I|I
     ·linarith only[hk,h.q.hv.2,h.so,rv,I,h.q.hc,h.b0,h.q.he.2,av,h.pay.pole.1,un,h.cz,V,hg,lmu3]
     ·rcases nu with U|U
      ·linarith only[h.so,hk,h.q.hv.2,U,h.q.hc,h.b0,av,h.q.he.2,h.pay.pole.1,un,h.cz,rv,V,lmu,hg]
      ·rcases nearDiv53 nuq3 with l|⟨l,b8⟩
       ·linarith only[h.so,hk,h.q.hv.2,h.q.hi,I,Q,h.b0,h.q.he.2,h.pay.pole.1,ut,h.cz,V,K,l,cm]
       ·rcases h.vCases with j|⟨j,d9,h8,h6,h9,i0⟩
        ·linarith only[re,j,hk,Q,h.q.hK,h.q.hs,h.pay.pole.1,ut,h.cz,V,K,cm]
        ·have vr:=hv j
         rcases nearDiv53 nuq with a1|⟨a1,e5⟩;linarith only[h.so,h.q.hv.2,hk,Q,h.b0,h.q.hi,h.q.he.2,h.pay.pole.1,ut,h.cz,V,K,a1,cm,U];rcases splitGap53 h.q.hp (by decide) (0) with s|s;linarith only[vr,h.q.he.2,s];linarith only[s,ie,h.q.hi,Q,h.b0,h.so,h.pay.pole.1,ut,h.cz,V,K,hk,cm,h.q.he.2]
  ·have y3:=rest3 (by omega)
   simp only[trialSpec73] at y3
   have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   rcases nu3 with D|D
   ·linarith only[hk,h.q.hv.2,h.so,rv,D,av,h.b0,h.q.he.2,cm,h.pay.pole.1,un,h.cz,y3,lmu3,Q]
   ·rcases nu with I|I
    ·linarith only[cm,hk,h.q.hv.2,rv,I,h.so,h.b0,h.q.he.2,h.pay.pole.1,un,h.cz,lmu,av,y3,Q]
    ·rcases h.bucket hg with U|⟨U,a8⟩|⟨U,a8⟩|⟨U,a8⟩
     ·linarith only[U,Q]
     ·linarith only[h.so,hk,h.q.hv.2,h.q.hi,D,h.q.he.2,h.b0,a8,h.pay.pole.1,ut,h.cz,rv,lmu3,y3,Q]
     ·rcases nearDiv53 nuq3 with l|⟨l,b8⟩
      ·linarith only[h.so,a8,h.q.hv.2,h.q.hi,D,hk,h.b0,h.q.he.2,h.pay.pole.1,ut,h.cz,l,lmu3,y3,U]
      ·rcases nearDiv53 nuq with j|⟨j,d9⟩
       ·linarith only[h.so,l,h.q.hv.2,h.q.hi,a8,h.b0,h.q.he.2,h.pay.pole.1,ut,h.cz,hk,j,y3,I,U]
       ·rcases h.vCases with a1|⟨a1,e5,j6,j7,j8,j9⟩
        ·linarith only[l,re,a1,h.q.hK,h.q.hs,h.pay.pole.1,ut,h.cz,a8,y3,hk,U]
        ·have vr:=hv a1
         rcases splitGap53 h.q.hp (by decide) (0) with s|s;linarith only[vr,h.q.he.2,s];linarith only[l,s,ie,h.q.hi,h.b0,h.so,h.pay.pole.1,ut,h.cz,hk,a8,y3,h.q.he.2,U]
     ·linarith only[h.so,hk,h.q.hv.2,h.q.hi,a8,D,h.b0,h.q.he.2,h.pay.pole.1,ut,h.cz,rv,lmu3,y3,cm]
 ·intro k r e w a H G c b v i p T u z L xT yT yW yJ h lev hb0 high cost restY mainY restJ mainJ jlog
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have hg:=high.hi
  have ie:=high.src
  have hw:r+1≤w:=high.hw
  obtain ⟨lm,la,lb⟩:=h.peak high
  obtain ⟨rest,hb2,hb3,one,se⟩:=cost
  rcases h.bucket hg with Q|⟨Q,c2⟩|⟨Q,c2⟩|⟨Q,c2⟩
  ·have extraJ:=mainJ Q
   simp only[Main,trialSpec73] at extraJ
   have extra:=mainY Q
   simp only[Main,TSpec62,skipSpec] at extra
   specialize one Q
   simp only[Main,Mode53.spec,gSpec45,pSpec45] at one
   rcases one with ⟨K,W,o,a5⟩|⟨K,W,o⟩|⟨K,W,o⟩|⟨K,W⟩|⟨K,W,o,a5⟩|⟨K,W,o⟩|⟨K,W,o,_⟩|⟨K,W⟩
   ·linarith only[hw,high.eq,h.b0,h.q.hv.2,h.q.hv.1,h.so,h.q.ha,K,hg]
   ·linarith only[h.q.hv.1,hw,h.q.hv.2,h.q.ha,h.so,h.b0,K,high.eq,hg]
   ·rcases (Narrow73.main2 extraJ K (by decide)) with ⟨D,S,V⟩
    ·linarith only[high.eq,h.so,av,h.q.hv.2,un,h.q.hc,h.b0,h.pay.pole.1,hg,la,h.cz,W,V,K]
   ·rcases (Narrow73.main3 extraJ K (by decide)) with ⟨D,S⟩
    ·rcases splitGap53 h.q.hp (by decide) (14) with I|I;rcases h.vCases with U|⟨U,a8,e1,c8,e2,c9⟩;rcases splitGap53 h.q.hp (by decide) (13) with l|l;linarith only[l,high.eq,h.q.hv.2,h.q.hv.1,h.q.ha,h.so,h.b0,h.q.he.2,hg,K];rcases step53 r (28) with j|j;linarith only[h.q.hv.1,high.eq,l,h.q.ha,ie,h.so,hg,j,h.b0,K];rcases step53 k (17) with a1|a1;rcases step53 i (0) with s|s;linarith only[s,h.q.hv.1,h.so,a1,j,h.b0,K];rcases h.highCash64 high with ⟨a3,e0⟩|a3|⟨a3,e0,h7,i1⟩|⟨a3,e0,h7,i1⟩;linarith only[h.q.hv.2,h.so,s,av,l,h.q.hc,a3,cm,ie,h.b0,h.cz,h.q.hL,high.eq,S,K];linarith only[h.q.hv.2,s,h.pay.pole.1,cm,j,Q,l,high.eq,ut,h.cz,h.q.hL,a3,S,K];linarith only[h.q.hv.1,high.eq,h.q.he.2,e0,h.q.hv.2,h.b0,h.so,hg,I,K];linarith only[h.q.hv.1,high.eq,h.so,h.q.he.2,h.b0,h7,hg,I,K];linarith only[h.q.hi,l,h.pay.pole.1,la,h.q.hc,h.b0,U,a1,K,high.eq,ut,h.cz,h.q.hL,S,h.q.he.2];linarith only[high.eq,a8,c8,I,hg,h.q.he.2,K];rcases h.vCases with U|⟨U,a8,e1,c8,e2,c9⟩;linarith only[I,h.q.he.1,K,Q,h.b0,U,h.pay.pole.1,ut,h.cz,h.q.hL,h.so,S,cm];linarith only[U,ie,high.eq,h.q.hi,I,Q,K,h.pay.pole.1,ut,h.cz,h.q.hL,a8,S,cm]
   ·rcases (Narrow73.main4 extraJ K (by decide)) with ⟨D,S,V,a2⟩
    ·linarith only[av,high.eq,h.b0,h.so,h.q.hv.2,h.q.hc,h.q.he.2,hg,h.pay.pole.1,un,h.cz,W,a2,K]
   ·rcases (Narrow73.main5 extraJ K (by decide)) with ⟨D,S,V⟩
    ·rcases splitGap53 h.q.hp (by decide) (11) with I|I;rcases h.vCases with U|⟨U,a8,e1,c8,e2,c9⟩;rcases splitGap53 h.q.hp (by decide) (10) with l|l;linarith only[h.q.hv.2,h.q.hv.1,l,h.q.ha,h.q.he.2,h.b0,hg,h.so,high.eq,K];rcases step53 k (20) with j|j;linarith only[ie,h.q.he.2,j,V,Q,h.so,cm,l,h.pay.pole.1,ut,h.cz,h.q.hL,h.b0,K];linarith only[h.q.hi,high.eq,U,h.q.he.2,V,h.q.hc,h.b0,la,l,h.pay.pole.1,ut,h.cz,h.q.hL,j,K];linarith only[I,a8,c8,h.q.he.2,hg,high.eq,K];linarith only[I,h.so,h.q.hi,V,Q,h.b0,ie,cm,h.pay.pole.1,ut,h.cz,h.q.hL,h.q.hv.2,K]
   ·clear * - K extra
    rcases extra with _|_|_|_|_|_|⟨_,_,_,bad⟩|_ <;> first | contradiction | omega
   ·rcases se Q K with ⟨eq7,y7⟩|ge8
    ·simp only at y7
     rcases extraJ with ⟨D,S,V,a2⟩|⟨D,S,V⟩|⟨D,S,V⟩|⟨D,S⟩|⟨D,S,V,a2⟩|⟨D,S,V⟩|⟨D,S,V,_⟩|⟨D,S⟩;linarith only[D,K];linarith only[D,K];linarith only[D,K];linarith only[D,K];linarith only[D,K];linarith only[D,K];linarith only[D,K];linarith only[h.q.hi,h.q.hv.2,h.q.he.2,Q,cm,high.w2,h.pay.pole.1,ut,h.cz,h.q.hL,high.w5,S,K]
    ·rcases (Narrow73.main7 extraJ K (by decide)) with ⟨D,S⟩
     ·linarith only[ge8,h.q.he.2,h.q.hv.2,h.q.hi,Q,cm,high.w2,h.pay.pole.1,ut,h.cz,h.q.hL,high.w5,S]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   have y3:=restJ (by omega)
   simp only[trialSpec73] at y3
   linarith only[av,high.eq,h.q.hv.2,c2,high.w2,h.b0,h.q.he.2,h.so,h.pay.pole.1,un,h.cz,h.q.hL,y3,Q]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   have y3:=restJ (by omega)
   simp only[trialSpec73] at y3
   linarith only[av,c2,h.q.hv.2,high.w2,high.eq,h.b0,h.q.he.2,h.so,h.pay.pole.1,un,h.cz,h.q.hL,y3,Q]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   have y3:=restJ (by omega)
   simp only[trialSpec73] at y3
   linarith only[av,high.eq,h.q.hv.2,high.w2,c2,h.b0,h.q.he.2,h.so,h.pay.pole.1,un,h.cz,h.q.hL,y3,cm]
end ProximityPrize.SubmissionBinaryLower.B6430Wall1R.Point39
end ProofsTrialPrice73

section ProofsStationaryP128Bound64
set_option linter.all false
set_option Elab.async false
namespace ProximityPrize.SubmissionBinaryLower
private def Yl:FQ.R:=.lt (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add WqN (.mul 6014660 QH)) (.mul 6270902 WD)) (.mul (-3106489) QF)) (.mul (-3958896) WO)) (.mul 544855 QQ)) QdB) (.mul 746944 Q4)) (.mul 110522 QS)) (.mul 237265 QP)) (.mul 306188 QK)) Qn
private def Yb:FQ.R:=.lt (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add WqN (.mul 6014660 QH)) (.mul 6270902 WD)) (.mul (-3106489) QF)) (.mul (-3958896) WO)) (.mul 544855 QQ)) QgU) QdB) (.mul (-2990960) Q0)) (.mul 746944 Q4)) (.mul 110522 QS)) (.mul 237265 QP)) (.mul 306188 QK)) Qn
private def Yc:FQ.R:=.le QH QW
private def Yd:FQ.R:=.eq QiB XK
private def Ye:FQ.R:=.le WGi Xhb
private def Uf:FQ.R:=.le WlB (.mul 2 (.k 96))
private def Jj:FQ.R:=.le (.mul 2 XgH) QwU
private def Jk:FQ.R:=.le WGD QH
private def Jl:FQ.R:=.le QI (.k 145)
private def Ug:FQ.R:=.le WGD QW
private def Uh:FQ.R:=.le (.add (.k 145) Q1) QI
private def Ui:FQ.R:=.le WlB (.mul 2 (.k 108))
private def Jm:FQ.R:=.le (.mul 2 (.add (.k 108) Q1)) QwU
private def Jo:FQ.R:=.le WQW QH
private def Jp:FQ.R:=.le QI (.k 161)
private def Uj:FQ.R:=.le (.add (.k 161) Q1) QI
private def Uk:FQ.R:=.le WlB (.mul 2 (.k 120))
private def Jq:FQ.R:=.le (.mul 2 (.add (.k 120) Q1)) QwU
private def Jr:FQ.R:=.le ZxS QH
private def Js:FQ.R:=.le QI (.k 177)
private def Ul:FQ.R:=.le ZxS QW
private def Um:FQ.R:=.le ZTj QI
private def Un:FQ.R:=.le WlB (.mul 2 (.k 132))
private def Jt:FQ.R:=.le QT W2K
private def Ju:FQ.R:=.le (.mul 2 (.add (.k 132) Q1)) QwU
private def Yh:FQ.R:=.le ZUA QT
private def Jv:FQ.R:=.le ZUA QH
private def Jw:FQ.R:=.le QI (.k 193)
private def Jx:FQ.R:=.le (.add (.k 193) Q1) QW
private def Jy:FQ.R:=.le QT Zf8
private def Yk:FQ.R:=.le W2H QT
private def Jz:FQ.R:=.le W2H QH
private def Yu:FQ.R:=.le QI (.k 209)
private def Yv:FQ.R:=.le (.add (.k 209) Q1) QW
private def Yw:FQ.R:=.le QT Xh9
private def Ym:FQ.R:=.le ZUB QT
private def Yx:FQ.R:=.le ZUB QH
private def Yy:FQ.R:=.le QI (.k 225)
private def Yz:FQ.R:=.le (.add (.k 225) Q1) QW
private def YA:FQ.R:=.le QT Xia
private def Yo:FQ.R:=.le Xh8 QT
private def YB:FQ.R:=.le Xh8 QH
private def YC:FQ.R:=.le QI (.k 241)
private def YD:FQ.R:=.le (.add (.k 241) Q1) QW
private def YE:FQ.R:=.le QT (.mul 16 Qsv)
private def Yp:FQ.R:=.le XJ4 QT
private def YF:FQ.R:=.le XJ4 QH
private def YG:FQ.R:=.le QI (.k 257)
private def YH:FQ.R:=.le QT Wyd
private def YI:FQ.R:=.le Wle QT
private def YJ:FQ.R:=.le Wle QH
private def YK:FQ.R:=.le QI (.k 273)
private def YL:FQ.R:=.le (.add (.k 273) Q1) QW
private def YM:FQ.R:=.le QT Wye
private def YN:FQ.R:=.le Wrn QT
private def YO:FQ.R:=.le Wrn QH
private def YP:FQ.R:=.le QI (.k 289)
private def YQ:FQ.R:=.le (.add (.k 289) Q1) QW
private def YR:FQ.R:=.le QT W2M
private def YS:FQ.R:=.le WGB QT
private def YT:FQ.R:=.le WGB QH
private def YU:FQ.R:=.le QI (.k 305)
private def YV:FQ.R:=.le (.add (.k 305) Q1) QW
private def YW:FQ.R:=.le QT W2N
private def YX:FQ.R:=.le WGC QT
private def YY:FQ.R:=.le WGC QH
private def YZ:FQ.R:=.le QI (.k 321)
private def Y0:FQ.R:=.le (.add (.k 321) Q1) QW
private def Y1:FQ.R:=.le QT WQX
private def Y2:FQ.R:=.le W2I QT
private def JA:FQ.R:=.le QW (.k 337)
private def Y3:FQ.R:=.le (.add (.k 337) Q1) QW
private def Y4:FQ.R:=.le QT ZxU
private def Y5:FQ.R:=.le ZUC QT
private def JB:FQ.R:=.le QW (.k 353)
private def Y6:FQ.R:=.le (.add (.k 353) Q1) QW
private def Y7:FQ.R:=.le QT Xib
private def JC:FQ.R:=.le ZxT QT
private def JD:FQ.R:=.le QW (.k 369)
private def Y8:FQ.R:=.le (.add (.k 369) Q1) QW
private def Y9:FQ.R:=.le QT ZUF
private def JE:FQ.R:=.le Zf7 QT
private def JF:FQ.R:=.le QW (.k 385)
private def Ja:FQ.R:=.le (.add (.k 385) Q1) QW
private def Jb:FQ.R:=.le QT (.mul 16 QBt)
private def Jc:FQ.R:=.le ZUD QT
private def Jd:FQ.R:=.eq Q3 (.sub WQs QW)
private def Je:FQ.R:=.le QmT (.mul 4 QkT)
private def JG:FQ.R:=.le ZVg QmT
private def Yg:FQ.R:=.eq QJ (.sub WGi Q5)
private def Jf:FQ.R:=.eq QW QH
private def JH:FQ.R:=.le (.add (.sub Zzi Q3) Qje) (.mul 2 (.neg Q6W))
private def JI:FQ.R:=.le XMC (.mul 2 (.neg Qsv))
private def Jg:FQ.R:=.le QH WQY
private def JJ:FQ.R:=.le XIP XKB
private def Jh:FQ.R:=.le (.add (.add QH Wk) V5) W25
private def JK:FQ.R:=.le WRe (.add (.add QH Wk) V5)
private def JL:FQ.R:=.le QmT (.mul 4 QtO)
private def JM:FQ.R:=.le XiR QmT
private def JN:FQ.R:=.le (.add (.add QH Wk) V5) (.mul 4 QrE)
private def Yt:FQ.R:=.eq QJW Qcr
private def JO:FQ.R:=.le XiR XgY
private def JP:FQ.R:=.le (.mul 4 W17) Ze4
private def JQ:FQ.R:=.le QW W2K
private def JR:FQ.R:=.le (.mul 2 (.add (.neg QFd) Q1)) XIP
private def JS:FQ.R:=.le (.mul 2 (.add (.neg Qsv) Q1)) Zg6
private def JT:FQ.R:=.le (.mul 2 (.add (.neg Q6W) Q1)) XIP
private def JU:FQ.R:=.le QmT (.mul 4 Wk5)
private def Yq:FQ.R:=.eq QF QhR
private def JV:FQ.R:=.le (.mul 4 WQk) Q3a
private def JW:FQ.R:=.le Q3 W2O
private def JX:FQ.R:=.le QmT (.mul 4 (.k 71))
private def JY:FQ.R:=.le (.mul 4 (.add (.k 71) Q1)) Q3a
private def JZ:FQ.R:=.le QmT (.mul 4 (.k 79))
private def J0:FQ.R:=.le (.mul 4 ZwJ) Q3a
private def J1:FQ.R:=.le Q3 W2J
private def J2:FQ.R:=.le QmT (.mul 4 (.k 87))
private def J3:FQ.R:=.le (.mul 4 Ze8) Q3a
private def J4:FQ.R:=.le Q3 W2K
private def J5:FQ.R:=.le QmT (.mul 4 (.k 95))
private def J6:FQ.R:=.le (.mul 4 (.add (.k 95) Q1)) Q3a
private def J7:FQ.R:=.le Q3 Zf8
private def Yf:FQ.R:=.lt (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.mul 33638215 WN) (.mul 1819232 QI)) (.mul (-29684566) QJ)) (.mul 7372929 QH)) (.mul 7469954 WD)) (.mul (-3691073) QF)) (.mul (-4841122) WO)) (.mul 652177 QQ)) QdB) (.mul 876866 Q4)) (.mul 131375 QS)) (.mul 250773 QP)) (.mul 376351 QK)) Qn
private def J8:FQ.R:=.le QpY Zxu
private def Ya:FQ.R:=.lt (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.mul 33638215 WN) (.mul 1819232 QI)) (.mul (-29684566) QJ)) (.mul 7372929 QH)) (.mul 7469954 WD)) (.mul (-3691073) QF)) (.mul (-4841122) WO)) (.mul 652177 QQ)) QgU) QdB) (.mul (-3535871) Q0)) (.mul 876866 Q4)) (.mul 131375 QS)) (.mul 250773 QP)) (.mul 376351 QK)) Qn
private def J9:FQ.R:=.le W2I QH
private def Ba:FQ.R:=.le QI (.k 337)
private def Bb:FQ.R:=.le ZUC QH
private def Bc:FQ.R:=.le QI (.k 353)
private def Bd:FQ.R:=.le ZxT QH
private def Be:FQ.R:=.le QI (.k 369)
private def Bf:FQ.R:=.le Zf7 QH
private def Bg:FQ.R:=.le QI (.k 385)
private def Ji:FQ.R:=.le QmT (.mul 4 QqQ)
private def Bh:FQ.R:=.le ZVg (.add (.sub W3A QF) VE)
private def Bi:FQ.R:=.le (.add (.sub Zzi Q3) Qje) XKA
private def Bj:FQ.R:=.le (.mul 4 W16) Wq3
private def Bk:FQ.R:=.le XIP (.mul 2 (.neg QrE))
private def Bl:FQ.R:=.le (.add (.add QH Wk) V5) (.mul 4 QCE)
private def Bm:FQ.R:=.le (.mul 4 WQe) (.add (.add QH Wk) V5)
private def Bo:FQ.R:=.le QmT QUJ
private def Bp:FQ.R:=.le Zyr QmT
private def Bq:FQ.R:=.le Zyr XgY
private def Br:FQ.R:=.le WRe Ze4
private def Bs:FQ.R:=.le (.mul 2 (.add (.neg QrE) Q1)) XIP
private def Bt:FQ.R:=.le XKv XIP
private def Bu:FQ.R:=.le Zg6 (.mul 2 WRx)
private def Bv:FQ.R:=.le XKv (.add (.sub Zzi Q3) Qje)
private def Bw:FQ.R:=.le (.mul 2 (.add WRx Q1)) XMC
private def Bx:FQ.R:=.le Zg6 (.mul 2 (.neg QSd))
private def By:FQ.R:=.le (.mul 2 (.add (.neg QSd) Q1)) Zg6
private def Bz:FQ.R:=.le QmT QPS
private def BA:FQ.R:=.le (.mul 4 W18) QmT
private def BB:FQ.R:=.le (.sub WrM QF) (.mul 2 Z3)
private def Yi:FQ.R:=.eq QW Qhn
private def BC:FQ.R:=.le (.mul 4 W18) Wq3
private def Yj:FQ.R:=.le XKu (.sub (.sub QgN Z9) QI)
private def BD:FQ.R:=.le QmT (.mul 4 (.k 72))
private def BE:FQ.R:=.le (.mul 4 XHY) Wq3
private def BF:FQ.R:=.le QmT (.mul 4 (.k 80))
private def BG:FQ.R:=.le (.mul 4 (.add (.k 80) Q1)) Wq3
private def BH:FQ.R:=.le QH W2J
private def BI:FQ.R:=.le QmT ZVl
private def BJ:FQ.R:=.le XLb Wq3
private def BK:FQ.R:=.le QmT (.mul 4 (.k 96))
private def BL:FQ.R:=.le (.mul 4 XgH) Wq3
private def BM:FQ.R:=.le QH Zf8
private def BN:FQ.R:=.le QmT (.mul 4 (.k 104))
private def BO:FQ.R:=.le (.mul 4 (.add (.k 104) Q1)) Wq3
private def BP:FQ.R:=.le QH Xh9
private def BQ:FQ.R:=.le QmT (.mul 4 (.k 112))
private def BR:FQ.R:=.le (.mul 4 (.add (.k 112) Q1)) Wq3
private def BS:FQ.R:=.le QH Xia
private def BT:FQ.R:=.le QmT (.mul 4 (.k 120))
private def BU:FQ.R:=.le (.mul 4 (.add (.k 120) Q1)) Wq3
private def BV:FQ.R:=.le QH (.mul 16 Qsv)
private def BW:FQ.R:=.le QmT Qwa
private def BX:FQ.R:=.le (.mul 4 W15) Wq3
private def BY:FQ.R:=.le QH Wyd
private def Yr:FQ.R:=.eq QH Qg4
private def Ys:FQ.R:=.le XKu XMu
private def BZ:FQ.R:=.le WyF (.mul 2 (.neg (.k 137)))
private def B0:FQ.R:=.le QJ Wye
private def B1:FQ.R:=.le WyF (.mul 2 (.neg (.k 145)))
private def B2:FQ.R:=.le QJ W2M
private def B3:FQ.R:=.le WyF (.mul 2 (.neg (.k 153)))
private def B4:FQ.R:=.le QJ W2N
private def B5:FQ.R:=.le WyF (.mul 2 (.neg (.k 161)))
private def B6:FQ.R:=.le QJ WQX
private def B7:FQ.R:=.le WyF (.mul 2 (.neg (.k 169)))
private def B8:FQ.R:=.le QJ ZxU
private def B9:FQ.R:=.le XKu (.sub WrM QF)
private def Ua:FQ.R:=.le (.mul 2 (.add (.neg (.k 169)) Q1)) Zg6
private def Ub:FQ.R:=.le (.mul 2 (.add (.neg (.k 161)) Q1)) Zg6
private def Uc:FQ.R:=.le (.mul 2 (.add (.neg (.k 153)) Q1)) Zg6
private def Ud:FQ.R:=.le (.mul 2 (.add (.neg (.k 145)) Q1)) Zg6
private def Ue:FQ.R:=.le (.mul 2 (.add (.neg (.k 137)) Q1)) Zg6
private abbrev UH:List FQ.C:=[⟨[QbV,Vi,Qgx],[1,1,1]⟩]
private theorem UF:FQ.allOk 2 UH=true:=by decide +kernel
private abbrev UI:List FQ.C:=[⟨[QbV,Yr,Ys,BZ,B0],[2,1,1,3,3]⟩,⟨[QbV,Yr,Ys,B1,B2],[2,1,1,3,3]⟩,⟨[QbV,Yr,Ys,B3,B4],[2,1,1,3,3]⟩,⟨[QbV,Yr,Ys,B5,B6],[2,1,1,3,3]⟩,⟨[QbV,Yr,Ys,B7,B8],[2,1,1,3,3]⟩,⟨[Xo,Qb,QZw,Qr,Qa3],[3,2,1,1,2]⟩]
private theorem UB:FQ.allOk 4 UI=true:=by decide +kernel
private abbrev US:List FQ.C:=[⟨[Qc3,Wfd,WpA,Vmx,Uf],[4,2,(-1),4,4]⟩,⟨[Qc3,WpA,Ug,Uh,Ui],[4,(-1),2,4,4]⟩,⟨[Qc3,WpA,VsX,Uj,Uk],[4,(-1),2,4,4]⟩,⟨[Qc3,WpA,Ul,Um,Un],[4,(-1),2,4,4]⟩]
private theorem UA:FQ.allOk 5 US=true:=by decide +kernel
private abbrev UT:List FQ.C:=[⟨[Wp6,Yc,Yd,Ye,ZvY,Vd,QmO],[10,12,1,6,10,(-6),2]⟩,⟨[Yc,Yd,Ye,Jk,Jl,Vd,QmO],[12,1,6,10,10,(-6),2]⟩,⟨[Yc,Yd,Ye,Jo,Jp,Vd,QmO],[12,1,6,10,10,(-6),2]⟩,⟨[Yc,Yd,Ye,Jr,Js,Vd,QmO],[12,1,6,10,10,(-6),2]⟩,⟨[Yc,Yd,Ye,Jv,Jw,Vd,QmO],[12,1,6,10,10,(-6),2]⟩,⟨[Yc,Yd,Ye,Jz,Yu,Vd,QmO],[12,1,6,10,10,(-6),2]⟩,⟨[Yc,Yd,Ye,Yx,Yy,Vd,QmO],[12,1,6,10,10,(-6),2]⟩,⟨[Yc,Yd,Ye,YB,YC,Vd,QmO],[12,1,6,10,10,(-6),2]⟩,⟨[Yc,Yd,Ye,YF,YG,Vd,QmO],[12,1,6,10,10,(-6),2]⟩,⟨[Yc,Yd,Ye,YJ,YK,Vd,QmO],[12,1,6,10,10,(-6),2]⟩,⟨[Yc,Yd,Ye,YO,YP,Vd,QmO],[12,1,6,10,10,(-6),2]⟩,⟨[Yc,Yd,Ye,YT,YU,Vd,QmO],[12,1,6,10,10,(-6),2]⟩,⟨[Yc,Yd,Ye,YY,YZ,Vd,QmO],[12,1,6,10,10,(-6),2]⟩,⟨[Yg,Jf,JH,JI,Jg],[(-1),1,1,3,1]⟩,⟨[Qc3,Yt,JO,JP,JQ],[16,1,4,4,4]⟩,⟨[Xo,Qa,Qdm,Qll,Qax,Vd],[2,1,1,1,(-3),1]⟩,⟨[Qew,Qdm,Qk9,Qax,Vd],[1,1,1,(-5),1]⟩,⟨[Wp6,Yc,Yd,Ye,Vd,QmO,ZvY],[10,12,1,6,(-6),2,10]⟩,⟨[Yc,Yd,Ye,Vd,QmO,Jk,Jl],[12,1,6,(-6),2,10,10]⟩,⟨[Yc,Yd,Ye,Vd,QmO,Jo,Jp],[12,1,6,(-6),2,10,10]⟩,⟨[Yc,Yd,Ye,Vd,QmO,Jr,Js],[12,1,6,(-6),2,10,10]⟩,⟨[Yc,Yd,Ye,Vd,QmO,Jv,Jw],[12,1,6,(-6),2,10,10]⟩,⟨[Yc,Yd,Ye,Vd,QmO,Jz,Yu],[12,1,6,(-6),2,10,10]⟩,⟨[Yc,Yd,Ye,Vd,QmO,Yx,Yy],[12,1,6,(-6),2,10,10]⟩,⟨[Yc,Yd,Ye,Vd,QmO,YB,YC],[12,1,6,(-6),2,10,10]⟩,⟨[Yc,Yd,Ye,Vd,QmO,YF,YG],[12,1,6,(-6),2,10,10]⟩,⟨[Yc,Yd,Ye,Vd,QmO,YJ,YK],[12,1,6,(-6),2,10,10]⟩,⟨[Yc,Yd,Ye,Vd,QmO,YO,YP],[12,1,6,(-6),2,10,10]⟩,⟨[Yc,Yd,Ye,Vd,QmO,YT,YU],[12,1,6,(-6),2,10,10]⟩,⟨[Yc,Yd,Ye,Vd,QmO,YY,YZ],[12,1,6,(-6),2,10,10]⟩,⟨[Yc,Yd,Ye,Vd,QmO,J9,Ba],[12,1,6,(-6),2,10,10]⟩,⟨[Yc,Yd,Ye,Vd,QmO,Bb,Bc],[12,1,6,(-6),2,10,10]⟩]
private theorem Uo:FQ.allOk 6 UT=true:=by decide +kernel
private abbrev UU:List FQ.C:=[⟨[Yc,Yd,Ye,Vd,QmO,Bd,Be],[12,1,6,(-6),2,10,10]⟩,⟨[Yc,Yd,Ye,Vd,QmO,Bf,Bg],[12,1,6,(-6),2,10,10]⟩,⟨[Yg,Jf,Bi,Bj,VcI],[1,2,2,3,2]⟩,⟨[Qc3,Yt,Bq,Br,VuF],[16,1,4,4,4]⟩,⟨[Wp6,Yc,Yg,Bv,Bw],[1,1,1,1,3]⟩,⟨[QbV,Yg,Yi,BC,Yj,VcI],[4,3,2,3,2,6]⟩,⟨[QbV,Yg,Yi,Yj,BE,Jg],[4,3,2,2,3,6]⟩,⟨[QbV,Yg,Yi,Yj,BG,BH],[4,3,2,2,3,6]⟩,⟨[QbV,Yg,Yi,Yj,BJ,VcH],[4,3,2,2,3,6]⟩,⟨[QbV,Yg,Yi,Yj,BL,BM],[4,3,2,2,3,6]⟩,⟨[QbV,Yg,Yi,Yj,BO,BP],[4,3,2,2,3,6]⟩,⟨[QbV,Yg,Yi,Yj,BR,BS],[4,3,2,2,3,6]⟩,⟨[QbV,Yg,Yi,Yj,BU,BV],[4,3,2,2,3,6]⟩,⟨[QbV,Yg,Yi,Yj,BX,BY],[4,3,2,2,3,6]⟩]
private theorem Uw:FQ.allOk 6 UU=true:=by decide +kernel
private abbrev UV:List FQ.C:=[⟨[Qk,Qmq,QvV,QLb,J8,VtW],[4,2,4,4,1,4]⟩,⟨[Qc3,WqF,Zdi,Yt,QA6,QnH,Bh,Vo9],[10,2,(-1),1,(-6),2,5,2]⟩]
private theorem UG:FQ.allOk 7 UV=true:=by decide +kernel
private abbrev UW:List FQ.C:=[⟨[Xo,Xe,QGc,Qdm,Yq,Qax,QRw,JV,JW],[6,2,1,2,2,(-10),(-2),3,6]⟩,⟨[Xo,Xe,QGc,Qdm,Yq,Qax,QRw,JY,XGK],[6,2,1,2,2,(-10),(-2),3,6]⟩,⟨[Xo,Xe,QGc,Qdm,Yq,Qax,QRw,J0,J1],[6,2,1,2,2,(-10),(-2),3,6]⟩,⟨[Xo,Xe,QGc,Qdm,Yq,Qax,QRw,J3,J4],[6,2,1,2,2,(-10),(-2),3,6]⟩,⟨[Xo,Xe,QGc,Qdm,Yq,Qax,QRw,J6,J7],[6,2,1,2,2,(-10),(-2),3,6]⟩]
private theorem UC:FQ.allOk 8 UW=true:=by decide +kernel
private abbrev UX:List FQ.C:=[⟨[Qj,Qp,Qc,Qk,Qb8,Qmq,QPK,Qf9,Jd,X99],[14,6,1,2,2,2,2,5,(-1),1]⟩,⟨[Qj,Qp,Qc,Qk,Qb8,Qmq,QPK,Qf9,Jd,Xdl],[14,6,1,2,2,1,2,5,(-1),1]⟩]
private theorem UD:FQ.allOk 9 UX=true:=by decide +kernel
private abbrev UY:List FQ.C:=[⟨[Yl,Qc,Qo,Qa,Qw,Qb,Qe,Qi,Qs,Qz,Qu,WY,Qd,Ql,Qv],[2,WHU,6327627,11404940,1199,QBY,WzF,20004621614,VO,4622813,7917792,12029320,221044,474530,612376]⟩,⟨[Yf,Qc,Qp,Qw,Qb,Qf,Qe,Q6,Qi,Qz,Wr,Qd,Ql,Qv,X7],[3,1956531,18970406,9027328,83242898,Xna,2630598,459675,13340592,10613544,WAW,394125,752319,1129053,VD]⟩,⟨[Yf,Qc,Qo,Qj,Qp,Qf,Qe,Qg,Qi,Qz,Wr,Qd,Ql,Qv,Qlm],[1,652177,30756742,228305730,61818734,31818983,876866,Xt,66266798,34447815,(-26977861),131375,250773,376351,83242898]⟩,⟨[Yf,Qc,Qw,Qb,Qe,Qg,Q6,Qs,Qu,Wr,Qd,Ql,Qv,Qdc,Qr],[1,652177,756991,31818983,876866,4998685584,1871841,1314416,1819232,3021890,131375,250773,376351,10394819,26046102]⟩]
private theorem UE:FQ.allOk 14 UY=true:=by decide +kernel
private abbrev UZ:List FQ.C:=[⟨[Yl,Qc,Qo,Qa,Qw,Qb,Qi,Qs,Zl,Qz,Qu,WY,Qd,Ql,Qhv,Qcp],[2,WHU,6327627,11404940,1199,QBY,20004621614,VO,WzF,4622813,7917792,12029320,221044,474530,WzF,612376]⟩,⟨[Yl,Qc,Wq,Wg,Qo,Qa,Qw,Qb,Qe,Qi,Qs,Zl,Qz,Qu,Qd0,Qbj],[2,WHU,221044,474530,18356947,11404940,1199,QBY,WzF,20004621614,VO,98,4622813,ZE5,(-3007330),612376]⟩,⟨[Yl,Qc,Wq,Wg,Qo,Qa,Qw,Qb,Qi,Qs,Zl,Qz,Qu,Qd0,Qhv,Qcp],[2,WHU,221044,474530,18356947,11404940,1199,QBY,20004621614,VO,3331114,4622813,ZE5,(-3007330),WzF,612376]⟩,⟨[Yl,Qc,Wq,Wg,Qo,Qa,Qb,Qe,Qi,Qs,Zl,Qz,Qu,WJ,QZF,ZN],[2,WHU,221044,474530,18356947,11404940,QBY,WzF,20004624012,VO,1170300,4624012,19945913,1199,3007330,612376]⟩,⟨[Yl,Qc,Wq,Qa,Qb,Qe,Qi,Qs,Qt,Zl,QC,WY,WQ,Qu9,Xr,Vy],[2,WHU,221044,12993906,QBY,WzF,19998408636,VO,3032648,1215125,6212978,ZE5,4624012,3135451,474530,612376]⟩,⟨[Yl,Qc,Wq,Wg,Qa,Qb,Qi,Qs,Qt,Zl,QC,WY,WQ,Qu9,Qhv,Qcp],[2,WHU,221044,474530,12993906,QBY,19998408636,VO,3032648,3459235,6212978,ZE5,4624012,3135451,WzF,612376]⟩,⟨[Yl,Qc,Wq,Wg,Qa,Qb,Qe,Qi,Qs,Qt,Zl,QC,WY,WQ,QH9,Qnj],[2,WHU,221044,474530,12993906,QBY,WzF,19998408636,VO,3032648,201790,6212978,ZE5,4624012,2523075,612376]⟩,⟨[Yf,Qc,Qa,Qb,Qe,Qg,Wr,Qd,Ql,Qv,Qlc,QY,QbL,QD,VU,QaB],[1,652177,1819232,31818983,876866,Xt,(-19586980),131375,250773,376351,Xna,29684566,Xna,2628832,3691073,27056934]⟩,⟨[Yf,Qc,Qo,Qp,Qb,Qf,Qe,Qg,Qs,Qu,Wr,Qd,Ql,Qv,QnF,Qf7],[1,652177,3384623,8682034,30106198,1712785,876866,4998685584,1314416,7075696,4735875,131375,250773,376351,8683234,4341617]⟩,⟨[Yf,Qc,Qo,Qj,Qp,Qb,Qf,Qi,Qs,Zl,Qz,Wr,Qd,Ql,Qhv,Qcp],[3,1956531,9027328,18974006,18970406,83242898,Xna,30032314598,VD,2630598,WUB,WAW,394125,752319,2630598,1129053]⟩,⟨[Yf,Qc,Wq,Wg,Qo,Qj,Qp,Qw,Qb,Qe,Qi,Qs,Zl,Qu,Qd0,Qbj],[4,QEn,525500,QCL,34091912,20553420,Z7J,QP2,Wzp,QDf,WCd,ZP,325033,WuZ,(ZW0),QCT]⟩,⟨[Yf,Qc,Wq,Wg,Qo,Qj,Qp,Qb,Qi,Qs,Zl,Qz,Qu,Qd0,Qhv,Qcp],[4,QEn,525500,QCL,44607240,41584076,Z7J,Wzp,40010515328,ZP,8348709,QP2,WuZ,(ZW0),QDf,QCT]⟩,⟨[Yf,Qc,Wq,Wg,Qo,Qp,Qb,Qe,Qi,Qs,Zl,Qz,Qu,WJ,QZF,ZN],[4,QEn,525500,QCL,23815202,Z7J,Wzp,QDf,40010515328,ZP,3181750,QP2,28064166,20792038,7372929,QCT]⟩,⟨[Yf,Qc,Wq,Qp,Qb,Qf,Qe,Qi,Qs,Zl,QC,WY,WQ,Qu9,Xr,Vy],[2,1304354,262750,18665156,55870779,7767187,1753732,Wtf,VO,1465277,7382146,1126541,13024851,3734977,501546,752702]⟩,⟨[Yf,Qc,Wq,Wg,Qp,Qb,Qf,Qi,Qs,Zl,QC,WY,WQ,Qu9,Qhv,Qcp],[2,1304354,262750,501546,18665156,55870779,7767187,Wtf,VO,4222867,7382146,1126541,13024851,3734977,1753732,752702]⟩,⟨[Yf,Qc,Wq,Wg,Qo,Qp,Qb,Qf,Qe,Qi,Qs,WY,QH9,Qnj,Qlu,WfE],[4,QEn,525500,QCL,2602176,34728136,120424792,6851140,QDf,WCd,ZP,28302784,1622933,QCT,17366468,8318242]⟩,⟨[Yf,Qc,Wq,Wg,Qp,Z1,Qb,Qe,Qi,Qs,QC,WY,WQ,QH9,Qnj,QEU],[2,1304354,262750,501546,18665156,7767187,63637966,1753732,Wtf,VO,7382146,16660915,WYc,2982275,752702,182496]⟩]
private theorem Uv:FQ.allOk 15 UZ=true:=by decide +kernel
private abbrev UJ:List FQ.C:=[⟨[Yb,Qc,Wq,Wg,Qh,Qa,Z1,Qb,Qf,Qe,Qi,Qs,Qt,Zl,Qag,Qnj,Qgd],[1,544855,110522,237265,3106439,ZIH,1771124,12941631,2734144,746944,10011321343,Xt,13633349,4679160,7101340,306188,5046150]⟩,⟨[Yb,Qc,Wq,Wg,Qh,Qa,Qb,Qf,Qe,Qi,Qs,Qt,Zl,Qag,QPu,ZN,Qgd],[3,WmL,331566,711795,WOe,Zh5,WBX,Q5M,WhL,ZnM,VD,Zor,17103945,24846268,475783,918564,Qn2]⟩,⟨[Yb,Qc,Wg,Qh,Qa,Qb,Qf,Qe,Qi,Qs,Qt,Zl,Qag,Qa8,Qd,ZN,Qgd],[3,WmL,711795,WOe,Zh5,WBX,Q5M,WhL,ZnM,VD,Zor,16959728,24846268,475783,331566,918564,Qn2]⟩,⟨[Yb,Qc,Wg,Qa,Qb,Qf,Qe,Qi,Qs,Qt,Qq,Qa8,Qd,ZN,WfE,Qal,Jj],[6,3269130,1423590,69342446,74107538,ZE5,4481664,60038578552,QaY,52450588,15180514,9406353,663132,1837128,50628414,17945760,ZIE]⟩,⟨[Yb,Qc,Wg,Qa,Qb,Qf,Qe,Qi,Qs,Qt,Qq,Qa8,Qd,ZN,Zv3,Qal,Jm],[6,3269130,1423590,69342446,74107538,ZE5,4481664,60038578552,QaY,52450588,15180514,9406353,663132,1837128,50628414,17945760,ZIE]⟩,⟨[Yb,Qc,Wg,Qa,Qb,Qf,Qe,Qi,Qs,Qt,Qq,Qa8,Qd,ZN,Vct,Qal,Jq],[6,3269130,1423590,69342446,74107538,ZE5,4481664,60038578552,QaY,52450588,15180514,9406353,663132,1837128,50628414,17945760,ZIE]⟩,⟨[Yb,Qc,Wg,Qa,Qb,Qf,Qe,Qi,Qs,Qt,Qq,Qa8,Qd,ZN,Jt,Qal,Ju],[6,3269130,1423590,69342446,74107538,ZE5,4481664,60038578552,QaY,52450588,15180514,9406353,663132,1837128,50628414,17945760,ZIE]⟩,⟨[Yb,Qc,Wg,Qh,Qa,Qb,Qf,Qe,Qi,Qs,Qt,Qa8,Qd,ZN,Jx,Jy,Qal],[3,WmL,711795,WOe,27080966,WBX,Q5M,WhL,ZnM,VD,Zor,475783,331566,918564,Qn2,16859420,8972880]⟩,⟨[Yb,Qc,Wg,Qh,Qa,Qb,Qf,Qe,Qi,Qs,Qt,Qa8,Qd,ZN,Yv,Yw,Qal],[3,WmL,711795,WOe,27080966,WBX,Q5M,WhL,ZnM,VD,Zor,475783,331566,918564,Qn2,16859420,8972880]⟩,⟨[Yb,Qc,Wg,Qh,Qa,Qb,Qf,Qe,Qi,Qs,Qt,Qa8,Qd,ZN,Yz,YA,Qal],[3,WmL,711795,WOe,27080966,WBX,Q5M,WhL,ZnM,VD,Zor,475783,331566,918564,Qn2,16859420,8972880]⟩,⟨[Yb,Qc,Wg,Qh,Qa,Qb,Qf,Qe,Qi,Qs,Qt,Qa8,Qd,ZN,YD,YE,Qal],[3,WmL,711795,WOe,27080966,WBX,Q5M,WhL,ZnM,VD,Zor,475783,331566,918564,Qn2,16859420,8972880]⟩,⟨[Yb,Qc,Wg,Qh,Qa,Qb,Qf,Qe,Qi,Qs,Qt,Qa8,Qd,ZN,ZuB,YH,Qal],[3,WmL,711795,WOe,27080966,WBX,Q5M,WhL,ZnM,VD,Zor,475783,331566,918564,Qn2,16859420,8972880]⟩,⟨[Yb,Wq,Wg,Qh,Qa,Qb,Qe,Qi,Qs,Qt,VR,Zl,XY,QiM,ZJ,QGu,ZN],[2,221044,474530,5944680,30547458,31083352,WzF,20043443046,VO,48067058,WHU,2685623,268198,4892210,18874320,2873231,612376]⟩,⟨[Yb,Qc,Qa,Qw,XQ,Qb,Qe,Qi,Qs,Wm,Zl,QU,Qal,Qis,QmQ,Qi9,Qr],[3,WmL,7788093,3079262,4510995,47027325,WhL,30002383299,VD,WOe,153,951566,8972880,331566,711795,918564,69903511]⟩,⟨[Yb,Qc,Qa,Qb,Qf,Qe,Qg,Zl,Qq,Qy,Qal,Qis,QmQ,Qi9,QY,QD,VZ],[3,WmL,34671223,WBX,Q5M,WhL,VD,153,7590257,1903132,8972880,331566,711795,918564,26225294,6936018,Qn2]⟩,⟨[Yb,Qc,Qa,Qb,Qf,Qe,Qi,Qs,Qt,Qag,Qq,Qqa,Qd,Xr,Vy,QEU,JS],[3,WmL,34671223,WBX,Q5M,WhL,30019289276,VD,26225294,7936694,7590257,475783,331566,711795,918564,3484639,Qn2]⟩,⟨[Yb,Qc,Wg,Qh,Qa,Qb,Qe,Qi,Qs,Qt,Zl,QA,QcI,Qal,QbW,Qd,Qcp],[1,544855,237265,552589,5702470,Qs2,746944,10007902195,Xt,10214201,448800,3588931,1276925,8098660,(Xky),110522,306188]⟩,⟨[Yb,Qc,Wq,Wg,Qh,Qa,Qp,Qb,Qe,Qt,Zl,QA,QcI,Qal,QwK,ZN,X7],[1,544855,110522,237265,552589,13604665,7902195,Qs2,746944,ZF0,4815,3588931,1276925,8098660,1503665,306188,Xt]⟩,⟨[Yb,Qc,Wq,Wg,Qh,Qa,Qb,Qe,Qi,Qs,Qt,Zl,QA,QcI,Qal,ZN,Qza],[1,544855,110522,237265,552589,5702470,Qs2,746944,10007902195,Xt,10214201,1508480,3588931,1276925,8098660,306188,1503665]⟩,⟨[Yb,Wq,Wg,Qh,Qa,Qb,Qe,Qi,Qs,Qt,Zl,QA,QcI,QnB,Qa6,Vy,Qha],[1,110522,237265,552589,5702470,Qs2,746944,10007902195,Xt,10214201,235277,3588931,1276925,7553805,(-544855),306188,1503665]⟩,⟨[Yb,Wq,Wg,Qh,Qa,Qb,Qe,Qi,Qs,Qt,VR,Zl,QA,QcI,QhF,Vy,QLn],[1,110522,237265,552589,5702470,Qs2,746944,10007902195,Xt,10214201,544855,1158607,3588931,1276925,7553805,306188,1503665]⟩,⟨[Ya,Qc,Wq,Wg,Qh,Qp,Z1,Qb,Qf,Qe,Qi,Qs,Qt,Zl,Qag,Qnj,Qgd],[1,652177,131375,250773,3691023,13023651,2206897,28483265,3335718,876866,10000689211,Xt,3318043,5502202,8393229,376351,5964550]⟩,⟨[Ya,Qc,Wq,Wg,Qh,Qp,Qb,Qf,Qe,Qi,Qs,Qt,Zl,Qag,QPu,ZN,Qgd],[12,Zcb,W5C,W8I,XxT,156283812,ZIy,WuZ,W33,119972960180,Vk,4506164,81372285,118373924,WAW,Zae,Qrq]⟩,⟨[Ya,Qc,Wg,Qh,Qp,Qb,Qf,Qe,Qi,Qs,Qt,Zl,Qag,Qa8,Qd,ZN,Qgd],[12,Zcb,W8I,XxT,156283812,ZIy,WuZ,W33,119972960180,Vk,4506164,80639470,118373924,WAW,W5C,Zae,Qrq]⟩,⟨[Ya,Qc,Wg,Qb,Qe,Qi,Qs,Zl,Qq,XY,Qdh,ZJ,Qa8,Qd,ZN,Qr,Qal],[4,QEn,QCL,124247768,QDf,WCd,ZP,79094,1807564,3028164,13543492,36743548,(-5858847),525500,QCT,104818044,14143484]⟩,⟨[Ya,Qc,Wg,Qp,Qb,Qf,Qe,Qg,Qq,Qa8,Qd,ZN,QY,QD,WfE,Qal,Jj],[6,Zo5,Zkj,19885856,166485796,24428102,ZqU,QaY,18054956,11204931,788250,Zmk,42454176,15772992,60183000,21215226,40201094]⟩,⟨[Ya,Qc,Wg,Qp,Qb,Qf,Qe,Qg,Qq,Qa8,Qd,ZN,QY,QD,Zv3,Qal,Jm],[6,Zo5,Zkj,19885856,166485796,24428102,ZqU,QaY,18054956,11204931,788250,Zmk,42454176,15772992,60183000,21215226,40201094]⟩,⟨[Ya,Qc,Wg,Qp,Qb,Qf,Qe,Qg,Qq,Qa8,Qd,ZN,QY,QD,Vct,Qal,Jq],[6,Zo5,Zkj,19885856,166485796,24428102,ZqU,QaY,18054956,11204931,788250,Zmk,42454176,15772992,60183000,21215226,40201094]⟩,⟨[Ya,Qc,Wg,Qp,Qb,Qf,Qe,Qg,Qq,Qa8,Qd,ZN,QY,QD,Jt,Qal,Ju],[6,Zo5,Zkj,19885856,166485796,24428102,ZqU,QaY,18054956,11204931,788250,Zmk,42454176,15772992,60183000,21215226,40201094]⟩,⟨[Ya,Qc,Wg,Qh,Qp,Qb,Qf,Qe,Qg,Qa8,Qd,ZN,QY,QD,Jx,Jy,Qal],[12,Zcb,W8I,XxT,75881624,ZIy,WuZ,W33,Vk,WAW,W5C,Zae,XCU,31545984,Qrq,80164906,42430452]⟩,⟨[Ya,Qc,Wg,Qh,Qp,Qb,Qf,Qe,Qg,Qa8,Qd,ZN,QY,QD,Yv,Yw,Qal],[12,Zcb,W8I,XxT,75881624,ZIy,WuZ,W33,Vk,WAW,W5C,Zae,XCU,31545984,Qrq,80164906,42430452]⟩,⟨[Ya,Qc,Wg,Qh,Qp,Qb,Qf,Qe,Qg,Qa8,Qd,ZN,QY,QD,Yz,YA,Qal],[12,Zcb,W8I,XxT,75881624,ZIy,WuZ,W33,Vk,WAW,W5C,Zae,XCU,31545984,Qrq,80164906,42430452]⟩]
private theorem Ur:FQ.allOk 16 UJ=true:=by decide +kernel
private abbrev UK:List FQ.C:=[⟨[Ya,Qc,Wg,Qh,Qp,Qb,Qf,Qe,Qg,Qa8,Qd,ZN,QY,QD,YD,YE,Qal],[12,Zcb,W8I,XxT,75881624,ZIy,WuZ,W33,Vk,WAW,W5C,Zae,XCU,31545984,Qrq,80164906,42430452]⟩,⟨[Ya,Qc,Wg,Qh,Qp,Qb,Qf,Qe,Qg,Qa8,Qd,ZN,QY,QD,ZuB,YH,Qal],[12,Zcb,W8I,XxT,75881624,ZIy,WuZ,W33,Vk,WAW,W5C,Zae,XCU,31545984,Qrq,80164906,42430452]⟩,⟨[Ya,Wq,Wg,Qh,Qa,Qb,Qe,Qi,Qs,Qt,VR,Zl,XY,QiM,ZJ,QGu,ZN],[4,525500,QCL,13744644,4218584,126256484,QDf,40104145144,ZP,114660472,QEn,6416799,1019448,11534776,44778412,6863205,QCT]⟩,⟨[Ya,Qc,Qw,Qb,Qe,Qi,Qs,WK,Zl,Qq,QU,Qal,Qis,QmQ,Qi9,Qr,Zv],[3,1956531,12727618,95456949,2630598,30014232291,VD,22118787,162,31184457,4841122,10607613,394125,752319,1129053,38504753,42257526]⟩,⟨[Ya,Qc,Qa,Qf,Qe,Q6,Qi,Qs,Zl,QU,Qal,Qis,QmQ,Qi9,Qr,Z4,WP],[6,Zo5,128544984,22118787,ZqU,40201094,X6h,QaY,324,WAW,21215226,788250,Zkj,Zmk,80394988,18054956,168795111]⟩,⟨[Ya,Qc,Qb,Qe,Q6,Qi,Qs,Zl,Qy,Qal,Qis,QmQ,Qi9,Qr,QnY,Z4,Qa3],[1,652177,33638215,876866,14842883,9997371168,Xt,54,(ZW0),3535871,131375,250773,376351,29684566,Xna,11151860,1819232]⟩,⟨[Ya,Qc,Qh,Qj,Qp,Qb,Qf,Qe,Qi,Qs,Zl,Qy,Qal,Qis,QmQ,Qi9,Qyf],[2,1304354,7382046,26049702,26047302,48795083,14842883,1753732,Wtf,VO,108,14939908,7071742,262750,501546,752702,WUB]⟩,⟨[Ya,Qc,Qp,Qb,Qf,Qe,Qg,Zl,Qq,Qy,Qal,Qis,QmQ,Qi9,QY,QD,VZ],[3,1956531,9942928,83242898,Xna,2630598,VD,162,9027478,WAW,10607613,394125,752319,1129053,21227088,7886496,WUB]⟩,⟨[Ya,Qc,Wq,Qp,Qb,Qf,Qe,Qi,Qs,Qt,Zl,Qag,Qq,QhE,Ql,Qcp,By],[12,Zcb,W5C,39771712,ZIy,WuZ,W33,120053362368,Vk,XCU,24848661,37971736,36109912,WAW,W8I,Zae,Qrq]⟩,⟨[Ya,Qc,Wg,Qh,Qp,Qb,Qe,Qi,Qs,Qt,Zl,QA,QcI,Qal,QbW,Qd,Qcp],[4,QEn,QCL,1983800,Z7J,Wzp,QDf,39999021764,ZP,9537092,2527322,16905474,6390146,39704068,(ZW0),525500,QCT]⟩,⟨[Ya,Qc,Wq,Wg,Qh,Qp,Qb,Qe,Qi,Qs,Qt,Zl,QA,QcI,Qal,ZN,Qza],[4,QEn,525500,QCL,1983800,Z7J,Wzp,QDf,39999021764,ZP,9537092,7715256,16905474,6390146,39704068,QCT,7372929]⟩,⟨[Ya,Wq,Wg,Qh,Qp,Qb,Qe,Qi,Qs,Qt,Zl,QA,QcI,QnB,Qa6,Vy,Qha],[4,525500,QCL,1983800,Z7J,Wzp,QDf,39999021764,ZP,9537092,1369007,16905474,6390146,37095360,(-2608708),QCT,7372929]⟩,⟨[Ya,Wq,Wg,Qh,Qp,Qb,Qe,Qi,Qs,Qt,VR,Zl,QA,QcI,QhF,Vy,QLn],[4,525500,QCL,1983800,Z7J,Wzp,QDf,39999021764,ZP,9537092,QEn,5902513,16905474,6390146,37095360,QCT,7372929]⟩]
private theorem Ux:FQ.allOk 16 UK=true:=by decide +kernel
private abbrev UL:List FQ.C:=[⟨[Yb,Qc,Wq,Wg,Qh,Qa,Qb,Qf,Qe,Qi,Qs,Qt,QL,Zl,Qag,V9,Qnj,QeC],[5,QQB,552610,QL6,QNZ,QOF,QOV,QOo,QMx,QOQ,Qf4,QN7,Qn2,6753448,Ws9,2080294,QMf,Qn2]⟩,⟨[Yb,Qc,Wq,Wg,Qh,Qa,Qb,Qf,Qe,Qi,Qs,Qt,QL,Zl,Qag,QPu,ZN,QeC],[5,QQB,552610,QL6,QNZ,QOF,QOV,QOo,QMx,QOQ,Qf4,QN7,Qn2,3142214,Ws9,QOH,QMf,Qn2]⟩,⟨[Yb,Qc,Wg,Qo,Qa,QO,Qb,Qf,Qe,Qi,Qs,Zl,Qdh,Qa8,Qd,ZN,QeC,Qr],[1,544855,237265,37619,WNH,QNX,WIe,WLN,746944,WEI,Xt,16718,WLb,407841,110522,306188,QNX,WOb]⟩,⟨[Yb,Wg,Qh,Qa,Qb,Qf,Qe,Qi,Qs,Qt,QL,Zl,Qa8,Qd,ZN,QeC,QnB,Qa6],[5,QL6,QNZ,QOF,QOV,QOo,QMx,QOQ,Qf4,QN7,Qn2,ZGq,QOH,552610,QMf,Qn2,(WR4),(W3K)]⟩,⟨[Yb,Wg,Qh,Qa,Qb,Qf,Qe,Qi,Qs,Qt,QL,Zl,Qa8,Qd,ZN,QeC,QhF,QdF],[15,ZI8,ZKV,ZAa,ZDR,ZNh,ZAS,ZC0,WDQ,ZLs,Wd0,ZBK,ZAF,ZDI,ZKL,Wd0,(ZzP),QQB]⟩,⟨[Yb,Wg,Qh,Qa,Qb,Qf,Qe,Qi,Qs,Qt,QL,Zl,Qa8,Qd,ZN,QeC,Qve,Qow],[5,QL6,QNZ,QOF,QOV,QOo,QMx,QOQ,Qf4,QN7,Qn2,ZNl,QOH,552610,QMf,Qn2,Ws9,QQB]⟩,⟨[Yb,Qc,Wg,Qo,Qa,QO,Qb,Qf,Qe,Qi,Qs,Qdh,Qa8,Qd,ZN,QeC,QEU,Qr],[1,544855,237265,37619,WNH,QNX,WIe,WLN,746944,WEI,Xt,WLb,407841,110522,306188,QNX,16718,WOb]⟩,⟨[Yb,Wg,Qh,Qa,Qb,Qf,Qe,Qi,Qs,Qt,QL,Qa8,Qd,ZN,QeC,QEU,QnB,Qa6],[5,QL6,QNZ,QOF,QOV,QOo,QMx,QOQ,Qf4,QN7,Qn2,QOH,552610,QMf,Qn2,ZGq,(WR4),(W3K)]⟩,⟨[Yb,Wg,Qh,Qa,Qb,Qf,Qe,Qi,Qs,Qt,QL,Qa8,Qd,ZN,QeC,QEU,QhF,QdF],[15,ZI8,ZKV,ZAa,ZDR,ZNh,ZAS,ZC0,WDQ,ZLs,Wd0,ZAF,ZDI,ZKL,Wd0,ZBK,(ZzP),QQB]⟩,⟨[Yb,Wg,Qh,Qa,Qb,Qf,Qe,Qi,Qs,Qt,QL,Qa8,Qd,ZN,QeC,QEU,Qve,Qow],[5,QL6,QNZ,QOF,QOV,QOo,QMx,QOQ,Qf4,QN7,Qn2,QOH,552610,QMf,Qn2,ZNl,Ws9,QQB]⟩,⟨[Yb,Qc,Wg,Qo,Qa,QO,Qb,Qf,Qe,Qi,Qs,Qdh,Qa8,Qd,ZN,QeC,Q6n,Qr],[1,544855,237265,37619,WNH,QNX,WIe,WLN,746944,WEI,Xt,WLb,407841,110522,306188,QNX,16718,WOb]⟩,⟨[Yb,Wg,Qh,Qa,Qb,Qf,Qe,Qi,Qs,Qt,QL,Qa8,Qd,ZN,QeC,Q6n,QnB,Qa6],[5,QL6,QNZ,QOF,QOV,QOo,QMx,QOQ,Qf4,QN7,Qn2,QOH,552610,QMf,Qn2,ZGq,(WR4),(W3K)]⟩,⟨[Yb,Wg,Qh,Qa,Qb,Qf,Qe,Qi,Qs,Qt,QL,Qa8,Qd,ZN,QeC,Q6n,QhF,QdF],[15,ZI8,ZKV,ZAa,ZDR,ZNh,ZAS,ZC0,WDQ,ZLs,Wd0,ZAF,ZDI,ZKL,Wd0,ZBK,(ZzP),QQB]⟩,⟨[Yb,Wg,Qh,Qa,Qb,Qf,Qe,Qi,Qs,Qt,QL,Qa8,Qd,ZN,QeC,Q6n,Qve,Qow],[5,QL6,QNZ,QOF,QOV,QOo,QMx,QOQ,Qf4,QN7,Qn2,QOH,552610,QMf,Qn2,ZNl,Ws9,QQB]⟩,⟨[Yb,Qc,Wg,Qo,Qa,QO,Qb,Qf,Qe,Qi,Qs,Qdh,Qa8,Qd,ZN,QeC,WFn,Qr],[1,544855,237265,37619,WNH,QNX,WIe,WLN,746944,WEI,Xt,WLb,407841,110522,306188,QNX,16718,WOb]⟩,⟨[Yb,Wg,Qh,Qa,Qb,Qf,Qe,Qi,Qs,Qt,QL,Qa8,Qd,ZN,QeC,WFn,QnB,Qa6],[5,QL6,QNZ,QOF,QOV,QOo,QMx,QOQ,Qf4,QN7,Qn2,QOH,552610,QMf,Qn2,ZGq,(WR4),(W3K)]⟩,⟨[Yb,Wg,Qh,Qa,Qb,Qf,Qe,Qi,Qs,Qt,QL,Qa8,Qd,ZN,QeC,WFn,QhF,QdF],[15,ZI8,ZKV,ZAa,ZDR,ZNh,ZAS,ZC0,WDQ,ZLs,Wd0,ZAF,ZDI,ZKL,Wd0,ZBK,(ZzP),QQB]⟩,⟨[Yb,Wg,Qh,Qa,Qb,Qf,Qe,Qi,Qs,Qt,QL,Qa8,Qd,ZN,QeC,WFn,Qve,Qow],[5,QL6,QNZ,QOF,QOV,QOo,QMx,QOQ,Qf4,QN7,Qn2,QOH,552610,QMf,Qn2,ZNl,Ws9,QQB]⟩,⟨[Yb,Qc,Wg,Qo,Qa,QO,Qb,Qf,Qe,Qi,Qs,Qdh,Qa8,Qd,ZN,QeC,Yh,Qr],[1,544855,237265,37619,WNH,QNX,WIe,WLN,746944,WEI,Xt,WLb,407841,110522,306188,QNX,16718,WOb]⟩,⟨[Yb,Wg,Qh,Qa,Qb,Qf,Qe,Qi,Qs,Qt,QL,Qa8,Qd,ZN,QeC,Yh,QnB,Qa6],[5,QL6,QNZ,QOF,QOV,QOo,QMx,QOQ,Qf4,QN7,Qn2,QOH,552610,QMf,Qn2,ZGq,(WR4),(W3K)]⟩,⟨[Yb,Wg,Qh,Qa,Qb,Qf,Qe,Qi,Qs,Qt,QL,Qa8,Qd,ZN,QeC,Yh,QhF,QdF],[15,ZI8,ZKV,ZAa,ZDR,ZNh,ZAS,ZC0,WDQ,ZLs,Wd0,ZAF,ZDI,ZKL,Wd0,ZBK,(ZzP),QQB]⟩,⟨[Yb,Wg,Qh,Qa,Qb,Qf,Qe,Qi,Qs,Qt,QL,Qa8,Qd,ZN,QeC,Yh,Qve,Qow],[5,QL6,QNZ,QOF,QOV,QOo,QMx,QOQ,Qf4,QN7,Qn2,QOH,552610,QMf,Qn2,ZNl,Ws9,QQB]⟩,⟨[Yb,Qc,Wg,Qo,Qa,QO,Qb,Qf,Qe,Qi,Qs,Qdh,Qa8,Qd,ZN,QeC,Yk,Qr],[1,544855,237265,37619,WNH,QNX,WIe,WLN,746944,WEI,Xt,WLb,407841,110522,306188,QNX,16718,WOb]⟩,⟨[Yb,Wg,Qh,Qa,Qb,Qf,Qe,Qi,Qs,Qt,QL,Qa8,Qd,ZN,QeC,Yk,QnB,Qa6],[5,QL6,QNZ,QOF,QOV,QOo,QMx,QOQ,Qf4,QN7,Qn2,QOH,552610,QMf,Qn2,ZGq,(WR4),(W3K)]⟩,⟨[Yb,Wg,Qh,Qa,Qb,Qf,Qe,Qi,Qs,Qt,QL,Qa8,Qd,ZN,QeC,Yk,QhF,QdF],[15,ZI8,ZKV,ZAa,ZDR,ZNh,ZAS,ZC0,WDQ,ZLs,Wd0,ZAF,ZDI,ZKL,Wd0,ZBK,(ZzP),QQB]⟩,⟨[Yb,Wg,Qh,Qa,Qb,Qf,Qe,Qi,Qs,Qt,QL,Qa8,Qd,ZN,QeC,Yk,Qve,Qow],[5,QL6,QNZ,QOF,QOV,QOo,QMx,QOQ,Qf4,QN7,Qn2,QOH,552610,QMf,Qn2,ZNl,Ws9,QQB]⟩,⟨[Yb,Qc,Wg,Qo,Qa,QO,Qb,Qf,Qe,Qi,Qs,Qdh,Qa8,Qd,ZN,QeC,Ym,Qr],[1,544855,237265,37619,WNH,QNX,WIe,WLN,746944,WEI,Xt,WLb,407841,110522,306188,QNX,16718,WOb]⟩,⟨[Yb,Wg,Qh,Qa,Qb,Qf,Qe,Qi,Qs,Qt,QL,Qa8,Qd,ZN,QeC,Ym,QnB,Qa6],[5,QL6,QNZ,QOF,QOV,QOo,QMx,QOQ,Qf4,QN7,Qn2,QOH,552610,QMf,Qn2,ZGq,(WR4),(W3K)]⟩,⟨[Yb,Wg,Qh,Qa,Qb,Qf,Qe,Qi,Qs,Qt,QL,Qa8,Qd,ZN,QeC,Ym,QhF,QdF],[15,ZI8,ZKV,ZAa,ZDR,ZNh,ZAS,ZC0,WDQ,ZLs,Wd0,ZAF,ZDI,ZKL,Wd0,ZBK,(ZzP),QQB]⟩,⟨[Yb,Wg,Qh,Qa,Qb,Qf,Qe,Qi,Qs,Qt,QL,Qa8,Qd,ZN,QeC,Ym,Qve,Qow],[5,QL6,QNZ,QOF,QOV,QOo,QMx,QOQ,Qf4,QN7,Qn2,QOH,552610,QMf,Qn2,ZNl,Ws9,QQB]⟩,⟨[Yb,Qc,Wg,Qo,Qa,QO,Qb,Qf,Qe,Qi,Qs,Qdh,Qa8,Qd,ZN,QeC,Yo,Qr],[1,544855,237265,37619,WNH,QNX,WIe,WLN,746944,WEI,Xt,WLb,407841,110522,306188,QNX,16718,WOb]⟩,⟨[Yb,Wg,Qh,Qa,Qb,Qf,Qe,Qi,Qs,Qt,QL,Qa8,Qd,ZN,QeC,Yo,QnB,Qa6],[5,QL6,QNZ,QOF,QOV,QOo,QMx,QOQ,Qf4,QN7,Qn2,QOH,552610,QMf,Qn2,ZGq,(WR4),(W3K)]⟩]
private theorem Us:FQ.allOk 17 UL=true:=by decide +kernel
private abbrev UM:List FQ.C:=[⟨[Yb,Wg,Qh,Qa,Qb,Qf,Qe,Qi,Qs,Qt,QL,Qa8,Qd,ZN,QeC,Yo,QhF,QdF],[15,ZI8,ZKV,ZAa,ZDR,ZNh,ZAS,ZC0,WDQ,ZLs,Wd0,ZAF,ZDI,ZKL,Wd0,ZBK,(ZzP),QQB]⟩,⟨[Yb,Wg,Qh,Qa,Qb,Qf,Qe,Qi,Qs,Qt,QL,Qa8,Qd,ZN,QeC,Yo,Qve,Qow],[5,QL6,QNZ,QOF,QOV,QOo,QMx,QOQ,Qf4,QN7,Qn2,QOH,552610,QMf,Qn2,ZNl,Ws9,QQB]⟩,⟨[Yb,Qc,Wg,Qo,Qa,QO,Qb,Qf,Qe,Qi,Qs,Qdh,Qa8,Qd,ZN,QeC,Yp,Qr],[1,544855,237265,37619,WNH,QNX,WIe,WLN,746944,WEI,Xt,WLb,407841,110522,306188,QNX,16718,WOb]⟩,⟨[Yb,Wg,Qh,Qa,Qb,Qf,Qe,Qi,Qs,Qt,QL,Qa8,Qd,ZN,QeC,Yp,QnB,Qa6],[5,QL6,QNZ,QOF,QOV,QOo,QMx,QOQ,Qf4,QN7,Qn2,QOH,552610,QMf,Qn2,ZGq,(WR4),(W3K)]⟩,⟨[Yb,Wg,Qh,Qa,Qb,Qf,Qe,Qi,Qs,Qt,QL,Qa8,Qd,ZN,QeC,Yp,QhF,QdF],[15,ZI8,ZKV,ZAa,ZDR,ZNh,ZAS,ZC0,WDQ,ZLs,Wd0,ZAF,ZDI,ZKL,Wd0,ZBK,(ZzP),QQB]⟩,⟨[Yb,Wg,Qh,Qa,Qb,Qf,Qe,Qi,Qs,Qt,QL,Qa8,Qd,ZN,QeC,Yp,Qve,Qow],[5,QL6,QNZ,QOF,QOV,QOo,QMx,QOQ,Qf4,QN7,Qn2,QOH,552610,QMf,Qn2,ZNl,Ws9,QQB]⟩,⟨[Yb,Qc,Wg,Qo,Qa,QO,Qb,Qf,Qe,Qi,Qs,Qdh,Qa8,Qd,ZN,QeC,YI,Qr],[1,544855,237265,37619,WNH,QNX,WIe,WLN,746944,WEI,Xt,WLb,407841,110522,306188,QNX,16718,WOb]⟩,⟨[Yb,Wg,Qh,Qa,Qb,Qf,Qe,Qi,Qs,Qt,QL,VR,Qa8,Qd,ZN,QeC,YL,YM],[12,Znm,Z64,Xc7,ZZY,Z8p,ZtB,ZYz,Vk,ZXa,Wmx,Zr5,4349237,Zjq,ZoM,Wmx,ZKn,Z73]⟩,⟨[Yb,Qc,Wg,Qo,Qa,QO,Qb,Qf,Qe,Qi,Qs,Qdh,Qa8,Qd,ZN,QeC,YN,Qr],[1,544855,237265,37619,WNH,QNX,WIe,WLN,746944,WEI,Xt,WLb,407841,110522,306188,QNX,16718,WOb]⟩,⟨[Yb,Wg,Qh,Qa,Qb,Qf,Qe,Qi,Qs,Qt,QL,VR,Qa8,Qd,ZN,QeC,YQ,YR],[12,Znm,Z64,Xc7,ZZY,Z8p,ZtB,ZYz,Vk,ZXa,Wmx,Zr5,4349237,Zjq,ZoM,Wmx,ZKn,Z73]⟩,⟨[Yb,Qc,Wg,Qo,Qa,QO,Qb,Qf,Qe,Qi,Qs,Qdh,Qa8,Qd,ZN,QeC,YS,Qr],[1,544855,237265,37619,WNH,QNX,WIe,WLN,746944,WEI,Xt,WLb,407841,110522,306188,QNX,16718,WOb]⟩,⟨[Yb,Wg,Qh,Qa,Qb,Qf,Qe,Qi,Qs,Qt,QL,VR,Qa8,Qd,ZN,QeC,YV,YW],[12,Znm,Z64,Xc7,ZZY,Z8p,ZtB,ZYz,Vk,ZXa,Wmx,Zr5,4349237,Zjq,ZoM,Wmx,ZKn,Z73]⟩,⟨[Yb,Qc,Wg,Qo,Qa,QO,Qb,Qf,Qe,Qi,Qs,Qdh,Qa8,Qd,ZN,QeC,YX,Qr],[1,544855,237265,37619,WNH,QNX,WIe,WLN,746944,WEI,Xt,WLb,407841,110522,306188,QNX,16718,WOb]⟩,⟨[Yb,Wg,Qh,Qa,Qb,Qf,Qe,Qi,Qs,Qt,QL,VR,Qa8,Qd,ZN,QeC,Y0,Y1],[12,Znm,Z64,Xc7,ZZY,Z8p,ZtB,ZYz,Vk,ZXa,Wmx,Zr5,4349237,Zjq,ZoM,Wmx,ZKn,Z73]⟩,⟨[Yb,Qc,Wg,Qa,Qb,Qf,Qe,Qi,Qs,QL,Qag,Qdh,Qa8,Qd,ZN,QeC,Y2,JA],[2,WHU,474530,11612920,21481984,9869566,WzF,20024360746,VO,9661586,13341252,6212878,1927453,221044,612376,9661586,11075908,11042472]⟩,⟨[Yb,Wg,Qh,Qa,Qb,Qf,Qe,Qi,Qs,Qt,QL,VR,Qa8,Qd,ZN,QeC,Y3,Y4],[12,Znm,Z64,Xc7,ZZY,Z8p,ZtB,ZYz,Vk,ZXa,Wmx,Zr5,4349237,Zjq,ZoM,Wmx,ZKn,Z73]⟩,⟨[Yb,Qc,Wg,Qa,Qb,Qf,Qe,Qi,Qs,QL,Qag,Qdh,Qa8,Qd,ZN,QeC,Y5,JB],[2,WHU,474530,11612920,21481984,9869566,WzF,20024360746,VO,9661586,13341252,6212878,1927453,221044,612376,9661586,11075908,11042472]⟩,⟨[Yb,Wg,Qh,Qa,Qb,Qf,Qe,Qi,Qs,Qt,QL,VR,Qa8,Qd,ZN,QeC,Y6,Y7],[12,Znm,Z64,Xc7,ZZY,Z8p,ZtB,ZYz,Vk,ZXa,Wmx,Zr5,4349237,Zjq,ZoM,Wmx,ZKn,Z73]⟩,⟨[Yb,Qc,Wg,Qa,Qb,Qf,Qe,Qi,Qs,QL,Qag,Qdh,Qa8,Qd,ZN,QeC,JC,JD],[2,WHU,474530,11612920,21481984,9869566,WzF,20024360746,VO,9661586,13341252,6212878,1927453,221044,612376,9661586,11075908,11042472]⟩,⟨[Yb,Wg,Qh,Qa,Qb,Qf,Qe,Qi,Qs,Qt,QL,VR,Qa8,Qd,ZN,QeC,Y8,Y9],[12,Znm,Z64,Xc7,ZZY,Z8p,ZtB,ZYz,Vk,ZXa,Wmx,Zr5,4349237,Zjq,ZoM,Wmx,ZKn,Z73]⟩,⟨[Yb,Qc,Wg,Qa,Qb,Qf,Qe,Qi,Qs,QL,Qag,Qdh,Qa8,Qd,ZN,QeC,JE,JF],[2,WHU,474530,11612920,21481984,9869566,WzF,20024360746,VO,9661586,13341252,6212878,1927453,221044,612376,9661586,11075908,11042472]⟩,⟨[Yb,Wg,Qh,Qa,Qb,Qf,Qe,Qi,Qs,Qt,QL,VR,Qa8,Qd,ZN,QeC,Ja,Jb],[12,Znm,Z64,Xc7,ZZY,Z8p,ZtB,ZYz,Vk,ZXa,Wmx,Zr5,4349237,Zjq,ZoM,Wmx,ZKn,Z73]⟩,⟨[Yb,Qc,Wg,Qh,Qa,Qb,Qf,Qe,Qi,Qs,Qt,QL,Qag,Qa8,Qd,ZN,QeC,Jc],[5,QQB,QL6,QNZ,QOF,QOV,QOo,QMx,QOQ,Qf4,QN7,Qn2,Ws9,QOH,552610,QMf,Qn2,83590]⟩,⟨[Yb,Qc,Qh,Qa,Qb,Qf,Qe,Qi,Qs,Qt,Zl,Qag,Qy,Qd,Qpl,QJK,Qay,QbU],[3,WmL,WOe,Zh5,WBX,Q5M,WhL,ZnM,VD,Zor,12005430,24846268,1903132,331566,711795,7742992,918564,Zcr]⟩,⟨[Yb,Qc,Qh,Qa,Qb,Qf,Qe,Qi,Qs,Qt,Zl,Qag,Qy,WfF,Qv0,Ql,QRO,QbU],[3,WmL,WOe,Zh5,WBX,Q5M,WhL,ZnM,VD,Zor,9518390,24846268,1903132,Zcr,331566,711795,918564,Zcr]⟩,⟨[Yb,Qc,Qh,Qa,Qb,Qf,Qe,Qi,Qs,Qt,Zl,Qag,Qy,Qum,Qpl,QUv,Qi9,QbU],[3,WmL,WOe,Zh5,WBX,Q5M,WhL,ZnM,VD,Zor,6368218,24846268,1903132,331566,711795,7411426,918564,Zcr]⟩,⟨[Yb,Qh,Qa,Qb,Qf,Qe,Qi,Qs,Qt,VR,Zl,QU,Ww,Qum,Qpl,QCq,ZQ4,QbU],[3,WOe,20368422,38005335,9021990,WhL,30004582341,VD,11518359,WmL,3140433,951566,11148596,331566,711795,4183641,918564,2880489]⟩,⟨[Yb,Qc,Wg,Qj,Qp,Qf,Qe,Qi,Qs,Zl,Qag,Qq,Zr,XS,Qaz,Qa8,Qd,ZN],[1,544855,237265,17833137,794182,3683921,746944,WEI,Xt,16718,9000894,2889488,5995927,13070061,(-5995927),3336259,110522,306188]⟩,⟨[Yb,Qc,Wq,Wg,Qh,Qa,Qb,Qf,Qe,Qi,Qs,Qt,QL,Zl,Qag,Qaz,Qlq,Qbj],[5,QQB,552610,QL6,QNZ,QOF,QOV,QOo,QMx,QOQ,Qf4,QN7,Qn2,512566,Ws9,(XNs),QOH,QMf]⟩,⟨[Yb,Qc,Qa,Qb,Qf,Qe,Qi,Qs,Qt,Zl,Qag,Qq,Qaz,Qqa,Qd,Xr,Vy,Je],[3,WmL,34671223,WBX,Q5M,WhL,30019289276,VD,26225294,3484639,7936694,7590257,(-8454787),475783,331566,711795,918564,Zcr]⟩,⟨[Yb,Qc,Qh,Qa,Qb,Qe,Qi,Qs,QL,Zr,Qaz,Qal,Qqa,Qd,Xr,Vy,JG,WfE],[12,Zr5,46515700,49938388,49935376,ZtB,120027729684,Vk,18491252,69086962,(-48415517),(-60939514),16499501,Zjq,Znm,ZoM,39162697,15254182]⟩,⟨[Yb,Qc,Qa,Qb,Qf,Qe,Qi,Qs,Qq,Qaz,Qal,Qqa,Qd,Xr,Vy,Q6n,JJ,Jh],[24,13076520,487172136,296430152,79788448,17926656,239944511856,Wmg,270524408,(-27608668),16565704,(-9306383),2652528,5694360,7348512,268444,80059256,52450588]⟩]
private theorem Ut:FQ.allOk 17 UM=true:=by decide +kernel
private abbrev UN:List FQ.C:=[⟨[Yb,Qc,Qh,Qa,Qb,Qf,Qe,Qi,Qs,Qt,Qaz,Qal,Qqa,Qd,Xr,Vy,JK,Vct],[12,Zr5,104915564,108323864,148215076,39894224,ZtB,120107518132,Vk,135262204,(-33819148),(-31746776),10357919,Zjq,Znm,ZoM,ZIE,19880592]⟩,⟨[Yb,Qc,Qa,Qb,Qf,Qe,Qi,Qs,Qt,Qag,Qq,Qaz,Qqa,Qd,Xr,Vy,WFn,JL],[3,WmL,34671223,WBX,Q5M,WhL,30019289276,VD,26225294,7936694,7590257,(-8454787),475783,331566,711795,918564,3484639,Zcr]⟩,⟨[Yb,Qc,Qa,Qb,Qe,Qi,Qs,QL,Qag,Qq,Zr,Qaz,Qqa,Qd,Xr,Vy,JM,JN],[6,3269130,34636546,27384526,4481664,60006614328,QaY,6828788,29261338,7250514,33335062,(-23603549),6040873,663132,1423590,1837128,10141629,6418672]⟩,⟨[Yb,Qc,Qa,Qb,Qf,Qe,Qi,Qs,Qt,Qag,Qq,Zr,Qaz,Qqa,Qd,Xr,Vy,Yh],[5,QQB,35239273,39210183,5349544,QMx,50020875744,Qf4,32435774,Ws9,1377379,Qn2,(XNs),QOH,552610,QL6,QMf,171207]⟩,⟨[Yb,Qc,Qh,Qa,Qb,Qe,Qi,Qs,QL,Qag,Zr,Qaz,Qqa,Qd,Xr,Vy,Q6n,JR],[36,19614780,139547100,149815164,149806128,26889984,360083189052,XqH,55473756,261143936,207260886,(-184409248),49498503,3978792,8541540,11022768,32562848,78325394]⟩,⟨[Yb,Qc,Qh,Qa,Qb,Qe,Qi,Qs,QL,Qag,Zr,Qaz,Qqa,Qd,Xr,Vy,QEU,JT],[36,19614780,139547100,149815164,149806128,26889984,360083189052,XqH,55473756,261143936,207260886,(-184409248),49498503,3978792,8541540,11022768,32562848,78325394]⟩,⟨[Yb,Qc,Wq,Qh,Qa,Qb,Qf,Qe,Qi,Qs,Qt,QL,Zl,Qag,Qaz,QhE,Ql,Qcp],[5,QQB,552610,QNZ,QOF,QOV,QOo,QMx,QOQ,Qf4,QN7,Qn2,255568,Ws9,(XNs),QOH,QL6,QMf]⟩,⟨[Yb,Qc,Wq,Wg,Qa,QO,Qb,Qe,Qg,Qs,Zl,Qjl,Qaz,QA,Qal,QwK,ZN,Qr],[1,544855,110522,237265,5149881,552589,Qs2,746944,4998843997,1156003,4815,3106439,8766728,1206828,8098660,1503665,306188,19742613]⟩,⟨[Yb,Qc,Wq,Wg,Qh,Qa,Qb,Qe,Qg,Zl,Qaz,QA,Qal,QwK,ZN,QY,VF,QD],[1,544855,110522,237265,3106439,8256320,Qs2,746944,Xt,4815,2553850,7419706,8098660,1503665,306188,(-5108899),2553850,ZF0]⟩,⟨[Yb,Qc,Wq,Wg,Qa,QO,Qb,Qe,Qg,Qs,Zl,Qjl,Qaz,Qal,QwK,ZN,Zt,Qr],[1,544855,110522,237265,4948743,1156003,Qs2,746944,4998843997,1156003,4815,3709853,Q5M,8098660,1503665,306188,201138,24771063]⟩,⟨[Yb,Qc,Wq,Wg,Qo,Qa,Qb,Qe,Qg,Qs,Zl,Qjl,Qaz,Qal,QwK,ZN,Qbt,Qr],[1,544855,110522,237265,4071423,1078458,Qs2,746944,4998843997,1156003,4815,4865856,WIn,8098660,1503665,306188,ZF0,QQx]⟩,⟨[Yb,Wq,Wg,Qh,Qa,Qb,Qf,Qe,Qi,Qs,Qt,QL,Zl,Qaz,QnB,Qa6,Vy,QJB],[5,552610,QL6,QNZ,QOF,QOV,QOo,QMx,QOQ,Qf4,QN7,Qn2,4689000,(XNs),(WR4),(W3K),QMf,QOH]⟩,⟨[Yb,Wg,Qh,Qa,Qb,Qf,Qe,Qi,Qs,Qt,QL,Zl,Qaz,QnB,Qa6,Vy,QEI,Qd],[5,QL6,QNZ,QOF,QOV,QOo,QMx,QOQ,Qf4,QN7,Qn2,1630376,(XNs),(WR4),(W3K),QMf,QOH,552610]⟩,⟨[Yb,Wq,Wg,Qh,Qa,Qb,Qf,Qe,Qi,Qs,Qt,QL,VR,Zl,Qaz,QhF,Vy,QRS],[5,552610,QL6,QNZ,QOF,QOV,QOo,QMx,QOQ,Qf4,QN7,Qn2,QQB,1885944,(XNs),(WR4),QMf,QOH]⟩,⟨[Yb,Qa,Qb,Qf,Qe,Qi,Qs,VR,Zl,Qjl,Zr,Qaz,QA,QhF,Vy,Qd,Xr,Qr],[6,38571713,62323583,4356893,4481664,59986127964,QaY,3269130,16374,4951547,13687087,1167554,4541842,(-2794450),1837128,663132,1423590,57076262]⟩,⟨[Yb,Qa,Qb,Qe,Qg,VR,Zl,Qq,Qaz,QhF,Vy,Qie,Qd,Xr,QY,VF,QD,JU],[1,34828705,Qs2,746944,Xt,544855,22261847,19152679,(-1156003),134099,306188,(Xky),110522,237265,5417246,Q5M,ZF0,11129559]⟩,⟨[Yb,Qa,Qb,Qe,Qg,VR,Qq,Qaz,QhF,Vy,Qie,Qd,Xr,QY,VF,QD,QEU,JX],[1,34828705,Qs2,746944,Xt,544855,19152679,(-1156003),134099,306188,(Xky),110522,237265,5417246,Q5M,ZF0,22261847,11129559]⟩,⟨[Yb,Qa,Qb,Qe,Qg,VR,Qq,Qaz,QhF,Vy,Qie,Qd,Xr,QY,VF,QD,Q6n,JZ],[1,34828705,Qs2,746944,Xt,544855,19152679,(-1156003),134099,306188,(Xky),110522,237265,5417246,Q5M,ZF0,22261847,11129559]⟩,⟨[Yb,Qa,Qb,Qe,Qg,VR,Qq,Qaz,QhF,Vy,Qie,Qd,Xr,QY,VF,QD,WFn,J2],[1,34828705,Qs2,746944,Xt,544855,19152679,(-1156003),134099,306188,(Xky),110522,237265,5417246,Q5M,ZF0,22261847,11129559]⟩,⟨[Yb,Qa,Qb,Qe,Qg,VR,Qq,Qaz,QhF,Vy,Qie,Qd,Xr,QY,VF,QD,Yh,J5],[1,34828705,Qs2,746944,Xt,544855,19152679,(-1156003),134099,306188,(Xky),110522,237265,5417246,Q5M,ZF0,22261847,11129559]⟩,⟨[Yb,Qh,Qa,Qb,Qe,Qg,VR,Qaz,QA,QhF,Vy,Qie,Qd,Xr,QY,VF,QD,Yk],[1,3106439,8256320,Qs2,746944,Xt,544855,2553850,7419706,7553805,306188,(Xky),110522,237265,(-5108899),2553850,ZF0,2729]⟩,⟨[Yb,Wq,Wg,Qh,Qa,Qb,Qf,Qe,Qi,Qs,Qt,QL,VR,Zl,Qaz,QA,Qow,Vy],[3,331566,711795,WOe,21761630,38005335,9021990,WhL,30010531465,VD,4364173,4367770,237340,1759276,(-4367770),7222468,1397225,918564]⟩,⟨[Ya,Qc,Wq,Wg,Qh,Qj,Qp,QO,Qb,Qf,Qe,Qi,Qs,Zl,Qag,V9,Qnj,QeC],[20,QFq,QBS,QDn,QKT,Wtd,QKn,Qrq,QKN,QJ3,QBK,Wtg,QbE,32266416,Waj,9722203,QB6,Qrq]⟩,⟨[Ya,Qc,Wq,Wg,Qh,Qj,Qp,QO,Qb,Qf,Qe,Qi,Qs,Zl,Qag,QPu,ZN,QeC],[20,QFq,QBS,QDn,QKT,Wtd,QKn,Qrq,QKN,QJ3,QBK,Wtg,QbE,15017193,Waj,QIG,QB6,Qrq]⟩,⟨[Ya,Wg,Qh,Qj,Qp,QO,Qb,Qf,Qe,Qi,Qs,Zl,Qa8,Qd,ZN,QeC,QnB,Qa6],[20,QDn,QKT,Wtd,QKn,Qrq,QKN,QJ3,QBK,Wtg,QbE,ZiL,QIG,QBS,QB6,Qrq,(WyN),(WRZ)]⟩,⟨[Ya,Wg,Qh,Qj,Qp,QO,Qb,Qf,Qe,Qi,Qs,VR,Zl,Qa8,Qd,ZN,QeC,QhF],[20,QDn,QKT,Wtd,QKn,Qrq,QKN,QJ3,QBK,Wtg,QbE,QFq,206656462,QIG,QBS,QB6,Qrq,(WyN)]⟩,⟨[Ya,Wg,Qh,Qj,Qp,QO,Qb,Qf,Qe,Qi,Qs,Zl,Qa8,Qd,ZN,QeC,Qve,Qow],[20,QDn,QKT,Wtd,QKn,Qrq,QKN,QJ3,QBK,Wtg,QbE,Zn8,QIG,QBS,QB6,Qrq,Waj,QFq]⟩,⟨[Ya,Wg,Qh,Qp,Qb,Qf,Qe,Qg,Zl,Qa8,Qd,ZN,QeC,QY,VF,QD,QnB,Qa6],[20,QDn,QKT,QKn,QKN,QJ3,QBK,QbE,ZiL,QIG,QBS,QB6,Qrq,(Q7q),(QL4),Q5b,(WyN),(WRZ)]⟩,⟨[Ya,Wg,Qh,Qp,Qb,Qf,Qe,Qg,Zl,Qa8,Qd,ZN,QeC,QY,VF,QD,QhF,QdF],[60,Zkk,ZFM,Zq0,ZDn,ZIr,ZqV,QOB,ZMJ,ZqL,ZsT,Zml,ZGg,(ZzM),(Zhv),ZDl,(ZzD),QFq]⟩,⟨[Ya,Wg,Qh,Qp,Qb,Qf,Qe,Qg,Zl,Qa8,Qd,ZN,QeC,QY,VF,QD,Qve,Qow],[20,QDn,QKT,QKn,QKN,QJ3,QBK,QbE,Zn8,QIG,QBS,QB6,Qrq,(Q7q),(QL4),Q5b,Waj,QFq]⟩,⟨[Ya,Wg,Qh,Qp,Qb,Qf,Qe,Qg,Qa8,Qd,ZN,QeC,QY,VF,QD,QEU,QnB,Qa6],[20,QDn,QKT,QKn,QKN,QJ3,QBK,QbE,QIG,QBS,QB6,Qrq,(Q7q),(QL4),Q5b,ZiL,(WyN),(WRZ)]⟩,⟨[Ya,Wg,Qh,Qp,Qb,Qf,Qe,Qg,Qa8,Qd,ZN,QeC,QY,VF,QD,QEU,QhF,QdF],[60,Zkk,ZFM,Zq0,ZDn,ZIr,ZqV,QOB,ZqL,ZsT,Zml,ZGg,(ZzM),(Zhv),ZDl,ZMJ,(ZzD),QFq]⟩]
private theorem Up:FQ.allOk 17 UN=true:=by decide +kernel
private abbrev UO:List FQ.C:=[⟨[Ya,Wg,Qh,Qp,Qb,Qf,Qe,Qg,Qa8,Qd,ZN,QeC,QY,VF,QD,QEU,Qve,Qow],[20,QDn,QKT,QKn,QKN,QJ3,QBK,QbE,QIG,QBS,QB6,Qrq,(Q7q),(QL4),Q5b,Zn8,Waj,QFq]⟩,⟨[Ya,Wg,Qh,Qp,Qb,Qf,Qe,Qg,Qa8,Qd,ZN,QeC,QY,VF,QD,Q6n,QnB,Qa6],[20,QDn,QKT,QKn,QKN,QJ3,QBK,QbE,QIG,QBS,QB6,Qrq,(Q7q),(QL4),Q5b,ZiL,(WyN),(WRZ)]⟩,⟨[Ya,Wg,Qh,Qp,Qb,Qf,Qe,Qg,Qa8,Qd,ZN,QeC,QY,VF,QD,Q6n,QhF,QdF],[60,Zkk,ZFM,Zq0,ZDn,ZIr,ZqV,QOB,ZqL,ZsT,Zml,ZGg,(ZzM),(Zhv),ZDl,ZMJ,(ZzD),QFq]⟩,⟨[Ya,Wg,Qh,Qp,Qb,Qf,Qe,Qg,Qa8,Qd,ZN,QeC,QY,VF,QD,Q6n,Qve,Qow],[20,QDn,QKT,QKn,QKN,QJ3,QBK,QbE,QIG,QBS,QB6,Qrq,(Q7q),(QL4),Q5b,Zn8,Waj,QFq]⟩,⟨[Ya,Wg,Qh,Qp,Qb,Qf,Qe,Qg,Qa8,Qd,ZN,QeC,QY,VF,QD,WFn,QnB,Qa6],[20,QDn,QKT,QKn,QKN,QJ3,QBK,QbE,QIG,QBS,QB6,Qrq,(Q7q),(QL4),Q5b,ZiL,(WyN),(WRZ)]⟩,⟨[Ya,Wg,Qh,Qp,Qb,Qf,Qe,Qg,Qa8,Qd,ZN,QeC,QY,VF,QD,WFn,QhF,QdF],[60,Zkk,ZFM,Zq0,ZDn,ZIr,ZqV,QOB,ZqL,ZsT,Zml,ZGg,(ZzM),(Zhv),ZDl,ZMJ,(ZzD),QFq]⟩,⟨[Ya,Wg,Qh,Qp,Qb,Qf,Qe,Qg,Qa8,Qd,ZN,QeC,QY,VF,QD,WFn,Qve,Qow],[20,QDn,QKT,QKn,QKN,QJ3,QBK,QbE,QIG,QBS,QB6,Qrq,(Q7q),(QL4),Q5b,Zn8,Waj,QFq]⟩,⟨[Ya,Wg,Qh,Qp,Qb,Qf,Qe,Qg,Qa8,Qd,ZN,QeC,QY,VF,QD,Yh,QnB,Qa6],[20,QDn,QKT,QKn,QKN,QJ3,QBK,QbE,QIG,QBS,QB6,Qrq,(Q7q),(QL4),Q5b,ZiL,(WyN),(WRZ)]⟩,⟨[Ya,Wg,Qh,Qp,Qb,Qf,Qe,Qg,Qa8,Qd,ZN,QeC,QY,VF,QD,Yh,QhF,QdF],[60,Zkk,ZFM,Zq0,ZDn,ZIr,ZqV,QOB,ZqL,ZsT,Zml,ZGg,(ZzM),(Zhv),ZDl,ZMJ,(ZzD),QFq]⟩,⟨[Ya,Wg,Qh,Qp,Qb,Qf,Qe,Qg,Qa8,Qd,ZN,QeC,QY,VF,QD,Yh,Qve,Qow],[20,QDn,QKT,QKn,QKN,QJ3,QBK,QbE,QIG,QBS,QB6,Qrq,(Q7q),(QL4),Q5b,Zn8,Waj,QFq]⟩,⟨[Ya,Wg,Qh,Qp,Qb,Qf,Qe,Qg,Qa8,Qd,ZN,QeC,QY,VF,QD,Yk,QnB,Qa6],[20,QDn,QKT,QKn,QKN,QJ3,QBK,QbE,QIG,QBS,QB6,Qrq,(Q7q),(QL4),Q5b,ZiL,(WyN),(WRZ)]⟩,⟨[Ya,Wg,Qh,Qp,Qb,Qf,Qe,Qg,Qa8,Qd,ZN,QeC,QY,VF,QD,Yk,QhF,QdF],[60,Zkk,ZFM,Zq0,ZDn,ZIr,ZqV,QOB,ZqL,ZsT,Zml,ZGg,(ZzM),(Zhv),ZDl,ZMJ,(ZzD),QFq]⟩,⟨[Ya,Wg,Qh,Qp,Qb,Qf,Qe,Qg,Qa8,Qd,ZN,QeC,QY,VF,QD,Yk,Qve,Qow],[20,QDn,QKT,QKn,QKN,QJ3,QBK,QbE,QIG,QBS,QB6,Qrq,(Q7q),(QL4),Q5b,Zn8,Waj,QFq]⟩,⟨[Ya,Wg,Qh,Qp,Qb,Qf,Qe,Qg,Qa8,Qd,ZN,QeC,QY,VF,QD,Ym,QnB,Qa6],[20,QDn,QKT,QKn,QKN,QJ3,QBK,QbE,QIG,QBS,QB6,Qrq,(Q7q),(QL4),Q5b,ZiL,(WyN),(WRZ)]⟩,⟨[Ya,Wg,Qh,Qp,Qb,Qf,Qe,Qg,Qa8,Qd,ZN,QeC,QY,VF,QD,Ym,QhF,QdF],[60,Zkk,ZFM,Zq0,ZDn,ZIr,ZqV,QOB,ZqL,ZsT,Zml,ZGg,(ZzM),(Zhv),ZDl,ZMJ,(ZzD),QFq]⟩,⟨[Ya,Wg,Qh,Qp,Qb,Qf,Qe,Qg,Qa8,Qd,ZN,QeC,QY,VF,QD,Ym,Qve,Qow],[20,QDn,QKT,QKn,QKN,QJ3,QBK,QbE,QIG,QBS,QB6,Qrq,(Q7q),(QL4),Q5b,Zn8,Waj,QFq]⟩,⟨[Ya,Wg,Qh,Qp,Qb,Qf,Qe,Qg,Qa8,Qd,ZN,QeC,QY,VF,QD,Yo,QnB,Qa6],[20,QDn,QKT,QKn,QKN,QJ3,QBK,QbE,QIG,QBS,QB6,Qrq,(Q7q),(QL4),Q5b,ZiL,(WyN),(WRZ)]⟩,⟨[Ya,Wg,Qh,Qp,Qb,Qf,Qe,Qg,Qa8,Qd,ZN,QeC,QY,VF,QD,Yo,QhF,QdF],[60,Zkk,ZFM,Zq0,ZDn,ZIr,ZqV,QOB,ZqL,ZsT,Zml,ZGg,(ZzM),(Zhv),ZDl,ZMJ,(ZzD),QFq]⟩,⟨[Ya,Wg,Qh,Qp,Qb,Qf,Qe,Qg,Qa8,Qd,ZN,QeC,QY,VF,QD,Yo,Qve,Qow],[20,QDn,QKT,QKn,QKN,QJ3,QBK,QbE,QIG,QBS,QB6,Qrq,(Q7q),(QL4),Q5b,Zn8,Waj,QFq]⟩,⟨[Ya,Wg,Qh,Qp,Qb,Qf,Qe,Qg,Qa8,Qd,ZN,QeC,QY,VF,QD,Yp,QnB,Qa6],[20,QDn,QKT,QKn,QKN,QJ3,QBK,QbE,QIG,QBS,QB6,Qrq,(Q7q),(QL4),Q5b,ZiL,(WyN),(WRZ)]⟩,⟨[Ya,Wg,Qh,Qp,Qb,Qf,Qe,Qg,Qa8,Qd,ZN,QeC,QY,VF,QD,Yp,QhF,QdF],[60,Zkk,ZFM,Zq0,ZDn,ZIr,ZqV,QOB,ZqL,ZsT,Zml,ZGg,(ZzM),(Zhv),ZDl,ZMJ,(ZzD),QFq]⟩,⟨[Ya,Wg,Qh,Qp,Qb,Qf,Qe,Qg,Qa8,Qd,ZN,QeC,QY,VF,QD,Yp,Qve,Qow],[20,QDn,QKT,QKn,QKN,QJ3,QBK,QbE,QIG,QBS,QB6,Qrq,(Q7q),(QL4),Q5b,Zn8,Waj,QFq]⟩,⟨[Ya,Wg,Qh,Qp,Qb,Qf,Qe,Qg,VR,Qa8,Qd,ZN,QeC,QY,VF,QD,YL,YM],[4,QCL,ZCL,Z5n,ZXH,Z10,QDf,ZP,QEn,1731003,525500,QCT,5767388,Z1f,(ZWT),QP2,Z1w,Z1r]⟩,⟨[Ya,Wg,Qh,Qp,Qb,Qf,Qe,Qg,VR,Qa8,Qd,ZN,QeC,QY,VF,QD,YQ,YR],[4,QCL,ZCL,Z5n,ZXH,Z10,QDf,ZP,QEn,1731003,525500,QCT,5767388,Z1f,(ZWT),QP2,Z1w,Z1r]⟩,⟨[Ya,Wg,Qh,Qp,Qb,Qf,Qe,Qg,VR,Qa8,Qd,ZN,QeC,QY,VF,QD,YV,YW],[4,QCL,ZCL,Z5n,ZXH,Z10,QDf,ZP,QEn,1731003,525500,QCT,5767388,Z1f,(ZWT),QP2,Z1w,Z1r]⟩,⟨[Ya,Wg,Qh,Qp,Qb,Qf,Qe,Qg,VR,Qa8,Qd,ZN,QeC,QY,VF,QD,Y0,Y1],[4,QCL,ZCL,Z5n,ZXH,Z10,QDf,ZP,QEn,1731003,525500,QCT,5767388,Z1f,(ZWT),QP2,Z1w,Z1r]⟩,⟨[Ya,Wg,Qh,Qp,Qb,Qf,Qe,Qg,VR,Qa8,Qd,ZN,QeC,QY,VF,QD,Y3,Y4],[4,QCL,ZCL,Z5n,ZXH,Z10,QDf,ZP,QEn,1731003,525500,QCT,5767388,Z1f,(ZWT),QP2,Z1w,Z1r]⟩,⟨[Ya,Wg,Qh,Qp,Qb,Qf,Qe,Qg,VR,Qa8,Qd,ZN,QeC,QY,VF,QD,Y6,Y7],[4,QCL,ZCL,Z5n,ZXH,Z10,QDf,ZP,QEn,1731003,525500,QCT,5767388,Z1f,(ZWT),QP2,Z1w,Z1r]⟩,⟨[Ya,Wg,Qh,Qp,Qb,Qf,Qe,Qg,VR,Qa8,Qd,ZN,QeC,QY,VF,QD,Y8,Y9],[4,QCL,ZCL,Z5n,ZXH,Z10,QDf,ZP,QEn,1731003,525500,QCT,5767388,Z1f,(ZWT),QP2,Z1w,Z1r]⟩,⟨[Ya,Wg,Qh,Qp,Qb,Qf,Qe,Qg,VR,Qa8,Qd,ZN,QeC,QY,VF,QD,Ja,Jb],[4,QCL,ZCL,Z5n,ZXH,Z10,QDf,ZP,QEn,1731003,525500,QCT,5767388,Z1f,(ZWT),QP2,Z1w,Z1r]⟩,⟨[Ya,Qc,Wg,Qh,Qp,Qb,Qf,Qe,Qg,Qag,Qa8,Qd,ZN,QeC,QY,VF,QD,Jc],[20,QFq,QDn,QKT,QKn,QKN,QJ3,QBK,QbE,Waj,QIG,QBS,QB6,Qrq,(Q7q),(QL4),Q5b,395470]⟩,⟨[Ya,Qc,Qh,Qp,Qb,Qf,Qe,Qi,Qs,Zl,Qag,Qy,QU,Qd,Qpl,QJK,Qay,QbU],[6,Zo5,22146138,80394988,168738878,22175020,ZqU,X6h,QaY,28549353,59186962,112466,2253082,788250,Zkj,18595909,Zmk,WUB]⟩]
private theorem Uu:FQ.allOk 17 UO=true:=by decide +kernel
private abbrev UP:List FQ.C:=[⟨[Ya,Qc,Qh,Qp,Qb,Qf,Qe,Qi,Qs,Zl,Qag,Qy,QU,WfF,Qv0,Ql,QRO,QbU],[6,Zo5,22146138,80394988,168738878,22175020,ZqU,X6h,QaY,22820474,59186962,112466,2253082,WUB,788250,Zkj,Zmk,WUB]⟩,⟨[Ya,Qc,Qh,Qp,Qb,Qf,Qe,Qi,Qs,Zl,Qag,Qy,QU,Qum,Qpl,QUv,Qi9,QbU],[6,Zo5,22146138,80394988,168738878,22175020,ZqU,X6h,QaY,15515095,59186962,112466,2253082,788250,Zkj,17807659,Zmk,WUB]⟩,⟨[Ya,Qh,Qp,Qb,Qf,Qe,Q6,Qi,Qs,VR,Zl,Qy,Ww,Qum,Qpl,QCq,ZQ4,QbU],[3,4990616,25779506,83242898,Xna,2630598,6082453,29992113504,VD,1956531,3820836,WAW,7208994,394125,752319,4967118,1129053,3404550]⟩,⟨[Ya,Qc,Wg,Qj,Qp,Qf,Qe,Qi,Qs,Zl,Qag,Qq,Zr,XS,Qaz,Qa8,Qd,ZN],[4,QEn,QCL,362057880,124247768,35415092,QDf,WCd,ZP,79094,77717356,31166328,45930420,149249912,(-45930420),33299827,525500,QCT]⟩,⟨[Ya,Qc,Wq,Wg,Qj,Qp,Qb,Qf,Qe,Qi,Qs,Zl,Qag,Qq,Zr,Qaz,Qlq,Qbj],[20,QFq,QBS,QDn,Wtd,XUq,X3C,27825548,QBK,Wtg,QbE,3099807,Waj,6581728,Qrq,(QL4),QIG,QB6]⟩,⟨[Ya,Qc,Qp,Qb,Qf,Qe,Qi,Qs,Zl,Qag,Qq,Qaz,Qqa,Qd,Xr,Vy,Ji,Qr],[12,Zcb,39771712,ZIy,WuZ,W33,119968454016,Vk,16692776,37971736,36109912,(-40201094),WAW,W5C,W8I,Zae,40201094,XCU]⟩,⟨[Ya,Qc,Qa,Qb,Qe,Qg,Zl,Qq,Qaz,Qal,Qqa,Qd,Xr,Vy,QY,VF,QD,Je],[4,QEn,100740572,Wzp,QDf,ZP,21849660,93463644,(-5257664),3628156,(ZW0),525500,QCL,QCT,25274620,WuZ,QP2,54113868]⟩,⟨[Ya,Qc,Qa,Qb,Qe,Qg,Qq,Qaz,Qal,Qqa,Qd,Xr,Vy,Ji,QY,VF,QD,QEU],[4,QEn,100740572,Wzp,QDf,ZP,93463644,(-5257664),3628156,(ZW0),525500,QCL,QCT,54113868,25274620,WuZ,QP2,21849660]⟩,⟨[Ya,Qc,Qb,Qf,Qe,Qi,Qs,Qag,Qq,Zr,Qaz,Qqa,Qd,Xr,Vy,QEU,Bk,Bl],[12,Zcb,276366024,20553420,W33,119968454016,Vk,32845172,104184408,42454176,(-37637812),3361431,W5C,W8I,Zae,7357748,19277956,24094320]⟩,⟨[Ya,Qc,Qh,Qp,Qb,Qf,Qe,Qi,Qs,Qt,Qaz,Qal,Qqa,Qd,Xr,Vy,Bm,Zv3],[24,15652248,249388928,151763248,665943184,97712408,21044784,240106724736,Wmg,169816704,(QL4),(-75943472),24719177,3153000,6018552,9032424,Qrq,47016636]⟩,⟨[Ya,Qc,Qp,Qb,Qf,Qe,Qi,Qs,Qag,Qq,Zr,Qaz,Qqa,Qd,Xr,Vy,Q6n,Bo],[4,QEn,32125760,92122008,6851140,QDf,WCd,ZP,17374376,2602376,14151392,(-15758930),3128337,525500,QCL,QCT,847128,1607538]⟩,⟨[Ya,Qc,Qj,Qp,Qb,Qe,Qi,Qs,Qag,Qq,Zr,Qaz,Qqa,Qd,Xr,Vy,Bp,Jh],[8,ZqR,41106840,71028544,156839456,Zsl,79978969344,Qwq,41599892,12130008,WuZ,(-34943430),8393023,Zij,ZlK,ZnN,8755890,5156884]⟩,⟨[Ya,Qc,Qj,Qp,Qb,Qf,Qe,Qi,Qs,Qag,Qq,Zr,Qaz,Qqa,Qd,Xr,Vy,WFn],[20,QFq,Wtd,XUq,X3C,27825548,QBK,Wtg,QbE,Waj,6581728,Qrq,(QL4),QIG,QBS,QDn,QB6,1020564]⟩,⟨[Ya,Qc,Qh,Qj,Qp,Qb,Qe,Qi,Qs,Qag,Zr,Qaz,Qqa,Qd,Xr,Vy,QEU,Bs],[6,Zo5,6373146,30830130,62368914,117629592,ZqU,X6h,QaY,38156306,36642153,(-29685766),7261683,788250,Zkj,Zmk,3088724,6956387]⟩,⟨[Ya,Qc,Qh,Qj,Qp,QO,Qe,Qi,Qs,Qag,Zr,Qaz,Qqa,Qd,Xr,Vy,Bt,Bu],[2,1304354,80544110,127906302,59999502,39209864,1753732,Wtf,VO,50899058,31818983,(-50134694),12223027,262750,501546,752702,20894153,42298588]⟩,⟨[Ya,Qc,Wq,Qj,Qp,Qb,Qf,Qe,Qi,Qs,Qag,Qq,Zr,Qaz,QhE,Ql,Qcp,QEU],[20,QFq,QBS,Wtd,XUq,X3C,27825548,QBK,Wtg,QbE,Waj,6581728,Qrq,(QL4),QIG,QDn,QB6,1213341]⟩,⟨[Ya,Qc,Wq,Wg,Qh,Qp,Qb,Qe,Qt,Zl,Qjl,Qaz,QA,QcI,Qal,QwK,ZN,X7],[4,QEn,525500,QCL,1983800,Z7J,Wzp,QDf,QP2,342327,489118,1467354,16660915,6145587,39704068,7372929,QCT,ZP]⟩,⟨[Ya,Qc,Wq,Wg,Qh,Qp,Qb,Qe,Qg,Qs,Zl,Qaz,QA,Qal,QwK,ZN,Qbo,QcD],[12,Zcb,W5C,W8I,54021876,67130260,381827796,W33,X6h,15772992,1026981,38340876,69886860,119112204,22118787,Zae,28803784,9537092]⟩,⟨[Ya,Qc,Wq,Wg,Qp,Qb,Qe,Qg,Qs,Zl,Qq,Qjl,Qaz,Qal,QwK,ZN,Qbt,Qbm],[4,QEn,525500,QCL,24853632,Wzp,QDf,Wtf,WYc,342327,75175188,23295620,59371532,39704068,7372929,QCT,QP2,18709444]⟩,⟨[Ya,Wq,Wg,Qj,Qp,Qb,Qf,Qe,Qi,Qs,Zl,Qq,Zr,Qaz,QnB,Qa6,Vy,QJB],[20,QBS,QDn,Wtd,XUq,X3C,27825548,QBK,Wtg,QbE,23305525,6581728,Qrq,(QL4),(WyN),(WRZ),QB6,QIG]⟩,⟨[Ya,Wg,Qj,Qp,Qb,Qf,Qe,Qi,Qs,Zl,Qq,Zr,Qaz,QnB,Qa6,Vy,QEI,Qd],[20,QDn,Wtd,XUq,X3C,27825548,QBK,Wtg,QbE,8683802,6581728,Qrq,(QL4),(WyN),(WRZ),QB6,QIG,QBS]⟩,⟨[Ya,Wq,Wg,Qj,Qp,Qb,Qf,Qe,Qi,Qs,VR,Zl,Qq,Zr,Qaz,QhF,Vy,QRS],[20,QBS,QDn,Wtd,XUq,X3C,27825548,QBK,Wtg,QbE,QFq,9897143,6581728,Qrq,(QL4),(WyN),QB6,QIG]⟩,⟨[Ya,Qh,Qj,Qp,Qb,Qf,Qe,QL,VR,Zl,Zr,Qaz,QhF,Vy,Qie,Qd,Xr,X7],[60,32831456,110448008,Zq0,1395825848,136053284,ZqV,Q5b,39130620,872640,188629924,(Zhv),(-309391488),Zml,ZqL,ZsT,Zkk,QOB]⟩,⟨[Ya,Qb,Qf,Qe,Qg,Qs,VR,Zl,Qaz,QhF,Vy,Qie,Qd,Xr,Qbo,QcD,Qr,Bz],[8,ZGB,ZNf,Zsl,WCd,QP2,ZqR,ZNg,ZMb,ZIP,ZnN,(Zzs),Zij,ZlK,ZJx,610300,ZFy,WBI]⟩,⟨[Ya,Qh,Qj,Qp,QO,Qe,Qg,Qs,VR,Zr,Qaz,QhF,Vy,Qie,Qd,Xr,BA,BB],[6,31728412,383718906,179998506,117629592,ZqU,29992113504,7886496,Zo5,95456949,(-213042909),(-198879736),Zmk,36669081,788250,Zkj,43632,104951959]⟩,⟨[Ya,Qb,Qf,Qe,Qg,Qs,VR,Qaz,QhF,Vy,Qie,Qd,Xr,Qbo,QcD,Qr,QEU,BD],[8,ZGB,ZNf,Zsl,WCd,QP2,ZqR,ZMb,ZIP,ZnN,(Zzs),Zij,ZlK,ZJx,610300,ZFy,ZNg,WBI]⟩,⟨[Ya,Qb,Qf,Qe,Qg,Qs,VR,Qaz,QhF,Vy,Qie,Qd,Xr,Qbo,QcD,Qr,Q6n,BF],[8,ZGB,ZNf,Zsl,WCd,QP2,ZqR,ZMb,ZIP,ZnN,(Zzs),Zij,ZlK,ZJx,610300,ZFy,ZNg,WBI]⟩,⟨[Ya,Qb,Qf,Qe,Qg,Qs,VR,Qaz,QhF,Vy,Qie,Qd,Xr,Qbo,QcD,Qr,WFn,BI],[8,ZGB,ZNf,Zsl,WCd,QP2,ZqR,ZMb,ZIP,ZnN,(Zzs),Zij,ZlK,ZJx,610300,ZFy,ZNg,WBI]⟩,⟨[Ya,Qb,Qf,Qe,Qg,Qs,VR,Qaz,QhF,Vy,Qie,Qd,Xr,Qbo,QcD,Qr,Yh,BK],[8,ZGB,ZNf,Zsl,WCd,QP2,ZqR,ZMb,ZIP,ZnN,(Zzs),Zij,ZlK,ZJx,610300,ZFy,ZNg,WBI]⟩,⟨[Ya,Qb,Qf,Qe,Qg,Qs,VR,Qaz,QhF,Vy,Qie,Qd,Xr,Qbo,QcD,Qr,Yk,BN],[8,ZGB,ZNf,Zsl,WCd,QP2,ZqR,ZMb,ZIP,ZnN,(Zzs),Zij,ZlK,ZJx,610300,ZFy,ZNg,WBI]⟩,⟨[Ya,Qb,Qf,Qe,Qg,Qs,VR,Qaz,QhF,Vy,Qie,Qd,Xr,Qbo,QcD,Qr,Ym,BQ],[8,ZGB,ZNf,Zsl,WCd,QP2,ZqR,ZMb,ZIP,ZnN,(Zzs),Zij,ZlK,ZJx,610300,ZFy,ZNg,WBI]⟩,⟨[Ya,Qb,Qf,Qe,Qg,Qs,VR,Qaz,QhF,Vy,Qie,Qd,Xr,Qbo,QcD,Qr,Yo,BT],[8,ZGB,ZNf,Zsl,WCd,QP2,ZqR,ZMb,ZIP,ZnN,(Zzs),Zij,ZlK,ZJx,610300,ZFy,ZNg,WBI]⟩]
private theorem Uq:FQ.allOk 17 UP=true:=by decide +kernel
private abbrev UQ:List FQ.C:=[⟨[Ya,Qb,Qf,Qe,Qg,Qs,VR,Qaz,QhF,Vy,Qie,Qd,Xr,Qbo,QcD,Qr,Yp,BW],[8,ZGB,ZNf,Zsl,WCd,QP2,ZqR,ZMb,ZIP,ZnN,(Zzs),Zij,ZlK,ZJx,610300,ZFy,ZNg,WBI]⟩,⟨[Ya,Qh,Qb,Qe,Qg,Qs,VR,Qaz,QhF,Vy,Qie,Qd,Xr,Qbo,QcD,Qr,B9,Y5],[4,16628992,Wzp,QDf,Wtf,WYc,QEn,24428102,37095360,QCT,(ZW0),525500,QCL,20789638,3638464,115099800,11647810,58176]⟩,⟨[Ya,Qb,Qf,Qe,Qg,Qs,VR,Qaz,QhF,Vy,Qie,Qd,Xr,Qbo,QcD,Qr,Y2,Ua],[4,123942618,3333314,QDf,Wtf,WYc,QEn,19428131,17114265,QCT,(-5706272),525500,QCL,19122981,305150,105099858,33334949,WBI]⟩,⟨[Ya,Qb,Qf,Qe,Qg,Qs,VR,Qaz,QhF,Vy,Qie,Qd,Xr,Qbo,QcD,Qr,YX,Ub],[4,123942618,3333314,QDf,Wtf,WYc,QEn,19428131,17114265,QCT,(-5706272),525500,QCL,19122981,305150,105099858,33334949,WBI]⟩,⟨[Ya,Qb,Qf,Qe,Qg,Qs,VR,Qaz,QhF,Vy,Qie,Qd,Xr,Qbo,QcD,Qr,YS,Uc],[4,123942618,3333314,QDf,Wtf,WYc,QEn,19428131,17114265,QCT,(-5706272),525500,QCL,19122981,305150,105099858,33334949,WBI]⟩,⟨[Ya,Qb,Qf,Qe,Qg,Qs,VR,Qaz,QhF,Vy,Qie,Qd,Xr,Qbo,QcD,Qr,YN,Ud],[4,123942618,3333314,QDf,Wtf,WYc,QEn,19428131,17114265,QCT,(-5706272),525500,QCL,19122981,305150,105099858,33334949,WBI]⟩,⟨[Ya,Qb,Qf,Qe,Qg,Qs,VR,Qaz,QhF,Vy,Qie,Qd,Xr,Qbo,QcD,Qr,YI,Ue],[4,123942618,3333314,QDf,Wtf,WYc,QEn,19428131,17114265,QCT,(-5706272),525500,QCL,19122981,305150,105099858,33334949,WBI]⟩,⟨[Ya,Qh,Qp,Qb,Qe,Qg,VR,Zl,Qaz,QA,QhF,Vy,Qie,Qd,Xr,QY,VF,QD],[4,ZCL,28798984,Wzp,QDf,ZP,QEn,58176,12780292,36075912,37095360,QCT,(ZW0),525500,QCL,(-54364368),12780292,QP2]⟩,⟨[Ya,Qa,Qe,Qg,Qs,VR,Zl,Qjl,Zr,Qaz,QhF,Vy,Qie,Qd,Xr,Zt,Qr,WP],[36,612152512,31567176,179952681024,47318976,23478372,523584,83476644,94637952,155791980,81490368,13548636,(-19037385),4729500,9027828,15079256,705171824,956207484]⟩,⟨[Ya,Qj,Qp,Qb,Qf,Qe,Qg,Qs,VR,Zl,Qq,Qaz,QhF,Vy,Qie,Qd,Xr,Qbt],[4,293305968,66858696,57389072,69886860,QDf,Wtf,WYc,QEn,58176,65638096,(QL4),(-149269600),QCT,27570501,525500,QCL,Qrq]⟩,⟨[Ya,Wq,Wg,Qh,Qp,Qb,Qf,Qe,Qi,Qs,VR,Zl,Qjl,Zr,Qaz,QA,Qow,Vy],[14,1839250,3510822,7633974,127978628,359793594,17548838,12276124,139963196352,70000000000,1336230,10442040,9978683,34061665,(-4125616),20290821,7794248,5268914]⟩]
private theorem Uy:FQ.allOk 17 UQ=true:=by decide +kernel
private abbrev UR:List FQ.C:=[⟨[Yb,Qc,Qh,Qa,Qb,Qf,Qe,Qi,Qs,Qt,QL,Zl,Qag,QU,Qd,Xr,Q2Z,Qay,QEY],[10,5448550,31064390,53278852,126684450,30073300,7469440,100112144542,QjE,33807158,ZIE,14653739,37728696,14444936,1105220,2372650,Zcr,3061880,Zcr]⟩,⟨[Yb,Qc,Qh,Qa,Qb,Qf,Qe,Qi,Qs,Qt,QL,Zl,Qag,QU,Qzg,WkF,Qv0,QRO,QEY],[10,5448550,31064390,53278852,126684450,30073300,7469440,100112144542,QjE,33807158,ZIE,26091442,37728696,14444936,2372650,6082137,1105220,3061880,Zcr]⟩,⟨[Yb,Qc,Qh,Qa,Qb,Qf,Qe,Qi,Qs,Qt,QL,Zl,Qag,QU,QE4,Qzg,Xfy,Qi9,QEY],[10,5448550,31064390,53278852,126684450,30073300,7469440,100112144542,QjE,33807158,ZIE,35318705,37728696,14444936,1105220,2372650,4976917,3061880,Zcr]⟩,⟨[Yb,Qh,Qa,Qb,Qf,Qe,Qi,Qs,Qt,QL,VR,Zl,QU,Xr,QE4,Qzg,QCq,ZQ5,QEY],[10,31064390,53278852,126684450,30073300,7469440,100112144542,QjE,33807158,ZIE,5448550,70078505,14444936,1146843,1105220,1225807,ZKn,3061880,Zcr]⟩,⟨[Ya,Qc,Qh,Qj,Qp,QO,Qb,Qf,Qe,Qi,Qs,Zl,Qag,Qy,Qd,Xr,Q2Z,Qay,QEY],[20,QFq,QKT,Wtd,QKn,Qrq,QKN,QJ3,QBK,Wtg,QbE,34862869,Waj,68996892,QBS,QDn,WUB,QB6,WUB]⟩,⟨[Ya,Qc,Qh,Qj,Qp,QO,Qb,Qf,Qe,Qi,Qs,Zl,Qag,Qy,Qzg,WkF,Qv0,QRO,QEY],[20,QFq,QKT,Wtd,QKn,Qrq,QKN,QJ3,QBK,Wtg,QbE,62667882,Waj,68996892,QDn,15085087,QBS,QB6,WUB]⟩,⟨[Ya,Qc,Qh,Qj,Qp,QO,Qb,Qf,Qe,Qi,Qs,Zl,Qag,Qy,QE4,Qzg,Xfy,Qi9,QEY],[20,QFq,QKT,Wtd,QKn,Qrq,QKN,QJ3,QBK,Wtg,QbE,85217895,Waj,68996892,QBS,QDn,12457587,QB6,WUB]⟩,⟨[Ya,Qh,Qj,Qp,QO,Qb,Qf,Qe,Qi,Qs,VR,Zl,Qy,Xr,QE4,Qzg,QCq,ZQ5,QEY],[20,QKT,Wtd,QKn,Qrq,QKN,QJ3,QBK,Wtg,QbE,QFq,168101445,68996892,2596453,QBS,2419007,103130496,QB6,WUB]⟩,⟨[Ya,Qc,Wq,Qh,Qj,Qp,Qe,Qi,Qs,Qrw,QdH,Zr,Qaz,Qal,QhE,Ql,Qcp,Bx,WfE],[2,1304354,262750,80544110,127906302,59999502,1753732,Wtf,VO,39209864,39209864,31818983,(-71028847),(-30004905),12223027,501546,752702,104981047,31372980]⟩,⟨[Ya,Qc,Wq,Wg,Qh,Qb,Qe,Qg,Qs,Qrw,QdH,Zl,Qjl,Qaz,Qal,QwK,ZN,Zt,Qr],[4,QEn,525500,QCL,66981546,Wzp,QDf,Wtf,WYc,WYc,WYc,342327,18037956,WuZ,39704068,7372929,QCT,23418470,142156734]⟩]
private theorem Uz:FQ.allOk 18 UR=true:=by decide +kernel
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
  have n3:=h.q.hc
  have n4:=h.q.hi
  have n7:=h.q.he.1
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have h4:4∣k-r+w:=by have :=dvd_trans h.hd hb0;omega
  have hwke:2∣k+w-e:=by have:=h.q.hp;omega
  obtain ⟨ez,ezr,erz,kz,kwz,az,ar⟩:=h.noG hz
  simp only[Mode53.zero,Zero,Mode53.spec] at cost
  rcases cost with ⟨F,J,O,c4⟩|⟨F,J,O,c4,h2⟩|⟨F,J⟩|⟨F,J,O⟩|⟨F,J⟩|⟨F,J,O⟩|⟨F,J,O⟩|⟨F,J⟩;exact jnp14 UE 0 n3 n7 n4 h.q.hr h.bi h.cz un ut ezr erz kz J O c4;exact jnp15 Uv 0 n3 n7 n4 h.q.hr h.bi un ut hmin ezr erz kz J O c4 h2;exact jnp15 Uv 1 n3 h.q.hL h.q.hX n7 n4 h.q.hr h.bi h.cz un ut hmin ezr erz F J;exact jnp15 Uv 2 n3 h.q.hL h.q.hX n7 n4 h.q.hr h.bi un ut hmin ezr erz F J O;exact jnp15 Uv 3 n3 h.q.hL h.q.hX n7 n4 h.bi h.cz un ut hmin ezr erz hz.hw F J;exact jnp15 Uv 4 n3 h.q.hL n4 h.bi h.cz un ut uv hmin ez kz kwz F J O;exact jnp15 Uv 5 n3 h.q.hL h.q.hX n4 h.bi un ut uv hmin ez kz kwz F J O;exact jnp15 Uv 6 n3 h.q.hL h.q.hX n4 h.bi h.cz un ut uv hmin ez kz kwz F J
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hb0 hg ie hw hf hp cost
  have hmin:128≤H:=by unfold Level53 at lev;split at lev<;>omega
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have n3:=h.q.hX
  have n4:=h.q.hi
  have n5:=h.bi
  have n6:=h.cz
  have n7:=h.so
  have n8:=h.q.he.2
  have n9:=h.q.hc
  have o0:=h.q.he.1
  have o1:=h.q.ha
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have h4:4∣k-r+w:=by have :=dvd_trans h.hd hb0;omega
  have hwke:2∣k+w-e:=by have:=h.q.hp;omega
  obtain ⟨ef,gr,her,lf⟩:=h.outside hg hw hf
  simp only[Mode53.far,Mode53.spec] at cost
  rcases costs53 cost hp with ⟨F,J⟩|⟨F,J,O⟩|⟨F,J,O⟩|⟨F,J⟩
  ·rcases hf with D|D;exact jnp16 Ur 0 n9 h.q.hL n3 n8 n4 h.q.hK n5 n7 n6 un ut uv hmin hg J D;exact jnp17 Us 0 n9 h.q.hL n3 n8 n4 n5 n7 n6 un ut uv av hmin hg F J D
  ·rcases hf with D|D;exact jnp16 Ur 1 n9 h.q.hL n3 n8 n4 n5 n7 n6 un ut uv hmin hg J O D;exact jnp17 Us 1 n9 h.q.hL n3 n8 n4 n5 n7 n6 un ut uv av hmin hg J O D
  ·rcases hf with D|D
   ·exact jnp16 Ur 2 n9 n3 n8 n4 n5 n7 n6 un ut uv hmin hg F J O D
   ·rcases step53 r (129) with I|I
    ·rcases h.vCases with U|⟨U,a8,e1,c8,e2,c9⟩;exact jnp17 Us 2 n9 n3 o0 n4 o1 n5 n7 n6 un ut hmin her F J O D U;exact jLb fun A=>FQ.f6 Uo 0 hmin hg F D I a8 c8
    ·rcases splitMultiple53 h.hd (by decide) (8) with U|U
     ·rcases h.bucket hg with l|⟨l,b8⟩|⟨l,b8⟩|⟨l,b8⟩;rcases splitMultiple53 hwke (by decide) (96) with j|j;exact jLb fun A=>FQ.f5 UA 0 n8 hmin F I j;exact jnp16 Ur 3 n9 n3 n4 n5 n7 n6 un ut uv ie F J O U l j;exact jnp17 Us 3 n3 n8 n4 n5 n7 n6 un ut uv av hmin F J O D l b8;exact jnp17 Us 4 n3 n8 n4 n5 n7 n6 un ut uv av hmin F J O D l b8;exact jnp17 Us 5 n3 n8 n4 n5 n7 n6 un ut uv av hmin F J O D l b8
     ·rcases step53 r (145) with l|l
      ·rcases h.vCases with j|⟨j,d9,h8,h6,h9,i0⟩;exact jnp17 Us 6 n9 n3 o0 n4 o1 n5 n7 n6 un ut her F J O D U j;exact jLb fun A=>FQ.f6 Uo 1 hg F D U l d9 h6
      ·rcases splitMultiple53 h.hd (by decide) (9) with j|j
       ·rcases h.bucket hg with a1|⟨a1,e5⟩|⟨a1,e5⟩|⟨a1,e5⟩;rcases splitMultiple53 hwke (by decide) (108) with s|s;exact jLb fun A=>FQ.f5 UA 1 n8 F U l s;exact jnp16 Ur 4 n9 n3 n4 n5 n7 n6 un ut uv ie F J O j a1 s;exact jnp17 Us 7 n3 n8 n4 n5 n7 n6 un ut uv av F J O D U a1 e5;exact jnp17 Us 8 n3 n8 n4 n5 n7 n6 un ut uv av F J O D U a1 e5;exact jnp17 Us 9 n3 n8 n4 n5 n7 n6 un ut uv av F J O D U a1 e5
       ·rcases step53 r (161) with a1|a1
        ·rcases h.vCases with s|⟨s,e6,k0,i2,k1,k2⟩;exact jnp17 Us 10 n9 n3 o0 n4 o1 n5 n7 n6 un ut her F J O D j s;exact jLb fun A=>FQ.f6 Uo 2 hg F D j a1 e6 i2
        ·rcases splitMultiple53 h.hd (by decide) (10) with s|s
         ·rcases h.bucket hg with a3|⟨a3,e0⟩|⟨a3,e0⟩|⟨a3,e0⟩;rcases splitMultiple53 hwke (by decide) (120) with a4|a4;exact jLb fun A=>FQ.f5 UA 2 n8 F j a1 a4;exact jnp16 Ur 5 n9 n3 n4 n5 n7 n6 un ut uv ie F J O s a3 a4;exact jnp17 Us 11 n3 n8 n4 n5 n7 n6 un ut uv av F J O D j a3 e0;exact jnp17 Us 12 n3 n8 n4 n5 n7 n6 un ut uv av F J O D j a3 e0;exact jnp17 Us 13 n3 n8 n4 n5 n7 n6 un ut uv av F J O D j a3 e0
         ·rcases step53 r (177) with a3|a3
          ·rcases h.vCases with a4|⟨a4,e7,k3,i3,k4,k5⟩;exact jnp17 Us 14 n9 n3 o0 n4 o1 n5 n7 n6 un ut her F J O D s a4;exact jLb fun A=>FQ.f6 Uo 3 hg F D s a3 e7 i3
          ·rcases splitMultiple53 h.hd (by decide) (11) with a4|a4
           ·rcases h.bucket hg with a7|⟨a7,g5⟩|⟨a7,g5⟩|⟨a7,g5⟩;rcases splitMultiple53 hwke (by decide) (132) with a6|a6;exact jLb fun A=>FQ.f5 UA 3 n8 F s a3 a6;exact jnp16 Ur 6 n9 n3 n4 n5 n7 n6 un ut uv ie F J O a4 a7 a6;exact jnp17 Us 15 n3 n8 n4 n5 n7 n6 un ut uv av F J O D s a7 g5;exact jnp17 Us 16 n3 n8 n4 n5 n7 n6 un ut uv av F J O D s a7 g5;exact jnp17 Us 17 n3 n8 n4 n5 n7 n6 un ut uv av F J O D s a7 g5
           ·rcases step53 r (193) with a7|a7
            ·rcases h.vCases with a6|⟨a6,e8,k6,i4,k7,k8⟩;exact jnp17 Us 18 n9 n3 o0 n4 o1 n5 n7 n6 un ut her F J O D a4 a6;exact jLb fun A=>FQ.f6 Uo 4 hg F D a4 a7 e8 i4
            ·rcases splitMultiple53 h.hd (by decide) (12) with a6|a6
             ·rcases h.bucket hg with a9|⟨a9,g6⟩|⟨a9,g6⟩|⟨a9,g6⟩;exact jnp16 Ur 7 n9 n3 n8 n4 n5 n7 n6 un ut uv F J O a7 a6 a9;exact jnp17 Us 19 n3 n8 n4 n5 n7 n6 un ut uv av F J O D a4 a9 g6;exact jnp17 Us 20 n3 n8 n4 n5 n7 n6 un ut uv av F J O D a4 a9 g6;exact jnp17 Us 21 n3 n8 n4 n5 n7 n6 un ut uv av F J O D a4 a9 g6
             ·rcases step53 r (209) with a9|a9
              ·rcases h.vCases with b2|⟨b2,e9,k9,i5,l0,l1⟩;exact jnp17 Us 22 n9 n3 o0 n4 o1 n5 n7 n6 un ut her F J O D a6 b2;exact jLb fun A=>FQ.f6 Uo 5 hg F D a6 a9 e9 i5
              ·rcases splitMultiple53 h.hd (by decide) (13) with b2|b2
               ·rcases h.bucket hg with b9|⟨b9,g7⟩|⟨b9,g7⟩|⟨b9,g7⟩;exact jnp16 Ur 8 n9 n3 n8 n4 n5 n7 n6 un ut uv F J O a9 b2 b9;exact jnp17 Us 23 n3 n8 n4 n5 n7 n6 un ut uv av F J O D a6 b9 g7;exact jnp17 Us 24 n3 n8 n4 n5 n7 n6 un ut uv av F J O D a6 b9 g7;exact jnp17 Us 25 n3 n8 n4 n5 n7 n6 un ut uv av F J O D a6 b9 g7
               ·rcases step53 r (225) with b9|b9
                ·rcases h.vCases with b3|⟨b3,f0,l2,i6,l3,l4⟩;exact jnp17 Us 26 n9 n3 o0 n4 o1 n5 n7 n6 un ut her F J O D b2 b3;exact jLb fun A=>FQ.f6 Uo 6 hg F D b2 b9 f0 i6
                ·rcases splitMultiple53 h.hd (by decide) (14) with b3|b3;rcases h.bucket hg with c0|⟨c0,g8⟩|⟨c0,g8⟩|⟨c0,g8⟩;exact jnp16 Ur 9 n9 n3 n8 n4 n5 n7 n6 un ut uv F J O b9 b3 c0;exact jnp17 Us 27 n3 n8 n4 n5 n7 n6 un ut uv av F J O D b2 c0 g8;exact jnp17 Us 28 n3 n8 n4 n5 n7 n6 un ut uv av F J O D b2 c0 g8;exact jnp17 Us 29 n3 n8 n4 n5 n7 n6 un ut uv av F J O D b2 c0 g8;rcases step53 r (241) with c0|c0;rcases h.vCases with b4|⟨b4,f1,l5,i7,l6,l7⟩;exact jnp17 Us 30 n9 n3 o0 n4 o1 n5 n7 n6 un ut her F J O D b3 b4;exact jLb fun A=>FQ.f6 Uo 7 hg F D b3 c0 f1 i7;rcases splitMultiple53 h.hd (by decide) (15) with b4|b4;rcases h.bucket hg with c1|⟨c1,g9⟩|⟨c1,g9⟩|⟨c1,g9⟩;exact jnp16 Ur 10 n9 n3 n8 n4 n5 n7 n6 un ut uv F J O c0 b4 c1;exact jnp17 Us 31 n3 n8 n4 n5 n7 n6 un ut uv av F J O D b3 c1 g9;exact jnp17 Ut 0 n3 n8 n4 n5 n7 n6 un ut uv av F J O D b3 c1 g9;exact jnp17 Ut 1 n3 n8 n4 n5 n7 n6 un ut uv av F J O D b3 c1 g9;rcases step53 r (257) with c1|c1;rcases h.vCases with b6|⟨b6,f3,l8,i8,l9,m0⟩;exact jnp17 Ut 2 n9 n3 o0 n4 o1 n5 n7 n6 un ut her F J O D b4 b6;exact jLb fun A=>FQ.f6 Uo 8 hg F D b4 c1 f3 i8;rcases splitMultiple53 h.hd (by decide) (16) with b6|b6;rcases h.bucket hg with c3|⟨c3,h0⟩|⟨c3,h0⟩|⟨c3,h0⟩;exact jnp16 Ur 11 n9 n3 n8 n4 n5 n7 n6 un ut uv F J O c1 b6 c3;exact jnp17 Ut 3 n3 n8 n4 n5 n7 n6 un ut uv av F J O D b4 c3 h0;exact jnp17 Ut 4 n3 n8 n4 n5 n7 n6 un ut uv av F J O D b4 c3 h0;exact jnp17 Ut 5 n3 n8 n4 n5 n7 n6 un ut uv av F J O D b4 c3 h0;rcases step53 r (273) with c3|c3;rcases h.vCases with b7|⟨b7,g0,m1,i9,m2,m3⟩;exact jnp17 Ut 6 n9 n3 o0 n4 o1 n5 n7 n6 un ut her F J O D b6 b7;exact jLb fun A=>FQ.f6 Uo 9 hg F D b6 c3 g0 i9;rcases splitMultiple53 h.hd (by decide) (17) with b7|b7;exact jnp17 Ut 7 n3 n8 n4 n5 n7 n6 un ut uv av cm F J O D c3 b7;rcases step53 r (289) with d0|d0;rcases h.vCases with c5|⟨c5,j0,m4,j1,m5,m6⟩;exact jnp17 Ut 8 n9 n3 o0 n4 o1 n5 n7 n6 un ut her F J O D b7 c5;exact jLb fun A=>FQ.f6 Uo 10 hg F D b7 d0 j0 j1;rcases splitMultiple53 h.hd (by decide) (18) with c5|c5;exact jnp17 Ut 9 n3 n8 n4 n5 n7 n6 un ut uv av cm F J O D d0 c5;rcases step53 r (305) with d1|d1;rcases h.vCases with c6|⟨c6,j2,m7,j3,m8,m9⟩;exact jnp17 Ut 10 n9 n3 o0 n4 o1 n5 n7 n6 un ut her F J O D c5 c6;exact jLb fun A=>FQ.f6 Uo 11 hg F D c5 d1 j2 j3;rcases splitMultiple53 h.hd (by decide) (19) with c6|c6;exact jnp17 Ut 11 n3 n8 n4 n5 n7 n6 un ut uv av cm F J O D d1 c6;rcases step53 r (321) with d2|d2;rcases h.vCases with c7|⟨c7,j4,n0,j5,n1,n2⟩;exact jnp17 Ut 12 n9 n3 o0 n4 o1 n5 n7 n6 un ut her F J O D c6 c7;exact jLb fun A=>FQ.f6 Uo 12 hg F D c6 d2 j4 j5;rcases splitMultiple53 h.hd (by decide) (20) with c7|c7;exact jnp17 Ut 13 n3 n8 n4 n5 n7 n6 un ut uv av cm F J O D d2 c7;rcases step53 r (337) with d3|d3;exact jnp17 Ut 14 n9 n3 n4 n5 n7 n6 un ut av hg her F J O D c7 d3;rcases splitMultiple53 h.hd (by decide) (21) with d4|d4;exact jnp17 Ut 15 n3 n8 n4 n5 n7 n6 un ut uv av cm F J O D d3 d4;rcases step53 r (353) with d5|d5;exact jnp17 Ut 16 n9 n3 n4 n5 n7 n6 un ut av hg her F J O D d4 d5;rcases splitMultiple53 h.hd (by decide) (22) with d6|d6;exact jnp17 Ut 17 n3 n8 n4 n5 n7 n6 un ut uv av cm F J O D d5 d6;rcases step53 r (369) with d7|d7;exact jnp17 Ut 18 n9 n3 n4 n5 n7 n6 un ut av hg her F J O D d6 d7;rcases splitMultiple53 h.hd (by decide) (23) with g1|g1;exact jnp17 Ut 19 n3 n8 n4 n5 n7 n6 un ut uv av cm F J O D d7 g1;rcases step53 r (385) with g2|g2;exact jnp17 Ut 20 n9 n3 n4 n5 n7 n6 un ut av hg her F J O D g1 g2;rcases splitMultiple53 h.hd (by decide) (24) with g3|g3;exact jnp17 Ut 21 n3 n8 n4 n5 n7 n6 un ut uv av cm F J O D g2 g3;exact jnp17 Ut 22 n9 n3 n8 n4 n5 n7 n6 un ut uv av hg F J O D g3
  ·exact jnp16 Ur 12 h.q.hL n3 n8 n4 n5 n6 un ut uv cm hmin ef gr hw F J
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hg ie hk hs hv hL hX cost
  have hmin:128≤H:=by unfold Level53 at lev;split at lev<;>omega
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have n3:=h.q.hi
  have n6:=h.q.he.2
  have n8:=h.q.hc
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have rv:2*v≤r:=h.twoV73 hv
  obtain ⟨M,nu,lmu,xmu,nuq,rest,eqn⟩:=cost
  rcases h.step hg with Q|Q
  ·specialize eqn Q
   simp only[Mode53.spec,gSpec45,pSpec45] at eqn
   rcases eqn with ⟨K,W⟩|⟨K,W,o,a5⟩|⟨K,W,o,a5⟩|⟨K,W,o⟩
   ·rcases nu with D|D;exact jnp18 Uz 0 n8 n6 n3 h.bi h.so h.cz un ut uv av hmin hg hs hL hX K W D;exact jnp17 Ut 23 n8 n6 n3 h.bi h.so h.cz un ut uv hmin hg hk hL xmu K W D
   ·rcases nu with D|D;exact jnp18 Uz 1 n8 n6 n3 h.bi h.so h.cz un ut uv av hmin hg hs xmu K W a5 D;exact jnp17 Ut 24 n8 n6 n3 h.bi h.so h.cz un ut uv hmin hg hk K W o a5 D
   ·rcases nu with D|D;exact jnp18 Uz 2 n8 n6 n3 h.bi h.so h.cz un ut uv av hmin hg hs lmu xmu K a5 D;exact jnp17 Ut 25 n8 n6 n3 h.bi h.so h.cz un ut uv hmin hg hk lmu xmu K a5 D
   ·rcases h.vCases with D|⟨D,S,V,a2,e4,h3⟩
    ·exact jnp16 Ur 13 n8 n3 h.q.hr h.q.hs h.bi h.cz un ut ue hmin hs Q K W o D
    ·have vr:=hv D
     rcases splitGap53 h.q.hp (by decide) (0) with I|I;exact jLb fun A=>FQ.f2 UF 0 n6 vr I;exact jnp16 Ur 14 n8 n3 h.bi h.so h.cz h.pay.pole.1 hmin ie hk Q K W o D h3 I
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   rcases nu with D|D;exact jnp18 Uz 3 n6 n3 h.bi h.so h.cz un ut uv av cm hmin hs hX lmu xmu Q y D;exact jnp17 Ut 26 n6 n3 h.bi h.so h.cz un ut uv cm hmin hs rv lmu xmu Q y D
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hb0 high cost
  have hmin:128≤H:=by unfold Level53 at lev;split at lev<;>omega
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have n3:=h.cz
  have n4:=h.q.hi
  have n5:=h.bi
  have n6:=h.q.he.2
  have n7:=h.q.hc
  have n8:=h.so
  have n9:=h.q.hX
  have o0:=h.q.hL
  have o1:=h.pay.pole.1
  have o2:=h.q.hv.2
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
  rcases h.bucket hg with Q|⟨Q,c2⟩|⟨Q,c2⟩|⟨Q,c2⟩
  ·specialize one Q
   simp only[Main,Mode53.spec,gSpec45,pSpec45] at one
   rcases one with ⟨K,W,o,a5⟩|⟨K,W,o⟩|⟨K,W,o⟩|⟨K,W⟩|⟨K,W,o,a5⟩|⟨K,W,o⟩|⟨K,W,o,_⟩|⟨K,W⟩
   ·exact jLb fun A=>FQ.f9 UD 0 h.q.hv.1 o2 h.q.ha h.b0 n8 hmin hg hw high.eq K
   ·exact jLb fun A=>FQ.f9 UD 1 h.q.hv.1 o2 h.q.ha h.b0 n8 hmin hg hw high.eq K
   ·exact jnp17 Ut 27 n7 n9 h.q.hv.1 o2 n8 n3 un ut hmin hg ie la hw high.eq K W o
   ·exact jnp17 Ut 28 n7 o0 n9 n6 n4 n5 n8 n3 un ut uv av hmin hg high.eq K W
   ·rcases splitMultiple53 hgap (by decide) (12) with D|D;exact jnp17 Ut 29 n7 n4 n5 n8 n3 un ut uv hmin hg ie high.eq K W o a5 D;rcases splitMultiple53 h.hd (by decide) (8) with I|I;exact jnp17 Ut 30 n7 n6 n4 n5 n3 un ut av la high.eq Q K W o a5 D I;rcases splitMultiple53 hgre (by decide) (-30) with U|U;rcases splitMultiple53 hrp (by decide) (-15) with l|l;rcases splitMultiple53 h.hd (by decide) (9) with j|j;exact jLb fun A=>FQ.f6 Uo 13 high.eq Q U l j;rcases splitMultiple53 hgre (by decide) (-33) with a1|a1;rcases splitMultiple53 hkpe (by decide) (25) with s|s;exact jnp17 Ut 31 n7 n4 n5 n8 n3 un ut ie high.eq Q K W o a5 j a1 s;rcases splitMultiple53 h.hd (by decide) (10) with a3|a3;exact jnp17 Up 0 n7 n6 n4 n5 n8 n3 un ut uv high.eq Q K W o a5 s a3;rcases splitMultiple53 hgap (by decide) (17) with a4|a4;exact jnp17 Up 1 n7 n4 n5 n8 n3 un ut uv hg ie high.eq K W o a5 a3 a4;rcases splitMultiple53 hkpe (by decide) (28) with a7|a7;exact jnp17 Up 2 n7 n4 n5 n3 un ut av hg ie la high.eq K W o a5 a4 a7;rcases splitMultiple53 h.hd (by decide) (11) with a6|a6;exact jLb fun A=>FQ.f6 Uo 14 n6 K a4 a7 a6;exact jnp17 Up 3 n7 n4 n5 n8 n3 un ut uv hg ie la high.eq K W o a5 a6;exact jnp17 Up 4 n7 n6 n4 n5 n3 un ut av hg la high.eq K W o a5 j a1;exact jnp16 Ur 15 n7 n4 n5 n8 n3 un ut uv hg ie K W o a5 I l;exact jnp17 Up 5 n7 n6 n4 n5 n3 un ut av hg la high.eq K W o a5 I U
   ·exact jnp17 Up 6 n7 o0 n6 n4 n5 n8 n3 un ut uv av hmin hg high.eq K W o
   ·exact jnp16 Ur 16 n7 n9 n6 n4 n5 n3 un ut uv hmin high.w2 high.w5 Q K W o
   ·rcases se Q K with ⟨eq7,y7⟩|ge8
    ·try simp only at y7
     rcases h.mains60 high with ⟨D,S⟩|⟨D,S,V,a2⟩|⟨D,S,V,a2⟩|⟨D,S,V,a2,e4⟩|⟨D,S,V,a2,e4⟩;exact jnp16 Ur 17 n7 o0 n9 n6 n4 o2 n5 n3 uv hmin high.w2 high.w5 Q K W D;rcases h.vCases with I|⟨I,B,b5,b1,e3,a0⟩;exact jnp17 Up 7 n7 o0 n9 n4 h.q.ha n5 n3 o1 ut hmin lm high.eq high.w2 Q K W I;exact jnp17 Up 8 n7 o0 n9 n6 n4 n5 n3 o1 hmin high.eq high.w2 Q K W I B a0;rcases h.vCases with I|⟨I,B,b5,b1,e3,a0⟩;exact jnp17 Up 9 n7 o0 n9 n4 h.q.ha n5 n3 o1 ut hmin lm high.eq Q K W S I;exact jLb fun A=>FQ.f6 Uo 15 n6 n4 high.w2 V I B;rcases h.vCases with I|⟨I,B,b5,b1,e3,a0⟩;exact jnp17 Up 10 n7 o0 n9 h.q.he.1 n4 n5 n3 o1 ut hmin lm high.eq Q K W S I;exact jLb fun A=>FQ.f6 Uo 16 ie high.w2 S I B;rcases h.vCases with I|⟨I,B,b5,b1,e3,a0⟩;exact jnp17 Up 10 n7 o0 n9 h.q.he.1 n4 n5 n3 o1 ut hmin lm high.eq Q K W S I;exact jLb fun A=>FQ.f6 Uo 16 ie high.w2 S I B
    ·exact jnp16 Ur 18 n7 o0 n9 n6 n4 n5 n3 un ut uv hmin high.w2 high.w5 Q W ge8
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   rcases hb2 Q with D|⟨D,S⟩|D;exact jnp17 Up 11 o0 n9 n6 n4 n5 n8 n3 un ut uv av hmin high.eq Q c2 y D;exact jnp17 Up 12 n9 n6 n4 n5 n8 n3 un ut uv av hmin high.eq Q c2 y D S;exact jnp16 Ur 19 o0 n9 n6 n4 n5 n3 un ut uv hmin high.w2 high.w5 Q c2 y D
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   rcases hb3 Q with D|⟨D,S,V⟩|D;exact jnp17 Up 13 o0 n9 n6 n4 n5 n8 n3 un ut uv av cm hmin high.eq Q y D;rcases h.vCases with I|⟨I,B,b5,b1,e3,a0⟩;exact jnp17 Up 14 n4 n5 n8 n3 un ut cm hmin lm la high.eq high.w2 Q y S V I;rcases splitMultiple53 hgap (by decide) (63) with U|U;exact jnp17 Up 15 n4 n5 n3 o1 cm hmin ie high.eq Q y D S V I B a0 U;rcases splitMultiple53 h.hd (by decide) (8) with l|l;exact jLb fun A=>FQ.f8 UC 0 n6 o2 high.eq high.w2 Q I B U l;rcases splitMultiple53 hgap (by decide) (71) with j|j;exact jnp17 Up 16 n4 n5 n3 o1 cm ie high.eq Q y D S V I B a0 l j;rcases splitMultiple53 h.hd (by decide) (9) with a1|a1;exact jLb fun A=>FQ.f8 UC 1 n6 o2 high.eq high.w2 Q I B j a1;rcases splitMultiple53 hgap (by decide) (79) with s|s;exact jnp17 Up 17 n4 n5 n3 o1 cm ie high.eq Q y D S V I B a0 a1 s;rcases splitMultiple53 h.hd (by decide) (10) with a3|a3;exact jLb fun A=>FQ.f8 UC 2 n6 o2 high.eq high.w2 Q I B s a3;rcases splitMultiple53 hgap (by decide) (87) with a4|a4;exact jnp17 Up 18 n4 n5 n3 o1 cm ie high.eq Q y D S V I B a0 a3 a4;rcases splitMultiple53 h.hd (by decide) (11) with a7|a7;exact jLb fun A=>FQ.f8 UC 3 n6 o2 high.eq high.w2 Q I B a4 a7;rcases splitMultiple53 hgap (by decide) (95) with a6|a6;exact jnp17 Up 19 n4 n5 n3 o1 cm ie high.eq Q y D S V I B a0 a7 a6;rcases splitMultiple53 h.hd (by decide) (12) with a9|a9;exact jLb fun A=>FQ.f8 UC 4 n6 o2 high.eq high.w2 Q I B a6 a9;exact jnp17 Up 20 n6 n4 n5 n3 o1 cm high.eq high.w2 Q y D S V I B a0 a9;exact jnp16 Ur 20 o0 n9 n6 n4 n5 n3 un ut uv cm hmin high.w2 high.w5 Q y D
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   exact jnp17 Up 21 o0 n9 n6 n4 n5 n8 n3 un ut uv av cm hmin high.eq high.w2 c2 y
theorem stP128range0x64 {P:ℤ} (hp0:128≤P):Rules53 .p P ⟨33638215,1819232,-29684566,7372929,7469954,-3691073,-4841122,0,652177,50,0,5000000000,-3535871,876866,131375,250773,376351⟩:=by
 constructor
 ·intro k r e w a H c b v i p T u z L xT yT h lev hb0 hz cost
  have hmin:128≤H:=by unfold Level53 at lev;split at lev<;>omega
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have n3:=h.q.hc
  have n4:=h.bi
  have n5:=h.q.hv.2
  have n6:=h.cz
  have n8:=h.q.he.1
  have n9:=h.pay.pole.1
  have o0:=h.q.hL
  have o2:=h.q.hv.1
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have h4:4∣k-r+w:=by have :=dvd_trans h.hd hb0;omega
  have hwke:2∣k+w-e:=by have:=h.q.hp;omega
  obtain ⟨ez,ezr,erz,kz,kwz,az,ar⟩:=h.noG hz
  simp only[Mode53.zero,Zero,Mode53.spec] at cost
  rcases cost with ⟨F,J,O,c4⟩|⟨F,J,O,c4,h2⟩|⟨F,J⟩|⟨F,J,O⟩|⟨F,J⟩|⟨F,J,O⟩|⟨F,J,O⟩|⟨F,J⟩
  ·rcases h.zeros60 with ⟨D,S⟩|⟨D,S⟩|⟨D,S,V,a2⟩|⟨D,S,V,a2⟩|⟨D,S,V,a2⟩|⟨D,S,V,a2⟩|⟨D,S,V,a2⟩
   ·exact jnp14 UE 1 n3 n5 h.q.hr n4 h.so n6 re un ezr F J O c4 D
   ·rcases step53 k (-1) with I|I
    ·exact jnp14 UE 2 n3 n8 o2 n5 h.so n6 n9 un ezr F J O c4 I
    ·rcases h.vCases with U|⟨U,a8,e1,c8,e2,c9⟩
     ·exact jnp14 UE 3 n3 h.q.hr n4 n6 n9 re ut erz F J O c4 I U
     ·obtain ⟨ve,vr,vw,_⟩:=hz.hv U
      exact jnp15 Uv 7 n3 h.q.hi n4 n6 n9 F J O c4 S U a8 c9 ve vr
   ·exact jnp15 Uv 8 n3 n8 n5 n4 h.so n6 n9 ut erz F J O c4 S V
   ·exact jnp15 Uv 8 n3 n8 n5 n4 h.so n6 n9 ut erz F J O c4 S V
   ·exact jnp15 Uv 8 n3 n8 n5 n4 h.so n6 n9 ut erz F J O c4 S V
   ·exact jnp15 Uv 8 n3 n8 n5 n4 h.so n6 n9 ut erz F J O c4 S V
   ·exact jnp15 Uv 8 n3 n8 n5 n4 h.so n6 n9 ut erz F J O c4 S V
  ·exact jnp15 Uv 9 n3 n8 o2 n5 n4 h.so un ut hmin ezr F J O c4 h2
  ·exact jnp15 Uv 10 n3 o0 h.q.hX n8 o2 n5 h.q.hr n4 n6 un ut hmin erz F J
  ·exact jnp15 Uv 11 n3 o0 h.q.hX n8 o2 n5 n4 un ut hmin ezr erz F J O
  ·exact jnp15 Uv 12 n3 o0 h.q.hX n8 n5 n4 n6 un ut hmin ezr erz hz.hw F J
  ·exact jnp15 Uv 13 n3 o0 n5 n4 h.so n6 un ut hmin ez kz kwz F J O
  ·exact jnp15 Uv 14 n3 o0 h.q.hX n5 n4 h.so un ut hmin ez kz kwz F J O
  ·rcases splitGap53 h.q.hp (by decide) (31) with D|D;exact jLb fun A=>FQ.f7 UG 0 o2 hmin ez kwz F D;rcases splitMultiple53 h.hd (by decide) (8) with I|I;exact jnp15 Uv 15 n3 o0 h.q.hX n8 n5 n4 h.so n6 un ut kz F J D I;exact jnp15 Uv 16 n3 o0 h.q.hX n5 h.q.hK n4 n6 un ut ez kz kwz F J I
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hb0 hg ie hw hf hp cost
  have hmin:128≤H:=by unfold Level53 at lev;split at lev<;>omega
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have n3:=h.q.hX
  have n4:=h.bi
  have n5:=h.cz
  have n6:=h.q.he.2
  have n7:=h.q.hv.2
  have n8:=h.so
  have n9:=h.pay.pole.1
  have o0:=h.q.hc
  have o2:=h.q.hv.1
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have h4:4∣k-r+w:=by have :=dvd_trans h.hd hb0;omega
  have hwke:2∣k+w-e:=by have:=h.q.hp;omega
  obtain ⟨ef,gr,her,lf⟩:=h.outside hg hw hf
  simp only[Mode53.far,Mode53.spec] at cost
  rcases costs53 cost hp with ⟨F,J⟩|⟨F,J,O⟩|⟨F,J,O⟩|⟨F,J⟩
  ·rcases hf with D|D;exact jnp16 Ur 21 o0 h.q.hL n3 n6 n7 h.q.hK n4 n8 n5 un ut uv hmin hg J D;exact jnp17 Up 22 o0 h.q.hL n3 n6 o2 n7 h.q.ha n4 n8 n5 un ut hmin hg F J D
  ·rcases hf with D|D;exact jnp16 Ur 22 o0 h.q.hL n3 n6 n7 n4 n8 n5 un ut uv hmin hg J O D;exact jnp17 Up 23 o0 h.q.hL n3 n6 o2 n7 h.q.ha n4 n8 n5 un ut hmin hg J O D
  ·rcases hf with D|D
   ·exact jnp16 Ur 23 o0 n3 n6 n7 n4 n8 n5 un ut uv hmin hg F J O D
   ·rcases h.vCases with I|⟨I,B,b5,b1,e3,a0⟩
    ·rcases h.bucket hg with U|⟨U,a8⟩|⟨U,a8⟩|⟨U,a8⟩;exact jnp16 Ur 24 o0 n3 n4 n5 un ut hmin ie ef her hw F J O I U;exact jnp17 Up 24 n3 n6 o2 n7 h.q.ha n4 n8 n5 un ut hmin F J O D U a8;exact jnp17 Up 25 n3 n6 o2 n7 h.q.ha n4 n8 n5 un ut cm hmin F J O D U;exact jnp17 Up 26 n3 n6 o2 n7 h.q.ha n4 n8 n5 un ut hmin F J O D U a8
    ·rcases step53 r (129) with U|U
     ·exact jLb fun A=>FQ.f6 Uo 17 hmin hg F D B b1 U
     ·rcases splitMultiple53 h.hd (by decide) (8) with l|l
      ·rcases h.bucket hg with j|⟨j,d9⟩|⟨j,d9⟩|⟨j,d9⟩;rcases splitMultiple53 hwke (by decide) (96) with a1|a1;exact jLb fun A=>FQ.f5 UA 0 n6 hmin F U a1;exact jnp16 Ur 25 o0 n3 n7 n4 n8 n5 n9 ie F J O I a0 l j a1;exact jnp17 Up 27 n3 n6 n7 n4 n8 n5 n9 hmin F J O D I B a0 j d9;exact jnp17 Up 28 n3 n6 n7 n4 n8 n5 n9 hmin F J O D I B a0 j d9;exact jnp17 Up 29 n3 n6 n7 n4 n8 n5 n9 hmin F J O D I B a0 j d9
      ·rcases step53 r (145) with j|j
       ·exact jLb fun A=>FQ.f6 Uo 18 hg F D B b1 l j
       ·rcases splitMultiple53 h.hd (by decide) (9) with a1|a1
        ·rcases h.bucket hg with s|⟨s,e6⟩|⟨s,e6⟩|⟨s,e6⟩;rcases splitMultiple53 hwke (by decide) (108) with a3|a3;exact jLb fun A=>FQ.f5 UA 1 n6 F l j a3;exact jnp16 Ur 26 o0 n3 n7 n4 n8 n5 n9 ie F J O I a0 a1 s a3;exact jnp17 Up 30 n3 n6 n7 n4 n8 n5 n9 F J O D I B a0 l s e6;exact jnp17 Up 31 n3 n6 n7 n4 n8 n5 n9 F J O D I B a0 l s e6;exact jnp17 Uu 0 n3 n6 n7 n4 n8 n5 n9 F J O D I B a0 l s e6
        ·rcases step53 r (161) with s|s
         ·exact jLb fun A=>FQ.f6 Uo 19 hg F D B b1 a1 s
         ·rcases splitMultiple53 h.hd (by decide) (10) with a3|a3
          ·rcases h.bucket hg with a4|⟨a4,e7⟩|⟨a4,e7⟩|⟨a4,e7⟩;rcases splitMultiple53 hwke (by decide) (120) with a7|a7;exact jLb fun A=>FQ.f5 UA 2 n6 F a1 s a7;exact jnp16 Ur 27 o0 n3 n7 n4 n8 n5 n9 ie F J O I a0 a3 a4 a7;exact jnp17 Uu 1 n3 n6 n7 n4 n8 n5 n9 F J O D I B a0 a1 a4 e7;exact jnp17 Uu 2 n3 n6 n7 n4 n8 n5 n9 F J O D I B a0 a1 a4 e7;exact jnp17 Uu 3 n3 n6 n7 n4 n8 n5 n9 F J O D I B a0 a1 a4 e7
          ·rcases step53 r (177) with a4|a4
           ·exact jLb fun A=>FQ.f6 Uo 20 hg F D B b1 a3 a4
           ·rcases splitMultiple53 h.hd (by decide) (11) with a7|a7
            ·rcases h.bucket hg with a6|⟨a6,e8⟩|⟨a6,e8⟩|⟨a6,e8⟩;rcases splitMultiple53 hwke (by decide) (132) with a9|a9;exact jLb fun A=>FQ.f5 UA 3 n6 F a3 a4 a9;exact jnp16 Ur 28 o0 n3 n7 n4 n8 n5 n9 ie F J O I a0 a7 a6 a9;exact jnp17 Uu 4 n3 n6 n7 n4 n8 n5 n9 F J O D I B a0 a3 a6 e8;exact jnp17 Uu 5 n3 n6 n7 n4 n8 n5 n9 F J O D I B a0 a3 a6 e8;exact jnp17 Uu 6 n3 n6 n7 n4 n8 n5 n9 F J O D I B a0 a3 a6 e8
            ·rcases step53 r (193) with a6|a6
             ·exact jLb fun A=>FQ.f6 Uo 21 hg F D B b1 a7 a6
             ·rcases splitMultiple53 h.hd (by decide) (12) with a9|a9
              ·rcases h.bucket hg with b2|⟨b2,e9⟩|⟨b2,e9⟩|⟨b2,e9⟩;exact jnp16 Ur 29 o0 n3 n6 n7 n4 n8 n5 n9 F J O I a0 a6 a9 b2;exact jnp17 Uu 7 n3 n6 n7 n4 n8 n5 n9 F J O D I B a0 a7 b2 e9;exact jnp17 Uu 8 n3 n6 n7 n4 n8 n5 n9 F J O D I B a0 a7 b2 e9;exact jnp17 Uu 9 n3 n6 n7 n4 n8 n5 n9 F J O D I B a0 a7 b2 e9
              ·rcases step53 r (209) with b2|b2;exact jLb fun A=>FQ.f6 Uo 22 hg F D B b1 a9 b2;rcases splitMultiple53 h.hd (by decide) (13) with b9|b9;rcases h.bucket hg with b3|⟨b3,f0⟩|⟨b3,f0⟩|⟨b3,f0⟩;exact jnp16 Ur 30 o0 n3 n6 n7 n4 n8 n5 n9 F J O I a0 b2 b9 b3;exact jnp17 Uu 10 n3 n6 n7 n4 n8 n5 n9 F J O D I B a0 a9 b3 f0;exact jnp17 Uu 11 n3 n6 n7 n4 n8 n5 n9 F J O D I B a0 a9 b3 f0;exact jnp17 Uu 12 n3 n6 n7 n4 n8 n5 n9 F J O D I B a0 a9 b3 f0;rcases step53 r (225) with b3|b3;exact jLb fun A=>FQ.f6 Uo 23 hg F D B b1 b9 b3;rcases splitMultiple53 h.hd (by decide) (14) with c0|c0;rcases h.bucket hg with b4|⟨b4,f1⟩|⟨b4,f1⟩|⟨b4,f1⟩;exact jnp16 Ur 31 o0 n3 n6 n7 n4 n8 n5 n9 F J O I a0 b3 c0 b4;exact jnp17 Uu 13 n3 n6 n7 n4 n8 n5 n9 F J O D I B a0 b9 b4 f1;exact jnp17 Uu 14 n3 n6 n7 n4 n8 n5 n9 F J O D I B a0 b9 b4 f1;exact jnp17 Uu 15 n3 n6 n7 n4 n8 n5 n9 F J O D I B a0 b9 b4 f1;rcases step53 r (241) with b4|b4;exact jLb fun A=>FQ.f6 Uo 24 hg F D B b1 c0 b4;rcases splitMultiple53 h.hd (by decide) (15) with c1|c1;rcases h.bucket hg with b6|⟨b6,f3⟩|⟨b6,f3⟩|⟨b6,f3⟩;exact jnp16 Ux 0 o0 n3 n6 n7 n4 n8 n5 n9 F J O I a0 b4 c1 b6;exact jnp17 Uu 16 n3 n6 n7 n4 n8 n5 n9 F J O D I B a0 c0 b6 f3;exact jnp17 Uu 17 n3 n6 n7 n4 n8 n5 n9 F J O D I B a0 c0 b6 f3;exact jnp17 Uu 18 n3 n6 n7 n4 n8 n5 n9 F J O D I B a0 c0 b6 f3;rcases step53 r (257) with b6|b6;exact jLb fun A=>FQ.f6 Uo 25 hg F D B b1 c1 b6;rcases splitMultiple53 h.hd (by decide) (16) with c3|c3;rcases h.bucket hg with b7|⟨b7,g0⟩|⟨b7,g0⟩|⟨b7,g0⟩;exact jnp16 Ux 1 o0 n3 n6 n7 n4 n8 n5 n9 F J O I a0 b6 c3 b7;exact jnp17 Uu 19 n3 n6 n7 n4 n8 n5 n9 F J O D I B a0 c1 b7 g0;exact jnp17 Uu 20 n3 n6 n7 n4 n8 n5 n9 F J O D I B a0 c1 b7 g0;exact jnp17 Uu 21 n3 n6 n7 n4 n8 n5 n9 F J O D I B a0 c1 b7 g0;rcases step53 r (273) with b7|b7;exact jLb fun A=>FQ.f6 Uo 26 hg F D B b1 c3 b7;rcases splitMultiple53 h.hd (by decide) (17) with d0|d0;exact jnp17 Uu 22 n3 n6 n7 n4 n8 n5 n9 cm F J O D I B a0 b7 d0;rcases step53 r (289) with c5|c5;exact jLb fun A=>FQ.f6 Uo 27 hg F D B b1 d0 c5;rcases splitMultiple53 h.hd (by decide) (18) with d1|d1;exact jnp17 Uu 23 n3 n6 n7 n4 n8 n5 n9 cm F J O D I B a0 c5 d1;rcases step53 r (305) with c6|c6;exact jLb fun A=>FQ.f6 Uo 28 hg F D B b1 d1 c6;rcases splitMultiple53 h.hd (by decide) (19) with d2|d2;exact jnp17 Uu 24 n3 n6 n7 n4 n8 n5 n9 cm F J O D I B a0 c6 d2;rcases step53 r (321) with c7|c7;exact jLb fun A=>FQ.f6 Uo 29 hg F D B b1 d2 c7;rcases splitMultiple53 h.hd (by decide) (20) with d3|d3;exact jnp17 Uu 25 n3 n6 n7 n4 n8 n5 n9 cm F J O D I B a0 c7 d3;rcases step53 r (337) with d4|d4;exact jLb fun A=>FQ.f6 Uo 30 hg F D B b1 d3 d4;rcases splitMultiple53 h.hd (by decide) (21) with d5|d5;exact jnp17 Uu 26 n3 n6 n7 n4 n8 n5 n9 cm F J O D I B a0 d4 d5;rcases step53 r (353) with d6|d6;exact jLb fun A=>FQ.f6 Uo 31 hg F D B b1 d5 d6;rcases splitMultiple53 h.hd (by decide) (22) with d7|d7;exact jnp17 Uu 27 n3 n6 n7 n4 n8 n5 n9 cm F J O D I B a0 d6 d7;rcases step53 r (369) with g1|g1;exact jLb fun A=>FQ.f6 Uw 0 hg F D B b1 d7 g1;rcases splitMultiple53 h.hd (by decide) (23) with g2|g2;exact jnp17 Uu 28 n3 n6 n7 n4 n8 n5 n9 cm F J O D I B a0 g1 g2;rcases step53 r (385) with g3|g3;exact jLb fun A=>FQ.f6 Uw 1 hg F D B b1 g2 g3;rcases splitMultiple53 h.hd (by decide) (24) with h5|h5;exact jnp17 Uu 29 n3 n6 n7 n4 n8 n5 n9 cm F J O D I B a0 g3 h5;exact jnp17 Uu 30 o0 n3 n6 n7 n4 n8 n5 n9 hg F J O D I B a0 h5
  ·exact jnp16 Ux 2 h.q.hL n3 n6 h.q.hi n4 n5 un ut uv cm hmin ef gr hw F J
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hg ie hk hs hv hL hX cost
  have hmin:128≤H:=by unfold Level53 at lev;split at lev<;>omega
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have n3:=h.cz
  have n4:=h.bi
  have n5:=h.q.hc
  have n7:=h.q.he.2
  have n8:=h.q.hv.2
  have n9:=h.q.hv.1
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have rv:2*v≤r:=h.twoV73 hv
  obtain ⟨M,nu,lmu,xmu,nuq,rest,eqn⟩:=cost
  rcases h.step hg with Q|Q
  ·specialize eqn Q
   simp only[Mode53.spec,gSpec45,pSpec45] at eqn
   rcases eqn with ⟨K,W⟩|⟨K,W,o,a5⟩|⟨K,W,o,a5⟩|⟨K,W,o⟩
   ·rcases nu with D|D;exact jnp18 Uz 4 n5 n7 n9 n8 h.q.ha n4 h.so n3 un ut hmin hg hk hL hX K W D;exact jnp17 Uu 31 n5 n7 n8 n4 h.so n3 un ut hmin hg hk hs hL xmu K W D
   ·rcases nu with D|D;exact jnp18 Uz 5 n5 n7 n9 n8 h.q.ha n4 h.so n3 un ut hmin hg hk xmu K W a5 D;exact jnp17 Uq 0 n5 n7 n8 n4 h.so n3 un ut hmin hg hk hs K W o a5 D
   ·rcases nu with D|D;exact jnp18 Uz 6 n5 n7 n9 n8 h.q.ha n4 h.so n3 un ut hmin hg hk lmu xmu K a5 D;exact jnp17 Uq 1 n5 n7 n8 n4 h.so n3 un ut hmin hg hk hs lmu xmu K a5 D
   ·rcases h.vCases with D|⟨D,S,V,a2,e4,h3⟩
    ·rcases step53 w (1) with I|I;rcases step53 e (0) with U|U;exact jnp16 Ux 3 n5 h.q.hr n4 n3 un ut uk hmin ie hs Q K W o D U;rcases step53 b (0) with l|l;exact jnp16 Ux 4 n5 h.q.hi h.so n3 re un ut hmin hs Q K W o D U l;exact jnp16 Ux 5 n5 n4 n3 re un ut hmin hk Q K W o D I U l;exact jnp16 Ux 6 n5 n7 n9 n8 n4 h.so n3 un ut hmin hk Q K W o I
    ·have vr:=hv D
     rcases splitGap53 h.q.hp (by decide) (0) with I|I;exact jLb fun A=>FQ.f2 UF 0 n7 vr I;exact jnp16 Ux 7 n5 n8 n4 h.so n3 h.pay.pole.1 hmin ie hk Q K W o D h3 I
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   rcases nu with D|D;exact jnp18 Uz 7 n7 n9 n8 h.q.ha n4 h.so n3 un ut cm hmin hk hX lmu xmu Q y D;exact jnp17 Uq 2 n7 n8 n4 h.so n3 re un ut cm hmin hk rv lmu xmu Q y D
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hb0 high cost
  have hmin:128≤H:=by unfold Level53 at lev;split at lev<;>omega
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have n3:=h.cz
  have n4:=h.bi
  have n5:=h.q.he.2
  have n6:=h.so
  have n7:=h.q.hv.2
  have n8:=h.pay.pole.1
  have n9:=h.q.hc
  have o0:=h.q.hv.1
  have o1:=h.q.hX
  have o2:=h.q.hL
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
  rcases h.bucket hg with Q|⟨Q,c2⟩|⟨Q,c2⟩|⟨Q,c2⟩
  ·specialize one Q
   simp only[Main,Mode53.spec,gSpec45,pSpec45] at one
   rcases one with ⟨K,W,o,a5⟩|⟨K,W,o⟩|⟨K,W,o⟩|⟨K,W⟩|⟨K,W,o,a5⟩|⟨K,W,o⟩|⟨K,W,o,_⟩|⟨K,W⟩
   ·exact jLb fun A=>FQ.f9 UD 0 o0 n7 h.q.ha h.b0 n6 hmin hg hw high.eq K
   ·exact jLb fun A=>FQ.f9 UD 1 o0 n7 h.q.ha h.b0 n6 hmin hg hw high.eq K
   ·exact jnp17 Uq 3 n9 o1 o0 n7 n6 n3 un ut hmin hg ie la hw high.eq K W o
   ·exact jnp17 Uq 4 n9 o2 o1 o0 n7 n4 n6 n3 un ut hmin hg ie la high.eq K W
   ·rcases splitMultiple53 hgre (by decide) (-25) with D|D;rcases splitMultiple53 hgap (by decide) (13) with I|I;rcases h.vCases with U|⟨U,a8,e1,c8,e2,c9⟩;exact jnp17 Uq 5 n9 n7 n4 n6 n3 un ut hmin hg ie high.eq K W o a5 I U;rcases splitMultiple53 hgap (by decide) (12) with l|l;exact jnp17 Uq 6 n9 h.q.hi n4 n3 n8 hmin ie high.eq Q K W o a5 U a8 c9 l;rcases splitMultiple53 h.hd (by decide) (8) with j|j;exact jLb fun A=>FQ.f7 UG 1 n5 hg high.eq K a8 c8 l j;exact jnp17 Uq 7 n9 h.q.hi n4 n3 n8 ie high.eq Q K W o a5 I U a8 c9 j;rcases splitMultiple53 h.hd (by decide) (8) with U|U;exact jLb fun A=>FQ.f6 Uw 2 high.eq Q D I U;rcases splitMultiple53 hgre (by decide) (-28) with l|l;rcases splitMultiple53 hkpe (by decide) (22) with j|j;exact jnp17 Uq 8 n9 n4 n6 n3 un ut hg ie la high.eq K W o a5 U l j;rcases splitMultiple53 h.hd (by decide) (9) with a1|a1;exact jnp17 Uq 9 n9 n5 n7 n4 n6 n3 un ut uv high.eq Q K W o a5 j a1;rcases splitMultiple53 hgap (by decide) (16) with s|s;exact jnp17 Uq 10 n9 n7 n4 n6 n3 un ut hg ie la high.eq K W o a5 a1 s;rcases splitMultiple53 hkpe (by decide) (25) with a3|a3;exact jnp17 Uq 11 n9 o0 n7 n4 n3 un ut hg ie la high.eq K W o a5 s a3;rcases splitMultiple53 h.hd (by decide) (10) with a4|a4;exact jLb fun A=>FQ.f6 Uw 3 n5 K s a3 a4;exact jnp17 Uq 12 n9 o0 n7 n4 n6 n3 un ut hg ie la high.eq K W o a5 a4;exact jnp17 Uq 13 n9 n5 o0 n7 n4 n3 un ut hg la high.eq K W o a5 U l;rcases splitMultiple53 hrp (by decide) (-14) with I|I;exact jnp17 Uq 14 n9 n5 o0 n7 h.q.ha n3 un ut hg la high.eq K W o a5 D I;exact jLb fun A=>FQ.f6 Uw 4 hmin hg high.eq D I
   ·rcases splitMultiple53 hrp (by decide) (-20) with D|D;rcases splitMultiple53 h.hd (by decide) (8) with I|I;exact jnp18 Uz 8 n9 o2 n5 o0 n7 n3 un ut yn ya la high.eq Q K W o D I;exact jnp17 Uq 15 n9 o2 o0 n7 n4 n6 n3 un ut hg ie la high.eq K W o I;exact jnp16 Ux 8 n9 o2 n7 n4 n6 n3 un ut uv hmin hg ie K W o D
   ·exact jnp16 Ux 9 n9 o1 n5 n7 n4 n3 un ut uv hmin high.w2 high.w5 Q K W o
   ·rcases se Q K with ⟨eq7,y7⟩|ge8
    ·try simp only at y7
     rcases h.mains60 high with ⟨D,S⟩|⟨D,S,V,a2⟩|⟨D,S,V,a2⟩|⟨D,S,V,a2,e4⟩|⟨D,S,V,a2,e4⟩;exact jnp17 Uq 16 n9 o2 o1 n5 n7 n4 n3 uv hmin lm high.eq high.w2 high.w5 Q K W D;exact jnp17 Uq 17 n9 o2 o1 n5 n7 n4 n3 n8 ut hmin high.eq high.w2 Q K W S V;rcases h.vCases with I|⟨I,B,b5,b1,e3,a0⟩;exact jnp18 Uz 9 n9 o2 o1 n5 n4 n3 n8 ut yn ya hmin lm high.eq Q K W S I;exact jLb fun A=>FQ.f6 Uo 15 n5 h.q.hi high.w2 V I B;exact jnp17 Uq 18 n9 o2 o1 n7 n4 n3 n8 ut hmin ie lm high.eq Q K W S V;exact jnp17 Uq 18 n9 o2 o1 n7 n4 n3 n8 ut hmin ie lm high.eq Q K W S V
    ·exact jnp16 Ux 10 n9 o2 o1 n5 n7 n4 n3 un ut uv hmin high.w2 high.w5 Q W ge8
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   rcases hb2 Q with D|⟨D,S⟩|D;exact jnp17 Uq 19 o2 o1 o0 n7 n4 n6 n3 un ut hmin ie la high.eq Q c2 y D;exact jnp17 Uq 20 o1 o0 n7 n4 n6 n3 un ut hmin ie la high.eq Q c2 y D S;exact jnp16 Ux 11 o2 o1 n5 n7 n4 n3 un ut uv hmin high.w2 high.w5 Q c2 y D
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   rcases hb3 Q with D|⟨D,S,V⟩|D
   ·exact jnp17 Uq 21 o2 o1 o0 n7 n4 n6 n3 un ut cm hmin ie la high.eq Q y D
   ·rcases h.mains60 high with ⟨I,B⟩|⟨I,B,b5,b1⟩|⟨I,B,b5,b1⟩|⟨I,B,b5,b1,e3⟩|⟨I,B,b5,b1,e3⟩;exact jnp17 Uq 22 n5 o0 n7 n4 n6 n3 av cm hmin la high.eq Q y D S V I;rcases h.vCases with U|⟨U,a8,e1,c8,e2,c9⟩;rcases splitMultiple53 hgap (by decide) (64) with l|l;exact jnp17 Uq 23 n4 n6 n3 n8 ut cm hmin high.eq Q y D S V B b5 U l;rcases splitMultiple53 htri (by decide) (-1) with j|j;exact jnp17 Uq 24 n5 o0 n7 h.q.ha n3 n8 ut cm la high.eq Q y D S V l j;rcases splitMultiple53 h.hd (by decide) (8) with a1|a1;exact jLb fun A=>FQ.f6 Uw 5 n5 high.eq Q l j a1;rcases splitMultiple53 hgap (by decide) (72) with s|s;exact jnp17 Uq 25 n4 n6 n3 n8 ut cm high.eq Q y D S V B b5 U a1 s;rcases splitMultiple53 h.hd (by decide) (9) with a3|a3;exact jLb fun A=>FQ.f6 Uw 6 n5 high.eq Q j s a3;rcases splitMultiple53 hgap (by decide) (80) with a4|a4;exact jnp17 Uq 26 n4 n6 n3 n8 ut cm high.eq Q y D S V B b5 U a3 a4;rcases splitMultiple53 h.hd (by decide) (10) with a7|a7;exact jLb fun A=>FQ.f6 Uw 7 n5 high.eq Q j a4 a7;rcases splitMultiple53 hgap (by decide) (88) with a6|a6;exact jnp17 Uq 27 n4 n6 n3 n8 ut cm high.eq Q y D S V B b5 U a7 a6;rcases splitMultiple53 h.hd (by decide) (11) with a9|a9;exact jLb fun A=>FQ.f6 Uw 8 n5 high.eq Q j a6 a9;rcases splitMultiple53 hgap (by decide) (96) with b2|b2;exact jnp17 Uq 28 n4 n6 n3 n8 ut cm high.eq Q y D S V B b5 U a9 b2;rcases splitMultiple53 h.hd (by decide) (12) with b9|b9;exact jLb fun A=>FQ.f6 Uw 9 n5 high.eq Q j b2 b9;rcases splitMultiple53 hgap (by decide) (104) with b3|b3;exact jnp17 Uq 29 n4 n6 n3 n8 ut cm high.eq Q y D S V B b5 U b9 b3;rcases splitMultiple53 h.hd (by decide) (13) with c0|c0;exact jLb fun A=>FQ.f6 Uw 10 n5 high.eq Q j b3 c0;rcases splitMultiple53 hgap (by decide) (112) with b4|b4;exact jnp17 Uq 30 n4 n6 n3 n8 ut cm high.eq Q y D S V B b5 U c0 b4;rcases splitMultiple53 h.hd (by decide) (14) with c1|c1;exact jLb fun A=>FQ.f6 Uw 11 n5 high.eq Q j b4 c1;rcases splitMultiple53 hgap (by decide) (120) with b6|b6;exact jnp17 Uq 31 n4 n6 n3 n8 ut cm high.eq Q y D S V B b5 U c1 b6;rcases splitMultiple53 h.hd (by decide) (15) with c3|c3;exact jLb fun A=>FQ.f6 Uw 12 n5 high.eq Q j b6 c3;rcases splitMultiple53 hgap (by decide) (128) with b7|b7;exact jnp17 Uy 0 n4 n6 n3 n8 ut cm high.eq Q y D S V B b5 U c3 b7;rcases splitMultiple53 h.hd (by decide) (16) with d0|d0;exact jLb fun A=>FQ.f6 Uw 13 n5 high.eq Q j b7 d0;rcases splitMultiple53 hrp (by decide) (-137) with c5|c5;rcases splitMultiple53 h.hd (by decide) (17) with d1|d1;exact jLb fun A=>FQ.f4 UB 0 n5 Q j c5 d1;rcases splitMultiple53 hrp (by decide) (-145) with c6|c6;rcases splitMultiple53 h.hd (by decide) (18) with d2|d2;exact jLb fun A=>FQ.f4 UB 1 n5 Q j c6 d2;rcases splitMultiple53 hrp (by decide) (-153) with c7|c7;rcases splitMultiple53 h.hd (by decide) (19) with d3|d3;exact jLb fun A=>FQ.f4 UB 2 n5 Q j c7 d3;rcases splitMultiple53 hrp (by decide) (-161) with d4|d4;rcases splitMultiple53 h.hd (by decide) (20) with d5|d5;exact jLb fun A=>FQ.f4 UB 3 n5 Q j d4 d5;rcases splitMultiple53 hrp (by decide) (-169) with d6|d6;rcases splitMultiple53 h.hd (by decide) (21) with d7|d7;exact jLb fun A=>FQ.f4 UB 4 n5 Q j d6 d7;exact jnp17 Uy 1 n5 n4 n3 n8 ut cm high.eq Q y D S V B b5 U j d7;exact jnp17 Uy 2 n4 n6 n3 n8 ut cm high.eq Q y D S V B b5 U d5 d6;exact jnp17 Uy 3 n4 n6 n3 n8 ut cm high.eq Q y D S V B b5 U d3 d4;exact jnp17 Uy 4 n4 n6 n3 n8 ut cm high.eq Q y D S V B b5 U d2 c7;exact jnp17 Uy 5 n4 n6 n3 n8 ut cm high.eq Q y D S V B b5 U d1 c6;exact jnp17 Uy 6 n4 n6 n3 n8 ut cm high.eq Q y D S V B b5 U d0 c5;exact jnp17 Uy 7 n5 n7 n4 n3 n8 cm hmin high.eq high.w2 Q y D S V U a8 c9;rcases h.vCases with U|⟨U,a8,e1,c8,e2,c9⟩;rcases step53 b (0) with l|l;exact jnp17 Uy 8 h.q.hi n3 n8 ut cm hmin lm la high.eq Q y D S V B U l;exact jLb fun A=>FQ.f4 UB 5 n5 n4 B U l;exact jLb fun A=>FQ.f6 Uo 15 n5 h.q.hi high.w2 b5 U a8;exact jnp17 Uy 9 o0 n7 n4 n6 n3 n8 ut cm hmin ie high.eq Q y D S V B;exact jnp17 Uy 9 o0 n7 n4 n6 n3 n8 ut cm hmin ie high.eq Q y D S V B
   ·exact jnp16 Ux 12 o2 o1 n5 n7 n4 n3 un ut uv cm hmin high.w2 high.w5 Q y D
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   exact jnp17 Uy 10 o2 o1 n5 n7 n4 n6 n3 un ut cm hmin lm la high.eq high.w2 c2 y
end ProximityPrize.SubmissionBinaryLower.B6430Wall1R.Point39
end ProofsStationaryP128Bound64
