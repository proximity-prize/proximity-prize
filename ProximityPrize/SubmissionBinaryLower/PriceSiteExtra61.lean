import ProximityPrize.SubmissionBinaryLower.AffineZero68
import ProximityPrize.SubmissionBinaryLower.FarkasCore
set_option Elab.async false

set_option linter.all false
namespace ProximityPrize.SubmissionBinaryLower
end ProximityPrize.SubmissionBinaryLower

namespace ProximityPrize.SubmissionBinaryLower.B6430Wall1R.Point39
set_option autoImplicit false
set_option maxHeartbeats 2000000
set_option maxRecDepth 7200
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false

theorem rG32y61:Rules53 .g 32 ⟨1954261800,1954261800,-1835678000,510480600,1006183000,-1516659600,-349069700,0,24184400,0,27595100,170567800,-507260150,0,45380500,21312700,29088900⟩:=by
 constructor
 ·intro k r e w a H c b v i p T u z L xT yT h lev hb0 hz cost
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  norm_num[Level53] at lev
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ez,ezr,erz,kz,kwz,az,ar⟩:=h.noG hz
  change Zero45 _ _ _ _ _ at cost
  rcases cost with ⟨t,l,x,y⟩|⟨t,y⟩|⟨t,y⟩|⟨t,y⟩|⟨t,y⟩
  ·linarith only[y,x,l,t,erz,ezr,ut,re,h.pay.pos,h.so,h.b0,h.q.hv.1,h.q.hi,h.q.hc]
  ·rcases h.zeros60 with ⟨s0,s01⟩|⟨s0,s01⟩|⟨s0,s01,s02,s03⟩|⟨s0,s01,s02,s03⟩|⟨s0,s01,s02,s03⟩|⟨s0,s01,s02,s03⟩|⟨s0,s01,s02,s03⟩
   ·linarith only[erz,y,h.q.hv.1,s01,h.q.he.1,h.q.hX,h.q.hc,h.q.hv.2,t,h.q.hL,h.q.hr,h.pay.floor,um,lev,h.q.ha]
   ·linarith only[t,s01,um,h.q.hL,rb,lev,y,ay,h.oddLimit,h.q.he.2,h.q.hc,re,s0,h.q.hv.1,h.q.hX,h.q.hv.2]
   ·linarith only[h.q.hr,h.q.hL,lev,erz,ay,h.q.hc,y,h.q.he.1,h.q.hv.2,h.q.hv.1,ut,h.oddLimit,s0,t,s03,h.q.hX]
   ·linarith only[h.pay.pole.1,ay,lev,y,h.q.hv.1,ezr,erz,h.q.hc,s03,t,h.q.hv.2,h.q.he.2,h.q.hX,h.oddLimit,re,h.q.hL]
   ·linarith only[lev,ez,erz,h.q.hc,t,h.pay.pos,y,az,h.q.hX,h.q.hv.1,h.pay.pole.1,h.q.hL,s03,h.q.he.2,av]
   ·rcases step53 e (0) with sb1|sb1
    ·rcases h.noGPay with s2|⟨s2,s21⟩|s2
     ·linarith only[h.pay.pole.1,erz,un,t,h.q.hX,h.q.hL,s03,s2,ezr,sb1,y,lev,h.q.hv.2,h.q.hc,ar]
     ·exfalso;linarith only[s2,s0]
     ·linarith only[h.pay.pole.1,erz,un,s03,ezr,y,lev,h.q.hc,h.q.hL,s2,ay,sb1,h.oddLimit,t,h.q.hX,ar]
    ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (0) with sa2|sa2
     ·linarith only[t,ez,s03,y,h.q.hi,s0,s02,sb1,lev,ay,h.q.hX,h.q.hL,h.q.hc,sa2,ut,re]
     ·rcases step53 a (2) with sp3|sp3
      ·linarith only[h.q.hK,s03,t,ez,h.q.hi,lev,h.q.hL,h.q.hc,sb1,h.oddLimit,y,s0,sp3,h.q.hX,sa2,ut]
      ·rcases h.noGPay with s4|⟨s4,s41⟩|s4
       ·exfalso;linarith only[h.q.hv.1,az,lev,sb1,h.so,h.b0,s4,t,ez,erz]
       ·exfalso;linarith only[s0,s4]
       ·rcases step53 p (88) with sp5|sp5
        ·rcases splitGap53 h.q.hp (by decide) (0) with sg6|sg6
         ·exfalso;linarith only[h.q.hv.1,erz,lev,sp5,sg6,sp3,t,s4,sb1,ez]
         ·linarith only[erz,ez,lev,y,h.q.hc,sg6,t,sb1,sp3,ut,h.q.hv.1,h.q.hX,s4,s0,h.q.hL]
        ·linarith only[sa2,h.q.he.2,sp5,h.q.hi,s0,ez,lev,h.q.hL,h.oddLimit,h.q.hc,ut,h.q.hX,erz,y,t]
   ·rcases step53 e (0) with sb1|sb1
    ·linarith only[ezr,h.q.hv.2,t,sb1,erz,h.q.hX,h.q.hL,ar,h.oddLimit,y,ay,lev,s03,h.pay.pole.1,h.q.hc,un]
    ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (0) with sa2|sa2
     ·linarith only[h.q.hc,s02,t,s03,h.q.hL,ez,ay,re,sb1,ut,h.q.hi,lev,s0,sa2,y,h.q.hX]
     ·rcases step53 a (2) with sp3|sp3
      ·linarith only[erz,ut,sb1,lev,sp3,h.oddLimit,h.q.hX,s03,h.q.hv.1,t,h.q.hc,s0,h.q.hL,y,ez,sa2]
      ·rcases h.noGPay with s4|⟨s4,s41⟩|s4
       ·exfalso;linarith only[sb1,s4,lev,erz,h.q.hv.1,t,h.so,ez,h.b0,az]
       ·exfalso;linarith only[s4,s0]
       ·rcases step53 p (88) with sp5|sp5
        ·rcases splitGap53 h.q.hp (by decide) (0) with sg6|sg6
         ·exfalso;linarith only[sp3,sp5,erz,lev,sg6,sb1,ez,t,h.q.hv.1,s4]
         ·linarith only[h.q.hv.1,h.q.hX,h.q.hL,s0,lev,ay,ez,s03,sp5,y,sg6,ut,h.q.hc,t,sb1,h.oddLimit]
        ·linarith only[s0,t,ez,h.oddLimit,sp5,h.q.hc,lev,sa2,y,erz,h.q.hi,ut,h.q.he.2,h.q.hX,h.q.hL]
  ·linarith only[erz,h.q.ha,h.q.hc,h.q.hX,lev,h.q.hr,h.q.hL,h.q.he.2,h.q.hv.2,y,h.pay.floor,h.q.hv.1,um,rb,t]
  ·linarith only[lev,y,rb,t,h.q.hL,h.pay.floor,h.q.hX,h.q.hc,h.q.hr,h.q.ha,um,h.q.he.2,erz,h.q.hv.1,h.q.hv.2]
  ·linarith only[h.q.hX,y,h.q.he.2,h.q.hv.2,h.so,h.q.hi,h.b0,ut,h.q.hc,uv,h.q.hL,kwz,h.pay.pos,lev,t]
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hb0 hg ie hw hf hp cost
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  norm_num[Level53] at lev
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ef,gr,her,lf⟩:=h.outside hg hw hf
  obtain ⟨qf,fx⟩:=cost
  change Far45 _ _ _ at qf
  rcases qf with ⟨t,y⟩|⟨t,y⟩|⟨t,j,y⟩|⟨t,j,y⟩|⟨t,y⟩
  ·rcases hf with s0|s0
   ·linarith only[h.q.hK,h.q.hL,h.q.hi,h.q.hc,y,h.q.he.2,h.q.hX,h.pay.pole.1,um,h.b0,lev,h.pay.pos,s0,h.q.hv.2,hg,h.so]
   ·linarith only[h.q.hv.1,h.q.he.2,s0,h.pay.pole.1,h.q.hc,y,hg,h.q.hi,lev,h.b0,h.q.hL,h.pay.pos,um,h.q.ha,h.q.hX,h.so,t]
  ·rcases h.far1 hg fx t with x|x
   ·rcases hf with s0|s0
    ·linarith only[h.b0,lev,h.so,h.q.he.2,s0,h.pay.pos,h.q.hi,ut,h.q.hv.2,y,uv,ef,x,h.q.hc,hg,h.q.hL]
    ·linarith only[x,h.q.he.2,h.pay.pos,h.b0,h.so,h.q.hc,ut,s0,y,h.q.hL,h.q.hv.1,h.q.ha,hg,av,t,lev,h.q.hi]
   ·linarith only[h.q.hi,h.b0,x,h.so,y,gr,um,ie,lev,hw,h.q.he.2,h.pay.pole.1,h.q.hL,h.pay.floor,cm,av,h.q.hX]
  ·rcases (show (4*(k-r+w)=2*H∧0≤L)∨3*H≤4*(k-r+w) by have:=h.q.hH;omega) with ⟨z2,l⟩|z3
   ·linarith only[gr,y,um,h.b0,h.q.hX,hg,h.q.hi,t,lev,h.pay.pole.1,h.q.hv.2,h.pay.pos,h.q.hc,h.q.he.2,l,h.so]
   ·linarith only[h.q.hL,lev,h.q.hv.2,h.q.hX,gr,ut,h.q.hi,h.so,her,uv,cm,h.b0,t,y,h.pay.pos,h.q.he.2]
  ·linarith only[um,hg,gr,h.q.ha,h.q.hv.2,y,h.q.hL,t,h.q.he.2,h.pay.floor,h.q.hi,h.pay.pole.1,lev,h.q.hc,h.q.hX,hw]
  ·linarith only[y,h.q.hX,gr,hg,h.q.hi,lev,h.q.ha,h.pay.floor,h.q.he.2,h.pay.pole.1,h.q.hL,t,um,hw,h.q.hc,h.q.hv.2]
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hg ie hk hs hv hL hX cost
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  norm_num[Level53] at lev
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have rv:2*v≤r:=by have :=h.q.hv;have :=h.q.hi;have :=h.q.hr;by_cases t:v=1<;>[have :=hv t;skip]<;>omega
  obtain ⟨M,nu,lmu,xmu,nuq,rest,eqn⟩:=cost
  rcases h.step hg with g|g
  ·specialize eqn g
   simp only[Mode53.spec,gSpec45,pSpec45] at eqn
   rcases eqn with ⟨t,y⟩|⟨t,l,x,y⟩|⟨t,l,x,y⟩|⟨l,x,y⟩
   ·rcases nu with s0|s0
    ·linarith only[h.pay.pole.1,h.q.ha,um,h.q.he.2,s0,y,h.pay.pos,h.q.hv.1,lev,h.so,hg,lmu,h.q.hi,hs,t,h.q.hc,h.b0,xmu]
    ·linarith only[t,hg,um,h.q.hc,h.q.he.2,h.pay.pole.1,xmu,h.so,lmu,h.pay.pos,hs,h.q.hi,s0,h.b0,h.q.hv.2,y,lev]
   ·rcases nu with s0|s0
    ·linarith only[h.q.ha,lev,s0,t,h.b0,h.q.he.2,h.so,h.pay.pos,h.pay.pole.1,h.q.hv.1,um,xmu,hs,hg,y,h.q.hi,l,h.q.hc]
    ·linarith only[s0,l,lev,xmu,h.q.hi,h.q.hc,h.pay.pos,h.q.he.2,h.so,y,h.q.hv.2,hs,h.pay.pole.1,hg,h.b0,um,t]
   ·rcases nu with s0|s0
    ·linarith only[h.pay.pos,h.q.hi,um,xmu,s0,h.so,h.b0,y,lev,hg,h.q.hv.1,lmu,h.q.ha,hs,h.q.hc,h.pay.pole.1,h.q.he.2,t]
    ·linarith only[t,h.q.hc,h.so,h.pay.pos,y,um,hg,s0,h.b0,hs,xmu,h.q.hv.2,h.q.he.2,lev,lmu,h.q.hi,h.pay.pole.1]
   ·rcases nu with s0|s0
    ·linarith only[y,h.pay.pole.1,h.q.hc,h.pay.pos,s0,hs,um,lmu,xmu,h.q.hv.2,h.q.ha,hg,h.q.hs,re,h.q.hi,h.q.he.2,lev]
    ·rcases nearDiv53 nuq with s1|⟨s1,s11⟩
     ·linarith only[h.b0,s1,h.pay.pos,lmu,lev,h.q.hi,xmu,um,hk,h.so,cm,h.pay.pole.1,h.q.he.2,h.q.hv.2,s0,y,g]
     ·rcases h.vCases with s2|⟨s2,s21,s22,s23,s24,s25⟩
      ·rcases h.uCases with s3|⟨s3,s31,s32,s33,s34⟩
       ·rcases step53 e (0) with sb4|sb4
        ·linarith only[hk,y,cm,h.q.hs,s2,h.q.hr,lev,sb4,h.pay.pos,h.pay.pole.1,s3,s1,h.q.hi,g,x]
        ·rcases step53 w (0) with sp5|sp5
         ·linarith only[sp5,s3,hk,h.q.hc,y,g,s2,lev,x,l,h.q.hi,re,h.pay.pos,sb4,h.pay.pole.1]
         ·rcases splitGap53 h.q.hp (by decide) (0) with sg6|sg6
          ·rcases step53 i (0) with sb7|sb7
           ·exfalso;linarith only[sb7,sg6,sp5,h.q.hv.1,hs,h.q.he.2]
           ·linarith only[sb7,h.b0,h.q.he.2,h.so,h.pay.pos,s1,re,h.pay.pole.1,g,s2,lev,s3,hk,y,cm,x]
          ·linarith only[h.pay.pole.1,h.q.he.2,y,sg6,s3,lev,g,s2,h.q.hi,h.so,hs,h.pay.pos,s1,x,cm,h.b0]
       ·linarith only[s3,hs,cm,h.pay.pos,s1,s2,g,s34,h.q.he.2,y,h.q.hi,lev,s31,x,ur]
      ·have s27:=hv s2
       rcases splitGap53 h.q.hp (by decide) (0) with sg3|sg3
       ·exfalso;linarith only[h.q.he.2,s27,sg3]
       ·linarith only[x,y,h.q.hi,h.pay.pole.1,s2,lev,s1,sg3,h.so,cm,h.q.he.2,h.b0,h.pay.pos,hs,s25,g]
  ·have y:=rest (by have:=h.q.hH;omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   rcases nu with s0|s0
   ·linarith only[h.b0,h.q.ha,y,s0,h.q.hv.1,av,hs,g,h.so,ut,h.q.he.2,cm,hL,lev,lmu,h.pay.pos,xmu,h.q.hi]
   ·linarith only[h.b0,uv,lev,s0,hs,h.q.hv.2,ut,h.pay.pos,g,xmu,h.q.hi,h.q.he.2,cm,re,h.so,y,lmu]
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hb0 high cost
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  norm_num[Level53] at lev
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have hg:=high.hi
  have ie:=high.src
  obtain ⟨lm,la,lb⟩:=h.peak high
  have hw:r+1≤w:=high.hw
  obtain ⟨rest,hb2,hb3,one,se⟩:=cost
  rcases h.bucket hg with g|⟨g,cg⟩|⟨g,cg⟩|⟨g,cg⟩
  ·specialize one g
   simp only[Main,Mode53.spec,gSpec45,pSpec45] at one
   rcases one with ⟨t,l,x,y⟩|⟨t,x,y⟩|⟨t,l,y⟩|⟨t,y⟩|⟨t,l,x,y⟩|⟨t,x,y⟩|⟨t,l,y,_⟩|⟨t,y⟩
   ·exfalso;linarith only[hw,t,h.so,h.q.ha,h.q.hv.2,lev,hg,high.eq,h.b0,h.q.hv.1]
   ·exfalso;linarith only[t,h.q.ha,high.eq,hw,lev,h.b0,h.q.hv.2,hg,h.q.hv.1,h.so]
   ·linarith only[h.so,h.q.he.2,h.b0,hw,lev,h.q.hv.1,t,h.q.hX,um,l,high.eq,hg,h.pay.pos,h.pay.pole.1,y,h.q.hc,h.q.ha]
   ·rcases h.mains60 high with ⟨s0,s01⟩|⟨s0,s01,s02,s03⟩|⟨s0,s01,s02,s03⟩|⟨s0,s01,s02,s03,s04⟩|⟨s0,s01,s02,s03,s04⟩
    ·linarith only[la,h.q.he.2,lev,h.b0,h.q.hc,y,h.q.hi,h.pay.pos,hg,h.q.hL,h.so,s0,h.q.hv.1,high.eq,h.q.hX,av,t]
    ·linarith only[h.q.he.2,h.q.hi,high.eq,la,h.q.ha,hg,h.b0,h.q.hc,ut,s0,h.q.hX,t,h.q.hv.1,y,h.pay.pos,h.q.hL,lev]
    ·exfalso;linarith only[s02,t,high.eq,hw,h.so,s01,h.b0,h.q.hi,hg,lev,h.q.he.2]
    ·exfalso;linarith only[hw,lev,h.q.hv.2,h.q.hv.1,t,s01,high.eq,h.q.he.1,h.so,h.b0,hg]
    ·exfalso;linarith only[h.q.hv.2,hw,t,h.so,high.eq,h.q.he.1,hg,lev,h.q.hv.1,s01,h.b0]
   ·linarith only[hg,h.q.hX,h.q.hv.1,ut,h.q.hc,l,y,high.eq,av,h.pay.pos,lev,h.so,h.q.ha,h.q.hi,h.b0,t,h.q.he.2]
   ·rcases h.mains60 high with ⟨s0,s01⟩|⟨s0,s01,s02,s03⟩|⟨s0,s01,s02,s03⟩|⟨s0,s01,s02,s03,s04⟩|⟨s0,s01,s02,s03,s04⟩
    ·linarith only[av,hg,h.q.hi,high.eq,h.q.he.2,h.so,x,h.q.hv.1,h.q.hc,h.pay.pos,h.q.hL,lev,y,s0,la,t,h.b0]
    ·rcases step53 e (0) with sb1|sb1
     ·linarith only[h.b0,y,hg,sb1,h.q.hc,x,h.pay.pos,h.q.hi,h.so,um,h.q.hL,h.pay.pole.1,high.eq,h.q.ha,t,lev,h.q.hv.1]
     ·rcases splitGap53 h.q.hp (by decide) (10) with sg2|sg2
      ·exfalso;linarith only[h.q.hv.1,hg,high.eq,h.b0,t,h.q.ha,sg2,h.q.hv.2,h.so,lev,h.q.he.2]
      ·rcases h.vCases with s3|⟨s3,s31,s32,s33,s34,s35⟩
       ·linarith only[cm,h.q.hL,ut,y,h.q.he.2,s3,g,x,s0,lev,h.so,sg2,h.b0,h.pay.pos,t,h.q.hi]
       ·linarith only[t,h.q.hi,h.pay.pos,y,lev,hg,h.q.he.2,high.eq,s31,h.b0,cm,s3,x,h.pay.pole.1,s35,h.so,h.q.hL]
    ·linarith only[y,h.q.hi,t,high.eq,s01,h.q.hc,hg,h.pay.pos,h.q.hL,h.q.he.2,um,h.so,lev,h.pay.pole.1,s02,x,h.b0]
    ·linarith only[h.so,hg,h.q.he.2,s01,h.pay.pos,h.q.hv.1,s0,y,lev,h.q.hc,t,h.b0,h.q.hL,ie,ut,high.eq,x]
    ·linarith only[lev,high.eq,h.q.hv.1,h.q.hL,s0,h.pay.pos,ut,h.b0,s01,hg,h.q.he.2,y,h.q.hc,ie,h.so,x,t]
   ·rcases h.mains60 high with ⟨s0,s01⟩|⟨s0,s01,s02,s03⟩|⟨s0,s01,s02,s03⟩|⟨s0,s01,s02,s03,s04⟩|⟨s0,s01,s02,s03,s04⟩
    ·rcases h.vCases with s1|⟨s1,s11,s12,s13,s14,s15⟩
     ·linarith only[h.pay.floor,s01,lev,t,l,av,h.pay.pos,lm,g,h.q.hX,s1,h.q.hc,h.q.ha,h.q.he.2,high.eq,y]
     ·exfalso;linarith only[s14,s0]
    ·rcases step53 p (53) with sp1|sp1
     ·linarith only[s01,t,ie,high.eq,h.q.hX,h.q.hv.1,h.q.hc,l,lev,s0,sp1,s03,h.q.he.2,y,ut,g]
     ·rcases step53 e (0) with sb2|sb2
      ·linarith only[high.w5,h.q.hv.1,h.q.hX,h.q.hc,ut,sb2,t,sp1,s0,high.w2,y,h.q.hi,g,lev,l]
      ·rcases h.vCases with s3|⟨s3,s31,s32,s33,s34,s35⟩
       ·rcases step53 i (0) with sb4|sb4
        ·linarith only[g,h.q.hX,h.q.hc,ut,sb4,s3,t,y,l,s03,lev,s02,sb2,high.eq,s0,h.q.ha]
        ·linarith only[g,h.q.ha,t,ut,h.q.hX,s3,l,s0,h.q.he.2,lm,y,h.q.hc,sp1,sb4,high.eq,lev]
       ·linarith only[h.q.hc,high.eq,s35,sp1,lev,h.q.he.2,h.q.hi,g,t,s3,y,h.q.hX,s31,h.pay.pole.1,high.w2,l]
    ·rcases h.vCases with s1|⟨s1,s11,s12,s13,s14,s15⟩
     ·rcases step53 e (0) with sb2|sb2
      ·exfalso;linarith only[h.q.hi,s01,sb2,s1]
      ·rcases splitGap53 h.q.hp (by decide) (10) with sg3|sg3
       ·exfalso;linarith only[h.q.he.2,h.q.ha,lm,s01,sg3,lev,hg,s1]
       ·linarith only[s0,g,lev,s1,ut,t,sg3,s03,h.q.he.2,high.w5,h.q.hX,h.q.hc,h.q.hi,y,l,high.eq]
     ·exfalso;linarith only[high.w2,s1,h.q.he.2,s11,s02,h.q.hi]
    ·linarith only[h.q.hX,lev,h.q.he.1,l,h.pay.pole.1,um,h.q.hv.2,lm,h.q.hc,s03,g,high.eq,y,t,s01,h.q.hi]
    ·linarith only[s01,h.q.hi,t,h.q.he.1,y,h.pay.pole.1,g,h.q.hc,l,um,h.q.hX,h.q.hv.2,lm,s03,lev,high.eq]
   ·rcases se g t with ⟨eq7,y7⟩|ge8
    ·simp only at y7
     rcases h.mains60 high with ⟨s0,s01⟩|⟨s0,s01,s02,s03⟩|⟨s0,s01,s02,s03⟩|⟨s0,s01,s02,s03,s04⟩|⟨s0,s01,s02,s03,s04⟩
     ·linarith only[h.q.hv.2,y7,h.q.he.2,high.eq,t,s01,lm,h.q.hX,high.w2,h.q.hi,g,h.q.hL,lev,cm,av,h.pay.floor]
     ·linarith only[cm,ut,high.w5,high.w2,h.q.hL,high.eq,y7,g,s0,lev,h.q.hX,h.q.hv.1,h.q.he.2,s03,t,h.q.hi]
     ·linarith only[s0,cm,ut,t,high.w5,g,s03,h.q.hL,high.w2,high.eq,h.q.hX,h.q.hv.2,y7,lev,h.q.he.2,h.q.hi]
     ·linarith only[lm,cm,h.q.he.2,h.q.hL,h.q.hX,s01,lev,high.w5,g,s0,h.q.hv.1,ut,y7,s03,ie,t]
     ·linarith only[lev,h.q.he.2,s03,h.q.hL,cm,high.w5,t,lm,g,s01,h.q.hX,y7,ut,h.q.hv.1,ie,s0]
    ·linarith only[y,h.q.hX,cm,h.q.hv.2,g,uv,ut,lm,high.eq,lev,h.q.he.2,h.q.hL,ge8,h.q.hv.1,high.w2,h.pay.floor]
  ·have y:=rest (by have:=h.q.hH;omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   have top:=hb2 g
   rcases top with s0x|⟨s0x,s0x2⟩|s0x
   ·linarith only[high.eq,h.pay.pole.1,h.q.hv.1,h.q.hi,g,lev,h.pay.pos,y,cg,h.q.he.2,s0x,h.q.hL,um,h.so,h.q.ha,h.b0,h.q.hX]
   ·linarith only[h.q.hX,y,high.eq,h.q.he.2,lev,h.q.ha,s0x2,h.so,h.pay.pos,um,s0x,cg,h.pay.pole.1,h.b0,h.q.hv.1,g,h.q.hi]
   ·rcases h.mains60 high with ⟨s0,s01⟩|⟨s0,s01,s02,s03⟩|⟨s0,s01,s02,s03⟩|⟨s0,s01,s02,s03,s04⟩|⟨s0,s01,s02,s03,s04⟩
    ·rcases h.vCases with s1|⟨s1,s11,s12,s13,s14,s15⟩
     ·rcases step53 e (0) with sb2|sb2
      ·linarith only[high.w2,h.q.hi,high.eq,h.q.hX,y,lev,h.pay.pos,sb2,av,lm,h.q.hL,s01,s1,cg,g,s0x]
      ·rcases splitGap53 h.q.hp (by decide) (20) with sg3|sg3
       ·linarith only[y,s0x,h.pay.pos,lm,s01,high.w2,h.q.hL,h.q.hi,h.q.hX,h.q.ha,cm,lev,h.q.he.2,sg3,av,h.q.hv.1]
       ·rcases h.uCases with s4|⟨s4,s41,s42,s43,s44⟩
        ·rcases splitGap53 h.q.hp (by decide) (21) with sg5|sg5
         ·rcases splitGap53 h.modT (by decide) (1) with st6|st6
          ·linarith only[h.q.hX,high.eq,cg,y,h.q.he.2,g,s4,s0x,s01,h.q.hv.2,h.q.hL,sg3,s1,lev,st6,lm]
          ·linarith only[s4,h.q.hi,g,lev,sg3,h.q.he.2,h.q.hL,s0x,cg,s1,high.eq,lm,st6,h.pay.pos,h.q.hX,y]
         ·linarith only[sg5,s4,h.q.he.2,high.eq,h.q.hL,h.pay.pos,s01,h.q.hi,cg,lev,h.q.hX,s1,y,high.w5,g,s0x]
        ·linarith only[high.w5,cg,s01,h.q.hi,lm,h.q.hL,y,g,s42,s1,h.pay.pos,h.q.he.2,lev,s0x,h.q.hX,um]
     ·exfalso;linarith only[s0,s14]
    ·rcases h.vCases with s1|⟨s1,s11,s12,s13,s14,s15⟩
     ·rcases step53 e (0) with sb2|sb2
      ·linarith only[h.q.ha,high.eq,h.q.hX,s0,cg,s01,sb2,h.q.hi,lev,s03,ut,y,s1,g,s0x,h.q.hL]
      ·rcases splitGap53 h.q.hp (by decide) (20) with sg3|sg3
       ·linarith only[s0,h.q.he.2,y,h.q.hX,lev,h.q.hv.2,h.q.hv.1,ut,s03,h.q.hL,sg3,h.q.ha,cm,high.w2,s0x,lm]
       ·rcases step53 p (34) with sp4|sp4
        ·rcases step53 i (0) with sb5|sb5
         ·linarith only[sp4,s03,y,h.q.hv.1,sb2,s02,sb5,s0,g,ut,h.q.hX,h.q.hL,cg,lev,s0x,high.eq]
         ·linarith only[sg3,s1,h.q.hX,y,h.pay.pos,s0x,cg,h.q.he.2,h.q.hL,s0,sb5,g,high.eq,ut,s01,lev]
        ·linarith only[s0,h.q.hX,s02,sb2,y,lev,high.eq,h.q.hL,s1,s0x,h.q.hi,ut,sp4,cg,h.q.ha,g]
     ·linarith only[lev,s0x,cg,s03,h.q.he.2,y,h.q.hX,s15,s1,h.pay.pole.1,h.q.hi,high.w2,high.eq,g,s11,h.q.hL]
    ·rcases step53 e (0) with sb1|sb1
     ·exfalso;linarith only[sb1,h.q.hi,h.q.hv.2,s01]
     ·rcases h.vCases with s2|⟨s2,s21,s22,s23,s24,s25⟩
      ·rcases splitGap53 h.q.hp (by decide) (20) with sg3|sg3
       ·linarith only[h.q.hX,s0x,s03,sg3,s0,h.q.ha,y,lev,h.q.hL,h.q.he.2,cm,h.q.hv.2,lm,ut,high.w5,s2]
       ·rcases splitGap53 h.q.hp (by decide) (21) with sg4|sg4
        ·rcases step53 p (34) with sp5|sp5
         ·rcases step53 a (0) with sp6|sp6
          ·exfalso;linarith only[s02,sp6,s0x,s03,s2,sp5,lev,sb1,g,high.eq,sg3]
          ·exfalso;linarith only[sp6,s01,lev,sg4,lm,h.q.he.2,g,s2]
         ·rcases step53 a (0) with sp6|sp6
          ·linarith only[lev,sp6,cg,y,sg3,s2,h.q.hL,h.q.hX,high.eq,s0x,g,ut,sp5,sb1,s0,h.q.hi]
          ·exfalso;linarith only[h.q.he.2,lev,g,s01,sg4,s2,lm,sp6]
        ·linarith only[s0x,h.q.hX,y,h.pay.pos,ut,g,cg,s0,h.q.he.2,h.q.hL,sg4,lev,s2,high.w5,h.q.hi]
      ·exfalso;linarith only[s02,s21,h.q.he.2,h.q.hi,s2,high.w2]
    ·linarith only[lev,ut,ie,cg,h.q.hL,h.q.ha,lm,h.q.hX,g,h.q.hi,y,high.eq,s0,h.q.he.2,s0x,s03]
    ·linarith only[s0,ie,cg,s0x,lev,h.q.ha,high.eq,h.q.hL,h.q.he.2,y,lm,ut,g,s03,h.q.hi,h.q.hX]
  ·have y:=rest (by have:=h.q.hH;omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   have top:=hb3 g
   rcases top with s0x|⟨s0x,s0x2,s0x3⟩|s0x
   ·linarith only[h.b0,h.pay.pos,lev,y,g,h.q.hX,h.q.ha,h.pay.pole.1,high.eq,s0x,cg,h.q.hL,h.so,h.q.hv.1,um,h.q.hi,h.q.he.2]
   ·linarith only[g,h.q.hX,lm,y,h.pay.pole.1,high.eq,h.b0,s0x,s0x2,lev,h.q.hi,cg,ut,h.pay.pos,av,h.q.he.2,la]
   ·linarith only[h.q.he.2,un,h.q.hX,h.q.hL,s0x,h.pay.floor,h.pay.pole.1,lev,y,high.eq,g,av,h.q.hi,h.q.hc,h.q.hv.2,high.w5]
  ·have y:=rest (by have:=h.q.hH;omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   linarith only[h.pay.pos,h.q.he.2,h.q.hL,ut,um,h.q.hX,h.so,h.q.hv.2,h.b0,h.q.ha,y,g,lev,lm,h.q.hi,high.w2,cg]

theorem rE64y61 {P:ℤ} (hp:64≤P):EvenRules53 P ⟨3187124529,2864833791,-3672172515,1070463536,1149485084,-440409474,-1300853990,52693436,381760859,0,29245924,66593449,0,0,0,0,0⟩:=by
 constructor
 ·intro k r e w a H c b v i p T u h lev hb0 hz cost
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have lev:64≤H:=by unfold Level53 at lev;split at lev<;>omega
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ez,ezr,erz,kz,kwz,az,ar⟩:=h.noG hz
  change k-r+w=0∨H≤2*(k-r+w)∨2*(k-r+w)≤ -H at cost
  rcases cost with t|t|t
  ·linarith only[ezr,yn,h.pay.pos,h.pay.pole.1,h.q.hr,h.so,h.b0,h.q.hi,erz,un,h.q.he.1,h.q.hc]
  ·linarith only[un,h.q.hr,erz,h.pay.pos,h.so,h.q.hc,h.q.hi,h.b0,yn,ezr,h.pay.pole.1,h.q.he.1]
  ·linarith only[erz,ezr,h.so,un,h.q.hr,yn,h.q.he.1,h.pay.pole.1,h.q.hc,h.b0,h.pay.pos,h.q.hi]
 ·intro k r e w a H G c b v i p T u h lev hb0 hg ie hw
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have lev:64≤H:=by unfold Level53 at lev;split at lev<;>omega
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  rcases step53 e (0) with sb0|sb0
  ·linarith only[un,hw,h.q.hc,ie,h.pay.pos,h.b0,h.pay.pole.1,sb0,yn,h.so,h.q.hr,h.q.hi]
  ·rcases splitMultiple53 hb0 (by have:=h.q.hH;omega) (0) with sd1|sd1
   ·rcases h.vCases with s2|⟨s2,s21,s22,s23,s24,s25⟩
    ·linarith only[re,h.q.hc,h.so,h.pay.pole.1,un,h.pay.pos,h.q.hi,h.b0,sd1,sb0,yn,s2]
    ·rcases splitMultiple53 hb0 (by have:=h.q.hH;omega) (-1) with sd3|sd3
     ·linarith only[h.pay.pole.1,h.so,h.q.hi,h.q.he.2,yn,lev,h.q.hc,un,h.pay.pos,s22,sd3,h.b0,s2]
     ·rcases step53 w (-1) with sp4|sp4
      ·linarith only[yn,un,sd3,h.bi,h.pay.pole.1,s22,h.pay.pos,h.q.hc,sp4,h.q.hi,s2,h.q.he.2]
      ·linarith only[s2,h.b0,yn,sp4,un,h.pay.pos,h.so,sd1,h.q.hv.2,h.q.hc,h.q.he.2,h.pay.pole.1]
   ·linarith only[h.q.hc,h.so,rb,h.pay.floor,h.q.hi,sd1,lev,h.q.ha,hw,h.q.hv.2,h.q.hs,yn,h.q.he.2,h.pay.pole.1]
 ·intro k r e w a H G c b v i p T u h lev hb0 high
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have lev:64≤H:=by unfold Level53 at lev;split at lev<;>omega
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have hg:=high.hi
  have ie:=high.src
  obtain ⟨lm,la,lb⟩:=h.peak high.toHigh53
  have hw:r+1≤w:=high.hw
  rcases evenDelta53 h.q.hH hb0 with s0|s0|s0
  ·rcases step53 e (0) with sb1|sb1
   ·linarith only[yn,lev,sb1,h.pay.pos,h.so,high.eq,h.q.hi,un,h.pay.pole.1,s0,av,h.b0,h.q.hc,h.q.hv.1,hg]
   ·rcases splitGap53 h.q.hp (by decide) (25) with sg2|sg2
    ·linarith only[yn,sg2,h.so,h.pay.pos,h.q.hc,h.b0,hg,la,h.q.hv.1,lev,h.pay.pole.1,high.eq,un,s0,h.q.he.2]
    ·rcases splitGap53 (Int.emod_eq_zero_of_dvd h.hd) (by decide) (4) with sh3|sh3
     ·linarith only[h.q.hv.2,h.q.hc,sh3,sb1,h.b0,h.so,sg2,h.pay.pole.1,yn,s0,un,h.q.hi,h.pay.pos]
     ·linarith only[s0,h.q.he.2,un,h.q.hv.1,high.eq,h.pay.pole.1,hg,sh3,h.q.hc,h.so,h.pay.pos,yn,h.q.hi,la,h.b0]
  ·rcases h.mains60 high.toHigh53 with ⟨s1,s11⟩|⟨s1,s11,s12,s13⟩|⟨s1,s11,s12,s13⟩|⟨s1,s11,s12,s13,s14⟩|⟨s1,s11,s12,s13,s14⟩
   ·rcases h.bucket hg with s2|⟨s2,s21⟩|⟨s2,s21⟩|⟨s2,s21⟩
    ·have s2c:c=0:=by have hc0:=h.hc;rw[s2,Int.ediv_self (by have:=h.q.hH;omega)] at hc0;omega
     rcases h.fix with s3|⟨s3,s31,s32⟩
     ·exfalso;linarith only[s3,s1]
     ·rcases splitGap53 h.q.hp (by decide) (21) with sg4|sg4
      ·rcases splitGap53 h.q.hp (by decide) (20) with sg5|sg5
       ·exfalso;linarith only[lm,h.q.ha,sg5,h.q.hv.2,h.q.he.2,h.q.hv.1,lev,hg]
       ·rcases splitGap53 (Int.emod_eq_zero_of_dvd h.hd) (by decide) (4) with sh6|sh6
        ·rcases step53 e (0) with sb7|sb7
         ·exfalso;linarith only[hg,h.q.hv.2,h.q.ha,h.q.hv.1,sg4,sb7,lev,lm]
         ·rcases step53 i (0) with sb8|sb8
          ·linarith only[sg4,lm,s2c,h.bi,high.eq,lev,h.pay.floor,sb8,s0,s11,cm,sb7,s31,yn,un]
          ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (0) with sa9|sa9
           ·linarith only[cm,sb7,s11,sh6,s0,un,sa9,ay,s31,high.eq,h.bi,sb8,sg5,h.pay.floor,s2c]
           ·exfalso;linarith only[lev,lm,sa9,ya,sg4,h.q.hv.2,h.q.he.2,hg,h.q.hv.1]
        ·exfalso;linarith only[h.q.hv.1,lm,h.q.ha,h.q.he.2,h.q.hv.2,sg4,sh6,hg]
      ·rcases splitGap53 (Int.emod_eq_zero_of_dvd h.hd) (by decide) (4) with sh5|sh5
       ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (0) with sa6|sa6
        ·linarith only[h.bi,h.pay.floor,sh5,ay,high.eq,sg4,h.q.hi,s11,h.q.he.1,un,sa6,s0,s31,cm,s2c]
        ·rcases splitGap53 h.modT (by decide) (5) with st7|st7
         ·rcases h.uCases with s8|⟨s8,s81,s82,s83,s84⟩
          ·rcases splitGap53 h.q.hp (by decide) (22) with sg9|sg9
           ·rcases step53 e (0) with sb10|sb10
            ·linarith only[sa6,sg9,st7,s0,h.bi,lev,ie,cm,lm,s2c,high.eq,s11,s8,s31,sb10]
            ·linarith only[high.eq,s0,h.bi,ay,cm,s11,h.q.hv.2,sg4,sb10,st7,s2c,s8,sh5,s31,high.w5]
           ·linarith only[ay,h.q.he.1,h.pay.floor,s2c,cm,sh5,high.w5,s11,h.bi,ie,sg9,s0,s31,un,high.eq]
          ·rcases splitGap53 h.q.hp (by decide) (22) with sg9|sg9
           ·rcases step53 e (0) with sb10|sb10
            ·exfalso;linarith only[ie,lev,lm,sg9,hg,s82,h.q.hv.1,sb10]
            ·linarith only[high.eq,s8,h.bi,sb10,high.w5,cm,h.pay.floor,s11,sg4,s31,ay,s0,h.q.hv.2,s2c,sh5]
           ·linarith only[high.eq,h.pay.floor,s0,sh5,ie,s8,sg9,s31,ay,cm,h.q.he.1,h.bi,s11,s2c,high.w5]
         ·linarith only[sh5,s2c,h.pay.floor,sg4,high.eq,s0,h.bi,ie,cm,high.w5,s31,h.q.he.1,st7,un,ay]
       ·rcases step53 e (0) with sb6|sb6
        ·linarith only[sb6,ie,lm,sh5,cm,h.pay.floor,s31,high.eq,un,ay,s11,s0,h.bi,s2c,high.w5]
        ·rcases step53 i (0) with sb7|sb7
         ·linarith only[s11,h.pay.floor,s0,sh5,s2c,sb6,ay,cm,h.bi,high.eq,sb7,un,high.w5,s31,lm]
         ·rcases splitGap53 h.q.hp (by decide) (26) with sg8|sg8
          ·linarith only[h.bi,sg8,yn,lm,s31,s2c,h.pay.floor,s11,high.eq,s0,h.q.hv.2,cm,un,sh5,sb6]
          ·rcases splitGap53 (Int.emod_eq_zero_of_dvd h.hd) (by decide) (5) with sh9|sh9
           ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (1) with sa10|sa10
            ·linarith only[sb6,sh9,sg8,un,h.bi,sb7,sa10,h.pay.floor,s31,cm,high.eq,s2c,s11,ay,s0]
            ·rcases step53 b (0) with sb11|sb11
             ·linarith only[sh9,high.w5,high.eq,cm,sb6,sb11,sa10,sg8,s31,h.pay.floor,s2c,un,h.q.hv.2,s0,s11]
             ·rcases splitGap53 h.modT (by decide) (6) with st12|st12
              ·linarith only[st12,sa10,cm,sh9,h.pay.floor,s2c,sg8,h.bi,h.q.hv.2,s11,high.w5,high.eq,s31,s0,sb6]
              ·linarith only[h.q.hv.2,sh9,cm,high.w5,s0,sb6,sg8,h.pay.floor,s2c,un,sa10,s31,h.bi,st12,high.eq]
           ·linarith only[h.q.hv.2,high.eq,lm,cm,h.bi,s2c,sh9,s11,s0,s31,h.pay.floor,high.w5,sb6,ay,un]
    ·linarith only[h.q.hv.1,h.q.hi,h.q.he.2,un,high.eq,yn,s21,s0,h.pay.pos,h.b0,h.so,s1,h.q.ha,lev,s2]
    ·linarith only[h.q.hi,h.q.hv.1,h.q.he.2,yn,lev,s0,h.q.ha,s1,s21,s2,un,h.b0,h.so,high.eq,h.pay.pos]
    ·linarith only[h.b0,s1,h.q.hv.1,h.so,cm,un,h.pay.pos,high.w2,lev,high.w5,h.q.he.2,yn,s21,h.q.hi]
   ·rcases h.bucket hg with s2|⟨s2,s21⟩|⟨s2,s21⟩|⟨s2,s21⟩
    ·have s2c:c=0:=by have hc0:=h.hc;rw[s2,Int.ediv_self (by have:=h.q.hH;omega)] at hc0;omega
     rcases h.vCases with s3|⟨s3,s31,s32,s33,s34,s35⟩
     ·linarith only[cm,lm,s11,h.bi,s3,s2c,h.pay.pole.1,lev,high.eq,un,h.q.hi,s13,ay,h.q.he.2,s0]
     ·linarith only[high.w2,high.eq,h.q.he.2,lev,yn,h.q.hi,h.bi,h.pay.pole.1,s2c,s3,s13,cm,s0,un,s31]
    ·linarith only[h.so,s2,h.q.ha,yn,high.eq,h.q.hi,s0,h.pay.pos,s21,lev,h.q.hv.1,h.q.he.2,un,h.pay.pole.1,h.b0]
    ·linarith only[s0,h.so,la,high.eq,h.pay.pole.1,s21,un,h.q.he.2,yn,h.b0,h.q.hv.1,h.q.hi,s2,h.pay.pos,lev]
    ·linarith only[lev,h.q.he.2,yn,s21,high.w2,h.q.hi,h.so,h.q.hv.1,h.b0,h.pay.pole.1,high.w5,cm,h.pay.pos,un]
   ·rcases h.bucket hg with s2|⟨s2,s21⟩|⟨s2,s21⟩|⟨s2,s21⟩
    ·have s2c:c=0:=by have hc0:=h.hc;rw[s2,Int.ediv_self (by have:=h.q.hH;omega)] at hc0;omega
     rcases h.vCases with s3|⟨s3,s31,s32,s33,s34,s35⟩
     ·rcases step53 e (0) with sb4|sb4
      ·exfalso;linarith only[s3,sb4,h.q.hi,s11]
      ·rcases splitGap53 h.q.hp (by decide) (21) with sg5|sg5
       ·linarith only[h.q.he.2,un,h.bi,s2c,s0,s3,h.pay.pole.1,cm,high.eq,yn,lev,s13,h.q.hv.2,lm,sg5]
       ·rcases step53 i (0) with sb6|sb6
        ·rcases splitGap53 (Int.emod_eq_zero_of_dvd h.hd) (by decide) (4) with sh7|sh7
         ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (1) with sa8|sa8
          ·linarith only[h.q.hi,sg5,s3,s0,sa8,h.pay.pole.1,sh7,sb4,cm,s13,high.eq,ay,s2c,un,h.bi]
          ·rcases step53 a (4) with sp9|sp9
           ·linarith only[s2c,h.pay.pole.1,s13,sh7,s0,un,s3,high.eq,h.q.hi,sb4,h.bi,cm,sg5,sp9,sa8]
           ·rcases splitGap53 h.q.hp (by decide) (22) with sg10|sg10
            ·exfalso;linarith only[hg,lm,sp9,sg10,lev,sb6,h.q.he.2]
            ·linarith only[s2c,un,s3,s13,sg10,sb4,high.w5,ay,h.pay.pole.1,s0,cm,sb6,high.eq,h.bi,sh7]
         ·linarith only[s3,s13,h.pay.pole.1,sb4,cm,h.bi,high.w5,s2c,s0,ay,sb6,high.eq,sh7,un,lm]
        ·exfalso;linarith only[h.q.he.2,s3,sb6,s11]
     ·exfalso;linarith only[high.w2,s3,h.q.hi,h.q.he.2,s31,s12]
    ·exfalso;linarith only[h.so,h.q.hi,hw,s11,s12,h.b0,h.q.he.2,high.eq,s0,s2,lev]
    ·linarith only[h.q.ha,h.q.he.2,h.b0,ay,h.pay.pos,h.pay.pole.1,h.q.hc,s0,high.eq,h.q.hi,s2,lev,h.q.hv.1,h.so,un]
    ·linarith only[yn,h.q.hv.1,h.so,cm,h.b0,high.w2,h.pay.pos,h.q.he.2,s21,lev,un,h.q.hi,high.w5,h.pay.pole.1]
   ·rcases h.bucket hg with s2|⟨s2,s21⟩|⟨s2,s21⟩|⟨s2,s21⟩
    ·have s2c:c=0:=by have hc0:=h.hc;rw[s2,Int.ediv_self (by have:=h.q.hH;omega)] at hc0;omega
     linarith only[lm,lev,ay,cm,s2c,high.eq,ie,h.bi,h.pay.pole.1,h.q.he.2,s13,high.w5,h.q.hi,un,s0]
    ·exfalso;linarith only[h.q.hv.1,hw,h.b0,ie,s11,h.so,s0,h.q.he.2,lev,high.eq,s2]
    ·linarith only[lm,hg,ay,s11,lev,h.q.hi,h.b0,s12,ie,h.pay.pos,h.pay.pole.1,high.w5,un,h.so,s21]
    ·linarith only[high.w5,h.q.hi,lm,h.so,h.b0,ay,s21,lev,h.pay.pole.1,un,s11,h.pay.pos,ie,cm,h.q.he.2]
   ·rcases h.bucket hg with s2|⟨s2,s21⟩|⟨s2,s21⟩|⟨s2,s21⟩
    ·have s2c:c=0:=by have hc0:=h.hc;rw[s2,Int.ediv_self (by have:=h.q.hH;omega)] at hc0;omega
     linarith only[s0,s13,lev,ay,h.q.hi,high.w5,s2c,un,h.bi,high.eq,ie,h.pay.pole.1,cm,lm,h.q.he.2]
    ·exfalso;linarith only[s11,h.so,lev,hw,s2,h.q.hv.1,h.q.he.2,high.eq,ie,h.b0,s0]
    ·linarith only[ay,un,high.w5,s11,lm,h.pay.pos,h.pay.pole.1,h.so,h.b0,s21,ie,hg,lev,h.q.hi,s12]
    ·linarith only[lev,h.pay.pole.1,h.q.hi,h.b0,lm,s11,h.q.he.2,s21,high.w5,h.pay.pos,ie,un,ay,cm,h.so]
  ·rcases h.mains60 high.toHigh53 with ⟨s1,s11⟩|⟨s1,s11,s12,s13⟩|⟨s1,s11,s12,s13⟩|⟨s1,s11,s12,s13,s14⟩|⟨s1,s11,s12,s13,s14⟩
   ·rcases h.bucket hg with s2|⟨s2,s21⟩|⟨s2,s21⟩|⟨s2,s21⟩
    ·have s2c:c=0:=by have hc0:=h.hc;rw[s2,Int.ediv_self (by have:=h.q.hH;omega)] at hc0;omega
     linarith only[h.q.ha,un,yn,cm,h.pay.floor,lev,h.q.hv.2,s2c,s11,high.w5,s0,h.q.he.1,high.w2,h.bi,h.q.hi]
    ·linarith only[h.so,s1,h.q.he.2,ay,s21,h.pay.floor,s2,high.w5,h.q.hv.2,un,h.q.hv.1,h.b0,high.w2,lev,high.eq]
    ·linarith only[un,h.so,la,h.pay.pos,s1,yn,h.q.he.2,cm,h.b0,high.eq,s2,lm,lev,high.w2,h.q.hi]
    ·linarith only[lev,s1,s21,h.q.he.2,yn,h.q.hi,h.q.hv.1,high.w2,h.pay.pos,cm,un,h.so,high.w5,h.b0]
   ·rcases h.bucket hg with s2|⟨s2,s21⟩|⟨s2,s21⟩|⟨s2,s21⟩
    ·have s2c:c=0:=by have hc0:=h.hc;rw[s2,Int.ediv_self (by have:=h.q.hH;omega)] at hc0;omega
     linarith only[ie,h.so,un,high.w5,yn,s2c,h.pay.pole.1,h.q.hi,lev,h.b0,h.q.he.2,cm,h.q.ha,s0,s13]
    ·linarith only[high.w2,h.q.hv.1,h.pay.pole.1,h.so,ay,high.w5,h.q.he.2,h.b0,ie,h.pay.floor,s2,un,s21,lev,high.eq]
    ·rcases h.vCases with s3|⟨s3,s31,s32,s33,s34,s35⟩
     ·linarith only[un,yn,high.eq,cm,la,h.pay.pos,lm,s2,h.so,h.b0,h.q.ha,lev,s3,h.q.hi,h.pay.pole.1]
     ·linarith only[high.w2,un,h.q.he.2,cm,s3,s2,h.q.hi,h.pay.pos,yn,h.b0,s31,lev,h.so,high.eq,h.pay.pole.1]
    ·linarith only[s21,yn,h.so,cm,h.b0,high.w5,un,lev,high.w2,h.q.he.2,h.pay.pole.1,h.q.hi,h.pay.pos,h.q.hv.1]
   ·rcases h.bucket hg with s2|⟨s2,s21⟩|⟨s2,s21⟩|⟨s2,s21⟩
    ·have s2c:c=0:=by have hc0:=h.hc;rw[s2,Int.ediv_self (by have:=h.q.hH;omega)] at hc0;omega
     linarith only[h.pay.pos,s2c,high.w2,un,lev,high.w5,h.q.he.1,s13,s0,ay,cm,h.pay.pole.1,h.q.hv.2,h.bi,h.q.hi]
    ·linarith only[high.w2,h.pay.floor,high.eq,high.w5,h.q.hv.2,h.pay.pole.1,un,h.so,lev,h.q.he.2,s2,ay,h.b0,h.q.hv.1,s21]
    ·rcases h.vCases with s3|⟨s3,s31,s32,s33,s34,s35⟩
     ·linarith only[lev,h.q.hi,cm,yn,lm,s3,s11,un,h.pay.pos,s2,la,high.eq,h.so,h.pay.pole.1,h.b0]
     ·exfalso;linarith only[h.q.he.2,s3,h.q.hi,s12,high.w2,s31]
    ·linarith only[h.b0,h.pay.pos,s21,h.pay.pole.1,cm,high.w2,h.q.hv.1,h.so,lev,ay,un,high.w5,s12,h.q.he.2,h.q.hi]
   ·rcases h.bucket hg with s2|⟨s2,s21⟩|⟨s2,s21⟩|⟨s2,s21⟩
    ·have s2c:c=0:=by have hc0:=h.hc;rw[s2,Int.ediv_self (by have:=h.q.hH;omega)] at hc0;omega
     linarith only[s13,ay,high.w5,h.bi,s0,h.q.hi,lev,cm,lm,h.pay.pole.1,ie,h.q.he.2,s11,s2c,un]
    ·linarith only[s21,lev,un,h.q.hi,lm,s2,h.b0,h.q.hv.2,h.pay.pole.1,h.q.he.2,high.eq,h.q.ha,h.pay.pos,h.so,ay]
    ·linarith only[ay,s11,ie,un,h.so,lm,s12,h.q.hi,lev,s0,high.w5,h.b0,h.pay.pos,h.pay.pole.1,s21]
    ·linarith only[h.pay.pole.1,ay,s21,h.q.he.2,h.pay.pos,s11,cm,h.q.hi,h.b0,ie,h.so,un,lev,lm,high.w5]
   ·rcases h.bucket hg with s2|⟨s2,s21⟩|⟨s2,s21⟩|⟨s2,s21⟩
    ·have s2c:c=0:=by have hc0:=h.hc;rw[s2,Int.ediv_self (by have:=h.q.hH;omega)] at hc0;omega
     linarith only[un,s11,s13,s0,s2c,cm,ay,lm,h.bi,high.w5,ie,h.pay.pole.1,h.q.he.2,lev,h.q.hi]
    ·linarith only[lev,h.q.hv.2,s2,s11,h.q.hi,lm,ay,un,h.b0,h.pay.pos,s21,h.so,h.pay.pole.1,high.eq,h.q.he.1]
    ·linarith only[s21,h.q.hi,lm,h.b0,lev,h.pay.pos,h.pay.pole.1,un,h.so,ie,high.w5,s11,s0,s12,ay]
    ·linarith only[h.pay.pos,high.w5,h.q.hv.2,h.b0,h.q.hi,lev,lm,ay,s21,h.q.he.1,un,cm,h.so,s11,h.pay.pole.1]

theorem rA32y61:Rules53 .a 32 ⟨1991208300,1352062800,-1824021700,587310200,919761900,-1106455900,-51866600,0,517420400,2613526000,29600000,157659500,-878363050,248362800,64365900,0,41393300⟩:=by
 constructor
 ·intro k r e w a H c b v i p T u z L xT yT h lev hb0 hz cost
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  norm_num[Level53] at lev
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ez,ezr,erz,kz,kwz,az,ar⟩:=h.noG hz
  simp only[Mode53.zero,Zero,Mode53.spec] at cost
  rcases cost with ⟨t,l,x,y⟩|⟨t,l,x,qz,y⟩|⟨t,y⟩|⟨t,qz,y⟩|⟨t,y⟩|⟨t,x,y⟩|⟨t,qz,y⟩|⟨t,y⟩
  ·linarith only[un,h.pay.pole.1,y,ezr,h.bi,h.q.hc,h.cz,h.pay.pos,l,h.so,erz,t,re,h.q.hi]
  ·linarith only[h.pay.pos,re,h.so,l,un,ezr,h.pay.pole.1,y,h.bi,erz,lev,h.q.hi,t,h.q.hc,qz]
  ·rcases h.zeros60 with ⟨s0,s01⟩|⟨s0,s01⟩|⟨s0,s01,s02,s03⟩|⟨s0,s01,s02,s03⟩|⟨s0,s01,s02,s03⟩|⟨s0,s01,s02,s03⟩|⟨s0,s01,s02,s03⟩
   ·linarith only[erz,h.bi,h.q.hr,ezr,lev,h.cz,h.q.he.1,az,h.pay.floor,h.q.hv.2,y,t,s01,h.q.hv.1,h.q.hc,h.q.hL]
   ·linarith only[h.oddLimit,y,h.q.he.2,ay,h.q.hv.2,h.q.hv.1,h.cz,s01,h.q.hL,lev,t,re,rb,s0,um,h.q.hc,h.bi]
   ·linarith only[h.q.hL,h.cz,y,h.oddLimit,t,lev,erz,s0,h.q.hv.2,ut,h.q.hr,h.q.hv.1,s03,h.bi,h.q.hc,ay,h.q.he.1]
   ·linarith only[lev,ay,h.q.hr,t,h.cz,h.pay.pole.1,y,re,h.q.hv.2,s03,ezr,h.oddLimit,erz,h.q.hL,h.q.hc,h.q.hv.1,h.bi]
   ·linarith only[t,s03,h.q.hL,h.cz,h.q.ha,h.bi,y,s0,h.q.hv.2,h.q.he.1,az,ut,h.q.hv.1,lev,erz,h.q.hc]
   ·rcases h.noGPay with s1|⟨s1,s11⟩|s1
    ·rcases step53 w (0) with sp2|sp2
     ·linarith only[sp2,h.q.hr,h.q.hc,y,h.q.hv.1,lev,h.q.hv.2,h.cz,s03,h.q.he.1,s1,um,h.pay.pole.1,t,h.bi,h.q.hL]
     ·rcases h.vCases with s3|⟨s3,s31,s32,s33,s34,s35⟩
      ·linarith only[ez,s3,sp2,s03,t,y,h.cz,h.bi,s0,h.q.hL,h.q.hv.2,h.q.hc,erz,ut,lev,ar]
      ·obtain ⟨s36,s37,s38,_⟩:=hz.hv s3
       exfalso;linarith only[sp2,s38]
    ·exfalso;linarith only[s0,s1]
    ·rcases h.neg hz with s2|⟨s2,s21⟩
     ·rcases step53 e (0) with sb3|sb3
      ·rcases h.vCases with s4|⟨s4,s41,s42,s43,s44,s45⟩
       ·rcases step53 i (0) with sb5|sb5
        ·linarith only[sb3,s0,y,s2,ut,s03,h.q.hL,h.q.hr,h.q.hc,h.bi,ay,h.oddLimit,h.cz,s4,t,sb5,lev]
        ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (0) with sa6|sa6
         ·linarith only[h.q.hL,h.q.hc,s0,t,sb3,ay,ut,sb5,s2,h.bi,h.cz,sa6,lev,y,s03,s4,h.q.hr]
         ·rcases step53 w (0) with sp7|sp7
          ·linarith only[h.cz,h.q.hL,h.q.hc,s0,lev,s1,sb3,sp7,s4,h.bi,h.q.hr,sa6,ya,y,sb5,t,ut]
          ·linarith only[sb3,sp7,y,s03,ar,s4,h.q.hv.2,h.q.hr,t,ut,h.cz,h.q.hL,h.bi,h.q.hc,s0,lev]
       ·obtain ⟨s46,s47,s48,_⟩:=hz.hv s4
        linarith only[t,sb3,lev,s4,h.pay.pole.1,h.bi,s45,s03,y,s2,h.q.hc,s47,h.q.hi,h.cz,h.q.hL,s41]
      ·linarith only[s1,t,s0,lev,ez,ut,re,h.q.hc,y,sb3,h.cz,h.q.hv.1,h.bi,s03,erz,h.q.hL]
     ·linarith only[s1,av,ezr,lev,un,h.cz,h.q.hL,h.q.hr,h.q.hi,h.pay.pole.1,re,s2,t,h.q.hc,y,h.bi]
   ·rcases h.noGPay with s1|⟨s1,s11⟩|s1
    ·linarith only[ezr,h.cz,s1,un,h.bi,h.pay.pole.1,h.q.he.1,ez,h.q.hL,y,ar,erz,lev,t,h.q.hc,s03]
    ·exfalso;linarith only[s0,s1]
    ·linarith only[ezr,h.q.he.1,un,h.q.hc,ez,s03,t,erz,h.cz,h.pay.pole.1,ar,h.q.hL,h.bi,s1,y,lev]
  ·linarith only[h.bi,rb,h.q.hv.1,um,h.q.hr,erz,h.q.ha,h.q.hL,h.q.hc,lev,h.q.hv.2,t,qz,h.pay.floor,y,h.q.he.1]
  ·linarith only[h.bi,h.q.hv.1,h.q.hL,t,h.cz,h.q.hc,rb,h.q.he.1,h.q.hr,h.pay.floor,erz,lev,h.q.ha,y,um,h.q.hv.2]
  ·have hkw:1≤k+w+i+(1-e):=by obtain ⟨m,hm⟩:=h.hd;have:=h.q.hp;have:=h.q.hi;have:=h.q.he;have:=h.q.hv.1;omega
   rcases h.zeros60 with ⟨s0,s01⟩|⟨s0,s01⟩|⟨s0,s01,s02,s03⟩|⟨s0,s01,s02,s03⟩|⟨s0,s01,s02,s03⟩|⟨s0,s01,s02,s03⟩|⟨s0,s01,s02,s03⟩
   ·rcases h.vCases with s1|⟨s1,s11,s12,s13,s14,s15⟩
    ·rcases h.uCases with s2|⟨s2,s21,s22,s23,s24⟩
     ·linarith only[h.so,s0,lev,h.cz,h.bi,h.q.hv.2,s2,s1,h.q.hc,h.pay.pos,h.q.hL,hkw,h.q.he.2,t,y]
     ·linarith only[h.q.hv.2,hkw,h.pay.pos,t,s22,s01,s1,um,h.bi,h.q.hc,h.q.hL,s24,h.cz,ez,y,lev]
    ·obtain ⟨s16,s17,s18,_⟩:=hz.hv s1
     exfalso;linarith only[s14,s0]
   ·rcases h.vCases with s1|⟨s1,s11,s12,s13,s14,s15⟩
    ·rcases step53 e (0) with sb2|sb2
     ·rcases step53 i (0) with sb3|sb3
      ·linarith only[kwz,sb3,y,h.q.hL,t,ut,h.q.hK,s1,h.pay.pos,h.bi,h.q.hc,s0,h.cz,sb2,lev]
      ·rcases h.neg hz with s4|⟨s4,s41⟩
       ·rcases splitGap53 h.q.hp (by decide) (3) with sg5|sg5
        ·exfalso;linarith only[s4,lev,h.q.hv.1,h.q.hv.2,h.q.hK,sb2,t,sg5]
        ·linarith only[y,ut,sb3,h.q.hL,s1,h.q.hK,s0,h.cz,h.bi,lev,h.q.hc,h.q.hs,h.pay.pos,sg5,sb2]
       ·linarith only[sb2,h.pay.pos,h.q.hL,y,h.cz,um,h.q.hc,s4,t,s1,h.bi,sb3,lev,h.pay.pole.1,s41]
     ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (0) with sa3|sa3
      ·linarith only[ez,sb2,ay,h.q.hL,y,lev,h.q.hc,s01,h.pay.pos,hkw,ut,h.cz,sa3,h.bi,t,s1,s0]
      ·rcases step53 w (0) with sp4|sp4
       ·linarith only[sp4,h.bi,h.q.hv.2,ut,y,lev,sb2,s0,h.pay.pos,h.q.hc,hkw,s1,h.q.hL,t,h.cz]
       ·linarith only[h.q.hv.2,s0,t,h.q.hc,ut,h.cz,y,h.q.hL,h.pay.pos,lev,h.q.he.2,h.q.hv.1,sp4,h.b0,h.so]
    ·obtain ⟨s16,s17,s18,_⟩:=hz.hv s1
     rcases h.neg hz with s2|⟨s2,s21⟩
     ·exfalso;linarith only[s01,s11,h.so,h.b0,s1,h.q.hv.2,s2]
     ·linarith only[h.q.hL,s21,s1,s16,y,kz,h.q.hi,h.bi,t,h.pay.pole.1,h.q.hc,h.cz,lev,h.pay.pos,s15]
   ·linarith only[h.q.hi,ut,h.q.hc,h.bi,h.q.ha,h.q.hL,ez,s0,h.pay.pos,lev,h.cz,t,s01,az,y,h.so]
   ·linarith only[ez,h.pay.pos,t,un,h.pay.pole.1,h.q.hc,h.cz,h.q.hL,h.q.he.1,az,lev,h.q.hi,h.bi,s01,y,av]
   ·linarith only[h.q.hc,h.bi,av,h.q.hi,h.q.hL,un,lev,y,az,h.cz,s01,h.pay.pos,h.pay.pole.1,t,h.q.he.1,ez]
   ·linarith only[un,h.pay.pos,h.q.he.1,h.cz,h.q.hi,t,h.bi,ez,y,az,lev,h.q.hc,s01,h.q.hL,av,h.pay.pole.1]
   ·linarith only[s03,h.q.hc,lev,h.cz,h.pay.pole.1,t,h.so,s01,h.q.he.2,h.bi,um,y,h.q.hv.1,h.q.hv.2,h.q.ha,h.q.hL]
  ·have hkw:1≤k+w+i+(1-e):=by obtain ⟨m,hm⟩:=h.hd;have:=h.q.hp;have:=h.q.hi;have:=h.q.he;have:=h.q.hv.1;omega
   linarith only[qz,h.so,um,h.pay.pole.1,h.bi,h.pay.pos,kwz,lev,y,h.q.hL,h.q.he.2,h.q.hi,t,h.q.hc,h.q.hv.2]
  ·linarith only[lev,h.pay.pos,h.bi,kwz,h.cz,h.q.hL,h.pay.pole.1,h.q.hc,h.q.he.2,h.q.hv.2,um,h.q.hi,y,h.so,t]
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hb0 hg ie hw hf hp cost
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  norm_num[Level53] at lev
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ef,gr,her,lf⟩:=h.outside hg hw hf
  simp only[Mode53.far,Mode53.spec] at cost
  rcases costs53 cost hp with ⟨t,y⟩|⟨t,j,y⟩|⟨t,l,y⟩|⟨t,y⟩
  ·rcases hf with s0|s0
   ·linarith only[h.q.hc,h.cz,h.q.hK,h.bi,um,hg,h.q.hL,lev,h.pay.pole.1,y,h.so,h.q.he.1,s0,h.q.hi,h.pay.pos,h.q.hv.2]
   ·linarith only[h.q.hv.2,h.q.ha,h.pay.pos,h.so,h.q.hc,h.q.hL,h.q.hi,h.bi,t,h.pay.pole.1,hg,s0,h.q.he.1,h.cz,y,lev,um]
  ·rcases hf with s0|s0
   ·linarith only[h.pay.pole.1,h.so,hg,h.pay.pos,y,h.bi,um,s0,h.q.he.1,lev,t,h.cz,h.q.hc,ie,h.q.hL,h.q.hi]
   ·linarith only[h.cz,h.q.hL,j,h.pay.pos,ut,h.q.he.1,h.q.hi,h.q.hv.1,av,h.q.ha,hg,h.bi,h.so,y,lev,s0,h.q.hc]
  ·linarith only[gr,t,uv,h.bi,h.q.hc,h.q.hv.2,y,ut,h.so,h.cz,l,h.q.he.1,lev,h.pay.pos,hg,h.q.hi]
  ·linarith only[h.pay.pole.1,h.q.hL,h.q.ha,h.q.hv.2,um,lev,h.so,h.cz,h.q.hc,h.q.hi,h.q.he.1,gr,h.pay.floor,y,hw,h.bi,t]
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hg ie hk hs hv hL hX cost
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  norm_num[Level53] at lev
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have rv:2*v≤r:=by have :=h.q.hv;have :=h.q.hi;have :=h.q.hr;by_cases t:v=1<;>[have :=hv t;skip]<;>omega
  obtain ⟨M,nu,lmu,xmu,nuq,rest,eqn⟩:=cost
  rcases h.step hg with g|g
  ·specialize eqn g
   simp only[Mode53.spec,gSpec45,pSpec45] at eqn
   rcases eqn with ⟨t,y⟩|⟨t,l,x,y⟩|⟨t,l,x,y⟩|⟨l,x,y⟩
   ·rcases nu with s0|s0
    ·linarith only[h.q.he.1,h.bi,ie,h.so,h.q.ha,h.q.hi,h.pay.pole.1,h.cz,hs,hg,s0,t,h.q.hc,um,h.pay.pos,lev,y,lmu]
    ·linarith only[h.cz,h.q.hv.2,s0,h.so,h.pay.pole.1,h.q.hc,lmu,h.q.hK,h.pay.pos,lev,h.bi,y,h.q.hi,t,hg,h.q.he.1,um]
   ·rcases nu with s0|s0
    ·linarith only[h.so,t,h.pay.pole.1,lmu,h.pay.pos,hg,lev,h.q.hv.2,h.bi,h.q.hc,y,um,hs,h.cz,s0,h.q.hi,h.q.ha,h.q.he.1]
    ·linarith only[h.pay.pos,um,lmu,lev,h.pay.pole.1,y,h.q.hc,h.q.hi,h.q.hv.2,h.bi,s0,h.cz,h.q.he.1,h.so,t,hg,h.q.hK]
   ·rcases nu with s0|s0
    ·linarith only[um,t,hg,y,ie,h.pay.pole.1,lmu,h.q.he.1,h.bi,h.cz,h.so,hs,h.q.hi,h.q.ha,lev,s0,h.q.hc,h.pay.pos]
    ·linarith only[h.q.he.1,t,lev,h.q.hv.2,h.pay.pos,lmu,hk,y,h.q.hc,h.bi,hg,h.so,um,h.q.hi,h.cz,h.pay.pole.1,s0]
   ·linarith only[lev,h.cz,uk,ur,h.q.hr,l,h.pay.pos,re,h.bi,ie,h.so,g,cm,y,ut,h.q.hi]
  ·have y:=rest (by have:=h.q.hH;omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   rcases nu with s0|s0
   ·linarith only[h.bi,h.cz,re,h.q.he.1,cm,av,h.q.ha,lev,lmu,s0,y,h.so,g,h.pay.pos,ie,ut,hs,h.q.hi]
   ·rcases nearDiv53 nuq with s1|⟨s1,s11⟩
    ·linarith only[ie,y,lmu,h.q.hK,h.pay.pos,s1,h.q.hi,lev,s0,ut,h.bi,g,cm,h.q.he.2,um,h.so,h.cz]
    ·rcases h.bucket hg with s2|⟨s2,s21⟩|⟨s2,s21⟩|⟨s2,s21⟩
     ·have s2c:c=0:=by have hc0:=h.hc;rw[s2,Int.ediv_self (by have:=h.q.hH;omega)] at hc0;omega
      exfalso;linarith only[lev,cm,s2c,g]
     ·linarith only[s21,h.bi,um,h.q.hr,h.so,h.q.hv.2,h.q.hK,s0,h.pay.pole.1,h.cz,lev,y,h.pay.pos,h.q.he.1,g,s1,h.q.hi]
     ·linarith only[s0,h.pay.pos,h.cz,lev,s21,uk,h.q.hi,s1,ut,h.bi,s2,re,ie,y,h.so,h.q.hr,ur]
     ·linarith only[h.q.hr,um,h.cz,h.q.hs,s0,s1,h.q.he.1,h.bi,h.pay.pole.1,h.pay.pos,h.q.hv.2,s2,lev,cm,y,h.q.hK,h.q.hi]
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hb0 high cost
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  norm_num[Level53] at lev
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have hg:=high.hi
  have ie:=high.src
  obtain ⟨lm,la,lb⟩:=h.peak high
  have hw:r+1≤w:=high.hw
  obtain ⟨rest,hb2,hb3,one,_⟩:=cost
  rcases h.bucket hg with g|⟨g,cg⟩|⟨g,cg⟩|⟨g,cg⟩
  ·specialize one g
   simp only[Main,Mode53.spec,gSpec45,pSpec45] at one
   rcases one with ⟨t,l,x,y⟩|⟨t,x,y⟩|⟨t,l,y⟩|⟨t,y⟩|⟨t,l,x,y⟩|⟨t,x,y⟩|⟨t,l,y,_⟩|⟨t,y⟩
   ·exfalso;linarith only[t,h.q.he.1,lm,lev,h.q.hv.2,hw,h.b0,h.q.ha,hg,h.so,h.q.hv.1]
   ·exfalso;linarith only[h.q.hv.2,hw,t,hg,h.so,h.q.hv.1,h.q.ha,h.b0,high.eq,lev]
   ·linarith only[h.pay.pos,h.cz,um,lev,h.pay.pole.1,t,h.q.hc,h.q.hv.1,ie,h.b0,h.so,l,hw,y,hg,h.q.ha,high.eq]
   ·linarith only[h.q.hL,y,high.eq,um,h.so,lev,h.q.hi,h.pay.pole.1,hg,h.q.ha,h.q.hc,h.cz,t,h.q.hv.2,h.q.he.1,h.bi,h.pay.pos]
   ·linarith only[h.so,h.pay.pole.1,h.q.hc,h.q.he.1,h.pay.pos,cm,av,lev,h.bi,y,h.q.hi,h.cz,un,hw,l,lm,h.q.hv.2]
   ·rcases splitGap53 h.q.hp (by decide) (11) with sg0|sg0
    ·rcases step53 e (0) with sb1|sb1
     ·exfalso;linarith only[sb1,ie,h.q.hv.1,high.eq,h.so,hg,h.q.ha,h.b0,sg0,t,lev]
     ·rcases splitGap53 h.q.hp (by decide) (10) with sg2|sg2
      ·exfalso;linarith only[h.q.ha,sg2,h.b0,h.q.hv.1,hg,high.eq,t,h.q.hv.2,h.q.he.2,h.so,lev]
      ·rcases h.mains60 high with ⟨s3,s31⟩|⟨s3,s31,s32,s33⟩|⟨s3,s31,s32,s33⟩|⟨s3,s31,s32,s33,s34⟩|⟨s3,s31,s32,s33,s34⟩
       ·linarith only[h.q.hi,lev,av,h.q.hv.1,s3,t,hg,y,sb1,h.q.hL,h.q.hc,h.pay.pos,h.cz,la,h.so,high.eq,sg2]
       ·rcases h.vCases with s4|⟨s4,s41,s42,s43,s44,s45⟩
        ·linarith only[h.so,y,la,lev,high.eq,s4,ut,g,sb1,h.bi,h.q.hc,h.pay.pos,s3,h.q.hL,h.cz,sg2,h.q.hi]
        ·exfalso;linarith only[hg,s41,h.so,high.eq,h.q.hv.2,t,lev,h.b0,h.q.he.2,s4,sg0]
       ·linarith only[s3,high.eq,h.pay.pos,cm,y,sb1,h.q.hL,s32,h.so,h.cz,h.q.hi,ut,t,lev,hg,sg2,h.bi]
       ·linarith only[high.w5,h.q.hv.1,lm,h.pay.pos,y,lev,h.bi,h.cz,sg2,h.q.hv.2,s3,h.so,s31,h.q.hL,sb1,h.q.hc,ut]
       ·linarith only[y,h.cz,h.so,h.q.hv.1,s3,lev,lm,ut,sg2,h.bi,h.q.hL,h.pay.pos,high.w5,h.q.hv.2,h.q.hc,s31,sb1]
    ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (0) with sa1|sa1
     ·linarith only[ay,h.q.hL,um,ie,h.q.hi,h.cz,g,h.bi,t,h.q.hc,h.pay.pos,h.q.he.1,lev,sa1,high.eq,ut,y,sg0]
     ·rcases h.mains60 high with ⟨s2,s21⟩|⟨s2,s21,s22,s23⟩|⟨s2,s21,s22,s23⟩|⟨s2,s21,s22,s23,s24⟩|⟨s2,s21,s22,s23,s24⟩
      ·rcases h.uCases with s3|⟨s3,s31,s32,s33,s34⟩
       ·rcases splitGap53 h.modT (by decide) (0) with st4|st4
        ·exfalso;linarith only[s2,s3,st4]
        ·linarith only[t,h.q.hL,h.so,h.q.he.1,st4,s3,y,ie,g,h.bi,h.q.hc,sg0,lev,h.pay.pos,h.cz,h.q.hi]
       ·rcases splitGap53 h.q.hp (by decide) (12) with sg4|sg4
        ·rcases step53 e (0) with sb5|sb5
         ·exfalso;linarith only[h.q.hv.1,sg4,t,h.so,ie,hg,h.b0,s32,sb5,lev,high.eq]
         ·linarith only[t,h.bi,um,sg0,h.q.hv.2,h.q.hi,h.so,h.q.hc,sb5,lev,y,h.pay.pos,s2,h.cz,g,h.q.hL]
        ·linarith only[sg4,h.pay.pos,h.q.he.1,h.bi,s2,h.cz,h.q.hv.2,h.so,t,um,h.q.hi,h.q.hc,g,h.q.hL,y,lev]
      ·rcases step53 a (2) with sp3|sp3
       ·linarith only[t,h.bi,s2,y,h.pay.pos,h.q.hc,h.q.hi,ie,h.q.hL,lev,g,h.q.he.1,sp3,high.eq,h.cz,sg0,ut]
       ·rcases splitGap53 h.q.hp (by decide) (12) with sg4|sg4
        ·linarith only[high.eq,y,sp3,ut,h.so,h.q.hv.1,sg4,h.q.hc,t,h.q.hL,lev,h.pay.pos,hg,h.b0,s2,h.cz,ie]
        ·linarith only[sg4,lev,h.q.hv.2,s2,h.pay.pos,h.cz,h.so,g,y,h.q.hL,h.q.he.1,h.q.hc,h.q.hi,h.bi,ut,t]
      ·linarith only[s21,lm,lev,sg0,h.bi,h.so,h.pay.pos,h.q.hi,s22,ut,s2,sa1,h.q.hL,y,cm,h.cz,ie,ya]
      ·linarith only[h.q.hi,ie,y,sg0,h.cz,lev,high.eq,g,cm,h.pay.pos,h.bi,ut,h.q.hL,s2,s21,h.so,h.q.he.1]
      ·linarith only[high.eq,ut,g,ie,h.q.hL,s21,s2,h.so,sg0,h.q.hi,cm,lev,y,h.cz,h.q.he.1,h.pay.pos,h.bi]
   ·rcases h.mains60 high with ⟨s0,s01⟩|⟨s0,s01,s02,s03⟩|⟨s0,s01,s02,s03⟩|⟨s0,s01,s02,s03,s04⟩|⟨s0,s01,s02,s03,s04⟩
    ·rcases splitGap53 h.q.hp (by decide) (10) with sg1|sg1
     ·linarith only[lm,av,s01,sg1,h.q.hv.1,lev,h.pay.pos,h.bi,high.w2,t,h.q.hc,h.q.he.2,h.q.ha,y,l,h.cz,h.q.hv.2]
     ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (0) with sa2|sa2
      ·rcases h.uCases with s3|⟨s3,s31,s32,s33,s34⟩
       ·linarith only[y,s01,h.q.hi,lev,ie,s3,t,h.cz,h.pay.floor,sg1,h.q.hc,l,ay,sa2,h.bi,high.eq,h.q.he.1,g]
       ·exfalso;linarith only[sa2,s32,ay]
      ·rcases splitGap53 h.q.hp (by decide) (11) with sg3|sg3
       ·rcases h.vCases with s4|⟨s4,s41,s42,s43,s44,s45⟩
        ·rcases h.uCases with s5|⟨s5,s51,s52,s53,s54⟩
         ·linarith only[s01,sg3,s5,h.bi,lm,l,sa2,ie,g,s4,h.cz,h.q.hc,t,high.eq,ya,lev,y,h.pay.pos]
         ·linarith only[ie,s01,h.q.hc,h.cz,h.bi,s52,g,s4,um,t,high.eq,lm,lev,sg3,h.pay.pos,y,l]
        ·exfalso;linarith only[s0,s44]
       ·linarith only[h.q.hi,g,ie,lev,l,y,sg3,high.eq,high.w5,h.q.hc,t,uv,s01,h.q.he.1,h.bi,h.cz,h.pay.floor]
    ·rcases splitGap53 h.q.hp (by decide) (10) with sg1|sg1
     ·linarith only[h.q.he.2,y,lev,ut,t,s03,h.q.hc,s0,h.q.hv.1,h.cz,lm,h.q.ha,l,ie,sg1,h.bi,high.w2]
     ·linarith only[sg1,h.bi,l,s01,s03,high.eq,h.q.he.1,y,lev,ut,s0,t,h.q.hc,h.q.hi,ie,h.cz,g]
    ·rcases h.vCases with s1|⟨s1,s11,s12,s13,s14,s15⟩
     ·linarith only[h.q.hc,h.q.ha,h.bi,g,y,l,high.eq,h.cz,s03,s01,lm,lev,ut,s0,h.q.hi,s1,t]
     ·exfalso;linarith only[s1,high.w2,s02,h.q.hi,s11,h.q.he.2]
    ·linarith only[l,h.q.hv.2,h.q.hc,t,y,high.eq,lm,ut,h.q.hv.1,h.bi,g,s0,h.cz,h.q.he.1,s03,lev,s01]
    ·linarith only[h.bi,h.cz,s03,g,ut,h.q.he.1,lm,h.q.hv.1,t,s01,h.q.hc,h.q.hv.2,s0,y,l,lev,high.eq]
   ·linarith only[h.cz,h.q.hi,g,lev,ut,h.bi,h.q.hL,h.q.hv.1,h.pay.pos,h.q.ha,h.q.he.1,t,h.pay.floor,cm,high.w2,y,um]
  ·have y:=rest (by have:=h.q.hH;omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   have top:=hb2 g
   rcases top with s0x|⟨s0x,s0x2⟩|s0x
   ·linarith only[h.q.hi,h.q.he.1,um,h.cz,g,y,h.q.hL,h.q.hK,h.so,h.pay.pole.1,lev,h.q.ha,h.q.hv.2,lm,h.bi,cg,h.pay.pos]
   ·linarith only[h.pay.pole.1,lev,h.q.hv.2,y,g,lm,high.eq,s0x2,h.so,h.bi,h.q.hi,um,cg,h.q.ha,h.pay.pos,h.cz,h.q.he.1]
   ·linarith only[h.cz,h.pay.pos,s0x,h.q.hi,h.bi,h.q.hv.1,cm,h.q.ha,h.q.he.1,h.so,av,high.w2,h.q.hL,y,lm,lev,ut]
  ·have y:=rest (by have:=h.q.hH;omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   have top:=hb3 g
   rcases top with s0x|⟨s0x,s0x2,s0x3⟩|s0x
   ·linarith only[h.pay.pole.1,un,hw,h.q.hi,lm,lev,h.q.he.1,av,y,h.q.hv.2,h.bi,h.cz,hg,cg,h.pay.pos,h.q.hL,h.so]
   ·linarith only[lm,um,h.pay.pole.1,lev,hg,h.cz,h.q.hi,h.so,h.bi,h.q.he.1,cg,y,h.pay.pos,h.q.ha,h.q.hv.2,hw,s0x2]
   ·linarith only[lev,lm,h.pay.pole.1,h.cz,hg,hw,h.bi,un,cg,h.q.hL,h.q.he.1,h.so,h.q.hv.2,av,y,h.q.hi,h.pay.pos]
  ·have y:=rest (by have:=h.q.hH;omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   linarith only[av,cm,cg,h.bi,h.pay.pos,h.q.ha,lev,ut,h.q.hv.2,lm,y,h.cz,h.q.hK,h.so,h.q.hL,h.q.he.1,h.q.hi]

theorem rA64y61 {P:ℤ} (hp:64≤P):Rules53 .a P ⟨1684235600,1925738800,-1808694200,559830500,934628800,-805080000,0,0,558256100,0,27939306,182850500,-878285317,270492500,44542068,10535200,44568096⟩:=by
 constructor
 ·intro k r e w a H c b v i p T u z L xT yT h lev hb0 hz cost
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have lev:64≤H:=by unfold Level53 at lev;split at lev<;>omega
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ez,ezr,erz,kz,kwz,az,ar⟩:=h.noG hz
  simp only[Mode53.zero,Zero,Mode53.spec] at cost
  rcases cost with ⟨t,l,x,y⟩|⟨t,l,x,qz,y⟩|⟨t,y⟩|⟨t,qz,y⟩|⟨t,y⟩|⟨t,x,y⟩|⟨t,qz,y⟩|⟨t,y⟩
  ·linarith only[h.q.hi,un,h.q.hr,h.pay.pole.1,l,h.q.hK,x,y,h.pay.pos,h.q.he.1,h.cz,h.q.hc,h.b0,ezr]
  ·linarith only[ezr,h.q.he.1,h.q.hr,h.pay.pos,x,l,y,qz,h.q.hc,h.b0,un,lev,h.q.hi,h.pay.pole.1,h.q.hK]
  ·rcases h.zeros60 with ⟨s0,s01⟩|⟨s0,s01⟩|⟨s0,s01,s02,s03⟩|⟨s0,s01,s02,s03⟩|⟨s0,s01,s02,s03⟩|⟨s0,s01,s02,s03⟩|⟨s0,s01,s02,s03⟩
   ·linarith only[h.q.hr,y,s01,h.q.ha,h.pay.floor,erz,h.q.hv.2,h.q.hX,h.cz,lev,h.q.he.1,h.b0,um,t,h.q.hc,h.q.hL,h.q.hv.1]
   ·linarith only[ar,rb,h.q.hi,h.q.hX,um,h.q.hc,s0,h.q.hv.2,re,h.b0,h.cz,lev,s01,t,y,h.q.hL,h.q.he.2]
   ·linarith only[h.q.hv.2,s03,h.q.hX,t,h.b0,lev,h.cz,h.q.hc,h.q.he.1,ay,h.q.hr,s0,ut,h.q.hv.1,h.q.hL,y,h.oddLimit,erz]
   ·linarith only[h.q.he.1,h.q.hX,y,h.oddLimit,erz,h.q.hL,s03,ay,lev,t,h.q.hv.2,h.cz,h.q.hc,ezr,h.q.hr,h.b0,h.q.hi,h.pay.pole.1]
   ·linarith only[h.q.hv.2,az,t,h.q.hL,h.cz,h.b0,s03,h.q.he.1,lev,erz,h.q.hX,h.q.hc,y,ut,s0,h.q.ha,h.q.hv.1]
   ·rcases h.noGPay with s1|⟨s1,s11⟩|s1
    ·linarith only[h.oddLimit,h.cz,h.b0,s1,s0,h.q.hv.2,t,h.q.hv.1,h.q.hX,s03,h.q.hL,lev,h.q.he.2,ut,y,h.q.hr,ay,h.q.hc]
    ·exfalso;linarith only[s1,s0]
    ·rcases h.vCases with s2|⟨s2,s21,s22,s23,s24,s25⟩
     ·linarith only[lev,ar,ay,h.b0,h.q.hc,s03,s0,ut,ez,t,re,h.q.hL,y,h.q.hX,h.oddLimit,s2,h.cz,s1]
     ·obtain ⟨s26,s27,s28,_⟩:=hz.hv s2
      linarith only[h.pay.pos,s25,y,h.b0,s26,h.pay.pole.1,h.q.hL,s2,h.q.hX,t,s27,s03,h.q.hc,h.cz,h.pay.floor,s21,h.q.hi]
   ·linarith only[h.oddLimit,erz,t,h.q.hc,y,h.q.he.2,h.b0,ar,h.cz,ay,ezr,h.pay.pole.1,s03,h.q.hX,un,h.q.hv.2,lev,h.q.hL]
  ·linarith only[um,lev,h.q.hc,erz,y,t,h.pay.floor,rb,h.q.hv.2,h.q.he.1,h.q.hr,qz,h.q.hX,h.q.hL,h.q.hv.1,h.q.ha,h.b0]
  ·linarith only[y,um,h.q.hL,h.q.hv.1,h.b0,h.q.he.1,h.pay.floor,h.q.hv.2,t,h.q.hc,h.q.ha,erz,h.q.hr,h.cz,h.q.hX,rb,lev]
  ·have hkw:1≤k+w+i+(1-e):=by obtain ⟨m,hm⟩:=h.hd;have:=h.q.hp;have:=h.q.hi;have:=h.q.he;have:=h.q.hv.1;omega
   rcases h.zeros60 with ⟨s0,s01⟩|⟨s0,s01⟩|⟨s0,s01,s02,s03⟩|⟨s0,s01,s02,s03⟩|⟨s0,s01,s02,s03⟩|⟨s0,s01,s02,s03⟩|⟨s0,s01,s02,s03⟩
   ·rcases h.vCases with s1|⟨s1,s11,s12,s13,s14,s15⟩
    ·linarith only[uk,hkw,s0,h.q.hL,y,s1,h.q.hc,kwz,lev,t,h.pay.pos,h.q.hi,x,um,h.cz,h.b0]
    ·obtain ⟨s16,s17,s18,_⟩:=hz.hv s1
     exfalso;linarith only[s0,s14]
   ·rcases h.vCases with s1|⟨s1,s11,s12,s13,s14,s15⟩
    ·linarith only[h.q.hc,lev,kwz,h.q.hK,h.q.hL,h.b0,t,h.q.hi,s1,h.cz,hkw,s0,y,ut,x,h.pay.pos]
    ·obtain ⟨s16,s17,s18,_⟩:=hz.hv s1
     rcases h.neg hz with s2|⟨s2,s21⟩
     ·exfalso;linarith only[h.b0,s1,h.so,h.q.hv.2,s2,s11,s01]
     ·linarith only[h.cz,t,x,h.q.hL,h.q.hi,lev,h.pay.pos,kz,y,s21,h.b0,h.pay.pole.1,s16,s1,h.q.hc,s15]
   ·linarith only[h.q.hc,h.b0,lev,h.q.he.1,h.pay.pole.1,t,s01,h.q.hi,h.q.hL,h.pay.pos,ez,x,az,un,h.cz,y,av]
   ·linarith only[av,lev,h.q.he.1,x,un,h.b0,h.cz,az,t,h.q.hL,ez,s01,h.pay.pos,h.q.hc,h.pay.pole.1,y,h.q.hi]
   ·linarith only[t,s01,x,ez,h.pay.pos,un,av,h.cz,h.q.he.1,h.q.hi,y,h.b0,h.pay.pole.1,h.q.hL,az,h.q.hc,lev]
   ·linarith only[ez,h.q.hL,s01,x,un,h.pay.pole.1,h.q.he.1,h.cz,lev,y,az,t,h.b0,h.q.hc,h.pay.pos,h.q.hi,av]
   ·linarith only[h.q.hX,s03,h.q.hc,h.cz,h.q.hv.2,t,h.so,h.q.ha,h.q.hL,um,h.b0,y,h.q.hv.1,s01,lev,h.pay.pole.1,h.q.he.2]
  ·have hkw:1≤k+w+i+(1-e):=by obtain ⟨m,hm⟩:=h.hd;have:=h.q.hp;have:=h.q.hi;have:=h.q.he;have:=h.q.hv.1;omega
   linarith only[h.b0,y,qz,t,h.q.he.2,h.q.hv.2,h.so,um,h.pay.pos,h.pay.pole.1,h.q.hc,lev,h.q.hX,h.q.hL,h.q.hi,kwz]
  ·linarith only[t,h.q.hv.2,h.q.hi,h.q.hc,lev,h.pay.pole.1,h.q.hL,h.q.he.2,y,h.so,h.q.hX,h.cz,um,kwz,h.b0,h.pay.pos]
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hb0 hg ie hw hf hp cost
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have lev:64≤H:=by unfold Level53 at lev;split at lev<;>omega
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ef,gr,her,lf⟩:=h.outside hg hw hf
  simp only[Mode53.far,Mode53.spec] at cost
  rcases costs53 cost hp with ⟨t,y⟩|⟨t,j,y⟩|⟨t,l,y⟩|⟨t,y⟩
  ·rcases hf with s0|s0
   ·linarith only[lev,h.pay.pos,h.q.hv.2,h.pay.pole.1,h.q.hX,h.q.he.2,s0,h.cz,h.q.hL,um,h.b0,y,h.q.hc,h.q.hi,hg,h.q.hK]
   ·linarith only[h.pay.pole.1,s0,h.q.hv.2,h.q.hc,h.b0,hg,h.q.hi,h.q.he.2,um,y,lev,h.q.ha,h.pay.pos,h.so,h.q.hL,h.q.hX,t,h.cz]
  ·rcases hf with s0|s0
   ·linarith only[s0,h.q.hL,h.q.hi,hg,h.b0,h.so,h.pay.pole.1,um,h.q.he.2,h.pay.pos,lev,h.q.hv.2,t,h.cz,h.q.hc,h.q.hX,y]
   ·linarith only[um,h.q.hL,s0,h.cz,h.q.hc,h.pay.pole.1,h.q.hv.2,h.q.ha,h.b0,h.q.hX,lev,h.so,y,h.q.he.2,j,hg,h.pay.pos,h.q.hi]
  ·linarith only[h.q.hc,h.q.hX,h.pay.pos,h.q.hi,h.cz,gr,h.b0,um,hg,t,h.pay.pole.1,y,h.so,l,h.q.he.2,h.q.hv.2,lev]
  ·linarith only[h.q.hL,h.q.hc,h.q.ha,gr,h.cz,y,um,h.pay.pole.1,hw,h.q.he.2,h.pay.floor,h.q.hX,h.b0,h.q.hs,lev,t,h.q.hi,h.q.hv.2]
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hg ie hk hs hv hL hX cost
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have lev:64≤H:=by unfold Level53 at lev;split at lev<;>omega
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have rv:2*v≤r:=by have :=h.q.hv;have :=h.q.hi;have :=h.q.hr;by_cases t:v=1<;>[have :=hv t;skip]<;>omega
  obtain ⟨M,nu,lmu,xmu,nuq,rest,eqn⟩:=cost
  rcases h.step hg with g|g
  ·specialize eqn g
   simp only[Mode53.spec,gSpec45,pSpec45] at eqn
   rcases eqn with ⟨t,y⟩|⟨t,l,x,y⟩|⟨t,l,x,y⟩|⟨l,x,y⟩
   ·rcases nu with s0|s0
    ·linarith only[h.so,h.q.hv.2,lev,h.cz,h.b0,h.q.hi,h.q.hc,t,h.pay.pole.1,h.pay.pos,lmu,xmu,hs,um,hg,y,h.q.he.2,s0,h.q.ha]
    ·linarith only[hg,y,h.pay.pole.1,h.q.hi,lmu,h.q.hK,h.pay.pos,lev,s0,h.cz,um,t,xmu,h.q.he.2,h.b0,h.q.hc,h.q.hv.2]
   ·rcases nu with s0|s0
    ·linarith only[h.b0,hs,h.q.hi,um,h.so,h.q.hv.2,hg,xmu,h.q.ha,h.q.hc,h.cz,t,lmu,h.pay.pos,lev,y,h.q.he.2,s0,h.pay.pole.1]
    ·linarith only[h.q.hc,h.q.hi,lev,s0,h.q.hK,h.pay.pos,y,h.cz,lmu,t,h.b0,h.q.he.2,hg,um,xmu,h.pay.pole.1,h.q.hv.2]
   ·rcases nu with s0|s0
    ·linarith only[hg,h.q.hc,h.q.ha,hs,h.pay.pole.1,lmu,lev,h.q.hv.2,h.cz,h.q.he.2,h.so,s0,y,t,xmu,h.b0,um,h.pay.pos,h.q.hi]
    ·linarith only[h.q.hi,y,h.b0,um,t,s0,h.cz,h.pay.pos,xmu,h.pay.pole.1,h.q.hv.2,lmu,hk,hg,h.q.hc,lev,h.so,h.q.he.2]
   ·rcases nu with s0|s0
    ·linarith only[x,lmu,s0,h.q.hv.2,cm,h.pay.pos,h.b0,re,h.q.he.2,h.q.hs,um,lev,h.cz,h.q.hi,h.q.hc,h.q.ha,y,h.pay.pole.1,h.q.hK]
    ·rcases nearDiv53 nuq with s1|⟨s1,s11⟩
     ·linarith only[g,cm,h.pay.pole.1,h.q.hK,h.pay.pos,h.b0,lmu,um,lev,xmu,h.q.hi,s1,h.q.hv.2,y,h.q.he.2,h.cz,s0]
     ·rcases h.vCases with s2|⟨s2,s21,s22,s23,s24,s25⟩
      ·linarith only[lev,h.q.hi,s1,y,g,h.pay.pos,ut,ur,h.q.hr,h.b0,s2,uk,h.cz,x,cm,re]
      ·have s27:=hv s2
       linarith only[s25,s27,lev,h.so,h.pay.pole.1,x,s2,y,l,h.pay.pos,h.q.hi,g,h.cz,h.b0,h.q.he.2,h.q.hc,hk]
  ·have y:=rest (by have:=h.q.hH;omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   rcases nu with s0|s0
   ·linarith only[hs,re,y,h.q.hv.2,h.q.ha,h.cz,s0,h.q.he.2,xmu,lmu,cm,g,h.pay.pos,ut,av,h.b0,h.q.hi,h.so,lev]
   ·rcases nearDiv53 nuq with s1|⟨s1,s11⟩
    ·linarith only[h.cz,lmu,xmu,lev,g,h.q.hv.2,hk,um,h.so,h.b0,h.pay.pole.1,h.pay.pos,h.q.hi,s1,s0,h.q.he.2,y,cm]
    ·rcases h.bucket hg with s2|⟨s2,s21⟩|⟨s2,s21⟩|⟨s2,s21⟩
     ·have s2c:c=0:=by have hc0:=h.hc;rw[s2,Int.ediv_self (by have:=h.q.hH;omega)] at hc0;omega
      exfalso;linarith only[s2c,g,lev,cm]
     ·linarith only[h.q.hi,h.q.he.2,s1,xmu,h.q.hv.2,g,um,h.pay.pos,s0,re,h.cz,h.q.hK,h.b0,s21,lev,y,h.pay.pole.1]
     ·linarith only[lev,s2,s21,h.q.hi,ut,xmu,h.so,hk,ue,y,h.q.hv.2,h.cz,rv,h.q.he.2,s0,h.b0,s1,h.pay.pos]
     ·linarith only[h.q.hi,h.pay.pole.1,s2,cm,h.q.he.2,h.b0,xmu,h.q.hv.2,re,s1,s0,h.pay.pos,h.q.hK,h.cz,y,lev,um]
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hb0 high cost
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have lev:64≤H:=by unfold Level53 at lev;split at lev<;>omega
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have hg:=high.hi
  have ie:=high.src
  obtain ⟨lm,la,lb⟩:=h.peak high
  have hw:r+1≤w:=high.hw
  obtain ⟨rest,hb2,hb3,one,_⟩:=cost
  rcases h.bucket hg with g|⟨g,cg⟩|⟨g,cg⟩|⟨g,cg⟩
  ·specialize one g
   simp only[Main,Mode53.spec,gSpec45,pSpec45] at one
   rcases one with ⟨t,l,x,y⟩|⟨t,x,y⟩|⟨t,l,y⟩|⟨t,y⟩|⟨t,l,x,y⟩|⟨t,x,y⟩|⟨t,l,y,_⟩|⟨t,y⟩
   ·exfalso;linarith only[h.q.hv.2,h.q.ha,hw,lev,h.so,t,h.q.he.1,h.q.hv.1,lm,hg,h.b0]
   ·exfalso;linarith only[lev,hw,h.q.ha,high.eq,t,h.so,hg,h.b0,h.q.hv.2,h.q.hv.1]
   ·linarith only[um,t,h.q.he.2,h.q.hv.1,h.pay.pos,h.q.ha,l,hg,hw,h.b0,h.pay.pole.1,h.q.hc,h.q.hX,y,h.so,high.eq,lev,h.cz]
   ·linarith only[h.q.hi,h.q.hv.2,h.pay.pole.1,h.q.hL,lm,h.pay.pos,h.q.ha,y,h.q.he.2,h.q.hc,h.b0,um,h.q.hX,h.so,high.eq,h.cz,lev,hg]
   ·linarith only[h.q.hv.2,h.pay.pole.1,h.pay.pos,lm,cm,h.q.hi,h.b0,hw,av,lev,h.q.hX,h.so,l,un,h.q.hc,y,h.cz,h.q.he.2]
   ·linarith only[high.eq,h.q.hL,hg,h.b0,h.q.hi,x,t,h.q.hc,h.cz,h.q.he.2,y,h.q.hv.1,av,h.q.ha,ut,la,lev,h.pay.pos]
   ·rcases h.mains60 high with ⟨s0,s01⟩|⟨s0,s01,s02,s03⟩|⟨s0,s01,s02,s03⟩|⟨s0,s01,s02,s03,s04⟩|⟨s0,s01,s02,s03,s04⟩
    ·rcases h.vCases with s1|⟨s1,s11,s12,s13,s14,s15⟩
     ·rcases step53 i (0) with sb2|sb2
      ·linarith only[h.q.ha,lm,l,h.pay.floor,t,av,h.b0,s1,lev,y,sb2,h.q.he.2,high.eq,h.cz,g,h.q.hX,h.q.hc,s01]
      ·rcases splitGap53 h.q.hp (by decide) (20) with sg3|sg3
       ·exfalso;linarith only[h.q.hv.1,lm,h.q.hv.2,h.q.he.2,sg3,h.q.ha,lev,hg]
       ·rcases splitGap53 h.q.hp (by decide) (21) with sg4|sg4
        ·rcases h.uCases with s5|⟨s5,s51,s52,s53,s54⟩
         ·rcases splitGap53 (Int.emod_eq_zero_of_dvd h.hd) (by decide) (4) with sh6|sh6
          ·linarith only[y,h.pay.floor,ie,s01,sh6,lm,g,l,h.b0,t,high.eq,s5,sb2,h.q.hc,h.cz,h.q.hX,s1,sg3]
          ·exfalso;linarith only[h.q.he.2,h.q.hv.1,lm,ie,h.q.ha,hg,sg4,sh6]
         ·exfalso;linarith only[s52,ie,hg,lm,lev,h.q.he.2,h.q.hv.1,sg4]
        ·rcases splitGap53 (Int.emod_eq_zero_of_dvd h.hd) (by decide) (4) with sh5|sh5
         ·linarith only[sh5,h.q.hX,high.eq,l,g,sb2,s1,h.cz,h.b0,high.w5,t,um,h.q.hc,ie,sg4,s01,h.pay.floor,y]
         ·rcases splitGap53 h.modT (by decide) (6) with st6|st6
          ·linarith only[high.eq,s01,av,y,h.q.he.2,h.cz,h.q.hX,h.b0,g,s1,t,h.pay.floor,h.q.hc,sh5,ie,st6,lm,l]
          ·rcases splitGap53 (Int.emod_eq_zero_of_dvd h.hd) (by decide) (5) with sh7|sh7
           ·linarith only[s1,h.b0,sh7,h.q.ha,h.cz,g,lm,l,ie,high.eq,t,st6,h.q.he.2,av,h.q.hc,h.q.hX,y,h.pay.floor]
           ·linarith only[h.pay.floor,h.q.hc,h.q.he.2,h.b0,h.cz,av,sh7,h.q.hX,ie,l,s01,h.q.ha,y,t,lm,high.eq,g,s1]
     ·exfalso;linarith only[s14,s0]
    ·rcases step53 e (0) with sb1|sb1
     ·linarith only[lev,s03,h.q.hv.1,y,ut,s0,high.eq,h.q.hX,high.w2,h.b0,t,h.q.hi,h.cz,l,h.q.hc,g,high.w5,sb1]
     ·rcases h.vCases with s2|⟨s2,s21,s22,s23,s24,s25⟩
      ·rcases step53 i (0) with sb3|sb3
       ·linarith only[g,high.eq,s03,ut,h.b0,lev,sb3,s2,h.cz,t,s02,l,h.q.hX,y,s0,sb1,h.q.hc,h.q.ha]
       ·rcases splitGap53 h.q.hp (by decide) (20) with sg4|sg4
        ·exfalso;linarith only[h.q.ha,lev,h.q.hv.2,lm,h.q.hv.1,h.q.he.2,sg4,hg]
        ·rcases splitGap53 (Int.emod_eq_zero_of_dvd h.hd) (by decide) (4) with sh5|sh5
         ·linarith only[sh5,y,h.q.hX,s2,ut,sg4,sb3,sb1,h.cz,h.b0,l,t,h.q.hc,high.eq,lm,s03,s0,g]
         ·rcases step53 p (213) with sp6|sp6
          ·linarith only[h.cz,lm,h.q.hv.1,sh5,h.q.hc,h.q.hX,l,s0,y,s03,h.b0,sp6,g,t,h.q.hv.2,ut,high.eq,h.q.he.2]
          ·rcases splitGap53 (Int.emod_eq_zero_of_dvd h.hd) (by decide) (5) with sh7|sh7
           ·linarith only[h.cz,h.q.ha,sh7,h.b0,h.q.hc,sb3,lm,h.q.he.2,sp6,ut,t,h.q.hX,s0,l,s2,y,high.eq,g]
           ·linarith only[g,s0,h.q.hX,sh7,h.q.he.2,h.q.ha,s2,t,y,lm,h.q.hv.2,h.cz,ut,high.eq,l,h.q.hc,h.b0,s03]
      ·linarith only[s21,high.eq,l,lev,h.pay.pole.1,s25,s03,h.q.hX,s2,y,t,h.q.hc,h.b0,h.cz,h.q.he.2,high.w2,g,h.q.hi]
    ·rcases h.vCases with s1|⟨s1,s11,s12,s13,s14,s15⟩
     ·rcases step53 e (0) with sb2|sb2
      ·exfalso;linarith only[h.q.hi,s01,s1,sb2]
      ·rcases splitGap53 h.q.hp (by decide) (20) with sg3|sg3
       ·exfalso;linarith only[hg,h.q.hv.1,sg3,lm,h.q.hv.2,h.q.he.2,lev,h.q.ha]
       ·rcases step53 a (0) with sp4|sp4
        ·rcases splitGap53 (Int.emod_eq_zero_of_dvd h.hd) (by decide) (4) with sh5|sh5
         ·linarith only[sh5,high.eq,h.q.hc,s03,sg3,l,sp4,g,t,h.q.hX,s1,s0,h.q.hi,y,h.cz,h.b0,sb2,ut]
         ·linarith only[l,h.q.hX,ut,y,g,s03,h.q.he.2,sh5,h.cz,h.b0,s1,s0,h.q.ha,s01,lm,t,h.q.hc,high.eq]
        ·rcases splitGap53 h.q.hp (by decide) (21) with sg5|sg5
         ·exfalso;linarith only[h.q.he.2,hg,s1,sp4,sg5,lev,lm,s01]
         ·linarith only[h.b0,t,h.q.he.2,ut,l,sg5,lm,s03,sp4,s0,s1,h.q.hX,high.eq,y,h.cz,g,s01,cm]
     ·exfalso;linarith only[h.q.hi,s11,high.w2,s02,h.q.he.2,s1]
    ·linarith only[h.q.hc,h.b0,h.q.hv.1,h.q.hv.2,l,h.q.hX,lev,t,um,lm,high.eq,h.pay.pole.1,h.q.he.1,h.cz,y,s03,s01,g]
    ·linarith only[h.cz,um,h.q.hv.1,h.q.hX,s01,lm,lev,t,h.q.hc,y,l,h.q.hv.2,s03,h.q.he.1,h.pay.pole.1,h.b0,g,high.eq]
   ·linarith only[um,h.cz,h.q.hv.1,h.q.ha,h.q.hL,cm,lev,ut,y,h.q.he.2,h.pay.floor,h.b0,g,h.q.hX,high.w2,t,h.pay.pos,h.q.hi]
  ·have y:=rest (by have:=h.q.hH;omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   have top:=hb2 g
   rcases top with s0x|⟨s0x,s0x2⟩|s0x
   ·linarith only[lm,h.q.hX,h.q.hi,h.q.hv.2,um,g,high.eq,h.q.hL,h.so,h.cz,h.q.ha,h.q.he.2,lev,h.pay.pos,h.b0,h.pay.pole.1,y,cg]
   ·linarith only[h.q.hK,h.q.hv.2,lev,h.b0,h.q.he.2,g,h.q.hX,h.q.ha,lm,um,h.cz,y,cg,h.pay.pos,h.q.hi,s0x2,h.pay.pole.1]
   ·linarith only[h.b0,h.q.hL,h.q.ha,h.q.hi,y,lm,h.q.he.2,av,high.w2,h.pay.pos,ut,h.cz,cm,h.so,h.q.hv.1,h.q.hX,lev,s0x]
  ·have y:=rest (by have:=h.q.hH;omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   have top:=hb3 g
   rcases top with s0x|⟨s0x,s0x2,s0x3⟩|s0x
   ·linarith only[h.q.he.2,h.q.hv.2,um,h.pay.pos,h.q.hL,h.so,lm,h.q.hX,cg,hg,y,hw,h.q.ha,lev,h.cz,h.q.hi,h.b0,h.pay.pole.1]
   ·linarith only[h.q.hi,lm,hw,h.q.hX,hg,h.q.he.2,h.b0,h.pay.pos,h.q.hv.2,h.pay.pole.1,cg,um,s0x2,h.cz,lev,h.so,h.q.ha,y]
   ·linarith only[h.cz,hg,h.pay.pos,hw,h.q.ha,um,h.q.hi,h.so,lev,h.q.he.2,h.q.hL,cg,h.q.hX,h.pay.pole.1,y,h.b0,h.q.hv.2,lm]
  ·have y:=rest (by have:=h.q.hH;omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   linarith only[h.q.hL,cg,h.so,h.q.hi,un,h.pay.pole.1,h.q.he.2,y,h.b0,av,h.cz,hw,h.q.hv.2,cm,h.q.hX,lm,h.pay.pos,lev]
