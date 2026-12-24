import ProximityPrize.SubmissionBinaryLower.PriceSiteF128y60
import ProximityPrize.SubmissionBinaryLower.PriceSiteF128y60


set_option Elab.async false
namespace ProximityPrize.SubmissionBinaryLower.B6430Wall1R.Point39
set_option autoImplicit false
set_option maxHeartbeats 42000000
set_option maxRecDepth 7200
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
theorem debitE64w00allxmov64eqc2:EvenRules53 64 ⟨1184181004443,928264145002,-1091728305725,361261630288,380496300596,-141207506506,-439876912006,18040243252,137995893776,499733771835,10830704991,92191416436,200,0,0,0,0⟩:=by
 constructor
 ·intro k r e w a H c b v i p T u h lev hb0 hz cost
  have A:=h.pay.pole.1
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  norm_num[Level53] at lev
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ez,ezr,erz,kz,kwz,az,ar⟩:=h.noG hz
  change k-r+w=0∨H≤2*(k-r+w)∨2*(k-r+w)≤ -H at cost
  rcases cost with t|t|t
  ·rcases h.vCases with vb|⟨vb,va,vr,vk,vt,vu⟩
   ·rcases step53 e 0 with s1|s1
    ·rcases step53 w 0 with s2|s2
     ·linarith only[h.q.hr,un,h.so,s2,h.q.hi,A,h.bi,h.pay.pos,vb,s1,h.q.hc,yn]
     ·rcases splitGap53 h.q.hp (by decide) 0 with s3|s3
      ·linarith only[A,h.pay.pos,h.q.hv.1,h.so,un,s2,s3,yn,h.q.hc,h.bi,h.q.he.1,erz]
      ·linarith only[h.q.hi,vb,az,A,t,h.so,s3,h.q.he.1,h.bi,un,ay,h.pay.pos,h.q.hc]
    ·linarith only[h.q.hc,h.q.hi,h.so,s1,yn,h.q.hv.1,un,A,t,h.bi,h.pay.pos,erz]
   ·obtain ⟨we,wr,ww,_⟩:=hz.hv vb
    linarith only[h.so,ww,h.q.hc,un,h.q.hi,h.bi,A,vb,yn,h.pay.pos,wr,we]
  ·linarith only[h.so,A,rb,t,ay,h.q.hc,erz,h.q.he.1,h.q.hv.1,h.pay.pos,h.bi,az,h.q.hv.2,lev]
  ·linarith only[h.q.he.2,h.q.hv.2,kwz,h.q.hc,yn,h.q.hi,un,A,h.b0,h.pay.pos,t,h.so,lev]
 ·intro k r e w a H G c b v i p T u h lev hb0 hg ie hw
  have A:=h.pay.pole.1
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  norm_num[Level53] at lev
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have splitD:2*(k-r+w)≤ -H ∨ 2*(k-r+w)=0 ∨ H≤2*(k-r+w):=by
   have a0:=splitMultiple53 hb0 (by have:=h.q.hH;omega) 0
   have a1:=splitMultiple53 hb0 (by have:=h.q.hH;omega) (-1)
   omega
  rcases splitD with dt|dt|dt
  ·rcases h.vCases with vb|⟨vb,va,vr,vk,vt,vu⟩
   ·linarith only[um,h.q.hv.1,rb,dt,h.so,A,h.q.he.1,yn,h.q.hK,h.b0,h.q.hv.2,h.q.hc,hg,lev]
   ·linarith only[ie,A,yn,hg,h.q.he.2,vu,h.b0,h.q.hc,vb,dt,rb,h.so,h.q.hK,lev]
  ·rcases h.vCases with vb|⟨vb,va,vr,vk,vt,vu⟩
   ·linarith only[hg,A,hw,un,yn,h.q.hr,h.pay.pos,h.bi,h.q.hi,h.q.hc,vb,h.q.he.1,h.so,lev]
   ·linarith only[h.pay.pos,hg,h.q.hi,yn,dt,vb,ie,h.so,un,h.q.hc,A,vr,h.b0,lev]
  ·rcases h.vCases with vb|⟨vb,va,vr,vk,vt,vu⟩
   ·linarith only[h.q.he.1,h.pay.pos,hg,h.q.hc,un,yn,A,h.q.hi,vb,h.so,dt,hw,h.bi,lev]
   ·linarith only[h.so,h.q.hc,h.pay.pos,ie,hg,A,h.q.hi,yn,h.bi,dt,un,hw,vb,lev]
 ·intro k r e w a H G c b v i p T u h lev hb0 high
  have A:=h.pay.pole.1
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  norm_num[Level53] at lev
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have hg:=high.hi
  have ie:=high.src
  obtain ⟨lm,la,lb⟩:=h.peak high
  have hw:r+1≤w:=high.hw
  rcases evenDelta53 h.q.hH hb0 with dt|dt|dt
  ·rcases h.mains60 high with ⟨pp0,pp1⟩|⟨pp0,pp1,pp2,pp3⟩|⟨pp0,pp1,pp2,pp3⟩|⟨pp0,pp1,pp2,pp3,pp4⟩|⟨pp0,pp1,pp2,pp3,pp4⟩
   ·rcases splitGap53 h.q.hp (by decide) (25) with cut0|cut0
    ·linarith only[high.eq,h.q.hc,h.q.ha,lev,yn,h.so,h.q.hv.1,dt,la,pp0,h.pay.pos,h.b0,cut0,un,hg]
    ·linarith only[dt,h.q.he.1,ay,ie,un,pp0,h.q.hi,h.so,cm,cut0,h.q.hc,h.b0,lev,high.eq,h.pay.pos]
   ·rcases splitGap53 h.q.hp (by decide) (25) with cut0|cut0
    ·linarith only[h.q.hv.1,h.so,h.b0,lev,A,un,dt,h.q.hc,la,high.eq,cut0,h.pay.pos,hg,yn,h.q.ha]
    ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (0) with cut1|cut1
     ·rcases step53 k (38) with cut2|cut2
      ·linarith only[high.eq,h.so,h.q.hc,cm,h.pay.pos,ay,un,h.q.he.1,cut0,cut2,lev,h.q.hv.1,h.b0,A,cut1]
      ·rcases step53 e (0) with cut3|cut3
       ·linarith only[lev,ay,cut1,h.q.hi,ie,h.pay.pos,A,un,high.eq,h.bi,cut3,dt,h.q.hc,cm,cut2]
       ·linarith only[high.eq,yn,un,h.limit,dt,h.q.hc,h.so,cut0,A,lev,h.b0,h.q.hv.2,cut3,h.pay.pos,h.q.hi]
     ·rcases splitGap53 h.q.hp (by decide) (26) with cut2|cut2
      ·linarith only[h.q.hv.1,A,cut2,cut1,dt,h.b0,lev,hg,high.eq,ya,h.so,un,h.pay.pos,h.q.hi,h.q.hc]
      ·linarith only[cut2,high.eq,h.q.hi,h.q.hc,h.b0,un,h.limit,h.pay.pos,dt,ie,h.so,h.q.he.1,A,cut1,lev]
   ·linarith only[hg,h.q.hv.1,h.b0,h.pay.floor,h.q.hv.2,yn,h.so,h.q.hc,h.q.he.2,high.eq,un,dt,A,lev,pp2]
   ·linarith only[h.q.hv.1,pp3,h.q.ha,hg,high.eq,h.b0,A,pp1,dt,un,h.q.hc,ay,ie,h.so,lev]
   ·linarith only[high.eq,h.so,pp1,un,pp3,ie,h.b0,h.q.hv.1,ay,A,hg,dt,h.q.ha,h.q.hc,lev]
  ·rcases h.bucket hg with bucket|⟨bucket,cc⟩|⟨bucket,cc⟩|⟨bucket,cc⟩
   ·rcases h.vCases with vb|⟨vb,va,vr,vk,vt,vu⟩
    ·rcases h.mains60 high with ⟨pp0,pp1⟩|⟨pp0,pp1,pp2,pp3⟩|⟨pp0,pp1,pp2,pp3⟩|⟨pp0,pp1,pp2,pp3,pp4⟩|⟨pp0,pp1,pp2,pp3,pp4⟩
     ·linarith only[ay,h.q.he.1,dt,high.w2,lev,high.eq,pp1,bucket,h.pay.pos,high.w5,vb,h.q.hv.2,h.q.hc,h.bi,un]
     ·linarith only[h.bi,pp3,dt,h.q.he.1,high.eq,A,h.q.hc,yn,un,bucket,h.q.hi,vb,lev,pp1,lm]
     ·rcases splitGap53 h.q.hp (by decide) (24) with cut0|cut0
      ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (4) with cut1|cut1
       ·rcases splitGap53 h.q.hp (by decide) (23) with cut2|cut2
        ·linarith only[high.w5,ay,A,high.eq,h.q.hi,cut2,h.bi,un,dt,pp1,bucket,pp3,h.q.hc,vb,lev]
        ·linarith only[h.q.hi,h.q.hc,A,un,vb,high.eq,pp1,pp3,ay,cut2,lev,cut1,dt,h.bi,bucket]
       ·rcases step53 e (0) with cut2|cut2
        ·linarith only[pp1,h.q.hi,vb,cut2]
        ·linarith only[cut2,vb,pp1,A,bucket,ay,lev,cut0,h.q.hc,dt,pp3,high.eq,h.bi,high.w5,un]
      ·rcases splitGap53 h.q.hp (by decide) (25) with cut1|cut1
       ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (6) with cut2|cut2
        ·linarith only[ay,bucket,dt,pp1,lev,h.bi,cut2,h.q.hi,vb,pp3,h.q.hc,A,high.eq,cut0,un]
        ·rcases step53 e (0) with cut3|cut3
         ·linarith only[ya,cut3,ie,cut1,high.eq,cut2,lev,h.q.hv.1,hg,high.w5]
         ·linarith only[bucket,h.q.hc,h.bi,ay,vb,dt,cut3,pp1,pp3,high.eq,cut1,lev,un,high.w5,A]
       ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (8) with cut2|cut2
        ·linarith only[h.bi,pp1,lev,h.q.hc,A,cut1,cut2,pp3,dt,un,bucket,vb,h.q.hi,ay,high.eq]
        ·linarith only[cut1,A,h.q.hc,h.bi,un,high.eq,pp1,vb,h.pay.floor,h.q.hi,cut2,dt,high.w5,bucket,lev]
     ·linarith only[h.q.hc,un,h.q.hv.2,bucket,h.bi,h.q.he.1,vb,pp3,lm,A,high.w5,high.eq,dt,ay,lev]
     ·linarith only[h.bi,vb,bucket,h.q.hc,un,h.q.hv.2,high.eq,dt,high.w5,pp3,A,lm,ay,h.q.he.1,lev]
    ·rcases h.mains60 high with ⟨pp0,pp1⟩|⟨pp0,pp1,pp2,pp3⟩|⟨pp0,pp1,pp2,pp3⟩|⟨pp0,pp1,pp2,pp3,pp4⟩|⟨pp0,pp1,pp2,pp3,pp4⟩
     ·linarith only[pp0,vt]
     ·linarith only[h.q.hi,bucket,yn,h.bi,vb,high.w2,un,high.eq,h.q.hc,ie,lev,dt,A,pp3,va]
     ·linarith only[h.q.he.2,h.q.hi,pp2,high.w2,va,vb]
     ·linarith only[ie,high.w2,pp1,va,vb]
     ·linarith only[vb,ie,pp1,va,high.w2]
   ·rcases h.vCases with vb|⟨vb,va,vr,vk,vt,vu⟩
    ·linarith only[h.q.ha,h.q.hv.1,h.so,h.q.hi,un,A,dt,cc,high.eq,h.pay.pos,yn,h.b0,h.q.he.1,bucket,lev]
    ·linarith only[cc,h.so,dt,h.pay.pos,high.eq,ie,va,h.q.hi,h.b0,bucket,un,A,vb,yn,lev]
   ·rcases h.vCases with vb|⟨vb,va,vr,vk,vt,vu⟩
    ·linarith only[dt,h.q.ha,cm,un,A,h.pay.pos,h.b0,ie,yn,bucket,h.so,high.eq,h.q.hv.1,hw,lev]
    ·linarith only[high.eq,hw,vb,ie,dt,h.so,bucket,h.q.he.2,h.b0,va]
   ·rcases h.vCases with vb|⟨vb,va,vr,vk,vt,vu⟩
    ·linarith only[h.b0,h.q.ha,high.eq,hw,h.so,h.q.hv.2,h.q.hv.1,bucket,dt,lev]
    ·linarith only[bucket,ie,va,h.b0,h.so,dt,high.eq,h.q.he.2,hw,vb,lev]
  ·rcases h.bucket hg with bucket|⟨bucket,cc⟩|⟨bucket,cc⟩|⟨bucket,cc⟩
   ·rcases h.vCases with vb|⟨vb,va,vr,vk,vt,vu⟩
    ·linarith only[A,h.q.hv.2,un,high.eq,h.q.hc,h.pay.floor,ay,bucket,h.q.he.1,vb,high.w5,high.w2,dt,h.bi,lev]
    ·linarith only[A,h.pay.floor,va,h.q.hi,high.eq,yn,vb,un,high.w2,bucket,h.q.hc,ie,dt,h.bi,lev]
   ·rcases h.vCases with vb|⟨vb,va,vr,vk,vt,vu⟩
    ·linarith only[ay,high.w2,high.eq,h.bi,cc,A,high.w5,h.q.hv.1,h.pay.pos,bucket,h.q.hi,h.q.he.1,h.so,un,lev]
    ·linarith only[h.so,A,yn,ie,high.eq,h.bi,un,h.q.hi,vb,cc,high.w2,va,h.pay.pos,bucket,lev]
   ·rcases h.vCases with vb|⟨vb,va,vr,vk,vt,vu⟩
    ·linarith only[lm,bucket,h.bi,h.q.hi,h.q.hv.1,un,yn,h.pay.pos,high.w2,cm,A,h.so,h.q.he.1,lev,high.eq]
    ·linarith only[un,h.bi,h.pay.pos,cm,ie,h.q.hi,h.so,yn,va,vb,high.w2,A,bucket,high.eq,lev]
   ·rcases h.vCases with vb|⟨vb,va,vr,vk,vt,vu⟩
    ·linarith only[high.w2,cm,cc,high.w5,h.q.hi,h.pay.pos,ay,un,h.q.hv.1,h.q.he.1,high.eq,A,h.bi,lev,h.so]
    ·linarith only[va,cc,h.q.hi,ie,high.eq,vb,cm,h.bi,h.so,yn,h.pay.pos,high.w2,un,A,lev]
end ProximityPrize.SubmissionBinaryLower.B6430Wall1R.Point39
