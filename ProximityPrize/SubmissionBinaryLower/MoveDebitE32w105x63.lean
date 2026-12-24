import ProximityPrize.SubmissionBinaryLower.PriceSiteF128y60
import ProximityPrize.SubmissionBinaryLower.PriceSiteF128y60


set_option Elab.async false
namespace ProximityPrize.SubmissionBinaryLower.B6430Wall1R.Point39
set_option autoImplicit false
set_option maxHeartbeats 42000000
set_option maxRecDepth 7200
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
theorem debitE32w105x:EvenRules53 32 ⟨3032392071555,535220583755,-4999999999980,1478671168409,1243470055213,-2567015799293,-1553720901706,155125423228,284993856215,0,17394935519,30,104776357104,0,0,0,0⟩:=by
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
     ·linarith only[yn,h.bi,A,vb,h.so,t,un,s1,h.pay.pos,h.q.hc,s2,h.q.hr]
     ·rcases splitGap53 h.q.hp (by decide) 0 with s3|s3
      ·linarith only[t,yn,un,h.q.hc,h.q.hv.1,h.q.hv.2,h.pay.pos,s3,s2,A,h.so,s1]
      ·linarith only[h.pay.pos,h.bi,h.q.hc,A,az,s3,h.so,s1,un,ay,h.q.hv.1,h.q.hv.2,t]
    ·linarith only[h.so,h.q.hv.1,h.pay.pos,az,ay,s1,h.q.hc,t,un,A,h.bi,erz,ez]
   ·obtain ⟨we,wr,ww,_⟩:=hz.hv vb
    linarith only[wr,yn,h.pay.pos,we,A,un,h.bi,vb,ww,h.q.hv.2,h.so,h.q.hc]
  ·linarith only[t,h.q.he.2,erz,yn,h.q.hv.1,h.so,h.q.hc,h.q.hv.2,A,h.bi,lev,rb,um]
  ·linarith only[kwz,yn,h.q.he.2,A,h.pay.pos,h.q.hc,un,h.so,h.q.hv.1,t,h.q.hv.2,h.bi,lev]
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
   ·linarith only[h.q.hv.2,dt,hg,re,h.q.hc,h.bi,h.so,h.q.hv.1,yn,um,rb,h.q.he.2,A,lev]
   ·linarith only[vb,yn,h.q.hc,vu,A,hg,h.bi,h.q.hv.2,h.q.hK,h.so,rb,dt,h.q.he.2,lev]
  ·rcases h.vCases with vb|⟨vb,va,vr,vk,vt,vu⟩
   ·linarith only[un,yn,h.pay.pos,h.q.he.2,h.bi,hg,re,h.q.hc,h.q.hv.1,h.so,dt,A,h.q.hv.2,lev]
   ·linarith only[vr,h.pay.pos,un,h.q.hv.2,dt,h.q.hc,A,hg,yn,h.so,h.q.he.2,vb,h.bi,lev]
  ·rcases h.vCases with vb|⟨vb,va,vr,vk,vt,vu⟩
   ·linarith only[h.q.hv.2,yn,dt,A,h.q.hv.1,hg,rb,h.so,um,h.q.he.2,hw,h.bi,h.q.hc,lev]
   ·linarith only[h.bi,h.q.he.2,rb,vb,hw,h.q.hc,A,dt,hg,vu,h.q.hv.2,h.so,yn,lev]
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
  ·linarith only[h.q.hv.1,h.pay.pos,high.eq,h.q.hv.2,yn,A,h.q.he.2,h.bi,hg,h.so,dt,la,un,h.q.hc,lev]
  ·rcases h.bucket hg with bucket|⟨bucket,cc⟩|⟨bucket,cc⟩|⟨bucket,cc⟩
   ·rcases h.vCases with vb|⟨vb,va,vr,vk,vt,vu⟩
    ·rcases h.mains60 high with ⟨pp0,pp1⟩|⟨pp0,pp1,pp2,pp3⟩|⟨pp0,pp1,pp2,pp3⟩|⟨pp0,pp1,pp2,pp3,pp4⟩|⟨pp0,pp1,pp2,pp3,pp4⟩
     ·linarith only[h.pay.pos,h.bi,high.w2,bucket,h.q.hv.1,h.q.hv.2,lev,un,high.eq,h.q.hc,dt,high.w5,ay,h.q.he.2,pp1]
     ·linarith only[un,high.eq,h.bi,lm,h.q.ha,A,yn,pp1,pp3,bucket,dt,h.q.hc,vb,h.q.he.2,lev]
     ·linarith only[un,high.eq,h.q.he.2,lm,high.w5,dt,pp1,h.bi,h.q.hc,pp3,ay,bucket,vb,lev,A]
     ·linarith only[h.bi,lm,pp3,bucket,high.eq,h.so,A,dt,h.q.hc,un,ay,h.q.hv.2,h.q.he.2,vb,lev]
     ·linarith only[h.q.hv.2,A,lm,bucket,high.eq,ay,un,h.q.he.2,h.so,h.q.hc,h.bi,vb,dt,pp3,lev]
    ·linarith only[A,h.q.hv.2,h.bi,high.w2,high.eq,dt,h.pay.floor,h.q.he.2,bucket,va,yn,un,vb,h.q.hc,lev]
   ·rcases h.vCases with vb|⟨vb,va,vr,vk,vt,vu⟩
    ·linarith only[cc,h.q.hv.2,h.bi,yn,h.pay.pos,dt,h.q.he.2,h.q.hv.1,A,h.q.ha,h.so,bucket,un,high.eq,lev]
    ·linarith only[A,yn,vb,bucket,dt,un,h.bi,high.eq,cc,va,h.pay.pos,h.so,h.q.hv.2,h.q.he.2,lev]
   ·rcases h.vCases with vb|⟨vb,va,vr,vk,vt,vu⟩
    ·linarith only[bucket,dt,h.bi,cm,A,h.so,high.eq,yn,h.q.hv.1,un,h.q.he.2,h.pay.pos,h.q.ha,lev,h.q.hv.2]
    ·linarith only[ie,dt,hw,va,vb,bucket,h.so,high.eq,h.b0,h.q.he.2]
   ·rcases h.vCases with vb|⟨vb,va,vr,vk,vt,vu⟩
    ·linarith only[h.b0,high.eq,h.q.ha,h.q.hv.1,bucket,hw,h.so,dt,lev,h.q.hv.2]
    ·linarith only[h.b0,h.so,va,high.eq,ie,h.q.he.2,bucket,vb,dt,hw,lev]
  ·rcases h.bucket hg with bucket|⟨bucket,cc⟩|⟨bucket,cc⟩|⟨bucket,cc⟩
   ·rcases h.vCases with vb|⟨vb,va,vr,vk,vt,vu⟩
    ·linarith only[dt,high.eq,ay,h.q.hv.2,h.q.he.2,A,h.q.hv.1,bucket,h.pay.floor,un,h.bi,high.w2,high.w5,h.q.hc,lev]
    ·linarith only[yn,un,high.w2,h.q.hc,h.q.he.2,h.pay.floor,h.q.hv.2,vb,A,dt,h.bi,high.eq,va,bucket,lev]
   ·rcases h.vCases with vb|⟨vb,va,vr,vk,vt,vu⟩
    ·linarith only[h.pay.pos,h.q.hv.2,A,un,h.bi,h.so,ay,cc,high.eq,bucket,high.w2,h.q.hv.1,yn,lev,h.q.he.2]
    ·linarith only[vb,h.pay.pos,h.so,A,high.eq,bucket,h.q.hv.2,high.w2,h.bi,un,va,cc,h.q.he.2,yn,lev]
   ·rcases h.vCases with vb|⟨vb,va,vr,vk,vt,vu⟩
    ·rcases h.mains60 high with ⟨pp0,pp1⟩|⟨pp0,pp1,pp2,pp3⟩|⟨pp0,pp1,pp2,pp3⟩|⟨pp0,pp1,pp2,pp3,pp4⟩|⟨pp0,pp1,pp2,pp3,pp4⟩
     ·linarith only[vb,h.so,cm,lm,pp0,h.q.hv.2,yn,h.q.he.2,h.bi,h.pay.pos,lev,h.q.ha,bucket,high.eq,un]
     ·linarith only[h.bi,cm,yn,la,A,bucket,high.eq,h.q.hv.2,h.q.he.2,vb,un,h.pay.pos,h.so,pp1,lev]
     ·linarith only[yn,lm,bucket,h.so,un,la,cm,h.bi,pp1,high.eq,h.q.he.2,h.pay.pos,vb,A,lev]
     ·linarith only[A,cm,h.so,un,h.q.hv.1,pp1,high.eq,h.q.hv.2,ay,bucket,lm,h.pay.pos,h.bi,h.q.he.2,lev]
     ·linarith only[high.eq,cm,h.q.he.2,bucket,h.q.hv.1,h.so,ay,lm,h.q.hv.2,h.pay.pos,A,h.bi,un,pp1,lev]
    ·linarith only[A,high.w2,high.eq,h.q.hv.2,vb,h.pay.pos,h.so,un,bucket,va,h.bi,yn,h.q.he.2,lev,cm]
   ·rcases h.vCases with vb|⟨vb,va,vr,vk,vt,vu⟩
    ·linarith only[h.q.hv.1,h.q.hv.2,yn,A,ay,high.eq,cm,h.pay.pos,h.so,h.bi,un,h.q.he.2,high.w2,cc,lev]
    ·linarith only[vb,high.w2,h.bi,un,h.q.he.2,high.eq,h.q.hv.2,cc,yn,va,h.so,h.pay.pos,cm,A,lev]
end ProximityPrize.SubmissionBinaryLower.B6430Wall1R.Point39
