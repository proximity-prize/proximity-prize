import ProximityPrize.SubmissionBinaryLower.PriceSiteF128y60
import ProximityPrize.SubmissionBinaryLower.PriceSiteF128y60


set_option Elab.async false
namespace ProximityPrize.SubmissionBinaryLower.B6430Wall1R.Point39
set_option autoImplicit false
set_option maxHeartbeats 42000000
set_option maxRecDepth 7200
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
theorem debitE64w00allxmov64eqc5:EvenRules53 64 ⟨5000000002560,5000000002560,-4999999999980,2180696856157,1991899613971,-4020448477087,-2400433252710,256385646762,586757059377,0,21476804149,30,45342793115,0,0,0,0⟩:=by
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
     ·linarith only[h.pay.pos,s1,h.b0,ut,A,h.so,vb,s2,h.q.hr,h.q.hi,h.q.hc,yn]
     ·rcases splitGap53 h.q.hp (by decide) 0 with s3|s3
      ·linarith only[um,h.q.hv.1,h.so,s2,h.pay.pos,yn,re,s1,A,h.b0,h.q.hc,erz]
      ·linarith only[h.q.hi,s1,s3,h.so,h.q.hv.1,um,az,t,A,ay,h.q.hc,h.b0,h.pay.pos]
    ·rcases h.zeros60 with ⟨pp0,pp1⟩|⟨pp0,pp1⟩|⟨pp0,pp1,pp2,pp3⟩|⟨pp0,pp1,pp2,pp3⟩|⟨pp0,pp1,pp2,pp3⟩|⟨pp0,pp1,pp2,pp3⟩|⟨pp0,pp1,pp2,pp3⟩
     ·linarith only[az,t,ez,h.b0,pp1,h.q.hc,h.q.hv.1,pp0,h.so,erz,un,yn,s1]
     ·linarith only[A,yn,t,s1,h.q.hi,erz,ut,h.q.hv.1,pp1,ay,h.pay.pos,h.q.hc]
     ·linarith only[ay,h.q.hv.1,pp2,ut,h.q.hi,h.pay.pos,A,h.q.hc,t,s1,erz,az]
     ·linarith only[h.q.hc,h.q.hi,ut,A,t,erz,pp2,ay,h.q.hv.1,az,h.pay.pos,s1]
     ·linarith only[t,pp2,h.q.hv.1,h.q.hi,A,erz,h.pay.pos,az,ut,ay,h.q.hc,s1]
     ·linarith only[A,ut,pp3,pp1,h.so,h.b0,t,s1,h.q.hv.1,h.q.hi,h.q.hc,erz,ay]
     ·linarith only[ut,t,h.q.hc,s1,pp1,h.so,ay,erz,pp3,h.q.hv.1,A,h.q.hv.2,h.b0]
   ·obtain ⟨we,wr,ww,_⟩:=hz.hv vb
    linarith only[h.b0,h.q.hc,we,vb,ww,h.pay.pos,h.q.hi,h.so,yn,vu,wr,A]
  ·linarith only[h.q.hc,h.q.hv.1,yn,t,A,h.b0,h.q.hv.2,lev,h.so,rb,um,h.q.he.2,erz]
  ·linarith only[h.q.he.2,um,h.q.hr,h.q.hc,h.pay.pos,h.so,yn,h.b0,A,t,lev,kwz,h.q.hv.1]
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
   ·linarith only[dt,re,A,rb,h.q.hv.2,yn,h.q.he.2,h.b0,hg,h.q.hv.1,h.q.hc,h.so,um,lev]
   ·linarith only[h.b0,hg,vb,vu,A,h.q.hv.2,yn,h.q.hc,rb,dt,h.so,h.q.he.2,h.q.hK,lev]
  ·rcases h.vCases with vb|⟨vb,va,vr,vk,vt,vu⟩
   ·linarith only[h.q.he.2,h.q.hi,re,ue,hg,yn,h.q.hc,A,h.so,dt,h.b0,h.q.hv.1,h.pay.pos,lev]
   ·linarith only[h.q.hc,vu,h.pay.pos,h.q.he.2,h.q.hi,h.b0,h.so,vr,vb,yn,dt,hg,A,lev]
  ·rcases h.vCases with vb|⟨vb,va,vr,vk,vt,vu⟩
   ·linarith only[h.so,h.q.he.2,dt,h.q.hc,hg,rb,yn,hw,h.b0,um,vb,A,h.q.hv.2,lev]
   ·linarith only[h.q.he.2,h.so,dt,vu,hw,rb,h.q.hc,A,yn,h.q.hv.2,h.b0,hg,vb,lev]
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
  ·linarith only[A,h.q.hv.1,dt,hg,h.q.he.2,h.q.hv.2,h.q.ha,h.so,yn,h.pay.pos,ut,h.q.hc,high.eq,h.b0,lev]
  ·rcases h.bucket hg with bucket|⟨bucket,cc⟩|⟨bucket,cc⟩|⟨bucket,cc⟩
   ·rcases h.vCases with vb|⟨vb,va,vr,vk,vt,vu⟩
    ·rcases h.mains60 high with ⟨pp0,pp1⟩|⟨pp0,pp1,pp2,pp3⟩|⟨pp0,pp1,pp2,pp3⟩|⟨pp0,pp1,pp2,pp3,pp4⟩|⟨pp0,pp1,pp2,pp3,pp4⟩
     ·linarith only[dt,vb,h.q.hc,ay,bucket,h.q.hv.2,high.eq,un,lev,high.w2,h.q.he.2,pp0,high.w5,pp1]
     ·linarith only[h.q.hc,bucket,ut,high.w5,dt,vb,pp3,lm,A,h.q.he.2,lev,high.eq,h.q.hv.2,ay]
     ·linarith only[A,vb,ut,ay,h.q.hc,pp3,bucket,pp1,dt,h.q.he.2,high.eq,high.w5,lev,lm]
     ·linarith only[h.so,ay,bucket,high.eq,A,lm,h.b0,h.q.hv.2,h.q.hc,vb,um,dt,h.q.he.2,lev,pp3]
     ·linarith only[A,h.q.he.2,ay,h.q.hv.2,pp3,h.q.hc,um,lm,vb,h.so,dt,bucket,high.eq,lev,h.b0]
    ·linarith only[yn,h.q.hi,vb,bucket,h.pay.floor,high.w2,A,dt,vu,h.q.hc,h.q.he.2,high.eq,lev,va]
   ·rcases h.vCases with vb|⟨vb,va,vr,vk,vt,vu⟩
    ·linarith only[high.eq,A,bucket,h.b0,h.pay.pos,h.so,dt,h.q.ha,um,h.q.hr,h.q.hv.1,h.q.he.2,cc,lev,yn]
    ·linarith only[h.pay.pos,va,h.so,vr,h.q.he.2,vb,h.b0,A,bucket,high.eq,cc,dt,yn,vu,lev]
   ·rcases h.vCases with vb|⟨vb,va,vr,vk,vt,vu⟩
    ·linarith only[bucket,h.q.he.2,dt,cm,h.so,h.pay.pos,high.eq,h.b0,yn,A,h.q.ha,h.q.hr,h.q.hv.1,um,lev]
    ·linarith only[h.q.he.2,va,dt,vb,ie,h.b0,high.eq,h.so,bucket,hw]
   ·rcases h.vCases with vb|⟨vb,va,vr,vk,vt,vu⟩
    ·linarith only[bucket,h.b0,hw,dt,h.q.hv.1,h.so,high.eq,h.q.ha,h.q.hv.2,lev]
    ·linarith only[high.eq,h.b0,h.q.he.2,ie,dt,vb,bucket,hw,va,lev,h.so]
  ·rcases h.bucket hg with bucket|⟨bucket,cc⟩|⟨bucket,cc⟩|⟨bucket,cc⟩
   ·rcases h.vCases with vb|⟨vb,va,vr,vk,vt,vu⟩
    ·linarith only[h.q.hc,h.q.he.2,high.w2,dt,bucket,high.eq,ut,vb,h.pay.floor,high.w5,A,h.q.hv.2,yn,lev]
    ·linarith only[high.eq,vb,h.q.hc,va,h.q.hi,h.q.he.2,dt,A,vu,yn,high.w2,h.pay.floor,bucket,lev]
   ·rcases h.vCases with vb|⟨vb,va,vr,vk,vt,vu⟩
    ·linarith only[ut,A,h.pay.pos,high.eq,high.w2,h.q.he.2,ay,h.so,bucket,yn,h.b0,h.q.hi,h.q.hv.1,cc,lev]
    ·linarith only[cc,vb,bucket,vu,A,va,high.eq,h.b0,h.pay.pos,high.w2,h.q.he.2,yn,h.so,h.q.hi,lev]
   ·rcases h.vCases with vb|⟨vb,va,vr,vk,vt,vu⟩
    ·linarith only[cm,lm,high.eq,h.b0,la,bucket,ut,h.q.ha,yn,h.pay.pos,h.so,vb,h.q.he.2,A,lev]
    ·linarith only[h.so,vb,h.b0,h.q.he.2,bucket,yn,high.w2,vu,A,h.pay.pos,high.eq,h.q.hi,cm,va,lev]
   ·rcases h.vCases with vb|⟨vb,va,vr,vk,vt,vu⟩
    ·linarith only[high.w2,ut,A,h.pay.pos,h.q.hi,h.q.hv.1,h.so,cm,high.eq,ay,cc,h.q.he.2,h.b0,yn,lev]
    ·linarith only[vb,yn,high.w2,high.eq,cm,cc,h.pay.pos,va,h.q.he.2,h.so,vu,h.q.hi,A,h.b0,lev]
end ProximityPrize.SubmissionBinaryLower.B6430Wall1R.Point39
