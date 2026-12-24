import ProximityPrize.SubmissionBinaryLower.PriceSiteF128y60
import ProximityPrize.SubmissionBinaryLower.PriceSiteF128y60


set_option Elab.async false
namespace ProximityPrize.SubmissionBinaryLower.B6430Wall1R.Point39
set_option autoImplicit false
set_option maxHeartbeats 42000000
set_option maxRecDepth 7200
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
theorem debitE64w00allxmov64eqc3:EvenRules53 64 ⟨969238889505,937442196928,-1059191413233,339463995010,393176813002,-701817938802,-431849872489,15507750263,131058937613,854887854323,11038743408,43082772575,200,0,0,0,0⟩:=by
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
     ·linarith only[h.q.hr,h.b0,un,A,s1,vb,h.q.hi,h.q.hc,s2,h.pay.pos,h.so,yn]
     ·rcases splitGap53 h.q.hp (by decide) 0 with s3|s3
      ·linarith only[h.pay.pos,h.so,s1,un,s3,A,s2,yn,h.q.hv.1,h.b0,h.q.hc,erz]
      ·linarith only[vb,t,h.so,s1,h.q.hi,un,A,az,s3,ay,h.pay.pos,h.q.hc,h.b0]
    ·linarith only[un,t,h.q.hv.1,s1,ay,h.so,A,h.q.hi,h.q.hc,h.pay.pos,h.bi,az,erz]
   ·obtain ⟨we,wr,ww,_⟩:=hz.hv vb
    linarith only[un,vb,h.so,ww,h.pay.pos,A,h.q.hi,h.b0,h.q.hc,wr,yn,we]
  ·linarith only[t,h.q.hc,h.q.hv.1,h.so,h.b0,rb,A,erz,h.pay.pos,h.q.he.2,h.q.hi,yn,lev]
  ·linarith only[un,h.q.hc,h.q.he.2,h.q.hv.2,h.pay.pos,t,A,h.q.hi,kwz,h.b0,yn,h.so,lev]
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
   ·linarith only[A,h.b0,h.q.he.1,rb,dt,yn,h.q.hr,h.so,h.pay.pos,h.q.hv.1,h.q.hi,h.q.hc,hg,lev]
   ·linarith only[yn,h.so,h.q.hc,h.q.hK,h.b0,rb,hg,h.q.he.2,vb,dt,vu,vt,ie,lev]
  ·rcases h.vCases with vb|⟨vb,va,vr,vk,vt,vu⟩
   ·linarith only[hg,h.so,h.q.hi,un,A,h.b0,hw,yn,h.q.hc,h.pay.pos,h.q.hr,vb,h.q.he.1,lev]
   ·linarith only[h.pay.pos,A,dt,h.q.hi,h.q.hc,vb,h.so,ie,yn,vr,hg,h.b0,un,lev]
  ·rcases h.vCases with vb|⟨vb,va,vr,vk,vt,vu⟩
   ·linarith only[h.q.hc,h.b0,h.q.he.1,h.q.hi,h.pay.pos,rb,yn,h.so,hg,A,dt,vb,hw,lev]
   ·linarith only[ie,h.pay.pos,vb,A,h.q.hi,h.so,h.b0,h.q.hc,hw,un,dt,hg,yn,lev]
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
  ·linarith only[h.q.ha,un,dt,A,hg,h.q.he.1,h.so,h.b0,h.q.hv.1,h.pay.pos,high.eq,h.q.hi,yn,h.q.hc,lev]
  ·rcases h.bucket hg with bucket|⟨bucket,cc⟩|⟨bucket,cc⟩|⟨bucket,cc⟩
   ·rcases h.vCases with vb|⟨vb,va,vr,vk,vt,vu⟩
    ·rcases h.mains60 high with ⟨pp0,pp1⟩|⟨pp0,pp1,pp2,pp3⟩|⟨pp0,pp1,pp2,pp3⟩|⟨pp0,pp1,pp2,pp3,pp4⟩|⟨pp0,pp1,pp2,pp3,pp4⟩
     ·linarith only[high.eq,dt,h.q.hc,lev,h.pay.floor,ie,ay,pp1,lm,h.q.he.1,un,bucket,vb,high.w5,h.bi]
     ·linarith only[h.q.hi,bucket,dt,pp3,vb,A,lm,h.bi,h.q.hc,pp1,un,ay,h.q.he.1,lev,high.eq]
     ·linarith only[pp1,A,dt,vb,h.q.hc,high.w5,bucket,ay,un,lm,pp3,h.q.hi,high.eq,h.bi,lev]
     ·linarith only[h.bi,h.q.he.1,vb,high.w5,h.q.hv.2,bucket,un,pp3,ay,high.eq,h.q.hc,A,lm,dt,lev]
     ·linarith only[A,lm,h.bi,vb,high.w5,un,high.eq,bucket,dt,pp3,h.q.hv.2,ay,h.q.he.1,h.q.hc,lev]
    ·rcases h.mains60 high with ⟨pp0,pp1⟩|⟨pp0,pp1,pp2,pp3⟩|⟨pp0,pp1,pp2,pp3⟩|⟨pp0,pp1,pp2,pp3,pp4⟩|⟨pp0,pp1,pp2,pp3,pp4⟩
     ·linarith only[pp0,vt]
     ·linarith only[A,vb,high.w2,pp3,va,h.q.hi,high.eq,un,bucket,yn,ie,dt,h.q.hc,lev,h.bi]
     ·linarith only[high.w2,va,pp2,h.q.hi,h.q.he.2,vb]
     ·linarith only[high.w2,ie,va,vb,pp1]
     ·linarith only[high.w2,va,vb,ie,pp1]
   ·rcases h.vCases with vb|⟨vb,va,vr,vk,vt,vu⟩
    ·linarith only[high.eq,cc,h.q.ha,h.pay.pos,dt,h.so,un,bucket,h.b0,yn,h.q.he.1,A,h.q.hi,lev,h.q.hv.1]
    ·linarith only[vb,ie,cc,dt,A,yn,bucket,h.so,high.eq,un,va,h.b0,h.pay.pos,lev,h.q.hi]
   ·rcases h.vCases with vb|⟨vb,va,vr,vk,vt,vu⟩
    ·linarith only[h.pay.pos,yn,bucket,h.q.hv.1,dt,un,ie,cm,h.q.ha,high.eq,hw,h.so,h.b0,A,lev]
    ·linarith only[hw,high.eq,dt,vb,h.b0,va,h.so,bucket,h.q.he.2,ie]
   ·rcases h.vCases with vb|⟨vb,va,vr,vk,vt,vu⟩
    ·linarith only[h.b0,h.so,hw,h.q.hv.2,h.q.hv.1,h.q.ha,high.eq,bucket,dt,lev]
    ·linarith only[dt,vb,h.q.he.2,h.b0,high.eq,hw,h.so,va,ie,lev,bucket]
  ·rcases h.bucket hg with bucket|⟨bucket,cc⟩|⟨bucket,cc⟩|⟨bucket,cc⟩
   ·rcases h.vCases with vb|⟨vb,va,vr,vk,vt,vu⟩
    ·linarith only[A,vb,un,h.q.hc,h.q.he.1,high.eq,high.w5,ay,high.w2,h.q.hv.2,bucket,h.bi,dt,lev,h.pay.floor]
    ·linarith only[bucket,va,un,h.pay.floor,vb,high.w2,A,ie,h.q.hc,yn,dt,high.eq,lev,h.bi,h.q.hi]
   ·rcases h.vCases with vb|⟨vb,va,vr,vk,vt,vu⟩
    ·linarith only[h.b0,high.w5,h.q.he.1,h.pay.pos,high.eq,un,high.w2,ay,cc,h.q.hv.1,h.q.hi,bucket,A,h.so,lev]
    ·linarith only[A,h.so,high.eq,h.q.hi,cc,yn,vb,ie,va,bucket,high.w2,h.b0,h.pay.pos,un,lev]
   ·rcases h.vCases with vb|⟨vb,va,vr,vk,vt,vu⟩
    ·linarith only[h.q.he.1,bucket,A,high.w2,h.so,yn,un,h.q.hv.1,h.b0,lm,high.eq,h.pay.pos,h.q.hi,cm,lev]
    ·linarith only[high.eq,bucket,high.w2,un,h.so,h.q.hi,h.b0,h.pay.pos,ie,va,vb,A,cm,yn,lev]
   ·rcases h.vCases with vb|⟨vb,va,vr,vk,vt,vu⟩
    ·linarith only[h.q.hv.1,h.so,A,h.q.hi,cm,h.b0,h.pay.pos,high.w2,un,h.q.he.1,cc,high.w5,high.eq,lev,ay]
    ·linarith only[high.w2,ie,cc,h.so,high.eq,yn,va,un,A,vb,h.b0,h.q.hi,h.pay.pos,cm,lev]
end ProximityPrize.SubmissionBinaryLower.B6430Wall1R.Point39
