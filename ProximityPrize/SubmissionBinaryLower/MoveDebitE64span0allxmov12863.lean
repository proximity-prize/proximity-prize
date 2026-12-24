import ProximityPrize.SubmissionBinaryLower.PriceSiteF128y60
import ProximityPrize.SubmissionBinaryLower.PriceSiteF128y60


set_option Elab.async false
namespace ProximityPrize.SubmissionBinaryLower.B6430Wall1R.Point39
set_option autoImplicit false
set_option maxHeartbeats 42000000
set_option maxRecDepth 7200
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
theorem debitE64span0allxmov128 {P:ℤ} (hp:128≤P):EvenRules53 P ⟨325642831332,238488165406,-273736378931,131519721729,96272435827,-44124866317,-129941484398,0,32090811888,12034054456,0,30,200,0,0,0,0⟩:=by
 constructor
 ·intro k r e w a H c b v i p T u h lev hb0 hz cost
  have A:=h.pay.pole.1
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have lev:128≤H:=by unfold Level53 at lev;split at lev<;>omega
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ez,ezr,erz,kz,kwz,az,ar⟩:=h.noG hz
  change k-r+w=0∨H≤2*(k-r+w)∨2*(k-r+w)≤ -H at cost
  rcases cost with t|t|t
  ·rcases h.vCases with vb|⟨vb,va,vr,vk,vt,vu⟩
   ·rcases step53 e 0 with s1|s1
    ·rcases step53 w 0 with s2|s2
     ·linarith only[h.q.hc,h.q.hi,A,h.so,h.bi,un,vb,s2,s1,h.q.hr]
     ·rcases splitGap53 h.q.hp (by decide) 0 with s3|s3
      ·linarith only[h.bi,h.so,erz,h.q.hv.1,A,h.q.he.1,s3,un,h.q.hc,s2]
      ·linarith only[h.q.hi,h.so,A,h.bi,s3,t,h.q.hv.1,un,h.q.hc,h.q.he.1]
    ·linarith only[t,h.so,erz,h.bi,un,s1,h.b0,A,h.q.hv.1,h.q.hc]
   ·obtain ⟨we,wr,ww,_⟩:=hz.hv vb
    linarith only[ww,h.so,h.bi,vb,we,h.q.hc,un,A,h.q.hi,wr]
  ·linarith only[erz,h.q.hv.1,t,h.bi,h.q.hc,h.so,lev,A,h.q.he.1,un,h.b0]
  ·linarith only[h.q.he.2,t,A,kwz,h.q.hv.1,un,h.so,h.bi,h.q.hc,h.q.hi,lev]
 ·intro k r e w a H G c b v i p T u h lev hb0 hg ie hw
  have A:=h.pay.pole.1
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have lev:128≤H:=by unfold Level53 at lev;split at lev<;>omega
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have splitD:2*(k-r+w)≤ -H ∨ 2*(k-r+w)=0 ∨ H≤2*(k-r+w):=by
   have a0:=splitMultiple53 hb0 (by have:=h.q.hH;omega) 0
   have a1:=splitMultiple53 hb0 (by have:=h.q.hH;omega) (-1)
   omega
  rcases splitD with dt|dt|dt
  ·rcases h.vCases with vb|⟨vb,va,vr,vk,vt,vu⟩
   ·linarith only[h.q.he.2,hg,h.so,h.q.hc,A,h.q.hv.1,h.q.hr,h.bi,h.q.hi,dt,un,lev]
   ·linarith only[h.bi,vb,hg,h.q.hi,A,un,dt,h.q.hc,h.so,h.q.he.2,h.q.hK,lev]
  ·rcases h.vCases with vb|⟨vb,va,vr,vk,vt,vu⟩
   ·linarith only[hw,re,h.q.hi,h.so,vb,A,un,h.q.hc,h.q.hr,h.bi,hg,lev]
   ·linarith only[A,un,vb,hg,h.q.he.2,h.bi,h.q.hc,vr,dt,h.q.hi,h.so,lev]
  ·rcases h.vCases with vb|⟨vb,va,vr,vk,vt,vu⟩
   ·linarith only[dt,hg,h.so,h.q.he.2,vb,h.q.hi,hw,A,h.bi,h.q.hc,un,lev]
   ·linarith only[hw,h.bi,h.so,hg,A,h.q.hc,dt,un,vb,h.q.he.2,h.q.hi,lev]
 ·intro k r e w a H G c b v i p T u h lev hb0 high
  have A:=h.pay.pole.1
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have lev:128≤H:=by unfold Level53 at lev;split at lev<;>omega
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have hg:=high.hi
  have ie:=high.src
  obtain ⟨lm,la,lb⟩:=h.peak high
  have hw:r+1≤w:=high.hw
  rcases evenDelta53 h.q.hH hb0 with dt|dt|dt
  ·linarith only[h.q.hv.1,un,h.q.hc,la,h.so,high.eq,h.b0,A,dt,h.q.ha,h.q.hi,hg,lev]
  ·rcases h.bucket hg with bucket|⟨bucket,cc⟩|⟨bucket,cc⟩|⟨bucket,cc⟩
   ·rcases h.vCases with vb|⟨vb,va,vr,vk,vt,vu⟩
    ·linarith only[vb,high.w5,h.bi,dt,un,h.q.hc,A,bucket,h.q.he.1,high.eq,ie,lm,lev]
    ·linarith only[dt,h.bi,h.q.hc,A,h.q.hi,high.eq,bucket,va,high.w2,h.q.he.2,un,vb,lev]
   ·rcases h.vCases with vb|⟨vb,va,vr,vk,vt,vu⟩
    ·linarith only[cc,h.q.ha,h.so,bucket,dt,h.q.hi,h.b0,h.q.he.2,h.q.hv.1,high.eq,A,un,lev]
    ·linarith only[h.so,high.eq,va,dt,h.q.hi,bucket,un,A,h.q.he.2,cc,h.b0,vb,lev]
   ·rcases h.vCases with vb|⟨vb,va,vr,vk,vt,vu⟩
    ·linarith only[h.q.he.2,bucket,A,hw,cm,h.b0,un,high.eq,h.so,h.q.ha,h.q.hv.1,dt,lev]
    ·linarith only[dt,va,bucket,high.eq,h.so,hw,h.q.he.2,h.b0,vb,ie]
   ·rcases h.vCases with vb|⟨vb,va,vr,vk,vt,vu⟩
    ·linarith only[h.b0,h.so,h.q.ha,h.q.hv.2,bucket,hw,dt,h.q.hv.1,lev,high.eq]
    ·linarith only[va,h.q.he.2,hw,dt,ie,high.eq,h.so,h.b0,vb,bucket,lev]
  ·rcases h.bucket hg with bucket|⟨bucket,cc⟩|⟨bucket,cc⟩|⟨bucket,cc⟩
   ·rcases h.vCases with vb|⟨vb,va,vr,vk,vt,vu⟩
    ·linarith only[h.q.hc,high.w2,A,vb,h.bi,h.q.he.1,high.w5,un,bucket,h.so,lev,dt]
    ·linarith only[un,h.q.he.2,h.q.hc,h.q.hi,A,dt,high.w2,va,bucket,h.bi,high.eq,lev,vb]
   ·rcases h.vCases with vb|⟨vb,va,vr,vk,vt,vu⟩
    ·linarith only[cc,h.q.hi,h.q.hv.1,h.bi,h.q.he.2,bucket,A,h.so,un,high.w2,high.w5,lev]
    ·linarith only[A,high.eq,h.so,h.q.he.2,cc,bucket,un,h.bi,high.w2,va,h.q.hi,vb,lev]
   ·rcases h.vCases with vb|⟨vb,va,vr,vk,vt,vu⟩
    ·linarith only[bucket,h.q.hi,h.bi,un,cm,lm,high.eq,A,h.q.ha,h.so,la,vb,lev]
    ·linarith only[h.so,A,va,h.q.he.2,high.w2,h.q.hi,cm,bucket,vb,high.eq,un,h.bi,lev]
   ·rcases h.vCases with vb|⟨vb,va,vr,vk,vt,vu⟩
    ·linarith only[high.w2,cm,h.bi,high.w5,h.so,A,un,h.q.hi,h.q.hv.1,cc,h.q.he.2,lev]
    ·linarith only[high.w2,A,h.so,vb,h.bi,cm,high.eq,va,h.q.he.2,un,h.q.hi,cc,lev]
end ProximityPrize.SubmissionBinaryLower.B6430Wall1R.Point39
