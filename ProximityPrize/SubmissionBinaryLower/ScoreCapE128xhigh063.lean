import ProximityPrize.SubmissionBinaryLower.Strong53


set_option Elab.async false
namespace ProximityPrize.SubmissionBinaryLower.B6430Wall1R.Point39
set_option autoImplicit false
set_option maxHeartbeats 42000000
set_option maxRecDepth 7200
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
theorem capE128xhigh0 {P:ℤ} (hp:128≤P):EvenRules53 P ⟨156454354810,117436946482,-252844500612,72275809549,54146441848,-37005241756,-72313733422,0,17689503188,19072026015,0,5000000000030,374706749,0,0,0,0⟩:=by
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
     ·linarith only[h.q.hi,vb,h.so,h.q.hc,s1,h.q.hr,A,un,s2,h.bi]
     ·rcases splitGap53 h.q.hp (by decide) 0 with s3|s3
      ·linarith only[erz,re,h.q.he.1,h.bi,h.q.hc,s2,vb,h.so,un,A]
      ·linarith only[h.b0,s1,s3,h.q.hc,vb,h.q.hi,h.so,A,un,t]
    ·linarith only[h.so,un,h.q.hc,A,h.bi,re,vb,s1,erz,t]
   ·obtain ⟨we,wr,ww,_⟩:=hz.hv vb
    linarith only[vb,h.so,h.bi,we,h.q.hi,un,ww,wr,h.q.hc,A]
  ·linarith only[h.q.hc,erz,h.q.he.1,h.so,h.bi,h.q.hv.2,h.q.hr,A,t,un,lev]
  ·linarith only[h.b0,h.q.hi,h.so,un,t,h.q.hc,h.q.hv.2,h.q.he.2,kwz,A,lev]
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
   ·linarith only[h.q.hi,hg,h.b0,h.q.hr,h.q.he.2,vb,un,A,h.q.hc,h.so,lev,dt]
   ·linarith only[h.q.he.2,vr,hg,dt,h.q.hc,h.b0,h.so,vb,A,un,h.q.hi,lev]
  ·rcases h.vCases with vb|⟨vb,va,vr,vk,vt,vu⟩
   ·linarith only[h.q.hc,un,h.bi,hg,vb,h.q.he.2,h.so,h.q.hr,A,h.q.hi,hw,lev]
   ·linarith only[hg,vb,A,h.so,h.q.hc,h.q.he.2,dt,h.b0,vr,h.q.hi,un,lev]
  ·rcases h.vCases with vb|⟨vb,va,vr,vk,vt,vu⟩
   ·linarith only[un,h.bi,h.so,hg,dt,h.q.hr,vb,hw,h.q.he.2,h.q.hc,A,lev]
   ·linarith only[A,h.q.he.2,dt,un,h.q.hc,hg,h.so,vb,h.bi,vr,hw,lev]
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
  ·linarith only[h.q.hi,hg,h.so,A,h.q.hv.2,h.q.hc,h.q.he.2,high.eq,av,un,dt,h.b0,lev]
  ·rcases h.bucket hg with bucket|⟨bucket,cc⟩|⟨bucket,cc⟩|⟨bucket,cc⟩
   ·rcases h.vCases with vb|⟨vb,va,vr,vk,vt,vu⟩
    ·linarith only[lm,high.w5,h.q.hc,A,vb,h.bi,h.q.he.1,un,dt,ie,high.eq,bucket,lev]
    ·linarith only[va,h.q.hc,bucket,h.q.hi,un,high.eq,dt,h.bi,h.q.he.2,vb,A,high.w2,lev]
   ·rcases h.vCases with vb|⟨vb,va,vr,vk,vt,vu⟩
    ·linarith only[un,vb,h.b0,h.q.hr,A,dt,high.eq,cc,bucket,h.q.ha,h.so,h.q.he.2,lev]
    ·linarith only[bucket,vb,h.b0,vr,va,un,A,cc,h.so,dt,h.q.he.2,high.eq,lev]
   ·rcases h.vCases with vb|⟨vb,va,vr,vk,vt,vu⟩
    ·linarith only[un,h.q.hr,A,high.eq,dt,h.b0,bucket,h.q.ha,cm,h.so,h.q.he.2,vb,lev]
    ·linarith only[vb,h.q.he.2,high.eq,h.so,va,hw,ie,bucket,dt,h.b0]
   ·rcases h.vCases with vb|⟨vb,va,vr,vk,vt,vu⟩
    ·linarith only[h.so,hw,bucket,high.eq,h.q.hv.2,h.q.ha,h.b0,dt,h.q.hv.1,lev]
    ·linarith only[bucket,h.so,h.b0,va,hw,h.q.he.2,dt,vb,ie,high.eq,lev]
  ·rcases h.bucket hg with bucket|⟨bucket,cc⟩|⟨bucket,cc⟩|⟨bucket,cc⟩
   ·rcases h.vCases with vb|⟨vb,va,vr,vk,vt,vu⟩
    ·linarith only[dt,high.w2,h.q.hc,h.bi,high.w5,h.so,un,h.q.he.1,A,bucket,vb,lev]
    ·linarith only[va,vb,h.bi,h.q.hc,high.eq,bucket,h.q.he.2,un,h.q.hi,high.w2,dt,A,lev]
   ·rcases h.vCases with vb|⟨vb,va,vr,vk,vt,vu⟩
    ·linarith only[un,h.q.he.2,vb,h.so,high.w5,cc,high.w2,h.bi,A,bucket,lev,h.q.hi]
    ·linarith only[bucket,A,un,va,h.q.he.2,vb,cc,h.q.hi,high.w2,high.eq,h.so,h.bi,lev]
   ·rcases h.vCases with vb|⟨vb,va,vr,vk,vt,vu⟩
    ·linarith only[h.so,bucket,cm,h.bi,h.q.ha,A,un,h.b0,h.q.he.2,high.eq,vb,lm,lev]
    ·linarith only[h.q.hi,va,A,h.q.he.2,cm,un,h.so,high.w2,h.bi,high.eq,bucket,vb,lev]
   ·rcases h.vCases with vb|⟨vb,va,vr,vk,vt,vu⟩
    ·linarith only[vb,high.w2,un,cm,h.q.he.2,cc,A,h.so,h.bi,h.q.hi,high.w5,lev]
    ·linarith only[un,A,va,h.q.hi,h.bi,cc,high.eq,h.q.he.2,h.so,vb,cm,high.w2,lev]
end ProximityPrize.SubmissionBinaryLower.B6430Wall1R.Point39
