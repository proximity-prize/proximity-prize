import ProximityPrize.SubmissionBinaryLower.Strong53


set_option Elab.async false
namespace ProximityPrize.SubmissionBinaryLower.B6430Wall1R.Point39
set_option autoImplicit false
set_option maxHeartbeats 42000000
set_option maxRecDepth 7200
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
theorem capE128xvolume0 {P:ℤ} (hp:128≤P):EvenRules53 P ⟨1398808863183,1063755295610,-1170381883280,560419605425,418725617866,-443626074222,-558753365551,0,136898754634,0,0,5000000000030,1645282742,0,0,0,0⟩:=by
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
     ·linarith only[vb,h.q.hr,s1,h.q.hi,s2,h.q.hc,h.bi,h.so,A,un]
     ·rcases splitGap53 h.q.hp (by decide) 0 with s3|s3
      ·linarith only[h.q.hc,h.bi,s3,h.q.hv.1,A,erz,un,h.so,s2,s1]
      ·linarith only[un,h.b0,t,s1,h.so,s3,h.q.hi,h.q.hc,h.q.hv.1,A]
    ·linarith only[h.q.hc,h.so,h.q.hv.1,A,erz,un,t,h.bi,s1,h.b0]
   ·obtain ⟨we,wr,ww,_⟩:=hz.hv vb
    linarith only[wr,we,h.q.hc,h.bi,h.so,A,un,ww,h.q.hi,vb]
  ·linarith only[h.q.hv.1,h.q.he.1,erz,t,h.b0,h.q.hc,h.bi,A,un,h.so,lev]
  ·linarith only[h.q.hi,h.q.hv.1,h.b0,h.so,t,un,A,h.q.hc,kwz,h.q.he.2,lev]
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
   ·linarith only[h.b0,h.q.he.2,h.q.hc,A,h.q.hv.1,dt,hg,h.so,h.q.hr,lev,un,h.q.hi]
   ·linarith only[h.b0,dt,un,h.so,vr,vb,h.q.hi,A,h.q.hc,h.q.he.2,lev,hg]
  ·rcases h.vCases with vb|⟨vb,va,vr,vk,vt,vu⟩
   ·linarith only[h.b0,hg,re,dt,A,un,h.q.hi,h.so,h.q.hv.1,h.q.he.2,h.q.hc,lev]
   ·linarith only[dt,hg,h.b0,h.q.he.2,h.q.hi,vr,un,h.so,vb,A,h.q.hc,lev]
  ·rcases h.vCases with vb|⟨vb,va,vr,vk,vt,vu⟩
   ·linarith only[dt,hw,A,h.q.he.2,h.so,un,h.bi,h.q.hc,h.q.hi,hg,vb,lev]
   ·linarith only[h.q.hi,un,h.q.hc,h.so,hg,vb,h.q.he.2,A,dt,hw,h.bi,lev]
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
  ·linarith only[un,high.eq,h.so,h.q.hi,h.q.he.2,A,la,h.q.hc,hg,h.q.hv.1,dt,h.b0,lev]
  ·rcases h.bucket hg with bucket|⟨bucket,cc⟩|⟨bucket,cc⟩|⟨bucket,cc⟩
   ·rcases h.vCases with vb|⟨vb,va,vr,vk,vt,vu⟩
    ·linarith only[high.eq,un,bucket,lm,h.q.he.2,h.q.hv.2,vb,dt,h.q.hc,h.bi,A,high.w5,lev]
    ·linarith only[bucket,A,h.q.hc,h.q.he.2,h.bi,un,dt,h.q.hi,va,high.eq,vb,high.w2,lev]
   ·rcases h.vCases with vb|⟨vb,va,vr,vk,vt,vu⟩
    ·linarith only[high.eq,un,bucket,h.q.ha,cc,h.b0,h.q.hv.1,A,h.q.he.2,h.q.hi,h.so,dt,lev]
    ·linarith only[h.q.hi,bucket,un,vb,va,dt,h.q.he.2,high.eq,A,cc,h.b0,h.so,lev]
   ·rcases h.vCases with vb|⟨vb,va,vr,vk,vt,vu⟩
    ·linarith only[high.eq,A,cm,bucket,h.so,h.q.ha,dt,h.q.he.2,un,h.q.hv.1,h.b0,hw,lev]
    ·linarith only[hw,vb,h.q.he.2,bucket,high.eq,h.so,h.b0,ie,dt,va]
   ·rcases h.vCases with vb|⟨vb,va,vr,vk,vt,vu⟩
    ·linarith only[h.q.hv.2,h.so,h.b0,hw,h.q.ha,h.q.hv.1,dt,bucket,high.eq,lev]
    ·linarith only[h.b0,va,ie,bucket,vb,high.eq,h.so,h.q.he.2,lev,hw,dt]
  ·rcases h.bucket hg with bucket|⟨bucket,cc⟩|⟨bucket,cc⟩|⟨bucket,cc⟩
   ·rcases h.vCases with vb|⟨vb,va,vr,vk,vt,vu⟩
    ·linarith only[high.w5,h.bi,vb,h.q.he.2,high.w2,h.so,bucket,dt,un,A,h.q.hc,lev]
    ·linarith only[va,h.q.hc,un,h.bi,A,dt,bucket,high.eq,vb,h.q.he.2,high.w2,h.q.hi,lev]
   ·rcases h.vCases with vb|⟨vb,va,vr,vk,vt,vu⟩
    ·linarith only[h.q.hi,high.w5,h.q.hv.1,cc,h.bi,h.so,high.w2,bucket,h.q.he.2,A,un,lev]
    ·linarith only[vb,cc,high.eq,bucket,A,high.w2,h.so,va,h.q.hi,h.q.he.2,un,h.bi,lev]
   ·rcases h.vCases with vb|⟨vb,va,vr,vk,vt,vu⟩
    ·linarith only[high.eq,bucket,A,lm,h.q.he.2,h.q.hi,un,vb,la,cm,h.so,h.b0,lev]
    ·linarith only[h.q.he.2,high.eq,high.w2,A,h.bi,va,bucket,cm,h.q.hi,vb,un,h.so,lev]
   ·rcases h.vCases with vb|⟨vb,va,vr,vk,vt,vu⟩
    ·linarith only[h.bi,h.q.hv.1,A,cc,high.w2,h.q.hi,high.w5,cm,h.so,un,h.q.he.2,lev]
    ·linarith only[high.eq,high.w2,h.q.he.2,vb,un,h.q.hi,va,h.so,cc,h.bi,A,cm,lev]
end ProximityPrize.SubmissionBinaryLower.B6430Wall1R.Point39
