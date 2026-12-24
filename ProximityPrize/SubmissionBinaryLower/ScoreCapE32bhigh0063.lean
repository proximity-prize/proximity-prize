import ProximityPrize.SubmissionBinaryLower.Strong53


set_option Elab.async false
namespace ProximityPrize.SubmissionBinaryLower.B6430Wall1R.Point39
set_option autoImplicit false
set_option maxHeartbeats 42000000
set_option maxRecDepth 7200
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
theorem capE32bhigh00:EvenRules53 32 ⟨142905190736,124154211771,-248308418400,71801808296,52352401995,-28884083739,-71103381000,9375489483,17510975785,46214534016,0,5000000000030,361051247,0,0,0,0⟩:=by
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
     ·linarith only[yn,h.b0,un,vb,h.so,s2,h.q.hc,s1,h.q.hr,A,h.q.hi]
     ·rcases splitGap53 h.q.hp (by decide) 0 with s3|s3
      ·linarith only[vb,h.b0,s2,yn,un,h.q.hc,h.q.he.1,A,h.so,re,erz]
      ·linarith only[h.so,h.q.hi,az,s3,h.q.hc,h.b0,t,ay,un,A,vb,h.q.he.1]
    ·linarith only[h.b0,h.so,s1,yn,erz,h.q.hv.1,t,A,h.bi,un,h.q.hc]
   ·obtain ⟨we,wr,ww,_⟩:=hz.hv vb
    linarith only[un,ww,we,h.b0,yn,vb,h.so,wr,h.q.hc,h.q.hi,A]
  ·linarith only[h.b0,h.so,un,erz,h.q.he.1,A,yn,h.bi,h.q.hv.1,t,h.q.hc,lev]
  ·linarith only[un,h.q.he.2,kwz,t,yn,A,h.q.hv.2,h.q.hc,h.b0,h.q.hi,lev,h.so]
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
   ·linarith only[vb,h.q.hc,h.q.hr,hg,h.b0,h.q.hi,h.q.he.1,h.so,dt,A,un,yn,lev]
   ·linarith only[h.b0,h.q.hi,vb,ie,h.q.hc,A,h.so,vr,dt,un,hg,yn,lev]
  ·rcases h.vCases with vb|⟨vb,va,vr,vk,vt,vu⟩
   ·linarith only[h.q.hi,un,h.b0,yn,h.so,A,h.q.he.1,h.q.hr,hw,h.q.hc,hg,vb,lev]
   ·linarith only[dt,vb,ie,hg,yn,h.b0,h.q.hi,h.q.hc,h.so,un,vr,A,lev]
  ·rcases h.vCases with vb|⟨vb,va,vr,vk,vt,vu⟩
   ·linarith only[h.q.hi,h.q.hc,A,h.q.he.1,yn,dt,h.b0,vb,hg,h.so,un,hw,lev]
   ·linarith only[vb,hg,yn,hw,un,h.so,h.q.hi,dt,ie,h.b0,A,h.q.hc,lev]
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
  ·linarith only[yn,un,av,dt,h.b0,h.so,A,high.eq,ie,hg,h.q.hc,h.q.ha,h.q.hi,lev]
  ·rcases h.bucket hg with bucket|⟨bucket,cc⟩|⟨bucket,cc⟩|⟨bucket,cc⟩
   ·rcases h.vCases with vb|⟨vb,va,vr,vk,vt,vu⟩
    ·linarith only[h.q.hc,high.eq,h.so,ay,h.q.he.1,vb,bucket,dt,A,h.bi,un,ie,lm,lev]
    ·linarith only[high.w2,yn,h.bi,dt,vb,h.q.hc,A,high.eq,un,h.q.hi,ie,bucket,va,lev]
   ·rcases h.vCases with vb|⟨vb,va,vr,vk,vt,vu⟩
    ·linarith only[dt,vb,yn,h.so,high.eq,cc,bucket,h.q.ha,h.b0,A,un,h.q.hr,h.q.he.1,lev]
    ·linarith only[h.so,un,high.eq,h.q.hi,A,h.b0,cc,va,vb,ie,yn,bucket,dt,lev]
   ·rcases h.vCases with vb|⟨vb,va,vr,vk,vt,vu⟩
    ·linarith only[high.eq,A,cm,h.b0,yn,vb,un,dt,hw,h.q.ha,h.so,ie,bucket,lev]
    ·linarith only[h.q.he.2,bucket,ie,dt,vb,high.eq,h.so,va,hw,h.b0]
   ·rcases h.vCases with vb|⟨vb,va,vr,vk,vt,vu⟩
    ·linarith only[h.b0,hw,h.q.hv.1,high.eq,h.q.hv.2,bucket,dt,lev,h.q.ha,h.so]
    ·linarith only[va,vb,h.q.he.2,h.b0,h.so,hw,dt,high.eq,bucket,ie,lev]
  ·rcases h.bucket hg with bucket|⟨bucket,cc⟩|⟨bucket,cc⟩|⟨bucket,cc⟩
   ·rcases h.vCases with vb|⟨vb,va,vr,vk,vt,vu⟩
    ·linarith only[vb,h.bi,h.so,high.eq,high.w2,h.q.he.1,high.w5,dt,h.q.hc,un,ay,bucket,A,lev]
    ·linarith only[va,dt,ie,high.eq,yn,h.q.hi,h.bi,vb,A,h.q.hc,un,high.w2,bucket,lev]
   ·rcases h.vCases with vb|⟨vb,va,vr,vk,vt,vu⟩
    ·linarith only[h.b0,h.q.hi,ay,high.w2,h.so,un,high.eq,h.q.hv.1,A,cc,bucket,yn,h.q.he.1,lev]
    ·linarith only[high.w2,cc,ie,va,yn,h.so,vb,A,h.b0,bucket,h.q.hi,un,high.eq,lev]
   ·rcases h.vCases with vb|⟨vb,va,vr,vk,vt,vu⟩
    ·linarith only[lm,bucket,h.b0,h.so,cm,un,h.q.he.1,A,h.q.hi,high.eq,yn,high.w2,vb,lev]
    ·linarith only[h.b0,high.eq,vb,h.so,bucket,h.q.hi,yn,cm,un,va,A,high.w2,ie,lev]
   ·rcases h.vCases with vb|⟨vb,va,vr,vk,vt,vu⟩
    ·linarith only[h.q.hi,A,h.q.he.1,h.q.hv.1,h.so,cc,high.eq,cm,h.b0,high.w2,ay,yn,un,lev]
    ·linarith only[h.so,high.w2,h.q.hi,ie,cc,yn,un,cm,vb,va,A,high.eq,h.b0,lev]
end ProximityPrize.SubmissionBinaryLower.B6430Wall1R.Point39
