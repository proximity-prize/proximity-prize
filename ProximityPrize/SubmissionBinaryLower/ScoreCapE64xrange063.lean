import ProximityPrize.SubmissionBinaryLower.Strong53


set_option Elab.async false
namespace ProximityPrize.SubmissionBinaryLower.B6430Wall1R.Point39
set_option autoImplicit false
set_option maxHeartbeats 42000000
set_option maxRecDepth 7200
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
theorem capE64xrange0:EvenRules53 64 ⟨198748649568,51740352815,-329910072483,100700341979,72178130983,-23079965276,-98048306149,0,22510176674,0,0,5000000000030,991552375,0,0,0,0⟩:=by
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
     ·linarith only[un,t,h.so,vb,h.q.hr,h.q.hc,s2,h.bi,s1,A]
     ·rcases splitGap53 h.q.hp (by decide) 0 with s3|s3
      ·linarith only[s1,s2,h.q.hv.1,t,s3,h.q.hc,A,h.so,un,h.q.hv.2]
      ·linarith only[h.q.hc,h.q.hv.1,un,s3,h.q.he.1,h.bi,A,t,h.q.hv.2,h.so]
    ·linarith only[un,h.bi,erz,ez,t,h.so,h.q.hc,A,s1,h.q.hv.1]
   ·obtain ⟨we,wr,ww,_⟩:=hz.hv vb
    linarith only[h.q.hv.2,we,A,un,h.bi,wr,ww,h.so,h.q.hc,vb]
  ·linarith only[un,erz,t,h.bi,h.q.hv.2,h.q.hv.1,A,h.q.hc,lev,h.so,h.q.he.1]
  ·linarith only[h.q.hv.1,h.q.hc,h.q.hv.2,t,un,h.q.he.2,kwz,h.so,A,lev,h.bi]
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
   ·linarith only[un,hg,h.q.hr,h.q.hv.1,h.q.hc,h.q.hv.2,h.q.he.2,dt,h.so,h.bi,A,lev]
   ·linarith only[dt,h.so,A,un,vb,hg,h.q.hc,h.q.hv.2,h.q.he.2,h.bi,vr,lev]
  ·rcases h.vCases with vb|⟨vb,va,vr,vk,vt,vu⟩
   ·linarith only[un,h.so,hg,re,A,h.q.hv.2,h.q.hv.1,dt,lev,h.bi,h.q.hc,ie]
   ·linarith only[h.q.hc,hg,vb,h.so,dt,un,h.bi,h.q.hv.2,A,vr,lev,h.q.he.2]
  ·rcases h.vCases with vb|⟨vb,va,vr,vk,vt,vu⟩
   ·linarith only[h.so,h.q.hv.2,A,hw,h.q.hc,vb,h.q.he.2,dt,h.bi,lev,un,hg]
   ·linarith only[dt,h.q.hv.2,hw,h.bi,vb,h.so,un,h.q.hc,h.q.he.2,hg,A,lev]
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
  ·linarith only[un,ie,h.q.hc,h.q.hv.1,hg,h.bi,A,la,h.so,high.eq,dt,h.q.hv.2,lev]
  ·rcases h.bucket hg with bucket|⟨bucket,cc⟩|⟨bucket,cc⟩|⟨bucket,cc⟩
   ·rcases h.vCases with vb|⟨vb,va,vr,vk,vt,vu⟩
    ·linarith only[A,high.w5,ie,vb,h.bi,h.q.hc,dt,lm,h.q.he.2,high.eq,bucket,un,lev]
    ·linarith only[vb,high.eq,h.q.hv.2,va,h.bi,dt,high.w2,bucket,un,h.q.he.2,h.q.hc,A,lev]
   ·rcases h.vCases with vb|⟨vb,va,vr,vk,vt,vu⟩
    ·linarith only[h.q.he.2,cc,h.q.hv.2,h.q.ha,h.bi,high.eq,bucket,un,A,h.q.hv.1,h.so,dt,lev]
    ·linarith only[h.q.he.2,va,bucket,dt,high.eq,h.bi,un,A,vb,h.q.hv.2,h.so,cc,lev]
   ·rcases h.vCases with vb|⟨vb,va,vr,vk,vt,vu⟩
    ·linarith only[high.eq,bucket,un,h.bi,h.q.he.2,h.q.hv.2,cm,h.q.ha,A,h.so,dt,lev,h.q.hv.1]
    ·linarith only[h.q.he.2,va,h.b0,vb,hw,ie,high.eq,bucket,h.so,dt]
   ·rcases h.vCases with vb|⟨vb,va,vr,vk,vt,vu⟩
    ·linarith only[h.b0,h.q.hv.2,h.q.ha,bucket,high.eq,dt,lev,h.so,hw,h.q.hv.1]
    ·linarith only[h.so,bucket,ie,dt,high.eq,hw,h.q.he.2,h.b0,vb,lev,va]
  ·rcases h.bucket hg with bucket|⟨bucket,cc⟩|⟨bucket,cc⟩|⟨bucket,cc⟩
   ·rcases h.vCases with vb|⟨vb,va,vr,vk,vt,vu⟩
    ·linarith only[lm,un,high.w5,h.bi,A,bucket,vb,high.eq,dt,h.q.hc,ie,h.q.he.2,lev]
    ·linarith only[va,bucket,high.eq,un,A,h.q.hc,high.w2,dt,vb,h.bi,h.q.hv.2,h.q.he.2,lev]
   ·rcases h.vCases with vb|⟨vb,va,vr,vk,vt,vu⟩
    ·linarith only[h.q.he.2,h.bi,bucket,h.q.hv.2,high.w2,high.w5,h.q.hv.1,h.so,cc,A,un,lev]
    ·linarith only[high.w2,un,h.q.he.2,cc,A,h.so,high.eq,h.bi,vb,h.q.hv.2,va,bucket,lev]
   ·rcases h.vCases with vb|⟨vb,va,vr,vk,vt,vu⟩
    ·linarith only[h.bi,h.q.hv.2,h.so,cm,high.eq,vb,bucket,un,la,ie,A,lm,lev]
    ·linarith only[bucket,high.w2,va,vb,h.bi,h.q.he.2,high.eq,cm,A,h.so,h.q.hv.2,un,lev]
   ·rcases h.vCases with vb|⟨vb,va,vr,vk,vt,vu⟩
    ·linarith only[h.q.he.2,h.bi,A,high.w5,cm,un,h.q.hv.2,h.so,h.q.hv.1,high.w2,cc,lev]
    ·linarith only[h.so,high.eq,un,va,h.q.he.2,cm,high.w2,cc,h.q.hv.2,h.bi,vb,A,lev]
end ProximityPrize.SubmissionBinaryLower.B6430Wall1R.Point39
