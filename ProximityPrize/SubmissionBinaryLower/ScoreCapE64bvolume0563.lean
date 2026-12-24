import ProximityPrize.SubmissionBinaryLower.Strong53


set_option Elab.async false
namespace ProximityPrize.SubmissionBinaryLower.B6430Wall1R.Point39
set_option autoImplicit false
set_option maxHeartbeats 42000000
set_option maxRecDepth 7200
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
theorem capE64bvolume05:EvenRules53 64 ⟨1370584617945,1028995806756,-1147981073397,542813986914,417454545635,-894746853126,-548497902317,65521678322,126748747092,0,0,5000000000030,10344056145,0,0,0,0⟩:=by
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
     ·linarith only[h.q.hi,h.so,A,yn,s2,h.bi,vb,un,h.q.hr,h.q.hc,s1]
     ·rcases splitGap53 h.q.hp (by decide) 0 with s3|s3
      ·linarith only[h.q.hc,erz,h.bi,yn,h.so,h.q.hv.1,s2,A,s3,un,s1]
      ·linarith only[ay,A,t,un,h.q.hv.1,az,h.q.hc,h.bi,h.q.hi,s1,h.so,s3]
    ·linarith only[az,un,h.q.hc,ez,A,ay,t,h.so,s1,erz,h.q.hv.1,h.bi]
   ·obtain ⟨we,wr,ww,_⟩:=hz.hv vb
    linarith only[we,ww,h.q.hi,wr,un,vb,h.bi,h.q.hc,A,yn,h.so]
  ·linarith only[h.q.he.2,t,un,A,h.b0,h.so,erz,h.q.hc,h.q.hv.1,h.bi,yn,lev]
  ·linarith only[yn,h.so,h.q.hc,h.b0,un,h.q.hv.1,A,t,h.q.he.2,h.q.hi,kwz,lev]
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
   ·linarith only[h.q.hv.1,hg,h.q.he.2,h.b0,un,h.so,A,yn,h.q.hi,h.q.hc,dt,h.q.hr,lev]
   ·linarith only[h.q.hi,h.b0,h.q.he.2,h.q.hc,vb,yn,vr,A,hg,dt,un,h.so,lev]
  ·rcases h.vCases with vb|⟨vb,va,vr,vk,vt,vu⟩
   ·linarith only[yn,h.q.he.2,h.q.hv.1,A,re,h.q.hi,h.b0,hg,h.so,dt,un,h.q.hc,lev]
   ·linarith only[hg,vb,h.q.hi,h.q.he.2,un,h.b0,h.so,vr,dt,A,h.q.hc,yn,lev]
  ·rcases h.vCases with vb|⟨vb,va,vr,vk,vt,vu⟩
   ·linarith only[h.q.he.2,hw,vb,yn,dt,h.q.hc,h.bi,hg,h.so,un,A,h.q.hi,lev]
   ·linarith only[h.q.hi,h.bi,vb,h.so,dt,hg,un,h.q.hc,hw,A,yn,h.q.he.2,lev]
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
  ·linarith only[yn,h.q.he.2,dt,un,high.eq,h.q.hv.1,la,h.q.hi,h.q.hc,A,h.so,hg,h.b0,lev]
  ·rcases h.bucket hg with bucket|⟨bucket,cc⟩|⟨bucket,cc⟩|⟨bucket,cc⟩
   ·rcases h.vCases with vb|⟨vb,va,vr,vk,vt,vu⟩
    ·linarith only[A,h.q.hi,high.eq,h.bi,ay,h.q.he.2,dt,h.q.hc,lm,h.so,un,bucket,vb,lev]
    ·linarith only[h.q.he.2,h.q.hc,h.q.hi,dt,vb,bucket,h.bi,A,high.eq,yn,high.w2,un,va,lev]
   ·rcases h.vCases with vb|⟨vb,va,vr,vk,vt,vu⟩
    ·linarith only[high.eq,h.q.he.2,dt,A,cc,bucket,h.so,h.q.hi,yn,un,h.b0,h.q.hv.1,h.q.ha,lev]
    ·linarith only[va,A,cc,high.eq,yn,un,bucket,h.q.he.2,vb,dt,h.b0,h.so,h.q.hi,lev]
   ·rcases h.vCases with vb|⟨vb,va,vr,vk,vt,vu⟩
    ·linarith only[h.so,h.q.ha,h.b0,cm,h.q.he.2,h.q.hv.1,high.eq,yn,A,hw,bucket,dt,un,lev]
    ·linarith only[va,h.so,h.q.he.2,hw,vb,bucket,dt,high.eq,ie,h.b0]
   ·rcases h.vCases with vb|⟨vb,va,vr,vk,vt,vu⟩
    ·linarith only[h.b0,h.q.hv.2,h.so,bucket,h.q.ha,high.eq,h.q.hv.1,lev,hw,dt]
    ·linarith only[h.so,hw,va,h.q.he.2,bucket,high.eq,dt,ie,vb,h.b0,lev]
  ·rcases h.bucket hg with bucket|⟨bucket,cc⟩|⟨bucket,cc⟩|⟨bucket,cc⟩
   ·rcases h.vCases with vb|⟨vb,va,vr,vk,vt,vu⟩
    ·linarith only[high.w5,bucket,ay,h.q.hc,h.q.hi,vb,un,high.eq,h.q.he.2,A,dt,high.w2,lev,h.bi]
    ·linarith only[h.bi,va,h.q.hc,yn,h.q.he.2,A,dt,un,high.eq,vb,h.q.hi,bucket,lev,high.w2]
   ·rcases h.vCases with vb|⟨vb,va,vr,vk,vt,vu⟩
    ·linarith only[yn,high.w2,A,h.so,high.eq,h.q.he.2,h.bi,ay,h.q.hi,h.q.hv.1,un,cc,bucket,lev]
    ·linarith only[high.eq,cc,va,h.q.hi,bucket,h.so,high.w2,vb,h.bi,yn,un,h.q.he.2,A,lev]
   ·rcases h.vCases with vb|⟨vb,va,vr,vk,vt,vu⟩
    ·linarith only[h.q.hi,h.b0,bucket,yn,cm,la,high.eq,A,un,h.so,lm,h.q.he.2,vb,lev]
    ·linarith only[h.q.hi,high.eq,high.w2,A,yn,bucket,cm,h.bi,un,vb,h.q.he.2,va,h.so,lev]
   ·rcases h.vCases with vb|⟨vb,va,vr,vk,vt,vu⟩
    ·linarith only[A,un,high.eq,h.so,h.q.he.2,h.bi,cm,h.q.hi,h.q.hv.1,high.w2,yn,ay,cc,lev]
    ·linarith only[high.w2,h.q.he.2,A,h.bi,un,cm,yn,high.eq,vb,h.q.hi,cc,h.so,va,lev]
end ProximityPrize.SubmissionBinaryLower.B6430Wall1R.Point39
