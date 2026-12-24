import ProximityPrize.SubmissionBinaryLower.Strong53


set_option Elab.async false
namespace ProximityPrize.SubmissionBinaryLower.B6430Wall1R.Point39
set_option autoImplicit false
set_option maxHeartbeats 42000000
set_option maxRecDepth 7200
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
theorem capE32blow05:EvenRules53 32 ⟨97949497802,18182244192,-103043629120,49390202967,36437798934,-79767253590,-48559293395,6060747211,8254961471,0,0,5000000000030,3323635768,0,0,0,0⟩:=by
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
     ·linarith only[h.so,s1,h.q.hr,s2,h.bi,un,A,h.q.hc,yn,vb,t]
     ·rcases splitGap53 h.q.hp (by decide) 0 with s3|s3
      ·linarith only[h.so,t,s1,A,yn,h.q.hv.1,s2,h.q.hc,s3,h.q.hv.2,un]
      ·linarith only[s1,h.so,az,un,h.q.hv.2,h.q.hv.1,h.bi,ay,h.q.hc,s3,t,A]
    ·linarith only[t,ay,h.q.hc,s1,un,h.bi,az,h.so,ez,A,erz,h.q.hv.1]
   ·obtain ⟨we,wr,ww,_⟩:=hz.hv vb
    linarith only[ww,h.q.hc,we,A,vb,h.so,h.q.hv.2,wr,un,h.bi,yn]
  ·linarith only[h.q.hv.1,yn,h.q.he.2,A,h.bi,t,un,h.so,h.q.hv.2,erz,h.q.hc,lev]
  ·linarith only[h.q.he.2,h.q.hc,h.bi,t,yn,kwz,h.q.hv.2,un,A,h.q.hv.1,h.so,lev]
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
   ·linarith only[h.so,A,h.q.he.2,h.q.hc,h.bi,hg,dt,h.q.hr,un,yn,h.q.hv.2,lev,h.q.hv.1]
   ·linarith only[h.bi,vb,yn,h.q.he.2,hg,h.so,h.q.hv.2,vr,dt,lev,un,h.q.hc,A]
  ·rcases h.vCases with vb|⟨vb,va,vr,vk,vt,vu⟩
   ·linarith only[un,yn,re,dt,A,h.q.hv.2,hg,h.q.hc,h.bi,h.q.he.2,h.so,h.q.hv.1,lev]
   ·linarith only[A,vb,h.q.hc,hg,h.bi,h.q.hv.2,h.so,un,dt,h.q.he.2,yn,vr,lev]
  ·rcases h.vCases with vb|⟨vb,va,vr,vk,vt,vu⟩
   ·linarith only[A,hg,h.q.hv.2,h.bi,hw,h.so,h.q.hv.1,h.q.he.2,h.q.hc,dt,un,yn,lev]
   ·linarith only[vb,yn,h.q.he.2,h.so,hw,un,h.q.hc,dt,hg,A,h.bi,h.q.hv.2,lev]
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
  ·linarith only[high.eq,dt,yn,h.q.hv.2,h.q.hv.1,h.bi,h.q.hc,A,la,hg,h.q.he.2,h.so,un,lev]
  ·rcases h.bucket hg with bucket|⟨bucket,cc⟩|⟨bucket,cc⟩|⟨bucket,cc⟩
   ·rcases h.vCases with vb|⟨vb,va,vr,vk,vt,vu⟩
    ·linarith only[A,vb,h.so,h.q.hv.2,ay,dt,un,lm,high.eq,bucket,h.q.hc,h.bi,h.q.he.2,lev]
    ·linarith only[bucket,vb,yn,high.eq,h.q.he.2,un,high.w2,dt,h.q.hc,h.q.hv.2,h.bi,va,A,lev]
   ·rcases h.vCases with vb|⟨vb,va,vr,vk,vt,vu⟩
    ·linarith only[un,h.bi,h.q.ha,A,cc,h.q.he.2,yn,high.eq,bucket,h.q.hv.1,h.q.hv.2,h.so,dt,lev]
    ·linarith only[h.q.he.2,un,yn,dt,high.eq,cc,h.bi,va,vb,bucket,h.so,A,lev,h.q.hv.2]
   ·rcases h.vCases with vb|⟨vb,va,vr,vk,vt,vu⟩
    ·linarith only[h.q.ha,bucket,dt,yn,h.so,h.q.hv.1,h.q.he.2,h.q.hv.2,un,high.eq,cm,h.bi,A,lev]
    ·linarith only[hw,h.q.he.2,vb,h.so,dt,high.eq,ie,bucket,va,h.b0]
   ·rcases h.vCases with vb|⟨vb,va,vr,vk,vt,vu⟩
    ·linarith only[h.b0,h.q.hv.1,dt,high.eq,hw,bucket,h.so,h.q.hv.2,h.q.ha,lev]
    ·linarith only[ie,high.eq,bucket,h.b0,dt,vb,h.so,hw,h.q.he.2,va,lev]
  ·rcases h.bucket hg with bucket|⟨bucket,cc⟩|⟨bucket,cc⟩|⟨bucket,cc⟩
   ·rcases h.vCases with vb|⟨vb,va,vr,vk,vt,vu⟩
    ·linarith only[h.q.hv.2,h.q.he.2,high.w5,h.bi,h.q.hc,A,un,bucket,high.w2,high.eq,ay,lev,dt,h.q.hv.1]
    ·linarith only[A,h.q.he.2,bucket,un,vb,high.eq,dt,va,high.w2,h.q.hv.2,yn,h.q.hc,h.bi,lev]
   ·rcases h.vCases with vb|⟨vb,va,vr,vk,vt,vu⟩
    ·linarith only[high.w2,ay,h.q.hv.1,cc,A,bucket,high.eq,h.q.he.2,un,h.so,yn,h.q.hv.2,h.bi,lev]
    ·linarith only[h.q.hv.2,yn,bucket,h.q.he.2,vb,high.eq,A,va,un,cc,h.bi,high.w2,h.so,lev]
   ·rcases h.vCases with vb|⟨vb,va,vr,vk,vt,vu⟩
    ·linarith only[yn,un,high.eq,h.so,h.q.he.2,h.bi,lm,h.q.hv.1,la,cm,h.q.hv.2,A,bucket,lev]
    ·linarith only[cm,h.q.hv.2,bucket,high.w2,h.bi,h.q.he.2,high.eq,yn,h.so,vb,va,A,un,lev]
   ·rcases h.vCases with vb|⟨vb,va,vr,vk,vt,vu⟩
    ·linarith only[h.so,cc,high.eq,high.w2,h.q.he.2,ay,yn,h.q.hv.1,h.bi,cm,h.q.hv.2,un,A,lev]
    ·linarith only[vb,h.q.he.2,cc,high.eq,h.so,high.w2,yn,un,h.bi,h.q.hv.2,va,A,lev,cm]
end ProximityPrize.SubmissionBinaryLower.B6430Wall1R.Point39
