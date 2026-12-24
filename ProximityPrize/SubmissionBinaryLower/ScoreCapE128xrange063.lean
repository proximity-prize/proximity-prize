import ProximityPrize.SubmissionBinaryLower.Strong53


set_option Elab.async false
namespace ProximityPrize.SubmissionBinaryLower.B6430Wall1R.Point39
set_option autoImplicit false
set_option maxHeartbeats 42000000
set_option maxRecDepth 7200
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
theorem capE128xrange0 {P:ℤ} (hp:128≤P):EvenRules53 P ⟨196752725270,50175897709,-328442713117,99024549877,72640226339,-45106279261,-97728173952,0,23432095261,21376720892,0,5000000000030,501764667,0,0,0,0⟩:=by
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
     ·linarith only[s1,t,h.q.hc,vb,s2,h.q.hr,h.bi,h.so,un,A]
     ·rcases splitGap53 h.q.hp (by decide) 0 with s3|s3
      ·linarith only[h.so,A,h.q.hv.2,h.q.hc,h.q.hv.1,s3,s2,t,un,s1]
      ·linarith only[s1,s3,h.q.hc,t,A,h.so,h.q.hv.1,h.bi,un,h.q.hv.2]
    ·linarith only[h.q.hv.1,A,t,un,erz,h.bi,ez,s1,h.so,h.q.hc]
   ·obtain ⟨we,wr,ww,_⟩:=hz.hv vb
    linarith only[A,h.so,h.bi,h.q.hc,wr,we,h.q.hv.2,ww,vb,un]
  ·linarith only[h.bi,h.q.he.1,h.so,erz,h.q.hc,h.q.hv.2,h.q.hv.1,un,t,A,lev]
  ·linarith only[kwz,A,t,un,h.so,h.q.hv.2,h.q.he.2,h.q.hv.1,h.bi,h.q.hc,lev]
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
   ·linarith only[h.q.hr,hg,h.so,h.bi,h.q.he.2,un,A,h.q.hc,h.q.hv.2,dt,h.q.hv.1,lev]
   ·linarith only[h.so,h.q.hc,hg,dt,h.q.he.2,vb,h.q.hv.2,vr,A,h.bi,un,lev]
  ·rcases h.vCases with vb|⟨vb,va,vr,vk,vt,vu⟩
   ·linarith only[ie,un,hg,h.so,h.q.hv.2,A,h.q.hc,h.q.hv.1,h.bi,lev,re,dt]
   ·linarith only[h.q.hv.2,un,A,vb,hg,h.so,h.q.he.2,h.q.hc,dt,vr,h.bi,lev]
  ·rcases h.vCases with vb|⟨vb,va,vr,vk,vt,vu⟩
   ·linarith only[un,h.q.he.2,h.q.hv.2,h.bi,h.q.hc,hg,A,hw,dt,vb,h.so,lev]
   ·linarith only[h.q.hv.2,h.q.hc,hg,h.bi,dt,h.so,h.q.he.2,A,vb,hw,un,lev]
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
  ·linarith only[h.so,h.q.hc,h.bi,high.eq,la,h.q.hv.2,un,h.q.hv.1,A,ie,dt,hg,lev]
  ·rcases h.bucket hg with bucket|⟨bucket,cc⟩|⟨bucket,cc⟩|⟨bucket,cc⟩
   ·rcases h.vCases with vb|⟨vb,va,vr,vk,vt,vu⟩
    ·linarith only[high.w5,vb,A,un,bucket,dt,lm,ie,h.bi,h.q.he.2,high.eq,h.q.hc,lev]
    ·linarith only[vb,h.bi,h.q.hv.2,high.eq,dt,h.q.he.2,h.q.hc,bucket,va,high.w2,un,lev,A]
   ·rcases h.vCases with vb|⟨vb,va,vr,vk,vt,vu⟩
    ·linarith only[dt,h.bi,A,h.q.hv.1,h.so,high.eq,h.q.ha,un,h.q.he.2,cc,bucket,h.q.hv.2,lev]
    ·linarith only[bucket,high.eq,h.so,un,h.q.he.2,va,A,h.q.hv.2,cc,h.bi,dt,vb,lev]
   ·rcases h.vCases with vb|⟨vb,va,vr,vk,vt,vu⟩
    ·linarith only[cm,A,dt,h.q.hv.2,h.q.hv.1,h.bi,high.eq,h.so,un,bucket,h.q.he.2,h.q.ha,lev]
    ·linarith only[hw,h.so,dt,high.eq,va,bucket,h.b0,ie,vb,h.q.he.2]
   ·rcases h.vCases with vb|⟨vb,va,vr,vk,vt,vu⟩
    ·linarith only[h.q.ha,hw,h.q.hv.2,bucket,h.q.hv.1,h.b0,high.eq,lev,h.so,dt]
    ·linarith only[h.so,bucket,va,hw,ie,high.eq,h.q.he.2,vb,h.b0,dt,lev]
  ·rcases h.bucket hg with bucket|⟨bucket,cc⟩|⟨bucket,cc⟩|⟨bucket,cc⟩
   ·rcases h.vCases with vb|⟨vb,va,vr,vk,vt,vu⟩
    ·linarith only[h.bi,h.q.hc,un,bucket,lm,dt,h.q.he.2,A,ie,high.w5,high.eq,vb,lev]
    ·linarith only[high.w2,high.eq,vb,h.q.he.2,h.q.hc,va,h.bi,bucket,A,dt,h.q.hv.2,un,lev]
   ·rcases h.vCases with vb|⟨vb,va,vr,vk,vt,vu⟩
    ·linarith only[cc,h.q.he.2,h.so,high.w2,h.q.hv.2,h.bi,A,high.w5,un,h.q.hv.1,bucket,lev]
    ·linarith only[h.q.hv.2,bucket,high.eq,h.bi,va,cc,un,h.q.he.2,vb,high.w2,h.so,A,lev]
   ·rcases h.vCases with vb|⟨vb,va,vr,vk,vt,vu⟩
    ·linarith only[la,h.q.hv.2,ie,cm,h.bi,lm,h.so,high.eq,A,bucket,un,vb,lev]
    ·linarith only[A,cm,h.so,h.q.hv.2,un,h.q.he.2,h.bi,high.eq,vb,va,bucket,lev,high.w2]
   ·rcases h.vCases with vb|⟨vb,va,vr,vk,vt,vu⟩
    ·linarith only[h.q.he.2,h.bi,A,h.q.hv.2,h.q.hv.1,cc,high.w5,h.so,un,high.w2,cm,lev]
    ·linarith only[un,h.q.he.2,cc,cm,A,h.q.hv.2,h.so,h.bi,vb,high.eq,va,high.w2,lev]
end ProximityPrize.SubmissionBinaryLower.B6430Wall1R.Point39
