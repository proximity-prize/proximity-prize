import ProximityPrize.SubmissionBinaryLower.Strong53


set_option Elab.async false
namespace ProximityPrize.SubmissionBinaryLower.B6430Wall1R.Point39
set_option autoImplicit false
set_option maxHeartbeats 42000000
set_option maxRecDepth 7200
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
theorem capE64bvolume03:EvenRules53 64 ⟨1386309820742,1038894548015,-1160404832509,553297455446,417454545635,-902609454525,-553739636583,68142545455,137092803036,669882181819,0,5000000000030,200,0,0,0,0⟩:=by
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
     ·linarith only[h.q.hc,un,vb,yn,h.so,h.q.hi,s1,h.bi,A,s2,h.q.hr]
     ·rcases splitGap53 h.q.hp (by decide) 0 with s3|s3
      ·linarith only[A,h.q.hv.1,erz,yn,s2,s3,un,s1,h.so,h.q.hc,h.bi]
      ·linarith only[h.q.hi,s3,az,h.q.hv.1,h.bi,un,A,s1,t,h.q.hc,ay,h.so]
    ·linarith only[t,h.q.hv.1,A,az,h.q.hc,ay,un,erz,h.bi,h.so,ez,s1]
   ·obtain ⟨we,wr,ww,_⟩:=hz.hv vb
    linarith only[we,h.bi,un,yn,wr,h.q.hc,ww,h.q.hi,vb,h.so,A]
  ·linarith only[h.so,yn,h.q.hv.1,h.b0,t,A,h.q.he.2,un,erz,lev,h.q.hc,h.bi]
  ·linarith only[h.so,yn,h.q.hv.1,A,t,h.q.hc,h.q.he.2,un,h.q.hi,kwz,lev,h.b0]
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
   ·linarith only[un,h.q.he.2,h.q.hc,A,yn,h.so,h.q.hi,dt,hg,h.q.hr,h.b0,lev,h.q.hv.1]
   ·linarith only[h.q.hi,vb,un,h.so,h.q.hc,h.q.he.2,h.b0,vr,yn,hg,A,dt,lev]
  ·rcases h.vCases with vb|⟨vb,va,vr,vk,vt,vu⟩
   ·linarith only[dt,h.so,h.b0,yn,hw,re,h.q.hv.1,A,un,h.q.hi,hg,h.q.hc,lev]
   ·linarith only[h.so,yn,un,h.b0,hg,h.q.hi,dt,A,h.q.he.2,vb,h.q.hc,vr,lev]
  ·rcases h.vCases with vb|⟨vb,va,vr,vk,vt,vu⟩
   ·linarith only[yn,h.q.he.2,h.q.hc,un,dt,h.bi,hg,hw,h.so,A,vb,h.q.hi,lev]
   ·linarith only[h.so,vb,hw,h.bi,hg,h.q.he.2,h.q.hc,dt,h.q.hi,A,un,yn,lev]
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
  ·linarith only[high.eq,h.so,h.q.hv.1,A,h.q.he.2,h.b0,h.q.hi,h.q.hc,la,hg,yn,dt,un,lev]
  ·rcases h.bucket hg with bucket|⟨bucket,cc⟩|⟨bucket,cc⟩|⟨bucket,cc⟩
   ·rcases h.vCases with vb|⟨vb,va,vr,vk,vt,vu⟩
    ·linarith only[high.eq,vb,h.bi,bucket,h.q.he.1,ay,h.so,A,h.q.hi,un,lm,h.q.hc,dt,lev]
    ·linarith only[high.eq,yn,bucket,high.w2,dt,h.q.hi,h.q.he.2,h.q.hc,un,A,vb,h.bi,va,lev]
   ·rcases h.vCases with vb|⟨vb,va,vr,vk,vt,vu⟩
    ·linarith only[h.q.hi,h.b0,high.eq,h.q.he.2,h.so,A,bucket,h.q.hv.1,yn,un,dt,cc,h.q.ha,lev]
    ·linarith only[va,h.q.he.2,yn,A,vb,h.b0,bucket,h.q.hi,cc,high.eq,h.so,un,dt,lev]
   ·rcases h.vCases with vb|⟨vb,va,vr,vk,vt,vu⟩
    ·linarith only[high.eq,h.q.he.2,dt,hw,h.so,h.q.hv.1,h.b0,yn,cm,bucket,h.q.ha,A,lev,un]
    ·linarith only[high.eq,dt,h.q.he.2,h.so,hw,vb,h.b0,va,bucket,ie]
   ·rcases h.vCases with vb|⟨vb,va,vr,vk,vt,vu⟩
    ·linarith only[h.q.hv.2,h.so,bucket,h.q.hv.1,h.q.ha,hw,lev,h.b0,high.eq,dt]
    ·linarith only[bucket,hw,vb,h.b0,ie,h.so,dt,h.q.he.2,va,high.eq,lev]
  ·rcases h.bucket hg with bucket|⟨bucket,cc⟩|⟨bucket,cc⟩|⟨bucket,cc⟩
   ·rcases h.vCases with vb|⟨vb,va,vr,vk,vt,vu⟩
    ·linarith only[bucket,dt,un,h.q.hi,A,high.eq,high.w5,ay,vb,high.w2,h.q.hc,h.so,h.bi,lev]
    ·linarith only[high.eq,bucket,h.bi,A,h.q.hi,vb,dt,un,va,high.w2,h.q.hc,h.q.he.2,yn,lev]
   ·rcases h.vCases with vb|⟨vb,va,vr,vk,vt,vu⟩
    ·linarith only[cc,high.eq,h.so,h.q.he.2,h.q.hv.1,yn,h.q.hi,high.w2,h.bi,ay,bucket,A,un,lev]
    ·linarith only[yn,bucket,va,h.q.he.2,high.eq,h.bi,vb,A,un,cc,h.so,h.q.hi,high.w2,lev]
   ·rcases h.vCases with vb|⟨vb,va,vr,vk,vt,vu⟩
    ·linarith only[vb,cm,lm,bucket,A,la,h.q.hi,h.q.he.2,h.so,h.bi,yn,un,high.eq,lev]
    ·linarith only[high.w2,bucket,h.so,yn,un,cm,vb,h.q.he.2,h.bi,A,va,high.eq,lev,h.q.hi]
   ·rcases h.vCases with vb|⟨vb,va,vr,vk,vt,vu⟩
    ·linarith only[cm,h.q.he.2,yn,h.so,high.eq,ay,high.w2,h.bi,h.q.hv.1,A,un,cc,h.q.hi,lev]
    ·linarith only[h.bi,va,cm,high.w2,A,h.q.hi,vb,h.so,un,high.eq,yn,cc,lev,h.q.he.2]
end ProximityPrize.SubmissionBinaryLower.B6430Wall1R.Point39
