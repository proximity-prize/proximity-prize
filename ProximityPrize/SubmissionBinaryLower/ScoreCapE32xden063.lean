import ProximityPrize.SubmissionBinaryLower.Strong53


set_option Elab.async false
namespace ProximityPrize.SubmissionBinaryLower.B6430Wall1R.Point39
set_option autoImplicit false
set_option maxHeartbeats 42000000
set_option maxRecDepth 7200
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
theorem capE32xden0:EvenRules53 32 ⟨137222693907,60765281940,-78126787753,67442783509,43069896004,20,-62434655406,-3672626775,14394019009,24706761946,0,5000000000030,200,0,0,0,0⟩:=by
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
     ·linarith only[s2,h.bi,h.q.hr,A,h.q.hv.1,h.q.he.1,h.oddLimit,h.so,t,un,h.q.hc]
     ·rcases splitGap53 h.q.hp (by decide) 0 with s3|s3
      ·linarith only[h.q.hv.2,h.so,s1,h.limit,s2,s3,h.q.hv.1,A,t,h.q.hc,un,ya]
      ·linarith only[h.q.hv.1,h.so,h.bi,s3,h.oddLimit,un,h.q.he.1,A,h.q.hc,h.q.hv.2,t]
    ·linarith only[h.oddLimit,A,s1,h.q.hc,un,t,h.so,h.q.hv.2,h.q.hv.1,erz,h.bi]
   ·obtain ⟨we,wr,ww,_⟩:=hz.hv vb
    linarith only[h.bi,h.oddLimit,vb,h.so,un,h.q.hc,wr,h.q.hv.2,h.q.he.1,ww,A]
  ·linarith only[h.oddLimit,erz,h.q.hv.1,A,h.q.hv.2,un,h.bi,h.q.hc,t,h.q.he.1,lev,h.so]
  ·linarith only[h.q.he.1,un,h.q.hv.1,h.q.hv.2,h.q.hc,h.so,t,h.oddLimit,A,kwz,h.bi,lev]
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
   ·linarith only[hg,h.so,dt,h.q.hv.2,h.q.hc,h.q.hv.1,h.bi,h.q.hr,h.oddLimit,h.q.he.1,un,A,lev]
   ·linarith only[h.bi,vr,vb,h.oddLimit,dt,un,h.q.hc,ie,A,hg,h.so,h.q.he.2,lev]
  ·rcases h.vCases with vb|⟨vb,va,vr,vk,vt,vu⟩
   ·linarith only[un,h.q.hv.1,h.so,h.oddLimit,ie,dt,h.q.hc,hw,re,h.bi,hg,A,lev]
   ·linarith only[dt,h.so,h.bi,A,un,hg,h.q.he.2,ie,vr,vb,h.q.hc,h.oddLimit,lev]
  ·rcases h.vCases with vb|⟨vb,va,vr,vk,vt,vu⟩
   ·linarith only[h.q.hc,dt,h.oddLimit,hw,un,h.q.hv.1,h.q.hv.2,hg,A,h.so,h.bi,h.q.he.1,lev]
   ·linarith only[h.q.hc,h.bi,vb,hw,ie,h.q.he.2,A,h.oddLimit,hg,dt,un,h.so,lev]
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
  ·linarith only[un,h.q.hv.1,high.eq,h.q.ha,dt,h.q.hc,A,ie,h.bi,h.so,la,hg,ya,lev]
  ·rcases h.bucket hg with bucket|⟨bucket,cc⟩|⟨bucket,cc⟩|⟨bucket,cc⟩
   ·rcases h.vCases with vb|⟨vb,va,vr,vk,vt,vu⟩
    ·linarith only[A,bucket,h.q.he.1,un,high.eq,ie,h.q.hc,vb,ya,high.w5,dt,h.bi,high.w2,lev]
    ·linarith only[h.q.hc,bucket,un,h.oddLimit,va,ie,h.bi,dt,high.eq,h.q.hi,high.w2,A,vb,lev]
   ·rcases h.vCases with vb|⟨vb,va,vr,vk,vt,vu⟩
    ·linarith only[h.bi,h.q.ha,dt,h.so,h.q.hv.1,high.eq,h.oddLimit,A,un,bucket,h.q.hv.2,h.q.he.1,cc,lev]
    ·linarith only[va,ie,cc,h.so,h.q.he.2,A,h.oddLimit,bucket,vb,h.bi,high.eq,dt,lev,un]
   ·rcases h.vCases with vb|⟨vb,va,vr,vk,vt,vu⟩
    ·linarith only[cm,h.oddLimit,A,ie,bucket,un,h.q.ha,high.eq,h.so,h.bi,h.q.he.2,dt,h.q.hv.1,lev]
    ·linarith only[va,dt,high.eq,ie,h.b0,h.q.he.2,h.so,vb,bucket,hw]
   ·rcases h.vCases with vb|⟨vb,va,vr,vk,vt,vu⟩
    ·linarith only[h.so,h.q.hv.1,h.q.ha,h.q.hv.2,dt,h.b0,hw,high.eq,lev,bucket]
    ·linarith only[vb,h.so,hw,h.q.he.2,h.b0,high.eq,ie,bucket,dt,va,lev]
  ·rcases h.bucket hg with bucket|⟨bucket,cc⟩|⟨bucket,cc⟩|⟨bucket,cc⟩
   ·rcases h.vCases with vb|⟨vb,va,vr,vk,vt,vu⟩
    ·linarith only[un,h.q.he.1,h.bi,h.q.hc,high.w5,lm,high.eq,bucket,dt,h.q.hv.2,A,ya,vb,lev]
    ·linarith only[ie,A,high.w2,un,dt,h.bi,vb,va,h.q.hc,h.oddLimit,bucket,high.eq,h.q.hi,lev]
   ·rcases h.vCases with vb|⟨vb,va,vr,vk,vt,vu⟩
    ·linarith only[high.w5,ya,A,h.bi,un,high.eq,h.q.he.1,h.q.hv.2,h.so,cc,bucket,lev,high.w2,h.q.hv.1]
    ·linarith only[bucket,h.so,h.bi,h.oddLimit,high.w2,cc,h.q.he.2,un,va,vb,high.eq,A,ie,lev]
   ·rcases h.vCases with vb|⟨vb,va,vr,vk,vt,vu⟩
    ·linarith only[bucket,h.q.hv.1,high.eq,un,la,cm,lm,h.so,h.q.he.2,ya,A,h.bi,ie,lev]
    ·linarith only[high.w2,h.bi,h.so,vb,bucket,ya,h.q.he.2,ie,va,high.eq,cm,A,un,lev]
   ·rcases h.vCases with vb|⟨vb,va,vr,vk,vt,vu⟩
    ·linarith only[cm,h.bi,cc,high.w5,un,A,ya,h.q.hv.2,ie,high.w2,high.eq,h.so,h.q.hv.1,lev]
    ·linarith only[vb,va,high.eq,h.bi,h.q.he.2,cm,h.so,ya,ie,un,cc,A,high.w2,lev]
end ProximityPrize.SubmissionBinaryLower.B6430Wall1R.Point39
