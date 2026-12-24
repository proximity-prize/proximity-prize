import ProximityPrize.SubmissionBinaryLower.Strong53


set_option Elab.async false
namespace ProximityPrize.SubmissionBinaryLower.B6430Wall1R.Point39
set_option autoImplicit false
set_option maxHeartbeats 42000000
set_option maxRecDepth 7200
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
theorem capE32brange00:EvenRules53 32 ⟨171386397145,22661534642,-298692603210,86196913004,63149389692,-38264899126,-85189482701,21418653858,21092616016,122514265799,0,5000000000030,200,0,0,0,0⟩:=by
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
     ·linarith only[h.q.hc,ut,h.so,s1,h.bi,A,s2,yn,vb,t,h.q.hr]
     ·rcases splitGap53 h.q.hp (by decide) 0 with s3|s3
      ·linarith only[s3,h.so,h.q.hc,h.q.hv.2,ut,s2,t,A,s1,h.q.hv.1,yn]
      ·linarith only[h.q.hc,h.q.hv.2,ay,ut,az,A,h.so,vb,h.bi,t,h.q.he.1,s3]
    ·linarith only[yn,ez,ut,erz,h.bi,h.q.hc,A,t,h.so,h.q.hv.1,s1]
   ·obtain ⟨we,wr,ww,_⟩:=hz.hv vb
    linarith only[we,h.q.hc,ww,wr,A,vb,vu,yn,h.so,h.bi,h.q.hv.2]
  ·linarith only[h.q.hv.2,t,h.q.hc,h.bi,yn,um,h.q.hv.1,erz,h.so,A,h.q.he.1,lev]
  ·linarith only[A,kwz,um,h.bi,t,h.q.hv.2,yn,h.q.he.2,h.q.hc,h.so,h.q.hv.1,lev]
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
   ·linarith only[dt,h.q.hv.2,hg,h.q.hK,um,h.so,A,yn,vb,h.q.hc,h.q.he.1,h.bi,lev]
   ·linarith only[h.q.he.2,vr,h.q.hc,dt,vb,ie,h.bi,h.so,A,hg,yn,lev,vu]
  ·rcases h.vCases with vb|⟨vb,va,vr,vk,vt,vu⟩
   ·linarith only[h.q.hc,ie,h.bi,yn,hw,vb,A,hg,re,h.so,ut,dt,lev]
   ·linarith only[h.q.hc,h.so,A,vb,vu,ie,hg,yn,h.bi,h.q.he.2,vr,dt,lev]
  ·rcases h.vCases with vb|⟨vb,va,vr,vk,vt,vu⟩
   ·linarith only[h.q.he.1,yn,h.q.hv.2,h.bi,A,dt,hw,um,h.q.hc,vb,hg,h.so,lev]
   ·linarith only[h.q.he.2,h.so,yn,h.bi,vb,hw,hg,dt,A,vu,ie,h.q.hc,lev]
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
  ·linarith only[h.bi,la,hg,dt,yn,ut,h.q.hv.1,h.q.hc,high.eq,A,h.q.he.2,h.so,ie,lev]
  ·rcases h.bucket hg with bucket|⟨bucket,cc⟩|⟨bucket,cc⟩|⟨bucket,cc⟩
   ·rcases h.vCases with vb|⟨vb,va,vr,vk,vt,vu⟩
    ·linarith only[vb,h.bi,high.eq,dt,ut,bucket,h.q.he.1,ie,h.q.hc,lm,ay,A,yn,lev]
    ·linarith only[A,dt,va,h.q.hi,vu,h.q.hc,high.eq,h.bi,high.w2,yn,ie,vb,bucket,lev]
   ·rcases h.vCases with vb|⟨vb,va,vr,vk,vt,vu⟩
    ·linarith only[h.q.hv.1,A,yn,h.q.he.1,um,bucket,h.q.ha,dt,h.q.hv.2,h.bi,high.eq,h.so,cc,lev]
    ·linarith only[A,vb,yn,h.so,ie,cc,bucket,va,vu,dt,h.bi,high.eq,lev,h.q.he.2]
   ·rcases h.vCases with vb|⟨vb,va,vr,vk,vt,vu⟩
    ·linarith only[h.bi,yn,A,dt,h.q.hv.1,bucket,ie,h.so,high.eq,h.q.he.2,cm,um,h.q.ha,lev]
    ·linarith only[ie,vb,h.so,h.b0,high.eq,hw,h.q.he.2,dt,va,bucket]
   ·rcases h.vCases with vb|⟨vb,va,vr,vk,vt,vu⟩
    ·linarith only[dt,h.q.hv.1,hw,bucket,high.eq,h.q.hv.2,h.b0,h.so,h.q.ha,lev]
    ·linarith only[h.b0,high.eq,h.so,va,vb,dt,h.q.he.2,hw,bucket,ie,lev]
  ·rcases h.bucket hg with bucket|⟨bucket,cc⟩|⟨bucket,cc⟩|⟨bucket,cc⟩
   ·rcases h.vCases with vb|⟨vb,va,vr,vk,vt,vu⟩
    ·linarith only[h.bi,lm,A,bucket,h.q.hr,dt,vb,ay,high.eq,h.q.hc,h.b0,lev,ie,ut]
    ·linarith only[dt,h.q.hi,ie,h.q.hc,high.eq,A,vu,vb,yn,va,bucket,high.w2,h.bi,lev]
   ·rcases h.vCases with vb|⟨vb,va,vr,vk,vt,vu⟩
    ·linarith only[ut,h.q.hv.1,h.bi,h.so,ay,high.w2,A,high.eq,bucket,h.q.ha,h.q.he.1,h.q.hv.2,cc,lev]
    ·linarith only[ie,h.so,high.eq,cc,vu,bucket,va,vb,h.bi,h.q.he.2,A,high.w2,yn,lev]
   ·rcases h.vCases with vb|⟨vb,va,vr,vk,vt,vu⟩
    ·linarith only[h.so,A,yn,ut,h.bi,high.eq,h.q.he.2,la,lm,bucket,ie,cm,vb,lev]
    ·linarith only[vu,high.eq,vb,h.bi,cm,h.so,yn,A,va,high.w2,bucket,ie,h.q.he.2,lev]
   ·rcases h.vCases with vb|⟨vb,va,vr,vk,vt,vu⟩
    ·linarith only[high.w2,A,h.bi,h.q.hv.2,yn,ut,cc,h.q.hv.1,ay,h.q.he.1,high.eq,cm,lev,h.so]
    ·linarith only[vu,cm,high.w2,cc,va,ie,A,h.bi,yn,vb,h.so,high.eq,h.q.he.2,lev]
end ProximityPrize.SubmissionBinaryLower.B6430Wall1R.Point39
