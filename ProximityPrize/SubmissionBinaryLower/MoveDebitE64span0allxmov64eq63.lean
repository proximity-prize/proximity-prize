import ProximityPrize.SubmissionBinaryLower.PriceSiteF128y60
import ProximityPrize.SubmissionBinaryLower.PriceSiteF128y60


set_option Elab.async false
namespace ProximityPrize.SubmissionBinaryLower.B6430Wall1R.Point39
set_option autoImplicit false
set_option maxHeartbeats 42000000
set_option maxRecDepth 7200
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
theorem debitE64span0allxmov64eq:EvenRules53 64 ⟨413645262461,270748499823,-283414833037,139692781416,97951398037,-78143339488,-135784905379,4729188413,34634783390,45796475179,0,30,200,0,0,0,0⟩:=by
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
     ·linarith only[h.so,h.q.hr,yn,h.q.hi,h.q.hc,h.bi,vb,s2,s1,un,A]
     ·rcases splitGap53 h.q.hp (by decide) 0 with s3|s3
      ·linarith only[h.q.hv.1,erz,s3,s2,A,h.bi,un,yn,h.q.hc,h.q.he.1,h.so]
      ·linarith only[h.q.hi,t,h.q.hv.1,un,h.bi,az,A,s3,ay,h.q.hc,s1,h.so]
    ·linarith only[un,h.so,h.q.hv.1,A,h.q.hc,erz,s1,h.b0,t,h.bi,yn]
   ·obtain ⟨we,wr,ww,_⟩:=hz.hv vb
    linarith only[yn,A,h.q.hi,h.so,h.bi,we,un,ww,h.q.hc,vb,wr]
  ·linarith only[A,h.so,erz,t,un,h.q.he.1,h.bi,h.b0,h.q.hv.1,h.q.hc,yn,lev]
  ·linarith only[h.q.he.2,A,un,kwz,yn,h.q.hv.1,h.q.hi,h.q.hc,h.bi,h.so,t,lev]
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
   ·linarith only[h.q.hi,h.q.he.2,un,h.q.hv.1,A,h.so,dt,h.bi,h.q.hc,yn,lev,hg,h.q.hr]
   ·linarith only[h.q.hi,h.q.he.2,un,hg,h.q.hK,yn,h.q.hc,h.bi,vb,A,dt,h.so,lev]
  ·rcases h.vCases with vb|⟨vb,va,vr,vk,vt,vu⟩
   ·linarith only[A,yn,hw,hg,re,h.q.hc,h.so,dt,un,h.q.hi,h.bi,vb,lev]
   ·linarith only[h.q.hi,A,dt,hg,h.bi,h.q.hc,h.so,yn,un,vb,h.q.he.2,vr,lev]
  ·rcases h.vCases with vb|⟨vb,va,vr,vk,vt,vu⟩
   ·linarith only[hw,vb,A,h.bi,un,h.so,h.q.he.2,h.q.hc,h.q.hi,hg,dt,yn,lev]
   ·linarith only[h.q.he.2,yn,A,hg,h.q.hi,h.q.hc,dt,h.so,un,h.bi,hw,vb,lev]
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
  ·rcases h.mains60 high with ⟨pp0,pp1⟩|⟨pp0,pp1,pp2,pp3⟩|⟨pp0,pp1,pp2,pp3⟩|⟨pp0,pp1,pp2,pp3,pp4⟩|⟨pp0,pp1,pp2,pp3,pp4⟩
   ·rcases splitGap53 h.q.hp (by decide) (25) with cut0|cut0
    ·linarith only[lev,dt,high.eq,la,h.b0,h.q.hv.1,yn,h.so,h.q.hc,cut0,h.q.he.2,hg,pp0,un]
    ·linarith only[yn,h.q.hc,h.q.hv.1,dt,h.bi,cut0,h.limit,h.q.he.1,h.so,pp0,h.q.hi,lev,un,high.eq]
   ·rcases splitGap53 h.q.hp (by decide) (25) with cut0|cut0
    ·linarith only[A,un,la,lev,h.q.hc,h.b0,h.q.hv.1,dt,cut0,hg,h.q.he.2,yn,h.so,high.eq]
    ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (0) with cut1|cut1
     ·linarith only[ay,cm,dt,cut1,cut0,h.bi,lev,h.so,ie,h.q.hv.1,h.q.hi,A,un,high.eq]
     ·linarith only[h.q.hc,h.q.hi,cut0,dt,h.bi,hg,cut1,h.q.hv.1,A,h.so,lev,ya,high.eq,un]
   ·linarith only[h.b0,hg,h.q.hv.1,high.eq,un,h.q.hc,h.q.hi,h.so,A,pp2,h.q.he.2,yn,dt,lev]
   ·linarith only[hg,h.so,h.q.ha,ay,pp1,un,dt,h.b0,high.eq,h.q.hc,ie,h.q.hv.1,A,lev]
   ·linarith only[A,high.eq,un,hg,ay,h.q.hv.1,pp1,dt,h.so,h.q.hc,h.b0,h.q.ha,ie,lev]
  ·rcases h.bucket hg with bucket|⟨bucket,cc⟩|⟨bucket,cc⟩|⟨bucket,cc⟩
   ·rcases h.vCases with vb|⟨vb,va,vr,vk,vt,vu⟩
    ·rcases h.mains60 high with ⟨pp0,pp1⟩|⟨pp0,pp1,pp2,pp3⟩|⟨pp0,pp1,pp2,pp3⟩|⟨pp0,pp1,pp2,pp3,pp4⟩|⟨pp0,pp1,pp2,pp3,pp4⟩
     ·linarith only[h.q.hi,vb,h.bi,h.q.hc,lev,ay,pp0,bucket,high.w5,un,high.eq,h.q.he.1,lm,dt]
     ·linarith only[h.q.he.1,high.eq,A,h.q.hi,ay,dt,lm,pp1,h.bi,un,vb,h.q.hc,bucket,lev]
     ·linarith only[ay,h.bi,lm,bucket,pp1,A,high.w5,un,vb,dt,h.q.hi,high.eq,h.q.hc,lev]
     ·rcases splitGap53 h.q.hp (by decide) (22) with cut0|cut0
      ·linarith only[high.eq,bucket,lev,dt,h.q.hc,cut0,h.q.hi,ay,A,h.q.he.1,h.bi,vb,lm,un]
      ·linarith only[vb,h.bi,bucket,h.q.he.1,h.q.hi,A,high.eq,dt,ay,h.q.hc,high.w5,lev,cut0,un]
     ·rcases splitGap53 h.q.hp (by decide) (22) with cut0|cut0
      ·linarith only[lm,vb,un,cut0,h.q.he.1,lev,h.q.hc,h.q.hi,h.bi,dt,high.eq,ay,A,bucket]
      ·linarith only[h.bi,vb,bucket,h.q.hi,ay,h.q.hc,dt,h.q.he.1,high.w5,cut0,A,high.eq,un,lev]
    ·linarith only[yn,A,vb,high.w2,h.q.he.2,high.eq,h.q.hc,h.q.hi,h.bi,un,dt,va,bucket,lev]
   ·rcases h.vCases with vb|⟨vb,va,vr,vk,vt,vu⟩
    ·linarith only[dt,bucket,h.so,un,h.q.hv.1,high.eq,h.bi,h.q.he.2,h.q.hi,h.q.ha,yn,cc,A,lev]
    ·linarith only[dt,un,vb,A,h.so,h.q.hi,yn,h.bi,bucket,va,h.q.he.2,high.eq,cc,lev]
   ·rcases h.vCases with vb|⟨vb,va,vr,vk,vt,vu⟩
    ·linarith only[h.so,A,yn,un,h.q.ha,dt,high.eq,h.q.he.2,cm,hw,bucket,h.q.hv.1,h.bi,lev]
    ·linarith only[hw,va,ie,high.eq,bucket,h.q.he.2,h.b0,h.so,dt,vb]
   ·rcases h.vCases with vb|⟨vb,va,vr,vk,vt,vu⟩
    ·linarith only[dt,h.so,bucket,h.b0,hw,h.q.hv.1,h.q.hv.2,high.eq,h.q.ha,lev]
    ·linarith only[dt,hw,h.so,high.eq,bucket,ie,h.q.he.2,va,h.b0,vb,lev]
  ·rcases h.bucket hg with bucket|⟨bucket,cc⟩|⟨bucket,cc⟩|⟨bucket,cc⟩
   ·rcases h.vCases with vb|⟨vb,va,vr,vk,vt,vu⟩
    ·linarith only[un,h.so,A,h.q.hi,high.eq,h.q.hv.1,h.bi,h.q.hc,high.w2,bucket,high.w5,lev,ay,dt]
    ·linarith only[va,vb,dt,yn,high.eq,A,bucket,h.q.he.2,high.w2,un,h.q.hc,h.bi,h.q.hi,lev]
   ·rcases h.vCases with vb|⟨vb,va,vr,vk,vt,vu⟩
    ·linarith only[h.q.hi,high.eq,un,h.q.hv.1,A,bucket,h.q.he.2,high.w5,h.so,ay,cc,h.bi,high.w2,lev]
    ·linarith only[vb,h.bi,bucket,high.eq,cc,va,A,h.q.he.2,yn,h.so,high.w2,h.q.hi,un,lev]
   ·rcases h.vCases with vb|⟨vb,va,vr,vk,vt,vu⟩
    ·linarith only[ay,h.q.hv.1,high.eq,h.q.hi,A,h.bi,un,high.w5,bucket,high.w2,h.so,h.q.he.2,cm,lev]
    ·linarith only[h.q.hi,h.so,un,h.bi,cm,high.w2,vb,h.q.he.2,va,bucket,yn,high.eq,A,lev]
   ·rcases h.vCases with vb|⟨vb,va,vr,vk,vt,vu⟩
    ·linarith only[ay,cc,cm,un,h.so,high.w5,h.bi,h.q.hv.1,A,h.q.hi,high.w2,high.eq,h.q.he.2,lev]
    ·linarith only[high.eq,cm,un,high.w2,h.q.hi,h.bi,h.q.he.2,cc,h.so,A,va,yn,vb,lev]
end ProximityPrize.SubmissionBinaryLower.B6430Wall1R.Point39
