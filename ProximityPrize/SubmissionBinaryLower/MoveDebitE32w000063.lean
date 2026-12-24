import ProximityPrize.SubmissionBinaryLower.PriceSiteF128y60
import ProximityPrize.SubmissionBinaryLower.PriceSiteF128y60


set_option Elab.async false
namespace ProximityPrize.SubmissionBinaryLower.B6430Wall1R.Point39
set_option autoImplicit false
set_option maxHeartbeats 42000000
set_option maxRecDepth 7200
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
theorem debitE32w0000:EvenRules53 32 ⟨223659639142,181978152313,-144870124923,70818048087,44706709942,-25688128586,-66662200663,0,17799643945,9461715938,182255226,23040858908,200,0,0,0,0⟩:=by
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
     ·linarith only[h.bi,h.q.hi,A,h.so,s2,un,h.q.hc,h.pay.pos,vb,s1,h.q.hr]
     ·rcases splitGap53 h.q.hp (by decide) 0 with s3|s3
      ·linarith only[s2,un,h.so,h.bi,h.q.hv.1,erz,s3,h.pay.pos,A,h.q.hc,h.q.he.1]
      ·linarith only[t,h.so,h.q.hv.1,h.q.hi,s1,h.pay.pos,A,h.b0,s3,un,h.q.hc]
    ·linarith only[h.bi,s1,t,h.q.hv.1,h.pay.pos,A,h.q.hc,h.so,erz,un,h.q.hi]
   ·obtain ⟨we,wr,ww,_⟩:=hz.hv vb
    linarith only[h.bi,vb,we,h.q.hc,un,h.q.hi,h.pay.pos,h.so,wr,ww,A]
  ·linarith only[erz,h.so,un,h.q.hv.1,h.q.hc,h.q.he.1,t,A,h.q.hi,rb,h.bi,lev]
  ·linarith only[h.pay.pos,t,un,h.q.hi,h.so,h.q.he.2,kwz,h.q.hv.1,h.b0,A,lev,h.q.hc]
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
   ·linarith only[h.so,hg,h.q.hr,h.q.hi,A,h.q.hc,h.q.he.2,h.b0,dt,rb,h.q.hv.1,lev,un]
   ·linarith only[dt,un,h.q.hK,h.bi,rb,h.q.he.2,h.q.hc,h.so,h.q.hi,A,vb,lev,hg]
  ·rcases h.vCases with vb|⟨vb,va,vr,vk,vt,vu⟩
   ·linarith only[h.q.hc,re,h.q.hi,A,h.q.hv.1,h.bi,h.so,hg,dt,hw,un,lev,h.pay.pos]
   ·linarith only[hg,A,un,dt,h.b0,vr,h.so,vb,h.q.hc,h.q.he.2,h.q.hi,h.pay.pos,lev]
  ·rcases h.vCases with vb|⟨vb,va,vr,vk,vt,vu⟩
   ·linarith only[h.q.he.2,vb,h.bi,rb,h.so,dt,h.q.hi,hw,h.q.hc,un,hg,A,lev]
   ·linarith only[h.q.hi,h.so,un,hg,hw,h.q.he.2,dt,h.bi,A,vb,rb,h.q.hc,lev]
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
   ·rcases splitGap53 h.q.hp (by decide) (12) with cut0|cut0
    ·linarith only[h.q.ha,h.q.he.2,cut0,lev,hg,pp0,h.pay.pos,h.b0,h.so,h.q.hc,high.eq,un,dt,h.q.hv.1]
    ·linarith only[high.eq,h.pay.pos,dt,h.limit,h.so,h.q.hi,cut0,pp0,h.q.he.1,h.q.hv.1,un,h.q.hc,h.b0,lev]
   ·rcases splitGap53 h.q.hp (by decide) (12) with cut0|cut0
    ·linarith only[h.q.hc,dt,A,h.pay.pos,cut0,h.q.ha,hg,h.b0,h.q.he.2,un,h.q.hv.1,high.eq,h.so,lev]
    ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (0) with cut1|cut1
     ·rcases step53 k (19) with cut2|cut2
      ·rcases splitMultiple53 hb0 (by have:=h.q.hH;omega) (1) with cut3|cut3
       ·linarith only[h.so,h.pay.pos,h.q.hv.1,A,high.eq,cut3,hw,h.q.hc,hg,h.b0,h.q.ha,un,lev,h.q.he.2]
       ·linarith only[cut3,cut0,h.limit,un,high.eq,h.b0,cut2,ie,h.q.hc,h.pay.pos,h.q.hv.1,lev,h.so,A]
      ·rcases step53 e (0) with cut3|cut3
       ·linarith only[cut3,ie,lev,h.q.hc,h.q.hi,A,h.so,un,high.eq,dt,h.bi,h.pay.pos,cut2,h.limit]
       ·rcases step53 v (0) with cut4|cut4
        ·linarith only[high.eq,h.pay.pos,cut4,un,ay,cm,h.so,cut2,cut1,A,h.q.he.2,h.q.hi,h.bi,dt,lev]
        ·linarith only[cut4,un,A,dt,cut3,h.so,h.q.hi,h.limit,high.eq,h.b0,h.pay.pos,h.q.hc,cut0,lev]
     ·rcases step53 e (0) with cut2|cut2
      ·rcases splitGap53 h.q.hp (by decide) (13) with cut3|cut3
       ·linarith only[high.eq,cut1,hg,cut2,h.q.hv.1,h.so,lev,h.q.hv.2,h.b0,ya,cut3,dt]
       ·linarith only[cut3,dt,h.q.he.1,h.limit,h.b0,A,h.q.hc,h.q.hv.1,h.q.hi,h.so,h.pay.pos,un,high.eq,lev]
      ·rcases step53 k (19) with cut3|cut3
       ·linarith only[cut1,h.pay.pos,h.so,A,high.eq,lev,un,h.b0,cut3,h.q.hc,cut2,h.q.hv.1,cut0,hg,ya]
       ·rcases step53 v (0) with cut4|cut4
        ·rcases splitGap53 h.q.hp (by decide) (13) with cut5|cut5
         ·linarith only[high.eq,dt,cut3,un,cut5,h.q.hc,A,lev,cut4,h.bi,h.q.hi,h.limit,h.q.he.2,h.pay.pos]
         ·linarith only[h.limit,h.q.hv.1,h.pay.pos,h.q.hc,h.so,un,cut2,A,cut5,h.q.hi,dt,h.b0,high.eq,lev]
        ·linarith only[cut1,h.so,A,h.q.hc,ya,hg,dt,h.pay.pos,high.eq,h.q.he.2,un,h.b0,h.q.hi,cut4,lev]
   ·linarith only[dt,h.pay.floor,un,h.q.hv.1,high.eq,h.q.hc,h.b0,pp2,h.so,hg,A,h.q.hi,h.q.he.2,lev]
   ·linarith only[un,h.so,hg,h.q.hc,A,dt,h.q.hv.1,ie,high.eq,pp3,pp1,h.q.hr,h.b0,lev]
   ·linarith only[h.so,h.q.hr,un,pp3,dt,A,h.q.hc,h.q.hv.1,h.b0,hg,pp1,high.eq,lev,ie]
  ·rcases h.bucket hg with bucket|⟨bucket,cc⟩|⟨bucket,cc⟩|⟨bucket,cc⟩
   ·rcases h.vCases with vb|⟨vb,va,vr,vk,vt,vu⟩
    ·rcases h.mains60 high with ⟨pp0,pp1⟩|⟨pp0,pp1,pp2,pp3⟩|⟨pp0,pp1,pp2,pp3⟩|⟨pp0,pp1,pp2,pp3,pp4⟩|⟨pp0,pp1,pp2,pp3,pp4⟩
     ·linarith only[h.bi,h.q.he.1,high.w5,un,h.q.hc,lev,h.q.hi,high.w2,vb,high.eq,pp0,pp1,bucket,dt]
     ·linarith only[bucket,un,dt,h.q.hi,vb,h.q.he.2,pp1,A,h.bi,pp3,lev,h.q.hc,lm,high.eq]
     ·rcases splitGap53 h.q.hp (by decide) (11) with cut0|cut0
      ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (1) with cut1|cut1
       ·rcases step53 e (0) with cut2|cut2
        ·linarith only[h.q.hi,pp1,vb,cut2]
        ·linarith only[cut2,h.bi,high.eq,lm,h.q.hi,cut0,vb,A,bucket,h.q.hc,pp3,dt,lev,un]
       ·linarith only[hg,pp1,high.eq,h.q.he.2,high.w5,cut1,ya,cut0,lev,vb]
      ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (3) with cut1|cut1
       ·rcases step53 e (0) with cut2|cut2
        ·linarith only[cut2,h.q.hi,pp1,vb]
        ·linarith only[high.w5,cut2,dt,cut0,bucket,vb,h.bi,A,high.eq,lev,un,h.q.hc,h.q.hi,pp3]
       ·rcases splitGap53 h.q.hp (by decide) (12) with cut2|cut2
        ·linarith only[h.q.he.2,cut2,high.w5,cut1,hg,high.eq,h.q.hv.2,h.q.hv.1,lev,ya]
        ·linarith only[h.bi,dt,bucket,un,pp1,cut2,high.eq,high.w5,lev,h.q.hc,h.pay.floor,h.q.hi,A,vb]
     ·rcases splitGap53 h.q.hp (by decide) (11) with cut0|cut0
      ·linarith only[lm,lev,ie,h.bi,bucket,vb,dt,cut0,high.eq,pp1,pp3,A,h.q.hc,un]
      ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (2) with cut1|cut1
       ·linarith only[h.q.hc,A,h.q.he.1,bucket,un,h.bi,h.q.hi,cut1,high.eq,pp3,ay,dt,lev,cut0,vb]
       ·rcases splitGap53 h.q.hp (by decide) (12) with cut2|cut2
        ·linarith only[pp3,dt,high.w5,bucket,vb,cut2,lev,un,h.q.hc,ie,h.bi,A,ya,high.eq,cut1]
        ·linarith only[un,high.w5,vb,h.q.hc,dt,cut2,pp3,bucket,h.q.hi,high.eq,h.q.he.1,lev,h.bi,A]
     ·rcases splitGap53 h.q.hp (by decide) (11) with cut0|cut0
      ·linarith only[bucket,lm,lev,ie,pp3,dt,cut0,A,vb,pp1,high.eq,h.bi,h.q.hc,un]
      ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (2) with cut1|cut1
       ·linarith only[dt,cut1,h.q.hi,un,ay,A,high.eq,vb,h.bi,lev,bucket,h.q.hc,pp3,cut0,h.q.he.1]
       ·rcases splitGap53 h.q.hp (by decide) (12) with cut2|cut2
        ·linarith only[dt,h.bi,h.q.hc,ie,bucket,ya,vb,un,high.eq,A,cut2,cut1,lev,pp3,high.w5]
        ·linarith only[bucket,h.bi,vb,high.w5,un,h.q.hc,A,dt,pp3,h.q.hi,high.eq,h.q.he.1,cut2,lev]
    ·linarith only[h.bi,un,A,high.eq,h.pay.floor,dt,bucket,h.q.he.2,h.q.hi,lev,high.w2,h.q.hc,va,vb]
   ·rcases h.vCases with vb|⟨vb,va,vr,vk,vt,vu⟩
    ·linarith only[h.q.hi,h.pay.pos,h.q.ha,A,un,h.so,cc,h.b0,h.q.hv.1,dt,h.q.he.2,high.eq,bucket,lev]
    ·linarith only[h.so,dt,h.q.he.2,bucket,h.b0,va,A,h.q.hi,un,high.eq,cc,h.pay.pos,lev,vb]
   ·rcases h.vCases with vb|⟨vb,va,vr,vk,vt,vu⟩
    ·linarith only[high.eq,cm,h.so,h.q.he.2,A,hw,h.q.hv.1,h.b0,un,h.q.ha,dt,h.pay.pos,bucket,lev]
    ·linarith only[h.q.he.2,vb,hw,va,h.so,ie,bucket,high.eq,h.b0,dt]
   ·rcases h.vCases with vb|⟨vb,va,vr,vk,vt,vu⟩
    ·linarith only[h.b0,hw,h.so,h.q.hv.1,dt,bucket,h.q.ha,h.q.hv.2,lev,high.eq]
    ·linarith only[hw,h.so,high.eq,va,vb,h.q.he.2,h.b0,bucket,ie,dt,lev]
  ·rcases h.bucket hg with bucket|⟨bucket,cc⟩|⟨bucket,cc⟩|⟨bucket,cc⟩
   ·rcases h.vCases with vb|⟨vb,va,vr,vk,vt,vu⟩
    ·linarith only[high.eq,h.q.he.1,high.w2,dt,high.w5,A,h.q.hi,bucket,h.q.hc,vb,h.bi,un,h.pay.floor,lev]
    ·linarith only[h.q.hc,h.q.he.2,bucket,high.eq,dt,va,A,h.q.hi,h.bi,vb,un,high.w2,h.pay.floor,lev]
   ·rcases h.vCases with vb|⟨vb,va,vr,vk,vt,vu⟩
    ·linarith only[un,h.q.he.2,high.w5,h.q.hv.1,high.w2,h.so,h.q.hi,bucket,A,h.pay.pos,cc,h.bi,lev]
    ·linarith only[h.pay.pos,high.eq,h.bi,h.q.hi,cc,h.so,A,h.q.he.2,va,bucket,high.w2,vb,un,lev]
   ·rcases h.vCases with vb|⟨vb,va,vr,vk,vt,vu⟩
    ·linarith only[bucket,h.q.hi,lm,h.bi,A,vb,h.so,h.pay.pos,un,h.q.ha,la,cm,high.eq,lev]
    ·linarith only[cm,h.so,high.eq,vb,h.pay.pos,h.q.he.2,A,h.q.hi,va,high.w2,un,bucket,h.bi,lev]
   ·rcases h.vCases with vb|⟨vb,va,vr,vk,vt,vu⟩
    ·linarith only[h.q.hi,h.q.he.2,cm,cc,h.so,un,h.pay.pos,h.q.hv.1,h.bi,high.w5,A,high.w2,lev]
    ·linarith only[cm,A,h.bi,h.q.he.2,h.so,h.q.hi,high.eq,un,high.w2,cc,h.pay.pos,va,vb,lev]
end ProximityPrize.SubmissionBinaryLower.B6430Wall1R.Point39
