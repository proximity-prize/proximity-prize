import ProximityPrize.SubmissionBinaryLower.Extra53
import ProximityPrize.SubmissionBinaryLower.AffineZero68
set_option Elab.async false
set_option linter.all false
namespace ProximityPrize.SubmissionBinaryLower.B6430Wall1R.Point39
set_option autoImplicit false
set_option maxHeartbeats 29000000
set_option maxRecDepth 7200
theorem joined71x887h256:EvenRules53 256 ⟨9170945234,4130241303,-6155168893,2475753207,1788544950,-584855471,-2430304100,-181801621,596326042,5000,0,1800000006000,6000,0,0,0,0⟩:=by
 constructor
 ·intro k r e w a H c b v i p T u h lev hb0 hz cost
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ez,ezr,erz,kz,kwz,az,ar⟩:=h.noG hz
  linarith only[h.q.hc,h.q.he.1,h.q.hi,h.q.hv.1,h.bi,h.so,h.oddLimit,un,ut,ezr,erz]
 ·intro k r e w a H G c b v i p T u h lev hb0 hg ie hw
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have j1:=h.pay.pole.1;have j6:=h.q.he.2;have j9:=h.q.hc;have f1:=h.q.hi;have f4:=h.oddLimit
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  rcases h.vCases with q2|⟨q2,q4,q7,q8,q9,j0⟩
  ·rcases step53 k (0) with q1|q1
   ·rcases splitMultiple53 hb0 (by decide) (0) with q0|q0
    ·linarith only[j9,h.q.hv.1,h.q.hr,h.bi,h.so,f4,re,un,ut,hg,q1,q0]
    ·linarith only[h.q.hv.1,h.q.hv.2,hw,q1,q0]
   ·rcases splitGap53 h.q.hp (by decide) (0) with q0|q0
    ·linarith only[j9,j6,f1,h.bi,f4,un,ut,hg,hw,q2,q1,q0]
    ·linarith only[j9,j6,f1,h.bi,h.so,f4,un,ut,hg,hw,q2,q0]
  ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (0) with q1|q1
   ·rcases step53 k (2) with q0|q0
    ·linarith only[j9,j6,f1,h.bi,j1,un,hg,q2,q7,q8,q1,q0]
    ·rcases splitGap53 h.q.hp (by decide) (0) with q3|q3
     ·linarith only[j9,j6,f1,h.bi,j1,un,hg,hw,q2,q1,q0,q3]
     ·linarith only[j9,f1,h.bi,h.so,j1,un,hg,ie,hw,q2,q1,q3]
   ·linarith only[ya,q4,q1]
 ·intro k r e w a H G c b v i p T u h lev hb0 high
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have hg:=high.hi
  have ie:=high.src
  have hw:r+1≤w:=high.hw
  obtain ⟨lm,la,lb⟩:=h.peak high.toHigh53
  rcases h.vCases with q2|⟨q2,q4,q7,q8,q9,j0⟩
  ·rcases splitMultiple53 hb0 (by decide) (2) with q1|q1
   ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (0) with q0|q0
    ·rcases splitGap53 h.q.hp (by decide) (102) with q3|q3
     ·linarith only[h.q.hv.1,h.bi,h.so,un,ut,ay,cm,hg,la,high.eq,q1,q0,q3]
     ·linarith only[h.q.he.1,h.q.hi,h.bi,h.so,un,ut,ay,cm,high.eq,q2,q1,q0,q3]
    ·linarith only[h.q.he.2,h.q.hi,h.q.hv.1,h.bi,h.so,un,ut,ya,cm,hg,high.eq,q1,q0]
   ·rcases h.bucket hg with q0|⟨q0,q5⟩|⟨q0,q5⟩|⟨q0,q5⟩
    ·linarith only[h.q.hc,h.q.he.1,h.bi,un,ut,ya,ie,lm,high.eq,high.w5,q2,q1,q0]
    ·linarith only[h.q.hi,h.bi,h.so,un,ut,ya,lm,la,high.eq,high.w2,q2,q0,q5]
    ·linarith only[h.q.hi,h.bi,h.so,un,ut,ya,lm,la,high.eq,high.w2,q2,q0,q5]
    ·linarith only[h.q.hi,h.bi,h.so,un,ut,ya,cm,lm,la,high.eq,high.w2,q2,q5]
  ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (0) with q1|q1
   ·rcases splitMultiple53 hb0 (by decide) (2) with q0|q0
    ·linarith only[h.q.he.2,h.q.hi,h.bi,h.so,h.pay.pole.1,un,cm,hg,high.eq,q2,q4,q1,q0]
    ·rcases h.bucket hg with q3|⟨q3,q6⟩|⟨q3,q6⟩|⟨q3,q6⟩
     ·linarith only[h.q.hc,h.q.he.2,h.q.hi,h.bi,h.pay.pole.1,un,high.eq,high.w2,q2,q4,q1,q0,q3]
     ·linarith only[h.q.he.2,h.q.hi,h.bi,h.so,h.pay.pole.1,un,high.eq,high.w2,q2,q4,q1,q3,q6]
     ·linarith only[h.q.he.2,h.q.hi,h.bi,h.so,h.pay.pole.1,un,high.eq,high.w2,q2,q4,q1,q3,q6]
     ·linarith only[h.q.he.2,h.q.hi,h.bi,h.so,h.pay.pole.1,un,cm,high.eq,high.w2,q2,q4,q1,q6]
   ·linarith only[ya,q4,q1]
