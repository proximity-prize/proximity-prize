import ProximityPrize.SubmissionBinaryLower.AffineZero68
set_option Elab.async false

section ProofsPriceNativeE1024x69
set_option linter.all false
namespace ProximityPrize.SubmissionBinaryLower.B6430Wall1R.Point39
set_option autoImplicit false
set_option maxHeartbeats 24000000
set_option maxRecDepth 7200
theorem SpanE1024new69:EvenRules53 1024 ⟨14215442,11107347,-10684302,5000429,3754182,-6279375,-4982801,0,1225929,2000,0,6000,6000,0,0,0,0⟩:=by
 constructor
 ·intro k r e w a H c b v i p T u h lev hb0 hz cost
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ez,ezr,erz,kz,kwz,az,ar⟩:=h.noG hz
  rcases cost with d0x0|d0x0|d0x0
  ·linarith only[h.q.hc,h.q.hi,h.q.hv.1,h.bi,h.so,un,ut,ezr,erz,d0x0]
  ·linarith only[h.q.hc,h.q.he.1,h.q.hi,h.q.hv.1,h.bi,h.so,un,ut,erz,d0x0]
  ·linarith only[h.q.hc,h.q.he.2,h.q.hi,h.q.hv.1,h.b0,h.so,un,ut,kwz,d0x0]
 ·intro k r e w a H G c b v i p T u h lev hb0 hg ie hw
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  linarith only[h.q.hc,h.q.he.2,h.q.hi,h.bi,h.so,re,un,ut,uv,hg,hw]
 ·intro k r e w a H G c b v i p T u h lev hb0 high
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have hg:=high.hi
  have ie:=high.src
  have hw:r+1≤w:=high.hw
  obtain ⟨lm,la,lb⟩:=h.peak high.toHigh53
  rcases h.vCases with d0x0|⟨d0x0,d0x1,d0x2,d0x3,d0x4,d0x5⟩
  ·rcases splitMultiple53 hb0 (by decide) (2) with d1x0|d1x0
   ·linarith only[h.q.he.2,h.q.hi,h.q.hv.1,h.b0,h.so,un,ut,cm,hg,la,high.eq,d1x0]
   ·rcases h.bucket hg with d2x0|⟨d2x0,d2x1⟩|⟨d2x0,d2x1⟩|⟨d2x0,d2x1⟩
    ·linarith only[h.q.hc,h.q.he.2,h.q.hi,h.bi,un,ut,lm,high.eq,high.w5,d0x0,d1x0,d2x0]
    ·linarith only[h.q.he.2,h.q.hi,h.b0,h.so,un,ut,lm,la,high.eq,d0x0,d2x0,d2x1]
    ·linarith only[h.q.he.2,h.q.hi,h.b0,h.so,un,ut,lm,la,high.eq,d0x0,d2x0,d2x1]
    ·linarith only[h.q.he.2,h.q.hi,h.b0,h.so,un,ut,cm,lm,la,high.eq,d0x0,d2x1]
  ·rcases splitMultiple53 hb0 (by decide) (2) with d1x0|d1x0
   ·linarith only[h.q.he.2,h.q.hi,h.b0,h.so,h.pay.pole.1,un,cm,hg,high.eq,d0x0,d0x1,d1x0]
   ·rcases h.bucket hg with d2x0|⟨d2x0,d2x1⟩|⟨d2x0,d2x1⟩|⟨d2x0,d2x1⟩
    ·linarith only[h.q.hc,h.q.he.2,h.q.hi,h.bi,h.pay.pole.1,un,high.eq,high.w2,d0x0,d0x1,d1x0,d2x0]
    ·linarith only[h.q.he.2,h.q.hi,h.bi,h.so,h.pay.pole.1,un,high.eq,high.w2,d0x0,d0x1,d2x0,d2x1]
    ·linarith only[h.q.he.2,h.q.hi,h.bi,h.so,h.pay.pole.1,un,high.eq,high.w2,d0x0,d0x1,d2x0,d2x1]
    ·linarith only[h.q.he.2,h.q.hi,h.bi,h.so,h.pay.pole.1,un,cm,high.eq,high.w2,d0x0,d0x1,d2x1]

end ProximityPrize.SubmissionBinaryLower.B6430Wall1R.Point39
end ProofsPriceNativeE1024x69

section ProofsPriceNativeE512x69
set_option linter.all false
namespace ProximityPrize.SubmissionBinaryLower.B6430Wall1R.Point39
set_option autoImplicit false
set_option maxHeartbeats 24000000
set_option maxRecDepth 7200
theorem SpanE512new69:EvenRules53 512 ⟨14225258,11112254,-10689023,5003962,3754514,-3606159,-4992514,0,1236553,2000,0,6000,6000,0,0,0,0⟩:=by
 constructor
 ·intro k r e w a H c b v i p T u h lev hb0 hz cost
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ez,ezr,erz,kz,kwz,az,ar⟩:=h.noG hz
  linarith only[h.q.hc,h.q.hi,h.q.hv.1,h.q.hs,h.bi,h.so,un,ut,ezr,erz]
 ·intro k r e w a H G c b v i p T u h lev hb0 hg ie hw
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  linarith only[h.q.hc,h.q.he.2,h.q.hi,h.bi,h.so,re,un,ut,uv,hg,hw]
 ·intro k r e w a H G c b v i p T u h lev hb0 high
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have hg:=high.hi
  have ie:=high.src
  have hw:r+1≤w:=high.hw
  obtain ⟨lm,la,lb⟩:=h.peak high.toHigh53
  rcases h.vCases with d0x0|⟨d0x0,d0x1,d0x2,d0x3,d0x4,d0x5⟩
  ·rcases splitGap53 h.q.hp (by decide) (170) with d1x0|d1x0
   ·rcases splitMultiple53 hb0 (by decide) (2) with d2x0|d2x0
    ·linarith only[h.q.he.2,h.q.hv.1,h.q.hv.2,h.q.ha,h.b0,h.so,hg,high.eq,d1x0,d2x0]
    ·linarith only[h.q.he.2,h.q.hv.1,h.q.ha,h.bi,un,ut,cm,hg,lm,high.w2,d1x0,d2x0]
   ·rcases h.bucket hg with d2x0|⟨d2x0,d2x1⟩|⟨d2x0,d2x1⟩|⟨d2x0,d2x1⟩
    ·rcases splitMultiple53 hb0 (by decide) (2) with d3x0|d3x0
     ·linarith only[h.q.hc,h.q.he.2,h.q.hi,h.q.hv.1,h.b0,h.so,un,ut,hg,la,high.eq,d3x0]
     ·linarith only[h.q.hc,h.q.he.1,h.q.hi,h.bi,un,ut,lm,high.eq,high.w5,d0x0,d2x0,d3x0]
    ·linarith only[h.q.he.2,h.q.hi,h.b0,h.so,un,ut,lm,la,high.eq,d0x0,d2x0,d2x1]
    ·linarith only[h.q.he.2,h.q.hi,h.b0,h.so,un,ut,lm,la,high.eq,d0x0,d2x0,d2x1]
    ·linarith only[h.q.he.2,h.q.hi,h.b0,h.so,un,ut,cm,lm,la,high.eq,d0x0,d2x1]
  ·rcases splitMultiple53 hb0 (by decide) (2) with d1x0|d1x0
   ·linarith only[h.q.he.2,h.q.hi,h.b0,h.so,h.pay.pole.1,un,cm,hg,high.eq,d0x0,d0x1,d1x0]
   ·rcases h.bucket hg with d2x0|⟨d2x0,d2x1⟩|⟨d2x0,d2x1⟩|⟨d2x0,d2x1⟩
    ·linarith only[h.q.hc,h.q.he.2,h.q.hi,h.bi,h.pay.pole.1,un,high.eq,high.w2,d0x0,d0x1,d1x0,d2x0]
    ·linarith only[h.q.he.2,h.q.hi,h.bi,h.so,h.pay.pole.1,un,high.eq,high.w2,d0x0,d0x1,d2x0,d2x1]
    ·linarith only[h.q.he.2,h.q.hi,h.bi,h.so,h.pay.pole.1,un,high.eq,high.w2,d0x0,d0x1,d2x0,d2x1]
    ·linarith only[h.q.he.2,h.q.hi,h.bi,h.so,h.pay.pole.1,un,cm,high.eq,high.w2,d0x0,d0x1,d2x1]

end ProximityPrize.SubmissionBinaryLower.B6430Wall1R.Point39
end ProofsPriceNativeE512x69

section ProofsPriceNativeE2048x69
set_option linter.all false
namespace ProximityPrize.SubmissionBinaryLower.B6430Wall1R.Point39
set_option autoImplicit false
set_option maxHeartbeats 24000000
set_option maxRecDepth 7200
theorem SpanE2048new69 {P:ℤ} (hp0:2048≤P):EvenRules53 P ⟨14215442,11107347,-10684302,5000429,3754182,-6279375,-4982801,0,1225929,2000,0,6000,6000,0,0,0,0⟩:=by
 constructor
 ·intro k r e w a H c b v i p T u h lev hb0 hz cost
  have hmin:2048≤H:=by unfold Level53 at lev;split at lev<;>omega
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have h4:4∣k-r+w:=by have :=dvd_trans h.hd hb0;omega
  have hwke:2∣k+w-e:=by have:=h.q.hp;omega
  obtain ⟨ez,ezr,erz,kz,kwz,az,ar⟩:=h.noG hz
  rcases cost with d0x0|d0x0|d0x0
  ·linarith only[h.q.hc,h.q.hi,h.q.hv.1,h.bi,h.so,un,ut,ezr,erz,d0x0]
  ·linarith only[h.q.hc,h.q.he.1,h.q.hi,h.q.hv.1,h.bi,h.so,un,ut,hmin,erz,d0x0]
  ·linarith only[h.q.hc,h.q.he.2,h.q.hi,h.q.hv.1,h.b0,h.so,un,ut,hmin,kwz,d0x0]
 ·intro k r e w a H G c b v i p T u h lev hb0 hg ie hw
  have hmin:2048≤H:=by unfold Level53 at lev;split at lev<;>omega
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have h4:4∣k-r+w:=by have :=dvd_trans h.hd hb0;omega
  have hwke:2∣k+w-e:=by have:=h.q.hp;omega
  linarith only[h.q.hc,h.q.he.2,h.q.hi,h.bi,h.so,re,un,ut,uv,hmin,hg,hw]
 ·intro k r e w a H G c b v i p T u h lev hb0 high
  have hmin:2048≤H:=by unfold Level53 at lev;split at lev<;>omega
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have h4:4∣k-r+w:=by have :=dvd_trans h.hd hb0;omega
  have hwke:2∣k+w-e:=by have:=h.q.hp;omega
  have hg:=high.hi
  have ie:=high.src
  have hw:r+1≤w:=high.hw
  obtain ⟨lm,la,lb⟩:=h.peak high.toHigh53
  have g4:16∣G:=dvd_trans h.hd h.hg
  have hgap:4∣w-r-a+2*e:=by have:=h.q.hp;have:=high.eq;omega
  have htri:2∣3*r-2*G-e:=by have:=h.q.hp;omega
  have hkpe:4∣k+a+2*e:=by omega
  have hgre:2∣w-2*r-a+3*e:=by have:=h.q.hp;omega
  have hrp:2∣r-G-e:=by have:=h.q.hp;omega
  rcases h.vCases with d0x0|⟨d0x0,d0x1,d0x2,d0x3,d0x4,d0x5⟩
  ·rcases splitMultiple53 hb0 (by omega) (2) with d1x0|d1x0
   ·linarith only[h.q.hc,h.q.he.2,h.q.hi,h.q.hv.1,h.b0,h.so,un,ut,hmin,hg,la,high.eq,d1x0]
   ·rcases h.bucket hg with d2x0|⟨d2x0,d2x1⟩|⟨d2x0,d2x1⟩|⟨d2x0,d2x1⟩
    ·linarith only[h.q.hc,h.q.he.2,h.q.hi,h.bi,un,ut,hmin,lm,high.eq,high.w5,d0x0,d1x0,d2x0]
    ·linarith only[h.q.he.2,h.q.hi,h.b0,h.so,un,ut,hmin,lm,la,high.eq,d0x0,d2x0,d2x1]
    ·linarith only[h.q.he.2,h.q.hi,h.b0,h.so,un,ut,cm,hmin,lm,la,high.eq,d0x0,d2x0]
    ·linarith only[h.q.he.2,h.q.hi,h.b0,h.so,un,ut,cm,hmin,lm,la,high.eq,d0x0,d2x1]
  ·rcases splitMultiple53 hb0 (by omega) (2) with d1x0|d1x0
   ·linarith only[h.q.hc,h.q.he.2,h.q.hi,h.b0,h.so,h.pay.pole.1,un,hmin,hg,high.eq,d0x0,d0x1,d1x0]
   ·rcases h.bucket hg with d2x0|⟨d2x0,d2x1⟩|⟨d2x0,d2x1⟩|⟨d2x0,d2x1⟩
    ·linarith only[h.q.hc,h.q.he.2,h.q.hi,h.bi,h.pay.pole.1,un,hmin,high.eq,high.w2,d0x0,d0x1,d1x0,d2x0]
    ·linarith only[h.q.he.2,h.q.hi,h.bi,h.so,h.pay.pole.1,un,hmin,high.eq,high.w2,d0x0,d0x1,d2x0,d2x1]
    ·linarith only[h.q.he.2,h.q.hi,h.bi,h.so,h.pay.pole.1,un,cm,hmin,high.eq,high.w2,d0x0,d0x1,d2x0]
    ·linarith only[h.q.he.2,h.q.hi,h.bi,h.so,h.pay.pole.1,un,cm,hmin,high.eq,high.w2,d0x0,d0x1,d2x1]

end ProximityPrize.SubmissionBinaryLower.B6430Wall1R.Point39
end ProofsPriceNativeE2048x69

section ProofsPriceNativeE128x69
set_option linter.all false
namespace ProximityPrize.SubmissionBinaryLower.B6430Wall1R.Point39
set_option autoImplicit false
set_option maxHeartbeats 24000000
set_option maxRecDepth 7200
theorem SpanE128new69:EvenRules53 128 ⟨14254922,11127084,-10703293,5034487,3735666,-1243889,-5002021,0,1243889,2000,0,6000,6000,0,0,0,0⟩:=by
 constructor
 ·intro k r e w a H c b v i p T u h lev hb0 hz cost
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ez,ezr,erz,kz,kwz,az,ar⟩:=h.noG hz
  linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hv.1,h.q.hs,h.b0,h.bi,h.so,un,ut,ezr,hz.hw]
 ·intro k r e w a H G c b v i p T u h lev hb0 hg ie hw
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hi,h.bi,h.so,re,un,ut,uv,hg,ie,hw]
 ·intro k r e w a H G c b v i p T u h lev hb0 high
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have hg:=high.hi
  have ie:=high.src
  have hw:r+1≤w:=high.hw
  obtain ⟨lm,la,lb⟩:=h.peak high.toHigh53
  rcases splitGap53 h.q.hp (by decide) (42) with d0x0|d0x0
  ·rcases splitMultiple53 hb0 (by decide) (2) with d1x0|d1x0
   ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.he.2,h.q.hv.1,h.q.hv.2,h.q.ha,h.b0,h.so,hg,high.eq,d0x0,d1x0]
   ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.he.2,h.q.hv.1,h.q.ha,h.bi,un,ut,cm,hg,lm,high.w2,d0x0,d1x0]
  ·rcases h.bucket hg with d1x0|⟨d1x0,d1x1⟩|⟨d1x0,d1x1⟩|⟨d1x0,d1x1⟩
   ·rcases h.highCash64 high.toHigh53 with ⟨d2x0,d2x1⟩|d2x0|⟨d2x0,d2x1,d2x2,d2x3⟩|⟨d2x0,d2x1,d2x2,d2x3⟩
    ·rcases splitGap53 h.modT (by decide) (0) with d3x0|d3x0
     ·rcases splitMultiple53 hb0 (by decide) (2) with d4x0|d4x0
      ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.he.2,h.q.hi,h.q.hv.1,h.b0,h.so,av,hg,high.eq,d2x0,d3x0,d4x0]
      ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.he.1,h.q.hi,h.bi,uv,lm,high.eq,high.w5,d1x0,d2x0,d3x0,d4x0]
     ·rcases splitMultiple53 hb0 (by decide) (2) with d4x0|d4x0
      ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hi,h.q.hv.1,h.q.ha,h.b0,h.so,un,hg,la,high.eq,d3x0,d4x0]
      ·rcases h.vCases with d5x0|⟨d5x0,d5x1,d5x2,d5x3,d5x4,d5x5⟩
       ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.he.1,h.q.hi,h.bi,un,lm,high.eq,high.w5,d1x0,d3x0,d4x0,d5x0]
       ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[d2x0,d5x4]
    ·rcases step53 k (85) with d3x0|d3x0
     ·rcases splitMultiple53 hb0 (by decide) (2) with d4x0|d4x0
      ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.he.1,h.q.hi,h.q.hv.1,h.b0,h.so,un,ut,hg,la,high.eq,d4x0]
      ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hv.1,h.q.hv.2,ie,high.w5,d0x0,d1x0,d3x0,d4x0]
     ·rcases h.vCases with d4x0|⟨d4x0,d4x1,d4x2,d4x3,d4x4,d4x5⟩
      ·rcases splitMultiple53 hb0 (by decide) (2) with d5x0|d5x0
       ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.he.2,h.q.hi,h.bi,un,ut,high.eq,d1x0,d2x0,d3x0,d4x0,d5x0]
       ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.he.1,h.q.hi,h.bi,un,ut,high.eq,d0x0,d1x0,d2x0,d4x0,d5x0]
      ·rcases splitMultiple53 hb0 (by decide) (2) with d5x0|d5x0
       ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.he.2,h.q.hi,h.bi,h.pay.pole.1,un,high.eq,d1x0,d2x0,d3x0,d4x0,d5x0]
       ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hi,h.bi,h.pay.pole.1,un,ie,high.eq,d0x0,d1x0,d2x0,d4x0,d5x0]
    ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (0) with d3x0|d3x0
     ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[ay,d2x1,d3x0]
     ·rcases splitMultiple53 hb0 (by decide) (2) with d4x0|d4x0
      ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.he.2,h.q.hi,h.q.hv.1,h.b0,h.so,h.pay.pole.1,un,hg,high.eq,d2x1,d4x0]
      ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.he.1,h.q.hi,h.bi,h.pay.pole.1,un,ya,ie,high.eq,d1x0,d2x2,d3x0,d4x0]
    ·rcases h.vCases with d3x0|⟨d3x0,d3x1,d3x2,d3x3,d3x4,d3x5⟩
     ·rcases h.mains60 high.toHigh53 with ⟨d4x0,d4x1⟩|⟨d4x0,d4x1,d4x2,d4x3⟩|⟨d4x0,d4x1,d4x2,d4x3⟩|⟨d4x0,d4x1,d4x2,d4x3,d4x4⟩|⟨d4x0,d4x1,d4x2,d4x3,d4x4⟩
      ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[d2x0,d4x0]
      ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (0) with d5x0|d5x0
       ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[ay,d2x1,d5x0]
       ·rcases step53 w (171) with d6x0|d6x0
        ·rcases step53 k (85) with d7x0|d7x0
         ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.he.2,h.q.hv.1,h.b0,h.so,hg,high.eq,d0x0,d2x2,d6x0,d7x0]
         ·rcases splitMultiple53 hb0 (by decide) (2) with d8x0|d8x0
          ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.he.2,h.q.hi,h.b0,h.so,hg,high.eq,d2x2,d6x0,d7x0,d8x0]
          ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.he.2,h.q.hi,h.bi,h.pay.pole.1,un,hg,high.eq,d2x1,d3x0,d6x0,d8x0]
        ·rcases splitMultiple53 hb0 (by decide) (2) with d7x0|d7x0
         ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.he.2,h.q.hi,h.q.hv.1,h.b0,h.so,h.pay.pole.1,un,hg,high.eq,d2x2,d7x0]
         ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hi,h.bi,h.pay.pole.1,un,high.eq,d1x0,d3x0,d4x1,d4x2,d6x0,d7x0]
      ·rcases step53 a (2) with d5x0|d5x0
       ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (0) with d6x0|d6x0
        ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[ay,d2x1,d6x0]
        ·rcases splitMultiple53 hb0 (by decide) (2) with d7x0|d7x0
         ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.he.2,h.q.hi,h.q.hv.1,h.b0,h.so,hg,high.eq,d2x2,d5x0,d7x0]
         ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hi,h.bi,h.pay.pole.1,un,high.eq,d0x0,d1x0,d3x0,d4x1,d5x0,d7x0]
       ·rcases splitMultiple53 hb0 (by decide) (2) with d6x0|d6x0
        ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.he.2,h.q.hi,h.q.hv.1,h.b0,h.so,h.pay.pole.1,un,hg,high.eq,d2x2,d6x0]
        ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hi,h.bi,h.pay.pole.1,un,lm,high.eq,high.w5,d1x0,d3x0,d4x1,d6x0]
      ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (0) with d5x0|d5x0
       ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[ay,d2x1,d5x0]
       ·rcases splitMultiple53 hb0 (by decide) (2) with d6x0|d6x0
        ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hv.1,h.q.hv.2,h.b0,h.so,h.pay.pole.1,un,hg,ie,high.eq,d4x1,d6x0]
        ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.he.1,h.q.hi,h.bi,h.pay.pole.1,un,lm,high.eq,high.w5,d1x0,d3x0,d6x0]
      ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (0) with d5x0|d5x0
       ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[ay,d2x1,d5x0]
       ·rcases splitMultiple53 hb0 (by decide) (2) with d6x0|d6x0
        ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hv.1,h.q.hv.2,h.b0,h.so,h.pay.pole.1,un,hg,ie,high.eq,d4x1,d6x0]
        ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.he.1,h.q.hi,h.bi,h.pay.pole.1,un,lm,high.eq,high.w5,d1x0,d3x0,d6x0]
     ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[d2x1,d3x1]
   ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hi,h.q.ha,h.bi,h.so,un,ut,lm,la,high.eq,high.w2,d1x0,d1x1]
   ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hi,h.q.ha,h.bi,h.so,un,ut,lm,la,high.eq,high.w2,d1x0,d1x1]
   ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hi,h.q.hv.1,h.bi,h.so,un,ut,cm,lm,la,high.eq,high.w2,d1x1]

end ProximityPrize.SubmissionBinaryLower.B6430Wall1R.Point39
end ProofsPriceNativeE128x69

section ProofsPriceUnitE512x69
set_option linter.all false
namespace ProximityPrize.SubmissionBinaryLower.B6430Wall1R.Point39
set_option autoImplicit false
set_option maxHeartbeats 24000000
set_option maxRecDepth 7200
theorem UnitE512new69:EvenRules53 512 ⟨200002000,195814980,-260045952,68935919,84598156,-33654444,-90825871,0,28127667,2000,2791547,2854896,6000,0,0,0,0⟩:=by
 constructor
 ·intro k r e w a H c b v i p T u h lev hb0 hz cost
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ez,ezr,erz,kz,kwz,az,ar⟩:=h.noG hz
  linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.he.1,h.q.hi,h.q.hs,h.bi,h.so,h.pay.pos,h.pay.pole.1,un,erz,kz]
 ·intro k r e w a H G c b v i p T u h lev hb0 hg ie hw
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  rcases step53 k (2) with d0x0|d0x0
  ·rcases h.vCases with d1x0|⟨d1x0,d1x1,d1x2,d1x3,d1x4,d1x5⟩
   ·rcases step53 k (0) with d2x0|d2x0
    ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.b0,h.so,h.pay.pos,h.pay.pole.1,re,un,ue,hg,hw,d1x0,d2x0]
    ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.he.2,h.q.hi,h.b0,h.so,h.pay.pos,h.pay.pole.1,un,hg,hw,d1x0,d2x0]
   ·rcases splitMultiple53 hb0 (by decide) (0) with d2x0|d2x0
    ·rcases step53 w (-1) with d3x0|d3x0
     ·rcases step53 k (1) with d4x0|d4x0
      ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.he.2,h.q.hi,h.bi,h.pay.pos,h.pay.pole.1,un,hg,d1x0,d1x2,d1x3,d4x0]
      ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.he.2,h.q.hi,h.bi,h.pay.pos,h.pay.pole.1,un,hg,d1x0,d1x2,d3x0,d4x0]
     ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.he.2,h.q.hv.2,h.b0,h.so,h.pay.pos,h.pay.pole.1,un,hg,d1x0,d2x0,d3x0]
    ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hv.2,hw,d0x0,d1x0,d2x0]
  ·rcases splitGap53 h.q.hp (by decide) (0) with d1x0|d1x0
   ·rcases splitMultiple53 hb0 (by decide) (0) with d2x0|d2x0
    ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.he.2,h.q.hi,h.bi,h.pay.pos,h.pay.pole.1,un,uv,hg,d0x0,d1x0,d2x0]
    ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.he.2,h.q.hv.2,h.bi,h.pay.floor,un,uv,av,rb,hg,hw,d1x0,d2x0]
   ·rcases step53 k (3) with d2x0|d2x0
    ·rcases h.vCases with d3x0|⟨d3x0,d3x1,d3x2,d3x3,d3x4,d3x5⟩
     ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.he.2,h.q.hi,h.b0,h.so,h.pay.pos,h.pay.pole.1,un,hg,hw,d0x0,d3x0]
     ·rcases splitMultiple53 hb0 (by decide) (0) with d4x0|d4x0
      ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.he.2,h.q.hi,h.bi,h.pay.pos,h.pay.pole.1,un,hg,d0x0,d3x0,d3x3,d4x0]
      ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hv.2,hw,d2x0,d3x0,d4x0]
    ·rcases splitGap53 h.q.hp (by decide) (1) with d3x0|d3x0
     ·rcases splitMultiple53 hb0 (by decide) (0) with d4x0|d4x0
      ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.he.2,h.q.hi,h.bi,h.pay.pole.1,h.pay.floor,un,uv,av,hg,d2x0,d3x0,d4x0]
      ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.he.2,h.q.hv.2,h.bi,h.pay.floor,un,uv,av,rb,hg,hw,d3x0,d4x0]
     ·rcases step53 k (4) with d4x0|d4x0
      ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hi,h.b0,h.so,h.pay.pos,h.pay.pole.1,un,hg,ie,hw,d3x0,d4x0]
      ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.he.2,h.q.hi,h.b0,h.so,h.pay.pos,h.pay.pole.1,un,uv,hg,hw,d4x0]
 ·intro k r e w a H G c b v i p T u h lev hb0 high
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have hg:=high.hi
  have ie:=high.src
  have hw:r+1≤w:=high.hw
  obtain ⟨lm,la,lb⟩:=h.peak high.toHigh53
  rcases h.vCases with d0x0|⟨d0x0,d0x1,d0x2,d0x3,d0x4,d0x5⟩
  ·rcases splitGap53 h.q.hp (by decide) (170) with d1x0|d1x0
   ·rcases splitMultiple53 hb0 (by decide) (2) with d2x0|d2x0
    ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.he.2,h.q.hv.1,h.q.hv.2,h.q.ha,h.b0,h.so,hg,high.eq,d1x0,d2x0]
    ·rcases h.mains60 high.toHigh53 with ⟨d3x0,d3x1⟩|⟨d3x0,d3x1,d3x2,d3x3⟩|⟨d3x0,d3x1,d3x2,d3x3⟩|⟨d3x0,d3x1,d3x2,d3x3,d3x4⟩|⟨d3x0,d3x1,d3x2,d3x3,d3x4⟩
     ·rcases h.cash67 with d4x0|⟨d4x0,d4x1⟩
      ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[d3x0,d4x0]
      ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.he.2,h.q.hv.1,h.q.hv.2,h.bi,h.pay.floor,un,cm,hg,high.eq,high.w2,d1x0,d2x0,d4x1]
     ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.he.2,h.q.hv.1,h.q.hv.2,h.bi,h.pay.pole.1,un,cm,high.eq,high.w2,d1x0,d2x0,d3x1,d3x3]
     ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.he.2,h.q.ha,hg,lm,d0x0,d1x0,d3x1]
     ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hv.1,h.q.hv.2,hg,ie,lm,high.eq,d1x0,d3x1]
     ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hv.1,h.q.hv.2,hg,ie,lm,high.eq,d1x0,d3x1]
   ·rcases h.bucket hg with d2x0|⟨d2x0,d2x1⟩|⟨d2x0,d2x1⟩|⟨d2x0,d2x1⟩
    ·rcases h.highCash64 high.toHigh53 with ⟨d3x0,d3x1⟩|d3x0|⟨d3x0,d3x1,d3x2,d3x3⟩|⟨d3x0,d3x1,d3x2,d3x3⟩
     ·rcases splitGap53 h.modT (by decide) (0) with d4x0|d4x0
      ·rcases splitMultiple53 hb0 (by decide) (2) with d5x0|d5x0
       ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.he.2,h.q.hi,h.q.hv.1,h.b0,h.so,h.pay.pos,av,hg,high.eq,d3x0,d4x0,d5x0]
       ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.bi,um,ie,lm,high.eq,high.w5,d0x0,d1x0,d2x0,d3x1,d4x0,d5x0]
      ·rcases splitMultiple53 hb0 (by decide) (2) with d5x0|d5x0
       ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.he.2,h.q.ha,h.b0,h.so,h.pay.pos,un,hg,la,high.eq,d0x0,d4x0,d5x0]
       ·rcases h.cash67 with d6x0|⟨d6x0,d6x1⟩
        ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[d3x0,d6x0]
        ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.bi,h.pay.floor,un,ie,lm,high.eq,high.w5,d0x0,d1x0,d2x0,d5x0,d6x1]
     ·rcases step53 k (341) with d4x0|d4x0
      ·rcases splitMultiple53 hb0 (by decide) (2) with d5x0|d5x0
       ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.he.2,h.q.ha,h.b0,h.so,h.pay.pos,h.pay.pole.1,un,hg,la,high.eq,d0x0,d5x0]
       ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hv.1,h.q.hv.2,ie,high.w5,d1x0,d2x0,d4x0,d5x0]
      ·rcases splitMultiple53 hb0 (by decide) (2) with d5x0|d5x0
       ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.he.2,h.q.hi,h.bi,h.pay.pole.1,h.pay.floor,un,high.eq,d0x0,d2x0,d3x0,d4x0,d5x0]
       ·rcases h.mains60 high.toHigh53 with ⟨d6x0,d6x1⟩|⟨d6x0,d6x1,d6x2,d6x3⟩|⟨d6x0,d6x1,d6x2,d6x3⟩|⟨d6x0,d6x1,d6x2,d6x3,d6x4⟩|⟨d6x0,d6x1,d6x2,d6x3,d6x4⟩
        ·rcases h.cash67 with d7x0|⟨d7x0,d7x1⟩
         ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[d6x0,d7x0]
         ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.he.1,h.q.hi,h.bi,h.pay.floor,un,high.eq,d0x0,d1x0,d2x0,d3x0,d5x0,d7x1]
        ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hi,h.bi,h.pay.pole.1,un,high.eq,d0x0,d1x0,d2x0,d3x0,d5x0,d6x1,d6x3]
        ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hi,high.eq,d0x0,d1x0,d2x0,d3x0,d6x1,d6x2]
        ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.he.1,high.eq,d1x0,d2x0,d3x0,d6x1]
        ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.he.1,high.eq,d1x0,d2x0,d3x0,d6x1]
     ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (0) with d4x0|d4x0
      ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[ay,d3x1,d4x0]
      ·rcases splitMultiple53 hb0 (by decide) (2) with d5x0|d5x0
       ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.he.2,h.q.hi,h.b0,h.so,h.pay.pos,h.pay.pole.1,un,hg,high.eq,d0x0,d3x1,d5x0]
       ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hi,h.q.hv.1,h.bi,h.pay.pole.1,un,ie,high.eq,d2x0,d3x1,d3x2,d3x3,d5x0]
     ·rcases h.mains60 high.toHigh53 with ⟨d4x0,d4x1⟩|⟨d4x0,d4x1,d4x2,d4x3⟩|⟨d4x0,d4x1,d4x2,d4x3⟩|⟨d4x0,d4x1,d4x2,d4x3,d4x4⟩|⟨d4x0,d4x1,d4x2,d4x3,d4x4⟩
      ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[d3x0,d4x0]
      ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (0) with d5x0|d5x0
       ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[ay,d3x1,d5x0]
       ·rcases step53 w (683) with d6x0|d6x0
        ·rcases step53 k (341) with d7x0|d7x0
         ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.he.2,h.q.hv.1,h.b0,h.so,hg,high.eq,d1x0,d3x2,d6x0,d7x0]
         ·rcases splitMultiple53 hb0 (by decide) (2) with d8x0|d8x0
          ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.he.2,h.q.hi,h.b0,h.so,hg,high.eq,d3x2,d6x0,d7x0,d8x0]
          ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hi,h.bi,h.pay.pole.1,un,hg,high.eq,d0x0,d3x1,d3x3,d4x2,d6x0,d8x0]
        ·rcases splitMultiple53 hb0 (by decide) (2) with d7x0|d7x0
         ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.he.2,h.q.hv.1,h.q.hv.2,h.b0,h.so,h.pay.pole.1,h.pay.floor,un,hg,high.eq,d3x2,d7x0]
         ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hi,h.bi,h.pay.pole.1,un,high.eq,d0x0,d2x0,d3x3,d4x1,d4x2,d6x0,d7x0]
      ·rcases step53 a (2) with d5x0|d5x0
       ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (0) with d6x0|d6x0
        ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[ay,d3x1,d6x0]
        ·rcases splitMultiple53 hb0 (by decide) (2) with d7x0|d7x0
         ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.he.2,h.q.hi,h.q.hv.1,h.b0,h.so,hg,high.eq,d3x2,d5x0,d7x0]
         ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hi,h.bi,h.pay.pole.1,un,high.eq,d0x0,d1x0,d2x0,d3x3,d4x1,d5x0,d7x0]
       ·rcases splitMultiple53 hb0 (by decide) (2) with d6x0|d6x0
        ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.he.2,h.q.hv.1,h.b0,h.so,h.pay.pole.1,h.pay.floor,un,hg,high.eq,d3x2,d4x1,d6x0]
        ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.he.2,h.bi,h.pay.pole.1,h.pay.floor,un,high.eq,high.w5,d0x0,d2x0,d3x3,d4x1,d6x0]
      ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (0) with d5x0|d5x0
       ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[ay,d3x1,d5x0]
       ·rcases splitMultiple53 hb0 (by decide) (2) with d6x0|d6x0
        ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hv.1,h.q.hv.2,h.b0,h.so,h.pay.pole.1,un,hg,ie,high.eq,d4x1,d4x3,d6x0]
        ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.he.1,h.bi,h.pay.pole.1,un,ie,lm,high.eq,high.w5,d0x0,d2x0,d4x3,d6x0]
      ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (0) with d5x0|d5x0
       ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[ay,d3x1,d5x0]
       ·rcases splitMultiple53 hb0 (by decide) (2) with d6x0|d6x0
        ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hv.1,h.q.hv.2,h.b0,h.so,h.pay.pole.1,un,hg,ie,high.eq,d4x1,d4x3,d6x0]
        ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.he.1,h.bi,h.pay.pole.1,un,ie,lm,high.eq,high.w5,d0x0,d2x0,d4x3,d6x0]
    ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.he.1,h.q.hi,h.b0,h.so,h.pay.pos,h.pay.pole.1,un,lm,la,high.eq,d0x0,d2x0,d2x1]
    ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.he.1,h.q.hi,h.b0,h.so,h.pay.pos,h.pay.pole.1,un,lm,la,high.eq,d0x0,d2x0,d2x1]
    ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hi,h.b0,h.so,h.pay.pos,h.pay.pole.1,un,cm,lm,la,high.eq,high.w2,d0x0,d2x1]
  ·rcases splitMultiple53 hb0 (by decide) (2) with d1x0|d1x0
   ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.he.2,h.q.hi,h.b0,h.so,h.pay.pos,h.pay.pole.1,un,cm,hg,high.eq,d0x0,d0x1,d1x0]
   ·rcases h.bucket hg with d2x0|⟨d2x0,d2x1⟩|⟨d2x0,d2x1⟩|⟨d2x0,d2x1⟩
    ·rcases h.mains60 high.toHigh53 with ⟨d3x0,d3x1⟩|⟨d3x0,d3x1,d3x2,d3x3⟩|⟨d3x0,d3x1,d3x2,d3x3⟩|⟨d3x0,d3x1,d3x2,d3x3,d3x4⟩|⟨d3x0,d3x1,d3x2,d3x3,d3x4⟩
     ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[d0x4,d3x0]
     ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.he.2,h.q.hi,h.bi,h.pay.pole.1,un,high.eq,high.w2,d0x0,d0x1,d1x0,d2x0,d3x3]
     ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.he.2,h.q.hi,high.w2,d0x0,d0x1,d3x2]
     ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[ie,high.w2,d0x0,d0x1,d3x1]
     ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[ie,high.w2,d0x0,d0x1,d3x1]
    ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.he.2,h.q.hi,h.b0,h.so,h.pay.pos,h.pay.pole.1,un,high.eq,high.w2,d0x0,d0x1,d2x0,d2x1]
    ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.he.2,h.q.hi,h.b0,h.so,h.pay.pos,h.pay.pole.1,un,high.eq,high.w2,d0x0,d0x1,d2x0,d2x1]
    ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.he.2,h.q.hi,h.b0,h.so,h.pay.pos,h.pay.pole.1,un,cm,high.eq,high.w2,d0x0,d0x1,d2x1]

end ProximityPrize.SubmissionBinaryLower.B6430Wall1R.Point39
end ProofsPriceUnitE512x69

section ProofsPriceNativeE64x69
set_option linter.all false
namespace ProximityPrize.SubmissionBinaryLower.B6430Wall1R.Point39
set_option autoImplicit false
set_option maxHeartbeats 24000000
set_option maxRecDepth 7200
theorem SpanE64new69:EvenRules53 64 ⟨163218460,121595179,-191304931,54511082,41244251,-14156382,-55211897,4626426,14678461,2000,0,6000,6000,0,0,0,0⟩:=by
 constructor
 ·intro k r e w a H c b v i p T u h lev hb0 hz cost
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ez,ezr,erz,kz,kwz,az,ar⟩:=h.noG hz
  linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.he.1,h.q.hi,h.bi,h.so,un,ut,yn,ezr,erz,hz.hw]
 ·intro k r e w a H G c b v i p T u h lev hb0 hg ie hw
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  rcases step53 k (2) with d0x0|d0x0
  ·rcases h.vCases with d1x0|⟨d1x0,d1x1,d1x2,d1x3,d1x4,d1x5⟩
   ·rcases step53 k (0) with d2x0|d2x0
    ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hi,h.q.hr,h.so,un,ut,ue,yn,hg,hw,d1x0,d2x0]
    ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.he.2,h.q.hi,h.bi,h.so,un,ut,yn,hg,hw,d1x0,d2x0]
   ·rcases splitMultiple53 hb0 (by decide) (0) with d2x0|d2x0
    ·rcases step53 w (-1) with d3x0|d3x0
     ·rcases step53 k (1) with d4x0|d4x0
      ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.he.2,h.q.hi,h.bi,h.pay.pole.1,un,yn,hg,d1x0,d1x2,d1x3,d4x0]
      ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.he.2,h.q.hi,h.bi,h.pay.pole.1,un,yn,hg,d1x0,d1x2,d3x0,d4x0]
     ·rcases splitGap53 h.q.hp (by decide) (0) with d4x0|d4x0
      ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.he.2,d1x3,d2x0,d3x0,d4x0]
      ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hi,h.b0,h.so,h.pay.pole.1,un,yn,hg,ie,d0x0,d1x0,d4x0]
    ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hv.2,hw,d0x0,d1x0,d2x0]
  ·rcases splitGap53 h.q.hp (by decide) (0) with d1x0|d1x0
   ·rcases splitMultiple53 hb0 (by decide) (0) with d2x0|d2x0
    ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.he.2,h.q.hi,h.bi,un,ut,uv,yn,hg,d0x0,d1x0,d2x0]
    ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.he.2,h.q.hi,h.bi,un,ut,uv,yn,hg,hw,d1x0,d2x0]
   ·rcases step53 k (3) with d2x0|d2x0
    ·rcases h.vCases with d3x0|⟨d3x0,d3x1,d3x2,d3x3,d3x4,d3x5⟩
     ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.he.2,h.q.hi,h.bi,h.so,un,ut,yn,hg,hw,d0x0,d3x0]
     ·rcases splitMultiple53 hb0 (by decide) (0) with d4x0|d4x0
      ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.he.2,h.q.hi,h.bi,h.pay.pole.1,un,yn,hg,d0x0,d3x0,d3x3,d4x0]
      ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hv.2,hw,d2x0,d3x0,d4x0]
    ·rcases splitGap53 h.q.hp (by decide) (1) with d3x0|d3x0
     ·rcases splitMultiple53 hb0 (by decide) (0) with d4x0|d4x0
      ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.he.2,h.q.hi,h.bi,un,ut,uv,yn,hg,d2x0,d3x0,d4x0]
      ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.he.2,h.q.hi,h.bi,un,ut,uv,yn,hg,hw,d3x0,d4x0]
     ·rcases step53 k (4) with d4x0|d4x0
      ·rcases h.vCases with d5x0|⟨d5x0,d5x1,d5x2,d5x3,d5x4,d5x5⟩
       ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.he.2,h.q.hi,h.bi,h.so,un,ut,yn,hg,hw,d2x0,d5x0]
       ·rcases splitMultiple53 hb0 (by decide) (0) with d6x0|d6x0
        ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.he.2,h.q.hi,h.bi,h.pay.pole.1,un,yn,hg,d2x0,d5x0,d5x3,d6x0]
        ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hv.2,hw,d4x0,d5x0,d6x0]
      ·rcases splitGap53 h.q.hp (by decide) (2) with d5x0|d5x0
       ·rcases splitMultiple53 hb0 (by decide) (0) with d6x0|d6x0
        ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.he.2,h.q.hi,h.bi,un,ut,uv,yn,hg,d4x0,d5x0,d6x0]
        ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.he.2,h.q.hi,h.bi,un,ut,uv,yn,hg,hw,d5x0,d6x0]
       ·rcases step53 k (5) with d6x0|d6x0
        ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hi,h.b0,h.so,un,ut,yn,hg,ie,hw,d5x0,d6x0]
        ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.he.2,h.q.hi,h.bi,h.so,un,ut,uv,yn,hg,hw,d6x0]
 ·intro k r e w a H G c b v i p T u h lev hb0 high
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have hg:=high.hi
  have ie:=high.src
  have hw:r+1≤w:=high.hw
  obtain ⟨lm,la,lb⟩:=h.peak high.toHigh53
  rcases h.vCases with d0x0|⟨d0x0,d0x1,d0x2,d0x3,d0x4,d0x5⟩
  ·rcases splitMultiple53 hb0 (by decide) (2) with d1x0|d1x0
   ·rcases splitGap53 h.q.hp (by decide) (25) with d2x0|d2x0
    ·rcases step53 i (0) with d3x0|d3x0
     ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.he.2,h.q.hv.1,h.q.ha,h.b0,hg,la,high.eq,d1x0,d2x0,d3x0]
     ·rcases step53 w (77) with d4x0|d4x0
      ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.ha,h.b0,un,ut,yn,cm,hg,ie,la,high.eq,d0x0,d3x0,d4x0]
      ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.he.2,h.q.hv.1,h.q.hv.2,h.b0,h.so,d1x0,d2x0,d4x0]
    ·rcases h.highCash64 high.toHigh53 with ⟨d3x0,d3x1⟩|d3x0|⟨d3x0,d3x1,d3x2,d3x3⟩|⟨d3x0,d3x1,d3x2,d3x3⟩
     ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.he.1,h.q.hi,h.bi,h.so,un,ay,cm,hg,high.eq,d0x0,d1x0,d2x0,d3x0]
     ·rcases h.bucket hg with d4x0|⟨d4x0,d4x1⟩|⟨d4x0,d4x1⟩|⟨d4x0,d4x1⟩
      ·rcases step53 k (38) with d5x0|d5x0
       ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.he.1,h.q.hv.1,h.b0,h.so,un,ut,yn,hg,ie,d2x0,d5x0]
       ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hi,h.bi,un,ut,yn,high.eq,d0x0,d1x0,d2x0,d3x0,d4x0,d5x0]
      ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hv.1,h.q.ha,h.b0,h.so,un,ut,yn,la,hw,high.eq,d1x0,d4x0,d4x1]
      ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hv.1,h.q.hv.2,h.q.ha,h.b0,h.so,hw,high.eq,d1x0,d4x0]
      ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hv.1,h.q.hv.2,h.q.ha,h.b0,h.so,hw,high.eq,d1x0,d4x0]
     ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (0) with d4x0|d4x0
      ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[ay,d3x1,d4x0]
      ·rcases step53 r (52) with d5x0|d5x0
       ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hv.1,h.b0,h.so,hg,ie,high.eq,d1x0,d2x0,d3x1,d5x0]
       ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.he.2,h.q.hi,h.bi,h.so,h.pay.pole.1,un,cm,hg,d0x0,d1x0,d4x0,d5x0]
     ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.he.2,h.q.hi,h.q.hv.1,h.b0,h.so,h.pay.pole.1,un,ay,cm,hg,high.eq,d1x0,d3x2]
   ·rcases h.bucket hg with d2x0|⟨d2x0,d2x1⟩|⟨d2x0,d2x1⟩|⟨d2x0,d2x1⟩
    ·rcases h.mains60 high.toHigh53 with ⟨d3x0,d3x1⟩|⟨d3x0,d3x1,d3x2,d3x3⟩|⟨d3x0,d3x1,d3x2,d3x3⟩|⟨d3x0,d3x1,d3x2,d3x3,d3x4⟩|⟨d3x0,d3x1,d3x2,d3x3,d3x4⟩
     ·rcases splitGap53 h.modT (by decide) (0) with d4x0|d4x0
      ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (1) with d5x0|d5x0
       ·rcases step53 p (385) with d6x0|d6x0
        ·rcases h.cash67 with d7x0|⟨d7x0,d7x1⟩
         ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[d3x0,d7x0]
         ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.he.1,h.q.hv.1,ay,ie,lm,high.eq,d1x0,d2x0,d3x0,d4x0,d5x0,d6x0,d7x1]
        ·rcases step53 k (53) with d7x0|d7x0
         ·rcases h.cash67 with d8x0|⟨d8x0,d8x1⟩
          ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[d3x0,d8x0]
          ·rcases step53 e (0) with d9x0|d9x0
           ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hv.1,ie,lm,high.eq,d1x0,d2x0,d7x0,d9x0]
           ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.bi,ay,lm,high.eq,d0x0,d1x0,d2x0,d3x0,d4x0,d5x0,d7x0,d9x0]
         ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.he.1,h.q.hi,h.bi,ay,lm,high.eq,d0x0,d2x0,d3x0,d4x0,d5x0,d7x0]
       ·rcases splitGap53 h.q.hp (by decide) (22) with d6x0|d6x0
        ·rcases h.cash67 with d7x0|⟨d7x0,d7x1⟩
         ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[d3x0,d7x0]
         ·rcases step53 r (44) with d8x0|d8x0
          ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hv.1,h.q.hv.2,ya,hg,ie,lm,d5x0,d8x0]
          ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hi,h.bi,high.w5,d0x0,d1x0,d2x0,d3x0,d4x0,d5x0,d6x0,d8x0]
        ·rcases step53 k (53) with d7x0|d7x0
         ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hv.1,h.q.hv.2,ie,high.w5,d1x0,d2x0,d6x0,d7x0]
         ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.he.1,h.q.hi,h.bi,ay,high.eq,high.w5,d0x0,d2x0,d3x0,d4x0,d6x0,d7x0]
      ·rcases h.cash67 with d5x0|⟨d5x0,d5x1⟩
       ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[d3x0,d5x0]
       ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (1) with d6x0|d6x0
        ·rcases step53 p (367) with d7x0|d7x0
         ·rcases step53 k (53) with d8x0|d8x0
          ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.bi,un,ay,ie,lm,high.eq,d0x0,d1x0,d2x0,d5x1,d6x0,d7x0,d8x0]
          ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.he.1,h.q.hi,h.bi,un,ay,lm,high.eq,d0x0,d2x0,d5x1,d6x0,d7x0,d8x0]
         ·rcases step53 k (53) with d8x0|d8x0
          ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.bi,un,ay,ie,lm,high.eq,d0x0,d1x0,d2x0,d4x0,d6x0,d8x0]
          ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.he.1,h.q.hi,h.bi,un,ay,lm,high.eq,d0x0,d2x0,d4x0,d6x0,d8x0]
        ·rcases splitGap53 h.q.hp (by decide) (22) with d7x0|d7x0
         ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.bi,un,ya,ie,lm,high.w5,d0x0,d1x0,d2x0,d4x0,d6x0,d7x0]
         ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.he.1,h.q.hi,h.bi,un,ay,high.eq,high.w5,d0x0,d1x0,d2x0,d4x0,d7x0]
     ·rcases splitGap53 h.q.hp (by decide) (21) with d4x0|d4x0
      ·rcases step53 k (53) with d5x0|d5x0
       ·rcases step53 w (85) with d6x0|d6x0
        ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.ha,hg,high.eq,d1x0,d5x0,d6x0]
        ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.bi,h.pay.pole.1,un,yn,high.eq,d0x0,d1x0,d2x0,d3x1,d3x2,d4x0,d6x0]
       ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.ha,h.bi,h.pay.pole.1,un,yn,hg,lm,high.eq,d0x0,d3x2,d4x0,d5x0]
      ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hi,h.bi,h.pay.pole.1,un,ay,high.eq,d0x0,d1x0,d2x0,d3x1,d3x2,d4x0]
     ·rcases h.highCash64 high.toHigh53 with ⟨d4x0,d4x1⟩|d4x0|⟨d4x0,d4x1,d4x2,d4x3⟩|⟨d4x0,d4x1,d4x2,d4x3⟩
      ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[d3x0,d4x0]
      ·rcases step53 k (53) with d5x0|d5x0
       ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.he.2,lm,high.eq,d0x0,d1x0,d2x0,d3x1,d5x0]
       ·rcases splitGap53 h.q.hp (by decide) (21) with d6x0|d6x0
        ·rcases step53 p (189) with d7x0|d7x0
         ·rcases step53 a (0) with d8x0|d8x0
          ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.he.2,lm,high.eq,d0x0,d2x0,d3x1,d3x3,d5x0,d7x0,d8x0]
          ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.he.2,hg,lm,d0x0,d3x1,d6x0,d8x0]
         ·rcases step53 w (85) with d8x0|d8x0
          ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.he.2,h.q.hi,h.q.ha,h.bi,h.pay.pole.1,un,yn,hg,high.eq,d0x0,d5x0,d8x0]
          ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.he.2,lm,high.eq,d0x0,d2x0,d3x1,d6x0,d8x0]
        ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hi,high.eq,d0x0,d2x0,d3x1,d3x2,d4x0,d6x0]
      ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hi,h.bi,h.pay.pole.1,un,ay,high.eq,d0x0,d1x0,d2x0,d3x1,d4x1,d4x2]
      ·rcases step53 r (44) with d5x0|d5x0
       ·rcases step53 a (2) with d6x0|d6x0
        ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (0) with d7x0|d7x0
         ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[ay,d4x1,d7x0]
         ·rcases splitGap53 h.q.hp (by decide) (21) with d8x0|d8x0
          ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.he.2,hg,lm,d0x0,d3x1,d4x1,d8x0]
          ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hi,d0x0,d3x1,d5x0,d8x0]
        ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.he.2,hg,lm,d0x0,d3x1,d5x0,d6x0]
       ·rcases step53 p (154) with d6x0|d6x0
        ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (1) with d7x0|d7x0
         ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.he.2,ay,high.eq,d0x0,d1x0,d2x0,d3x1,d4x3,d5x0,d6x0,d7x0]
         ·rcases step53 a (4) with d8x0|d8x0
          ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.he.2,high.eq,d0x0,d1x0,d2x0,d3x1,d4x3,d5x0,d6x0,d8x0]
          ·rcases splitGap53 h.q.hp (by decide) (22) with d9x0|d9x0
           ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.he.2,hg,high.eq,high.w5,d0x0,d3x1,d8x0,d9x0]
           ·rcases step53 r (46) with d10x0|d10x0
            ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hi,d0x0,d3x1,d9x0,d10x0]
            ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (3) with d11x0|d11x0
             ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.he.2,h.bi,h.pay.pole.1,un,ay,high.eq,d0x0,d1x0,d2x0,d4x3,d6x0,d10x0,d11x0]
             ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hi,h.bi,h.pay.pole.1,un,ya,high.eq,high.w5,d0x0,d1x0,d2x0,d3x1,d11x0]
        ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (1) with d7x0|d7x0
         ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.he.2,h.q.hi,h.bi,h.pay.pole.1,un,ay,high.eq,d0x0,d1x0,d2x0,d5x0,d7x0]
         ·rcases step53 e (0) with d8x0|d8x0
          ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hi,d0x0,d3x1,d8x0]
          ·rcases step53 k (53) with d9x0|d9x0
           ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.he.2,high.w5,d0x0,d1x0,d2x0,d3x1,d5x0,d9x0]
           ·rcases step53 r (45) with d10x0|d10x0
            ·rcases step53 p (156) with d11x0|d11x0
             ·rcases step53 a (4) with d12x0|d12x0
              ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.he.2,high.eq,d0x0,d2x0,d3x1,d4x3,d5x0,d9x0,d11x0,d12x0]
              ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.he.2,hg,high.eq,high.w5,d0x0,d3x1,d10x0,d12x0]
             ·rcases step53 w (87) with d12x0|d12x0
              ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.he.2,h.q.hi,h.bi,h.pay.pole.1,un,hg,d0x0,d5x0,d7x0,d9x0,d12x0]
              ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.he.2,high.w5,d0x0,d2x0,d3x1,d10x0,d12x0]
            ·rcases splitGap53 h.q.hp (by decide) (22) with d11x0|d11x0
             ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.he.2,d10x0,d11x0]
             ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hi,h.bi,h.pay.pole.1,un,ay,high.eq,high.w5,d0x0,d1x0,d2x0,d8x0,d11x0]
     ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (1) with d4x0|d4x0
      ·rcases step53 p (386) with d5x0|d5x0
       ·rcases step53 k (53) with d6x0|d6x0
        ·rcases step53 e (0) with d7x0|d7x0
         ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hv.1,ie,lm,high.eq,d1x0,d2x0,d6x0,d7x0]
         ·rcases splitGap53 h.q.hp (by decide) (21) with d8x0|d8x0
          ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hv.1,h.q.hv.2,hg,ie,lm,high.eq,d3x1,d8x0]
          ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[ay,high.eq,d2x0,d3x1,d4x0,d7x0,d8x0]
        ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.he.1,h.q.hv.1,ay,ie,high.eq,high.w5,d2x0,d3x3,d4x0,d5x0,d6x0]
       ·rcases step53 k (53) with d6x0|d6x0
        ·rcases step53 e (0) with d7x0|d7x0
         ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hv.1,ie,lm,high.eq,d1x0,d2x0,d6x0,d7x0]
         ·rcases splitGap53 h.q.hp (by decide) (21) with d8x0|d8x0
          ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hv.1,h.q.hv.2,hg,ie,lm,high.eq,d3x1,d8x0]
          ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[ay,high.eq,d2x0,d3x1,d4x0,d7x0,d8x0]
        ·rcases step53 p (413) with d7x0|d7x0
         ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.he.1,h.q.hv.1,ay,ie,lm,high.eq,d2x0,d3x3,d4x0,d6x0,d7x0]
         ·rcases step53 r (44) with d8x0|d8x0
          ·rcases step53 w (86) with d9x0|d9x0
           ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.he.1,h.q.hv.1,hg,ie,lm,d3x1,d9x0]
           ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.bi,h.pay.pole.1,un,ay,ie,lm,high.eq,d0x0,d2x0,d6x0,d8x0,d9x0]
          ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.he.1,ay,high.eq,d2x0,d3x1,d4x0,d8x0]
      ·rcases splitGap53 h.q.hp (by decide) (22) with d5x0|d5x0
       ·rcases step53 r (44) with d6x0|d6x0
        ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hv.1,h.q.hv.2,ya,hg,ie,lm,d4x0,d6x0]
        ·rcases step53 k (52) with d7x0|d7x0
         ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hv.1,h.q.hv.2,ie,high.w5,d1x0,d2x0,d6x0,d7x0]
         ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.bi,h.pay.pole.1,un,ay,high.eq,high.w5,d0x0,d2x0,d3x2,d5x0,d6x0,d7x0]
       ·rcases step53 k (53) with d6x0|d6x0
        ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hv.1,h.q.hv.2,ie,high.w5,d1x0,d2x0,d5x0,d6x0]
        ·rcases step53 w (88) with d7x0|d7x0
         ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.he.1,h.q.hi,h.bi,h.pay.pole.1,un,ay,high.eq,d0x0,d2x0,d5x0,d6x0,d7x0]
         ·rcases splitGap53 h.q.hp (by decide) (23) with d8x0|d8x0
          ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.bi,h.pay.pole.1,un,ay,high.eq,high.w5,d0x0,d2x0,d3x2,d6x0,d7x0,d8x0]
          ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (4) with d9x0|d9x0
           ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.he.1,h.q.hi,h.bi,h.pay.pole.1,un,ay,high.eq,d0x0,d1x0,d2x0,d8x0,d9x0]
           ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.he.1,h.q.hi,h.bi,h.pay.pole.1,un,high.w5,d0x0,d1x0,d2x0,d6x0,d9x0]
     ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (1) with d4x0|d4x0
      ·rcases step53 p (386) with d5x0|d5x0
       ·rcases step53 k (53) with d6x0|d6x0
        ·rcases step53 e (0) with d7x0|d7x0
         ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hv.1,ie,lm,high.eq,d1x0,d2x0,d6x0,d7x0]
         ·rcases splitGap53 h.q.hp (by decide) (21) with d8x0|d8x0
          ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hv.1,h.q.hv.2,hg,ie,lm,high.eq,d3x1,d8x0]
          ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[ay,high.eq,d2x0,d3x1,d4x0,d7x0,d8x0]
        ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.he.1,h.q.hv.1,ay,ie,high.eq,high.w5,d2x0,d3x3,d4x0,d5x0,d6x0]
       ·rcases step53 k (53) with d6x0|d6x0
        ·rcases step53 e (0) with d7x0|d7x0
         ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hv.1,ie,lm,high.eq,d1x0,d2x0,d6x0,d7x0]
         ·rcases splitGap53 h.q.hp (by decide) (21) with d8x0|d8x0
          ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hv.1,h.q.hv.2,hg,ie,lm,high.eq,d3x1,d8x0]
          ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[ay,high.eq,d2x0,d3x1,d4x0,d7x0,d8x0]
        ·rcases step53 p (413) with d7x0|d7x0
         ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.he.1,h.q.hv.1,ay,ie,lm,high.eq,d2x0,d3x3,d4x0,d6x0,d7x0]
         ·rcases step53 r (44) with d8x0|d8x0
          ·rcases step53 w (86) with d9x0|d9x0
           ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.he.1,h.q.hv.1,hg,ie,lm,d3x1,d9x0]
           ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.bi,h.pay.pole.1,un,ay,ie,lm,high.eq,d0x0,d2x0,d6x0,d8x0,d9x0]
          ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.he.1,ay,high.eq,d2x0,d3x1,d4x0,d8x0]
      ·rcases splitGap53 h.q.hp (by decide) (22) with d5x0|d5x0
       ·rcases step53 r (44) with d6x0|d6x0
        ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hv.1,h.q.hv.2,ya,hg,ie,lm,d4x0,d6x0]
        ·rcases step53 k (52) with d7x0|d7x0
         ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hv.1,h.q.hv.2,ie,high.w5,d1x0,d2x0,d6x0,d7x0]
         ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.bi,h.pay.pole.1,un,ay,high.eq,high.w5,d0x0,d2x0,d3x2,d5x0,d6x0,d7x0]
       ·rcases step53 k (53) with d6x0|d6x0
        ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hv.1,h.q.hv.2,ie,high.w5,d1x0,d2x0,d5x0,d6x0]
        ·rcases step53 w (88) with d7x0|d7x0
         ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.he.1,h.q.hi,h.bi,h.pay.pole.1,un,ay,high.eq,d0x0,d2x0,d5x0,d6x0,d7x0]
         ·rcases splitGap53 h.q.hp (by decide) (23) with d8x0|d8x0
          ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.bi,h.pay.pole.1,un,ay,high.eq,high.w5,d0x0,d2x0,d3x2,d6x0,d7x0,d8x0]
          ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (4) with d9x0|d9x0
           ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.he.1,h.q.hi,h.bi,h.pay.pole.1,un,ay,high.eq,d0x0,d1x0,d2x0,d8x0,d9x0]
           ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.he.1,h.q.hi,h.bi,h.pay.pole.1,un,high.w5,d0x0,d1x0,d2x0,d6x0,d9x0]
    ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hi,h.bi,h.so,un,ut,yn,lm,la,high.eq,high.w2,d0x0,d2x0,d2x1]
    ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hi,h.bi,h.so,un,ut,yn,lm,la,high.eq,high.w2,d0x0,d2x0,d2x1]
    ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hi,h.bi,h.so,un,ut,yn,cm,lm,la,high.eq,high.w2,d0x0,d2x1]
  ·rcases splitMultiple53 hb0 (by decide) (2) with d1x0|d1x0
   ·rcases step53 w (76) with d2x0|d2x0
    ·rcases splitMultiple53 hb0 (by decide) (1) with d3x0|d3x0
     ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[hg,hw,high.eq,d0x1,d0x3,d3x0]
     ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.he.2,h.q.hi,h.bi,h.pay.pole.1,un,yn,cm,hg,high.eq,d0x0,d0x1,d2x0,d3x0]
    ·rcases h.bucket hg with d3x0|⟨d3x0,d3x1⟩|⟨d3x0,d3x1⟩|⟨d3x0,d3x1⟩
     ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[high.eq,d0x1,d0x3,d1x0,d2x0,d3x0]
     ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[hw,high.eq,d0x1,d0x3,d1x0,d3x0]
     ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[hw,high.eq,d0x1,d0x3,d1x0,d3x0]
     ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[hw,high.eq,d0x1,d0x3,d1x0,d3x0]
   ·rcases h.bucket hg with d2x0|⟨d2x0,d2x1⟩|⟨d2x0,d2x1⟩|⟨d2x0,d2x1⟩
    ·rcases h.mains60 high.toHigh53 with ⟨d3x0,d3x1⟩|⟨d3x0,d3x1,d3x2,d3x3⟩|⟨d3x0,d3x1,d3x2,d3x3⟩|⟨d3x0,d3x1,d3x2,d3x3,d3x4⟩|⟨d3x0,d3x1,d3x2,d3x3,d3x4⟩
     ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[d0x4,d3x0]
     ·rcases splitGap53 h.q.hp (by decide) (21) with d4x0|d4x0
      ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.he.2,h.q.hv.2,hg,high.eq,high.w2,d0x0,d0x1,d4x0]
      ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hi,h.bi,h.pay.pole.1,un,yn,ie,high.eq,d0x0,d0x1,d1x0,d2x0,d4x0]
     ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.he.2,h.q.hi,high.w2,d0x0,d0x1,d3x2]
     ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[ie,high.w2,d0x0,d0x1,d3x1]
     ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[ie,high.w2,d0x0,d0x1,d3x1]
    ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.he.2,h.q.hi,h.bi,h.so,h.pay.pole.1,un,yn,high.eq,high.w2,d0x0,d0x1,d2x0,d2x1]
    ·rcases splitGap53 h.q.hp (by decide) (64) with d3x0|d3x0
     ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.he.2,h.q.hv.2,high.eq,high.w2,d0x0,d0x1,d2x0,d3x0]
     ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hi,h.bi,h.so,h.pay.pole.1,un,yn,ie,high.eq,d0x0,d0x1,d2x0,d2x1,d3x0]
    ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.he.2,h.q.hi,h.bi,h.so,h.pay.pole.1,un,yn,cm,high.eq,high.w2,d0x0,d0x1,d2x1]

end ProximityPrize.SubmissionBinaryLower.B6430Wall1R.Point39
end ProofsPriceNativeE64x69
