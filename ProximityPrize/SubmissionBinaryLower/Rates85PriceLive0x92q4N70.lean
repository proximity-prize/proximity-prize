import ProximityPrize.SubmissionBinaryLower.FarkasCore
import ProximityPrize.SubmissionBinaryLower.Extra53
import ProximityPrize.SubmissionBinaryLower.AffineZero68
set_option Elab.async false
set_option linter.all false
noncomputable section
section ProofsPriceNativeE2048x69
namespace ProximityPrize.SubmissionBinaryLower.ube.ubf
set_option autoImplicit false
set_option maxHeartbeats 70000000
set_option maxRecDepth 7200
theorem uBSi {P:ℤ} (hp0:2048≤P):EvenRules53 P ⟨14215442,11107347,-10684302,5000429,3754182,-6279375,-4982801,0,1225929,2000,0,6000,6000,0,0,0,0⟩:=by
 constructor
 ·intro k r e w a H c b v i p T u h lev hb0 hz cost
  have hmin:2048≤H:=by unfold ubJ at lev;split at lev<;>omega
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have h4:4∣k-r+w:=by have :=dvd_trans h.hd hb0;omega
  have hwke:2∣k+w-e:=by have:=h.q.hp;omega
  obtain ⟨ez,ezr,erz,kz,kwz,az,ar⟩:=h.noG hz
  rcases cost with d0x0|d0x0|d0x0;linarith only[h.q.hc,h.q.hi,h.q.hv.1,h.bi,h.so,un,ut,ezr,erz,d0x0];linarith only[h.q.hc,h.q.he.1,h.q.hi,h.q.hv.1,h.bi,h.so,un,ut,hmin,erz,d0x0];linarith only[h.q.hc,h.q.he.2,h.q.hi,h.q.hv.1,h.b0,h.so,un,ut,hmin,kwz,d0x0]
 ·intro k r e w a H G c b v i p T u h lev hb0 hg ie hw
  have hmin:2048≤H:=by unfold ubJ at lev;split at lev<;>omega
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have h4:4∣k-r+w:=by have :=dvd_trans h.hd hb0;omega
  have hwke:2∣k+w-e:=by have:=h.q.hp;omega
  linarith only[h.q.hc,h.q.he.2,h.q.hi,h.bi,h.so,re,un,ut,uv,hmin,hg,hw]
 ·intro k r e w a H G c b v i p T u h lev hb0 high
  have hmin:2048≤H:=by unfold ubJ at lev;split at lev<;>omega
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
  rcases h.vCases with d0x0|⟨d0x0,d0x1,d0x2,d0x3,d0x4,d0x5⟩;obtain d1x0|d1x0:=ubV hb0 (by omega) 2;linarith only[h.q.hc,h.q.he.2,h.q.hi,h.q.hv.1,h.b0,h.so,un,ut,hmin,hg,la,high.eq,d1x0];rcases h.bucket hg with d2x0|⟨d2x0,d2x1⟩|⟨d2x0,d2x1⟩|⟨d2x0,d2x1⟩;linarith only[h.q.hc,h.q.he.2,h.q.hi,h.bi,un,ut,hmin,lm,high.eq,high.w5,d0x0,d1x0,d2x0];linarith only[h.q.he.2,h.q.hi,h.b0,h.so,un,ut,hmin,lm,la,high.eq,d0x0,d2x0,d2x1];linarith only[h.q.he.2,h.q.hi,h.b0,h.so,un,ut,cm,hmin,lm,la,high.eq,d0x0,d2x0];linarith only[h.q.he.2,h.q.hi,h.b0,h.so,un,ut,cm,hmin,lm,la,high.eq,d0x0,d2x1];obtain d1x0|d1x0:=ubV hb0 (by omega) 2;linarith only[h.q.hc,h.q.he.2,h.q.hi,h.b0,h.so,h.pay.pole.1,un,hmin,hg,high.eq,d0x0,d0x1,d1x0];rcases h.bucket hg with d2x0|⟨d2x0,d2x1⟩|⟨d2x0,d2x1⟩|⟨d2x0,d2x1⟩;linarith only[h.q.hc,h.q.he.2,h.q.hi,h.bi,h.pay.pole.1,un,hmin,high.eq,high.w2,d0x0,d0x1,d1x0,d2x0];linarith only[h.q.he.2,h.q.hi,h.bi,h.so,h.pay.pole.1,un,hmin,high.eq,high.w2,d0x0,d0x1,d2x0,d2x1];linarith only[h.q.he.2,h.q.hi,h.bi,h.so,h.pay.pole.1,un,cm,hmin,high.eq,high.w2,d0x0,d0x1,d2x0];linarith only[h.q.he.2,h.q.hi,h.bi,h.so,h.pay.pole.1,un,cm,hmin,high.eq,high.w2,d0x0,d0x1,d2x1]

end ProximityPrize.SubmissionBinaryLower.ube.ubf
end ProofsPriceNativeE2048x69



section ProofsPriceNativeE64x69
namespace ProximityPrize.SubmissionBinaryLower.ube.ubf
set_option autoImplicit false
set_option maxHeartbeats 70000000
set_option maxRecDepth 7200
theorem uBSk:EvenRules53 64 ⟨163218460,121595179,-191304931,54511082,41244251,-14156382,-55211897,4626426,14678461,2000,0,6000,6000,0,0,0,0⟩:=by
 constructor
 ·intro k r e w a H c b v i p T u h lev hb0 hz cost
  norm_num[ubJ] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ez,ezr,erz,kz,kwz,az,ar⟩:=h.noG hz
  linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.he.1,h.q.hi,h.bi,h.so,un,ut,yn,ezr,erz,hz.hw]
 ·intro k r e w a H G c b v i p T u h lev hb0 hg ie hw
  norm_num[ubJ] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain d0x0|d0x0:=step53 k 2
  ·rcases h.vCases with d1x0|⟨d1x0,d1x1,d1x2,d1x3,d1x4,d1x5⟩
   ·obtain d2x0|d2x0:=step53 k 0
    ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hi,h.q.hr,h.so,un,ut,ue,yn,hg,hw,d1x0,d2x0]
    ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.he.2,h.q.hi,h.bi,h.so,un,ut,yn,hg,hw,d1x0,d2x0]
   ·obtain d2x0|d2x0:=ubV hb0 (by decide) 0
    ·obtain d3x0|d3x0:=step53 w (-1)
     ·obtain d4x0|d4x0:=step53 k 1
      ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.he.2,h.q.hi,h.bi,h.pay.pole.1,un,yn,hg,d1x0,d1x2,d1x3,d4x0]
      ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.he.2,h.q.hi,h.bi,h.pay.pole.1,un,yn,hg,d1x0,d1x2,d3x0,d4x0]
     ·obtain d4x0|d4x0:=h.byR74 0
      ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.he.2,d1x3,d2x0,d3x0,d4x0]
      ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hi,h.b0,h.so,h.pay.pole.1,un,yn,hg,ie,d0x0,d1x0,d4x0]
    ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hv.2,hw,d0x0,d1x0,d2x0]
  ·obtain d1x0|d1x0:=h.byR74 0
   ·obtain d2x0|d2x0:=ubV hb0 (by decide) 0
    ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.he.2,h.q.hi,h.bi,un,ut,uv,yn,hg,d0x0,d1x0,d2x0]
    ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.he.2,h.q.hi,h.bi,un,ut,uv,yn,hg,hw,d1x0,d2x0]
   ·obtain d2x0|d2x0:=step53 k 3
    ·rcases h.vCases with d3x0|⟨d3x0,d3x1,d3x2,d3x3,d3x4,d3x5⟩
     ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.he.2,h.q.hi,h.bi,h.so,un,ut,yn,hg,hw,d0x0,d3x0]
     ·obtain d4x0|d4x0:=ubV hb0 (by decide) 0
      ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.he.2,h.q.hi,h.bi,h.pay.pole.1,un,yn,hg,d0x0,d3x0,d3x3,d4x0]
      ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hv.2,hw,d2x0,d3x0,d4x0]
    ·obtain d3x0|d3x0:=h.byR74 1
     ·obtain d4x0|d4x0:=ubV hb0 (by decide) 0
      ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.he.2,h.q.hi,h.bi,un,ut,uv,yn,hg,d2x0,d3x0,d4x0]
      ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.he.2,h.q.hi,h.bi,un,ut,uv,yn,hg,hw,d3x0,d4x0]
     ·obtain d4x0|d4x0:=step53 k 4
      ·rcases h.vCases with d5x0|⟨d5x0,d5x1,d5x2,d5x3,d5x4,d5x5⟩
       ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.he.2,h.q.hi,h.bi,h.so,un,ut,yn,hg,hw,d2x0,d5x0]
       ·obtain d6x0|d6x0:=ubV hb0 (by decide) 0
        ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.he.2,h.q.hi,h.bi,h.pay.pole.1,un,yn,hg,d2x0,d5x0,d5x3,d6x0]
        ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hv.2,hw,d4x0,d5x0,d6x0]
      ·obtain d5x0|d5x0:=h.byR74 2
       ·obtain d6x0|d6x0:=ubV hb0 (by decide) 0
        ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.he.2,h.q.hi,h.bi,un,ut,uv,yn,hg,d4x0,d5x0,d6x0]
        ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.he.2,h.q.hi,h.bi,un,ut,uv,yn,hg,hw,d5x0,d6x0]
       ·obtain d6x0|d6x0:=step53 k 5
        ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hi,h.b0,h.so,un,ut,yn,hg,ie,hw,d5x0,d6x0]
        ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.he.2,h.q.hi,h.bi,h.so,un,ut,uv,yn,hg,hw,d6x0]
 ·intro k r e w a H G c b v i p T u h lev hb0 high
  norm_num[ubJ] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have hg:=high.hi
  have ie:=high.src
  have hw:r+1≤w:=high.hw
  obtain ⟨lm,la,lb⟩:=h.peak high.toHigh53
  rcases h.vCases with d0x0|⟨d0x0,d0x1,d0x2,d0x3,d0x4,d0x5⟩
  ·obtain d1x0|d1x0:=ubV hb0 (by decide) 2
   ·obtain d2x0|d2x0:=h.byR74 25
    ·obtain d3x0|d3x0:=step53 i 0
     ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.he.2,h.q.hv.1,h.q.ha,h.b0,hg,la,high.eq,d1x0,d2x0,d3x0]
     ·obtain d4x0|d4x0:=step53 w 77
      ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.ha,h.b0,un,ut,yn,cm,hg,ie,la,high.eq,d0x0,d3x0,d4x0]
      ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.he.2,h.q.hv.1,h.q.hv.2,h.b0,h.so,d1x0,d2x0,d4x0]
    ·rcases h.ueM high.toHigh53 with ⟨d3x0,d3x1⟩|d3x0|⟨d3x0,d3x1,d3x2,d3x3⟩|⟨d3x0,d3x1,d3x2,d3x3⟩
     ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.he.1,h.q.hi,h.bi,h.so,un,ay,cm,hg,high.eq,d0x0,d1x0,d2x0,d3x0]
     ·rcases h.bucket hg with d4x0|⟨d4x0,d4x1⟩|⟨d4x0,d4x1⟩|⟨d4x0,d4x1⟩
      ·obtain d5x0|d5x0:=step53 k 38
       ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.he.1,h.q.hv.1,h.b0,h.so,un,ut,yn,hg,ie,d2x0,d5x0]
       ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hi,h.bi,un,ut,yn,high.eq,d0x0,d1x0,d2x0,d3x0,d4x0,d5x0]
      ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hv.1,h.q.ha,h.b0,h.so,un,ut,yn,la,hw,high.eq,d1x0,d4x0,d4x1]
      ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hv.1,h.q.hv.2,h.q.ha,h.b0,h.so,hw,high.eq,d1x0,d4x0]
      ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hv.1,h.q.hv.2,h.q.ha,h.b0,h.so,hw,high.eq,d1x0,d4x0]
     ·obtain d4x0|d4x0:=ubS (ubj a) (by decide) 0
      ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[ay,d3x1,d4x0]
      ·obtain d5x0|d5x0:=step53 r 52
       ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hv.1,h.b0,h.so,hg,ie,high.eq,d1x0,d2x0,d3x1,d5x0]
       ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.he.2,h.q.hi,h.bi,h.so,h.pay.pole.1,un,cm,hg,d0x0,d1x0,d4x0,d5x0]
     ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.he.2,h.q.hi,h.q.hv.1,h.b0,h.so,h.pay.pole.1,un,ay,cm,hg,high.eq,d1x0,d3x2]
   ·rcases h.bucket hg with d2x0|⟨d2x0,d2x1⟩|⟨d2x0,d2x1⟩|⟨d2x0,d2x1⟩
    ·rcases h.ubv high.toHigh53 with ⟨d3x0,d3x1⟩|⟨d3x0,d3x1,d3x2,d3x3⟩|⟨d3x0,d3x1,d3x2,d3x3⟩|⟨d3x0,d3x1,d3x2,d3x3,d3x4⟩|⟨d3x0,d3x1,d3x2,d3x3,d3x4⟩
     ·obtain d4x0|d4x0:=h.byT74 0
      ·obtain d5x0|d5x0:=ubS (ubj a) (by decide) 1
       ·obtain d6x0|d6x0:=step53 p 385
        ·rcases h.cash67 with d7x0|⟨d7x0,d7x1⟩
         ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[d3x0,d7x0]
         ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.he.1,h.q.hv.1,ay,ie,lm,high.eq,d1x0,d2x0,d3x0,d4x0,d5x0,d6x0,d7x1]
        ·obtain d7x0|d7x0:=step53 k 53
         ·rcases h.cash67 with d8x0|⟨d8x0,d8x1⟩
          ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[d3x0,d8x0]
          ·obtain d9x0|d9x0:=step53 e 0
           ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hv.1,ie,lm,high.eq,d1x0,d2x0,d7x0,d9x0]
           ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.bi,ay,lm,high.eq,d0x0,d1x0,d2x0,d3x0,d4x0,d5x0,d7x0,d9x0]
         ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.he.1,h.q.hi,h.bi,ay,lm,high.eq,d0x0,d2x0,d3x0,d4x0,d5x0,d7x0]
       ·obtain d6x0|d6x0:=h.byR74 22
        ·rcases h.cash67 with d7x0|⟨d7x0,d7x1⟩
         ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[d3x0,d7x0]
         ·obtain d8x0|d8x0:=step53 r 44
          ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hv.1,h.q.hv.2,ya,hg,ie,lm,d5x0,d8x0]
          ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hi,h.bi,high.w5,d0x0,d1x0,d2x0,d3x0,d4x0,d5x0,d6x0,d8x0]
        ·obtain d7x0|d7x0:=step53 k 53
         ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hv.1,h.q.hv.2,ie,high.w5,d1x0,d2x0,d6x0,d7x0]
         ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.he.1,h.q.hi,h.bi,ay,high.eq,high.w5,d0x0,d2x0,d3x0,d4x0,d6x0,d7x0]
      ·rcases h.cash67 with d5x0|⟨d5x0,d5x1⟩
       ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[d3x0,d5x0]
       ·obtain d6x0|d6x0:=ubS (ubj a) (by decide) 1
        ·obtain d7x0|d7x0:=step53 p 367
         ·obtain d8x0|d8x0:=step53 k 53
          ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.bi,un,ay,ie,lm,high.eq,d0x0,d1x0,d2x0,d5x1,d6x0,d7x0,d8x0]
          ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.he.1,h.q.hi,h.bi,un,ay,lm,high.eq,d0x0,d2x0,d5x1,d6x0,d7x0,d8x0]
         ·obtain d8x0|d8x0:=step53 k 53
          ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.bi,un,ay,ie,lm,high.eq,d0x0,d1x0,d2x0,d4x0,d6x0,d8x0]
          ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.he.1,h.q.hi,h.bi,un,ay,lm,high.eq,d0x0,d2x0,d4x0,d6x0,d8x0]
        ·obtain d7x0|d7x0:=h.byR74 22
         ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.bi,un,ya,ie,lm,high.w5,d0x0,d1x0,d2x0,d4x0,d6x0,d7x0]
         ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.he.1,h.q.hi,h.bi,un,ay,high.eq,high.w5,d0x0,d1x0,d2x0,d4x0,d7x0]
     ·obtain d4x0|d4x0:=h.byR74 21
      ·obtain d5x0|d5x0:=step53 k 53
       ·obtain d6x0|d6x0:=step53 w 85
        ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.ha,hg,high.eq,d1x0,d5x0,d6x0]
        ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.bi,h.pay.pole.1,un,yn,high.eq,d0x0,d1x0,d2x0,d3x1,d3x2,d4x0,d6x0]
       ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.ha,h.bi,h.pay.pole.1,un,yn,hg,lm,high.eq,d0x0,d3x2,d4x0,d5x0]
      ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hi,h.bi,h.pay.pole.1,un,ay,high.eq,d0x0,d1x0,d2x0,d3x1,d3x2,d4x0]
     ·rcases h.ueM high.toHigh53 with ⟨d4x0,d4x1⟩|d4x0|⟨d4x0,d4x1,d4x2,d4x3⟩|⟨d4x0,d4x1,d4x2,d4x3⟩
      ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[d3x0,d4x0]
      ·obtain d5x0|d5x0:=step53 k 53
       ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.he.2,lm,high.eq,d0x0,d1x0,d2x0,d3x1,d5x0]
       ·obtain d6x0|d6x0:=h.byR74 21
        ·obtain d7x0|d7x0:=step53 p 189
         ·obtain d8x0|d8x0:=step53 a 0
          ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.he.2,lm,high.eq,d0x0,d2x0,d3x1,d3x3,d5x0,d7x0,d8x0]
          ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.he.2,hg,lm,d0x0,d3x1,d6x0,d8x0]
         ·obtain d8x0|d8x0:=step53 w 85
          ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.he.2,h.q.hi,h.q.ha,h.bi,h.pay.pole.1,un,yn,hg,high.eq,d0x0,d5x0,d8x0]
          ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.he.2,lm,high.eq,d0x0,d2x0,d3x1,d6x0,d8x0]
        ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hi,high.eq,d0x0,d2x0,d3x1,d3x2,d4x0,d6x0]
      ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hi,h.bi,h.pay.pole.1,un,ay,high.eq,d0x0,d1x0,d2x0,d3x1,d4x1,d4x2]
      ·obtain d5x0|d5x0:=step53 r 44
       ·obtain d6x0|d6x0:=step53 a 2
        ·obtain d7x0|d7x0:=ubS (ubj a) (by decide) 0
         ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[ay,d4x1,d7x0]
         ·obtain d8x0|d8x0:=h.byR74 21
          ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.he.2,hg,lm,d0x0,d3x1,d4x1,d8x0]
          ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hi,d0x0,d3x1,d5x0,d8x0]
        ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.he.2,hg,lm,d0x0,d3x1,d5x0,d6x0]
       ·obtain d6x0|d6x0:=step53 p 154
        ·obtain d7x0|d7x0:=ubS (ubj a) (by decide) 1
         ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.he.2,ay,high.eq,d0x0,d1x0,d2x0,d3x1,d4x3,d5x0,d6x0,d7x0]
         ·obtain d8x0|d8x0:=step53 a 4
          ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.he.2,high.eq,d0x0,d1x0,d2x0,d3x1,d4x3,d5x0,d6x0,d8x0]
          ·obtain d9x0|d9x0:=h.byR74 22
           ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.he.2,hg,high.eq,high.w5,d0x0,d3x1,d8x0,d9x0]
           ·obtain d10x0|d10x0:=step53 r 46
            ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hi,d0x0,d3x1,d9x0,d10x0]
            ·obtain d11x0|d11x0:=ubS (ubj a) (by decide) 3
             ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.he.2,h.bi,h.pay.pole.1,un,ay,high.eq,d0x0,d1x0,d2x0,d4x3,d6x0,d10x0,d11x0]
             ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hi,h.bi,h.pay.pole.1,un,ya,high.eq,high.w5,d0x0,d1x0,d2x0,d3x1,d11x0]
        ·obtain d7x0|d7x0:=ubS (ubj a) (by decide) 1
         ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.he.2,h.q.hi,h.bi,h.pay.pole.1,un,ay,high.eq,d0x0,d1x0,d2x0,d5x0,d7x0]
         ·obtain d8x0|d8x0:=step53 e 0
          ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hi,d0x0,d3x1,d8x0]
          ·obtain d9x0|d9x0:=step53 k 53
           ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.he.2,high.w5,d0x0,d1x0,d2x0,d3x1,d5x0,d9x0]
           ·obtain d10x0|d10x0:=step53 r 45
            ·obtain d11x0|d11x0:=step53 p 156
             ·obtain d12x0|d12x0:=step53 a 4
              ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.he.2,high.eq,d0x0,d2x0,d3x1,d4x3,d5x0,d9x0,d11x0,d12x0]
              ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.he.2,hg,high.eq,high.w5,d0x0,d3x1,d10x0,d12x0]
             ·obtain d12x0|d12x0:=step53 w 87
              ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.he.2,h.q.hi,h.bi,h.pay.pole.1,un,hg,d0x0,d5x0,d7x0,d9x0,d12x0]
              ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.he.2,high.w5,d0x0,d2x0,d3x1,d10x0,d12x0]
            ·obtain d11x0|d11x0:=h.byR74 22
             ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.he.2,d10x0,d11x0]
             ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hi,h.bi,h.pay.pole.1,un,ay,high.eq,high.w5,d0x0,d1x0,d2x0,d8x0,d11x0]
     ·obtain d4x0|d4x0:=ubS (ubj a) (by decide) 1
      ·obtain d5x0|d5x0:=step53 p 386
       ·obtain d6x0|d6x0:=step53 k 53
        ·obtain d7x0|d7x0:=step53 e 0
         ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hv.1,ie,lm,high.eq,d1x0,d2x0,d6x0,d7x0]
         ·obtain d8x0|d8x0:=h.byR74 21
          ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hv.1,h.q.hv.2,hg,ie,lm,high.eq,d3x1,d8x0]
          ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[ay,high.eq,d2x0,d3x1,d4x0,d7x0,d8x0]
        ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.he.1,h.q.hv.1,ay,ie,high.eq,high.w5,d2x0,d3x3,d4x0,d5x0,d6x0]
       ·obtain d6x0|d6x0:=step53 k 53
        ·obtain d7x0|d7x0:=step53 e 0
         ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hv.1,ie,lm,high.eq,d1x0,d2x0,d6x0,d7x0]
         ·obtain d8x0|d8x0:=h.byR74 21
          ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hv.1,h.q.hv.2,hg,ie,lm,high.eq,d3x1,d8x0]
          ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[ay,high.eq,d2x0,d3x1,d4x0,d7x0,d8x0]
        ·obtain d7x0|d7x0:=step53 p 413
         ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.he.1,h.q.hv.1,ay,ie,lm,high.eq,d2x0,d3x3,d4x0,d6x0,d7x0]
         ·obtain d8x0|d8x0:=step53 r 44
          ·obtain d9x0|d9x0:=step53 w 86
           ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.he.1,h.q.hv.1,hg,ie,lm,d3x1,d9x0]
           ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.bi,h.pay.pole.1,un,ay,ie,lm,high.eq,d0x0,d2x0,d6x0,d8x0,d9x0]
          ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.he.1,ay,high.eq,d2x0,d3x1,d4x0,d8x0]
      ·obtain d5x0|d5x0:=h.byR74 22
       ·obtain d6x0|d6x0:=step53 r 44
        ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hv.1,h.q.hv.2,ya,hg,ie,lm,d4x0,d6x0]
        ·obtain d7x0|d7x0:=step53 k 52
         ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hv.1,h.q.hv.2,ie,high.w5,d1x0,d2x0,d6x0,d7x0]
         ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.bi,h.pay.pole.1,un,ay,high.eq,high.w5,d0x0,d2x0,d3x2,d5x0,d6x0,d7x0]
       ·obtain d6x0|d6x0:=step53 k 53
        ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hv.1,h.q.hv.2,ie,high.w5,d1x0,d2x0,d5x0,d6x0]
        ·obtain d7x0|d7x0:=step53 w 88
         ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.he.1,h.q.hi,h.bi,h.pay.pole.1,un,ay,high.eq,d0x0,d2x0,d5x0,d6x0,d7x0]
         ·obtain d8x0|d8x0:=h.byR74 23
          ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.bi,h.pay.pole.1,un,ay,high.eq,high.w5,d0x0,d2x0,d3x2,d6x0,d7x0,d8x0]
          ·obtain d9x0|d9x0:=ubS (ubj a) (by decide) 4
           ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.he.1,h.q.hi,h.bi,h.pay.pole.1,un,ay,high.eq,d0x0,d1x0,d2x0,d8x0,d9x0]
           ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.he.1,h.q.hi,h.bi,h.pay.pole.1,un,high.w5,d0x0,d1x0,d2x0,d6x0,d9x0]
     ·obtain d4x0|d4x0:=ubS (ubj a) (by decide) 1
      ·obtain d5x0|d5x0:=step53 p 386
       ·obtain d6x0|d6x0:=step53 k 53
        ·obtain d7x0|d7x0:=step53 e 0
         ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hv.1,ie,lm,high.eq,d1x0,d2x0,d6x0,d7x0]
         ·obtain d8x0|d8x0:=h.byR74 21
          ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hv.1,h.q.hv.2,hg,ie,lm,high.eq,d3x1,d8x0]
          ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[ay,high.eq,d2x0,d3x1,d4x0,d7x0,d8x0]
        ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.he.1,h.q.hv.1,ay,ie,high.eq,high.w5,d2x0,d3x3,d4x0,d5x0,d6x0]
       ·obtain d6x0|d6x0:=step53 k 53
        ·obtain d7x0|d7x0:=step53 e 0
         ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hv.1,ie,lm,high.eq,d1x0,d2x0,d6x0,d7x0]
         ·obtain d8x0|d8x0:=h.byR74 21
          ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hv.1,h.q.hv.2,hg,ie,lm,high.eq,d3x1,d8x0]
          ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[ay,high.eq,d2x0,d3x1,d4x0,d7x0,d8x0]
        ·obtain d7x0|d7x0:=step53 p 413
         ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.he.1,h.q.hv.1,ay,ie,lm,high.eq,d2x0,d3x3,d4x0,d6x0,d7x0]
         ·obtain d8x0|d8x0:=step53 r 44
          ·obtain d9x0|d9x0:=step53 w 86
           ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.he.1,h.q.hv.1,hg,ie,lm,d3x1,d9x0]
           ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.bi,h.pay.pole.1,un,ay,ie,lm,high.eq,d0x0,d2x0,d6x0,d8x0,d9x0]
          ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.he.1,ay,high.eq,d2x0,d3x1,d4x0,d8x0]
      ·obtain d5x0|d5x0:=h.byR74 22
       ·obtain d6x0|d6x0:=step53 r 44
        ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hv.1,h.q.hv.2,ya,hg,ie,lm,d4x0,d6x0]
        ·obtain d7x0|d7x0:=step53 k 52
         ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hv.1,h.q.hv.2,ie,high.w5,d1x0,d2x0,d6x0,d7x0]
         ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.bi,h.pay.pole.1,un,ay,high.eq,high.w5,d0x0,d2x0,d3x2,d5x0,d6x0,d7x0]
       ·obtain d6x0|d6x0:=step53 k 53
        ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hv.1,h.q.hv.2,ie,high.w5,d1x0,d2x0,d5x0,d6x0]
        ·obtain d7x0|d7x0:=step53 w 88
         ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.he.1,h.q.hi,h.bi,h.pay.pole.1,un,ay,high.eq,d0x0,d2x0,d5x0,d6x0,d7x0]
         ·obtain d8x0|d8x0:=h.byR74 23
          ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.bi,h.pay.pole.1,un,ay,high.eq,high.w5,d0x0,d2x0,d3x2,d6x0,d7x0,d8x0]
          ·obtain d9x0|d9x0:=ubS (ubj a) (by decide) 4
           ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.he.1,h.q.hi,h.bi,h.pay.pole.1,un,ay,high.eq,d0x0,d1x0,d2x0,d8x0,d9x0]
           ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.he.1,h.q.hi,h.bi,h.pay.pole.1,un,high.w5,d0x0,d1x0,d2x0,d6x0,d9x0]
    ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hi,h.bi,h.so,un,ut,yn,lm,la,high.eq,high.w2,d0x0,d2x0,d2x1]
    ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hi,h.bi,h.so,un,ut,yn,lm,la,high.eq,high.w2,d0x0,d2x0,d2x1]
    ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hi,h.bi,h.so,un,ut,yn,cm,lm,la,high.eq,high.w2,d0x0,d2x1]
  ·obtain d1x0|d1x0:=ubV hb0 (by decide) 2
   ·obtain d2x0|d2x0:=step53 w 76
    ·obtain d3x0|d3x0:=ubV hb0 (by decide) 1
     ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[hg,hw,high.eq,d0x1,d0x3,d3x0]
     ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.he.2,h.q.hi,h.bi,h.pay.pole.1,un,yn,cm,hg,high.eq,d0x0,d0x1,d2x0,d3x0]
    ·rcases h.bucket hg with d3x0|⟨d3x0,d3x1⟩|⟨d3x0,d3x1⟩|⟨d3x0,d3x1⟩
     ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[high.eq,d0x1,d0x3,d1x0,d2x0,d3x0]
     ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[hw,high.eq,d0x1,d0x3,d1x0,d3x0]
     ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[hw,high.eq,d0x1,d0x3,d1x0,d3x0]
     ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[hw,high.eq,d0x1,d0x3,d1x0,d3x0]
   ·rcases h.bucket hg with d2x0|⟨d2x0,d2x1⟩|⟨d2x0,d2x1⟩|⟨d2x0,d2x1⟩
    ·rcases h.ubv high.toHigh53 with ⟨d3x0,d3x1⟩|⟨d3x0,d3x1,d3x2,d3x3⟩|⟨d3x0,d3x1,d3x2,d3x3⟩|⟨d3x0,d3x1,d3x2,d3x3,d3x4⟩|⟨d3x0,d3x1,d3x2,d3x3,d3x4⟩
     ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[d0x4,d3x0]
     ·obtain d4x0|d4x0:=h.byR74 21
      ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.he.2,h.q.hv.2,hg,high.eq,high.w2,d0x0,d0x1,d4x0]
      ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hi,h.bi,h.pay.pole.1,un,yn,ie,high.eq,d0x0,d0x1,d1x0,d2x0,d4x0]
     ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.he.2,h.q.hi,high.w2,d0x0,d0x1,d3x2]
     ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[ie,high.w2,d0x0,d0x1,d3x1]
     ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[ie,high.w2,d0x0,d0x1,d3x1]
    ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.he.2,h.q.hi,h.bi,h.so,h.pay.pole.1,un,yn,high.eq,high.w2,d0x0,d0x1,d2x0,d2x1]
    ·obtain d3x0|d3x0:=h.byR74 64
     ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.he.2,h.q.hv.2,high.eq,high.w2,d0x0,d0x1,d2x0,d3x0]
     ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hi,h.bi,h.so,h.pay.pole.1,un,yn,ie,high.eq,d0x0,d0x1,d2x0,d2x1,d3x0]
    ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.he.2,h.q.hi,h.bi,h.so,h.pay.pole.1,un,yn,cm,high.eq,high.w2,d0x0,d0x1,d2x1]

end ProximityPrize.SubmissionBinaryLower.ube.ubf
end ProofsPriceNativeE64x69
