import ProximityPrize.SubmissionBinaryLower.AffineZero68
import ProximityPrize.SubmissionBinaryLower.Price60

set_option linter.all false

section EarlierProof
namespace ProximityPrize.SubmissionBinaryLower.B6430Wall1R.Point39
set_option autoImplicit false
set_option maxHeartbeats 24000000
set_option maxRecDepth 7200
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
theorem payFreshF69:Rules53 .f 16 ⟨649183233,649183153,-370624376,100000200,340266722,-208280097,-38638251,69319125,81948844,50,38187220,-34498177,-234979369,20,24599524,0,4552711⟩:=by
 constructor
 ·intro k r e w a H c b v i p T u z L xT yT h lev hb0 hz cost
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ez,ezr,erz,kz,kwz,az,ar⟩:=h.noG hz
  change ZeroP45 _ _ _ _ _ at cost
  have cc:4*(k-r+w)≤ -16 ∨ 0≤4*(k-r+w):=by omega
  rcases cost with ⟨t0,l0,x0,y0⟩|⟨t0,y0⟩|⟨t0,y0⟩
  ·linarith only[h.q.hc,h.q.hi,h.q.hr,h.q.hs,h.bi,h.cz,h.pay.pos,h.pay.pole.1,re,ut,yn,ezr,t0,l0,y0]
  ·rcases h.noGPay with d0x0|⟨d0x0,d0x1⟩|d0x0
   ·rcases h.zeros60 with ⟨d1x0,d1x1⟩|⟨d1x0,d1x1⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩
    ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.q.hr,h.q.ha,h.bi,h.cz,h.pay.pos,av,ur,yn,erz,t0,y0,d1x1]
    ·linarith only[h.q.hc,h.q.hL,h.q.hr,h.bi,h.cz,h.limit,h.pay.pos,h.pay.pole.1,re,ut,ay,ezr,t0,y0,d0x0,d1x1]
    ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (0) with d2x0|d2x0
     ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.q.hr,h.bi,h.cz,ut,ay,erz,t0,y0,d1x0,d1x2,d1x3,d2x0]
     ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.q.hv.2,h.bi,h.cz,h.limit,h.pay.pos,ut,erz,t0,y0,d1x0,d1x3,d2x0]
    ·rcases step53 b (0) with d2x0|d2x0
     ·rcases step53 i (0) with d3x0|d3x0
      ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hr,h.cz,h.limit,h.pay.pole.1,ut,yn,ezr,t0,y0,d0x0,d1x3,d2x0,d3x0]
      ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (0) with d4x0|d4x0
       ·linarith only[h.q.hc,h.q.hL,h.q.hv.2,h.q.hr,h.cz,h.pay.pos,ut,ay,ez,t0,y0,d1x0,d1x3,d2x0,d3x0,d4x0]
       ·linarith only[h.q.hc,h.q.hL,h.q.hv.2,h.q.hr,h.cz,h.limit,h.pay.pos,ut,ez,t0,y0,d1x0,d1x3,d2x0,d3x0,d4x0]
     ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (0) with d3x0|d3x0
      ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hr,h.bi,h.cz,h.pay.pos,h.pay.pole.1,ut,ay,ezr,t0,y0,d1x3,d2x0,d3x0]
      ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.bi,h.cz,h.limit,h.pay.pos,h.pay.pole.1,h.oddLimit,ut,ezr,t0,y0,d1x3,d2x0,d3x0]
    ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.bi,h.cz,h.pay.pos,ut,ay,ez,erz,t0,y0,d1x0,d1x2,d1x3]
    ·rcases h.neg hz with d2x0|⟨d2x0,d2x1⟩
     ·rcases h.vCases with d3x0|⟨d3x0,d3x1,d3x2,d3x3,d3x4,d3x5⟩
      ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (0) with d4x0|d4x0
       ·rcases step53 b (0) with d5x0|d5x0
        ·rcases step53 i (0) with d6x0|d6x0
         ·linarith only[h.q.hc,h.q.hL,h.q.hr,h.cz,re,ut,ay,t0,y0,d1x0,d1x3,d2x0,d3x0,d4x0,d5x0,d6x0]
         ·rcases step53 k (3) with d7x0|d7x0
          ·linarith only[h.q.hc,h.q.hL,h.q.hv.2,h.q.hr,h.cz,ut,ay,ez,t0,y0,d1x0,d1x3,d3x0,d4x0,d5x0,d7x0]
          ·rcases step53 w (0) with d8x0|d8x0
           ·rcases step53 k (4) with d9x0|d9x0
            ·linarith only[h.q.hc,h.q.hL,h.q.hr,h.cz,h.pay.pos,ut,yn,ez,y0,d1x0,d3x0,d5x0,d6x0,d8x0,d9x0]
            ·linarith only[h.q.hc,h.q.hL,h.q.hv.2,h.q.hr,h.cz,ut,ay,ez,y0,d1x0,d1x3,d2x0,d3x0,d4x0,d5x0,d9x0]
           ·linarith only[h.q.hc,h.q.hL,h.q.hv.2,h.q.hr,h.cz,ut,ay,ez,y0,d1x0,d1x3,d3x0,d4x0,d5x0,d7x0,d8x0]
        ·rcases step53 k (3) with d6x0|d6x0
         ·linarith only[h.q.hc,h.q.hL,h.q.hv.2,h.q.hr,h.bi,h.cz,ut,ay,ez,t0,y0,d1x0,d1x3,d3x0,d4x0,d6x0]
         ·rcases step53 w (0) with d7x0|d7x0
          ·rcases step53 k (4) with d8x0|d8x0
           ·linarith only[h.q.hc,h.q.hL,h.q.hv.1,h.q.hr,h.bi,h.cz,h.pay.pos,h.pay.pole.1,ut,yn,ezr,y0,d5x0,d7x0,d8x0]
           ·linarith only[h.q.hc,h.q.hL,h.q.hv.2,h.q.hr,h.bi,h.cz,ut,ay,ez,y0,d1x0,d1x3,d2x0,d3x0,d4x0,d8x0]
          ·linarith only[h.q.hc,h.q.hL,h.q.hv.1,h.q.hv.2,h.q.hr,h.bi,h.cz,ut,ay,ezr,y0,d1x0,d1x3,d4x0,d6x0,d7x0]
       ·rcases step53 w (0) with d5x0|d5x0
        ·rcases step53 k (4) with d6x0|d6x0
         ·linarith only[h.q.hc,h.q.hL,h.q.hv.1,h.bi,h.cz,h.pay.pos,h.pay.pole.1,h.oddLimit,ut,ezr,t0,y0,d4x0,d5x0,d6x0]
         ·rcases step53 r (0) with d7x0|d7x0
          ·rcases splitMultiple53 hb0 (by decide) (1) with d8x0|d8x0
           ·linarith only[d2x0,d6x0,d7x0,d8x0]
           ·linarith only[h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,ya,d0x0,d4x0,d5x0,d8x0]
          ·rcases step53 e (0) with d8x0|d8x0
           ·linarith only[h.q.hc,h.q.hL,h.bi,h.cz,h.pay.pos,ut,y0,d0x0,d1x0,d1x3,d3x0,d4x0,d5x0,d6x0,d7x0,d8x0]
           ·linarith only[h.q.hv.1,ya,ez,d0x0,d4x0,d5x0,d6x0,d8x0]
        ·rcases splitGap53 h.q.hp (by decide) (0) with d6x0|d6x0
         ·rcases step53 k (3) with d7x0|d7x0
          ·linarith only[h.q.hc,h.q.hL,h.q.hv.1,h.q.hr,h.bi,h.cz,h.pay.pos,ut,erz,y0,d1x0,d4x0,d5x0,d6x0,d7x0]
          ·linarith only[h.q.hc,h.q.hL,h.q.hv.1,h.bi,h.cz,h.limit,ut,ez,erz,y0,d1x0,d1x3,d4x0,d5x0,d6x0,d7x0]
         ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hi,h.bi,h.cz,h.limit,h.pay.pos,ut,ay,hz.hw,y0,d1x0,d1x3,d3x0,d6x0]
      ·obtain ⟨ve,vr,vw,_⟩:=hz.hv d3x0
       linarith only[h.q.he.1,h.q.hv.2,t0,d0x0,d1x2,d3x0,vr,vw]
     ·rcases step53 a (0) with d3x0|d3x0
      ·rcases step53 k (5) with d4x0|d4x0
       ·linarith only[h.q.hc,h.q.hL,h.q.hv.1,h.q.hv.2,h.q.hr,h.bi,h.cz,ut,yn,ezr,t0,y0,d1x0,d1x3,d3x0,d4x0]
       ·linarith only[h.q.hc,h.q.hL,h.q.hr,h.bi,h.cz,h.pay.pos,h.pay.pole.1,re,un,av,yn,y0,d0x0,d1x3,d3x0,d4x0]
      ·rcases step53 b (0) with d4x0|d4x0
       ·rcases step53 i (0) with d5x0|d5x0
        ·linarith only[h.q.he.1,h.q.hr,t0,d0x0,d2x0,d3x0,d5x0]
        ·linarith only[h.q.hc,h.q.hL,h.q.hv.2,h.q.hr,h.cz,h.pay.pos,ut,ay,ez,y0,d0x0,d1x0,d1x3,d2x0,d4x0,d5x0]
       ·linarith only[h.q.hc,h.q.hL,h.q.hv.1,h.q.hr,h.bi,h.cz,h.pay.pos,h.pay.pole.1,ut,ay,ezr,y0,d0x0,d1x3,d2x0,d4x0]
    ·rcases h.neg hz with d2x0|⟨d2x0,d2x1⟩
     ·rcases step53 a (1) with d3x0|d3x0
      ·linarith only[h.q.hc,h.q.hL,h.q.hv.2,h.q.hr,h.bi,h.cz,re,ut,yn,ezr,t0,y0,d1x0,d1x3,d2x0,d3x0]
      ·rcases h.vCases with d4x0|⟨d4x0,d4x1,d4x2,d4x3,d4x4,d4x5⟩
       ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (0) with d5x0|d5x0
        ·linarith only[ay,d3x0,d5x0]
        ·rcases step53 k (4) with d6x0|d6x0
         ·rcases step53 r (0) with d7x0|d7x0
          ·rcases step53 k (3) with d8x0|d8x0
           ·linarith only[h.q.hc,h.q.hL,h.bi,h.cz,h.pay.pos,h.oddLimit,re,ut,hz.hw,y0,d1x0,d4x0,d5x0,d7x0,d8x0]
           ·rcases step53 w (0) with d9x0|d9x0
            ·linarith only[h.q.hc,h.q.hL,h.bi,h.cz,h.pay.pos,h.oddLimit,re,ut,y0,d1x0,d4x0,d5x0,d6x0,d7x0,d9x0]
            ·linarith only[h.q.hc,h.q.hL,h.q.hv.1,h.q.hv.2,h.bi,h.cz,re,ut,ar,y0,d1x0,d1x3,d5x0,d7x0,d8x0,d9x0]
          ·rcases splitGap53 h.q.hp (by decide) (0) with d8x0|d8x0
           ·linarith only[h.q.hv.1,ez,erz,t0,d6x0,d7x0,d8x0]
           ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.bi,h.cz,h.limit,h.pay.pos,ut,ay,t0,y0,d1x0,d1x3,d4x0,d6x0,d8x0]
         ·rcases step53 a (2) with d7x0|d7x0
          ·linarith only[h.q.hc,h.q.hL,h.bi,h.cz,h.pay.pos,h.oddLimit,ut,ez,y0,d1x0,d1x3,d2x0,d4x0,d5x0,d6x0,d7x0]
          ·rcases step53 b (0) with d8x0|d8x0
           ·rcases step53 i (0) with d9x0|d9x0
            ·linarith only[h.q.hc,h.q.hL,h.cz,h.limit,h.pay.pos,ut,ay,erz,y0,d0x0,d1x0,d1x3,d4x0,d6x0,d8x0,d9x0]
            ·linarith only[h.q.hc,h.q.hL,h.cz,h.limit,h.pay.pos,ut,ez,y0,d1x0,d1x3,d4x0,d5x0,d6x0,d7x0,d8x0,d9x0]
           ·linarith only[h.q.hc,h.q.hL,h.bi,h.cz,h.limit,h.pay.pos,ut,ez,y0,d1x0,d1x3,d4x0,d5x0,d6x0,d7x0,d8x0]
       ·obtain ⟨ve,vr,vw,_⟩:=hz.hv d4x0
        linarith only[d3x0,d4x1]
     ·rcases step53 b (0) with d3x0|d3x0
      ·rcases step53 i (0) with d4x0|d4x0
       ·linarith only[h.q.he.1,h.q.hr,h.q.ha,t0,d0x0,d2x0,d4x0]
       ·linarith only[h.q.hc,h.q.hL,h.q.hv.2,h.q.hr,h.cz,h.pay.pos,ut,ay,ez,y0,d0x0,d1x0,d1x3,d2x0,d3x0,d4x0]
      ·linarith only[h.q.hc,h.q.hL,h.q.hv.1,h.q.hr,h.bi,h.cz,h.pay.pos,h.pay.pole.1,ut,ay,ezr,y0,d0x0,d1x3,d2x0,d3x0]
   ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.q.hr,h.q.ha,h.bi,h.cz,h.pay.pos,av,ur,yn,erz,t0,y0,d0x1]
   ·rcases h.zeros60 with ⟨d1x0,d1x1⟩|⟨d1x0,d1x1⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩
    ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.bi,h.cz,h.pay.pos,av,yn,ezr,erz,az,t0,y0,d0x0,d1x1]
    ·linarith only[h.q.hc,h.q.hL,h.q.hv.1,h.q.hv.2,h.bi,h.cz,h.limit,re,ut,ay,ez,t0,y0,d0x0,d1x0,d1x1]
    ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (0) with d2x0|d2x0
     ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.q.hr,h.bi,h.cz,ut,ay,erz,t0,y0,d1x0,d1x2,d1x3,d2x0]
     ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.2,h.bi,h.cz,h.limit,h.pay.pos,ut,erz,hz.hw,t0,y0,d1x0,d1x3,d2x0]
    ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (0) with d2x0|d2x0
     ·linarith only[h.q.hc,h.q.hL,h.q.hv.2,h.q.hr,h.bi,h.cz,ut,ay,ez,ezr,t0,y0,d0x0,d1x0,d1x3,d2x0]
     ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.bi,h.cz,h.limit,h.pay.pos,h.pay.pole.1,h.oddLimit,ut,ezr,t0,y0,d0x0,d1x3,d2x0]
    ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.bi,h.cz,h.pay.pos,ut,ay,ez,erz,t0,y0,d1x0,d1x2,d1x3]
    ·rcases step53 k (3) with d2x0|d2x0
     ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (0) with d3x0|d3x0
      ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hr,h.bi,h.cz,ut,ay,ez,ezr,t0,y0,d1x0,d1x3,d2x0,d3x0]
      ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.bi,h.cz,h.pay.pos,h.oddLimit,ut,erz,t0,y0,d1x0,d2x0,d3x0]
     ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (0) with d3x0|d3x0
      ·rcases h.neg hz with d4x0|⟨d4x0,d4x1⟩
       ·rcases step53 b (0) with d5x0|d5x0
        ·rcases step53 i (0) with d6x0|d6x0
         ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.cz,ut,yn,ay,erz,t0,y0,d0x0,d1x0,d1x3,d2x0,d5x0,d6x0]
         ·rcases step53 w (0) with d7x0|d7x0
          ·rcases step53 k (4) with d8x0|d8x0
           ·linarith only[h.q.hc,h.q.hL,h.q.hr,h.cz,h.pay.pos,h.pay.pole.1,re,ut,yn,ezr,y0,d5x0,d6x0,d7x0,d8x0]
           ·linarith only[h.q.hc,h.q.hL,h.q.hv.2,h.q.hr,h.cz,ut,ay,ez,y0,d1x0,d1x3,d3x0,d4x0,d5x0,d6x0,d8x0]
          ·linarith only[h.q.hc,h.q.hL,h.q.hv.2,h.q.hr,h.cz,ut,ay,ez,y0,d1x0,d1x3,d2x0,d3x0,d5x0,d6x0,d7x0]
        ·rcases step53 w (0) with d6x0|d6x0
         ·rcases step53 k (4) with d7x0|d7x0
          ·linarith only[h.q.hc,h.q.hL,h.q.hr,h.bi,h.cz,h.pay.pos,h.pay.pole.1,re,ut,yn,ezr,y0,d5x0,d6x0,d7x0]
          ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hr,h.bi,h.cz,ut,ay,ez,ezr,y0,d1x0,d1x3,d3x0,d4x0,d7x0]
         ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hr,h.bi,h.cz,ut,ay,ez,ezr,y0,d1x0,d1x3,d2x0,d3x0,d6x0]
       ·linarith only[h.q.hc,h.q.hL,h.q.hv.1,h.q.hv.2,h.q.hr,h.q.ha,h.bi,h.cz,ut,yn,ez,t0,y0,d0x0,d1x0,d4x0]
      ·rcases step53 a (2) with d4x0|d4x0
       ·rcases h.vCases with d5x0|⟨d5x0,d5x1,d5x2,d5x3,d5x4,d5x5⟩
        ·rcases step53 w (0) with d6x0|d6x0
         ·linarith only[h.q.hc,h.q.hL,h.bi,h.cz,h.pay.pos,h.oddLimit,re,ut,ya,t0,y0,d0x0,d1x0,d3x0,d5x0,d6x0]
         ·linarith only[h.q.hc,h.q.hL,h.q.hv.2,h.q.hr,h.bi,h.cz,re,ut,y0,d1x0,d1x3,d2x0,d3x0,d4x0,d5x0,d6x0]
        ·obtain ⟨ve,vr,vw,_⟩:=hz.hv d5x0
         linarith only[ya,d3x0,d5x1]
       ·rcases step53 b (0) with d5x0|d5x0
        ·rcases step53 i (0) with d6x0|d6x0
         ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.cz,ut,ay,erz,t0,y0,d0x0,d1x0,d1x3,d2x0,d3x0,d5x0,d6x0]
         ·linarith only[h.q.hc,h.q.hL,h.q.hv.2,h.cz,h.limit,h.pay.pos,ut,ez,y0,d1x0,d1x3,d2x0,d3x0,d4x0,d5x0,d6x0]
        ·linarith only[h.q.hc,h.q.hL,h.q.hv.2,h.bi,h.cz,h.limit,h.pay.pos,ut,ez,y0,d1x0,d1x3,d2x0,d3x0,d4x0,d5x0]
    ·rcases step53 b (0) with d2x0|d2x0
     ·rcases step53 i (0) with d3x0|d3x0
      ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.cz,h.limit,ut,ay,ezr,erz,t0,y0,d0x0,d1x0,d1x3,d2x0,d3x0]
      ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (0) with d4x0|d4x0
       ·linarith only[h.q.hc,h.q.hL,h.q.hv.2,h.q.hr,h.cz,h.pay.pos,ut,ay,ez,t0,y0,d1x0,d1x3,d2x0,d3x0,d4x0]
       ·rcases step53 k (3) with d5x0|d5x0
        ·linarith only[h.q.hc,h.q.hL,h.q.hv.1,h.q.hr,h.cz,h.pay.pos,ut,ez,erz,y0,d1x0,d2x0,d3x0,d4x0,d5x0]
        ·rcases step53 w (0) with d6x0|d6x0
         ·linarith only[h.q.hc,h.q.hL,h.q.hv.2,h.q.hr,h.cz,h.pay.pos,ut,ya,ez,y0,d0x0,d1x0,d2x0,d3x0,d4x0,d6x0]
         ·linarith only[h.q.hc,h.q.hL,h.q.hv.2,h.cz,h.limit,h.pay.pos,ut,ez,y0,d1x0,d1x3,d2x0,d3x0,d4x0,d5x0,d6x0]
     ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (0) with d3x0|d3x0
      ·linarith only[h.q.hc,h.q.hL,h.q.hr,h.bi,h.cz,h.pay.pos,h.pay.pole.1,re,ut,ay,ezr,t0,y0,d1x3,d2x0,d3x0]
      ·rcases step53 k (3) with d4x0|d4x0
       ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.bi,h.cz,h.pay.pos,h.oddLimit,ut,erz,t0,y0,d1x0,d3x0,d4x0]
       ·rcases step53 w (0) with d5x0|d5x0
        ·linarith only[h.q.hc,h.q.hL,h.bi,h.cz,h.pay.pos,h.pay.pole.1,h.oddLimit,re,ut,ya,ezr,y0,d0x0,d2x0,d3x0,d5x0]
        ·linarith only[h.q.hc,h.q.hL,h.q.hv.2,h.bi,h.cz,h.limit,h.pay.pos,ut,ez,y0,d1x0,d1x3,d2x0,d3x0,d4x0,d5x0]
  ·have tf:4*(k-r+w)≤ -16:=by omega
   rcases h.vCases with d0x0|⟨d0x0,d0x1,d0x2,d0x3,d0x4,d0x5⟩
   ·rcases h.uCases with d1x0|⟨d1x0,d1x1,d1x2,d1x3,d1x4⟩
    ·rcases splitGap53 h.q.hp (by decide) (1) with d2x0|d2x0
     ·linarith only[h.q.hv.1,ez,kwz,tf,d2x0]
     ·linarith only[h.q.hc,h.q.hL,h.q.he.2,h.q.hi,h.q.hK,h.bi,h.cz,h.pay.pos,h.pay.pole.1,yn,kwz,y0,d0x0,d1x0,d2x0]
    ·linarith only[h.q.hc,h.q.hL,h.q.he.2,h.q.hi,h.bi,h.cz,h.pay.pos,um,uk,ay,kwz,tf,y0,d0x0,d1x1,d1x2]
   ·obtain ⟨ve,vr,vw,_⟩:=hz.hv d0x0
    linarith only[h.q.hc,h.q.hL,h.q.hi,h.bi,h.cz,h.pay.pos,h.pay.pole.1,yn,kz,kwz,tf,y0,d0x0,d0x5,ve]
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hb0 hg ie hw hf hp cost
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ef,gr,her,lf⟩:=h.outside hg hw hf
  obtain ⟨cost,more⟩:=cost
  rcases cost with ⟨z0x0,z0x1⟩|⟨z0x0,z0x1⟩
  ·rcases hf with d0x0|d0x0
   ·rcases more (by omega) with d1x0|d1x0
    ·linarith only[h.q.hL,h.q.he.2,h.q.hi,h.q.hv.1,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,ut,av,yn,cm,hg,z0x1,d0x0,d1x0]
    ·linarith only[h.q.hL,h.q.he.2,h.q.hi,h.b0,h.so,h.cz,h.pay.pos,ut,uv,av,yn,ay,cm,hg,z0x0,z0x1,d1x0]
   ·rcases more (by omega) with d1x0|d1x0
    ·linarith only[h.q.hL,h.q.he.2,h.q.hi,h.q.hv.1,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,un,av,yn,cm,hg,z0x0,z0x1,d1x0]
    ·linarith only[h.q.hL,h.q.he.2,h.q.hi,h.b0,h.so,h.cz,h.pay.pos,ut,uv,av,yn,ay,cm,hg,z0x0,z0x1,d1x0]
  ·linarith only[h.q.hL,h.q.he.2,h.q.hi,h.b0,h.so,h.cz,h.pay.pos,ut,uv,av,yn,ay,cm,gr,her,z0x0,z0x1]
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hg ie hk hs hv hL hX cost
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have rv:2*v≤r:=by have :=h.q.hv;have :=h.q.hr;by_cases t:v=1<;>[have :=hv t;skip]<;>omega
  obtain ⟨M,nu,lmu,xmu,nuq,rest,eqn⟩:=cost
  rcases h.step hg with g0x0|g0x0
  ·specialize eqn g0x0
   simp only[Mode53.spec,gSpec45,pSpec45] at eqn
   rcases eqn with ⟨wax0,wax1⟩|⟨wax0,wax1,wax2,wax3⟩|⟨wax0,wax1,wax2,wax3⟩|⟨wax0,wax1,wax2⟩
   ·rcases nu with d0x0|d0x0
    ·linarith only[h.q.hc,h.q.he.2,h.q.hi,h.q.hv.1,h.q.ha,h.bi,h.cz,h.pay.pos,ut,av,yn,hg,hk,hs,hL,wax0,wax1,d0x0]
    ·linarith only[h.q.hc,h.q.he.2,h.q.hi,h.bi,h.cz,h.pay.pos,ut,uv,av,yn,ay,hg,hk,hs,hL,wax0,wax1,d0x0]
   ·rcases nu with d0x0|d0x0
    ·linarith only[h.q.hc,h.q.he.2,h.q.hi,h.q.hv.1,h.q.ha,h.bi,h.cz,h.pay.pos,ut,av,yn,hg,hk,hs,wax0,wax1,wax3,d0x0]
    ·linarith only[h.q.hc,h.q.he.2,h.q.hi,h.bi,h.cz,h.pay.pos,ut,uv,av,yn,ay,hg,hk,hs,wax0,wax1,wax3,d0x0]
   ·rcases nu with d0x0|d0x0
    ·linarith only[h.q.hc,h.q.he.2,h.q.hi,h.q.hv.1,h.q.ha,h.bi,h.cz,h.pay.pos,ut,av,yn,hg,hk,hs,wax0,wax1,wax3,d0x0]
    ·rcases splitGap53 h.q.hp (by decide) (3) with d1x0|d1x0
     ·linarith only[h.q.hc,h.q.he.2,h.so,h.cz,h.pay.pos,ut,uv,av,ay,hg,ie,hk,hs,wax0,wax1,wax3,d0x0,d1x0]
     ·linarith only[h.q.hc,h.q.he.1,h.q.hi,h.bi,h.cz,h.pay.pos,ut,uv,av,ay,ie,hk,hs,g0x0,wax1,wax3,d1x0]
   ·linarith only[h.q.hc,h.q.hi,h.q.hs,h.bi,h.cz,h.pay.pos,ut,uk,ue,yn,hk,hs,rv,g0x0,wax0,wax2]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   rcases nu with d0x0|d0x0
   ·linarith only[h.q.he.2,h.q.hi,h.q.hv.1,h.q.ha,h.bi,h.cz,h.pay.pos,re,ut,av,yn,cm,hk,hs,lmu,g0x0,y,d0x0]
   ·rcases h.bucket hg with d1x0|⟨d1x0,d1x1⟩|⟨d1x0,d1x1⟩|⟨d1x0,d1x1⟩
    ·linarith only[g0x0,d1x0]
    ·linarith only[h.q.he.2,h.q.hi,h.bi,h.cz,h.pay.pos,ut,av,ue,yn,ay,hk,hs,rv,lmu,g0x0,y,d0x0,d1x1]
    ·rcases h.vCases with d2x0|⟨d2x0,d2x1,d2x2,d2x3,d2x4,d2x5⟩
     ·rcases nearDiv53 nuq with d3x0|⟨d3x0,d3x1⟩
      ·linarith only[h.q.he.2,h.q.hi,h.bi,h.cz,h.pay.pos,um,ut,av,ay,hk,hs,lmu,y,d0x0,d1x0,d1x1,d2x0,d3x0]
      ·linarith only[h.q.he.1,h.q.hi,h.q.hr,h.q.hs,h.bi,h.cz,h.pay.pos,ut,ue,yn,hk,y,d1x0,d1x1,d2x0,d3x0,d3x1]
     ·have vr:=hv d2x0
      rcases nearDiv53 nuq with d3x0|⟨d3x0,d3x1⟩
      ·linarith only[h.q.he.2,h.q.hi,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,yn,hk,lmu,y,d0x0,d1x0,d1x1,d2x0,d2x5,d3x0]
      ·linarith only[h.q.he.2,h.q.hi,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,yn,hk,y,d1x0,d1x1,d2x0,d2x5,vr,d3x0,d3x1]
    ·linarith only[h.q.he.2,h.q.hi,h.bi,h.cz,h.pay.pos,ut,av,ue,yn,ay,cm,hk,hs,rv,lmu,y,d0x0,d1x1]
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hb0 high cost
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have hg:=high.hi
  have ie:=high.src
  have hw:r+1≤w:=high.hw
  obtain ⟨lm,la,lb⟩:=h.peak high
  obtain ⟨rest,hb2,hb3,one,se⟩:=cost
  rcases h.bucket hg with g0x0|⟨g0x0,g0x1⟩|⟨g0x0,g0x1⟩|⟨g0x0,g0x1⟩
  ·specialize one g0x0
   simp only[Main,Mode53.spec,gSpec45,pSpec45] at one
   rcases one with ⟨wax0,wax1,wax2,wax3⟩|⟨wax0,wax1,wax2⟩|⟨wax0,wax1,wax2⟩|⟨wax0,wax1⟩|⟨wax0,wax1,wax2,wax3⟩|⟨wax0,wax1,wax2⟩|⟨wax0,wax1,wax2,_⟩|⟨wax0,wax1⟩
   ·linarith only[h.q.hv.1,h.q.hv.2,h.q.ha,h.b0,h.so,hg,hw,high.eq,wax0]
   ·linarith only[h.q.hv.1,h.q.hv.2,h.q.ha,h.b0,h.so,hg,hw,high.eq,wax0]
   ·linarith only[h.q.hc,h.q.he.2,h.q.hv.1,h.b0,h.so,h.cz,h.pay.pos,ut,av,yn,hg,la,hw,high.eq,wax0,wax1,wax2]
   ·rcases step53 r (14) with d0x0|d0x0
    ·linarith only[h.q.hc,h.q.hL,h.q.he.2,h.q.hv.1,h.b0,h.cz,h.pay.pos,h.pay.pole.1,un,av,yn,hg,la,high.eq,wax0,wax1,d0x0]
    ·rcases h.uCases with d1x0|⟨d1x0,d1x1,d1x2,d1x3,d1x4⟩
     ·rcases h.vCases with d2x0|⟨d2x0,d2x1,d2x2,d2x3,d2x4,d2x5⟩
      ·linarith only[h.q.hc,h.q.hL,h.q.he.2,h.q.hi,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,ay,high.eq,g0x0,wax0,wax1,d0x0,d1x0,d2x0]
      ·linarith only[h.q.hc,h.q.hL,h.q.he.2,h.q.hi,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,yn,hg,high.eq,wax0,wax1,d1x0,d2x0,d2x1]
     ·linarith only[h.q.hc,h.q.hL,h.q.he.2,h.q.hi,h.q.hv.1,h.b0,h.so,h.cz,h.pay.pos,um,ay,hg,high.eq,wax0,wax1,d1x1,d1x2]
   ·linarith only[h.q.hc,h.q.he.2,h.q.hi,h.q.hv.1,h.b0,h.cz,h.pay.pos,h.pay.pole.1,ut,av,yn,hg,la,high.eq,wax0,wax1,wax3]
   ·rcases step53 r (11) with d0x0|d0x0
    ·rcases step53 i (0) with d1x0|d1x0
     ·linarith only[h.q.hv.1,h.q.ha,h.b0,h.so,hg,high.eq,wax0,d0x0,d1x0]
     ·rcases step53 r (10) with d2x0|d2x0
      ·linarith only[h.q.hv.1,h.q.hv.2,h.q.ha,h.b0,h.so,hg,high.eq,wax0,d2x0]
      ·rcases h.uCases with d3x0|⟨d3x0,d3x1,d3x2,d3x3,d3x4⟩
       ·rcases step53 w (21) with d4x0|d4x0
        ·linarith only[h.q.hc,h.q.hL,h.q.he.2,h.q.hv.2,h.bi,h.cz,h.pay.pos,h.pay.pole.1,yn,g0x0,wax0,wax2,d1x0,d2x0,d3x0,d4x0]
        ·linarith only[h.q.hv.1,h.q.hv.2,h.b0,h.so,wax0,d0x0,d4x0]
       ·linarith only[h.q.hv.1,h.q.hv.2,hg,ie,lm,d0x0,d3x2]
    ·rcases h.vCases with d1x0|⟨d1x0,d1x1,d1x2,d1x3,d1x4,d1x5⟩
     ·rcases h.uCases with d2x0|⟨d2x0,d2x1,d2x2,d2x3,d2x4⟩
      ·rcases splitGap53 h.q.hp (by decide) (5) with d3x0|d3x0
       ·linarith only[h.q.he.2,d0x0,d3x0]
       ·rcases step53 w (21) with d4x0|d4x0
        ·linarith only[h.q.hc,h.q.hL,h.q.hi,h.bi,h.cz,h.pay.pos,h.pay.pole.1,yn,g0x0,wax0,wax2,d0x0,d1x0,d2x0,d3x0,d4x0]
        ·linarith only[h.q.hc,h.q.hL,h.q.hi,h.q.hv.1,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,ay,high.eq,g0x0,wax0,wax2,d2x0,d3x0,d4x0]
      ·linarith only[h.q.hc,h.q.hL,h.q.he.2,h.q.hi,h.q.hv.1,h.b0,h.so,h.cz,h.pay.pos,um,ay,hg,high.eq,wax0,wax2,d2x1,d2x2]
     ·rcases step53 r (12) with d2x0|d2x0
      ·linarith only[hg,high.eq,wax0,d1x1,d1x3,d2x0]
      ·linarith only[h.q.hc,h.q.hL,h.q.he.2,h.q.hi,h.bi,h.cz,h.pay.pos,h.pay.pole.1,yn,high.eq,g0x0,wax0,wax2,d1x0,d1x1,d1x5,d2x0]
   ·rcases h.vCases with d0x0|⟨d0x0,d0x1,d0x2,d0x3,d0x4,d0x5⟩
    ·rcases h.mains60 high with ⟨d1x0,d1x1⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3,d1x4⟩|⟨d1x0,d1x1,d1x2,d1x3,d1x4⟩
     ·linarith only[h.q.hc,h.q.he.1,h.q.hi,h.bi,h.cz,h.pay.pos,av,yn,ay,lm,high.eq,g0x0,wax0,wax1,wax2,d0x0,d1x1]
     ·rcases splitGap53 h.q.hp (by decide) (4) with d2x0|d2x0
      ·linarith only[h.q.he.2,h.q.hv.1,h.q.hv.2,h.q.ha,hg,lm,d2x0]
      ·rcases step53 a (0) with d3x0|d3x0
       ·linarith only[h.q.hc,h.q.hv.1,h.bi,h.cz,ut,yn,ie,high.eq,high.w2,g0x0,wax0,wax1,wax2,d1x0,d1x3,d2x0,d3x0]
       ·rcases step53 b (0) with d4x0|d4x0
        ·rcases step53 i (0) with d5x0|d5x0
         ·linarith only[h.q.hc,h.cz,ut,yn,lm,high.eq,g0x0,wax0,wax1,wax2,d0x0,d1x0,d1x1,d1x2,d1x3,d4x0,d5x0]
         ·linarith only[h.q.hc,h.cz,h.pay.pos,ut,yn,ie,high.eq,g0x0,wax0,wax1,wax2,d0x0,d1x0,d1x1,d2x0,d4x0,d5x0]
        ·linarith only[h.q.hc,h.bi,h.cz,h.pay.pos,ut,yn,ie,high.eq,g0x0,wax0,wax1,wax2,d0x0,d1x0,d1x1,d2x0,d4x0]
     ·rcases step53 b (0) with d2x0|d2x0
      ·rcases step53 i (0) with d3x0|d3x0
       ·rcases splitGap53 h.q.hp (by decide) (5) with d4x0|d4x0
        ·linarith only[h.q.hc,h.q.he.2,h.cz,ut,yn,lm,high.eq,g0x0,wax0,wax1,wax2,d0x0,d1x0,d1x3,d2x0,d3x0,d4x0]
        ·linarith only[h.q.hc,h.q.hi,h.cz,h.pay.pos,ut,ay,high.eq,high.w5,g0x0,wax0,wax1,wax2,d0x0,d1x0,d1x1,d2x0,d4x0]
       ·linarith only[h.q.he.2,d0x0,d1x1,d3x0]
      ·linarith only[h.q.he.2,h.bi,d0x0,d1x1,d2x0]
     ·linarith only[h.q.hc,h.q.hv.1,h.q.hv.2,h.bi,h.cz,ut,ay,ie,lm,high.eq,g0x0,wax0,wax1,wax2,d1x0,d1x1,d1x3]
     ·linarith only[h.q.hc,h.q.hv.1,h.q.hv.2,h.bi,h.cz,ut,ay,ie,lm,high.eq,g0x0,wax0,wax1,wax2,d1x0,d1x1,d1x3]
    ·linarith only[h.q.hc,h.q.he.2,h.q.hv.2,h.bi,h.cz,h.pay.pole.1,h.pay.floor,yn,high.eq,high.w2,g0x0,wax0,wax1,wax2,d0x0,d0x1,d0x5]
   ·rcases se g0x0 wax0 with ⟨eq7,y7⟩|ge8
    ·simp only at y7
     rcases h.vCases with d0x0|⟨d0x0,d0x1,d0x2,d0x3,d0x4,d0x5⟩
     ·rcases h.mains60 high with ⟨d1x0,d1x1⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3,d1x4⟩|⟨d1x0,d1x1,d1x2,d1x3,d1x4⟩
      ·linarith only[h.q.hc,h.q.hL,h.bi,h.cz,h.pay.pos,h.pay.floor,av,yn,ay,ie,lm,high.eq,g0x0,wax0,y7,d0x0,d1x1]
      ·linarith only[h.q.hc,h.q.hL,h.q.hv.1,h.q.hv.2,h.bi,h.cz,ut,yn,high.eq,high.w2,g0x0,wax0,y7,d1x0,d1x1,d1x2,d1x3]
      ·linarith only[h.q.hc,h.q.hL,h.q.he.2,h.bi,h.cz,h.pay.floor,ut,ay,high.eq,high.w5,g0x0,wax0,y7,d0x0,d1x0,d1x1,d1x3]
      ·linarith only[h.q.hc,h.q.hL,h.q.hv.1,h.q.hv.2,h.bi,h.cz,ut,ay,ie,lm,high.eq,g0x0,wax0,y7,d1x0,d1x1,d1x3]
      ·linarith only[h.q.hc,h.q.hL,h.q.hv.1,h.q.hv.2,h.bi,h.cz,ut,ay,ie,lm,high.eq,g0x0,wax0,y7,d1x0,d1x1,d1x3]
     ·linarith only[h.q.hc,h.q.hL,h.q.he.2,h.q.hv.2,h.bi,h.cz,h.pay.pole.1,h.pay.floor,yn,high.eq,high.w2,g0x0,wax0,y7,d0x0,d0x1,d0x5]
    ·linarith only[h.q.hc,h.q.hL,h.q.he.2,h.q.hv.1,h.bi,h.cz,h.pay.floor,ut,av,yn,ie,lm,high.eq,high.w2,g0x0,wax1,ge8]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   linarith only[h.q.hL,h.q.he.2,h.q.hi,h.b0,h.cz,h.pay.pos,un,ut,av,yn,lm,la,high.eq,high.w2,g0x0,g0x1,y]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   linarith only[h.q.hL,h.q.he.2,h.q.hi,h.b0,h.cz,h.pay.pos,un,ut,av,yn,lm,la,high.eq,high.w2,g0x0,g0x1,y]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   linarith only[h.q.hL,h.q.he.2,h.q.hi,h.b0,h.cz,h.pay.pos,un,ut,av,yn,lm,la,high.eq,high.w2,g0x0,g0x1,y]

theorem payF367:Rules53 .f 16 ⟨337723762,305746660,-288208737,100000200,133320828,-72425712,-49016583,0,30890910,50,0,36212881,-89702997,17624393,9554570,0,1716159⟩:=by
 constructor
 ·intro k r e w a H c b v i p T u z L xT yT h lev hb0 hz cost
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ez,ezr,erz,kz,kwz,az,ar⟩:=h.noG hz
  change ZeroP45 _ _ _ _ _ at cost
  have cc:4*(k-r+w)≤ -16 ∨ 0≤4*(k-r+w):=by omega
  rcases cost with ⟨t0,l0,x0,y0⟩|⟨t0,y0⟩|⟨t0,y0⟩
  ·linarith only[h.q.hc,h.q.hi,h.q.hr,h.b0,h.so,h.cz,un,ut,ue,ezr,kwz,l0,y0]
  ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hi,h.q.hr,h.bi,h.cz,ut,ur,erz,hz.hw,t0,y0]
  ·have tf:4*(k-r+w)≤ -16:=by omega
   linarith only[h.q.hc,h.q.hL,h.q.hi,h.bi,h.so,h.cz,ut,uk,ez,kz,kwz,tf,y0]
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hb0 hg ie hw hf hp cost
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ef,gr,her,lf⟩:=h.outside hg hw hf
  obtain ⟨cost,more⟩:=cost
  rcases cost with ⟨z0x0,z0x1⟩|⟨z0x0,z0x1⟩
  ·rcases more (by omega) with d0x0|d0x0
   ·linarith only[h.q.hL,h.q.he.2,h.q.hi,h.q.hv.1,h.b0,h.so,h.cz,ut,av,yn,ya,cm,hg,z0x0,z0x1,d0x0]
   ·linarith only[h.q.hL,h.q.he.2,h.q.hi,h.q.hv.2,h.b0,h.so,h.cz,ut,uv,cm,hg,z0x0,z0x1,d0x0]
  ·linarith only[h.q.hL,h.q.hi,h.q.hv.2,h.b0,h.so,h.cz,ut,uv,cm,ie,gr,her,z0x0,z0x1]
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hg ie hk hs hv hL hX cost
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have rv:2*v≤r:=by have :=h.q.hv;have :=h.q.hr;by_cases t:v=1<;>[have :=hv t;skip]<;>omega
  obtain ⟨M,nu,lmu,xmu,nuq,rest,eqn⟩:=cost
  rcases h.step hg with g0x0|g0x0
  ·specialize eqn g0x0
   simp only[Mode53.spec,gSpec45,pSpec45] at eqn
   rcases eqn with ⟨wax0,wax1⟩|⟨wax0,wax1,wax2,wax3⟩|⟨wax0,wax1,wax2,wax3⟩|⟨wax0,wax1,wax2⟩
   ·rcases nu with d0x0|d0x0
    ·linarith only[h.q.hc,h.q.he.2,h.q.hi,h.q.hv.1,h.q.ha,h.b0,h.so,h.cz,ut,av,hg,hs,hL,wax0,wax1,d0x0]
    ·linarith only[h.q.hc,h.q.he.2,h.q.hi,h.b0,h.so,h.cz,un,ut,uv,hg,hk,hL,wax0,wax1,d0x0]
   ·rcases nu with d0x0|d0x0
    ·linarith only[h.q.hc,h.q.he.2,h.q.hi,h.q.hv.1,h.q.ha,h.b0,h.so,h.cz,ut,av,hg,hs,wax0,wax1,wax3,d0x0]
    ·linarith only[h.q.hc,h.q.he.2,h.q.hi,h.b0,h.so,h.cz,un,ut,uv,hg,hk,wax0,wax1,wax3,d0x0]
   ·rcases nu with d0x0|d0x0
    ·linarith only[h.q.hc,h.q.he.2,h.q.hi,h.q.hv.1,h.q.ha,h.b0,h.so,h.cz,ut,av,hg,hs,wax0,wax1,wax3,d0x0]
    ·rcases splitGap53 h.q.hp (by decide) (3) with d1x0|d1x0
     ·linarith only[h.q.hc,h.q.he.2,h.b0,h.so,h.cz,ut,uv,hg,ie,hk,wax0,wax1,wax3,d0x0,d1x0]
     ·linarith only[h.q.hc,h.q.he.2,h.q.hi,h.b0,h.so,h.cz,ut,uv,ie,hk,g0x0,wax1,wax3,d1x0]
   ·linarith only[h.q.hc,h.q.hi,h.q.hr,h.b0,h.so,h.cz,un,ut,ue,hk,rv,g0x0,wax0,wax2]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   rcases nu with d0x0|d0x0
   ·linarith only[h.q.he.2,h.q.hi,h.q.hv.1,h.q.ha,h.b0,h.so,h.cz,un,ut,ue,cm,hs,lmu,g0x0,y,d0x0]
   ·rcases h.bucket hg with d1x0|⟨d1x0,d1x1⟩|⟨d1x0,d1x1⟩|⟨d1x0,d1x1⟩
    ·linarith only[g0x0,d1x0]
    ·linarith only[h.q.he.2,h.q.hi,h.b0,h.so,h.cz,un,ut,ue,hk,rv,lmu,g0x0,y,d0x0,d1x1]
    ·rcases h.vCases with d2x0|⟨d2x0,d2x1,d2x2,d2x3,d2x4,d2x5⟩
     ·rcases nearDiv53 nuq with d3x0|⟨d3x0,d3x1⟩
      ·linarith only[h.q.he.2,h.q.hi,h.b0,h.so,h.cz,um,ut,hk,lmu,y,d0x0,d1x0,d1x1,d2x0,d3x0]
      ·linarith only[h.q.hi,h.q.hr,h.q.hs,h.bi,h.cz,un,ut,ue,hk,y,d1x0,d1x1,d2x0,d3x0,d3x1]
     ·have vr:=hv d2x0
      rcases nearDiv53 nuq with d3x0|⟨d3x0,d3x1⟩
      ·linarith only[h.q.he.2,h.q.hi,h.b0,h.so,h.cz,h.pay.pole.1,hk,lmu,y,d0x0,d1x0,d1x1,d2x0,d2x5,d3x0]
      ·linarith only[h.q.he.2,h.q.hi,h.b0,h.so,h.cz,h.pay.pole.1,hk,y,d1x0,d1x1,d2x0,d2x5,vr,d3x0,d3x1]
    ·linarith only[h.q.he.2,h.q.hi,h.b0,h.so,h.cz,un,ut,ue,cm,hk,rv,lmu,y,d0x0,d1x1]
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hb0 high cost
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have hg:=high.hi
  have ie:=high.src
  have hw:r+1≤w:=high.hw
  obtain ⟨lm,la,lb⟩:=h.peak high
  obtain ⟨rest,hb2,hb3,one,se⟩:=cost
  rcases h.bucket hg with g0x0|⟨g0x0,g0x1⟩|⟨g0x0,g0x1⟩|⟨g0x0,g0x1⟩
  ·specialize one g0x0
   simp only[Main,Mode53.spec,gSpec45,pSpec45] at one
   rcases one with ⟨wax0,wax1,wax2,wax3⟩|⟨wax0,wax1,wax2⟩|⟨wax0,wax1,wax2⟩|⟨wax0,wax1⟩|⟨wax0,wax1,wax2,wax3⟩|⟨wax0,wax1,wax2⟩|⟨wax0,wax1,wax2,_⟩|⟨wax0,wax1⟩
   ·linarith only[h.q.hv.1,h.q.hv.2,h.q.ha,h.b0,h.so,hg,hw,high.eq,wax0]
   ·linarith only[h.q.hv.1,h.q.hv.2,h.q.ha,h.b0,h.so,hg,hw,high.eq,wax0]
   ·linarith only[h.q.hc,h.q.hv.1,h.b0,h.so,h.cz,un,ut,av,hg,la,hw,high.eq,wax0,wax1,wax2]
   ·rcases step53 r (14) with d0x0|d0x0
    ·linarith only[h.q.hc,h.q.hL,h.q.hv.1,h.b0,h.cz,un,ut,av,hg,ie,la,high.eq,wax0,wax1,d0x0]
    ·rcases h.uCases with d1x0|⟨d1x0,d1x1,d1x2,d1x3,d1x4⟩
     ·linarith only[h.q.hc,h.q.hL,h.q.he.2,h.q.hi,h.b0,h.so,h.cz,h.pay.pole.1,hg,la,high.eq,wax0,wax1,d0x0,d1x0]
     ·linarith only[h.q.hc,h.q.hL,h.q.he.2,h.q.hi,h.q.hv.1,h.b0,h.so,h.cz,um,hg,high.eq,wax0,wax1,d1x1,d1x2]
   ·linarith only[h.q.hc,h.q.he.1,h.q.hi,h.q.hv.1,h.b0,h.so,h.cz,ut,av,hg,la,high.eq,wax0,wax1,wax3]
   ·rcases splitGap53 h.q.hp (by decide) (5) with d0x0|d0x0
    ·rcases step53 i (0) with d1x0|d1x0
     ·linarith only[h.q.he.2,h.q.hv.1,h.q.ha,h.b0,hg,la,high.eq,wax0,d0x0,d1x0]
     ·rcases step53 r (10) with d2x0|d2x0
      ·linarith only[h.q.hv.1,h.q.hv.2,h.q.ha,h.b0,h.so,hg,high.eq,wax0,d2x0]
      ·rcases h.uCases with d3x0|⟨d3x0,d3x1,d3x2,d3x3,d3x4⟩
       ·rcases step53 k (9) with d4x0|d4x0
        ·linarith only[h.q.hv.1,h.q.hv.2,h.b0,h.so,wax0,d2x0,d4x0]
        ·linarith only[h.q.hc,h.q.hL,h.q.he.2,h.q.hv.2,h.bi,h.cz,h.pay.pole.1,g0x0,wax0,wax2,d1x0,d2x0,d3x0,d4x0]
       ·linarith only[h.q.he.2,h.q.hv.1,h.q.hv.2,h.b0,h.so,hg,high.eq,wax0,d0x0,d3x2]
    ·rcases h.vCases with d1x0|⟨d1x0,d1x1,d1x2,d1x3,d1x4,d1x5⟩
     ·rcases h.uCases with d2x0|⟨d2x0,d2x1,d2x2,d2x3,d2x4⟩
      ·rcases step53 k (10) with d3x0|d3x0
       ·linarith only[h.q.hc,h.q.hL,h.q.hv.1,h.b0,h.so,h.cz,h.pay.pole.1,ie,g0x0,wax0,wax2,d0x0,d2x0,d3x0]
       ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hi,h.bi,h.cz,h.pay.pole.1,g0x0,wax0,wax2,d0x0,d1x0,d2x0,d3x0]
      ·linarith only[h.q.hc,h.q.hL,h.q.he.2,h.q.hi,h.q.hv.1,h.b0,h.so,h.cz,um,hg,high.eq,wax0,wax2,d2x1,d2x2]
     ·linarith only[h.q.hc,h.q.hL,h.q.hi,h.bi,h.cz,h.pay.pole.1,ie,high.eq,g0x0,wax0,wax2,d0x0,d1x0,d1x1,d1x5]
   ·rcases h.vCases with d0x0|⟨d0x0,d0x1,d0x2,d0x3,d0x4,d0x5⟩
    ·rcases h.mains60 high with ⟨d1x0,d1x1⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3,d1x4⟩|⟨d1x0,d1x1,d1x2,d1x3,d1x4⟩
     ·linarith only[h.q.hc,h.q.he.2,h.q.hi,h.q.ha,h.bi,h.cz,av,lm,high.eq,g0x0,wax0,wax1,wax2,d0x0,d1x0]
     ·rcases step53 k (13) with d2x0|d2x0
      ·rcases step53 r (10) with d3x0|d3x0
       ·linarith only[h.q.hv.1,h.q.hv.2,h.q.ha,hg,lm,high.eq,d1x1,d3x0]
       ·linarith only[h.q.hc,h.bi,h.cz,ut,high.eq,g0x0,wax0,wax1,wax2,d0x0,d1x0,d1x1,d1x2,d2x0,d3x0]
      ·linarith only[h.q.hc,h.q.he.2,h.q.hi,h.q.ha,h.bi,h.cz,ut,high.eq,g0x0,wax0,wax1,wax2,d0x0,d1x0,d2x0]
     ·rcases step53 k (13) with d2x0|d2x0
      ·linarith only[h.q.he.2,lm,high.eq,g0x0,wax0,d0x0,d1x1,d2x0]
      ·linarith only[h.q.hc,h.q.he.2,h.q.hi,h.q.ha,h.bi,h.cz,ut,high.eq,g0x0,wax0,wax1,wax2,d0x0,d1x0,d2x0]
     ·linarith only[h.q.hc,h.q.he.1,h.bi,h.cz,ut,ie,lm,high.eq,g0x0,wax0,wax1,wax2,d0x0,d1x0,d1x1]
     ·linarith only[h.q.hc,h.q.he.1,h.bi,h.cz,ut,ie,lm,high.eq,g0x0,wax0,wax1,wax2,d0x0,d1x0,d1x1]
    ·linarith only[h.q.hc,h.q.he.2,h.q.hi,h.bi,h.cz,h.pay.pole.1,high.eq,high.w2,g0x0,wax0,wax1,wax2,d0x0,d0x1,d0x5]
   ·rcases se g0x0 wax0 with ⟨eq7,y7⟩|ge8
    ·simp only at y7
     linarith only[h.q.hc,h.q.hL,h.q.he.2,h.q.hi,h.bi,h.cz,un,ut,av,lm,high.eq,high.w2,g0x0,wax0,y7]
    ·linarith only[h.q.hc,h.q.hL,h.q.he.2,h.q.hi,h.bi,h.cz,un,ut,av,lm,high.eq,high.w2,g0x0,wax1,ge8]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   linarith only[h.q.hL,h.q.he.2,h.q.hi,h.b0,h.cz,un,ut,av,lm,la,high.eq,high.w2,g0x0,g0x1,y]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   linarith only[h.q.hL,h.q.he.2,h.q.hi,h.b0,h.cz,un,ut,av,lm,la,high.eq,high.w2,g0x0,g0x1,y]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   linarith only[h.q.hL,h.q.he.2,h.q.hi,h.b0,h.cz,un,ut,av,lm,la,high.eq,high.w2,g0x0,g0x1,y]
end ProximityPrize.SubmissionBinaryLower.B6430Wall1R.Point39
end EarlierProof

namespace ProximityPrize.SubmissionBinaryLower.AlphaTerminalLog6430
open B6430Wall1R B6430Wall1R.Point39 BetaKernel.Table
set_option maxHeartbeats 4400000
set_option maxRecDepth 7000
set_option linter.unusedVariables false

theorem passF367 {x:ℕ→ℚ} {z back ee db dt du ix sl joint cr xr sr:ℚ}
 (gate:StableGuard63 x z) (fit:Fits60 x z) (b:Base53 x z ee db dt du ix sl back) (bound:du≤db) (ri:wall1RowI x) (le:lossE x)
 (band:Band53 16 ((x 18-x 19)/2) (x 15-2*x 19) joint cr xr)
 (fee:Fee53 .f ((x 18-x 19)/2) (x 15-2*x 19) (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) sr)
 (prices:∀ d:Line53,Eligible53 .f 16 d → 0≤d.total 16 db (2*dt+du) back dt (x 14) ((x 18-x 19)/2) (x 10) (x 17+x 15-x 19) (x 15-2*x 19) (x 4+x 5) (x 5) (x 6) (x 8-z) joint cr xr sr)
  (cap:joint≤x 15-2*x 19):Price60 (x 1) (x 4) (x 5) (x 6) db dt du ix back:=by
 unfold wall1RowI qDegree uDegree yDegree at ri
 unfold lossE at le
 have mn:=band.mn
 norm_num at mn
 simp only[Fee53] at fee
 have add69:=prices ⟨649183233,649183153,-370624376,100000200,340266722,-208280097,-38638251,69319125,81948844,50,38187220,-34498177,-234979369,20,24599524,0,4552711⟩ ⟨by decide,by decide,by decide,by rw[ite_eq_right (by decide)];exact payFreshF69⟩
 norm_num[Line53.total,Line53.offset] at add69
 have row:=prices ⟨337723762,305746660,-288208737,100000200,133320828,-72425712,-49016583,0,30890910,50,0,36212881,-89702997,17624393,9554570,0,1716159⟩ ⟨by decide,by decide,by decide,by rw[ite_eq_right (by decide)];exact payF367⟩
 norm_num[Line53.total,Line53.offset] at row
 rcases le_total (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) 0 with sig|sig
 ·rw[max_eq_left sig] at fee
  constructor
  ·linarith only[sig,b.p14,b.p12,b.p17,b.p13,b.p16,b.p15,b.p9,b.p11,b.n0,b.n3,b.p8,b.dn,b.un,b.ht,b.r0,b.r3,b.r4,b.r6,gate.cross15,mn,fit.range,fit.volume,fee,row,band.cc,band.xx,cap]
  ·linarith only[sig,b.p14,b.p12,b.p17,b.p13,b.p16,b.p15,b.p9,b.p11,b.n3,b.p8,b.p10,b.cor,b.dn,b.tn,b.un,gate.short41b,fit.low,fit.volume,fee,row,band.cc,band.xx,cap]
  ·intro h0 h1 h2 h3
   linarith only[sig,b.p14,b.p12,b.p17,b.p13,b.p16,b.p15,b.p9,b.p11,b.n3,b.p8,b.p10,b.bn,b.dn,b.tn,b.un,gate.short41b,fit.low,fit.volume,fee,row,band.cc,band.xx,cap]
  ·intro j l g h0 h1 h2 h3 h4 h5 h6 h7
   refine ⟨?_,?_⟩
   ·left;linarith only[gate.short41b,gate.cross15,band.cap,band.cc,b.p9,b.p14,b.p15,b.p16,b.p17,b.dn,b.tn,b.un,b.sn,b.hb,b.hm,b.ixn,b.r0,b.r4,b.r6,fit.range,fit.volume,fee,mn,row,sig,h0,h4,h5,h6,h7,add69]
   ·linarith only[sig,b.p14,b.p12,b.p17,b.p13,b.p16,b.p15,b.p9,b.p11,b.n0,b.p8,b.p10,b.bn,b.dn,b.tn,b.un,b.r0,b.r6,mn,fit.low,fit.range,fit.volume,h0,fee,row,band.cc,band.xx,cap]
 ·rw[max_eq_right sig] at fee
  constructor
  ·linarith only[sig,b.p14,b.p12,b.p17,b.p13,b.p16,b.p15,b.p9,b.p11,b.n0,b.n3,b.p8,b.dn,b.un,b.ht,b.r0,b.r3,b.r4,b.r6,gate.cross15,mn,fit.range,fit.volume,fee,row,band.cc,band.xx,cap]
  ·linarith only[sig,b.p14,b.p12,b.p17,b.p13,b.p16,b.p15,b.p9,b.p11,b.n3,b.p8,b.p10,b.dn,b.tn,b.un,gate.short41b,mn,fit.low,fit.volume,fee,row,band.cc,band.xx,cap]
  ·intro h0 h1 h2 h3
   linarith only[sig,b.p14,b.p12,b.p17,b.p13,b.p16,b.p15,b.p9,b.p11,b.n3,b.p8,b.p10,b.bn,b.dn,b.tn,b.un,gate.short41b,mn,fit.low,fit.volume,fee,row,band.cc,band.xx,cap]
  ·intro j l g h0 h1 h2 h3 h4 h5 h6 h7
   refine ⟨?_,?_⟩
   ·left;linarith only[gate.short41b,gate.cross15,band.cap,band.cc,b.p9,b.p14,b.p15,b.p16,b.p17,b.dn,b.tn,b.un,b.sn,b.hb,b.hm,b.ixn,b.r0,b.r4,b.r6,fit.range,fit.volume,fee,mn,row,sig,h0,h4,h5,h6,h7,add69]
   ·linarith only[sig,b.p14,b.p12,b.p17,b.p13,b.p16,b.p15,b.p9,b.p11,b.n0,b.p8,b.p10,b.bn,b.dn,b.tn,b.un,b.r0,b.r6,mn,fit.low,fit.range,fit.volume,h0,fee,row,band.cc,band.xx,cap]
end ProximityPrize.SubmissionBinaryLower.AlphaTerminalLog6430
