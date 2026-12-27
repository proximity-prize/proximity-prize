import ProximityPrize.SubmissionBinaryLower.AffineZero68
import ProximityPrize.SubmissionBinaryLower.Extra53
import ProximityPrize.SubmissionBinaryLower.FarkasCore
set_option Elab.async false
set_option linter.all false
private abbrev _P:=@ProximityPrize.SubmissionBinaryLower.FQ.S.P
section ProofsLocalE64Small72
namespace ProximityPrize.SubmissionBinaryLower.B6430Wall1R.Point39
set_option autoImplicit false
set_option maxHeartbeats 49000000
set_option maxRecDepth 7200
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
theorem betterE64x72:EvenRules53 64 ⟨3513088182,2733838471,-3104216793,1027564562,1502657452,-2465063723,-1535236198,0,540250782,3544084980,57498643,92801385,200,0,0,0,0⟩:=by
 constructor
 ·intro k r e w a H c b v i p T u h lev hb0 hz cost
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ez,ezr,erz,kz,kwz,az,ar⟩:=h.noG hz
  rcases cost with q4|q4|q4
  ·linarith only[h.q.hc,h.q.hi,h.q.hv.1,h.bi,h.so,h.pay.pos,h.pay.pole.1,re,un,erz,q4]
  ·linarith only[h.q.hc,h.q.he.1,h.q.hv.1,h.bi,h.so,h.pay.pole.1,h.pay.floor,un,ez,erz,az,q4]
  ·linarith only[h.q.hc,h.q.he.2,h.q.hi,h.q.hv.1,h.b0,h.so,h.pay.pos,h.pay.pole.1,un,kwz,q4]
 ·intro k r e w a H G c b v i p T u h lev hb0 hg ie hw
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  linarith only[h.q.hc,h.q.he.1,h.q.hi,h.q.hr,h.bi,h.so,h.pay.pos,h.pay.pole.1,un,hg,ie,hw]
 ·intro k r e w a H G c b v i p T u h lev hb0 high
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have y8:=h.pay.pole.1;have o0:=h.pay.floor;have o1:=h.pay.pos;have o2:=h.q.he.1;have o3:=h.q.he.2;have o4:=h.q.hv.1;have o5:=h.q.hv.2;have o6:=h.q.hc;have o8:=h.q.hi;have t0:=h.q.ha;have t5:=h.bi;have t6:=h.b0;have t7:=h.so
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have hg:=high.hi
  have ie:=high.src
  have hw:r+1≤w:=high.hw
  obtain ⟨lm,la,lb⟩:=h.peak high.toHigh53
  rcases splitMultiple53 hb0 (by decide) (2) with q4|q4
  ·rcases splitGap53 h.q.hp (by decide) (25) with q0|q0
   ·rcases step53 k (37) with q1|q1
    ·linarith only[o4,o5,t6,t7,o1,y8,un,cm,hg,ie,la,high.eq,q1]
    ·linarith only[o4,t6,o1,y8,un,yn,ya,cm,hg,la,high.eq,q4,q0,q1]
   ·rcases h.highCash64 high.toHigh53 with ⟨q1,g0⟩|q1|⟨q1,g0,g9,y0⟩|⟨q1,g0,g9,y0⟩
    ·rcases splitGap53 h.modT (by decide) (0) with q9|q9
     ·linarith only[o2,o8,o4,t6,t7,o1,av,cm,hg,high.eq,q4,q1,q9]
     ·rcases step53 k (38) with q3|q3
      ·linarith only[o2,o4,t6,t7,o1,un,cm,hg,ie,q0,q9,q3]
      ·rcases h.vCases with q2|⟨q2,j9,g7,j8,y4,y7⟩
       ·linarith only[o2,o8,t5,t7,o1,un,cm,hg,q4,q9,q3,q2]
       ·linarith only[q1,y4]
    ·rcases h.bucket hg with q9|⟨q9,q5⟩|⟨q9,q5⟩|⟨q9,q5⟩
     ·rcases step53 k (38) with q3|q3
      ·linarith only[o6,o2,o4,t6,t7,o1,un,ut,hg,ie,q0,q3]
      ·linarith only[o6,o8,t5,o1,y8,un,ie,high.eq,q4,q0,q1,q9,q3]
     ·linarith only[o4,t6,t7,o1,y8,un,ie,la,hw,high.eq,q4,q9,q5]
     ·linarith only[o4,o5,t0,t6,t7,hw,high.eq,q4,q9]
     ·linarith only[o4,o5,t0,t6,t7,hw,high.eq,q4,q9]
    ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (0) with q9|q9
     ·linarith only[ay,g0,q9]
     ·rcases step53 r (52) with q3|q3
      ·linarith only[o4,t6,t7,hg,ie,high.eq,q4,q0,g0,q3]
      ·rcases splitGap53 h.q.hp (by decide) (26) with q2|q2
       ·linarith only[o4,t6,t5,t7,o1,y8,un,cm,hg,q4,q3,q2]
       ·linarith only[o2,o8,o4,t6,t7,o1,y8,un,cm,hg,q4,q2]
    ·linarith only[o3,o4,o5,t6,t7,y8,o0,un,cm,hg,high.eq,q4,g9]
  ·rcases h.bucket hg with q0|⟨q0,g1⟩|⟨q0,g1⟩|⟨q0,g1⟩
   ·rcases h.vCases with q1|⟨q1,g0,g9,y0,y3,y5⟩
    ·rcases h.mains60 high.toHigh53 with ⟨q9,q5⟩|⟨q9,q5,j6,j3⟩|⟨q9,q5,j6,j3⟩|⟨q9,q5,j6,j3,g8⟩|⟨q9,q5,j6,j3,g8⟩
     ·rcases h.cash67 with q3|⟨q3,j0⟩
      ·linarith only[q9,q3]
      ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (1) with q2|q2
       ·rcases step53 k (53) with q7|q7
        ·rcases step53 e (0) with q8|q8
         ·linarith only[o4,ie,lm,high.eq,q4,q0,q7,q8]
         ·rcases splitGap53 h.modT (by decide) (24) with q6|q6
          ·rcases splitGap53 h.q.hp (by decide) (21) with j1|j1
           ·linarith only[o6,o5,t5,un,lm,high.eq,q4,q0,q1,j0,q8,q6,j1]
           ·linarith only[ay,high.eq,q4,q0,q2,q7,q8,j1]
          ·rcases splitGap53 h.q.hp (by decide) (21) with j1|j1
           ·linarith only[o6,o5,t5,o0,un,lm,high.eq,q4,q0,q1,q8,q6,j1]
           ·linarith only[ay,high.eq,q4,q0,q2,q7,q8,j1]
        ·rcases splitGap53 h.modT (by decide) (22) with q8|q8
         ·linarith only[o6,o2,o8,t5,un,ay,lm,high.eq,q0,q1,j0,q2,q7,q8]
         ·linarith only[o6,o2,t5,o0,un,ay,ie,lm,high.eq,q0,q1,q2,q7,q8]
       ·rcases splitGap53 h.q.hp (by decide) (22) with q7|q7
        ·rcases splitGap53 h.modT (by decide) (22) with q8|q8
         ·rcases step53 r (44) with q6|q6
          ·linarith only[o4,o5,ya,hg,ie,lm,q2,q6]
          ·linarith only[o6,t5,un,ie,high.eq,high.w5,q4,q0,q1,j0,q7,q8,q6]
         ·rcases step53 r (44) with q6|q6
          ·linarith only[o4,o5,ya,hg,ie,lm,q2,q6]
          ·rcases splitGap53 h.modT (by decide) (24) with j1|j1
           ·linarith only[o6,t5,un,ie,high.eq,high.w5,q4,q0,q1,j0,q7,q6,j1]
           ·linarith only[o6,t5,o0,un,ie,high.eq,high.w5,q4,q0,q1,q7,q6,j1]
        ·rcases step53 p (47) with q8|q8
         ·rcases step53 a (6) with q6|q6
          ·linarith only[o6,o4,t5,o0,un,ie,high.eq,q4,q0,j0,q7,q8,q6]
          ·rcases step53 T (83) with j1|j1
           ·linarith only[o4,o0,un,ie,high.eq,high.w5,q4,q0,j0,q8,q6,j1]
           ·rcases step53 k (53) with j2|j2
            ·linarith only[o4,o5,ie,high.w5,q4,q0,q7,j2]
            ·linarith only[o6,t5,o0,un,ie,high.eq,high.w5,q0,q1,j0,q8,j1,j2]
         ·rcases step53 k (53) with q6|q6
          ·linarith only[o4,o5,ie,high.w5,q4,q0,q7,q6]
          ·rcases splitGap53 h.modT (by decide) (21) with j1|j1
           ·rcases step53 p (48) with j2|j2
            ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (4) with j4|j4
             ·linarith only[o2,o0,un,ay,high.eq,high.w5,q0,j0,q6,j1,j2,j4]
             ·rcases step53 T (83) with j7|j7
              ·linarith only[o2,o4,un,ie,high.eq,high.w5,q4,q0,j0,q6,j2,j7]
              ·linarith only[o6,o2,o8,t5,un,ya,high.eq,high.w5,q0,q1,q8,q6,j4,j7]
            ·rcases step53 r (47) with j4|j4
             ·linarith only[o6,o2,o8,t5,un,high.eq,high.w5,q0,q1,j0,q6,j1,j4]
             ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (4) with j7|j7
              ·linarith only[o6,o2,o8,t5,un,ay,high.eq,q4,q0,q1,j0,j1,j4,j7]
              ·rcases step53 T (83) with g2|g2
               ·linarith only[o6,o2,o8,t5,un,high.eq,high.w5,q4,q0,q1,j0,q6,g2]
               ·linarith only[o6,o2,o8,t5,un,high.w5,q0,q1,q6,j2,j4,g2]
           ·rcases step53 w (88) with j2|j2
            ·linarith only[o6,o2,o8,t5,o0,un,high.eq,q0,q1,q7,q6,j1,j2]
            ·linarith only[o6,o2,t5,o0,un,ie,high.eq,high.w5,q0,q1,q6,j1,j2]
     ·rcases h.high72 high.toHigh53 with ⟨q3,j0⟩|q3|⟨q3,j0,j5⟩|⟨q3,j0,j5⟩
      ·linarith only[q9,q3]
      ·rcases splitGap53 h.q.hp (by decide) (21) with q2|q2
       ·rcases step53 p (158) with q7|q7
        ·linarith only[o3,o4,o5,high.eq,q4,q0,q5,j3,q3,q7]
        ·linarith only[o6,t5,y8,un,hg,high.eq,q4,q1,q5,j6,q3,q2,q7]
       ·linarith only[o6,o2,o8,t5,y8,un,high.eq,q4,q0,q1,j3,q3,q2]
      ·rcases splitGap53 h.q.hp (by decide) (21) with q2|q2
       ·rcases step53 r (42) with q7|q7
        ·linarith only[o4,o5,t0,hg,lm,high.eq,q5,q7]
        ·linarith only[o6,t5,y8,un,high.eq,q4,q0,q1,q5,j6,j5,q2,q7]
       ·linarith only[o6,o2,o8,t5,y8,un,high.eq,q4,q0,q1,q5,j5,q2]
      ·rcases splitGap53 h.q.hp (by decide) (21) with q2|q2
       ·rcases step53 b (0) with q7|q7
        ·rcases step53 i (0) with q8|q8
         ·linarith only[o6,o4,t0,y8,un,hg,high.eq,q4,j6,j5,q2,q7,q8]
         ·linarith only[o6,o3,y8,un,high.eq,high.w2,q4,q0,q1,q5,j5,q7,q8]
        ·rcases splitGap53 h.q.hp (by decide) (20) with q8|q8
         ·linarith only[o3,o4,o5,t0,hg,lm,q8]
         ·linarith only[o6,o3,t5,y8,un,high.eq,q4,q0,q1,q5,j5,q7,q8]
       ·linarith only[o6,o8,t5,y8,un,high.eq,q4,q0,q1,q5,j6,j5,q2]
     ·rcases h.highCash64 high.toHigh53 with ⟨q3,j0⟩|q3|⟨q3,j0,j5,f0⟩|⟨q3,j0,j5,f0⟩
      ·linarith only[q9,q3]
      ·rcases step53 b (0) with q2|q2
       ·rcases step53 k (53) with q7|q7
        ·linarith only[o3,lm,high.eq,q4,q0,q1,q5,q7]
        ·linarith only[o6,o8,y8,un,lm,high.eq,q0,q1,q5,j3,q3,q2,q7]
       ·linarith only[o3,t5,q1,q5,q2]
      ·linarith only[o6,o8,t5,y8,un,high.eq,q4,q0,q1,q5,j0,j5,f0]
      ·rcases h.better72 high.toHigh53 with q2|q2|q2|q2|q2|q2
       ·linarith only[q9,q2]
       ·linarith only[o3,q1,q5,q2]
       ·linarith only[j0,q2]
       ·linarith only[o8,q1,q5,q2]
       ·linarith only[o6,o3,o8,t5,y8,un,high.eq,q4,q0,q1,j0,f0,q2]
       ·rcases step53 r (44) with q7|q7
        ·rcases step53 a (2) with q8|q8
         ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (0) with q6|q6
          ·linarith only[ay,j0,q6]
          ·rcases splitGap53 h.q.hp (by decide) (21) with j1|j1
           ·linarith only[o3,hg,lm,q1,q5,j0,j1]
           ·linarith only[o8,q1,q5,q7,j1]
         ·linarith only[o3,hg,lm,q1,q5,q7,q8]
        ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (1) with q8|q8
         ·linarith only[o6,o3,o8,t5,y8,un,ay,high.eq,q4,q0,q1,f0,q7,q8]
         ·rcases step53 e (0) with q6|q6
          ·linarith only[o8,q1,q5,q6]
          ·linarith only[o6,t5,y8,un,high.eq,high.w5,q4,q0,q1,q5,q2,q7,q6]
     ·linarith only[o6,o2,o4,t5,y8,un,ie,lm,high.eq,high.w5,q4,q0,j3]
     ·linarith only[o6,o2,o4,t5,y8,un,ie,lm,high.eq,high.w5,q4,q0,j3]
    ·rcases h.mains60 high.toHigh53 with ⟨q9,q5⟩|⟨q9,q5,j6,j3⟩|⟨q9,q5,j6,j3⟩|⟨q9,q5,j6,j3,g8⟩|⟨q9,q5,j6,j3,g8⟩
     ·linarith only[y3,q9]
     ·linarith only[o6,o8,t5,y8,un,ie,high.eq,high.w2,q4,q0,q1,g0,j3]
     ·linarith only[o3,o8,high.w2,q1,g0,j6]
     ·linarith only[ie,high.w2,q1,g0,q5]
     ·linarith only[ie,high.w2,q1,g0,q5]
   ·linarith only[o2,o8,o4,t5,t7,o1,y8,un,lm,high.eq,high.w2,q0,g1]
   ·linarith only[o2,o8,o4,t5,t7,o1,y8,un,lm,high.eq,high.w2,q0,g1]
   ·linarith only[o8,o4,t5,t7,o1,y8,un,cm,ie,lm,high.eq,high.w2,g1]
end ProximityPrize.SubmissionBinaryLower.B6430Wall1R.Point39
end ProofsLocalE64Small72
section ProofsLocalE64At64x65
namespace ProximityPrize.SubmissionBinaryLower
namespace _F618_0
open ProximityPrize.SubmissionBinaryLower.FQ.S
def e3:=s (a (m 5 (a (a (s (m 8 v3) (m 4 v7)) v12) v6)) (m 15 v6)) (m 42 v0)
def e4:=a (a (a (a (a (a (a (m 1947423700 (s v0 v1)) (m 1649501500 v1)) (m (-1548511500) v2)) (m 554389700 v3)) (m 725473000 (s v4 v5))) (m 1669505200 v6)) (m (-770690900) (s v7 v5))) (m 261579000 v8)
def e5:=s (a (a (s (m 2 v4) v7) z1) v6) v12
def e6:=s (a (m 3 v6) v2) (m 2 v0)
def e7:=s v4 v6
def e8:=s v12 v13
def e9:=m 64 (a (k 2) z1)
def ea:=s v10 (m 2 v5)
def eb:=m 5 (a (a (s (m 8 v3) (m 4 v7)) v12) v6)
def ec:=s v3 v4
def ed:=s (a (a (s (m 2 v2) v4) z1) v3) v6
def ee:=m 2 (a (k 21) z1)
def ef:=m 2 (a (k 22) z1)
def cp:=T (a (a e4 (m 23285600 v9)) (m 172056500 v10)) z0
def d:=L z0 v8
def q:=L z0 v6
def f:=L z0 v0
def dD:=L (n v0) v3
def dH:=L (s (s (m 2 v7) v4) (m 6 v0)) (m 4 v3)
def g:=L v1 v0
def B:=L (a (s (m 4 v2) (m 3 v0)) v1) (s (m 2 v3) v7)
def D:=L z0 v9
def h:=L z0 v10
def b:=L z0 v5
def cv:=L (a v6 (m 2 v2)) (a (s v4 v7) v0)
def c:=T (a (a (a (a e4 (m 5000 v6)) (m 23285600 v9)) (m 172056500 v10)) (m 5000 v11)) z0
def cD:=L z0 v4
def M:=L (k 64) v11
def x:=L (a v0 v2) v6
def d6:=L v7 (a v4 v0)
def w:=L z0 v1
def b6:=L (a v0 v1) z1
def dz:=L (k 64) v4
def bU:=L (a v0 v1) v3
def bl:=G (m 2 (s (m 3 v2) (m 2 v4))) (a (m 3 (s v5 v0)) v3)
def dA:=L v2 (k 42)
def dB:=L v5 z1
def y:=L z0 v2
def bB:=L (a v0 v2) z1
def bV:=L (a (s (m 4 v2) (m 3 v0)) v1) (s (m 2 v3) v6)
def bW:=L (k 64) v7
def bX:=E v6 (s (a (m 2 v7) v8) v4)
def dC:=L (s v4 v5) (m 2 (k 21))
def bY:=L (m 2 (a ec v6)) (m 64 (k 2))
def U:=L (a (a (s (s (s (m 8 v3) (m 4 v7)) (k 34)) (m 31 v0)) v12) v6) v9
def b1:=G (m 2 (s (m 3 v4) (m 2 v11))) (a (m 3 (s v12 v0)) v6)
def e:=E v7 (s (a (m 2 v11) v12) v4)
def bC:=L e7 (m 2 (k 21))
def bZ:=L (a (k 42) z1) v4
def o:=L v2 z0
def j:=L e9 (m 2 (a ec v7))
def b7:=L (a (s eb (m 18 v10)) (m 10 v5)) v9
def i:=E v11 (k 64)
def b2:=L v3 z1
def bh:=L (s v2 v3) (m 2 (k 21))
def dE:=E v4 (m 2 (k 64))
def dF:=E v4 (m 3 (k 64))
def dG:=L (m 4 (k 64)) v4
def bm:=L z0 (s (a (s (m 2 v4) v7) v6) v12)
def ca:=L e6 e5
def bD:=L (s (s (s e3 (k 31)) (m 15 v12)) (m 20 e5)) (m 2 v9)
def bE:=L v6 z1
def cb:=L z0 v12
def cc:=L (s v11 (k 64)) v8
def b3:=L (k 2) e6
def dI:=L (s (s (s e3 (k 31)) (m 15 v12)) (m 20 e6)) (m 2 v9)
def bn:=L (k 64) v5
def dJ:=G (m 2 (s (m 3 v2) (m 2 v5))) (a (m 3 (s v6 v0)) v3)
def b8:=E v4 (s (a (m 2 v5) v6) v2)
def dK:=L ed z0
def cd:=L v4 (s (a (m 2 v2) v0) (m 4 v1))
def ce:=E v1 z1
def cf:=E v6 z1
def b9:=L (m 2 (a ec v7)) (m 64 (k 2))
def bF:=L e7 (m 2 (k 25))
def dL:=L (a v2 (m 3 v5)) v12
def dM:=L (k 2) v10
def dN:=L ea (m 4 z0)
def bG:=L (m 2 (a (k 25) z1)) e7
def dO:=L (m 4 (a z0 z1)) ea
def dP:=L (m 2 v5) v10
def dQ:=L v3 (k 38)
def cg:=L v12 z1
def dR:=L (a (k 38) z1) v3
def ch:=L v0 (a z1 (s v0 v1))
def ci:=L (k 2) v0
def dS:=L (s v0 v1) (m 2 z0)
def dT:=L (a v0 v2) v5
def dU:=L (m 2 (a (k 25) z1)) (s v4 v5)
def dV:=L (k 2) v8
def dW:=L v4 (k 52)
def dX:=L (a (k 52) z1) v4
def dY:=L e7 (m 2 (k 26))
def dZ:=L (m 2 (a (k 26) z1)) e7
def cj:=L e5 e6
def bH:=L v7 (a z1 (s v7 v8))
def ck:=L (a v0 v1) v4
def e0:=G (m 2 (s (m 3 v3) (m 2 v6))) (a (m 3 (s v7 v0)) v4)
def bo:=E v5 (s (a (m 2 v6) v7) v3)
def bI:=L ee ec
def ba:=E v6 (k 64)
def bd:=L e9 (m 2 (a (s v2 v3) v5))
def cl:=L (s v7 v8) (m 2 z1)
def bJ:=L v2 (k 53)
def bp:=L v12 (a z1 e8)
def cm:=L e8 (m 2 z1)
def bb:=L (a (k 53) z1) v3
def e1:=L ea (m 4 (k 5))
def e2:=L (m 4 (a (k 5) z1)) ea
def bK:=L e8 v12
def N:=L (m 5 v7) (a (a (s (a (m 4 v11) (m 4 v4)) (m 2 v6)) (m 5 v0)) (k 2))
def cn:=L (m 2 (a z1 z1)) e8
def co:=L e7 (m 2 (k 22))
def bL:=L ef e7
def bM:=L v9 (k 47)
def cq:=L v12 (k 6)
def bt:=L (m 5 v5) (a (a (s (a (m 4 v6) (m 4 v3)) (m 2 v4)) (m 5 v0)) (k 2))
def bN:=L ef ec
def cr:=L v7 (k 88)
def cs:=L v10 (k 20)
def ct:=L (a (k 88) z1) v7
def cu:=L (a (k 20) z1) v10
def bj:=L v0 z0
def bf:=L ee e7
def bO:=L (s (s (s e3 (k 21)) (m 15 v12)) (m 20 e5)) (m 2 v9)
def cw:=L v9 (k 189)
def cx:=L (k 2) v12
def cy:=L (a (k 189) z1) v9
def b0:=L (s (s (s e3 (k 21)) (m 15 v12)) (m 20 e6)) (m 2 v9)
def cz:=E v2 z1
def cA:=E v12 z1
def bP:=L ee (s v2 v3)
def bu:=E v5 (k 64)
def bg:=L (k 2) (s (a (m 3 v3) v1) (m 2 v0))
def bQ:=L ed (s (a (m 3 v3) v1) (m 2 v0))
def z:=L v1 z0
def bk:=L (k 2) (s (a (m 3 v4) v1) (m 2 v0))
def bv:=L v2 (k 54)
def bw:=L v4 z1
def cB:=L (s v7 v8) (m 2 (k 2))
def bR:=L (s v6 v7) v6
def bx:=L (m 5 v4) (a (a (s (a (m 4 v5) (m 4 v2)) (m 2 v3)) (m 5 v0)) (k 2))
def cC:=L (m 2 (a (k 2) z1)) (s v6 v7)
def cE:=L (s v2 v3) (m 2 (k 22))
def cF:=L v2 (k 46)
def cG:=L ef (s v2 v3)
def cH:=E v2 (s (a (m 2 v3) v4) v1)
def cI:=E v3 (k 64)
def cJ:=L e9 (m 2 (a (s v0 v1) v2))
def cK:=L v0 (k 54)
def cL:=L v4 (k 7)
def cM:=L (a (k 46) z1) v1
def cN:=L (a (k 7) z1) v0
def cO:=L (s v0 v1) (m 2 (k 3))
def bS:=L (k 2) (s (a (m 3 v2) v1) (m 2 v0))
def cP:=L v3 (k 54)
def bz:=L (a z0 z1) v6
def cQ:=L (k 2) (s (a (m 3 v3) v2) (m 2 v0))
def cR:=L (a z0 z1) v1
def cS:=L e7 (m 2 (k 24))
def cT:=L (a (k 54) z1) v3
def cU:=L e8 (m 2 (k 6))
def cV:=L (m 2 (a (k 24) z1)) e7
def cW:=L (m 2 (a (k 6) z1)) (s v6 v7)
def cX:=L v2 (k 50)
def cY:=L v12 (k 14)
def cZ:=L (a (k 50) z1) v4
def d0:=L (a (k 14) z1) v7
def d1:=E v5 (s (a (m 2 v7) v8) v3)
def d2:=L (m 5 v5) (a (a (s (a (m 4 v7) (m 4 v3)) (m 2 v4)) (m 5 v0)) (k 2))
def d3:=E v7 (k 64)
def d4:=L (s (s (s (s (a (m 5 (a (a (s (m 8 v2) (m 4 v5)) v8) v4)) (m 15 v4)) (m 42 v0)) (k 21)) (m 15 v8)) (m 20 (s (a (m 3 v4) v1) (m 2 v0)))) (m 2 v6)
def d5:=L ec (m 2 (k 25))
def d7:=L (a (k 54) z1) v2
def d8:=L v6 (k 74)
def d9:=L (a (k 14) z1) v12
def da:=L (a (k 74) z1) v9
def db:=L v2 z1
def dc:=L (a z0 z1) v0
def dd:=L e8 (m 2 (k 8))
def de:=L (m 2 (a (k 8) z1)) e8
def df:=L v7 (k 93)
def dg:=L v6 (k 18)
def dh:=L (a (k 93) z1) v4
def di:=L (a (a (s (s (s (m 8 v1) (m 4 v4)) (k 34)) (m 31 v0)) v7) v3) v5
def dj:=E v4 (s (a (m 2 v6) v7) v2)
def dk:=L (m 5 v4) (a (a (s (a (m 4 v6) (m 4 v2)) (m 2 v3)) (m 5 v0)) (k 2))
def dl:=L e9 (m 2 (a (s v1 v2) v4))
def dm:=L (a (k 18) z1) v7
def dn:=L v5 (k 52)
def dp:=L (a z0 z1) v3
def bT:=L (a (k 18) z1) v12
def dq:=L (a (k 52) z1) v9
def dr:=L v3 (k 55)
def ds:=L (a (k 55) z1) v3
def dt:=L (s (s (a eb (m 35 v6)) (k 25)) (m 21 v0)) v9
def bA:=L v7 (s (a (m 2 v4) v0) (m 4 v2))
def du:=E v11 (m 2 (k 64))
def dv:=E v8 v11
def dw:=E v11 (m 3 (k 64))
def dx:=L (m 2 v11) (m 3 v8)
def dy:=L (m 4 (k 64)) v8
def l:Int:=261579000
def r:Int:=172056500
def t:Int:=45217900
def A:Int:=297922200
def I:Int:=23285600
def J:Int:=516169500
def V:Int:=11642800
def W:Int:=135653700
def b4:Int:=69856800
def b5:Int:=784737000
def bc:Int:=510050850
def be:Int:=1548511500
def bi:Int:=893766600
def bq:Int:=493496050
def br:Int:=6420229800
def bs:Int:=831584550
@[reducible] def c0:List FQ.C:=[p [bj,ci] [1,1]]
@[reducible] def c1:List FQ.C:=[p [ch,ci,dS] [1,1,1],p [ch,cN,cO] [1,1,1]]
@[reducible] def c2:List FQ.C:=[p [f,bS,z,o] [2,1,1,3],p [db,bS,z,dc] [3,1,1,2]]
@[reducible] def c3:List FQ.C:=[p [f,bg,z,cF,cG] [2,1,1,3,3],p [b2,g,cQ,o,cR] [3,2,1,1,2]]
@[reducible] def c4:List FQ.C:=[p [cH,cI,cJ,cK,cL,cM] [2,4,1,2,2,4]]
@[reducible] def c5:List FQ.C:=[p [w,b6,b,dz,bU,bl,dA] [3,2,3,4,1,1,6],p [b2,w,b6,b,bl,bh,dE] [5,3,3,3,1,6,-4],p [b2,w,b6,b,bl,bh,dF] [5,3,3,3,1,6,-4],p [b2,w,b6,b,bl,bh,dG] [5,3,3,3,1,6,4]]
@[reducible] def c6:List FQ.C:=[p [w,b6,bn,bU,dJ,b8,bh,dK] [6,4,2,2,2,3,3,3],p [b2,b6,bn,b8,cd,bh,ce,cf] [3,1,2,-1,1,3,-5,-1],p [w,b6,ck,bt,ba,bd,bN,bJ] [10,4,6,2,8,5,2,10],p [f,b8,bP,bu,bg,bQ,z,bE] [8,3,9,6,1,3,4,6],p [bw,bt,bI,ba,bd,bk,z,bJ] [9,2,2,8,5,5,5,10],p [b2,b8,bx,bu,bg,z,dg,dh] [11,8,2,24,5,5,8,18],p [f,b8,cd,bP,bu,bQ,ce,cf] [5,2,1,6,4,3,-1,5]]
@[reducible] def c7:List FQ.C:=[p [b2,bR,bn,b8,bx,bg,z,cC,cE] [29,10,12,-10,2,5,5,10,18],p [b2,bR,bn,b8,bx,bg,z,cW,cX] [11,10,12,-10,2,5,5,10,18],p [bw,bo,bt,ba,bd,bk,z,d0,bv] [22,-2,4,12,9,10,10,2,18],p [di,dj,dk,ba,dl,dm,dn,dp,bj] [9,8,20,96,36,1,9,49,379]]
@[reducible] def c8:List FQ.C:=[p [dB,y,bB,d,w,bV,bW,bX,dC,bY] [5,7,3,3,1,1,6,-3,5,1],p [y,w,bV,bW,dT,bX,bY,dU,dV,dW] [7,1,1,6,3,-3,1,3,3,8],p [w,bH,ck,e0,bo,bI,ba,bd,cl,bJ] [3,1,3,1,4,2,4,2,1,4],p [f,bH,bo,bI,ba,bd,bk,z,bv,cl] [8,6,6,12,12,3,4,4,6,6],p [f,bH,bo,ba,bd,bk,z,bv,cB,bN] [8,6,6,12,3,4,4,6,6,12],p [bw,d1,d2,d3,z,d4,d5,d7,bj,d8] [62,-10,6,4,20,1,34,40,32,2]]
@[reducible] def c9:List FQ.C:=[p [cp,d,q,f,dD,dH,g,B,D,h,b,cv] [1,l,2381093850,355754450,436185200,13884350,266588650,31333550,I,r,t,711588650]]
@[reducible] def c10:List FQ.C:=[p [c,d,q,f,cD,g,B,D,h,b,M,x,d6] [1,l,1229778100,1041347850,231976950,20727350,277194850,I,r,t,5000,439732100,bq],p [c,d,q,f,y,w,B,D,b,M,b9,bG,dO] [3,b5,6197957500,1867029300,654787900,431314000,1325080600,b4,1167992700,15000,bq,1189426900,J],p [c,d,q,y,w,B,D,b,dP,M,x,bG,dQ] [1,l,2030334200,1898901100,472768700,770690900,I,389330900,r,5000,364649000,725473000,986992100],p [c,d,f,y,w,B,D,h,b,M,b9,dX,dY] [3,b5,1867029300,654787900,431314000,1325080600,b4,J,W,15000,bq,6197957500,5008530600],p [c,d,q,f,y,w,B,D,h,b,M,b9,dZ] [3,b5,6197957500,1867029300,654787900,431314000,1325080600,b4,J,W,15000,bq,1189426900]]
@[reducible] def c11:List FQ.C:=[p [c,d,bB,g,U,b,b1,e,bC,bZ,o,j,b7,i] [27,7062633000,21001607850,8043899400,370626450,3801730800,18016242800,55709778600,64754068400,60211084700,20808202650,14128461750,258084750,39354451000],p [c,d,g,h,b,e,bC,bZ,o,j,bm,ca,bD,i] [1,l,A,r,t,953610300,2573083750,3132192150,968259550,bc,256930350,580251950,V,1907215600],p [c,bE,cb,g,h,b,cc,b1,e,bC,o,j,b3,dI] [1,1578723500,699208300,A,r,t,l,946428300,2023648600,1909346500,2387902000,bc,606534500,V],p [c,d,y,cb,w,B,D,h,b,M,x,e,b9,bF] [1,l,1948207350,1008123350,479812450,777734650,I,r,t,2016251700,385780250,-1008123350,500539800,1283729950],p [c,d,q,f,y,w,B,D,dL,M,e,b9,dM,dN] [1,l,1669510200,384457720,773328520,223066460,520988660,I,237885380,475775760,-237885380,243793810,551493520,379437020],p [c,d,q,f,g,D,h,b,x,e,i,b9,cg,dR] [1,l,120998700,3198013000,A,I,r,t,be,22608950,45212900,374040975,22608950,1302471650],p [c,d,bE,y,bB,w,B,h,U,b,M,e,b9,cj] [1,l,918914000,3091861700,355652100,1099721800,1397644000,r,I,t,2565143600,-1282569300,1027306750,1305854900],p [c,d,y,g,U,b,x,e,i,j,b7,bL,bM,cq] [9,2354211000,164498422875,2681299800,6234856125,1267243600,178435026375,91905693900,183811342800,29154743150,86028250,156744437200,6111313975,85240696525],p [c,d,y,g,U,b,x,e,N,i,j,b7,bM,bb] [324,84751596000,278427781750,96526792800,26499515750,45620769600,780145507750,41984600750,98619801100,478446785900,58720675825,3097017000,22051998350,398057717150],p [c,d,q,f,g,U,b,x,e,i,b7,bL,bb,cr] [9,2354211000,8725612100,24952310350,2681299800,123542150,1267243600,13936603500,553683400,1107321800,86028250,7082940400,9418974500,8597268300],p [c,d,q,f,g,b,x,e,N,i,j,b7,bb,cs] [1,l,793574500,1807643500,A,278073900,be,116428000,278073900,1345146600,135197300,I,1215419100,247084300],p [c,d,q,f,g,U,b,x,e,N,i,bb,ct,cu] [1,l,518663600,1540211150,A,I,t,be,I,187189650,795324800,740674500,95400550,r],p [c,d,q,f,g,h,b,e,bf,i,j,bD,o,cg] [1,l,4740165500,1160503900,A,r,t,1790792600,3070655300,3581580200,bc,V,be,1674364600],p [c,d,g,h,b,x,e,bf,i,j,bm,o,bO,cw] [31,8108949000,9235588200,5333751500,1401754900,17615123300,61461171800,10952509900,122922188600,41330978350,45092202800,30388733200,1636896900,2551940200],p [c,d,q,f,g,h,b,e,i,j,bm,o,cx,cy] [3,b5,2403587300,4948504500,bi,J,W,1370298500,2740582000,bs,2604943300,4645534500,1234644800,b4],p [c,d,f,g,h,b,e,bf,i,j,bm,o,cj,b0] [1,l,2088128100,A,r,t,953610300,559108400,1907215600,bc,1300994400,2012323600,230956100,V],p [c,d,f,g,h,b,x,e,bf,i,j,bD,cz,cA] [1,l,5900669400,A,r,t,4740165500,1790792600,3070655300,3581580200,bc,V,-3191654000,1674364600],p [c,d,f,g,h,b,e,bf,i,j,b3,o,ca,bO] [1,l,2088128100,A,r,t,953610300,559108400,1907215600,bc,1300994400,2012323600,837182300,V],p [c,d,h,b,e,N,i,j,b3,o,b0,cP,bz,z] [1,l,r,t,-116428000,510929900,1810858600,717337300,315255700,2096623200,V,414572900,1279890900,A],p [c,d,f,g,h,b,e,N,i,b3,o,b0,cS,cT] [1,l,1416143160,A,r,t,-116428000,223994980,663118920,454951080,2236318580,V,286934920,1020101700],p [c,d,f,g,h,b,e,i,j,o,b0,bF,cY,cZ] [1,l,1626215900,A,r,t,2023648600,4047292200,bc,1781367500,V,1203798200,2140076600,4973021500],p [c,d,h,b,M,e,N,j,o,bF,d9,z,bj,da] [7,1831053000,1204395500,316525300,7095627600,-12096703300,4274453500,1940363950,10839580500,20235478400,12096703300,2085455400,7740301600,162999200],p [c,d,g,h,b,e,N,i,j,o,bT,dq,bz,dr] [1,l,A,r,t,-142341200,329900300,1034913800,368234700,be,142341200,I,2329310800,182079700],p [c,d,f,g,h,U,b,e,N,i,o,bT,bz,ds] [9,2354211000,402299600,2681299800,1548508500,209570400,406961100,-172031800,1589306300,6013116600,13936603500,381602200,18413774800,6666070500],p [c,d,q,f,g,h,b,x,b1,e,N,i,j,dt] [1,l,2013710200,103226800,A,r,t,be,405139700,1331847100,278073900,2155426000,742906850,I],p [c,q,f,y,g,B,D,h,b,b1,e,bA,du,dv] [3,5270049700,1804847250,1464527100,62182050,bs,b4,J,W,261519100,784557300,695930850,-261713800,-784737000],p [c,q,f,y,g,B,D,h,b,b1,e,bA,dw,dx] [3,5270049700,1804847250,1464527100,62182050,bs,b4,J,W,261519100,784557300,695930850,-134800,l],p [c,q,f,y,g,B,D,h,b,cc,b1,e,bA,dy] [3,5270049700,1804847250,1464527100,62182050,bs,b4,J,W,523023200,261519100,784557300,695930850,261713800]]
@[reducible] def c12:List FQ.C:=[p [c,d,q,f,g,U,bp,x,b1,e,i,b7,cm,bb,e1] [13,3400527000,6616962550,26336886600,3872988600,108047350,1375290950,20130649500,3962604850,14344480100,12838475800,194665450,1375290950,15858062900,1267243600],p [c,d,q,f,g,U,b,bp,x,b1,e,i,cm,bb,e2] [3,b5,1227506050,5044518750,bi,b4,1167992700,137683650,4645534500,794653150,2591499900,2004372200,137683650,2222023500,J],p [c,d,y,g,U,b,bK,x,e,N,i,j,b7,cn,co] [54,14125266000,3068987275,16087798800,741252900,7603461600,44685392575,86688608275,-41363292175,30556569875,39499425150,28256923500,J,44685392575,67900182675],p [c,d,g,h,b,bK,M,e,N,b3,o,b0,co,cn,bb] [29,7585791000,8639743800,4989638500,1311319100,21242147400,6260128200,-24618559400,10744283900,3280579200,54940236700,337641200,46556978000,21242147400,29582949300],p [c,d,f,g,h,b,bp,e,i,j,b3,o,b0,cU,cV] [3,b5,14824690700,bi,J,W,br,6070945800,12141876600,1530152550,4973021500,10317124000,34928400,br,11307669900],p [c,d,f,g,h,b,bp,e,i,j,b3,o,b0,dd,bG] [3,b5,14824690700,bi,J,W,br,6070945800,12141876600,1530152550,4973021500,10317124000,34928400,br,11307669900],p [c,d,f,g,h,b,bK,M,e,j,b3,o,b0,de,df] [3,b5,7286244100,bi,J,W,4887440100,10473463200,-5236724100,1530152550,1203798200,6547900700,34928400,4887440100,11307669900]]
end _F618_0
private theorem _k0:FQ.allOk 1 _F618_0.c0=true:=by decide +kernel
private theorem _k1:FQ.allOk 2 _F618_0.c1=true:=by decide +kernel
private theorem _k2:FQ.allOk 3 _F618_0.c2=true:=by decide +kernel
private theorem _k3:FQ.allOk 4 _F618_0.c3=true:=by decide +kernel
private theorem _k4:FQ.allOk 5 _F618_0.c4=true:=by decide +kernel
private theorem _k5:FQ.allOk 6 _F618_0.c5=true:=by decide +kernel
private theorem _k6:FQ.allOk 7 _F618_0.c6=true:=by decide +kernel
private theorem _k7:FQ.allOk 8 _F618_0.c7=true:=by decide +kernel
private theorem _k8:FQ.allOk 9 _F618_0.c8=true:=by decide +kernel
private theorem _k9:FQ.allOk 11 _F618_0.c9=true:=by decide +kernel
private theorem _k10:FQ.allOk 12 _F618_0.c10=true:=by decide +kernel
private theorem _k11:FQ.allOk 13 _F618_0.c11=true:=by decide +kernel
private theorem _k12:FQ.allOk 14 _F618_0.c12=true:=by decide +kernel
end ProximityPrize.SubmissionBinaryLower
namespace ProximityPrize.SubmissionBinaryLower.B6430Wall1R.Point39
set_option autoImplicit false
set_option maxHeartbeats 49000000
set_option maxRecDepth 7200
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
theorem cLocalE64At64x65_0:EvenRules53 64 ⟨1947423700,1649501500,-1548511500,554389700,725473000,1669505200,-770690900,0,261579000,5000,23285600,172056500,5000,0,0,0,0⟩:=by
 constructor
 ·intro k r e w a H c b v i p T u h lev hb0 hz cost
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ez,ezr,erz,kz,kwz,az,ar⟩:=h.noG hz
  exact FQ.g11 _k9 0 h.q.hc h.q.he.1 h.q.hi h.q.hK h.q.hs h.bi h.so h.pay.pos h.pay.pole.1 un erz
 ·intro k r e w a H G c b v i p T u h lev hb0 hg ie hw
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  exact FQ.g12 _k10 0 h.q.hc h.q.he.1 h.q.hi h.q.hr h.bi h.so h.pay.pos h.pay.pole.1 un hg ie hw
 ·intro k r e w a H G c b v i p T u h lev hb0 high
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have y8:=h.pay.pole.1;have o0:=h.pay.floor;have o1:=h.pay.pos;have o2:=h.q.he.1;have o3:=h.q.he.2;have o4:=h.q.hv.1;have o5:=h.q.hv.2;have o6:=h.q.hc;have o8:=h.q.hi;have t0:=h.q.ha;have t5:=h.bi;have t6:=h.b0;have t7:=h.so
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have hg:=high.hi
  have ie:=high.src
  have hw:r+1≤w:=high.hw
  obtain ⟨lm,la,lb⟩:=h.peak high.toHigh53
  rcases splitGap53 h.q.hp (by decide) (21) with q4|q4
  ·rcases step53 r (42) with q0|q0
   ·exact _P fun z=>FQ.f6 _k5 0 o4 o5 t0 hg ie lm q0
   ·rcases h.vCases with q1|⟨q1,g0,g9,y0,y3,y5⟩
    ·rcases splitMultiple53 hb0 (by decide) (2) with q9|q9
     ·exact _P fun z=>FQ.f9 _k8 0 o3 o4 o5 t0 t6 t7 hg high.eq q4 q9
     ·rcases h.mains60 high.toHigh53 with ⟨q3,j0⟩|⟨q3,j0,j5,f0⟩|⟨q3,j0,j5,f0⟩|⟨q3,j0,j5,f0,y1⟩|⟨q3,j0,j5,f0,y1⟩
      ·rcases h.bucket hg with q2|⟨q2,j9⟩|⟨q2,j9⟩|⟨q2,j9⟩
       ·exact FQ.g13 _k11 0 o6 o5 t5 o0 un lm high.eq q4 q0 q1 q9 j0 q2
       ·exact _P fun z=>FQ.f6 _k5 1 o3 o4 o5 t0 lm q4 q2
       ·exact _P fun z=>FQ.f6 _k5 2 o3 o4 o5 t0 lm q4 q2
       ·exact _P fun z=>FQ.f6 _k5 3 o3 o4 o5 t0 lm q4 q2
      ·rcases h.bucket hg with q2|⟨q2,j9⟩|⟨q2,j9⟩|⟨q2,j9⟩
       ·exact FQ.g13 _k11 1 o6 t5 y8 un high.eq q4 q0 q1 q9 j0 j5 f0 q2
       ·exact _P fun z=>FQ.f6 _k5 1 o3 o4 o5 t0 lm q4 q2
       ·exact _P fun z=>FQ.f6 _k5 2 o3 o4 o5 t0 lm q4 q2
       ·exact _P fun z=>FQ.f6 _k5 3 o3 o4 o5 t0 lm q4 q2
      ·exact FQ.g13 _k11 2 o3 t0 t5 y8 un cm lm high.eq q4 q1 q9 j0 f0
      ·exact _P fun z=>FQ.f7 _k6 0 o4 o5 hg ie lm high.eq q4 j0
      ·exact _P fun z=>FQ.f7 _k6 0 o4 o5 hg ie lm high.eq q4 j0
    ·exact _P fun z=>FQ.f7 _k6 1 o3 o5 hg high.eq high.w2 q4 q1 g0
  ·rcases h.bucket hg with q0|⟨q0,g1⟩|⟨q0,g1⟩|⟨q0,g1⟩
   ·rcases splitMultiple53 hb0 (by decide) (2) with q1|q1
    ·rcases splitGap53 h.q.hp (by decide) (25) with q9|q9
     ·exact FQ.g13 _k11 3 o6 o4 t0 t6 t7 o1 y8 un hg ie high.eq q1 q9
     ·rcases h.highCash64 high.toHigh53 with ⟨q3,j0⟩|q3|⟨q3,j0,j5,f0⟩|⟨q3,j0,j5,f0⟩
      ·rcases splitGap53 h.modT (by decide) (0) with q2|q2
       ·exact FQ.g13 _k11 4 o6 o2 o8 o4 t6 t7 o1 av hg high.eq q1 q3 q2
       ·exact FQ.g12 _k10 1 o6 o2 o8 o4 t6 t7 o1 un hg q1 q9 q2
      ·rcases step53 k (38) with q2|q2
       ·exact FQ.g12 _k10 2 o6 o2 o4 t6 t7 o1 un ut hg ie q9 q2
       ·exact FQ.g13 _k11 5 o6 o2 o8 t5 o1 y8 un ie high.eq q0 q1 q3 q2
      ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (0) with q2|q2
       ·exact _P fun z=>FQ.f2 _k1 0 ay j0 q2
       ·rcases step53 r (52) with q7|q7
        ·exact _P fun z=>FQ.f9 _k8 1 o4 t6 t7 hg ie high.eq q1 q9 j0 q7
        ·rcases splitGap53 h.q.hp (by decide) (26) with q8|q8
         ·exact FQ.g12 _k10 3 o6 o8 o4 t6 t7 o1 y8 un hg q1 q7 q8
         ·exact FQ.g12 _k10 4 o6 o2 o8 o4 t6 t7 o1 y8 un hg q1 q8
      ·exact FQ.g13 _k11 6 o6 o3 o4 o5 t6 t7 y8 o0 un hg high.eq q1 j5
    ·rcases h.mains60 high.toHigh53 with ⟨q9,q5⟩|⟨q9,q5,j6,j3⟩|⟨q9,q5,j6,j3⟩|⟨q9,q5,j6,j3,g8⟩|⟨q9,q5,j6,j3,g8⟩
     ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (1) with q3|q3
      ·rcases step53 k (53) with q2|q2
       ·exact _P fun z=>FQ.f9 _k8 2 o4 ay ie lm high.eq q4 q0 q1 q3 q2
       ·rcases splitGap53 h.modT (by decide) (5) with q7|q7
        ·exact FQ.g14 _k12 0 o6 o2 o8 t5 o0 ay ie lm high.eq q0 q5 q3 q2 q7
        ·exact FQ.g14 _k12 1 o6 o2 o8 t5 o0 un ay ie lm high.eq q0 q3 q2 q7
      ·rcases splitGap53 h.q.hp (by decide) (22) with q2|q2
       ·exact FQ.g14 _k12 2 o6 o4 t5 o0 un ya ie high.eq high.w5 q0 q1 q5 q3 q2
       ·rcases step53 p (47) with q7|q7
        ·rcases step53 a (6) with q8|q8
         ·exact FQ.g13 _k11 7 o6 o4 t5 o0 un ie high.eq q0 q1 q5 q2 q7 q8
         ·rcases step53 k (53) with q6|q6
          ·exact _P fun z=>FQ.f7 _k6 2 o4 o5 ie high.w5 q0 q1 q2 q6
          ·exact FQ.g13 _k11 8 o6 o4 t5 o0 un ie high.eq high.w5 q0 q1 q5 q7 q6
        ·rcases step53 k (53) with q8|q8
         ·exact _P fun z=>FQ.f7 _k6 2 o4 o5 ie high.w5 q0 q1 q2 q8
         ·rcases step53 w (88) with q6|q6
          ·exact FQ.g13 _k11 9 o6 o2 o8 t5 o0 un ie high.eq q0 q5 q2 q8 q6
          ·rcases step53 T (20) with j1|j1
           ·exact FQ.g13 _k11 10 o6 o2 o8 t5 un ie high.eq high.w5 q0 q1 q5 q8 j1
           ·exact FQ.g13 _k11 11 o6 o2 o8 t5 o0 un ie high.eq high.w5 q0 q8 q6 j1
     ·rcases h.vCases with q3|⟨q3,j0,j5,f0,y1,y6⟩
      ·rcases h.highCash64 high.toHigh53 with ⟨q2,j9⟩|q2|⟨q2,j9,g7,j8⟩|⟨q2,j9,g7,j8⟩
       ·exact _P fun z=>FQ.f1 _k0 0 q9 q2
       ·exact FQ.g13 _k11 12 o6 o2 o8 t5 y8 un high.eq q4 q0 q1 j3 q3 q2
       ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (0) with q7|q7
        ·exact _P fun z=>FQ.f2 _k1 0 ay j9 q7
        ·rcases step53 p (189) with q8|q8
         ·exact FQ.g13 _k11 13 o6 t5 y8 un ie high.eq q4 q0 q1 q5 q3 j8 q8
         ·exact FQ.g13 _k11 14 o6 o2 o8 t5 y8 un high.eq q0 q1 q5 q3 j9 q8
       ·exact FQ.g13 _k11 15 o6 o8 t5 y8 un high.eq q4 q0 q1 q5 q3 g7 j8
      ·exact FQ.g13 _k11 16 o6 o8 t5 y8 un ie high.eq q4 q0 q1 j3 q3 j0
     ·rcases h.vCases with q3|⟨q3,j0,j5,f0,y1,y6⟩
      ·rcases h.highCash64 high.toHigh53 with ⟨q2,j9⟩|q2|⟨q2,j9,g7,j8⟩|⟨q2,j9,g7,j8⟩
       ·exact _P fun z=>FQ.f1 _k0 0 q9 q2
       ·exact _P fun z=>FQ.f7 _k6 3 o8 high.eq q4 q0 q5 j6 q3 q2
       ·exact FQ.g13 _k11 17 o6 o8 t5 y8 un high.eq q4 q0 q1 q5 q3 g7 j8
       ·rcases step53 a (18) with q7|q7
        ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (8) with q8|q8
         ·rcases splitGap53 h.q.hp (by decide) (25) with q6|q6
          ·rcases step53 a (14) with j1|j1
           ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (6) with j2|j2
            ·rcases splitGap53 h.q.hp (by decide) (24) with j4|j4
             ·rcases step53 k (54) with j7|j7
              ·rcases step53 a (7) with g2|g2
               ·rcases step53 r (46) with g6|g6
                ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (2) with g5|g5
                 ·rcases splitGap53 h.q.hp (by decide) (22) with g4|g4
                  ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (1) with g3|g3
                   ·exact _P fun z=>FQ.f9 _k8 3 o8 ay high.eq q4 q0 q1 q5 q3 j7 g3
                   ·rcases step53 k (53) with y2|y2
                    ·exact _P fun z=>FQ.f7 _k6 4 o3 high.w5 q4 q0 q1 q5 q3 y2
                    ·exact FQ.g14 _k12 3 o6 t5 y8 un ya hg high.eq high.w5 q5 q3 j8 g4 g3 y2
                  ·exact _P fun z=>FQ.f9 _k8 4 o8 ay high.eq q0 q1 q5 q3 j7 g5 g4
                 ·rcases step53 p (141) with g4|g4
                  ·rcases splitGap53 h.q.hp (by decide) (22) with g3|g3
                   ·exact _P fun z=>FQ.f8 _k7 0 o3 ya hg high.eq high.w5 q5 q3 g5 g3
                   ·exact _P fun z=>FQ.f4 _k3 0 o8 q5 q3 g6 g3
                  ·rcases splitGap53 h.q.hp (by decide) (22) with g3|g3
                   ·exact _P fun z=>FQ.f8 _k7 0 o3 ya hg high.eq high.w5 q5 q3 g5 g3
                   ·exact _P fun z=>FQ.f4 _k3 0 o8 q5 q3 g6 g3
                ·exact _P fun z=>FQ.f5 _k4 0 high.eq q0 q1 j7 g2 g6
               ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (3) with g6|g6
                ·exact _P fun z=>FQ.f2 _k1 1 ay g2 g6
                ·rcases step53 e (0) with g5|g5
                 ·exact _P fun z=>FQ.f3 _k2 0 o8 q5 q3 g5
                 ·rcases step53 b (0) with g4|g4
                  ·exact FQ.g13 _k11 18 o6 y8 un high.eq high.w5 q0 q1 q5 q3 j8 j7 g5 g4
                  ·exact _P fun z=>FQ.f4 _k3 1 o3 t5 q5 q3 g4
              ·exact FQ.g13 _k11 19 o6 o8 t5 y8 un high.eq high.w5 q0 q5 q3 j8 j4 j7
             ·exact FQ.g14 _k12 4 o6 o8 t5 y8 un ay high.eq q0 q1 q5 q3 j8 j2 j4
            ·rcases step53 r (50) with j4|j4
             ·exact _P fun z=>FQ.f8 _k7 1 o3 ya hg high.eq high.w5 q5 q3 j2 j4
             ·exact FQ.g13 _k11 20 o6 o8 t5 y8 un high.eq q0 q1 q3 j8 q6 j1 j4
           ·rcases step53 k (54) with j2|j2
            ·exact _P fun z=>FQ.f8 _k7 2 o3 high.eq high.w5 q0 q1 q5 q3 j1 j2
            ·rcases step53 b (0) with j4|j4
             ·rcases step53 i (0) with j7|j7
              ·rcases step53 p (74) with g2|g2
               ·exact _P fun z=>FQ.f9 _k8 5 o3 high.eq high.w5 q0 q3 j8 q6 j2 j7 g2
               ·exact FQ.g13 _k11 21 o6 y8 un hg high.eq high.w5 q1 q3 q6 j1 j4 j7 g2
              ·exact _P fun z=>FQ.f3 _k2 1 o3 q5 q3 j7
             ·exact _P fun z=>FQ.f4 _k3 1 o3 t5 q5 q3 j4
          ·exact FQ.g14 _k12 5 o6 o8 t5 y8 un ay high.eq q0 q1 q5 q3 j8 q8 q6
         ·rcases step53 w (93) with q6|q6
          ·exact FQ.g14 _k12 6 o6 o8 t5 y8 un ya hg high.eq q1 q5 q3 j8 q8 q6
          ·exact _P fun z=>FQ.f7 _k6 5 o3 high.eq high.w5 q0 q5 q3 q7 q6
        ·rcases step53 p (52) with q8|q8
         ·rcases step53 e (0) with q6|q6
          ·exact _P fun z=>FQ.f3 _k2 0 o8 q5 q3 q6
          ·rcases step53 b (0) with j1|j1
           ·rcases step53 i (0) with j2|j2
            ·exact _P fun z=>FQ.f8 _k7 3 o0 high.eq high.w5 q0 q1 q7 q8 q6 j2
            ·exact _P fun z=>FQ.f3 _k2 1 o3 q5 q3 j2
           ·exact _P fun z=>FQ.f4 _k3 1 o3 t5 q5 q3 j1
         ·rcases step53 e (0) with q6|q6
          ·exact _P fun z=>FQ.f3 _k2 0 o8 q5 q3 q6
          ·rcases step53 k (55) with j1|j1
           ·exact FQ.g13 _k11 22 o6 t5 y8 un high.eq high.w5 q0 q1 q3 q7 q8 q6 j1
           ·exact FQ.g13 _k11 23 o6 o8 t5 y8 o0 un high.eq high.w5 q0 q3 q7 q6 j1
      ·exact _P fun z=>FQ.f7 _k6 6 o8 high.eq high.w2 q4 q0 j6 q3 j0
     ·exact FQ.g13 _k11 24 o6 o2 o8 t5 y8 un ie lm high.eq high.w5 q0 q1 j3
     ·exact FQ.g13 _k11 24 o6 o2 o8 t5 y8 un ie lm high.eq high.w5 q0 q1 j3
   ·exact FQ.g13 _k11 25 o2 o8 o4 t5 t7 o1 y8 un lm high.eq high.w2 q0 g1
   ·exact FQ.g13 _k11 26 o2 o8 o4 t5 t7 o1 y8 un lm high.eq high.w2 q0 g1
   ·exact FQ.g13 _k11 27 o2 o8 o4 t5 t7 o1 y8 un cm lm high.eq high.w2 g1
end ProximityPrize.SubmissionBinaryLower.B6430Wall1R.Point39
end ProofsLocalE64At64x65
