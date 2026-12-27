import ProximityPrize.SubmissionBinaryLower.WidePrice73
import ProximityPrize.SubmissionBinaryLower.AlignPay73
import ProximityPrize.SubmissionBinaryLower.BandChoice73
import ProximityPrize.SubmissionBinaryLower.AffineZero68
import ProximityPrize.SubmissionBinaryLower.Extra53
set_option Elab.async false
set_option linter.all false
section
namespace ProximityPrize.SubmissionBinaryLower
section
set_option maxHeartbeats 40000000
set_option maxRecDepth 8000
end
end ProximityPrize.SubmissionBinaryLower
namespace ProximityPrize.SubmissionBinaryLower.B6430Wall1R.Point39
set_option autoImplicit false
set_option maxHeartbeats 49000000
set_option maxRecDepth 7200
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
theorem G128Boost73psiex301a0n0Y4:JRulesB72 .e .psi 128 ⟨2043881110420335100783702201856,2043881110420335100783702201856,-3088720442715767921047566219776,467846895809766833321618557072,1496026356308900995096964677488,-1963873252118667828418583234560,-338880354599664975442304950896,0,78788799615716657570523714178,3088720442715767921047566219776,46340578803798744807465459712,-562423595298550046314491492608,-838109084775745742113622345134,0,81323512507669239404503888610,0,12383588996758333314973587958⟩ 47569321659641243915655473850 28986700954099080291727913993:=by
 constructor
 ·intro k r e w a H c b v i p T u z L xT yT yW yJ h lev hb0 hz cost mix jetCost jzero hdz _
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have w3:=h.pay.pos;have w4:=h.q.he.1;have w6:=h.q.he.2;have w7:=h.q.hv.1;have w8:=h.q.hv.2;have w9:=h.q.hc;have m0:=h.q.hL;have m1:=h.q.hi;have m2:=h.q.hr;have m6:=h.limit
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ez,ezr,erz,kz,kwz,az,ar⟩:=h.noG hz
  have bzero : 0 ≤ max (T-2) 0 := le_max_right _ _
  have bone : T-2 ≤ max (T-2) 0 := le_max_left _ _
  change Zero45 _ _ _ _ _ at cost
  rcases cost with ⟨q2,j6,g5,y1⟩|⟨q2,j6⟩|⟨q2,j6⟩|⟨q2,j6⟩|⟨q2,j6⟩
  ·have mixZ:=pickZero73_0 (by decide) q2 mix
   try simp only[TSpec62,psiSpec] at mixZ
   rcases mixZ with ⟨q3,j0,j9,f0⟩|⟨q3,j0,j9,f0,g0⟩
   ·have jetCostZ:=pickZero73_0 (by decide) q2 jetCost
    try simp only[JSpec72,eSpec] at jetCostZ
    rcases jetCostZ with ⟨q1,q4,j3,j7⟩|⟨q1,q4,j3,j7,f8⟩
    ·rcases splitGap53 h.modT (by decide) (0) with q0|q0
     ·linarith only[q2,ue,m1,erz,w7,w9,ezr,w3,q0,j6,y1,f0,j7,bzero]
     ·linarith only[q2,re,erz,ezr,w9,m1,w3,bone,un,j6,y1,f0,j7,q0]
    ·rcases splitGap53 h.modT (by decide) (0) with q0|q0
     ·linarith only[q2,ue,m1,erz,w7,w9,ezr,w3,q0,j6,y1,f0,f8,bzero]
     ·linarith only[q2,re,erz,ezr,w9,m1,w3,bone,un,q0,j6,y1,f0,f8]
   ·have jetCostZ:=pickZero73_0 (by decide) q2 jetCost
    try simp only[JSpec72,eSpec] at jetCostZ
    rcases jetCostZ with ⟨q1,q4,j3,j7⟩|⟨q1,q4,j3,j7,f8⟩
    ·rcases splitGap53 h.modT (by decide) (0) with q0|q0
     ·linarith only[q2,ue,m1,erz,w7,w9,ezr,w3,q0,j6,y1,g0,j7,bzero]
     ·linarith only[q2,re,erz,ezr,w9,m1,w3,bone,un,q0,j6,y1,g0,j7]
    ·rcases splitGap53 h.modT (by decide) (0) with q0|q0
     ·linarith only[q2,ue,m1,erz,w7,w9,ezr,w3,q0,j6,y1,g0,f8,bzero]
     ·linarith only[q2,re,erz,ezr,w9,m1,w3,bone,un,q0,j6,y1,g0,f8]
  ·rcases h.noGPay with q3|⟨q3,j0⟩|q3
   ·exfalso;linarith only[hz.hw,w4,az,q3,h.b0,w7,w8,h.so,q2]
   ·rcases h.cash67 with q1|⟨q1,q4⟩
    ·exfalso;linarith only[q3,q1]
    ·have mixZ:=pickZero73_1 (by decide) q2 mix
     try simp only[TSpec62,psiSpec] at mixZ
     rcases mixZ with ⟨q0,q5⟩|⟨q0,q5,j5⟩
     ·have jetCostZ:=pickZero73_1 (by decide) q2 jetCost
      try simp only[JSpec72,eSpec] at jetCostZ
      rcases jetCostZ with ⟨q6,q9⟩|⟨q6,q9,f2⟩
      ·linarith only[j0,hz.hw,m2,az,q3,w9,bone,erz,q4,w7,av,m0,j6,q5,q9,q2]
      ·linarith only[hz.hw,m2,az,q3,w9,bone,erz,q4,w7,av,j0,m0,j6,q5,f2,q2]
     ·have jetCostZ:=pickZero73_1 (by decide) q2 jetCost
      try simp only[JSpec72,eSpec] at jetCostZ
      rcases jetCostZ with ⟨q6,q9⟩|⟨q6,q9,f2⟩
      ·linarith only[hz.hw,m2,az,q3,w9,bone,erz,q4,w7,av,j0,m0,j6,j5,q9,q2]
      ·linarith only[hz.hw,m2,az,q3,w9,bone,erz,q4,w7,av,j0,m0,j6,j5,f2,q2]
   ·have mixZ:=pickZero73_1 (by decide) q2 mix
    try simp only[TSpec62,psiSpec] at mixZ
    rcases mixZ with ⟨q1,q4⟩|⟨q1,q4,j3⟩
    ·rcases h.zeros60 with ⟨q0,q5⟩|⟨q0,q5⟩|⟨q0,q5,j5,j8⟩|⟨q0,q5,j5,j8⟩|⟨q0,q5,j5,j8⟩|⟨q0,q5,j5,j8⟩|⟨q0,q5,j5,j8⟩
     ·rcases h.cash67 with q6|⟨q6,q9⟩
      ·exfalso;linarith only[q0,q6]
      ·have jetCostZ:=pickZero73_1 (by decide) q2 jetCost
       try simp only[JSpec72,eSpec] at jetCostZ
       rcases jetCostZ with ⟨q7,j1⟩|⟨q7,j1,f1⟩
       ·linarith only[q5,hz.hw,q0,az,av,w9,q9,erz,w7,m2,m0,j6,q4,bone,j1,q2]
       ·linarith only[hz.hw,q0,az,av,w9,q9,erz,w7,m2,q5,m0,j6,q4,bone,f1,q2]
     ·rcases h.vCases with q6|⟨q6,q9,f2,g3,g8,y4⟩
      ·have jetCostZ:=pickZero73_1 (by decide) q2 jetCost
       try simp only[JSpec72,eSpec] at jetCostZ
       rcases jetCostZ with ⟨q7,j1⟩|⟨q7,j1,f1⟩
       ·linarith only[q3,m6,ez,re,w6,w9,q5,q0,ut,m0,j6,q4,q6,j1,bzero,q2]
       ·linarith only[m6,ez,re,w6,w9,q5,q0,ut,q3,m0,j6,q4,q6,f1,bzero,q2]
      ·obtain ⟨ve,vr,vw,_⟩:=hz.hv q6
       have jetCostZ:=pickZero73_1 (by decide) q2 jetCost
       try simp only[JSpec72,eSpec] at jetCostZ
       rcases jetCostZ with ⟨q7,j1⟩|⟨q7,j1,f1⟩
       ·linarith only[q3,vr,ez,w4,w9,m1,q5,uv,q0,m0,j6,q4,q9,j1,bzero,q2]
       ·linarith only[vr,ez,w4,w9,m1,q5,uv,q0,q3,m0,j6,q4,q9,f1,bzero,q2]
     ·have jetCostZ:=pickZero73_1 (by decide) q2 jetCost
      try simp only[JSpec72,eSpec] at jetCostZ
      rcases jetCostZ with ⟨q6,q9⟩|⟨q6,q9,f2⟩
      ·rcases h.zero67plus with q7|q7|q7|q7|⟨q7,j1⟩|q7|q7|q7
       ·exfalso;linarith only[q7,q0]
       ·exfalso;linarith only[q7,q5]
       ·linarith only[j8,ezr,w7,erz,w9,hz.hw,j5,q0,un,m0,j6,q4,q7,q9,bzero,q2]
       ·linarith only[q7,erz,w8,w9,hz.hw,m2,w4,q0,ut,m0,j6,q4,m6,q9,bzero,q2]
       ·linarith only[q7,un,w8,w9,ezr,m6,j1,q0,erz,m0,j6,q4,w4,q9,bzero,q2]
       ·linarith only[q7,w8,w7,ezr,q0,w9,erz,w4,j5,ut,m0,j6,q4,q9,bzero,q2]
       ·linarith only[q7,w8,un,w9,w4,erz,w7,ezr,q0,m0,j6,q4,m6,q9,bzero,q2]
       ·linarith only[q7,q0,m6,erz,w7,w9,w4,un,w8,m0,j6,q4,ezr,q9,bzero,q2]
      ·linarith only[erz,w7,w8,w9,hz.hw,m6,q0,ut,j8,m0,j6,q4,m2,f2,bzero,q2]
     ·rcases h.vCases with q6|⟨q6,q9,f2,g3,g8,y4⟩
      ·have jetCostZ:=pickZero73_1 (by decide) q2 jetCost
       try simp only[JSpec72,eSpec] at jetCostZ
       rcases jetCostZ with ⟨q7,j1⟩|⟨q7,j1,f1⟩
       ·rcases h.zero66 with q8|q8|q8|q8
        ·exfalso;linarith only[q8,q0]
        ·exfalso;linarith only[q5,q8]
        ·rcases h.alignedZero73 q0 q5 with ⟨j4,alignedPay⟩|⟨⟨j4,f7⟩,alignedPay⟩|⟨j4,alignedPay⟩|⟨j4,alignedPay⟩|⟨j4,alignedPay⟩
         ·rcases alignedPay with f3|f3
          ·linarith only[j8,m2,w4,erz,w9,ezr,j4,q0,w7,m0,j6,q4,f3,j1,bzero,q2]
          ·linarith only[f3,w7,w4,m2,erz,w9,m6,q0,ut,m0,j6,q4,w8,j1,bzero,q2]
         ·rcases alignedPay with f3|⟨f3,g6⟩
          ·linarith only[j8,f7,w4,m2,w9,ezr,erz,q0,w7,m0,j6,q4,f3,j1,bzero,q2]
          ·linarith only[m6,g6,m2,w8,w9,ezr,erz,q0,ut,m0,j6,q4,w4,j1,bzero,q2]
         ·linarith only[j8,j4,w4,w9,ezr,m2,erz,q0,ut,m0,j6,q4,w8,j1,bzero,q2]
         ·rcases alignedPay with f3|f3
          ·linarith only[j4,m2,w4,erz,w9,ezr,j8,q0,w7,m0,j6,q4,f3,j1,bzero,q2]
          ·linarith only[f3,erz,w8,w9,ezr,m6,w4,q0,ut,m0,j6,q4,m2,j1,bzero,q2]
         ·rcases alignedPay with f3|f3
          ·linarith only[j4,m2,j8,w4,w9,ezr,erz,q0,w7,m0,j6,q4,f3,j1,bzero,q2]
          ·linarith only[f3,w4,m6,erz,w9,w7,w8,q0,ut,m0,j6,q4,m2,j1,bzero,q2]
        ·linarith only[j8,q8,w6,erz,w9,q6,m1,q0,ut,m0,j6,q4,re,j1,bzero,q2]
       ·linarith only[re,m1,erz,w9,q6,w6,q0,ut,j8,m0,j6,q4,m6,f1,bzero,q2]
      ·obtain ⟨ve,vr,vw,_⟩:=hz.hv q6
       have jetCostZ:=pickZero73_1 (by decide) q2 jetCost
       try simp only[JSpec72,eSpec] at jetCostZ
       rcases jetCostZ with ⟨q7,j1⟩|⟨q7,j1,f1⟩
       ·linarith only[j8,vr,ez,erz,w9,m1,ut,uv,q0,m0,j6,q4,q9,j1,bzero,q2]
       ·linarith only[vr,ez,erz,w9,m1,ut,uv,q0,j8,m0,j6,q4,q9,f1,bzero,q2]
     ·have jetCostZ:=pickZero73_1 (by decide) q2 jetCost
      try simp only[JSpec72,eSpec] at jetCostZ
      rcases jetCostZ with ⟨q6,q9⟩|⟨q6,q9,f2⟩
      ·linarith only[j8,w8,w7,erz,w9,j5,ez,q0,ut,m0,j6,q4,m2,q9,bzero,q2]
      ·linarith only[w8,w7,erz,w9,j5,ez,q0,ut,j8,m0,j6,q4,m2,f2,bzero,q2]
     ·rcases h.vCases with q6|⟨q6,q9,f2,g3,g8,y4⟩
      ·have jetCostZ:=pickZero73_1 (by decide) q2 jetCost
       try simp only[JSpec72,eSpec] at jetCostZ
       rcases jetCostZ with ⟨q7,j1⟩|⟨q7,j1,f1⟩
       ·rcases h.alignedZero73 q0 q5 with ⟨q8,alignedPay⟩|⟨⟨q8,f4⟩,alignedPay⟩|⟨q8,alignedPay⟩|⟨q8,alignedPay⟩|⟨q8,alignedPay⟩
        ·rcases alignedPay with j4|j4
         ·linarith only[j8,q0,ezr,w4,w9,hz.hw,q8,m2,erz,m0,j6,q4,j4,j1,bzero,q2]
         ·linarith only[m6,j4,m2,w7,w4,w9,w8,q0,ut,m0,j6,q4,erz,j1,bzero,q2]
        ·rcases alignedPay with j4|⟨j4,f7⟩
         ·linarith only[f4,erz,q8,w4,w9,m2,ezr,q0,w7,m0,j6,q4,j4,j1,bzero,q2]
         ·linarith only[f7,erz,m2,w4,w9,m6,ezr,q0,w7,m0,j6,q4,w8,j1,bzero,q2]
        ·linarith only[j8,q8,w4,w7,w9,erz,m2,q0,ut,m0,j6,q4,w8,j1,bzero,q2]
        ·rcases alignedPay with j4|j4
         ·linarith only[q8,m2,w4,erz,w9,ezr,j8,q0,w7,m0,j6,q4,j4,j1,bzero,q2]
         ·linarith only[j4,m2,ezr,w8,w9,erz,m6,q0,ut,m0,j6,q4,w4,j1,bzero,q2]
        ·rcases alignedPay with j4|j4
         ·linarith only[q8,m2,w4,erz,w9,ezr,j8,q0,w7,m0,j6,q4,j4,j1,bzero,q2]
         ·linarith only[j4,m2,hz.hw,erz,w9,m6,w8,q0,ut,m0,j6,q4,w4,j1,bzero,q2]
       ·linarith only[q3,ez,q6,w9,re,w6,q0,ut,j8,m0,j6,q4,m6,f1,bzero,q2]
      ·obtain ⟨ve,vr,vw,_⟩:=hz.hv q6
       have jetCostZ:=pickZero73_1 (by decide) q2 jetCost
       try simp only[JSpec72,eSpec] at jetCostZ
       rcases jetCostZ with ⟨q7,j1⟩|⟨q7,j1,f1⟩
       ·linarith only[j8,q3,ez,m1,w9,vr,w4,uv,q0,m0,j6,q4,q9,j1,bzero,q2]
       ·linarith only[q3,ez,m1,w9,vr,w4,uv,q0,j8,m0,j6,q4,q9,f1,bzero,q2]
     ·rcases h.vCases with q6|⟨q6,q9,f2,g3,g8,y4⟩
      ·have jetCostZ:=pickZero73_1 (by decide) q2 jetCost
       try simp only[JSpec72,eSpec] at jetCostZ
       rcases jetCostZ with ⟨q7,j1⟩|⟨q7,j1,f1⟩
       ·rcases h.alignedZero73 q0 q5 with ⟨q8,alignedPay⟩|⟨⟨q8,f4⟩,alignedPay⟩|⟨q8,alignedPay⟩|⟨q8,alignedPay⟩|⟨q8,alignedPay⟩
        ·rcases alignedPay with j4|j4
         ·linarith only[j8,q0,ezr,hz.hw,w9,j4,q8,m2,w4,m0,j6,q4,erz,j1,bzero,q2]
         ·linarith only[m6,j4,ez,w7,w4,w9,m2,q0,ut,m0,j6,q4,erz,j1,bzero,q2]
        ·rcases alignedPay with j4|⟨j4,f7⟩
         ·linarith only[j8,f4,m2,w4,w9,ezr,erz,q0,w7,m0,j6,q4,j4,j1,bzero,q2]
         ·linarith only[f7,w4,m2,m6,w9,ezr,erz,q0,w7,m0,j6,q4,w8,j1,bzero,q2]
        ·linarith only[j8,q8,w4,w7,w9,erz,m2,q0,ut,m0,j6,q4,w8,j1,bzero,q2]
        ·rcases alignedPay with j4|j4
         ·linarith only[q8,erz,w4,m2,w9,ezr,j8,q0,w7,m0,j6,q4,j4,j1,bzero,q2]
         ·linarith only[j4,m2,w4,ezr,w9,erz,m6,q0,ut,m0,j6,q4,w8,j1,bzero,q2]
        ·rcases alignedPay with j4|j4
         ·linarith only[q8,erz,w4,m2,w9,ezr,j8,q0,w7,m0,j6,q4,j4,j1,bzero,q2]
         ·linarith only[j4,m2,w8,w7,w9,erz,m6,q0,ut,m0,j6,q4,w4,j1,bzero,q2]
       ·linarith only[q3,ez,q6,w9,re,w6,q0,ut,j8,m0,j6,q4,m6,f1,bzero,q2]
      ·obtain ⟨ve,vr,vw,_⟩:=hz.hv q6
       have jetCostZ:=pickZero73_1 (by decide) q2 jetCost
       try simp only[JSpec72,eSpec] at jetCostZ
       rcases jetCostZ with ⟨q7,j1⟩|⟨q7,j1,f1⟩
       ·linarith only[j8,q3,ez,m1,w9,vr,w4,uv,q0,m0,j6,q4,q9,j1,bzero,q2]
       ·linarith only[q3,ez,m1,w9,vr,w4,uv,q0,j8,m0,j6,q4,q9,f1,bzero,q2]
    ·have jetCostZ:=pickZero73_1 (by decide) q2 jetCost
     try simp only[JSpec72,eSpec] at jetCostZ
     rcases jetCostZ with ⟨q0,q5⟩|⟨q0,q5,j5⟩
     ·linarith only[m2,ez,az,hz.hw,w9,erz,w8,bone,q3,m0,j6,j3,ezr,q5,bzero,q2]
     ·linarith only[m2,ez,az,hz.hw,w9,erz,w8,bone,q3,m0,j6,j3,ezr,j5,bzero,q2]
  ·rcases h.noGPay with q3|⟨q3,j0⟩|q3
   ·exfalso;linarith only[h.so,hz.hw,w4,az,q3,h.b0,w7,w8,q2]
   ·rcases h.cash67 with q1|⟨q1,q4⟩
    ·exfalso;linarith only[q3,q1]
    ·have mixZ:=pickZero73_2 (by decide) q2 mix
     try simp only[TSpec62,psiSpec] at mixZ
     rcases mixZ with ⟨q0,q5⟩
     ·have jetCostZ:=pickZero73_2 (by decide) q2 jetCost
      try simp only[JSpec72,eSpec] at jetCostZ
      rcases jetCostZ with ⟨q6,q9⟩
      ·linarith only[j0,hz.hw,m2,az,q3,w9,bone,erz,q4,w7,av,m0,j6,q5,q9,q2]
   ·rcases h.zeros60 with ⟨q1,q4⟩|⟨q1,q4⟩|⟨q1,q4,j3,j7⟩|⟨q1,q4,j3,j7⟩|⟨q1,q4,j3,j7⟩|⟨q1,q4,j3,j7⟩|⟨q1,q4,j3,j7⟩
    ·rcases h.cash67 with q0|⟨q0,q5⟩
     ·exfalso;linarith only[q1,q0]
     ·have mixZ:=pickZero73_2 (by decide) q2 mix
      try simp only[TSpec62,psiSpec] at mixZ
      rcases mixZ with ⟨q6,q9⟩
      ·have jetCostZ:=pickZero73_2 (by decide) q2 jetCost
       try simp only[JSpec72,eSpec] at jetCostZ
       rcases jetCostZ with ⟨q7,j1⟩
       ·linarith only[q4,hz.hw,bone,az,av,w9,q5,erz,q1,m2,m0,j6,q9,w7,j1,q2]
    ·rcases h.vCases with q0|⟨q0,q5,j5,j8,g1,g7⟩
     ·have mixZ:=pickZero73_2 (by decide) q2 mix
      try simp only[TSpec62,psiSpec] at mixZ
      rcases mixZ with ⟨q6,q9⟩
      ·have jetCostZ:=pickZero73_2 (by decide) q2 jetCost
       try simp only[JSpec72,eSpec] at jetCostZ
       rcases jetCostZ with ⟨q7,j1⟩
       ·linarith only[q3,m6,ez,re,w6,w9,q4,q1,ut,m0,j6,q9,q0,j1,bzero,q2]
     ·obtain ⟨ve,vr,vw,_⟩:=hz.hv q0
      have mixZ:=pickZero73_2 (by decide) q2 mix
      try simp only[TSpec62,psiSpec] at mixZ
      rcases mixZ with ⟨q6,q9⟩
      ·have jetCostZ:=pickZero73_2 (by decide) q2 jetCost
       try simp only[JSpec72,eSpec] at jetCostZ
       rcases jetCostZ with ⟨q7,j1⟩
       ·linarith only[q3,m1,ez,vr,w4,w9,q4,uv,q1,m0,j6,q9,q5,j1,bzero,q2]
    ·have mixZ:=pickZero73_2 (by decide) q2 mix
     try simp only[TSpec62,psiSpec] at mixZ
     rcases mixZ with ⟨q0,q5⟩
     ·have jetCostZ:=pickZero73_2 (by decide) q2 jetCost
      try simp only[JSpec72,eSpec] at jetCostZ
      rcases jetCostZ with ⟨q6,q9⟩
      ·linarith only[j7,erz,w7,w8,w9,hz.hw,m6,q1,ut,m0,j6,q5,m2,q9,bzero,q2]
    ·rcases h.vCases with q0|⟨q0,q5,j5,j8,g1,g7⟩
     ·have mixZ:=pickZero73_2 (by decide) q2 mix
      try simp only[TSpec62,psiSpec] at mixZ
      rcases mixZ with ⟨q6,q9⟩
      ·have jetCostZ:=pickZero73_2 (by decide) q2 jetCost
       try simp only[JSpec72,eSpec] at jetCostZ
       rcases jetCostZ with ⟨q7,j1⟩
       ·linarith only[j7,re,m1,erz,w9,q0,w6,q1,ut,m0,j6,q9,m6,j1,bzero,q2]
     ·obtain ⟨ve,vr,vw,_⟩:=hz.hv q0
      have mixZ:=pickZero73_2 (by decide) q2 mix
      try simp only[TSpec62,psiSpec] at mixZ
      rcases mixZ with ⟨q6,q9⟩
      ·have jetCostZ:=pickZero73_2 (by decide) q2 jetCost
       try simp only[JSpec72,eSpec] at jetCostZ
       rcases jetCostZ with ⟨q7,j1⟩
       ·linarith only[j7,vr,ez,erz,w9,m1,ut,uv,q1,m0,j6,q9,q5,j1,bzero,q2]
    ·have mixZ:=pickZero73_2 (by decide) q2 mix
     try simp only[TSpec62,psiSpec] at mixZ
     rcases mixZ with ⟨q0,q5⟩
     ·have jetCostZ:=pickZero73_2 (by decide) q2 jetCost
      try simp only[JSpec72,eSpec] at jetCostZ
      rcases jetCostZ with ⟨q6,q9⟩
      ·linarith only[j7,w8,w7,erz,w9,j3,ez,q1,ut,m0,j6,q5,m2,q9,bzero,q2]
    ·rcases h.vCases with q0|⟨q0,q5,j5,j8,g1,g7⟩
     ·have mixZ:=pickZero73_2 (by decide) q2 mix
      try simp only[TSpec62,psiSpec] at mixZ
      rcases mixZ with ⟨q6,q9⟩
      ·have jetCostZ:=pickZero73_2 (by decide) q2 jetCost
       try simp only[JSpec72,eSpec] at jetCostZ
       rcases jetCostZ with ⟨q7,j1⟩
       ·linarith only[j7,q3,ez,q0,w9,re,w6,q1,ut,m0,j6,q9,m6,j1,bzero,q2]
     ·obtain ⟨ve,vr,vw,_⟩:=hz.hv q0
      have mixZ:=pickZero73_2 (by decide) q2 mix
      try simp only[TSpec62,psiSpec] at mixZ
      rcases mixZ with ⟨q6,q9⟩
      ·have jetCostZ:=pickZero73_2 (by decide) q2 jetCost
       try simp only[JSpec72,eSpec] at jetCostZ
       rcases jetCostZ with ⟨q7,j1⟩
       ·linarith only[j7,q3,ez,m1,w9,vr,w4,uv,q1,m0,j6,q9,q5,j1,bzero,q2]
    ·rcases h.vCases with q0|⟨q0,q5,j5,j8,g1,g7⟩
     ·have mixZ:=pickZero73_2 (by decide) q2 mix
      try simp only[TSpec62,psiSpec] at mixZ
      rcases mixZ with ⟨q6,q9⟩
      ·have jetCostZ:=pickZero73_2 (by decide) q2 jetCost
       try simp only[JSpec72,eSpec] at jetCostZ
       rcases jetCostZ with ⟨q7,j1⟩
       ·linarith only[j7,q3,ez,q0,w9,re,w6,q1,ut,m0,j6,q9,m6,j1,bzero,q2]
     ·obtain ⟨ve,vr,vw,_⟩:=hz.hv q0
      have mixZ:=pickZero73_2 (by decide) q2 mix
      try simp only[TSpec62,psiSpec] at mixZ
      rcases mixZ with ⟨q6,q9⟩
      ·have jetCostZ:=pickZero73_2 (by decide) q2 jetCost
       try simp only[JSpec72,eSpec] at jetCostZ
       rcases jetCostZ with ⟨q7,j1⟩
       ·linarith only[j7,q3,ez,m1,w9,vr,w4,uv,q1,m0,j6,q9,q5,j1,bzero,q2]
  ·rcases h.noGPay with q3|⟨q3,j0⟩|q3
   ·exfalso;linarith only[h.so,hz.hw,w4,az,q3,h.b0,w7,w8,q2]
   ·rcases h.cash67 with q1|⟨q1,q4⟩
    ·exfalso;linarith only[q3,q1]
    ·have mixZ:=pickZero73_3 (by decide) q2 mix
     try simp only[TSpec62,psiSpec] at mixZ
     rcases mixZ with ⟨q0,q5⟩
     ·have jetCostZ:=pickZero73_3 (by decide) q2 jetCost
      try simp only[JSpec72,eSpec] at jetCostZ
      rcases jetCostZ with ⟨q6,q9⟩
      ·linarith only[j0,hz.hw,m2,az,q3,w9,bone,q4,w7,av,m0,j6,q5,q9,erz,q2]
   ·rcases h.zeros60 with ⟨q1,q4⟩|⟨q1,q4⟩|⟨q1,q4,j3,j7⟩|⟨q1,q4,j3,j7⟩|⟨q1,q4,j3,j7⟩|⟨q1,q4,j3,j7⟩|⟨q1,q4,j3,j7⟩
    ·rcases h.cash67 with q0|⟨q0,q5⟩
     ·exfalso;linarith only[q1,q0]
     ·have mixZ:=pickZero73_3 (by decide) q2 mix
      try simp only[TSpec62,psiSpec] at mixZ
      rcases mixZ with ⟨q6,q9⟩
      ·have jetCostZ:=pickZero73_3 (by decide) q2 jetCost
       try simp only[JSpec72,eSpec] at jetCostZ
       rcases jetCostZ with ⟨q7,j1⟩
       ·linarith only[q4,hz.hw,q1,az,w7,w9,q5,erz,m2,av,m0,j6,q9,bone,j1,q2]
    ·rcases h.vCases with q0|⟨q0,q5,j5,j8,g1,g7⟩
     ·have mixZ:=pickZero73_3 (by decide) q2 mix
      try simp only[TSpec62,psiSpec] at mixZ
      rcases mixZ with ⟨q6,q9⟩
      ·have jetCostZ:=pickZero73_3 (by decide) q2 jetCost
       try simp only[JSpec72,eSpec] at jetCostZ
       rcases jetCostZ with ⟨q7,j1⟩
       ·linarith only[q3,m6,ez,re,w6,w9,q4,q1,ut,m0,j6,q9,q0,j1,bzero,q2]
     ·obtain ⟨ve,vr,vw,_⟩:=hz.hv q0
      have mixZ:=pickZero73_3 (by decide) q2 mix
      try simp only[TSpec62,psiSpec] at mixZ
      rcases mixZ with ⟨q6,q9⟩
      ·have jetCostZ:=pickZero73_3 (by decide) q2 jetCost
       try simp only[JSpec72,eSpec] at jetCostZ
       rcases jetCostZ with ⟨q7,j1⟩
       ·linarith only[q3,m1,ez,vr,w4,w9,q4,uv,q1,m0,j6,q9,q5,j1,bzero,q2]
    ·have mixZ:=pickZero73_3 (by decide) q2 mix
     try simp only[TSpec62,psiSpec] at mixZ
     rcases mixZ with ⟨q0,q5⟩
     ·have jetCostZ:=pickZero73_3 (by decide) q2 jetCost
      try simp only[JSpec72,eSpec] at jetCostZ
      rcases jetCostZ with ⟨q6,q9⟩
      ·linarith only[j7,erz,w7,w8,w9,hz.hw,m6,q1,ut,m0,j6,q5,m2,q9,bzero,q2]
    ·rcases h.vCases with q0|⟨q0,q5,j5,j8,g1,g7⟩
     ·have mixZ:=pickZero73_3 (by decide) q2 mix
      try simp only[TSpec62,psiSpec] at mixZ
      rcases mixZ with ⟨q6,q9⟩
      ·have jetCostZ:=pickZero73_3 (by decide) q2 jetCost
       try simp only[JSpec72,eSpec] at jetCostZ
       rcases jetCostZ with ⟨q7,j1⟩
       ·linarith only[j7,re,m1,erz,w9,q0,w6,q1,ut,m0,j6,q9,m6,j1,bzero,q2]
     ·obtain ⟨ve,vr,vw,_⟩:=hz.hv q0
      have mixZ:=pickZero73_3 (by decide) q2 mix
      try simp only[TSpec62,psiSpec] at mixZ
      rcases mixZ with ⟨q6,q9⟩
      ·have jetCostZ:=pickZero73_3 (by decide) q2 jetCost
       try simp only[JSpec72,eSpec] at jetCostZ
       rcases jetCostZ with ⟨q7,j1⟩
       ·linarith only[j7,vr,ez,erz,w9,m1,ut,uv,q1,m0,j6,q9,q5,j1,bzero,q2]
    ·have mixZ:=pickZero73_3 (by decide) q2 mix
     try simp only[TSpec62,psiSpec] at mixZ
     rcases mixZ with ⟨q0,q5⟩
     ·have jetCostZ:=pickZero73_3 (by decide) q2 jetCost
      try simp only[JSpec72,eSpec] at jetCostZ
      rcases jetCostZ with ⟨q6,q9⟩
      ·linarith only[j7,w8,w7,erz,w9,j3,ez,q1,ut,m0,j6,q5,m2,q9,bzero,q2]
    ·rcases h.vCases with q0|⟨q0,q5,j5,j8,g1,g7⟩
     ·have mixZ:=pickZero73_3 (by decide) q2 mix
      try simp only[TSpec62,psiSpec] at mixZ
      rcases mixZ with ⟨q6,q9⟩
      ·have jetCostZ:=pickZero73_3 (by decide) q2 jetCost
       try simp only[JSpec72,eSpec] at jetCostZ
       rcases jetCostZ with ⟨q7,j1⟩
       ·linarith only[j7,q3,ez,q0,w9,re,w6,q1,ut,m0,j6,q9,m6,j1,bzero,q2]
     ·obtain ⟨ve,vr,vw,_⟩:=hz.hv q0
      have mixZ:=pickZero73_3 (by decide) q2 mix
      try simp only[TSpec62,psiSpec] at mixZ
      rcases mixZ with ⟨q6,q9⟩
      ·have jetCostZ:=pickZero73_3 (by decide) q2 jetCost
       try simp only[JSpec72,eSpec] at jetCostZ
       rcases jetCostZ with ⟨q7,j1⟩
       ·linarith only[j7,q3,ez,m1,w9,vr,w4,uv,q1,m0,j6,q9,q5,j1,bzero,q2]
    ·rcases h.vCases with q0|⟨q0,q5,j5,j8,g1,g7⟩
     ·have mixZ:=pickZero73_3 (by decide) q2 mix
      try simp only[TSpec62,psiSpec] at mixZ
      rcases mixZ with ⟨q6,q9⟩
      ·have jetCostZ:=pickZero73_3 (by decide) q2 jetCost
       try simp only[JSpec72,eSpec] at jetCostZ
       rcases jetCostZ with ⟨q7,j1⟩
       ·linarith only[j7,q3,ez,q0,w9,re,w6,q1,ut,m0,j6,q9,m6,j1,bzero,q2]
     ·obtain ⟨ve,vr,vw,_⟩:=hz.hv q0
      have mixZ:=pickZero73_3 (by decide) q2 mix
      try simp only[TSpec62,psiSpec] at mixZ
      rcases mixZ with ⟨q6,q9⟩
      ·have jetCostZ:=pickZero73_3 (by decide) q2 jetCost
       try simp only[JSpec72,eSpec] at jetCostZ
       rcases jetCostZ with ⟨q7,j1⟩
       ·linarith only[j7,q3,ez,m1,w9,vr,w4,uv,q1,m0,j6,q9,q5,j1,bzero,q2]
  ·have mixZ:=pickZero73_4 (by decide) q2 mix
   try simp only[TSpec62,psiSpec] at mixZ
   rcases mixZ with ⟨q3,j0,j9⟩|⟨q3,j0,j9⟩|⟨q3,j0⟩
   ·have jetCostZ:=pickZero73_4 (by decide) q2 jetCost
    try simp only[JSpec72,eSpec] at jetCostZ
    rcases jetCostZ with ⟨q1,q4,j3⟩|⟨q1,q4,j3⟩|⟨q1,q4⟩
    ·linarith only[ez,kwz,w9,m1,uk,w3,uv,bone,m0,j6,j9,kz,j3,bzero,q2]
    ·linarith only[ez,kwz,w9,m1,uk,w3,uv,bone,m0,j6,j9,kz,j3,bzero,q2]
    ·exfalso;linarith only[q3,q1]
   ·have jetCostZ:=pickZero73_4 (by decide) q2 jetCost
    try simp only[JSpec72,eSpec] at jetCostZ
    rcases jetCostZ with ⟨q1,q4,j3⟩|⟨q1,q4,j3⟩|⟨q1,q4⟩
    ·linarith only[ez,kwz,w9,m1,uk,w3,uv,bone,m0,j6,j9,kz,j3,bzero,q2]
    ·linarith only[ez,kwz,w9,m1,uk,w3,uv,bone,m0,j6,j9,kz,j3,bzero,q2]
    ·exfalso;linarith only[q3,q1]
   ·have jetCostZ:=pickZero73_4 (by decide) q2 jetCost
    try simp only[JSpec72,eSpec] at jetCostZ
    rcases jetCostZ with ⟨q1,q4,j3⟩|⟨q1,q4,j3⟩|⟨q1,q4⟩
    ·exfalso;linarith only[q1,q3]
    ·exfalso;linarith only[q1,q3]
    ·linarith only[ez,kwz,w9,m1,uk,w3,uv,bone,m0,j6,j0,kz,q4,bzero,q3]
 ·intro k r e w a H G c b v i p T u z L xT yT yW yJ h lev hb0 hg ie hw hf hp cost mix jetCost
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have w1:=h.pay.floor;have w3:=h.pay.pos;have w4:=h.q.he.1;have w6:=h.q.he.2;have w9:=h.q.hc;have m0:=h.q.hL;have m1:=h.q.hi;have m9:=h.b0;have x0:=h.so
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ef,gr,her,lf⟩:=h.outside hg hw hf
  have bzero : 0 ≤ max (T-2) 0 := le_max_right _ _
  have bone : T-2 ≤ max (T-2) 0 := le_max_left _ _
  simp only[JSpec72,eSpec] at jetCost
  simp only[TSpec62,psiSpec] at mix
  obtain ⟨cost,more⟩:=cost
  rcases cost with ⟨q2,j6⟩|⟨q2,j6⟩|⟨q2,j6,g5⟩|⟨q2,j6,g5⟩|⟨q2,j6⟩
  ·rcases hf with q3|q3
   ·rcases costs53 mix hp with ⟨q1,q4⟩|⟨q1,q4,j3⟩|⟨q1,q4,j3⟩|⟨q1,q4⟩
    ·linarith only[m1,q3,ie,w6,w9,uk,w3,bone,m0,j6,q4,uv,jetCost,bzero,hg]
    ·linarith only[x0,q1,ie,m1,w9,m9,q3,w3,uv,bone,m0,j6,j3,w4,jetCost,bzero,hg]
    ·exfalso;linarith only[q2,q1]
    ·exfalso;linarith only[q2,q1]
   ·rcases costs53 mix hp with ⟨q1,q4⟩|⟨q1,q4,j3⟩|⟨q1,q4,j3⟩|⟨q1,q4⟩
    ·linarith only[q2,q3,ie,x0,m1,w9,m9,w4,av,w3,bone,un,m0,j6,q4,jetCost,bzero,hg]
    ·linarith only[x0,q2,ie,w4,m1,w9,m9,av,q3,w3,bone,un,m0,j6,j3,jetCost,bzero,hg]
    ·exfalso;linarith only[q2,q1]
    ·exfalso;linarith only[q2,q1]
  ·rcases hf with q3|q3
   ·rcases costs53 mix hp with ⟨q1,q4⟩|⟨q1,q4,j3⟩|⟨q1,q4,j3⟩|⟨q1,q4⟩
    ·exfalso;linarith only[q2,q1]
    ·linarith only[x0,q2,m1,w9,m9,ie,q3,w3,uv,bone,m0,j6,j3,w4,jetCost,bzero,hg]
    ·exfalso;linarith only[q2,q1]
    ·exfalso;linarith only[q2,q1]
   ·rcases costs53 mix hp with ⟨q1,q4⟩|⟨q1,q4,j3⟩|⟨q1,q4,j3⟩|⟨q1,q4⟩
    ·exfalso;linarith only[q2,q1]
    ·linarith only[x0,q2,ie,w4,m1,w9,m9,av,q3,w3,bone,un,m0,j6,j3,jetCost,bzero,hg]
    ·exfalso;linarith only[q2,q1]
    ·exfalso;linarith only[q2,q1]
  ·rcases hf with q3|q3
   ·rcases id hp with q1|⟨q1,q4⟩|q1
    ·exfalso;linarith only[q1,q2]
    ·rcases costs53 mix hp with ⟨q0,q5⟩|⟨q0,q5,j5⟩|⟨q0,q5,j5⟩|⟨q0,q5⟩
     ·exfalso;linarith only[q0,q2]
     ·exfalso;linarith only[q5,q2]
     ·linarith only[w3,x0,q3,ie,m1,w9,m9,hg,uv,bone,q4,g5,j5,w4,jetCost,bzero,q2]
     ·exfalso;linarith only[q1,q0]
    ·rcases costs53 mix hp with ⟨q0,q5⟩|⟨q0,q5,j5⟩|⟨q0,q5,j5⟩|⟨q0,q5⟩
     ·exfalso;linarith only[q0,q1]
     ·exfalso;linarith only[q5,q1]
     ·exfalso;linarith only[q0,q1]
     ·linarith only[w3,x0,q3,ie,m1,w9,m9,hg,uv,bone,m0,g5,q5,w4,jetCost,bzero,q1]
   ·rcases id hp with q1|⟨q1,q4⟩|q1
    ·exfalso;linarith only[q1,q2]
    ·rcases costs53 mix hp with ⟨q0,q5⟩|⟨q0,q5,j5⟩|⟨q0,q5,j5⟩|⟨q0,q5⟩
     ·exfalso;linarith only[q0,q2]
     ·exfalso;linarith only[q5,q2]
     ·linarith only[w3,x0,q3,av,ie,m1,w9,m9,w4,hg,bone,un,q4,g5,j5,jetCost,bzero,q1]
     ·exfalso;linarith only[q1,q0]
    ·rcases costs53 mix hp with ⟨q0,q5⟩|⟨q0,q5,j5⟩|⟨q0,q5,j5⟩|⟨q0,q5⟩
     ·exfalso;linarith only[q0,q1]
     ·exfalso;linarith only[q5,q1]
     ·exfalso;linarith only[q0,q1]
     ·linarith only[w1,q3,av,ie,m1,w6,her,cm,hw,bone,m0,g5,q5,un,jetCost,bzero,q1]
  ·rcases costs53 mix hp with ⟨q3,j0⟩|⟨q3,j0,j9⟩|⟨q3,j0,j9⟩|⟨q3,j0⟩
   ·exfalso;linarith only[q3,q2]
   ·exfalso;linarith only[j0,q2]
   ·exfalso;linarith only[q3,q2]
   ·linarith only[hw,w1,ie,av,w6,her,gr,bone,cm,uv,m1,m0,g5,j0,jetCost,bzero,q2]
  ·rcases costs53 mix hp with ⟨q3,j0⟩|⟨q3,j0,j9⟩|⟨q3,j0,j9⟩|⟨q3,j0⟩
   ·exfalso;linarith only[q3,q2]
   ·exfalso;linarith only[j0,q2]
   ·exfalso;linarith only[q3,q2]
   ·linarith only[hw,w1,ie,av,w6,her,gr,uv,cm,m1,bone,m0,j6,j0,jetCost,bzero,q2]
 ·intro k r e w a H G c b v i p T u z L xT yT yW yJ h lev hg ie hk hs hv hL hX cost mix jetCost jlog
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have w3:=h.pay.pos;have w4:=h.q.he.1;have w9:=h.q.hc;have m1:=h.q.hi;have m2:=h.q.hr;have m3:=h.q.ha;have m9:=h.b0;have x0:=h.so
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have rv:2*v≤r:=by have :=h.q.hv;have :=m2;by_cases t:v=1<;>[have :=hv t;skip]<;>omega
  have bzero : 0 ≤ max (T-2) 0 := le_max_right _ _
  have bone : T-2 ≤ max (T-2) 0 := le_max_left _ _
  rcases h.step hg with j2|j2
  ·obtain ⟨M,nu,lmu,xmu,nuq,eqn⟩:=commonBands73 (by decide) j2 cost mix jetCost (by decide) (by decide) (by decide)
   simp only[TSpec62,psiSpec,JSpec72,eSpec,Mode53.spec,gSpec45,pSpec45] at eqn
   rcases eqn with ⟨⟨wax0,wax1⟩,mixCell,jetCell⟩|⟨⟨wax0,wax1,wax2,wax3⟩,mixCell,jetCell⟩|⟨⟨wax0,wax1,wax2,wax3⟩,mixCell,jetCell⟩|⟨⟨wax0,wax1,wax2⟩,mixCell,jetCell⟩
   ·rcases nu with q3|q3
    ·have q1:=q3
     have q0:=q3
     obtain ⟨q6,q9⟩:=mixCell
     obtain ⟨q7,j1⟩:=jetCell
     linarith only[hk,w4,x0,m3,q3,w9,m9,ie,m1,w3,av,bone,wax0,wax1,q9,lmu,j1,bzero,hg]
    ·rcases nearDiv53 nuq with q1|⟨q1,q4⟩
     ·have q0:=q3
      have q6:=q3
      obtain ⟨q7,j1⟩:=mixCell
      obtain ⟨q8,f4⟩:=jetCell
      linarith only[x0,hk,m1,q3,w9,m9,ie,w3,uv,bone,wax0,wax1,j1,lmu,w4,f4,bzero,hg]
     ·have q0:=q3
      have q6:=q3
      obtain ⟨q7,j1⟩:=mixCell
      obtain ⟨q8,f4⟩:=jetCell
      exfalso;linarith only[q8,q4,hg]
   ·rcases nu with q3|q3
    ·have q1:=q3
     have q0:=q3
     obtain ⟨q6,q9,f2,g3⟩:=mixCell
     obtain ⟨q7,j1,f1,f6⟩:=jetCell
     linarith only[hk,w4,x0,m3,w9,m9,ie,m1,w3,av,bone,wax3,wax0,hg,g3,q0,f6,bzero,wax1]
    ·rcases nearDiv53 nuq with q1|⟨q1,q4⟩
     ·have q0:=q3
      have q6:=q3
      obtain ⟨q7,j1,f1,f6⟩:=mixCell
      obtain ⟨q8,f4,g4,g2⟩:=jetCell
      linarith only[x0,hk,m1,w9,m9,ie,w3,uv,bone,wax3,wax0,hg,f6,q6,w4,g2,bzero,wax1]
     ·have q0:=q3
      have q6:=q3
      obtain ⟨q7,j1,f1,f6⟩:=mixCell
      obtain ⟨q8,f4,g4,g2⟩:=jetCell
      exfalso;linarith only[q4,q8,hg]
   ·rcases nu with q3|q3
    ·have q1:=q3
     have q0:=q3
     obtain ⟨q6,q9,f2,g3⟩:=mixCell
     obtain ⟨q7,j1,f1,f6⟩:=jetCell
     linarith only[hk,w4,x0,m3,wax0,w9,m9,ie,m1,w3,av,bone,hg,q3,g3,lmu,f6,bzero,wax3]
    ·rcases nearDiv53 nuq with q1|⟨q1,q4⟩
     ·have q0:=q3
      have q6:=q3
      obtain ⟨q7,j1,f1,f6⟩:=mixCell
      obtain ⟨q8,f4,g4,g2⟩:=jetCell
      linarith only[x0,hk,m1,wax0,w9,m9,ie,w3,uv,bone,hg,q3,f6,lmu,w4,g2,bzero,wax3]
     ·have q0:=q3
      have q6:=q3
      obtain ⟨q7,j1,f1,f6⟩:=mixCell
      obtain ⟨q8,f4,g4,g2⟩:=jetCell
      exfalso;linarith only[q4,hg,q8]
   ·rcases nu with q3|q3
    ·have q1:=q3
     have q0:=q3
     obtain ⟨q6,q9,f2⟩:=mixCell
     obtain ⟨q7,j1,f1⟩:=jetCell
     linarith only[hk,re,x0,uk,q3,j2,m9,ie,m1,w3,av,bone,f1,cm,f2,lmu,m2,bzero,wax2]
    ·have q1:=q3
     have q0:=q3
     obtain ⟨q6,q9,f2⟩:=mixCell
     obtain ⟨q7,j1,f1⟩:=jetCell
     rcases splitGap53 h.modT (by decide) (0) with q8|q8
     ·rcases h.vCases with j4|⟨j4,f7,y5,o1,o9,t0⟩
      ·linarith only[h.q.hK,hk,w4,j4,j2,m2,m1,w3,q8,f1,cm,f2,wax0,ur,bzero,wax2]
      ·have vr:=hv j4
       linarith only[x0,hk,uv,j2,m9,m1,ie,w3,j4,q8,f1,cm,f2,wax0,rv,bzero,wax2]
     ·linarith only[h.q.hK,hk,w4,q8,m1,j2,un,ie,w3,bone,f1,cm,f2,wax0,rv,wax2]
  ·obtain ⟨N,nu3,lmu3,xmu3,nuq3,rest3,eqn3⟩:=jetCost
   obtain ⟨R,nu2,lmu2,xmu2,nuq2,rest2,eqn2⟩:=mix
   obtain ⟨M,nu,lmu,xmu,nuq,rest,eqn⟩:=cost
   have y2:=rest2 (by omega)
   simp only[TSpec62,psiSpec] at y2
   have y3:=rest3 (by omega)
   simp only[JSpec72,eSpec] at y3
   have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   rcases nu3 with q3|q3
   ·rcases nu2 with q1|q1
    ·rcases nu with q0|q0
     ·linarith only[hk,w4,x0,m3,q3,m1,m9,ie,cm,w3,av,bone,y2,m2,y,lmu3,q0,y3,q1,bzero,j2]
     ·linarith only[cm,hk,q0,m3,q3,x0,m9,w4,ie,m1,bone,y,w3,m2,lmu3,y2,av,y3,q1,bzero,j2]
    ·rcases nu with q0|q0
     ·linarith only[cm,hk,q1,m3,q3,x0,m9,w4,ie,m1,bone,y2,w3,lmu3,m2,y,av,y3,q0,bzero,j2]
     ·linarith only[cm,hk,q1,uk,q3,x0,m9,re,ie,m1,bone,y2,w3,m2,y,q0,av,y3,lmu3,bzero,j2]
   ·rcases nearDiv53 nuq3 with q1|⟨q1,q4⟩
    ·rcases nu2 with q0|q0
     ·rcases nu with q6|q6
      ·linarith only[cm,hk,q3,m3,q0,x0,m9,w4,ie,m1,bone,q1,w3,lmu2,y,y2,q6,av,y3,bzero,j2]
      ·linarith only[cm,hk,q3,m3,q0,x0,m9,w4,ie,m1,bone,y,w3,q1,lmu2,y2,av,y3,q6,bzero,j2]
     ·rcases nu with q6|q6
      ·linarith only[cm,hk,q3,m3,q6,x0,m9,w4,ie,m1,bone,y2,w3,lmu,q1,y,av,y3,q0,bzero,j2]
      ·linarith only[x0,hk,m1,q3,ie,m9,cm,w3,uv,bone,y2,q1,y,lmu3,q6,w4,y3,q0,bzero,j2]
    ·rcases nu2 with q0|q0
     ·rcases nu with q6|q6
      ·linarith only[m2,w4,lmu2,m3,q0,m1,m9,ie,cm,w3,av,bone,x0,y,y2,q6,y3,hk,bzero,j2]
      ·linarith only[cm,m2,q6,m3,q0,x0,m9,w4,lmu2,m1,bone,ie,w3,y,y2,av,y3,hk,bzero,j2]
     ·rcases nu with q6|q6
      ·linarith only[cm,m2,q0,m3,q6,x0,m9,w4,lmu,m1,bone,ie,w3,y,y2,av,y3,hk,bzero,j2]
      ·rcases h.bucket hg with q7|⟨q7,j1⟩|⟨q7,j1⟩|⟨q7,j1⟩
       ·exfalso;linarith only[q7,j2]
       ·rcases splitGap53 h.modT (by decide) (0) with q8|q8
        ·rcases h.vCases with j4|⟨j4,f7,y5,o1,o9,t0⟩
         ·linarith only[uk,q1,w4,j4,hk,m2,m1,w3,q8,j1,y2,ur,y,q6,y3,q0,bzero,j2]
         ·have vr:=hv j4
          linarith only[x0,q1,uv,hk,m9,m1,ie,w3,j4,q8,j1,y2,rv,y,q6,y3,q0,bzero,j2]
        ·linarith only[h.q.hK,q1,h.q.hs,q8,m1,hk,un,ie,w3,bone,j1,y2,rv,y,q6,y3,q0,j2]
       ·linarith only[x0,q1,m1,j1,m9,w4,ie,w3,ur,bone,hk,y2,rv,y,q6,y3,q0,bzero,q7]
       ·linarith only[x0,q1,m1,j1,m9,w4,ie,w3,ur,bone,hk,y2,rv,y,q6,y3,q0,bzero,q7]
 ·intro k r e w a H G c b v i p T u z L xT yT yW yJ h lev hb0 high cost restY mainY restJ mainJ jlog _
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have w1:=h.pay.floor;have w3:=h.pay.pos;have w4:=h.q.he.1;have w6:=h.q.he.2;have w7:=h.q.hv.1;have w8:=h.q.hv.2;have w9:=h.q.hc;have m0:=h.q.hL;have m1:=h.q.hi;have m3:=h.q.ha;have m9:=h.b0;have x0:=h.so
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have hg:=high.hi
  have ie:=high.src
  have hw:r+1≤w:=high.hw
  obtain ⟨lm,la,lb⟩:=h.peak high
  have bzero : 0 ≤ max (T-2) 0 := le_max_right _ _
  have bone : T-2 ≤ max (T-2) 0 := le_max_left _ _
  obtain ⟨rest,hb2,hb3,one,se⟩:=cost
  rcases h.bucket hg with j2|⟨j2,f5⟩|⟨j2,f5⟩|⟨j2,f5⟩
  ·have oneAll:=mainBands73 (by decide) (one j2) (mainY j2) (mainJ j2)
   simp only[JSpec72,eSpec,TSpec62,psiSpec,Mode53.spec,gSpec45,pSpec45] at oneAll
   rcases oneAll with ⟨⟨wax0,wax1,wax2,wax3⟩,mixCell,jetCell⟩|⟨⟨wax0,wax1,wax2⟩,mixCell,jetCell⟩|⟨⟨wax0,wax1,wax2⟩,mixCell,jetCell⟩|⟨⟨wax0,wax1⟩,mixCell,jetCell⟩|⟨⟨wax0,wax1,wax2,wax3⟩,mixCell,jetCell⟩|⟨⟨wax0,wax1,wax2⟩,mixCell,jetCell⟩|⟨⟨wax0,wax1,wax2,_⟩,mixCell,jetCell⟩|⟨⟨wax0,wax1⟩,mixCell,jetCell⟩
   ·exfalso;linarith only[hw,high.eq,m9,w8,w7,x0,m3,wax0,hg]
   ·exfalso;linarith only[w7,m3,w8,wax0,m9,hw,x0,high.eq,hg]
   ·obtain ⟨q3,j0,j9⟩:=mixCell
    obtain ⟨q1,q4,j3⟩:=jetCell
    linarith only[hw,w7,bone,av,ie,x0,w9,m9,m3,hg,high.eq,w3,wax1,wax2,j9,j3,bzero,wax0]
   ·obtain ⟨q3,j0⟩:=mixCell
    obtain ⟨q1,q4⟩:=jetCell
    rcases splitGap53 h.modT (by decide) (0) with q0|q0
    ·rcases splitGap53 h.q.hp (by decide) (57) with q6|q6
     ·rcases step53 k (69) with q7|q7
      ·exfalso;linarith only[q7,high.eq,w8,w7,m3,x0,m9,hg,wax0]
      ·linarith only[high.eq,la,h.pay.pole.1,m3,w3,w9,m9,q7,hg,q6,av,q0,m0,wax1,j0,q4,bzero,wax0]
     ·rcases h.uCases with q7|⟨q7,j1,f1,f6,g9⟩
      ·rcases h.highCash64 high with ⟨q8,f4⟩|q8|⟨q8,f4,g4,g2⟩|⟨q8,f4,g4,g2⟩
       ·exfalso;linarith only[q8,q7,q0]
       ·linarith only[q6,high.eq,m1,q8,j2,wax0,w3,ie,q0,w4,m0,wax1,j0,q7,q4,bzero,cm]
       ·linarith only[wax0,f4,x0,ie,w9,m9,high.eq,hg,w3,q7,q0,m0,wax1,j0,w4,q4,bzero,m1]
       ·exfalso;linarith only[w8,high.eq,x0,w6,hw,m9,g4,hg,w7,wax0]
      ·rcases splitGap53 h.q.hp (by decide) (58) with q8|q8
       ·rcases step53 r (116) with j4|j4
        ·exfalso;linarith only[x0,w7,high.eq,q6,f1,ie,m9,wax0,j4,hg]
        ·linarith only[hg,x0,w7,q8,w3,w9,m9,wax0,f1,j4,high.eq,q0,m0,wax1,j0,uv,q4,bzero]
       ·linarith only[q8,cm,x0,w4,j2,m9,wax0,uv,m1,w7,q0,m0,wax1,j0,w3,q4,bzero]
    ·rcases splitGap53 h.q.hp (by decide) (57) with q6|q6
     ·rcases step53 k (69) with q7|q7
      ·exfalso;linarith only[high.eq,w7,m3,m9,hg,w8,q7,x0,wax0]
      ·linarith only[high.eq,bone,av,m3,q0,w9,m9,un,hg,q6,la,w3,m0,wax1,j0,q4,q7,wax0]
     ·rcases step53 k (70) with q7|q7
      ·linarith only[q6,bone,ie,x0,q7,j2,q0,w7,un,w3,m0,wax1,j0,m9,q4,cm,wax0]
      ·rcases h.vCases with q8|⟨q8,f4,g4,g2,y6,o5⟩
       ·linarith only[q0,q6,m1,wax0,j2,q8,w3,bone,un,w4,m0,wax1,j0,q7,q4,cm]
       ·exfalso;linarith only[q0,y6,un]
   ·obtain ⟨q3,j0,j9,f0⟩:=mixCell
    obtain ⟨q1,q4,j3,j7⟩:=jetCell
    rcases splitGap53 h.modT (by decide) (0) with q0|q0
    ·rcases step53 r (102) with q6|q6
     ·rcases splitGap53 h.q.hp (by decide) (50) with q7|q7
      ·exfalso;linarith only[m9,high.eq,w8,w7,m3,x0,q7,hg,w6,wax0]
      ·exfalso;linarith only[q6,q7,high.eq,m9,m3,w7,x0,hg,ie,wax0]
     ·rcases h.uCases with q7|⟨q7,j1,f1,f6,g9⟩
      ·rcases h.vCases with q8|⟨q8,f4,g4,g2,y6,o5⟩
       ·rcases splitGap53 h.q.hp (by decide) (51) with j4|j4
        ·linarith only[m1,w3,x0,q7,cm,j2,m9,q8,j4,q6,q0,wax1,wax3,f0,j7,bzero,wax0]
        ·linarith only[cm,j4,w3,q7,m1,j2,m9,q8,w4,q0,wax1,wax3,f0,x0,j7,bzero,wax0]
       ·rcases splitGap53 h.q.hp (by decide) (51) with j4|j4
        ·exfalso;linarith only[w6,f4,j4,g2,hg,high.eq,wax0]
        ·linarith only[high.eq,w1,j4,uv,m1,j2,q8,ie,cm,q0,wax1,wax3,f0,f4,j7,bzero,wax0]
      ·rcases step53 k (77) with q8|q8
       ·rcases step53 e (0) with j4|j4
        ·exfalso;linarith only[x0,w7,hg,q8,j4,m9,f1,high.eq,ie,wax0]
        ·rcases splitGap53 h.q.hp (by decide) (51) with f3|f3
         ·exfalso;linarith only[x0,f3,w7,w6,hg,m9,f1,high.eq,w8,wax0]
         ·linarith only[x0,cm,j4,um,q8,w3,j2,m9,f3,uv,q0,wax1,wax3,f0,j7,bzero,wax0]
       ·rcases h.fix with j4|⟨j4,f7,y5⟩
        ·exfalso;linarith only[j1,j4]
        ·linarith only[y5,m1,q8,q7,bone,high.eq,j2,ie,uv,av,wax1,wax3,f0,cm,j7,q0,wax0]
    ·rcases step53 r (102) with q6|q6
     ·rcases splitGap53 h.q.hp (by decide) (50) with q7|q7
      ·exfalso;linarith only[m9,high.eq,w8,m3,x0,hg,w6,q7,w7,wax0]
      ·exfalso;linarith only[q6,q7,high.eq,m9,m3,w7,hg,ie,x0,wax0]
     ·rcases h.vCases with q7|⟨q7,j1,f1,f6,g9,o3⟩
      ·rcases splitGap53 h.q.hp (by decide) (51) with q8|q8
       ·linarith only[m1,w3,un,x0,bone,j2,m9,q7,q8,q0,q6,wax1,wax3,f0,j7,cm,wax0]
       ·linarith only[cm,q8,w3,un,m1,j2,m9,q7,bone,q0,w4,wax1,wax3,f0,x0,j7,wax0]
      ·exfalso;linarith only[un,q0,g9]
   ·obtain ⟨q3,j0,j9⟩:=mixCell
    obtain ⟨q1,q4,j3⟩:=jetCell
    rcases splitGap53 h.modT (by decide) (0) with q0|q0
    ·rcases step53 r (89) with q6|q6
     ·linarith only[w7,x0,q6,m3,high.eq,w9,m9,w3,hg,ie,av,q0,m0,wax2,j9,j3,bzero,wax0]
     ·rcases h.uCases with q7|⟨q7,j1,f1,f6,g9⟩
      ·rcases h.vCases with q8|⟨q8,f4,g4,g2,y6,o5⟩
       ·rcases step53 k (83) with j4|j4
        ·linarith only[ie,w3,w7,j4,j2,m9,cm,q6,x0,q7,q0,m0,wax2,j9,j3,bzero,wax0]
        ·linarith only[w4,m1,q6,q7,j2,q8,cm,w3,j4,q0,m0,wax2,j9,j3,bzero,wax0]
       ·linarith only[ie,high.eq,m1,x0,f4,w3,w9,q8,m9,hg,q7,q0,m0,wax2,j9,j3,bzero,wax0]
      ·rcases step53 r (91) with q8|q8
       ·linarith only[high.eq,x0,f1,w7,w9,q8,ie,hg,m9,um,q0,m0,wax2,j9,w3,j3,bzero,wax0]
       ·linarith only[q8,w7,x0,uv,j2,cm,m1,w4,m9,q0,m0,wax2,j9,w3,j3,bzero,wax0]
    ·rcases step53 r (89) with q6|q6
     ·linarith only[w7,x0,bone,m3,high.eq,w9,m9,w3,hg,q0,un,ie,m0,wax2,j9,j3,q6,wax0]
     ·rcases h.vCases with q7|⟨q7,j1,f1,f6,g9,o3⟩
      ·rcases step53 k (83) with q8|q8
       ·linarith only[ie,q0,bone,q8,j2,m9,cm,q6,x0,un,w3,m0,wax2,j9,j3,w7,wax0]
       ·linarith only[bone,m1,q6,q8,j2,q7,cm,q0,un,w3,m0,wax2,j9,j3,w4,wax0]
      ·exfalso;linarith only[q0,un,g9]
   ·rcases h.mains60 high with ⟨q3,j0⟩|⟨q3,j0,j9,f0⟩|⟨q3,j0,j9,f0⟩|⟨q3,j0,j9,f0,g0⟩|⟨q3,j0,j9,f0,g0⟩
    ·rcases h.cash67 with q1|⟨q1,q4⟩
     ·exfalso;linarith only[q3,q1]
     ·obtain ⟨q0,q5,j5,_⟩:=mixCell
      obtain ⟨q6,q9,f2,_⟩:=jetCell
      linarith only[j0,cm,high.eq,ie,bone,j2,lm,q4,high.w2,w4,av,wax1,wax2,j5,f2,m1,wax0]
    ·obtain ⟨q1,q4,j3,_⟩:=mixCell
     obtain ⟨q0,q5,j5,_⟩:=jetCell
     rcases splitGap53 h.q.hp (by decide) (42) with q6|q6
     ·rcases step53 p (373) with q7|q7
      ·exfalso;linarith only[f0,w7,w8,j0,q7,high.eq,j2,w6,q6,wax0]
      ·linarith only[av,j9,q6,m3,high.eq,w9,hg,q7,w8,q3,w7,wax1,wax2,j3,j5,bzero,wax0]
     ·rcases h.vCases with q7|⟨q7,j1,f1,f6,g9,o3⟩
      ·rcases step53 p (399) with q8|q8
       ·linarith only[f0,high.eq,q7,q8,ie,j2,j0,cm,q3,ut,wax1,wax2,j3,q6,j5,bzero,wax0]
       ·linarith only[high.eq,w4,q7,q6,j2,cm,q8,m1,q3,ut,wax1,wax2,j3,j0,j5,bzero,wax0]
      ·linarith only[f0,high.eq,high.w2,q7,m1,j2,ie,cm,uv,q3,wax1,wax2,j3,j1,j5,bzero,wax0]
    ·rcases h.vCases with q1|⟨q1,q4,j3,j7,f8,o0⟩
     ·obtain ⟨q0,q5,j5,_⟩:=mixCell
      obtain ⟨q6,q9,f2,_⟩:=jetCell
      linarith only[f0,cm,m3,lm,j2,m1,j0,q1,q3,ut,wax1,wax2,j5,high.eq,f2,bzero,wax0]
     ·exfalso;linarith only[m1,j9,high.w2,w6,q1,q4]
    ·obtain ⟨q1,q4,j3,_⟩:=mixCell
     obtain ⟨q0,q5,j5,_⟩:=jetCell
     linarith only[f0,w7,cm,high.eq,lm,j0,j2,w4,q3,ut,wax1,wax2,j3,ie,j5,bzero,wax0]
    ·obtain ⟨q1,q4,j3,_⟩:=mixCell
     obtain ⟨q0,q5,j5,_⟩:=jetCell
     linarith only[f0,w4,w7,j0,high.eq,j2,cm,lm,q3,ut,wax1,wax2,j3,ie,j5,bzero,wax0]
   ·rcases se j2 wax0 with ⟨eq7,y7⟩|ge8
    ·simp only at y7
     rcases h.mains60 high with ⟨q3,j0⟩|⟨q3,j0,j9,f0⟩|⟨q3,j0,j9,f0⟩|⟨q3,j0,j9,f0,g0⟩|⟨q3,j0,j9,f0,g0⟩
     ·rcases h.cash67 with q1|⟨q1,q4⟩
      ·exfalso;linarith only[q3,q1]
      ·obtain ⟨q0,q5⟩:=mixCell
       obtain ⟨q6,q9⟩:=jetCell
       linarith only[j0,cm,high.eq,ie,bone,j2,lm,q4,high.w2,w4,av,m0,y7,q5,q9,m1,wax0]
     ·obtain ⟨q1,q4⟩:=mixCell
      obtain ⟨q0,q5⟩:=jetCell
      linarith only[f0,high.eq,m1,j0,w4,j2,cm,w7,q3,ut,m0,y7,q4,high.w2,q5,bzero,wax0]
     ·rcases h.vCases with q1|⟨q1,q4,j3,j7,f8,o0⟩
      ·obtain ⟨q0,q5⟩:=mixCell
       obtain ⟨q6,q9⟩:=jetCell
       linarith only[f0,cm,m3,lm,j2,m1,j0,q1,q3,ut,m0,y7,q5,high.eq,q9,bzero,wax0]
      ·exfalso;linarith only[m1,j9,high.w2,w6,q1,q4]
     ·obtain ⟨q1,q4⟩:=mixCell
      obtain ⟨q0,q5⟩:=jetCell
      linarith only[f0,w7,w4,high.eq,lm,j2,j0,cm,q3,ut,m0,y7,q4,ie,q5,bzero,wax0]
     ·obtain ⟨q1,q4⟩:=mixCell
      obtain ⟨q0,q5⟩:=jetCell
      linarith only[f0,w7,cm,j0,w4,j2,high.eq,lm,q3,ut,m0,y7,q4,ie,q5,bzero,wax0]
    ·rcases h.mains60 high with ⟨q3,j0⟩|⟨q3,j0,j9,f0⟩|⟨q3,j0,j9,f0⟩|⟨q3,j0,j9,f0,g0⟩|⟨q3,j0,j9,f0,g0⟩
     ·rcases h.cash67 with q1|⟨q1,q4⟩
      ·exfalso;linarith only[q3,q1]
      ·obtain ⟨q0,q5⟩:=mixCell
       obtain ⟨q6,q9⟩:=jetCell
       linarith only[j0,cm,w4,ie,high.eq,j2,bone,q4,high.w2,lm,av,m0,wax1,q5,q9,m1,ge8]
     ·obtain ⟨q1,q4⟩:=mixCell
      obtain ⟨q0,q5⟩:=jetCell
      linarith only[f0,high.eq,w7,j0,w4,j2,cm,m1,high.w2,q3,ut,m0,wax1,q4,q5,bzero,ge8]
     ·rcases h.vCases with q1|⟨q1,q4,j3,j7,f8,o0⟩
      ·obtain ⟨q0,q5⟩:=mixCell
       obtain ⟨q6,q9⟩:=jetCell
       linarith only[f0,m1,cm,m3,j2,lm,j0,q1,q3,ut,m0,wax1,q5,high.eq,q9,bzero,ge8]
      ·exfalso;linarith only[high.w2,j9,m1,w6,q1,q4]
     ·obtain ⟨q1,q4⟩:=mixCell
      obtain ⟨q0,q5⟩:=jetCell
      linarith only[f0,lm,w4,high.eq,j0,j2,w7,cm,q3,ut,m0,wax1,q4,ie,q5,bzero,ge8]
     ·obtain ⟨q1,q4⟩:=mixCell
      obtain ⟨q0,q5⟩:=jetCell
      linarith only[f0,w7,cm,j0,w4,j2,high.eq,lm,q3,ut,m0,wax1,q4,ie,q5,bzero,ge8]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   have y3:=restJ (by omega)
   simp only[JSpec72,eSpec] at y3
   have y2:=restY (by omega)
   simp only[TSpec62,psiSpec] at y2
   rcases hb2 j2 with q3|⟨q3,j0⟩|q3
   ·linarith only[av,high.eq,w4,f5,m1,q3,m9,ie,x0,w3,bone,un,m0,y,y2,y3,bzero,j2]
   ·linarith only[x0,m1,av,f5,high.eq,w4,m9,w3,j2,ie,bone,un,j0,y,y2,y3,bzero,q3]
   ·rcases h.mains60 high with ⟨q1,q4⟩|⟨q1,q4,j3,j7⟩|⟨q1,q4,j3,j7⟩|⟨q1,q4,j3,j7,f8⟩|⟨q1,q4,j3,j7,f8⟩
    ·linarith only[q4,f5,m1,w1,w4,lm,high.w2,ie,j2,bone,av,m0,y,y2,y3,high.eq,q3]
    ·linarith only[j7,m1,f5,w4,high.eq,q4,j2,w7,q1,ut,m0,y,y2,high.w2,y3,bzero,q3]
    ·linarith only[j7,f5,j2,high.w5,high.w2,m1,ie,w6,q1,ut,m0,y,y2,high.eq,y3,bzero,q3]
    ·linarith only[j7,lm,w7,high.eq,q4,j2,f5,ie,w4,q1,ut,m0,y,y2,y3,bzero,q3]
    ·linarith only[j7,f5,w4,q4,ie,high.eq,j2,w7,lm,q1,ut,m0,y,y2,y3,bzero,q3]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   have y3:=restJ (by omega)
   simp only[JSpec72,eSpec] at y3
   have y2:=restY (by omega)
   simp only[TSpec62,psiSpec] at y2
   rcases hb3 j2 with q3|⟨q3,j0,j9⟩|q3
   ·linarith only[av,f5,w4,q3,m1,high.eq,m9,ie,x0,w3,bone,un,m0,y,y2,y3,bzero,j2]
   ·linarith only[w3,f5,m1,av,w4,high.eq,high.w2,m9,w7,j2,bone,x0,j0,y,y2,y3,bzero,m3]
   ·linarith only[q3,j2,m1,lm,ie,high.eq,w1,w4,cm,high.w2,av,bone,m0,y,y2,y3,bzero]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   have y3:=restJ (by omega)
   simp only[JSpec72,eSpec] at y3
   have y2:=restY (by omega)
   simp only[TSpec62,psiSpec] at y2
   linarith only[av,high.eq,w4,high.w2,f5,lm,m9,m1,x0,w3,bone,un,m0,y,y2,y3,bzero,j2]
end ProximityPrize.SubmissionBinaryLower.B6430Wall1R.Point39
end
section
namespace ProximityPrize.SubmissionBinaryLower
section
set_option maxHeartbeats 40000000
set_option maxRecDepth 8000
end
end ProximityPrize.SubmissionBinaryLower
namespace ProximityPrize.SubmissionBinaryLower.B6430Wall1R.Point39
set_option autoImplicit false
set_option maxHeartbeats 49000000
set_option maxRecDepth 7200
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
theorem G128Boost73psiex301a0n0LowY1J64:JRulesB72 .e .psi 128 ⟨9490926361675367502140083632811520,9490926361675367502140083632811520,-18245848939507835579716766270832640,2178665367326306278075682890225472,6944259102427611511782700245190848,-9122924469753917789858383135416320,-1569080899166754918322572353671360,0,422560847888099814790037975212559,18245848939507835579716766270832640,215350470252353259217115888779264,-2687589101630428296730063945759744,-3899710055687003787020698724944994,0,377819481908413767489093260497742,0,60495497925550440776086048868366⟩ 210783731015037407252384941812742 144817565158292576641310398065570:=by
 constructor
 ·intro k r e w a H c b v i p T u z L xT yT yW yJ h lev hb0 hz cost mix jetCost jzero hdz _
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have w3:=h.pay.pos;have w4:=h.q.he.1;have w6:=h.q.he.2;have w7:=h.q.hv.1;have w8:=h.q.hv.2;have w9:=h.q.hc;have m0:=h.q.hL;have m1:=h.q.hi;have m2:=h.q.hr;have m6:=h.limit
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ez,ezr,erz,kz,kwz,az,ar⟩:=h.noG hz
  have bzero : 0 ≤ max (T-2) 0 := le_max_right _ _
  have bone : T-2 ≤ max (T-2) 0 := le_max_left _ _
  change Zero45 _ _ _ _ _ at cost
  rcases cost with ⟨q2,j6,g5,y1⟩|⟨q2,j6⟩|⟨q2,j6⟩|⟨q2,j6⟩|⟨q2,j6⟩
  ·have mixZ:=pickZero73_0 (by decide) q2 mix
   try simp only[TSpec62,psiSpec] at mixZ
   rcases mixZ with ⟨q3,j0,j9,f0⟩|⟨q3,j0,j9,f0,g0⟩
   ·have jetCostZ:=pickZero73_0 (by decide) q2 jetCost
    try simp only[JSpec72,eSpec] at jetCostZ
    rcases jetCostZ with ⟨q1,q4,j3,j7⟩|⟨q1,q4,j3,j7,f8⟩
    ·rcases splitGap53 h.modT (by decide) (0) with q0|q0
     ·linarith only[q2,erz,ezr,w9,m1,w3,q0,j6,y1,f0,j7,bzero]
     ·linarith only[q2,erz,ezr,w9,m1,w3,bone,un,j6,y1,f0,j7,q0]
    ·rcases splitGap53 h.modT (by decide) (0) with q0|q0
     ·linarith only[q2,erz,ezr,w9,m1,w3,q0,j6,y1,f0,f8,bzero]
     ·linarith only[q2,erz,ezr,w9,m1,w3,bone,un,q0,j6,y1,f0,f8]
   ·have jetCostZ:=pickZero73_0 (by decide) q2 jetCost
    try simp only[JSpec72,eSpec] at jetCostZ
    rcases jetCostZ with ⟨q1,q4,j3,j7⟩|⟨q1,q4,j3,j7,f8⟩
    ·rcases splitGap53 h.modT (by decide) (0) with q0|q0
     ·linarith only[q2,erz,ezr,w9,m1,w3,q0,j6,y1,g0,j7,bzero]
     ·linarith only[q2,erz,ezr,w9,m1,w3,bone,un,q0,j6,y1,g0,j7]
    ·rcases splitGap53 h.modT (by decide) (0) with q0|q0
     ·linarith only[q2,erz,ezr,w9,m1,w3,q0,j6,y1,g0,f8,bzero]
     ·linarith only[q2,erz,ezr,w9,m1,w3,bone,un,q0,j6,y1,g0,f8]
  ·rcases h.noGPay with q3|⟨q3,j0⟩|q3
   ·exfalso;linarith only[hz.hw,w4,az,q3,h.b0,w7,w8,h.so,q2]
   ·rcases h.cash67 with q1|⟨q1,q4⟩
    ·exfalso;linarith only[q3,q1]
    ·have mixZ:=pickZero73_1 (by decide) q2 mix
     try simp only[TSpec62,psiSpec] at mixZ
     rcases mixZ with ⟨q0,q5⟩|⟨q0,q5,j5⟩
     ·have jetCostZ:=pickZero73_1 (by decide) q2 jetCost
      try simp only[JSpec72,eSpec] at jetCostZ
      rcases jetCostZ with ⟨q6,q9⟩|⟨q6,q9,f2⟩
      ·linarith only[j0,hz.hw,m2,az,q3,w9,bone,erz,q4,w4,av,m0,j6,q5,q9,q2]
      ·linarith only[hz.hw,m2,az,q3,w9,bone,erz,q4,w4,av,j0,m0,j6,q5,f2,q2]
     ·have jetCostZ:=pickZero73_1 (by decide) q2 jetCost
      try simp only[JSpec72,eSpec] at jetCostZ
      rcases jetCostZ with ⟨q6,q9⟩|⟨q6,q9,f2⟩
      ·linarith only[hz.hw,m2,az,q3,w9,bone,erz,q4,w4,av,j0,m0,j6,j5,q9,q2]
      ·linarith only[hz.hw,m2,az,q3,w9,bone,erz,q4,w4,av,j0,m0,j6,j5,f2,q2]
   ·have mixZ:=pickZero73_1 (by decide) q2 mix
    try simp only[TSpec62,psiSpec] at mixZ
    rcases mixZ with ⟨q1,q4⟩|⟨q1,q4,j3⟩
    ·rcases h.zeros60 with ⟨q0,q5⟩|⟨q0,q5⟩|⟨q0,q5,j5,j8⟩|⟨q0,q5,j5,j8⟩|⟨q0,q5,j5,j8⟩|⟨q0,q5,j5,j8⟩|⟨q0,q5,j5,j8⟩
     ·rcases h.cash67 with q6|⟨q6,q9⟩
      ·exfalso;linarith only[q0,q6]
      ·have jetCostZ:=pickZero73_1 (by decide) q2 jetCost
       try simp only[JSpec72,eSpec] at jetCostZ
       rcases jetCostZ with ⟨q7,j1⟩|⟨q7,j1,f1⟩
       ·linarith only[q5,hz.hw,q0,az,av,w9,q9,erz,w4,m2,m0,j6,q4,bone,j1,q2]
       ·linarith only[hz.hw,q0,az,av,w9,q9,erz,w4,m2,q5,m0,j6,q4,bone,f1,q2]
     ·rcases h.vCases with q6|⟨q6,q9,f2,g3,g8,y4⟩
      ·have jetCostZ:=pickZero73_1 (by decide) q2 jetCost
       try simp only[JSpec72,eSpec] at jetCostZ
       rcases jetCostZ with ⟨q7,j1⟩|⟨q7,j1,f1⟩
       ·linarith only[q3,m6,ez,re,w6,w9,q5,q0,ut,m0,j6,q4,q6,j1,bzero,q2]
       ·linarith only[m6,ez,re,w6,w9,q5,q0,ut,q3,m0,j6,q4,q6,f1,bzero,q2]
      ·obtain ⟨ve,vr,vw,_⟩:=hz.hv q6
       have jetCostZ:=pickZero73_1 (by decide) q2 jetCost
       try simp only[JSpec72,eSpec] at jetCostZ
       rcases jetCostZ with ⟨q7,j1⟩|⟨q7,j1,f1⟩
       ·linarith only[q3,vr,ez,w8,w9,m1,q5,uv,q0,m0,j6,q4,q9,j1,bzero,q2]
       ·linarith only[vr,ez,w8,w9,m1,q5,uv,q0,q3,m0,j6,q4,q9,f1,bzero,q2]
     ·have jetCostZ:=pickZero73_1 (by decide) q2 jetCost
      try simp only[JSpec72,eSpec] at jetCostZ
      rcases jetCostZ with ⟨q6,q9⟩|⟨q6,q9,f2⟩
      ·rcases h.zero67plus with q7|q7|q7|q7|⟨q7,j1⟩|q7|q7|q7
       ·exfalso;linarith only[q7,q0]
       ·exfalso;linarith only[q7,q5]
       ·linarith only[j8,ezr,w4,erz,w9,hz.hw,j5,q0,un,m0,j6,q4,q7,q9,bzero,q2]
       ·linarith only[q7,erz,w8,w9,hz.hw,m2,w4,q0,ut,m0,j6,q4,m6,q9,bzero,q2]
       ·linarith only[q7,erz,w8,w9,q0,m6,j1,ezr,un,m0,j6,q4,w4,q9,bzero,q2]
       ·linarith only[q7,ut,w7,ezr,j5,w9,erz,w4,q0,m0,j6,q4,w8,q9,bzero,q2]
       ·linarith only[q7,w8,un,w9,w4,w7,erz,ezr,q0,m0,j6,q4,m6,q9,bzero,q2]
       ·linarith only[q7,w8,m6,erz,w7,w9,w4,un,q0,m0,j6,q4,ezr,q9,bzero,q2]
      ·linarith only[erz,w4,w8,w9,hz.hw,m6,q0,ut,j8,m0,j6,q4,m2,f2,bzero,q2]
     ·rcases h.vCases with q6|⟨q6,q9,f2,g3,g8,y4⟩
      ·have jetCostZ:=pickZero73_1 (by decide) q2 jetCost
       try simp only[JSpec72,eSpec] at jetCostZ
       rcases jetCostZ with ⟨q7,j1⟩|⟨q7,j1,f1⟩
       ·rcases h.zero66 with q8|q8|q8|q8
        ·exfalso;linarith only[q8,q0]
        ·exfalso;linarith only[q5,q8]
        ·rcases h.alignedZero73 q0 q5 with ⟨j4,alignedPay⟩|⟨⟨j4,f7⟩,alignedPay⟩|⟨j4,alignedPay⟩|⟨j4,alignedPay⟩|⟨j4,alignedPay⟩
         ·rcases alignedPay with f3|f3
          ·linarith only[j8,m2,w4,erz,w9,ezr,j4,q0,w7,m0,j6,q4,f3,j1,bzero,q2]
          ·linarith only[f3,w7,w4,m2,erz,w9,m6,q0,ut,m0,j6,q4,w8,j1,bzero,q2]
         ·rcases alignedPay with f3|⟨f3,g6⟩
          ·linarith only[j8,f7,w4,m2,w9,ezr,erz,q0,un,m0,j6,q4,f3,j1,bzero,q2]
          ·linarith only[m6,g6,m2,w8,w9,ezr,erz,q0,ut,m0,j6,q4,w4,j1,bzero,q2]
         ·linarith only[j8,j4,w4,w9,ezr,m2,erz,q0,un,m0,j6,q4,w8,j1,bzero,q2]
         ·rcases alignedPay with f3|f3
          ·linarith only[j4,m2,w4,erz,w9,ezr,j8,q0,un,m0,j6,q4,f3,j1,bzero,q2]
          ·linarith only[f3,erz,w8,w9,ezr,m6,w4,q0,ut,m0,j6,q4,m2,j1,bzero,q2]
         ·rcases alignedPay with f3|f3
          ·linarith only[j4,m2,j8,w4,w9,ezr,erz,q0,un,m0,j6,q4,f3,j1,bzero,q2]
          ·linarith only[f3,w4,m6,erz,w9,ezr,w8,q0,ut,m0,j6,q4,m2,j1,bzero,q2]
        ·linarith only[j8,q8,w6,erz,w9,q6,m1,q0,ut,m0,j6,q4,re,j1,bzero,q2]
       ·linarith only[re,m1,erz,w9,q6,w6,q0,ut,j8,m0,j6,q4,m6,f1,bzero,q2]
      ·obtain ⟨ve,vr,vw,_⟩:=hz.hv q6
       have jetCostZ:=pickZero73_1 (by decide) q2 jetCost
       try simp only[JSpec72,eSpec] at jetCostZ
       rcases jetCostZ with ⟨q7,j1⟩|⟨q7,j1,f1⟩
       ·linarith only[j8,vr,ez,erz,w9,m1,w8,uv,q0,m0,j6,q4,q9,j1,bzero,q2]
       ·linarith only[vr,ez,erz,w9,m1,w8,uv,q0,j8,m0,j6,q4,q9,f1,bzero,q2]
     ·have jetCostZ:=pickZero73_1 (by decide) q2 jetCost
      try simp only[JSpec72,eSpec] at jetCostZ
      rcases jetCostZ with ⟨q6,q9⟩|⟨q6,q9,f2⟩
      ·linarith only[j8,w8,ezr,erz,w9,j5,q0,ut,m0,j6,q4,w7,q9,bzero,q2]
      ·linarith only[w8,ezr,erz,w9,j5,q0,ut,j8,m0,j6,q4,w7,f2,bzero,q2]
     ·rcases h.vCases with q6|⟨q6,q9,f2,g3,g8,y4⟩
      ·have jetCostZ:=pickZero73_1 (by decide) q2 jetCost
       try simp only[JSpec72,eSpec] at jetCostZ
       rcases jetCostZ with ⟨q7,j1⟩|⟨q7,j1,f1⟩
       ·rcases h.alignedZero73 q0 q5 with ⟨q8,alignedPay⟩|⟨⟨q8,f4⟩,alignedPay⟩|⟨q8,alignedPay⟩|⟨q8,alignedPay⟩|⟨q8,alignedPay⟩
        ·rcases alignedPay with j4|j4
         ·linarith only[j8,q0,ezr,w4,w9,hz.hw,q8,m2,erz,m0,j6,q4,j4,j1,bzero,q2]
         ·linarith only[m6,j4,m2,w7,w4,w9,w8,q0,ut,m0,j6,q4,erz,j1,bzero,q2]
        ·rcases alignedPay with j4|⟨j4,f7⟩
         ·linarith only[f4,erz,q8,w4,w9,m2,ezr,q0,un,m0,j6,q4,j4,j1,bzero,q2]
         ·linarith only[f7,erz,m2,w4,w9,m6,ezr,q0,w7,m0,j6,q4,w8,j1,bzero,q2]
        ·linarith only[j8,q8,w4,q6,w9,erz,m2,q0,ut,m0,j6,q4,w8,j1,bzero,q2]
        ·rcases alignedPay with j4|j4
         ·linarith only[q8,m2,w4,erz,w9,ezr,j8,q0,un,m0,j6,q4,j4,j1,bzero,q2]
         ·linarith only[j4,m2,q6,w8,w9,erz,m6,q0,ut,m0,j6,q4,w4,j1,bzero,q2]
        ·rcases alignedPay with j4|j4
         ·linarith only[q8,m2,w4,erz,w9,ezr,j8,q0,un,m0,j6,q4,j4,j1,bzero,q2]
         ·linarith only[j4,m2,q6,erz,w9,m6,w8,q0,ut,m0,j6,q4,w4,j1,bzero,q2]
       ·linarith only[q3,ez,q6,w9,re,w6,q0,ut,j8,m0,j6,q4,m6,f1,bzero,q2]
      ·obtain ⟨ve,vr,vw,_⟩:=hz.hv q6
       have jetCostZ:=pickZero73_1 (by decide) q2 jetCost
       try simp only[JSpec72,eSpec] at jetCostZ
       rcases jetCostZ with ⟨q7,j1⟩|⟨q7,j1,f1⟩
       ·rcases h.zero67 with q8|q8|q8|⟨q8,f4⟩|q8|q8|q8
        ·exfalso;linarith only[q8,q0]
        ·exfalso;linarith only[q8,q5]
        ·linarith only[j8,m1,q6,ezr,w9,vr,q8,un,q0,m0,j6,q4,q9,j1,bzero,q2]
        ·linarith only[j8,f4,vr,ez,w9,m1,w4,uv,q0,m0,j6,q4,q9,j1,bzero,q2]
        ·linarith only[j8,q8,ez,vr,w9,m1,w8,uv,q0,m0,j6,q4,q9,j1,bzero,q2]
        ·linarith only[q8,vr,ez,w8,w9,m1,j8,uv,q0,m0,j6,q4,q9,j1,bzero,q2]
        ·linarith only[q8,vr,ez,w8,w9,m1,j8,uv,q0,m0,j6,q4,q9,j1,bzero,q2]
       ·linarith only[q3,ez,m1,w9,vr,w8,uv,q0,j8,m0,j6,q4,q9,f1,bzero,q2]
     ·rcases h.vCases with q6|⟨q6,q9,f2,g3,g8,y4⟩
      ·have jetCostZ:=pickZero73_1 (by decide) q2 jetCost
       try simp only[JSpec72,eSpec] at jetCostZ
       rcases jetCostZ with ⟨q7,j1⟩|⟨q7,j1,f1⟩
       ·rcases h.alignedZero73 q0 q5 with ⟨q8,alignedPay⟩|⟨⟨q8,f4⟩,alignedPay⟩|⟨q8,alignedPay⟩|⟨q8,alignedPay⟩|⟨q8,alignedPay⟩
        ·rcases alignedPay with j4|j4
         ·linarith only[j8,q0,ezr,hz.hw,w9,j4,q8,m2,w4,m0,j6,q4,erz,j1,bzero,q2]
         ·linarith only[m6,j4,ez,w7,w4,w9,m2,q0,ut,m0,j6,q4,erz,j1,bzero,q2]
        ·rcases alignedPay with j4|⟨j4,f7⟩
         ·linarith only[j8,f4,m2,w4,w9,ezr,erz,q0,un,m0,j6,q4,j4,j1,bzero,q2]
         ·linarith only[f7,w4,m2,m6,w9,ezr,erz,q0,w7,m0,j6,q4,w8,j1,bzero,q2]
        ·linarith only[j8,q8,w4,q6,w9,erz,m2,q0,ut,m0,j6,q4,w8,j1,bzero,q2]
        ·rcases alignedPay with j4|j4
         ·linarith only[q8,erz,w4,m2,w9,ezr,j8,q0,un,m0,j6,q4,j4,j1,bzero,q2]
         ·linarith only[j4,m2,w4,q6,w9,erz,m6,q0,ut,m0,j6,q4,w8,j1,bzero,q2]
        ·rcases alignedPay with j4|j4
         ·linarith only[q8,erz,w4,m2,w9,ezr,j8,q0,un,m0,j6,q4,j4,j1,bzero,q2]
         ·linarith only[j4,m2,w8,q6,w9,erz,m6,q0,ut,m0,j6,q4,w4,j1,bzero,q2]
       ·linarith only[q3,ez,q6,w9,re,w6,q0,ut,j8,m0,j6,q4,m6,f1,bzero,q2]
      ·obtain ⟨ve,vr,vw,_⟩:=hz.hv q6
       have jetCostZ:=pickZero73_1 (by decide) q2 jetCost
       try simp only[JSpec72,eSpec] at jetCostZ
       rcases jetCostZ with ⟨q7,j1⟩|⟨q7,j1,f1⟩
       ·linarith only[j8,q3,ez,m1,w9,vr,w8,uv,q0,m0,j6,q4,q9,j1,bzero,q2]
       ·linarith only[q3,ez,m1,w9,vr,w8,uv,q0,j8,m0,j6,q4,q9,f1,bzero,q2]
    ·have jetCostZ:=pickZero73_1 (by decide) q2 jetCost
     try simp only[JSpec72,eSpec] at jetCostZ
     rcases jetCostZ with ⟨q0,q5⟩|⟨q0,q5,j5⟩
     ·linarith only[m2,w7,az,h.q.ha,w9,erz,w8,bone,q3,m0,j6,j3,ezr,q5,bzero,q2]
     ·linarith only[m2,w7,az,h.q.ha,w9,erz,w8,bone,q3,m0,j6,j3,ezr,j5,bzero,q2]
  ·rcases h.noGPay with q3|⟨q3,j0⟩|q3
   ·exfalso;linarith only[h.so,hz.hw,w4,az,q3,h.b0,w7,w8,q2]
   ·rcases h.cash67 with q1|⟨q1,q4⟩
    ·exfalso;linarith only[q3,q1]
    ·have mixZ:=pickZero73_2 (by decide) q2 mix
     try simp only[TSpec62,psiSpec] at mixZ
     rcases mixZ with ⟨q0,q5⟩
     ·have jetCostZ:=pickZero73_2 (by decide) q2 jetCost
      try simp only[JSpec72,eSpec] at jetCostZ
      rcases jetCostZ with ⟨q6,q9⟩
      ·linarith only[j0,hz.hw,m2,az,q3,w9,bone,erz,q4,w4,av,m0,j6,q5,q9,q2]
   ·rcases h.zeros60 with ⟨q1,q4⟩|⟨q1,q4⟩|⟨q1,q4,j3,j7⟩|⟨q1,q4,j3,j7⟩|⟨q1,q4,j3,j7⟩|⟨q1,q4,j3,j7⟩|⟨q1,q4,j3,j7⟩
    ·rcases h.cash67 with q0|⟨q0,q5⟩
     ·exfalso;linarith only[q1,q0]
     ·have mixZ:=pickZero73_2 (by decide) q2 mix
      try simp only[TSpec62,psiSpec] at mixZ
      rcases mixZ with ⟨q6,q9⟩
      ·have jetCostZ:=pickZero73_2 (by decide) q2 jetCost
       try simp only[JSpec72,eSpec] at jetCostZ
       rcases jetCostZ with ⟨q7,j1⟩
       ·linarith only[q4,hz.hw,bone,az,av,w9,q5,erz,q1,m2,m0,j6,q9,w4,j1,q2]
    ·rcases h.vCases with q0|⟨q0,q5,j5,j8,g1,g7⟩
     ·have mixZ:=pickZero73_2 (by decide) q2 mix
      try simp only[TSpec62,psiSpec] at mixZ
      rcases mixZ with ⟨q6,q9⟩
      ·have jetCostZ:=pickZero73_2 (by decide) q2 jetCost
       try simp only[JSpec72,eSpec] at jetCostZ
       rcases jetCostZ with ⟨q7,j1⟩
       ·linarith only[q3,m6,ez,re,w6,w9,q4,q1,ut,m0,j6,q9,q0,j1,bzero,q2]
     ·obtain ⟨ve,vr,vw,_⟩:=hz.hv q0
      have mixZ:=pickZero73_2 (by decide) q2 mix
      try simp only[TSpec62,psiSpec] at mixZ
      rcases mixZ with ⟨q6,q9⟩
      ·have jetCostZ:=pickZero73_2 (by decide) q2 jetCost
       try simp only[JSpec72,eSpec] at jetCostZ
       rcases jetCostZ with ⟨q7,j1⟩
       ·linarith only[q3,m1,ez,vr,w8,w9,q4,uv,q1,m0,j6,q9,q5,j1,bzero,q2]
    ·have mixZ:=pickZero73_2 (by decide) q2 mix
     try simp only[TSpec62,psiSpec] at mixZ
     rcases mixZ with ⟨q0,q5⟩
     ·have jetCostZ:=pickZero73_2 (by decide) q2 jetCost
      try simp only[JSpec72,eSpec] at jetCostZ
      rcases jetCostZ with ⟨q6,q9⟩
      ·linarith only[j7,erz,w4,w8,w9,hz.hw,m6,q1,ut,m0,j6,q5,m2,q9,bzero,q2]
    ·rcases h.vCases with q0|⟨q0,q5,j5,j8,g1,g7⟩
     ·have mixZ:=pickZero73_2 (by decide) q2 mix
      try simp only[TSpec62,psiSpec] at mixZ
      rcases mixZ with ⟨q6,q9⟩
      ·have jetCostZ:=pickZero73_2 (by decide) q2 jetCost
       try simp only[JSpec72,eSpec] at jetCostZ
       rcases jetCostZ with ⟨q7,j1⟩
       ·linarith only[j7,re,m1,erz,w9,q0,w6,q1,ut,m0,j6,q9,m6,j1,bzero,q2]
     ·obtain ⟨ve,vr,vw,_⟩:=hz.hv q0
      have mixZ:=pickZero73_2 (by decide) q2 mix
      try simp only[TSpec62,psiSpec] at mixZ
      rcases mixZ with ⟨q6,q9⟩
      ·have jetCostZ:=pickZero73_2 (by decide) q2 jetCost
       try simp only[JSpec72,eSpec] at jetCostZ
       rcases jetCostZ with ⟨q7,j1⟩
       ·linarith only[j7,vr,ez,erz,w9,m1,w8,uv,q1,m0,j6,q9,q5,j1,bzero,q2]
    ·have mixZ:=pickZero73_2 (by decide) q2 mix
     try simp only[TSpec62,psiSpec] at mixZ
     rcases mixZ with ⟨q0,q5⟩
     ·have jetCostZ:=pickZero73_2 (by decide) q2 jetCost
      try simp only[JSpec72,eSpec] at jetCostZ
      rcases jetCostZ with ⟨q6,q9⟩
      ·linarith only[j7,w8,ezr,erz,w9,j3,q1,ut,m0,j6,q5,w7,q9,bzero,q2]
    ·rcases h.vCases with q0|⟨q0,q5,j5,j8,g1,g7⟩
     ·have mixZ:=pickZero73_2 (by decide) q2 mix
      try simp only[TSpec62,psiSpec] at mixZ
      rcases mixZ with ⟨q6,q9⟩
      ·have jetCostZ:=pickZero73_2 (by decide) q2 jetCost
       try simp only[JSpec72,eSpec] at jetCostZ
       rcases jetCostZ with ⟨q7,j1⟩
       ·linarith only[j7,q3,ez,q0,w9,re,w6,q1,ut,m0,j6,q9,m6,j1,bzero,q2]
     ·obtain ⟨ve,vr,vw,_⟩:=hz.hv q0
      have mixZ:=pickZero73_2 (by decide) q2 mix
      try simp only[TSpec62,psiSpec] at mixZ
      rcases mixZ with ⟨q6,q9⟩
      ·have jetCostZ:=pickZero73_2 (by decide) q2 jetCost
       try simp only[JSpec72,eSpec] at jetCostZ
       rcases jetCostZ with ⟨q7,j1⟩
       ·linarith only[j7,q3,ez,m1,w9,vr,w8,uv,q1,m0,j6,q9,q5,j1,bzero,q2]
    ·rcases h.vCases with q0|⟨q0,q5,j5,j8,g1,g7⟩
     ·have mixZ:=pickZero73_2 (by decide) q2 mix
      try simp only[TSpec62,psiSpec] at mixZ
      rcases mixZ with ⟨q6,q9⟩
      ·have jetCostZ:=pickZero73_2 (by decide) q2 jetCost
       try simp only[JSpec72,eSpec] at jetCostZ
       rcases jetCostZ with ⟨q7,j1⟩
       ·linarith only[j7,q3,ez,q0,w9,re,w6,q1,ut,m0,j6,q9,m6,j1,bzero,q2]
     ·obtain ⟨ve,vr,vw,_⟩:=hz.hv q0
      have mixZ:=pickZero73_2 (by decide) q2 mix
      try simp only[TSpec62,psiSpec] at mixZ
      rcases mixZ with ⟨q6,q9⟩
      ·have jetCostZ:=pickZero73_2 (by decide) q2 jetCost
       try simp only[JSpec72,eSpec] at jetCostZ
       rcases jetCostZ with ⟨q7,j1⟩
       ·linarith only[j7,q3,ez,m1,w9,vr,w8,uv,q1,m0,j6,q9,q5,j1,bzero,q2]
  ·rcases h.noGPay with q3|⟨q3,j0⟩|q3
   ·exfalso;linarith only[h.so,hz.hw,w4,az,q3,h.b0,w7,w8,q2]
   ·rcases h.cash67 with q1|⟨q1,q4⟩
    ·exfalso;linarith only[q3,q1]
    ·have mixZ:=pickZero73_3 (by decide) q2 mix
     try simp only[TSpec62,psiSpec] at mixZ
     rcases mixZ with ⟨q0,q5⟩
     ·have jetCostZ:=pickZero73_3 (by decide) q2 jetCost
      try simp only[JSpec72,eSpec] at jetCostZ
      rcases jetCostZ with ⟨q6,q9⟩
      ·linarith only[j0,hz.hw,m2,az,q3,w9,bone,q4,w4,av,m0,j6,q5,q9,erz,q2]
   ·rcases h.zeros60 with ⟨q1,q4⟩|⟨q1,q4⟩|⟨q1,q4,j3,j7⟩|⟨q1,q4,j3,j7⟩|⟨q1,q4,j3,j7⟩|⟨q1,q4,j3,j7⟩|⟨q1,q4,j3,j7⟩
    ·rcases h.cash67 with q0|⟨q0,q5⟩
     ·exfalso;linarith only[q1,q0]
     ·have mixZ:=pickZero73_3 (by decide) q2 mix
      try simp only[TSpec62,psiSpec] at mixZ
      rcases mixZ with ⟨q6,q9⟩
      ·have jetCostZ:=pickZero73_3 (by decide) q2 jetCost
       try simp only[JSpec72,eSpec] at jetCostZ
       rcases jetCostZ with ⟨q7,j1⟩
       ·linarith only[q4,hz.hw,q1,az,w4,w9,q5,erz,m2,av,m0,j6,q9,bone,j1,q2]
    ·rcases h.vCases with q0|⟨q0,q5,j5,j8,g1,g7⟩
     ·have mixZ:=pickZero73_3 (by decide) q2 mix
      try simp only[TSpec62,psiSpec] at mixZ
      rcases mixZ with ⟨q6,q9⟩
      ·have jetCostZ:=pickZero73_3 (by decide) q2 jetCost
       try simp only[JSpec72,eSpec] at jetCostZ
       rcases jetCostZ with ⟨q7,j1⟩
       ·linarith only[q3,m6,ez,re,w6,w9,q4,q1,ut,m0,j6,q9,q0,j1,bzero,q2]
     ·obtain ⟨ve,vr,vw,_⟩:=hz.hv q0
      have mixZ:=pickZero73_3 (by decide) q2 mix
      try simp only[TSpec62,psiSpec] at mixZ
      rcases mixZ with ⟨q6,q9⟩
      ·have jetCostZ:=pickZero73_3 (by decide) q2 jetCost
       try simp only[JSpec72,eSpec] at jetCostZ
       rcases jetCostZ with ⟨q7,j1⟩
       ·linarith only[q3,m1,ez,vr,w8,w9,q4,uv,q1,m0,j6,q9,q5,j1,bzero,q2]
    ·have mixZ:=pickZero73_3 (by decide) q2 mix
     try simp only[TSpec62,psiSpec] at mixZ
     rcases mixZ with ⟨q0,q5⟩
     ·have jetCostZ:=pickZero73_3 (by decide) q2 jetCost
      try simp only[JSpec72,eSpec] at jetCostZ
      rcases jetCostZ with ⟨q6,q9⟩
      ·linarith only[j7,erz,w4,w8,w9,hz.hw,m6,q1,ut,m0,j6,q5,m2,q9,bzero,q2]
    ·rcases h.vCases with q0|⟨q0,q5,j5,j8,g1,g7⟩
     ·have mixZ:=pickZero73_3 (by decide) q2 mix
      try simp only[TSpec62,psiSpec] at mixZ
      rcases mixZ with ⟨q6,q9⟩
      ·have jetCostZ:=pickZero73_3 (by decide) q2 jetCost
       try simp only[JSpec72,eSpec] at jetCostZ
       rcases jetCostZ with ⟨q7,j1⟩
       ·linarith only[j7,re,m1,erz,w9,q0,w6,q1,ut,m0,j6,q9,m6,j1,bzero,q2]
     ·obtain ⟨ve,vr,vw,_⟩:=hz.hv q0
      have mixZ:=pickZero73_3 (by decide) q2 mix
      try simp only[TSpec62,psiSpec] at mixZ
      rcases mixZ with ⟨q6,q9⟩
      ·have jetCostZ:=pickZero73_3 (by decide) q2 jetCost
       try simp only[JSpec72,eSpec] at jetCostZ
       rcases jetCostZ with ⟨q7,j1⟩
       ·linarith only[j7,vr,ez,erz,w9,m1,w8,uv,q1,m0,j6,q9,q5,j1,bzero,q2]
    ·have mixZ:=pickZero73_3 (by decide) q2 mix
     try simp only[TSpec62,psiSpec] at mixZ
     rcases mixZ with ⟨q0,q5⟩
     ·have jetCostZ:=pickZero73_3 (by decide) q2 jetCost
      try simp only[JSpec72,eSpec] at jetCostZ
      rcases jetCostZ with ⟨q6,q9⟩
      ·linarith only[j7,w8,ezr,erz,w9,j3,q1,ut,m0,j6,q5,w7,q9,bzero,q2]
    ·rcases h.vCases with q0|⟨q0,q5,j5,j8,g1,g7⟩
     ·have mixZ:=pickZero73_3 (by decide) q2 mix
      try simp only[TSpec62,psiSpec] at mixZ
      rcases mixZ with ⟨q6,q9⟩
      ·have jetCostZ:=pickZero73_3 (by decide) q2 jetCost
       try simp only[JSpec72,eSpec] at jetCostZ
       rcases jetCostZ with ⟨q7,j1⟩
       ·linarith only[j7,q3,ez,q0,w9,re,w6,q1,ut,m0,j6,q9,m6,j1,bzero,q2]
     ·obtain ⟨ve,vr,vw,_⟩:=hz.hv q0
      have mixZ:=pickZero73_3 (by decide) q2 mix
      try simp only[TSpec62,psiSpec] at mixZ
      rcases mixZ with ⟨q6,q9⟩
      ·have jetCostZ:=pickZero73_3 (by decide) q2 jetCost
       try simp only[JSpec72,eSpec] at jetCostZ
       rcases jetCostZ with ⟨q7,j1⟩
       ·linarith only[j7,q3,ez,m1,w9,vr,w8,uv,q1,m0,j6,q9,q5,j1,bzero,q2]
    ·rcases h.vCases with q0|⟨q0,q5,j5,j8,g1,g7⟩
     ·have mixZ:=pickZero73_3 (by decide) q2 mix
      try simp only[TSpec62,psiSpec] at mixZ
      rcases mixZ with ⟨q6,q9⟩
      ·have jetCostZ:=pickZero73_3 (by decide) q2 jetCost
       try simp only[JSpec72,eSpec] at jetCostZ
       rcases jetCostZ with ⟨q7,j1⟩
       ·linarith only[j7,q3,ez,q0,w9,re,w6,q1,ut,m0,j6,q9,m6,j1,bzero,q2]
     ·obtain ⟨ve,vr,vw,_⟩:=hz.hv q0
      have mixZ:=pickZero73_3 (by decide) q2 mix
      try simp only[TSpec62,psiSpec] at mixZ
      rcases mixZ with ⟨q6,q9⟩
      ·have jetCostZ:=pickZero73_3 (by decide) q2 jetCost
       try simp only[JSpec72,eSpec] at jetCostZ
       rcases jetCostZ with ⟨q7,j1⟩
       ·linarith only[j7,q3,ez,m1,w9,vr,w8,uv,q1,m0,j6,q9,q5,j1,bzero,q2]
  ·have mixZ:=pickZero73_4 (by decide) q2 mix
   try simp only[TSpec62,psiSpec] at mixZ
   rcases mixZ with ⟨q3,j0,j9⟩|⟨q3,j0,j9⟩|⟨q3,j0⟩
   ·have jetCostZ:=pickZero73_4 (by decide) q2 jetCost
    try simp only[JSpec72,eSpec] at jetCostZ
    rcases jetCostZ with ⟨q1,q4,j3⟩|⟨q1,q4,j3⟩|⟨q1,q4⟩
    ·linarith only[ez,kwz,w9,m1,kz,w3,uv,bone,m0,j6,j9,uk,j3,bzero,q2]
    ·linarith only[ez,kwz,w9,m1,kz,w3,uv,bone,m0,j6,j9,uk,j3,bzero,q2]
    ·exfalso;linarith only[q3,q1]
   ·have jetCostZ:=pickZero73_4 (by decide) q2 jetCost
    try simp only[JSpec72,eSpec] at jetCostZ
    rcases jetCostZ with ⟨q1,q4,j3⟩|⟨q1,q4,j3⟩|⟨q1,q4⟩
    ·linarith only[ez,kwz,w9,m1,kz,w3,uv,bone,m0,j6,j9,uk,j3,bzero,q2]
    ·linarith only[ez,kwz,w9,m1,kz,w3,uv,bone,m0,j6,j9,uk,j3,bzero,q2]
    ·exfalso;linarith only[q3,q1]
   ·have jetCostZ:=pickZero73_4 (by decide) q2 jetCost
    try simp only[JSpec72,eSpec] at jetCostZ
    rcases jetCostZ with ⟨q1,q4,j3⟩|⟨q1,q4,j3⟩|⟨q1,q4⟩
    ·exfalso;linarith only[q1,q3]
    ·exfalso;linarith only[q1,q3]
    ·linarith only[ez,kwz,w9,m1,kz,w3,uv,bone,m0,j6,j0,uk,q4,bzero,q3]
 ·intro k r e w a H G c b v i p T u z L xT yT yW yJ h lev hb0 hg ie hw hf hp cost mix jetCost
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have w1:=h.pay.floor;have w3:=h.pay.pos;have w4:=h.q.he.1;have w6:=h.q.he.2;have w9:=h.q.hc;have m0:=h.q.hL;have m1:=h.q.hi;have m9:=h.b0;have x0:=h.so
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ef,gr,her,lf⟩:=h.outside hg hw hf
  have bzero : 0 ≤ max (T-2) 0 := le_max_right _ _
  have bone : T-2 ≤ max (T-2) 0 := le_max_left _ _
  simp only[JSpec72,eSpec] at jetCost
  simp only[TSpec62,psiSpec] at mix
  obtain ⟨cost,more⟩:=cost
  rcases cost with ⟨q2,j6⟩|⟨q2,j6⟩|⟨q2,j6,g5⟩|⟨q2,j6,g5⟩|⟨q2,j6⟩
  ·rcases hf with q3|q3
   ·rcases costs53 mix hp with ⟨q1,q4⟩|⟨q1,q4,j3⟩|⟨q1,q4,j3⟩|⟨q1,q4⟩
    ·linarith only[m1,q3,ie,w6,w9,uk,w3,bone,m0,j6,q4,uv,jetCost,bzero,hg]
    ·linarith only[x0,q1,ie,m1,w9,m9,q3,w3,uv,bone,m0,j6,j3,w4,jetCost,bzero,hg]
    ·exfalso;linarith only[q2,q1]
    ·exfalso;linarith only[q2,q1]
   ·rcases costs53 mix hp with ⟨q1,q4⟩|⟨q1,q4,j3⟩|⟨q1,q4,j3⟩|⟨q1,q4⟩
    ·linarith only[q2,q3,ie,x0,m1,w9,m9,w4,av,w3,bone,un,m0,j6,q4,jetCost,bzero,hg]
    ·linarith only[x0,q2,ie,w4,m1,w9,m9,av,q3,w3,bone,un,m0,j6,j3,jetCost,bzero,hg]
    ·exfalso;linarith only[q2,q1]
    ·exfalso;linarith only[q2,q1]
  ·rcases hf with q3|q3
   ·rcases costs53 mix hp with ⟨q1,q4⟩|⟨q1,q4,j3⟩|⟨q1,q4,j3⟩|⟨q1,q4⟩
    ·exfalso;linarith only[q2,q1]
    ·linarith only[x0,q2,m1,w9,m9,ie,q3,w3,uv,bone,m0,j6,j3,w4,jetCost,bzero,hg]
    ·exfalso;linarith only[q2,q1]
    ·exfalso;linarith only[q2,q1]
   ·rcases costs53 mix hp with ⟨q1,q4⟩|⟨q1,q4,j3⟩|⟨q1,q4,j3⟩|⟨q1,q4⟩
    ·exfalso;linarith only[q2,q1]
    ·linarith only[x0,q2,ie,w4,m1,w9,m9,av,q3,w3,bone,un,m0,j6,j3,jetCost,bzero,hg]
    ·exfalso;linarith only[q2,q1]
    ·exfalso;linarith only[q2,q1]
  ·rcases hf with q3|q3
   ·rcases id hp with q1|⟨q1,q4⟩|q1
    ·exfalso;linarith only[q1,q2]
    ·rcases costs53 mix hp with ⟨q0,q5⟩|⟨q0,q5,j5⟩|⟨q0,q5,j5⟩|⟨q0,q5⟩
     ·exfalso;linarith only[q0,q2]
     ·exfalso;linarith only[q5,q2]
     ·linarith only[w3,x0,q3,ie,m1,w9,m9,hg,uv,bone,q4,g5,j5,w4,jetCost,bzero,q2]
     ·exfalso;linarith only[q1,q0]
    ·rcases costs53 mix hp with ⟨q0,q5⟩|⟨q0,q5,j5⟩|⟨q0,q5,j5⟩|⟨q0,q5⟩
     ·exfalso;linarith only[q0,q1]
     ·exfalso;linarith only[q5,q1]
     ·exfalso;linarith only[q0,q1]
     ·linarith only[w3,x0,q3,ie,m1,w9,m9,hg,uv,bone,m0,g5,q5,w4,jetCost,bzero,q1]
   ·rcases id hp with q1|⟨q1,q4⟩|q1
    ·exfalso;linarith only[q1,q2]
    ·rcases costs53 mix hp with ⟨q0,q5⟩|⟨q0,q5,j5⟩|⟨q0,q5,j5⟩|⟨q0,q5⟩
     ·exfalso;linarith only[q0,q2]
     ·exfalso;linarith only[q5,q2]
     ·linarith only[w3,x0,q3,av,ie,m1,w9,m9,w4,hg,bone,un,q4,g5,j5,jetCost,bzero,q1]
     ·exfalso;linarith only[q1,q0]
    ·rcases costs53 mix hp with ⟨q0,q5⟩|⟨q0,q5,j5⟩|⟨q0,q5,j5⟩|⟨q0,q5⟩
     ·exfalso;linarith only[q0,q1]
     ·exfalso;linarith only[q5,q1]
     ·exfalso;linarith only[q0,q1]
     ·linarith only[w1,q3,av,ie,m1,w6,her,cm,hw,bone,m0,g5,q5,un,jetCost,bzero,q1]
  ·rcases costs53 mix hp with ⟨q3,j0⟩|⟨q3,j0,j9⟩|⟨q3,j0,j9⟩|⟨q3,j0⟩
   ·exfalso;linarith only[q3,q2]
   ·exfalso;linarith only[j0,q2]
   ·exfalso;linarith only[q3,q2]
   ·linarith only[hw,w1,ie,av,w6,her,gr,bone,cm,uv,m1,m0,g5,j0,jetCost,bzero,q2]
  ·rcases costs53 mix hp with ⟨q3,j0⟩|⟨q3,j0,j9⟩|⟨q3,j0,j9⟩|⟨q3,j0⟩
   ·exfalso;linarith only[q3,q2]
   ·exfalso;linarith only[j0,q2]
   ·exfalso;linarith only[q3,q2]
   ·linarith only[hw,w1,ie,av,w6,her,gr,uv,cm,m1,bone,m0,j6,j0,jetCost,bzero,q2]
 ·intro k r e w a H G c b v i p T u z L xT yT yW yJ h lev hg ie hk hs hv hL hX cost mix jetCost jlog
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have w3:=h.pay.pos;have w4:=h.q.he.1;have w9:=h.q.hc;have m1:=h.q.hi;have m2:=h.q.hr;have m3:=h.q.ha;have m9:=h.b0;have x0:=h.so
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have rv:2*v≤r:=by have :=h.q.hv;have :=m2;by_cases t:v=1<;>[have :=hv t;skip]<;>omega
  have bzero : 0 ≤ max (T-2) 0 := le_max_right _ _
  have bone : T-2 ≤ max (T-2) 0 := le_max_left _ _
  rcases h.step hg with j2|j2
  ·obtain ⟨M,nu,lmu,xmu,nuq,eqn⟩:=commonBands73 (by decide) j2 cost mix jetCost (by decide) (by decide) (by decide)
   simp only[TSpec62,psiSpec,JSpec72,eSpec,Mode53.spec,gSpec45,pSpec45] at eqn
   rcases eqn with ⟨⟨wax0,wax1⟩,mixCell,jetCell⟩|⟨⟨wax0,wax1,wax2,wax3⟩,mixCell,jetCell⟩|⟨⟨wax0,wax1,wax2,wax3⟩,mixCell,jetCell⟩|⟨⟨wax0,wax1,wax2⟩,mixCell,jetCell⟩
   ·rcases nu with q3|q3
    ·have q1:=q3
     have q0:=q3
     obtain ⟨q6,q9⟩:=mixCell
     obtain ⟨q7,j1⟩:=jetCell
     linarith only[hk,w4,x0,m3,q3,w9,m9,ie,m1,w3,av,bone,wax0,wax1,q9,lmu,j1,bzero,hg]
    ·rcases nearDiv53 nuq with q1|⟨q1,q4⟩
     ·have q0:=q3
      have q6:=q3
      obtain ⟨q7,j1⟩:=mixCell
      obtain ⟨q8,f4⟩:=jetCell
      linarith only[x0,hk,m1,q3,w9,m9,ie,w3,uv,bone,wax0,wax1,j1,lmu,w4,f4,bzero,hg]
     ·have q0:=q3
      have q6:=q3
      obtain ⟨q7,j1⟩:=mixCell
      obtain ⟨q8,f4⟩:=jetCell
      exfalso;linarith only[q8,q4,hg]
   ·rcases nu with q3|q3
    ·have q1:=q3
     have q0:=q3
     obtain ⟨q6,q9,f2,g3⟩:=mixCell
     obtain ⟨q7,j1,f1,f6⟩:=jetCell
     linarith only[hk,w4,x0,m3,w9,m9,ie,m1,w3,av,bone,wax3,wax0,hg,g3,q0,f6,bzero,wax1]
    ·rcases nearDiv53 nuq with q1|⟨q1,q4⟩
     ·have q0:=q3
      have q6:=q3
      obtain ⟨q7,j1,f1,f6⟩:=mixCell
      obtain ⟨q8,f4,g4,g2⟩:=jetCell
      linarith only[x0,hk,m1,w9,m9,ie,w3,uv,bone,wax3,wax0,hg,f6,q6,w4,g2,bzero,wax1]
     ·have q0:=q3
      have q6:=q3
      obtain ⟨q7,j1,f1,f6⟩:=mixCell
      obtain ⟨q8,f4,g4,g2⟩:=jetCell
      exfalso;linarith only[q4,q8,hg]
   ·rcases nu with q3|q3
    ·have q1:=q3
     have q0:=q3
     obtain ⟨q6,q9,f2,g3⟩:=mixCell
     obtain ⟨q7,j1,f1,f6⟩:=jetCell
     linarith only[hk,w4,x0,m3,wax0,w9,m9,ie,m1,w3,av,bone,hg,q3,g3,lmu,f6,bzero,wax3]
    ·rcases nearDiv53 nuq with q1|⟨q1,q4⟩
     ·have q0:=q3
      have q6:=q3
      obtain ⟨q7,j1,f1,f6⟩:=mixCell
      obtain ⟨q8,f4,g4,g2⟩:=jetCell
      linarith only[x0,hk,m1,wax0,w9,m9,ie,w3,uv,bone,hg,q3,f6,lmu,w4,g2,bzero,wax3]
     ·have q0:=q3
      have q6:=q3
      obtain ⟨q7,j1,f1,f6⟩:=mixCell
      obtain ⟨q8,f4,g4,g2⟩:=jetCell
      exfalso;linarith only[q4,hg,q8]
   ·rcases nu with q3|q3
    ·have q1:=q3
     have q0:=q3
     obtain ⟨q6,q9,f2⟩:=mixCell
     obtain ⟨q7,j1,f1⟩:=jetCell
     linarith only[hk,re,x0,uk,q3,j2,m9,ie,m1,w3,av,bone,f1,cm,f2,lmu,m2,bzero,wax2]
    ·have q1:=q3
     have q0:=q3
     obtain ⟨q6,q9,f2⟩:=mixCell
     obtain ⟨q7,j1,f1⟩:=jetCell
     rcases splitGap53 h.modT (by decide) (0) with q8|q8
     ·rcases h.vCases with j4|⟨j4,f7,y5,o1,o9,t0⟩
      ·linarith only[h.q.hK,hk,w4,j4,j2,m1,w3,q8,f1,cm,f2,wax0,ur,bzero,wax2]
      ·have vr:=hv j4
       linarith only[x0,hk,uv,j2,m9,m1,ie,w3,j4,q8,f1,cm,f2,wax0,rv,bzero,wax2]
     ·linarith only[h.q.hK,hk,w4,q8,m1,j2,un,ie,w3,bone,f1,cm,f2,wax0,rv,wax2]
  ·obtain ⟨N,nu3,lmu3,xmu3,nuq3,rest3,eqn3⟩:=jetCost
   obtain ⟨R,nu2,lmu2,xmu2,nuq2,rest2,eqn2⟩:=mix
   obtain ⟨M,nu,lmu,xmu,nuq,rest,eqn⟩:=cost
   have y2:=rest2 (by omega)
   simp only[TSpec62,psiSpec] at y2
   have y3:=rest3 (by omega)
   simp only[JSpec72,eSpec] at y3
   have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   rcases nu3 with q3|q3
   ·rcases nu2 with q1|q1
    ·rcases nu with q0|q0
     ·linarith only[hk,w4,x0,m3,q3,m1,m9,ie,cm,w3,av,bone,y2,m2,y,lmu3,q0,y3,q1,bzero,j2]
     ·linarith only[cm,hk,q0,m3,q3,x0,m9,w4,ie,m1,bone,y,w3,m2,lmu3,y2,av,y3,q1,bzero,j2]
    ·rcases nu with q0|q0
     ·linarith only[cm,hk,q1,m3,q3,x0,m9,w4,ie,m1,bone,y2,w3,lmu3,m2,y,av,y3,q0,bzero,j2]
     ·linarith only[cm,hk,q1,uk,q3,x0,m9,re,ie,m1,bone,y2,w3,m2,y,q0,av,y3,lmu3,bzero,j2]
   ·rcases nearDiv53 nuq3 with q1|⟨q1,q4⟩
    ·rcases nu2 with q0|q0
     ·rcases nu with q6|q6
      ·linarith only[cm,hk,q3,m3,q0,x0,m9,w4,ie,m1,bone,q1,w3,lmu2,y,y2,q6,av,y3,bzero,j2]
      ·linarith only[cm,hk,q3,m3,q0,x0,m9,w4,ie,m1,bone,y,w3,q1,lmu2,y2,av,y3,q6,bzero,j2]
     ·rcases nu with q6|q6
      ·linarith only[cm,hk,q3,m3,q6,x0,m9,w4,ie,m1,bone,y2,w3,lmu,q1,y,av,y3,q0,bzero,j2]
      ·linarith only[x0,hk,m1,q3,ie,m9,cm,w3,uv,bone,y2,q1,y,lmu3,q6,w4,y3,q0,bzero,j2]
    ·rcases nu2 with q0|q0
     ·rcases nu with q6|q6
      ·linarith only[m2,w4,lmu2,m3,q0,m1,m9,ie,cm,w3,av,bone,x0,y,y2,q6,y3,hk,bzero,j2]
      ·linarith only[cm,m2,q6,m3,q0,x0,m9,w4,lmu2,m1,bone,ie,w3,y,y2,av,y3,hk,bzero,j2]
     ·rcases nu with q6|q6
      ·linarith only[cm,m2,q0,m3,q6,x0,m9,w4,lmu,m1,bone,ie,w3,y,y2,av,y3,hk,bzero,j2]
      ·rcases h.bucket hg with q7|⟨q7,j1⟩|⟨q7,j1⟩|⟨q7,j1⟩
       ·exfalso;linarith only[q7,j2]
       ·rcases splitGap53 h.modT (by decide) (0) with q8|q8
        ·rcases h.vCases with j4|⟨j4,f7,y5,o1,o9,t0⟩
         ·linarith only[uk,q1,w4,j4,hk,m2,m1,w3,q8,j1,y2,ur,y,q6,y3,q0,bzero,j2]
         ·have vr:=hv j4
          linarith only[x0,q1,uv,hk,m9,m1,ie,w3,j4,q8,j1,y2,rv,y,q6,y3,q0,bzero,j2]
        ·linarith only[h.q.hK,q1,h.q.hs,q8,m1,hk,un,ie,w3,bone,j1,y2,rv,y,q6,y3,q0,j2]
       ·rcases splitGap53 h.modT (by decide) (0) with q8|q8
        ·linarith only[x0,q1,m1,j1,m9,ie,w3,ur,q8,hk,y2,rv,y,q6,uv,y3,q0,bzero,q7]
        ·linarith only[h.q.hK,q1,h.q.hs,q8,m1,j1,un,ie,w3,bone,hk,y2,rv,y,q6,y3,q0,q7]
       ·linarith only[x0,q1,m1,j1,m9,w4,ie,w3,ur,bone,hk,y2,rv,y,q6,y3,q0,bzero,q7]
 ·intro k r e w a H G c b v i p T u z L xT yT yW yJ h lev hb0 high cost restY mainY restJ mainJ jlog _
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have w1:=h.pay.floor;have w3:=h.pay.pos;have w4:=h.q.he.1;have w6:=h.q.he.2;have w7:=h.q.hv.1;have w8:=h.q.hv.2;have w9:=h.q.hc;have m0:=h.q.hL;have m1:=h.q.hi;have m3:=h.q.ha;have m9:=h.b0;have x0:=h.so
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have hg:=high.hi
  have ie:=high.src
  have hw:r+1≤w:=high.hw
  obtain ⟨lm,la,lb⟩:=h.peak high
  have bzero : 0 ≤ max (T-2) 0 := le_max_right _ _
  have bone : T-2 ≤ max (T-2) 0 := le_max_left _ _
  obtain ⟨rest,hb2,hb3,one,se⟩:=cost
  rcases h.bucket hg with j2|⟨j2,f5⟩|⟨j2,f5⟩|⟨j2,f5⟩
  ·have oneAll:=mainBands73 (by decide) (one j2) (mainY j2) (mainJ j2)
   simp only[JSpec72,eSpec,TSpec62,psiSpec,Mode53.spec,gSpec45,pSpec45] at oneAll
   rcases oneAll with ⟨⟨wax0,wax1,wax2,wax3⟩,mixCell,jetCell⟩|⟨⟨wax0,wax1,wax2⟩,mixCell,jetCell⟩|⟨⟨wax0,wax1,wax2⟩,mixCell,jetCell⟩|⟨⟨wax0,wax1⟩,mixCell,jetCell⟩|⟨⟨wax0,wax1,wax2,wax3⟩,mixCell,jetCell⟩|⟨⟨wax0,wax1,wax2⟩,mixCell,jetCell⟩|⟨⟨wax0,wax1,wax2,_⟩,mixCell,jetCell⟩|⟨⟨wax0,wax1⟩,mixCell,jetCell⟩
   ·exfalso;linarith only[hw,high.eq,m9,w8,w7,x0,m3,wax0,hg]
   ·exfalso;linarith only[w7,m3,w8,wax0,m9,hw,x0,high.eq,hg]
   ·obtain ⟨q3,j0,j9⟩:=mixCell
    obtain ⟨q1,q4,j3⟩:=jetCell
    linarith only[hw,w7,bone,av,ie,x0,w9,m9,m3,hg,high.eq,w3,wax1,wax2,j9,j3,bzero,wax0]
   ·obtain ⟨q3,j0⟩:=mixCell
    obtain ⟨q1,q4⟩:=jetCell
    rcases splitGap53 h.modT (by decide) (0) with q0|q0
    ·rcases splitGap53 h.q.hp (by decide) (57) with q6|q6
     ·linarith only[q6,high.eq,ie,m9,x0,w9,m3,av,hg,w3,w7,q0,m0,wax1,j0,q4,bzero,wax0]
     ·rcases h.uCases with q7|⟨q7,j1,f1,f6,g9⟩
      ·rcases h.highCash64 high with ⟨q8,f4⟩|q8|⟨q8,f4,g4,g2⟩|⟨q8,f4,g4,g2⟩
       ·exfalso;linarith only[q8,q7,q0]
       ·linarith only[q6,high.eq,m1,q8,j2,wax0,w3,ie,q0,w4,m0,wax1,j0,q7,q4,bzero,cm]
       ·linarith only[wax0,f4,x0,ie,w9,m9,high.eq,hg,w3,q7,q0,m0,wax1,j0,w4,q4,bzero,m1]
       ·exfalso;linarith only[w8,high.eq,x0,w6,hw,m9,g4,hg,w7,wax0]
      ·rcases splitGap53 h.q.hp (by decide) (58) with q8|q8
       ·linarith only[hg,high.eq,q8,f1,uv,w9,m9,wax0,x0,ie,w7,q0,m0,wax1,j0,w3,q4,bzero]
       ·linarith only[q8,cm,x0,w4,j2,m9,wax0,uv,m1,j1,q0,m0,wax1,j0,w3,q4,bzero]
    ·rcases splitGap53 h.q.hp (by decide) (57) with q6|q6
     ·linarith only[q0,high.eq,bone,m9,x0,w9,m3,un,hg,w3,ie,q6,m0,wax1,j0,q4,av,wax0]
     ·rcases step53 k (70) with q7|q7
      ·linarith only[q6,bone,ie,x0,q7,j2,q0,w7,un,w3,m0,wax1,j0,m9,q4,cm,wax0]
      ·rcases h.vCases with q8|⟨q8,f4,g4,g2,y6,o5⟩
       ·linarith only[q0,q6,m1,wax0,j2,q8,w3,bone,un,w4,m0,wax1,j0,q7,q4,cm]
       ·exfalso;linarith only[q0,y6,un]
   ·obtain ⟨q3,j0,j9,f0⟩:=mixCell
    obtain ⟨q1,q4,j3,j7⟩:=jetCell
    rcases splitGap53 h.modT (by decide) (0) with q0|q0
    ·rcases step53 r (102) with q6|q6
     ·rcases splitGap53 h.q.hp (by decide) (50) with q7|q7
      ·exfalso;linarith only[m9,high.eq,w8,w7,m3,x0,q7,hg,w6,wax0]
      ·exfalso;linarith only[q6,q7,high.eq,m9,m3,w7,x0,hg,ie,wax0]
     ·rcases h.uCases with q7|⟨q7,j1,f1,f6,g9⟩
      ·rcases h.vCases with q8|⟨q8,f4,g4,g2,y6,o5⟩
       ·rcases splitGap53 h.q.hp (by decide) (51) with j4|j4
        ·linarith only[m1,w3,x0,q7,cm,j2,m9,q8,j4,q6,q0,wax1,wax3,f0,j7,bzero,wax0]
        ·rcases step53 k (77) with f3|f3
         ·linarith only[m9,w3,q7,f3,j2,x0,ie,cm,j4,q0,wax1,wax3,f0,w7,j7,bzero,wax0]
         ·linarith only[cm,j4,w3,q7,m1,j2,q8,w4,q0,wax1,wax3,f0,f3,j7,bzero,wax0]
       ·rcases splitGap53 h.q.hp (by decide) (51) with j4|j4
        ·exfalso;linarith only[w6,f4,j4,g2,hg,high.eq,wax0]
        ·linarith only[high.eq,w1,j4,uv,m1,j2,q8,ie,cm,q0,wax1,wax3,f0,f4,j7,bzero,wax0]
      ·rcases step53 k (77) with q8|q8
       ·rcases step53 e (0) with j4|j4
        ·exfalso;linarith only[x0,w7,hg,q8,j4,m9,f1,high.eq,ie,wax0]
        ·rcases splitGap53 h.q.hp (by decide) (51) with f3|f3
         ·exfalso;linarith only[x0,f3,w7,w6,hg,m9,f1,high.eq,w8,wax0]
         ·linarith only[x0,cm,j4,w7,q8,w3,j2,m9,f3,uv,q0,wax1,wax3,f0,j7,bzero,wax0]
       ·rcases h.fix with j4|⟨j4,f7,y5⟩
        ·exfalso;linarith only[j1,j4]
        ·rcases step53 r (104) with f3|f3
         ·exfalso;linarith only[f1,f3,high.eq,q8,hg,wax0]
         ·rcases splitGap53 h.q.hp (by decide) (52) with y0|y0
          ·linarith only[y5,f3,q8,high.eq,m1,cm,j2,y0,f7,uv,wax0,wax1,wax3,f0,bone,j7,q0]
          ·linarith only[y5,m1,high.eq,y0,ie,j2,w4,cm,uv,bone,wax1,wax3,f0,q8,j7,q0,wax0]
    ·rcases step53 r (102) with q6|q6
     ·rcases splitGap53 h.q.hp (by decide) (50) with q7|q7
      ·exfalso;linarith only[m9,high.eq,w8,m3,x0,hg,w6,q7,w7,wax0]
      ·exfalso;linarith only[q6,q7,high.eq,m9,m3,w7,hg,ie,x0,wax0]
     ·rcases h.vCases with q7|⟨q7,j1,f1,f6,g9,o3⟩
      ·rcases splitGap53 h.q.hp (by decide) (51) with q8|q8
       ·linarith only[m1,w3,un,x0,bone,j2,m9,q7,q8,q0,q6,wax1,wax3,f0,j7,cm,wax0]
       ·rcases step53 k (77) with j4|j4
        ·linarith only[m9,w3,un,j4,j2,x0,ie,bone,q0,q8,wax1,wax3,f0,w7,j7,cm,wax0]
        ·linarith only[cm,q8,w3,un,m1,j2,q7,bone,q0,w4,wax1,wax3,f0,j4,j7,wax0]
      ·exfalso;linarith only[un,q0,g9]
   ·obtain ⟨q3,j0,j9⟩:=mixCell
    obtain ⟨q1,q4,j3⟩:=jetCell
    rcases splitGap53 h.modT (by decide) (0) with q0|q0
    ·rcases step53 r (89) with q6|q6
     ·linarith only[w7,x0,q6,m3,high.eq,w9,m9,w3,hg,ie,av,q0,m0,wax2,j9,j3,bzero,wax0]
     ·rcases h.uCases with q7|⟨q7,j1,f1,f6,g9⟩
      ·rcases h.vCases with q8|⟨q8,f4,g4,g2,y6,o5⟩
       ·rcases step53 k (83) with j4|j4
        ·linarith only[ie,w3,w7,j4,j2,m9,cm,q6,x0,q7,q0,m0,wax2,j9,j3,bzero,wax0]
        ·linarith only[w4,m1,q6,q7,j2,q8,cm,w3,j4,q0,m0,wax2,j9,j3,bzero,wax0]
       ·linarith only[ie,high.eq,m1,x0,f4,w3,w9,q8,m9,hg,q7,q0,m0,wax2,j9,j3,bzero,wax0]
      ·rcases step53 r (91) with q8|q8
       ·linarith only[high.eq,x0,f1,w7,w9,q8,ie,hg,m9,um,q0,m0,wax2,j9,w3,j3,bzero,wax0]
       ·linarith only[q8,j1,x0,uv,j2,cm,m1,w4,m9,q0,m0,wax2,j9,w3,j3,bzero,wax0]
    ·rcases step53 r (89) with q6|q6
     ·linarith only[w7,x0,bone,m3,high.eq,w9,m9,w3,hg,q0,un,ie,m0,wax2,j9,j3,q6,wax0]
     ·rcases h.vCases with q7|⟨q7,j1,f1,f6,g9,o3⟩
      ·rcases step53 k (83) with q8|q8
       ·linarith only[ie,q0,bone,q8,j2,m9,cm,q6,x0,un,w3,m0,wax2,j9,j3,w7,wax0]
       ·linarith only[bone,m1,q6,q8,j2,q7,cm,q0,un,w3,m0,wax2,j9,j3,w4,wax0]
      ·exfalso;linarith only[q0,un,g9]
   ·rcases h.mains60 high with ⟨q3,j0⟩|⟨q3,j0,j9,f0⟩|⟨q3,j0,j9,f0⟩|⟨q3,j0,j9,f0,g0⟩|⟨q3,j0,j9,f0,g0⟩
    ·rcases h.cash67 with q1|⟨q1,q4⟩
     ·exfalso;linarith only[q3,q1]
     ·obtain ⟨q0,q5,j5,_⟩:=mixCell
      obtain ⟨q6,q9,f2,_⟩:=jetCell
      linarith only[j0,cm,high.eq,ie,bone,j2,lm,q4,high.w2,w4,av,wax1,wax2,j5,f2,m1,wax0]
    ·obtain ⟨q1,q4,j3,_⟩:=mixCell
     obtain ⟨q0,q5,j5,_⟩:=jetCell
     rcases splitGap53 h.q.hp (by decide) (42) with q6|q6
     ·linarith only[f0,av,w8,j0,lm,w9,hg,w6,q3,un,wax1,wax2,j3,q6,j5,bzero,wax0]
     ·rcases h.vCases with q7|⟨q7,j1,f1,f6,g9,o3⟩
      ·rcases step53 p (399) with q8|q8
       ·linarith only[f0,high.eq,q7,q8,ie,j2,j0,cm,q3,ut,wax1,wax2,j3,q6,j5,bzero,wax0]
       ·linarith only[high.eq,w4,q7,q6,j2,cm,q8,m1,q3,ut,wax1,wax2,j3,j0,j5,bzero,wax0]
      ·linarith only[f0,high.eq,high.w2,q7,m1,j2,ie,cm,uv,q3,wax1,wax2,j3,j1,j5,bzero,wax0]
    ·rcases h.vCases with q1|⟨q1,q4,j3,j7,f8,o0⟩
     ·obtain ⟨q0,q5,j5,_⟩:=mixCell
      obtain ⟨q6,q9,f2,_⟩:=jetCell
      linarith only[f0,cm,m3,lm,j2,m1,j0,q1,q3,ut,wax1,wax2,j5,high.eq,f2,bzero,wax0]
     ·exfalso;linarith only[m1,j9,high.w2,w6,q1,q4]
    ·obtain ⟨q1,q4,j3,_⟩:=mixCell
     obtain ⟨q0,q5,j5,_⟩:=jetCell
     linarith only[f0,m1,cm,high.eq,lm,j0,j2,w4,q3,ut,wax1,wax2,j3,ie,j5,bzero,wax0]
    ·obtain ⟨q1,q4,j3,_⟩:=mixCell
     obtain ⟨q0,q5,j5,_⟩:=jetCell
     linarith only[f0,w4,m1,j0,high.eq,j2,cm,lm,q3,ut,wax1,wax2,j3,ie,j5,bzero,wax0]
   ·rcases se j2 wax0 with ⟨eq7,y7⟩|ge8
    ·simp only at y7
     rcases h.mains60 high with ⟨q3,j0⟩|⟨q3,j0,j9,f0⟩|⟨q3,j0,j9,f0⟩|⟨q3,j0,j9,f0,g0⟩|⟨q3,j0,j9,f0,g0⟩
     ·rcases h.cash67 with q1|⟨q1,q4⟩
      ·exfalso;linarith only[q3,q1]
      ·obtain ⟨q0,q5⟩:=mixCell
       obtain ⟨q6,q9⟩:=jetCell
       linarith only[j0,cm,high.eq,ie,bone,j2,lm,q4,high.w2,w4,av,m0,y7,q5,q9,m1,wax0]
     ·obtain ⟨q1,q4⟩:=mixCell
      obtain ⟨q0,q5⟩:=jetCell
      linarith only[f0,high.eq,m1,j0,w4,j2,cm,ie,q3,ut,m0,y7,q4,high.w2,q5,bzero,wax0]
     ·rcases h.vCases with q1|⟨q1,q4,j3,j7,f8,o0⟩
      ·obtain ⟨q0,q5⟩:=mixCell
       obtain ⟨q6,q9⟩:=jetCell
       linarith only[f0,cm,m3,lm,j2,m1,j0,q1,q3,ut,m0,y7,q5,high.eq,q9,bzero,wax0]
      ·exfalso;linarith only[m1,j9,high.w2,w6,q1,q4]
     ·obtain ⟨q1,q4⟩:=mixCell
      obtain ⟨q0,q5⟩:=jetCell
      linarith only[f0,m1,w4,high.eq,lm,j2,j0,cm,q3,ut,m0,y7,q4,ie,q5,bzero,wax0]
     ·obtain ⟨q1,q4⟩:=mixCell
      obtain ⟨q0,q5⟩:=jetCell
      linarith only[f0,m1,cm,j0,w4,j2,high.eq,lm,q3,ut,m0,y7,q4,ie,q5,bzero,wax0]
    ·rcases h.mains60 high with ⟨q3,j0⟩|⟨q3,j0,j9,f0⟩|⟨q3,j0,j9,f0⟩|⟨q3,j0,j9,f0,g0⟩|⟨q3,j0,j9,f0,g0⟩
     ·rcases h.cash67 with q1|⟨q1,q4⟩
      ·exfalso;linarith only[q3,q1]
      ·obtain ⟨q0,q5⟩:=mixCell
       obtain ⟨q6,q9⟩:=jetCell
       linarith only[j0,cm,w4,ie,high.eq,j2,bone,q4,high.w2,lm,av,m0,wax1,q5,q9,m1,ge8]
     ·obtain ⟨q1,q4⟩:=mixCell
      obtain ⟨q0,q5⟩:=jetCell
      linarith only[f0,high.eq,ie,j0,w4,j2,cm,m1,high.w2,q3,ut,m0,wax1,q4,q5,bzero,ge8]
     ·rcases h.vCases with q1|⟨q1,q4,j3,j7,f8,o0⟩
      ·obtain ⟨q0,q5⟩:=mixCell
       obtain ⟨q6,q9⟩:=jetCell
       linarith only[f0,m1,cm,m3,j2,lm,j0,q1,q3,ut,m0,wax1,q5,high.eq,q9,bzero,ge8]
      ·exfalso;linarith only[high.w2,j9,m1,w6,q1,q4]
     ·obtain ⟨q1,q4⟩:=mixCell
      obtain ⟨q0,q5⟩:=jetCell
      linarith only[f0,lm,w4,high.eq,j0,j2,m1,cm,q3,ut,m0,wax1,q4,ie,q5,bzero,ge8]
     ·obtain ⟨q1,q4⟩:=mixCell
      obtain ⟨q0,q5⟩:=jetCell
      linarith only[f0,m1,cm,j0,w4,j2,high.eq,lm,q3,ut,m0,wax1,q4,ie,q5,bzero,ge8]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   have y3:=restJ (by omega)
   simp only[JSpec72,eSpec] at y3
   have y2:=restY (by omega)
   simp only[TSpec62,psiSpec] at y2
   rcases hb2 j2 with q3|⟨q3,j0⟩|q3
   ·linarith only[av,high.eq,w4,f5,m1,q3,m9,ie,x0,w3,bone,un,m0,y,y2,y3,bzero,j2]
   ·linarith only[x0,m1,av,f5,high.eq,w4,m9,w3,j2,ie,bone,un,j0,y,y2,y3,bzero,q3]
   ·rcases h.mains60 high with ⟨q1,q4⟩|⟨q1,q4,j3,j7⟩|⟨q1,q4,j3,j7⟩|⟨q1,q4,j3,j7,f8⟩|⟨q1,q4,j3,j7,f8⟩
    ·linarith only[q4,f5,m1,w1,w4,lm,high.w2,ie,j2,bone,av,m0,y,y2,y3,high.eq,q3]
    ·linarith only[j7,m1,f5,w4,high.eq,q4,j2,ie,q1,ut,m0,y,y2,high.w2,y3,bzero,q3]
    ·linarith only[j7,f5,j2,high.w5,high.w2,m1,ie,w6,q1,ut,m0,y,y2,high.eq,y3,bzero,q3]
    ·linarith only[j7,lm,m1,high.eq,q4,j2,f5,ie,w4,q1,ut,m0,y,y2,y3,bzero,q3]
    ·linarith only[j7,f5,w4,q4,ie,high.eq,j2,m1,lm,q1,ut,m0,y,y2,y3,bzero,q3]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   have y3:=restJ (by omega)
   simp only[JSpec72,eSpec] at y3
   have y2:=restY (by omega)
   simp only[TSpec62,psiSpec] at y2
   rcases hb3 j2 with q3|⟨q3,j0,j9⟩|q3
   ·linarith only[av,f5,w4,q3,m1,high.eq,m9,ie,x0,w3,bone,un,m0,y,y2,y3,bzero,j2]
   ·linarith only[w3,f5,m1,av,w4,high.eq,high.w2,m9,ie,j2,bone,x0,j0,y,y2,y3,bzero,m3]
   ·linarith only[q3,j2,m1,lm,ie,high.eq,w1,w4,cm,high.w2,av,bone,m0,y,y2,y3,bzero]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   have y3:=restJ (by omega)
   simp only[JSpec72,eSpec] at y3
   have y2:=restY (by omega)
   simp only[TSpec62,psiSpec] at y2
   linarith only[av,high.eq,w4,high.w2,f5,ie,m9,m1,x0,w3,bone,un,m0,y,y2,y3,bzero,j2]
end ProximityPrize.SubmissionBinaryLower.B6430Wall1R.Point39
end
section
namespace ProximityPrize.SubmissionBinaryLower
section
set_option maxHeartbeats 40000000
set_option maxRecDepth 8000
end
end ProximityPrize.SubmissionBinaryLower
namespace ProximityPrize.SubmissionBinaryLower.B6430Wall1R.Point39
set_option autoImplicit false
set_option maxHeartbeats 49000000
set_option maxRecDepth 7200
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
private theorem CJet73x10geFarG128Boost73psidx301a0n0Floor {k r w a G i xT H:ℤ}
  (m:(G=H → 4*(k-r+w)=H → 0≤xT) ∧ (k-r+w<0 → a+2*G≤k+2*w ∨ 2*G+r-i≤2*k+2*w)):
  0≤4*(k-r+w) ∨ a+2*G≤k+2*w ∨ 2*G+r-i≤2*k+2*w:=by
 by_cases n:k-r+w<0
 ·exact .inr (m.2 n)
 left
 omega
theorem G128Boost73psidx301a0n0Floor:JRulesB72 .d .psi 128 ⟨4380759006037805925190656,3725538405855895378951936,-4393844880418191679968768,1092831966709782497502136,2474708590331172504558664,-3567540557040955002060800,-546690805664305103535688,0,72733034972305213339531,0,83906193137450379509760,-586903131407931525861632,-1558885940592790902596528,108482316327304346280286,154997963412946725009458,23346259512036255381180,0⟩ 136672701416076275883922 24409549954218790555812:=by
 constructor
 ·intro k r e w a H c b v i p T u z L xT yT yW yJ h lev hb0 hz cost mix jetCost jzero hdz _
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have w3:=h.pay.pos;have w4:=h.q.he.1;have w6:=h.q.he.2;have w7:=h.q.hv.1;have w8:=h.q.hv.2;have w9:=h.q.hc;have m0:=h.q.hL;have m1:=h.q.hi;have m2:=h.q.hr;have m4:=h.q.hX;have m6:=h.limit;have m7:=h.cz;have m8:=h.bi;have m9:=h.b0;have x0:=h.so
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ez,ezr,erz,kz,kwz,az,ar⟩:=h.noG hz
  have bzero : 0 ≤ max (T-2) 0 := le_max_right _ _
  have bone : T-2 ≤ max (T-2) 0 := le_max_left _ _
  have cashZ : 128≤z ∨ 4*(k-r+w)≤ -3*128 ∨ (4*(k-r+w)= -2*128 ∧ 4*128≤yJ) ∨ (4*(k-r+w)= -128 ∧ 2*128≤yJ) ∨ 0≤4*(k-r+w):=by
    by_cases hz72:z=0
    ·have hh:=jzero rfl hz72
     clear * - hh hb0
     omega
    have hpz:=h.cz
    clear * - hpz hdz hz72
    omega
  change Zero45 _ _ _ _ _ at cost
  rcases cost with ⟨q2,j6,g5,y1⟩|⟨q2,j6⟩|⟨q2,j6⟩|⟨q2,j6⟩|⟨q2,j6⟩
  ·have mixZ:=pickZero73_0 (by decide) q2 mix
   try simp only[TSpec62,psiSpec] at mixZ
   rcases mixZ with ⟨q3,j0,j9,f0⟩|⟨q3,j0,j9,f0,g0⟩
   ·have jetCostZ:=pickZero73_0 (by decide) q2 jetCost
    try simp only[JSpec72,dSpec] at jetCostZ
    rcases jetCostZ with ⟨q1,q4,j3,j7⟩|⟨q1,q4,j3,j7,f8⟩
    ·rcases splitGap53 h.modT (by decide) (0) with q0|q0
     ·linarith only[q0,q2,re,erz,ezr,w9,m8,m1,w3,w7,m7,j6,g5,f0,j7,bzero]
     ·linarith only[q2,re,erz,ezr,w9,m8,m1,w3,bone,un,m7,j6,g5,f0,j7,q0]
    ·linarith only[bone,q2,re,erz,ezr,w9,m8,m1,w3,w7,j6,g5,f0,f8,bzero,j7]
   ·have jetCostZ:=pickZero73_0 (by decide) q2 jetCost
    try simp only[JSpec72,dSpec] at jetCostZ
    rcases jetCostZ with ⟨q1,q4,j3,j7⟩|⟨q1,q4,j3,j7,f8⟩
    ·linarith only[bone,q2,re,erz,ezr,w9,m8,m1,w3,w7,j6,g5,g0,j7,bzero,f0]
    ·linarith only[bone,q2,re,erz,ezr,w9,m8,m1,w3,w7,j6,g5,g0,f8,bzero,f0]
  ·rcases h.noGPay with q3|⟨q3,j0⟩|q3
   ·exfalso;linarith only[hz.hw,w4,az,q3,m9,w7,w8,x0,q2]
   ·rcases h.cash67 with q1|⟨q1,q4⟩
    ·exfalso;linarith only[q3,q1]
    ·have mixZ:=pickZero73_1 (by decide) q2 mix
     try simp only[TSpec62,psiSpec] at mixZ
     rcases mixZ with ⟨q0,q5⟩|⟨q0,q5,j5⟩
     ·have jetCostZ:=pickZero73_1 (by decide) q2 jetCost
      try simp only[JSpec72,dSpec] at jetCostZ
      rcases jetCostZ with ⟨q6,q9⟩|⟨q6,q9,f2⟩
      ·linarith only[j0,hz.hw,m2,az,q3,w9,bone,erz,q4,w7,av,m7,m0,m4,q5,q9,m8,q2]
      ·linarith only[q9,hz.hw,m2,az,q3,w9,bone,erz,q4,w7,av,j0,m0,m4,q5,f2,m8,q2]
     ·have jetCostZ:=pickZero73_1 (by decide) q2 jetCost
      try simp only[JSpec72,dSpec] at jetCostZ
      rcases jetCostZ with ⟨q6,q9⟩|⟨q6,q9,f2⟩
      ·linarith only[q5,hz.hw,m2,az,q3,w9,bone,erz,q4,w7,av,j0,m0,m4,j5,q9,m8,q2]
      ·linarith only[q5,hz.hw,m2,az,q3,w9,bone,erz,q4,w7,av,j0,m0,m4,j5,f2,m8,q2]
   ·have mixZ:=pickZero73_1 (by decide) q2 mix
    try simp only[TSpec62,psiSpec] at mixZ
    rcases mixZ with ⟨q1,q4⟩|⟨q1,q4,j3⟩
    ·rcases h.zeros60 with ⟨q0,q5⟩|⟨q0,q5⟩|⟨q0,q5,j5,j8⟩|⟨q0,q5,j5,j8⟩|⟨q0,q5,j5,j8⟩|⟨q0,q5,j5,j8⟩|⟨q0,q5,j5,j8⟩
     ·rcases h.cash67 with q6|⟨q6,q9⟩
      ·exfalso;linarith only[q0,q6]
      ·have jetCostZ:=pickZero73_1 (by decide) q2 jetCost
       try simp only[JSpec72,dSpec] at jetCostZ
       rcases jetCostZ with ⟨q7,j1⟩|⟨q7,j1,f1⟩
       ·linarith only[q5,hz.hw,q0,az,av,w9,m8,q9,erz,w7,m2,m7,m0,m4,q4,bone,j1,q2]
       ·linarith only[j1,hz.hw,q0,az,av,w9,m8,q9,erz,w7,m2,q5,m0,m4,q4,bone,f1,q2]
     ·have jetCostZ:=pickZero73_1 (by decide) q2 jetCost
      try simp only[JSpec72,dSpec] at jetCostZ
      rcases jetCostZ with ⟨q6,q9⟩|⟨q6,q9,f2⟩
      ·linarith only[q3,m6,ez,ezr,q0,w9,m8,q5,un,re,m7,m0,m4,q4,m1,q9,bzero,q2]
      ·linarith only[q9,m6,ez,ezr,q0,w9,m8,q5,un,re,q3,m0,m4,q4,m1,f2,bzero,q2]
     ·have jetCostZ:=pickZero73_1 (by decide) q2 jetCost
      try simp only[JSpec72,dSpec] at jetCostZ
      rcases jetCostZ with ⟨q6,q9⟩|⟨q6,q9,f2⟩
      ·rcases h.zero67plus with q7|q7|q7|q7|⟨q7,j1⟩|q7|q7|q7
       ·exfalso;linarith only[q7,q0]
       ·exfalso;linarith only[q7,q5]
       ·linarith only[j8,ezr,w7,erz,w9,m8,hz.hw,j5,q0,un,m7,m0,m4,q4,q7,q9,bzero,q2]
       ·linarith only[q7,erz,w8,w9,m8,hz.hw,m2,w4,q0,ut,m7,m0,m4,q4,m6,q9,bzero,q2]
       ·linarith only[q7,un,erz,w9,m8,ezr,m6,w8,q0,m2,m7,m0,m4,q4,w7,q9,bzero,q2]
       ·linarith only[q7,w8,w7,ezr,q0,w9,m8,erz,w4,j5,ut,m7,m0,m4,q4,q9,bzero,q2]
       ·linarith only[q7,m2,q0,w9,m8,w4,erz,w7,ezr,w8,m7,m0,m4,q4,m6,q9,bzero,q2]
       ·linarith only[q7,q0,m6,erz,w8,w9,m8,w4,w7,m2,m7,m0,m4,q4,ezr,q9,bzero,q2]
      ·linarith only[q9,erz,w7,w8,w9,m8,hz.hw,m6,q0,ut,j8,m0,m4,q4,m2,f2,bzero,q2]
     ·have jetCostZ:=pickZero73_1 (by decide) q2 jetCost
      try simp only[JSpec72,dSpec] at jetCostZ
      rcases jetCostZ with ⟨q6,q9⟩|⟨q6,q9,f2⟩
      ·rcases h.zero66 with q7|q7|q7|q7
       ·exfalso;linarith only[q7,q0]
       ·exfalso;linarith only[q5,q7]
       ·rcases h.zero67plus with q8|q8|q8|q8|⟨q8,f4⟩|q8|q8|q8
        ·exfalso;linarith only[q8,q0]
        ·exfalso;linarith only[q5,q8]
        ·rcases h.zero67 with j4|j4|j4|⟨j4,f7⟩|j4|j4|j4
         ·exfalso;linarith only[j4,q0]
         ·exfalso;linarith only[j4,q5]
         ·linarith only[j8,m2,w4,erz,w9,m8,ezr,j4,q0,w7,m7,m0,m4,q4,q8,q9,bzero,q2]
         ·linarith only[j8,f7,w4,m2,w9,m8,ezr,erz,q0,w7,m7,m0,m4,q4,q8,q9,bzero,q2]
         ·linarith only[j8,j4,w4,m2,w9,m8,ezr,erz,q0,w7,m7,m0,m4,q4,q8,q9,bzero,q2]
         ·linarith only[j4,m2,w4,erz,w9,m8,ezr,j8,q0,w7,m7,m0,m4,q4,q8,q9,bzero,q2]
         ·linarith only[j4,m2,j8,w4,w9,m8,ezr,erz,q0,w7,m7,m0,m4,q4,q8,q9,bzero,q2]
        ·linarith only[q8,erz,ez,m2,w4,w9,m8,w7,q0,ut,m7,m0,m4,q4,m6,q9,bzero,q2]
        ·linarith only[m6,f4,ut,m2,w9,m8,w4,erz,w7,q0,m7,m0,m4,q4,ez,q9,bzero,q2]
        ·linarith only[q8,w4,j8,w9,m8,q0,w8,erz,w7,ut,m7,m0,m4,q4,m2,q9,bzero,q2]
        ·linarith only[q8,erz,w8,w9,m8,w7,m6,w4,q0,ut,m7,m0,m4,q4,m2,q9,bzero,q2]
        ·linarith only[q8,w4,m6,erz,w9,m8,ut,w8,w7,q0,m7,m0,m4,q4,m2,q9,bzero,q2]
       ·linarith only[j8,q7,ez,erz,w9,m8,m1,q0,un,re,m7,m0,m4,q4,ezr,q9,bzero,q2]
      ·linarith only[q9,ezr,ez,erz,w9,m8,m1,q0,un,re,j8,m0,m4,q4,m6,f2,bzero,q2]
     ·have jetCostZ:=pickZero73_1 (by decide) q2 jetCost
      try simp only[JSpec72,dSpec] at jetCostZ
      rcases jetCostZ with ⟨q6,q9⟩|⟨q6,q9,f2⟩
      ·linarith only[j8,w8,w7,erz,w9,m8,j5,ez,q0,ut,m7,m0,m4,q4,m2,q9,bzero,q2]
      ·linarith only[q9,w8,w7,erz,w9,m8,j5,ez,q0,ut,j8,m0,m4,q4,m2,f2,bzero,q2]
     ·rcases h.alignedZero73 q0 q5 with ⟨q6,alignedPay⟩|⟨⟨q6,q9⟩,alignedPay⟩|⟨q6,alignedPay⟩|⟨q6,alignedPay⟩|⟨q6,alignedPay⟩
      ·have jetCostZ:=pickZero73_1 (by decide) q2 jetCost
       try simp only[JSpec72,dSpec] at jetCostZ
       rcases jetCostZ with ⟨q7,j1⟩|⟨q7,j1,f1⟩
       ·rcases alignedPay with q8|q8
        ·linarith only[j8,m2,q0,w4,w9,m8,hz.hw,q6,ut,erz,m7,m0,m4,q4,q8,j1,bzero,q2]
        ·linarith only[m6,q8,ez,erz,w7,w9,m8,m2,q0,ut,m7,m0,m4,q4,w4,j1,bzero,q2]
       ·linarith only[j1,w7,ez,w9,m8,m2,q6,erz,q0,ut,m6,m0,m4,q4,w4,f1,bzero,q2]
      ·have jetCostZ:=pickZero73_1 (by decide) q2 jetCost
       try simp only[JSpec72,dSpec] at jetCostZ
       rcases jetCostZ with ⟨q7,j1⟩|⟨q7,j1,f1⟩
       ·rcases alignedPay with q8|⟨q8,f4⟩
        ·linarith only[q9,erz,q6,w4,w9,m8,m2,ezr,q0,w7,m7,m0,m4,q4,q8,j1,bzero,q2]
        ·linarith only[f4,erz,m2,w4,w9,m8,m6,ezr,q0,w7,m7,m0,m4,q4,w8,j1,bzero,q2]
       ·linarith only[j1,q9,erz,m2,w4,w9,m8,m6,ezr,q0,w7,m0,m4,q4,w8,f1,bzero,q2]
      ·have jetCostZ:=pickZero73_1 (by decide) q2 jetCost
       try simp only[JSpec72,dSpec] at jetCostZ
       rcases jetCostZ with ⟨q7,j1⟩|⟨q7,j1,f1⟩
       ·linarith only[j8,q6,w7,hz.hw,w9,m8,erz,m2,q0,ut,m7,m0,m4,q4,w8,j1,bzero,q2]
       ·linarith only[j1,q6,w7,hz.hw,w9,m8,erz,m2,q0,ut,j8,m0,m4,q4,w8,f1,bzero,q2]
      ·have jetCostZ:=pickZero73_1 (by decide) q2 jetCost
       try simp only[JSpec72,dSpec] at jetCostZ
       rcases jetCostZ with ⟨q7,j1⟩|⟨q7,j1,f1⟩
       ·rcases alignedPay with q8|q8
        ·linarith only[q6,m2,w4,erz,w9,m8,ezr,j8,q0,w7,m7,m0,m4,q4,q8,j1,bzero,q2]
        ·linarith only[q8,m2,hz.hw,w8,w9,m8,erz,m6,q0,ut,m7,m0,m4,q4,w7,j1,bzero,q2]
       ·linarith only[j1,m2,hz.hw,w8,w9,m8,erz,m6,q0,ut,q6,m0,m4,q4,w7,f1,bzero,q2]
      ·have jetCostZ:=pickZero73_1 (by decide) q2 jetCost
       try simp only[JSpec72,dSpec] at jetCostZ
       rcases jetCostZ with ⟨q7,j1⟩|⟨q7,j1,f1⟩
       ·rcases alignedPay with q8|q8
        ·linarith only[q6,m2,w4,erz,w9,m8,ezr,j8,q0,w7,m7,m0,m4,q4,q8,j1,bzero,q2]
        ·linarith only[q8,m2,hz.hw,erz,w9,m8,m6,w8,q0,ut,m7,m0,m4,q4,w7,j1,bzero,q2]
       ·linarith only[j1,m2,hz.hw,w8,w9,m8,erz,m6,q0,ut,q6,m0,m4,q4,w7,f1,bzero,q2]
     ·have jetCostZ:=pickZero73_1 (by decide) q2 jetCost
      try simp only[JSpec72,dSpec] at jetCostZ
      rcases jetCostZ with ⟨q6,q9⟩|⟨q6,q9,f2⟩
      ·rcases h.alignedZero73 q0 q5 with ⟨q7,alignedPay⟩|⟨⟨q7,j1⟩,alignedPay⟩|⟨q7,alignedPay⟩|⟨q7,alignedPay⟩|⟨q7,alignedPay⟩
       ·rcases alignedPay with q8|q8
        ·linarith only[j8,m2,q0,w4,w9,m8,hz.hw,q7,ut,erz,m7,m0,m4,q4,q8,q9,bzero,q2]
        ·linarith only[m6,q8,ez,erz,w7,w9,m8,m2,q0,ut,m7,m0,m4,q4,w4,q9,bzero,q2]
       ·rcases alignedPay with q8|⟨q8,f4⟩
        ·linarith only[j8,j1,m2,w4,w9,m8,ezr,erz,q0,w7,m7,m0,m4,q4,q8,q9,bzero,q2]
        ·linarith only[f4,w4,m2,m6,w9,m8,ezr,erz,q0,w7,m7,m0,m4,q4,w8,q9,bzero,q2]
       ·linarith only[j8,q7,w7,hz.hw,w9,m8,erz,w8,q0,ut,m7,m0,m4,q4,m2,q9,bzero,q2]
       ·rcases alignedPay with q8|q8
        ·linarith only[q7,erz,w4,m2,w9,m8,ezr,j8,q0,w7,m7,m0,m4,q4,q8,q9,bzero,q2]
        ·linarith only[q8,w8,w7,hz.hw,w9,m8,erz,m6,q0,ut,m7,m0,m4,q4,m2,q9,bzero,q2]
       ·rcases alignedPay with q8|q8
        ·linarith only[q7,erz,w4,m2,w9,m8,ezr,j8,q0,w7,m7,m0,m4,q4,q8,q9,bzero,q2]
        ·linarith only[q8,w8,m2,hz.hw,w9,m8,erz,m6,q0,ut,m7,m0,m4,q4,w7,q9,bzero,q2]
      ·linarith only[q9,q3,ez,m1,w9,m8,ezr,q0,un,w6,j8,m0,m4,q4,m6,f2,bzero,q2]
    ·have jetCostZ:=pickZero73_1 (by decide) q2 jetCost
     try simp only[JSpec72,dSpec] at jetCostZ
     rcases jetCostZ with ⟨q0,q5⟩|⟨q0,q5,j5⟩
     ·linarith only[q4,m2,ez,az,hz.hw,w9,m8,erz,w7,bone,q3,m0,m4,j3,ezr,q5,bzero,q2]
     ·linarith only[q4,m2,ez,az,hz.hw,w9,m8,erz,w7,bone,q3,m0,m4,j3,ezr,j5,bzero,q2]
  ·rcases h.noGPay with q3|⟨q3,j0⟩|q3
   ·exfalso;linarith only[x0,hz.hw,w4,az,q3,m9,w7,w8,q2]
   ·rcases h.cash67 with q1|⟨q1,q4⟩
    ·exfalso;linarith only[q3,q1]
    ·have mixZ:=pickZero73_2 (by decide) q2 mix
     try simp only[TSpec62,psiSpec] at mixZ
     rcases mixZ with ⟨q0,q5⟩
     ·have jetCostZ:=pickZero73_2 (by decide) q2 jetCost
      try simp only[JSpec72,dSpec] at jetCostZ
      rcases jetCostZ with ⟨q6,q9⟩
      ·linarith only[j0,hz.hw,m2,az,q3,w9,bone,erz,q4,w7,av,m7,m0,m4,q5,q9,m8,q2]
   ·have mixZ:=pickZero73_2 (by decide) q2 mix
    try simp only[TSpec62,psiSpec] at mixZ
    rcases mixZ with ⟨q1,q4⟩
    ·rcases h.zeros60 with ⟨q0,q5⟩|⟨q0,q5⟩|⟨q0,q5,j5,j8⟩|⟨q0,q5,j5,j8⟩|⟨q0,q5,j5,j8⟩|⟨q0,q5,j5,j8⟩|⟨q0,q5,j5,j8⟩
     ·rcases h.cash67 with q6|⟨q6,q9⟩
      ·exfalso;linarith only[q0,q6]
      ·have jetCostZ:=pickZero73_2 (by decide) q2 jetCost
       try simp only[JSpec72,dSpec] at jetCostZ
       rcases jetCostZ with ⟨q7,j1⟩
       ·linarith only[q5,hz.hw,bone,az,av,w9,m8,q9,erz,q0,m2,m7,m0,m4,q4,w7,j1,q2]
     ·have jetCostZ:=pickZero73_2 (by decide) q2 jetCost
      try simp only[JSpec72,dSpec] at jetCostZ
      rcases jetCostZ with ⟨q6,q9⟩
      ·linarith only[q3,m6,ez,ezr,q0,w9,m8,q5,un,re,m7,m0,m4,q4,m1,q9,bzero,q2]
     ·have jetCostZ:=pickZero73_2 (by decide) q2 jetCost
      try simp only[JSpec72,dSpec] at jetCostZ
      rcases jetCostZ with ⟨q6,q9⟩
      ·linarith only[j8,erz,w7,w8,w9,m8,hz.hw,m6,q0,ut,m7,m0,m4,q4,m2,q9,bzero,q2]
     ·have jetCostZ:=pickZero73_2 (by decide) q2 jetCost
      try simp only[JSpec72,dSpec] at jetCostZ
      rcases jetCostZ with ⟨q6,q9⟩
      ·linarith only[j8,ezr,ez,erz,w9,m8,m1,q0,un,re,m7,m0,m4,q4,m6,q9,bzero,q2]
     ·have jetCostZ:=pickZero73_2 (by decide) q2 jetCost
      try simp only[JSpec72,dSpec] at jetCostZ
      rcases jetCostZ with ⟨q6,q9⟩
      ·linarith only[j8,w8,w7,erz,w9,m8,j5,ez,q0,ut,m7,m0,m4,q4,m2,q9,bzero,q2]
     ·have jetCostZ:=pickZero73_2 (by decide) q2 jetCost
      try simp only[JSpec72,dSpec] at jetCostZ
      rcases jetCostZ with ⟨q6,q9⟩
      ·linarith only[j8,q3,ez,m1,w9,m8,ezr,q0,un,w6,m7,m0,m4,q4,m6,q9,bzero,q2]
     ·have jetCostZ:=pickZero73_2 (by decide) q2 jetCost
      try simp only[JSpec72,dSpec] at jetCostZ
      rcases jetCostZ with ⟨q6,q9⟩
      ·linarith only[j8,q3,ez,m1,w9,m8,ezr,q0,un,w6,m7,m0,m4,q4,m6,q9,bzero,q2]
  ·rcases h.noGPay with q3|⟨q3,j0⟩|q3
   ·exfalso;linarith only[x0,hz.hw,w4,az,q3,m9,w7,w8,q2]
   ·rcases h.cash67 with q1|⟨q1,q4⟩
    ·exfalso;linarith only[q3,q1]
    ·have mixZ:=pickZero73_3 (by decide) q2 mix
     try simp only[TSpec62,psiSpec] at mixZ
     rcases mixZ with ⟨q0,q5⟩
     ·have jetCostZ:=pickZero73_3 (by decide) q2 jetCost
      try simp only[JSpec72,dSpec] at jetCostZ
      rcases jetCostZ with ⟨q6,q9⟩
      ·linarith only[j0,hz.hw,m2,az,q3,w9,m8,bone,q4,w7,av,m7,m0,m4,q5,q9,erz,q2]
   ·have mixZ:=pickZero73_3 (by decide) q2 mix
    try simp only[TSpec62,psiSpec] at mixZ
    rcases mixZ with ⟨q1,q4⟩
    ·rcases h.zeros60 with ⟨q0,q5⟩|⟨q0,q5⟩|⟨q0,q5,j5,j8⟩|⟨q0,q5,j5,j8⟩|⟨q0,q5,j5,j8⟩|⟨q0,q5,j5,j8⟩|⟨q0,q5,j5,j8⟩
     ·rcases h.cash67 with q6|⟨q6,q9⟩
      ·exfalso;linarith only[q0,q6]
      ·have jetCostZ:=pickZero73_3 (by decide) q2 jetCost
       try simp only[JSpec72,dSpec] at jetCostZ
       rcases jetCostZ with ⟨q7,j1⟩
       ·linarith only[q5,hz.hw,q0,az,w7,w9,m8,q9,erz,m2,av,m7,m0,m4,q4,bone,j1,q2]
     ·have jetCostZ:=pickZero73_3 (by decide) q2 jetCost
      try simp only[JSpec72,dSpec] at jetCostZ
      rcases jetCostZ with ⟨q6,q9⟩
      ·linarith only[q3,m6,ez,ezr,q0,w9,m8,q5,un,re,m7,m0,m4,q4,m1,q9,bzero,q2]
     ·have jetCostZ:=pickZero73_3 (by decide) q2 jetCost
      try simp only[JSpec72,dSpec] at jetCostZ
      rcases jetCostZ with ⟨q6,q9⟩
      ·linarith only[j8,erz,w7,w8,w9,m8,hz.hw,m6,q0,ut,m7,m0,m4,q4,m2,q9,bzero,q2]
     ·have jetCostZ:=pickZero73_3 (by decide) q2 jetCost
      try simp only[JSpec72,dSpec] at jetCostZ
      rcases jetCostZ with ⟨q6,q9⟩
      ·linarith only[j8,ezr,ez,erz,w9,m8,m1,q0,un,re,m7,m0,m4,q4,m6,q9,bzero,q2]
     ·have jetCostZ:=pickZero73_3 (by decide) q2 jetCost
      try simp only[JSpec72,dSpec] at jetCostZ
      rcases jetCostZ with ⟨q6,q9⟩
      ·linarith only[j8,w8,w7,erz,w9,m8,j5,ez,q0,ut,m7,m0,m4,q4,m2,q9,bzero,q2]
     ·have jetCostZ:=pickZero73_3 (by decide) q2 jetCost
      try simp only[JSpec72,dSpec] at jetCostZ
      rcases jetCostZ with ⟨q6,q9⟩
      ·linarith only[j8,q3,ez,m1,w9,m8,ezr,q0,un,w6,m7,m0,m4,q4,m6,q9,bzero,q2]
     ·have jetCostZ:=pickZero73_3 (by decide) q2 jetCost
      try simp only[JSpec72,dSpec] at jetCostZ
      rcases jetCostZ with ⟨q6,q9⟩
      ·linarith only[j8,q3,ez,m1,w9,m8,ezr,q0,un,w6,m7,m0,m4,q4,m6,q9,bzero,q2]
  ·rcases cashZ with q3|q3|⟨q3,j0⟩|⟨q3,j0⟩|q3
   ·have mixZ:=pickZero73_4 (by decide) q2 mix
    try simp only[TSpec62,psiSpec] at mixZ
    rcases mixZ with ⟨q1,q4,j3⟩|⟨q1,q4,j3⟩|⟨q1,q4⟩
    ·have jetCostZ:=pickZero73_4 (by decide) q2 jetCost
     try simp only[JSpec72,dSpec] at jetCostZ
     rcases jetCostZ with ⟨q0,q5,j5⟩|⟨q0,q5,j5⟩|⟨q0,q5⟩
     ·linarith only[q3,ez,kwz,w9,m8,m1,uk,w3,uv,bone,m0,q4,j3,kz,j5,bzero,q2]
     ·linarith only[q3,ez,kwz,w9,m8,m1,uk,w3,uv,bone,m0,q4,j3,kz,j5,bzero,q2]
     ·exfalso;linarith only[q1,q0]
    ·have jetCostZ:=pickZero73_4 (by decide) q2 jetCost
     try simp only[JSpec72,dSpec] at jetCostZ
     rcases jetCostZ with ⟨q0,q5,j5⟩|⟨q0,q5,j5⟩|⟨q0,q5⟩
     ·linarith only[q3,ez,kwz,w9,m8,m1,uk,w3,uv,bone,m0,q5,j3,kz,j5,bzero,q2]
     ·linarith only[q3,ez,kwz,w9,m8,m1,uk,w3,uv,bone,m0,m4,j3,kz,j5,bzero,q2]
     ·exfalso;linarith only[q1,q0]
    ·have jetCostZ:=pickZero73_4 (by decide) q2 jetCost
     try simp only[JSpec72,dSpec] at jetCostZ
     rcases jetCostZ with ⟨q0,q5,j5⟩|⟨q0,q5,j5⟩|⟨q0,q5⟩
     ·exfalso;linarith only[q0,q1]
     ·exfalso;linarith only[q0,q1]
     ·rcases h.vCases with q6|⟨q6,q9,f2,g3,g8,y4⟩
      ·rcases h.fix with q7|⟨q7,j1,f1⟩
       ·rcases splitGap53 h.q.hp (by decide) (31) with q8|q8
        ·exfalso;linarith only[kwz,q8,w7,ez,q1]
        ·rcases splitMultiple53 hb0 (by decide) (-3) with j4|j4
         ·linarith only[w6,q3,ut,w9,m8,m1,h.q.hK,w3,q7,q6,kwz,m0,m4,q4,q5,bzero,j4]
         ·rcases h.zeros60 with ⟨f3,g6⟩|⟨f3,g6⟩|⟨f3,g6,y8,y9⟩|⟨f3,g6,y8,y9⟩|⟨f3,g6,y8,y9⟩|⟨f3,g6,y8,y9⟩|⟨f3,g6,y8,y9⟩
          ·exfalso;linarith only[f3,q7]
          ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (0) with y0|y0
           ·rcases step53 r (64) with f9|f9
            ·linarith only[q7,f9,q3,q6,w9,m8,m1,w3,h.q.hK,ut,q8,m0,m4,q4,q5,bzero]
            ·linarith only[q6,w6,q3,ay,w9,m8,g6,m1,w3,q7,ut,f9,m0,m4,q4,y0,q5,bzero,j4]
           ·rcases step53 k (0) with f9|f9
            ·linarith only[x0,f9,q3,w7,w9,m9,q8,ez,w3,q7,ut,m0,m4,q4,q5,bzero,j4]
            ·linarith only[q6,ez,q3,m1,w9,m8,f9,w3,q7,ut,q8,m0,m4,q4,q5,bzero]
          ·linarith only[ez,m1,x0,q3,w9,m9,y8,h.pay.floor,q7,ut,g6,m0,m4,q4,w6,q5,bzero,q1]
          ·linarith only[y9,ez,x0,q3,w9,m9,y8,m1,q7,ut,g6,m0,m4,q4,w6,q5,bzero,q1]
          ·linarith only[ez,m1,x0,q3,w9,m9,y8,h.pay.floor,q7,ut,g6,m0,m4,q4,w6,q5,bzero,q1]
          ·linarith only[w6,q6,x0,q3,w9,m9,y9,y8,q7,ut,g6,m0,m4,q4,m1,q5,bzero,q1]
          ·linarith only[w6,ez,x0,q3,w9,m9,y9,y8,q7,ut,g6,m0,m4,q4,m1,q5,bzero,q1]
       ·rcases h.uCases with q8|⟨q8,f4,g4,g2,y6⟩
        ·rcases splitGap53 h.q.hp (by decide) (31) with j4|j4
         ·exfalso;linarith only[kwz,w7,j4,ez,q1]
         ·rcases splitGap53 h.modT (by decide) (0) with f3|f3
          ·exfalso;linarith only[q7,q8,f3]
          ·linarith only[f3,un,h.q.hK,q3,q6,w9,m8,m1,w3,bone,j4,m0,m4,q4,w6,q5]
        ·rcases h.cash67 with j4|⟨j4,f7⟩
         ·exfalso;linarith only[q7,j4]
         ·rcases splitGap53 h.q.hp (by decide) (31) with f3|f3
          ·exfalso;linarith only[kwz,w7,ez,f3,q1]
          ·linarith only[w6,f7,f3,q3,m1,w9,m8,y6,bone,av,q6,m0,m4,q4,q8,q5,bzero,q1]
      ·obtain ⟨ve,vr,vw,_⟩:=hz.hv q6
       rcases h.neg hz with q7|⟨q7,j1⟩
       ·linarith only[q7,ez,q3,m1,w9,m9,x0,w3,uv,g8,m0,m4,q4,q6,q5,bzero,q1]
       ·linarith only[uv,ez,q3,m1,w9,m8,kz,j1,w3,q6,g8,m0,m4,q4,q5,bzero,q1]
   ·have mixZ:=pickZero73_4 (by decide) q2 mix
    try simp only[TSpec62,psiSpec] at mixZ
    rcases mixZ with ⟨q1,q4,j3⟩|⟨q1,q4,j3⟩|⟨q1,q4⟩
    ·exfalso;linarith only[q1,q3]
    ·exfalso;linarith only[q1,q3]
    ·have jetCostZ:=pickZero73_4 (by decide) q2 jetCost
     try simp only[JSpec72,dSpec] at jetCostZ
     rcases jetCostZ with ⟨q0,q5,j5⟩|⟨q0,q5,j5⟩|⟨q0,q5⟩
     ·exfalso;linarith only[q0,q3]
     ·exfalso;linarith only[q0,q3]
     ·linarith only[ez,kwz,w9,m8,m1,uk,w3,uv,bone,m7,m0,m4,q4,kz,q5,bzero,q3]
   ·have mixZ:=pickZero73_4 (by decide) q2 mix
    try simp only[TSpec62,psiSpec] at mixZ
    rcases mixZ with ⟨q1,q4,j3⟩|⟨q1,q4,j3⟩|⟨q1,q4⟩
    ·exfalso;linarith only[q1,q3]
    ·exfalso;linarith only[q1,q3]
    ·rcases h.vCases with q0|⟨q0,q5,j5,j8,g1,g7⟩
     ·linarith only[w6,kwz,bone,w9,m8,m1,uk,w3,q0,m7,m0,m4,q4,um,q3,bzero,j0]
     ·obtain ⟨ve,vr,vw,_⟩:=hz.hv q0
      linarith only[g1,ez,kwz,m1,w9,m8,kz,w3,uv,m7,m0,m4,q4,q0,q3,bzero,j0]
   ·have mixZ:=pickZero73_4 (by decide) q2 mix
    try simp only[TSpec62,psiSpec] at mixZ
    rcases mixZ with ⟨q1,q4,j3⟩|⟨q1,q4,j3⟩|⟨q1,q4⟩
    ·linarith only[ez,kwz,w9,m8,m1,uk,w3,uv,bone,m7,m0,q4,j3,kz,q2,bzero,j0]
    ·linarith only[q4,ez,kwz,w9,m8,m1,uk,w3,uv,bone,m0,m4,j3,kz,q2,bzero,j0]
    ·exfalso;linarith only[q3,q1]
   ·exfalso;linarith only[q3,q2]
 ·intro k r e w a H G c b v i p T u z L xT yT yW yJ h lev hb0 hg ie hw hf hp cost mix jetCost
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have w1:=h.pay.floor;have w3:=h.pay.pos;have w6:=h.q.he.2;have w7:=h.q.hv.1;have w8:=h.q.hv.2;have w9:=h.q.hc;have m0:=h.q.hL;have m1:=h.q.hi;have m4:=h.q.hX;have m7:=h.cz;have m8:=h.bi;have m9:=h.b0;have x0:=h.so
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ef,gr,her,lf⟩:=h.outside hg hw hf
  have bzero : 0 ≤ max (T-2) 0 := le_max_right _ _
  have bone : T-2 ≤ max (T-2) 0 := le_max_left _ _
  simp only[JSpec72,dSpec] at jetCost
  simp only[TSpec62,psiSpec] at mix
  obtain ⟨cost,more⟩:=cost
  rcases cost with ⟨q2,j6⟩|⟨q2,j6⟩|⟨q2,j6,g5⟩|⟨q2,j6,g5⟩|⟨q2,j6⟩
  ·rcases hf with q3|q3
   ·rcases CJet73x10geFarG128Boost73psidx301a0n0Floor more with q1|q1|q1
    ·rcases costs53 mix hp with ⟨q0,q5⟩|⟨q0,q5,j5⟩|⟨q0,q5,j5⟩|⟨q0,q5⟩
     ·linarith only[x0,q1,w6,m1,w8,w9,m8,q3,w3,uv,bone,m7,m0,m4,q5,jetCost,bzero,hg]
     ·linarith only[x0,q2,w6,m1,w8,w9,m8,q3,w3,uv,bone,m7,m0,m4,j5,jetCost,bzero,hg]
     ·exfalso;linarith only[q2,q0]
     ·exfalso;linarith only[q2,q0]
    ·rcases costs53 mix hp with ⟨q0,q5⟩|⟨q0,q5,j5⟩|⟨q0,q5,j5⟩|⟨q0,q5⟩
     ·linarith only[q1,x0,q3,m1,w8,w9,m9,w6,w3,uv,bone,m7,m0,m4,q5,av,jetCost,bzero,hg]
     ·linarith only[x0,q2,w6,q3,m1,w8,w9,m8,w3,uv,bone,m7,m0,m4,j5,jetCost,bzero,hg]
     ·exfalso;linarith only[q2,q0]
     ·exfalso;linarith only[q2,q0]
    ·rcases costs53 mix hp with ⟨q0,q5⟩|⟨q0,q5,j5⟩|⟨q0,q5,j5⟩|⟨q0,q5⟩
     ·linarith only[x0,q1,w6,m1,w8,w9,m8,q3,w3,uv,bone,m7,m0,m4,q5,jetCost,bzero,hg]
     ·linarith only[x0,q2,w6,m1,w8,w9,m8,q1,w3,uv,bone,m7,m0,m4,j5,jetCost,bzero,hg]
     ·exfalso;linarith only[q2,q0]
     ·exfalso;linarith only[q2,q0]
   ·rcases costs53 mix hp with ⟨q1,q4⟩|⟨q1,q4,j3⟩|⟨q1,q4,j3⟩|⟨q1,q4⟩
    ·linarith only[q2,q3,w6,x0,h.q.ha,w9,m9,m1,w7,w3,av,bone,m7,m0,m4,q4,jetCost,bzero,hg]
    ·linarith only[x0,q2,w6,w7,m1,w9,m9,av,q3,w3,bone,un,m7,m0,m4,j3,jetCost,bzero,hg]
    ·exfalso;linarith only[q2,q1]
    ·exfalso;linarith only[q2,q1]
  ·rcases hf with q3|q3
   ·rcases costs53 mix hp with ⟨q1,q4⟩|⟨q1,q4,j3⟩|⟨q1,q4,j3⟩|⟨q1,q4⟩
    ·exfalso;linarith only[q2,q1]
    ·linarith only[x0,q2,w8,m1,w9,m8,w6,q3,w3,uv,bone,m7,m0,m4,j3,jetCost,bzero,hg]
    ·exfalso;linarith only[q2,q1]
    ·exfalso;linarith only[q2,q1]
   ·rcases costs53 mix hp with ⟨q1,q4⟩|⟨q1,q4,j3⟩|⟨q1,q4,j3⟩|⟨q1,q4⟩
    ·exfalso;linarith only[q2,q1]
    ·linarith only[x0,q2,w6,w7,m1,w9,m9,av,q3,w3,bone,un,m7,m0,m4,j3,jetCost,bzero,hg]
    ·exfalso;linarith only[q2,q1]
    ·exfalso;linarith only[q2,q1]
  ·rcases hf with q3|q3
   ·rcases id hp with q1|⟨q1,q4⟩|q1
    ·exfalso;linarith only[q1,q2]
    ·rcases costs53 mix hp with ⟨q0,q5⟩|⟨q0,q5,j5⟩|⟨q0,q5,j5⟩|⟨q0,q5⟩
     ·exfalso;linarith only[q0,q2]
     ·exfalso;linarith only[q5,q2]
     ·linarith only[w3,x0,q3,w6,m1,w9,m8,hg,w8,uv,bone,m7,q4,m4,j5,jetCost,bzero,q1]
     ·exfalso;linarith only[q1,q0]
    ·rcases costs53 mix hp with ⟨q0,q5⟩|⟨q0,q5,j5⟩|⟨q0,q5,j5⟩|⟨q0,q5⟩
     ·exfalso;linarith only[q0,q1]
     ·exfalso;linarith only[q5,q1]
     ·exfalso;linarith only[q0,q1]
     ·linarith only[w3,x0,q3,w6,m1,w9,m8,hg,w8,uv,bone,m7,m0,m4,q5,jetCost,bzero,j6]
   ·rcases id hp with q1|⟨q1,q4⟩|q1
    ·exfalso;linarith only[q1,q2]
    ·rcases costs53 mix hp with ⟨q0,q5⟩|⟨q0,q5,j5⟩|⟨q0,q5,j5⟩|⟨q0,q5⟩
     ·exfalso;linarith only[q0,q2]
     ·exfalso;linarith only[q5,q2]
     ·rcases h.vCases with q6|⟨q6,q9,f2,g3,g8,y4⟩
      ·rcases h.bucket hg with q7|⟨q7,j1⟩|⟨q7,j1⟩|⟨q7,j1⟩
       ·rcases h.uCases with q8|⟨q8,f4,g4,g2,y6⟩
        ·rcases splitGap53 h.modT (by decide) (0) with j4|j4
         ·rcases step53 k (64) with f3|f3
          ·linarith only[w3,her,cm,f3,q2,ef,m9,w7,q7,q8,j4,m7,q4,m4,j5,jetCost,bzero,x0]
          ·linarith only[w3,her,q6,f3,m1,q7,m8,q8,cm,w6,j4,m7,q4,m4,j5,jetCost,bzero,q1]
         ·linarith only[j4,her,q6,ef,m1,q7,m8,cm,bone,un,w3,m7,q4,m4,j5,w6,jetCost,q2]
        ·rcases splitGap53 h.q.hp (by decide) (64) with j4|j4
         ·exfalso;linarith only[j4,q3,hw,g4,hg,w6]
         ·linarith only[cm,x0,q6,w6,j4,q7,m8,m1,bone,um,m7,q4,m4,j5,w3,jetCost,bzero,q1]
       ·linarith only[q7,x0,w7,m1,j1,w3,h.q.ha,m9,w6,q3,av,bone,m7,q4,m4,j5,jetCost,bzero,q1]
       ·linarith only[q3,j1,w6,w7,q1,x0,m9,av,m1,w3,bone,un,m7,q4,m4,j5,jetCost,bzero,q7]
       ·linarith only[w7,q1,w6,h.q.ha,j1,q3,m9,x0,m1,w3,av,bone,m7,q4,m4,j5,jetCost,bzero,q7]
      ·rcases step53 r (129) with q7|q7
       ·exfalso;linarith only[q3,g3,q9,hg,q7,q1]
       ·rcases h.bucket hg with q8|⟨q8,f4⟩|⟨q8,f4⟩|⟨q8,f4⟩
        ·rcases splitGap53 h.q.hp (by decide) (64) with j4|j4
         ·exfalso;linarith only[j4,w6,q7]
         ·linarith only[w6,cm,w3,ie,x0,q8,m8,j4,m1,uv,g8,m7,q4,m4,j5,jetCost,bzero,q1]
        ·linarith only[q8,x0,ut,m1,f4,w6,q9,m9,w3,q3,uv,g8,m7,q4,m4,j5,jetCost,bzero,q1]
        ·linarith only[q3,f4,ut,q9,q1,x0,m9,m1,w6,w3,uv,g8,m7,q4,m4,j5,jetCost,bzero,q8]
        ·linarith only[q1,x0,w6,m1,f4,q3,m9,av,q9,w3,g8,ut,m7,q4,m4,j5,jetCost,bzero,q8]
     ·exfalso;linarith only[q1,q0]
    ·rcases costs53 mix hp with ⟨q0,q5⟩|⟨q0,q5,j5⟩|⟨q0,q5,j5⟩|⟨q0,q5⟩
     ·exfalso;linarith only[q0,q1]
     ·exfalso;linarith only[q5,q1]
     ·exfalso;linarith only[q0,q1]
     ·linarith only[w1,q3,av,ie,m1,hw,m8,her,cm,w6,bone,un,m7,m0,m4,q5,jetCost,bzero,q1]
  ·rcases hf with q3|q3
   ·rcases costs53 mix hp with ⟨q1,q4⟩|⟨q1,q4,j3⟩|⟨q1,q4,j3⟩|⟨q1,q4⟩
    ·exfalso;linarith only[q1,q2]
    ·exfalso;linarith only[q4,q2]
    ·exfalso;linarith only[q1,q2]
    ·linarith only[hw,w1,w6,av,m1,w9,m8,q3,hg,w8,uv,bone,m7,m0,m4,q4,jetCost,bzero,q2]
   ·rcases costs53 mix hp with ⟨q1,q4⟩|⟨q1,q4,j3⟩|⟨q1,q4,j3⟩|⟨q1,q4⟩
    ·exfalso;linarith only[q1,q2]
    ·exfalso;linarith only[q4,q2]
    ·exfalso;linarith only[q1,q2]
    ·linarith only[w1,q3,av,ie,her,w6,m8,hw,cm,m1,bone,un,m7,m0,m4,q4,jetCost,bzero,q2]
  ·rcases hf with q3|q3
   ·rcases costs53 mix hp with ⟨q1,q4⟩|⟨q1,q4,j3⟩|⟨q1,q4,j3⟩|⟨q1,q4⟩
    ·exfalso;linarith only[q1,q2]
    ·exfalso;linarith only[q4,q2]
    ·exfalso;linarith only[q1,q2]
    ·linarith only[hw,w1,w6,av,m1,w9,m8,q3,hg,w8,uv,bone,m7,m0,m4,q4,jetCost,bzero,q2]
   ·rcases costs53 mix hp with ⟨q1,q4⟩|⟨q1,q4,j3⟩|⟨q1,q4,j3⟩|⟨q1,q4⟩
    ·exfalso;linarith only[q1,q2]
    ·exfalso;linarith only[q4,q2]
    ·exfalso;linarith only[q1,q2]
    ·linarith only[q2,w1,ie,bone,hw,her,w6,m8,av,cm,q3,m1,un,m7,m0,m4,q4,jetCost,bzero]
 ·intro k r e w a H G c b v i p T u z L xT yT yW yJ h lev hg ie hk hs hv hL hX cost mix jetCost jlog
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have w3:=h.pay.pos;have w6:=h.q.he.2;have w7:=h.q.hv.1;have w8:=h.q.hv.2;have w9:=h.q.hc;have m1:=h.q.hi;have m3:=h.q.ha;have m7:=h.cz;have m8:=h.bi;have m9:=h.b0;have x0:=h.so
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have rv:2*v≤r:=by have :=h.q.hv;have :=h.q.hr;by_cases t:v=1<;>[have :=hv t;skip]<;>omega
  have bzero : 0 ≤ max (T-2) 0 := le_max_right _ _
  have bone : T-2 ≤ max (T-2) 0 := le_max_left _ _
  rcases h.step hg with j2|j2
  ·obtain ⟨M,nu,lmu,xmu,nuq,eqn⟩:=commonBands73 (by decide) j2 cost mix jetCost (by decide) (by decide) (by decide)
   simp only[TSpec62,psiSpec,JSpec72,dSpec,Mode53.spec,gSpec45,pSpec45] at eqn
   rcases eqn with ⟨⟨wax0,wax1⟩,mixCell,jetCell⟩|⟨⟨wax0,wax1,wax2,wax3⟩,mixCell,jetCell⟩|⟨⟨wax0,wax1,wax2,wax3⟩,mixCell,jetCell⟩|⟨⟨wax0,wax1,wax2⟩,mixCell,jetCell⟩
   ·rcases nu with q3|q3
    ·have q1:=q3
     have q0:=q3
     obtain ⟨q6,q9⟩:=mixCell
     obtain ⟨q7,j1⟩:=jetCell
     linarith only[hk,m1,x0,m3,q3,w9,m9,w6,w7,w3,av,bone,m7,wax0,hX,q9,lmu,hg,bzero,j1]
    ·rcases nearDiv53 nuq with q1|⟨q1,q4⟩
     ·have q0:=q3
      have q6:=q3
      obtain ⟨q7,j1⟩:=mixCell
      obtain ⟨q8,f4⟩:=jetCell
      linarith only[x0,hk,w8,m1,q3,w9,m8,w6,w3,uv,bone,m7,wax0,hX,j1,lmu,hg,bzero,f4]
     ·have q0:=q3
      have q6:=q3
      obtain ⟨q7,j1⟩:=mixCell
      obtain ⟨q8,f4⟩:=jetCell
      exfalso;linarith only[q8,q4,hg]
   ·rcases nu with q3|q3
    ·have q1:=q3
     have q0:=q3
     obtain ⟨q6,q9,f2,g3⟩:=mixCell
     obtain ⟨q7,j1,f1,f6⟩:=jetCell
     linarith only[hk,m1,x0,m3,q3,w9,m9,w6,w7,w3,av,bone,m7,wax0,f6,g3,xmu,hg,bzero,wax1]
    ·rcases nearDiv53 nuq with q1|⟨q1,q4⟩
     ·have q0:=q3
      have q6:=q3
      obtain ⟨q7,j1,f1,f6⟩:=mixCell
      obtain ⟨q8,f4,g4,g2⟩:=jetCell
      linarith only[x0,hk,w8,m1,q3,w9,m8,w6,w3,uv,bone,m7,wax0,g2,f6,xmu,hg,bzero,wax1]
     ·have q0:=q3
      have q6:=q3
      obtain ⟨q7,j1,f1,f6⟩:=mixCell
      obtain ⟨q8,f4,g4,g2⟩:=jetCell
      exfalso;linarith only[q4,q8,hg]
   ·rcases nu with q3|q3
    ·have q1:=q3
     have q0:=q3
     obtain ⟨q6,q9,f2,g3⟩:=mixCell
     obtain ⟨q7,j1,f1,f6⟩:=jetCell
     linarith only[hk,m1,x0,m3,wax0,w9,m9,w6,w7,w3,av,bone,m7,f6,q3,xmu,g3,lmu,hg,bzero]
    ·rcases nearDiv53 nuq with q1|⟨q1,q4⟩
     ·have q0:=q3
      have q6:=q3
      obtain ⟨q7,j1,f1,f6⟩:=jetCell
      obtain ⟨q8,f4,g4,g2⟩:=mixCell
      linarith only[x0,hk,w8,m1,wax0,w9,m8,w6,w3,uv,bone,m7,f6,q3,xmu,g2,lmu,hg,bzero]
     ·have q0:=q3
      have q6:=q3
      obtain ⟨q7,j1,f1,f6⟩:=mixCell
      obtain ⟨q8,f4,g4,g2⟩:=jetCell
      exfalso;linarith only[q4,q8,hg]
   ·rcases nu with q3|q3
    ·have q1:=q3
     have q0:=q3
     obtain ⟨q6,q9,f2⟩:=mixCell
     obtain ⟨q7,j1,f1⟩:=jetCell
     linarith only[hk,m1,x0,rv,q3,j2,m9,w6,un,w3,av,bone,m7,re,f1,f2,xmu,lmu,cm,bzero]
    ·have q1:=q3
     have q0:=q3
     obtain ⟨q6,q9,f2⟩:=mixCell
     obtain ⟨q7,j1,f1⟩:=jetCell
     rcases h.vCases with q8|⟨q8,f4,g4,g2,y6,o5⟩
     ·rcases nearDiv53 nuq with j4|⟨j4,f7⟩
      ·linarith only[x0,hk,m1,q8,q3,j2,m8,w6,w3,bone,m7,wax1,f1,f2,wax0,j4,um,cm,bzero]
      ·have f3:=j4
       have g6:=f7
       have y0:=j4
       have o6:=f7
       rcases splitGap53 h.modT (by decide) (0) with f9|f9
       ·rcases h.uCases with o2|⟨o2,o8,t2,t3,t1⟩
        ·rcases step53 k (0) with o4|o4
         ·rcases step53 i (0) with o7|o7
          ·linarith only[hk,re,w7,o2,m9,j2,o7,x0,w3,f9,m7,wax1,f1,f2,wax0,o4,cm,bzero]
          ·linarith only[x0,re,o2,ie,j2,m8,hk,w3,f9,m7,wax1,f1,f2,wax0,o7,w6,cm,bzero]
         ·linarith only[hk,q8,j2,m8,m1,w3,w6,f9,m7,wax1,f1,f2,wax0,o4,o2,cm,ue,bzero]
        ·rcases h.fix with o4|⟨o4,t8,t5⟩
         ·exfalso;linarith only[o8,o4]
         ·rcases h.cash67 with o7|⟨o7,t6⟩
          ·exfalso;linarith only[o8,o7]
          ·linarith only[o8,w6,t1,t5,j2,m8,uv,t6,ur,hk,m7,wax1,f1,f2,wax0,t2,f9,cm,bzero]
       ·linarith only[re,q8,hk,j2,m8,x0,m1,w3,bone,un,m7,wax1,f1,f2,wax0,f9,w6,cm]
     ·have vr:=hv q8
      rcases nearDiv53 nuq with j4|⟨j4,f7⟩
      ·linarith only[x0,hk,w8,q3,j2,m8,m1,w6,w3,uv,y6,m7,wax1,f1,f2,wax0,j4,cm,bzero]
      ·have f3:=j4
       have g6:=f7
       have y0:=j4
       have o6:=f7
       rcases splitGap53 h.q.hp (by decide) (0) with f9|f9
       ·exfalso;linarith only[vr,w6,f9]
       ·linarith only[f9,ie,m1,j2,m8,x0,w3,uv,y6,m7,wax1,f1,f2,wax0,hk,w6,cm,bzero]
  ·obtain ⟨N,nu3,lmu3,xmu3,nuq3,rest3,eqn3⟩:=jetCost
   obtain ⟨R,nu2,lmu2,xmu2,nuq2,rest2,eqn2⟩:=mix
   obtain ⟨M,nu,lmu,xmu,nuq,rest,eqn⟩:=cost
   have y2:=rest2 (by omega)
   simp only[TSpec62,psiSpec] at y2
   have y3:=rest3 (by omega)
   simp only[JSpec72,dSpec] at y3
   have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   rcases nu3 with q3|q3
   ·rcases nu2 with q1|q1
    ·linarith only[hk,m1,x0,m3,q3,w7,m9,w6,cm,w3,av,bone,m7,y2,hX,hL,lmu3,y3,q1,bzero,j2]
    ·linarith only[cm,hk,q1,rv,q3,x0,m9,un,w6,m1,bone,m7,y2,w3,re,xmu3,av,y3,lmu3,bzero,j2]
   ·rcases nearDiv53 nuq3 with q1|⟨q1,q4⟩
    ·rcases nu2 with q0|q0
     ·linarith only[cm,hk,q3,w7,q0,x0,m9,un,w6,m1,bone,m7,xmu3,w3,lmu2,y2,av,y3,lmu3,bzero,j2]
     ·linarith only[x0,hk,w8,m1,q3,w6,m8,cm,w3,uv,bone,m7,y2,q1,xmu3,lmu3,y3,q0,bzero,j2]
    ·rcases nu2 with q0|q0
     ·linarith only[q1,m1,lmu2,m3,q0,w7,m9,w6,cm,w3,av,bone,m7,x0,xmu2,y2,y3,hk,bzero,j2]
     ·linarith only[x0,q1,m1,xmu3,w6,m8,cm,w3,uv,bone,m7,q4,hk,rv,y2,ue,y3,q0,bzero,j2]
 ·intro k r e w a H G c b v i p T u z L xT yT yW yJ h lev hb0 high cost restY mainY restJ mainJ jlog _
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have w3:=h.pay.pos;have w6:=h.q.he.2;have w7:=h.q.hv.1;have w8:=h.q.hv.2;have w9:=h.q.hc;have m0:=h.q.hL;have m1:=h.q.hi;have m3:=h.q.ha;have m4:=h.q.hX;have m7:=h.cz;have m8:=h.bi;have m9:=h.b0;have x0:=h.so
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have hg:=high.hi
  have ie:=high.src
  have hw:r+1≤w:=high.hw
  obtain ⟨lm,la,lb⟩:=h.peak high
  have bzero : 0 ≤ max (T-2) 0 := le_max_right _ _
  have bone : T-2 ≤ max (T-2) 0 := le_max_left _ _
  obtain ⟨rest,hb2,hb3,one,se⟩:=cost
  rcases h.bucket hg with j2|⟨j2,f5⟩|⟨j2,f5⟩|⟨j2,f5⟩
  ·have oneAll:=mainBands73 (by decide) (one j2) (mainY j2) (mainJ j2)
   simp only[JSpec72,dSpec,TSpec62,psiSpec,Mode53.spec,gSpec45,pSpec45] at oneAll
   rcases oneAll with ⟨⟨wax0,wax1,wax2,wax3⟩,mixCell,jetCell⟩|⟨⟨wax0,wax1,wax2⟩,mixCell,jetCell⟩|⟨⟨wax0,wax1,wax2⟩,mixCell,jetCell⟩|⟨⟨wax0,wax1⟩,mixCell,jetCell⟩|⟨⟨wax0,wax1,wax2,wax3⟩,mixCell,jetCell⟩|⟨⟨wax0,wax1,wax2⟩,mixCell,jetCell⟩|⟨⟨wax0,wax1,wax2,_⟩,mixCell,jetCell⟩|⟨⟨wax0,wax1⟩,mixCell,jetCell⟩
   ·exfalso;linarith only[hw,high.eq,m9,w8,w7,x0,m3,wax0,hg]
   ·exfalso;linarith only[w7,m3,w8,wax0,m9,hw,x0,high.eq,hg]
   ·obtain ⟨q3,j0,j9⟩:=mixCell
    obtain ⟨q1,q4,j3⟩:=jetCell
    rcases h.uCases with q0|⟨q0,q5,j5,j8,g1⟩
    ·rcases splitGap53 h.modT (by decide) (0) with q6|q6
     ·rcases step53 r (127) with q7|q7
      ·exfalso;linarith only[x0,w7,w8,m9,m3,hg,q7,high.eq,wax0]
      ·rcases splitGap53 h.q.hp (by decide) (63) with q8|q8
       ·exfalso;linarith only[q8,w6,q7]
       ·exfalso;linarith only[w7,x0,ie,m9,q8,hw,w8,wax0]
     ·rcases step53 r (127) with q7|q7
      ·exfalso;linarith only[w7,w8,m9,m3,hg,high.eq,x0,q7,wax0]
      ·linarith only[q6,m9,bone,un,cm,q7,j2,w6,w7,w3,hw,m7,wax1,m4,j9,j3,x0,wax0]
    ·exfalso;linarith only[m9,w7,x0,j5,hg,w8,high.eq,hw,wax0]
   ·obtain ⟨q3,j0⟩:=jetCell
    obtain ⟨q1,q4⟩:=mixCell
    rcases h.uCases with q0|⟨q0,q5,j5,j8,g1⟩
    ·rcases splitGap53 h.modT (by decide) (0) with q6|q6
     ·rcases step53 r (115) with q7|q7
      ·rcases step53 i (0) with q8|q8
       ·exfalso;linarith only[high.eq,w7,q8,m3,x0,m9,q7,hg,wax0]
       ·rcases step53 r (114) with j4|j4
        ·exfalso;linarith only[high.eq,w7,m9,m3,x0,w8,j4,hg,wax0]
        ·linarith only[w3,q8,x0,w8,la,j2,j4,wax0,q0,cm,high.eq,q6,m7,m0,m4,q4,w6,bzero,j0]
      ·rcases h.vCases with q8|⟨q8,f4,g4,g2,y6,o5⟩
       ·linarith only[w3,q7,m1,q6,w6,j2,m8,q8,wax0,q0,m7,m0,m4,q4,x0,cm,bzero,j0]
       ·rcases step53 r (116) with j4|j4
        ·exfalso;linarith only[g2,j4,wax0,f4,hg,high.eq]
        ·linarith only[cm,j4,m1,uv,w3,w6,j2,m8,wax0,high.eq,q6,m7,m0,m4,q4,f4,ie,bzero,j0]
     ·linarith only[q6,high.eq,bone,w7,la,m1,w9,m9,un,hg,w3,w6,m7,m0,m4,q4,wax0,av,j0]
    ·linarith only[w6,high.eq,x0,j5,m1,w9,w3,hg,uv,bone,w7,m7,m0,m4,q4,m9,wax0,bzero,j0]
   ·obtain ⟨q3,j0,j9,f0⟩:=jetCell
    obtain ⟨q1,q4,j3,j7⟩:=mixCell
    linarith only[m9,high.eq,x0,la,m1,w9,w6,w3,f0,av,bone,w7,m7,wax1,wax2,j7,hg,bzero,wax0]
   ·rcases h.uCases with q3|⟨q3,j0,j9,f0,g0⟩
    ·obtain ⟨q1,q4,j3⟩:=mixCell
     obtain ⟨q0,q5,j5⟩:=jetCell
     rcases splitGap53 h.modT (by decide) (0) with q6|q6
     ·rcases splitGap53 h.q.hp (by decide) (44) with q7|q7
      ·linarith only[la,w7,w6,w8,high.eq,w9,m9,w3,hg,q7,av,q6,m7,m0,wax1,j3,j5,bzero,wax0]
      ·linarith only[hg,high.eq,q7,w6,av,la,w9,m1,m9,w3,q6,q3,m7,m0,wax1,j3,j5,bzero,wax0]
     ·linarith only[w7,m1,bone,la,high.eq,w9,m9,w3,hg,q6,un,w6,m7,m0,wax1,j3,j5,av,wax0]
    ·obtain ⟨q1,q4,j3⟩:=mixCell
     obtain ⟨q0,q5,j5⟩:=jetCell
     linarith only[uv,x0,w3,m1,j9,high.eq,w9,hg,w6,bone,w7,m7,m0,wax1,j3,m9,j5,bzero,wax0]
   ·rcases h.mains60 high with ⟨q3,j0⟩|⟨q3,j0,j9,f0⟩|⟨q3,j0,j9,f0⟩|⟨q3,j0,j9,f0,g0⟩|⟨q3,j0,j9,f0,g0⟩
    ·rcases h.cash67 with q1|⟨q1,q4⟩
     ·exfalso;linarith only[q3,q1]
     ·obtain ⟨q0,q5,j5,_⟩:=mixCell
      obtain ⟨q6,q9,f2,_⟩:=jetCell
      linarith only[j0,cm,high.eq,w6,bone,j2,m8,lm,q4,high.w2,q3,m7,wax1,m4,j5,uv,f2,av,wax0]
    ·obtain ⟨q1,q4,j3,_⟩:=mixCell
     obtain ⟨q0,q5,j5,_⟩:=jetCell
     rcases step53 p (373) with q6|q6
     ·linarith only[f0,w7,j0,w6,high.eq,j2,m8,cm,ie,q3,ut,m7,wax1,m4,j3,q6,j5,bzero,wax0]
     ·rcases h.vCases with q7|⟨q7,j1,f1,f6,g9,o3⟩
      ·rcases step53 b (0) with q8|q8
       ·linarith only[f0,av,lm,q7,high.eq,j2,q8,cm,q6,j9,q3,un,m7,wax1,m4,j3,j5,bzero,wax0]
       ·linarith only[lm,m8,w8,q8,m3,high.eq,j2,cm,q6,w6,av,q3,m7,wax1,m4,j3,j5,bzero,wax0]
      ·linarith only[f0,q7,cm,high.eq,high.w2,w8,j2,m8,w6,uv,q3,m7,wax1,m4,j3,j1,j5,bzero,wax0]
    ·rcases h.vCases with q1|⟨q1,q4,j3,j7,f8,o0⟩
     ·obtain ⟨q0,q5,j5,_⟩:=mixCell
      obtain ⟨q6,q9,f2,_⟩:=jetCell
      linarith only[f0,cm,m3,lm,j2,m8,w6,j0,q1,q3,ut,m7,wax1,m4,j5,high.eq,f2,bzero,wax0]
     ·exfalso;linarith only[m1,j9,high.w2,w6,q1,q4]
    ·obtain ⟨q1,q4,j3,_⟩:=mixCell
     obtain ⟨q0,q5,j5,_⟩:=jetCell
     linarith only[f0,w7,cm,high.eq,lm,j0,j2,m8,w6,q3,ut,m7,wax1,m4,j3,ie,j5,bzero,wax0]
    ·obtain ⟨q1,q4,j3,_⟩:=mixCell
     obtain ⟨q0,q5,j5,_⟩:=jetCell
     linarith only[f0,w6,w7,j0,high.eq,j2,m8,cm,lm,q3,ut,m7,wax1,m4,j3,ie,j5,bzero,wax0]
   ·rcases se j2 wax0 with ⟨eq7,y7⟩|ge8
    ·simp only at y7
     rcases h.mains60 high with ⟨q3,j0⟩|⟨q3,j0,j9,f0⟩|⟨q3,j0,j9,f0⟩|⟨q3,j0,j9,f0,g0⟩|⟨q3,j0,j9,f0,g0⟩
     ·rcases h.cash67 with q1|⟨q1,q4⟩
      ·exfalso;linarith only[q3,q1]
      ·obtain ⟨q0,q5⟩:=mixCell
       obtain ⟨q6,q9⟩:=jetCell
       linarith only[j0,cm,high.eq,w6,bone,j2,m8,lm,q4,high.w2,q3,m7,m0,m4,q5,uv,q9,av,wax0]
     ·obtain ⟨q1,q4⟩:=mixCell
      obtain ⟨q0,q5⟩:=jetCell
      linarith only[f0,high.eq,j0,w6,j9,j2,m8,cm,w7,q3,ut,m7,m0,m4,q4,high.w2,q5,bzero,wax0]
     ·rcases h.vCases with q1|⟨q1,q4,j3,j7,f8,o0⟩
      ·obtain ⟨q0,q5⟩:=mixCell
       obtain ⟨q6,q9⟩:=jetCell
       linarith only[f0,cm,m3,lm,j2,m8,w6,j0,q1,q3,ut,m7,m0,m4,q5,high.eq,q9,bzero,wax0]
      ·exfalso;linarith only[m1,j9,high.w2,w6,q1,q4]
     ·obtain ⟨q1,q4⟩:=mixCell
      obtain ⟨q0,q5⟩:=jetCell
      linarith only[f0,w7,w6,high.eq,lm,j2,m8,j0,cm,q3,ut,m7,m0,m4,q4,ie,q5,bzero,wax0]
     ·obtain ⟨q1,q4⟩:=mixCell
      obtain ⟨q0,q5⟩:=jetCell
      linarith only[f0,w7,cm,j0,w6,j2,m8,high.eq,lm,q3,ut,m7,m0,m4,q4,ie,q5,bzero,wax0]
    ·rcases h.mains60 high with ⟨q3,j0⟩|⟨q3,j0,j9,f0⟩|⟨q3,j0,j9,f0⟩|⟨q3,j0,j9,f0,g0⟩|⟨q3,j0,j9,f0,g0⟩
     ·rcases h.cash67 with q1|⟨q1,q4⟩
      ·exfalso;linarith only[q3,q1]
      ·obtain ⟨q0,q5⟩:=mixCell
       obtain ⟨q6,q9⟩:=jetCell
       linarith only[j0,cm,q3,w6,high.eq,j2,m8,bone,q4,high.w2,lm,m7,m0,m4,q5,uv,q9,av,ge8]
     ·obtain ⟨q1,q4⟩:=mixCell
      obtain ⟨q0,q5⟩:=jetCell
      linarith only[f0,high.eq,high.w2,j0,w6,j9,j2,m8,cm,w7,q3,ut,m7,m0,m4,q4,q5,bzero,ge8]
     ·rcases h.vCases with q1|⟨q1,q4,j3,j7,f8,o0⟩
      ·obtain ⟨q0,q5⟩:=mixCell
       obtain ⟨q6,q9⟩:=jetCell
       linarith only[f0,w6,cm,m3,j2,m8,lm,j0,q1,q3,ut,m7,m0,m4,q5,high.eq,q9,bzero,ge8]
      ·exfalso;linarith only[high.w2,j9,m1,w6,q1,q4]
     ·obtain ⟨q1,q4⟩:=mixCell
      obtain ⟨q0,q5⟩:=jetCell
      linarith only[f0,lm,w6,high.eq,j0,j2,m8,w7,cm,q3,ut,m7,m0,m4,q4,ie,q5,bzero,ge8]
     ·obtain ⟨q1,q4⟩:=mixCell
      obtain ⟨q0,q5⟩:=jetCell
      linarith only[f0,w7,cm,j0,w6,j2,m8,high.eq,lm,q3,ut,m7,m0,m4,q4,ie,q5,bzero,ge8]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   have y3:=restJ (by omega)
   simp only[JSpec72,dSpec] at y3
   have y2:=restY (by omega)
   simp only[TSpec62,psiSpec] at y2
   rcases hb2 j2 with q3|⟨q3,j0⟩|q3
   ·linarith only[w7,high.eq,la,f5,m1,q3,m9,w6,x0,w3,av,bone,m7,m0,m4,y2,y3,bzero,j2]
   ·linarith only[x0,m1,av,f5,high.eq,la,m9,w3,j2,w6,bone,w7,m7,j0,m4,y2,y3,bzero,q3]
   ·rcases h.mains60 high with ⟨q1,q4⟩|⟨q1,q4,j3,j7⟩|⟨q1,q4,j3,j7⟩|⟨q1,q4,j3,j7,f8⟩|⟨q1,q4,j3,j7,f8⟩
    ·linarith only[q4,f5,w8,q1,w7,lm,high.w2,m8,w6,j2,bone,av,m7,m0,m4,y2,y3,high.eq,q3]
    ·rcases splitGap53 h.q.hp (by decide) (84) with q0|q0
     ·exfalso;linarith only[w7,w8,w6,q0,j2,lm,m3]
     ·rcases h.vCases with q6|⟨q6,q9,f2,g3,g8,y4⟩
      ·rcases step53 a (0) with q7|q7
       ·linarith only[j7,high.eq,f5,lm,q7,av,m8,q4,j2,q0,q1,un,m7,m0,m4,y2,y3,bzero,q3]
       ·rcases step53 p (158) with q8|q8
        ·linarith only[j7,high.eq,w7,f5,w6,w8,m8,q4,j2,q1,ut,m7,m0,m4,y2,q8,y3,bzero,q3]
        ·rcases step53 b (0) with j4|j4
         ·linarith only[j7,high.eq,j3,q8,j2,q6,j4,q7,q4,f5,q1,ut,m7,m0,m4,y2,y3,bzero,q3]
         ·linarith only[q3,high.eq,q8,j4,m8,q6,j2,q7,w6,f5,q1,ut,m7,m0,m4,y2,y3,bzero,q4]
      ·linarith only[j7,high.w2,f5,w6,high.eq,q6,m8,w8,j2,uv,q1,m7,m0,m4,y2,q9,y3,bzero,q3]
    ·rcases h.vCases with q0|⟨q0,q5,j5,j8,g1,g7⟩
     ·rcases step53 b (0) with q6|q6
      ·rcases step53 i (0) with q7|q7
       ·rcases step53 k (181) with q8|q8
        ·exfalso;linarith only[j2,q4,q7,high.eq,lm,q0,q8,q3]
        ·linarith only[j7,f5,high.eq,m3,q8,m1,m8,q0,w6,q1,ut,m7,m0,m4,y2,j2,y3,bzero,lm]
       ·exfalso;linarith only[q7,w6,q4,q0]
      ·exfalso;linarith only[m8,w6,q4,q0,q6]
     ·exfalso;linarith only[q0,j3,m1,w6,high.w2,q5]
    ·linarith only[j7,lm,w7,high.eq,q4,j2,m8,f5,ie,w6,q1,ut,m7,m0,m4,y2,y3,bzero,q3]
    ·linarith only[j7,f5,w6,q4,ie,high.eq,j2,m8,w7,lm,q1,ut,m7,m0,m4,y2,y3,bzero,q3]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   have y3:=restJ (by omega)
   simp only[JSpec72,dSpec] at y3
   have y2:=restY (by omega)
   simp only[TSpec62,psiSpec] at y2
   rcases hb3 j2 with q3|⟨q3,j0,j9⟩|q3
   ·linarith only[w7,f5,la,q3,m1,high.eq,m9,w6,x0,w3,av,bone,m7,m0,m4,y2,y3,bzero,j2]
   ·linarith only[w3,f5,m1,av,la,high.eq,lm,m9,w6,j2,bone,x0,m7,j0,j9,y2,y3,bzero,q3]
   ·linarith only[q3,j2,w7,lm,w6,bone,h.pay.floor,m8,av,cm,high.w2,high.eq,w8,m7,m0,m4,y2,y3,bzero]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   have y3:=restJ (by omega)
   simp only[JSpec72,dSpec] at y3
   have y2:=restY (by omega)
   simp only[TSpec62,psiSpec] at y2
   linarith only[av,high.eq,la,high.w2,f5,lm,m9,w6,x0,w3,m1,bone,m7,m0,m4,y2,y3,bzero,j2]
end ProximityPrize.SubmissionBinaryLower.B6430Wall1R.Point39
end
section
namespace ProximityPrize.SubmissionBinaryLower
section
set_option maxHeartbeats 40000000
set_option maxRecDepth 8000
end
end ProximityPrize.SubmissionBinaryLower
namespace ProximityPrize.SubmissionBinaryLower.B6430Wall1R.Point39
set_option autoImplicit false
set_option maxHeartbeats 49000000
set_option maxRecDepth 7200
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
private theorem CJet73x16geFarG256Psi73psidx319a0n0T {k r w a G i xT H:ℤ}
  (m:(G=H → 4*(k-r+w)=H → 0≤xT) ∧ (k-r+w<0 → a+2*G≤k+2*w ∨ 2*G+r-i≤2*k+2*w)):
  0≤4*(k-r+w) ∨ a+2*G≤k+2*w ∨ 2*G+r-i≤2*k+2*w:=by
 by_cases n:k-r+w<0
 ·exact .inr (m.2 n)
 left
 omega
theorem G256Psi73psidx319a0n0T:JRulesB72 .d .psi 256 ⟨2076800598971620864,2076800598971620864,-3830590261048227840,553852982474757240,1412522862919091080,-1966375845393848320,-314857838721994632,0,50583118173392619,2961879439851475968,45731795669346304,-497751797228813824,-862373827709977176,48035530221416206,82547668791181578,19965464820752972,0⟩ 78714459680498658 0:=by
 constructor
 ·intro k r e w a H c b v i p T u z L xT yT yW yJ h lev hb0 hz cost mix jetCost jzero hdz ps73
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have w3:=h.pay.pos;have w4:=h.q.he.1;have w6:=h.q.he.2;have w7:=h.q.hv.1;have w8:=h.q.hv.2;have w9:=h.q.hc;have m0:=h.q.hL;have m1:=h.q.hi;have m2:=h.q.hr;have m4:=h.q.hX;have m6:=h.limit;have m7:=h.cz;have m9:=h.b0;have x0:=h.so
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ez,ezr,erz,kz,kwz,az,ar⟩:=h.noG hz
  have bzero : 0 ≤ max (T-2) 0 := le_max_right _ _
  have bone : T-2 ≤ max (T-2) 0 := le_max_left _ _
  have cashZ : 256≤z ∨ 4*(k-r+w)≤ -3*256 ∨ (4*(k-r+w)= -2*256 ∧ 4*256≤yJ ∧ -4*256≤yW) ∨ (4*(k-r+w)= -256 ∧ 2*256≤yJ) ∨ 0≤4*(k-r+w):=by
    by_cases hz72:z=0
    ·have hh:=jzero rfl hz72
     have hh73:=ps73 rfl hz72
     clear * - hh hb0 hh73
     omega
    have hpz:=h.cz
    clear * - hpz hdz hz72
    omega
  change Zero45 _ _ _ _ _ at cost
  rcases cost with ⟨q2,j6,g5,y1⟩|⟨q2,j6⟩|⟨q2,j6⟩|⟨q2,j6⟩|⟨q2,j6⟩
  ·have mixZ:=pickZero73_0 (by decide) q2 mix
   try simp only[TSpec62,psiSpec] at mixZ
   rcases mixZ with ⟨q3,j0,j9,f0⟩|⟨q3,j0,j9,f0,g0⟩
   ·rcases splitGap53 h.modT (by decide) (0) with q1|q1
    ·linarith only[q2,re,erz,ezr,w9,m1,w3,q1,m7,j6,g5,f0,bzero]
    ·linarith only[q2,re,erz,ezr,w9,m1,w3,bone,un,m7,j6,g5,f0,q1]
   ·linarith only[q2,re,erz,ezr,w9,m1,w3,bone,un,j6,g5,g0,bzero,f0]
  ·rcases h.noGPay with q3|⟨q3,j0⟩|q3
   ·exfalso;linarith only[x0,hz.hw,w4,az,q3,m9,w7,w8,q2]
   ·rcases h.cash67 with q1|⟨q1,q4⟩
    ·exfalso;linarith only[q3,q1]
    ·have mixZ:=pickZero73_1 (by decide) q2 mix
     try simp only[TSpec62,psiSpec] at mixZ
     rcases mixZ with ⟨q0,q5⟩|⟨q0,q5,j5⟩
     ·linarith only[j0,hz.hw,m2,az,q3,w9,bone,erz,q4,w4,av,m7,m0,m4,q5,q2]
     ·linarith only[q5,hz.hw,m2,az,q3,w9,bone,erz,q4,w4,av,j0,m0,m4,j5,q2]
   ·rcases h.zeros60 with ⟨q1,q4⟩|⟨q1,q4⟩|⟨q1,q4,j3,j7⟩|⟨q1,q4,j3,j7⟩|⟨q1,q4,j3,j7⟩|⟨q1,q4,j3,j7⟩|⟨q1,q4,j3,j7⟩
    ·rcases h.cash67 with q0|⟨q0,q5⟩
     ·exfalso;linarith only[q1,q0]
     ·have mixZ:=pickZero73_1 (by decide) q2 mix
      try simp only[TSpec62,psiSpec] at mixZ
      rcases mixZ with ⟨q6,q9⟩|⟨q6,q9,f2⟩
      ·linarith only[q4,hz.hw,bone,az,av,w9,q5,erz,q1,m2,m7,m0,m4,q9,w4,q2]
      ·linarith only[q9,hz.hw,bone,az,av,w9,q5,erz,q1,m2,q4,m0,m4,f2,w4,q2]
    ·rcases h.vCases with q0|⟨q0,q5,j5,j8,g1,g7⟩
     ·have mixZ:=pickZero73_1 (by decide) q2 mix
      try simp only[TSpec62,psiSpec] at mixZ
      rcases mixZ with ⟨q6,q9⟩|⟨q6,q9,f2⟩
      ·linarith only[q3,m6,ez,re,w6,w9,q4,q1,ut,m7,m0,m4,q9,q0,bzero,q2]
      ·linarith only[q9,m6,ez,re,w6,w9,q4,q1,ut,q3,m0,m4,f2,q0,bzero,q2]
     ·obtain ⟨ve,vr,vw,_⟩:=hz.hv q0
      have mixZ:=pickZero73_1 (by decide) q2 mix
      try simp only[TSpec62,psiSpec] at mixZ
      rcases mixZ with ⟨q6,q9⟩|⟨q6,q9,f2⟩
      ·linarith only[q3,m1,ez,vr,w8,w9,q4,uv,q1,m7,m0,m4,q9,q5,bzero,q2]
      ·linarith only[q9,m1,ez,vr,w8,w9,q4,uv,q1,q3,m0,m4,f2,q5,bzero,q2]
    ·have mixZ:=pickZero73_1 (by decide) q2 mix
     try simp only[TSpec62,psiSpec] at mixZ
     rcases mixZ with ⟨q0,q5⟩|⟨q0,q5,j5⟩
     ·rcases h.zero67plus with q6|q6|q6|q6|⟨q6,q9⟩|q6|q6|q6
      ·exfalso;linarith only[q6,q1]
      ·exfalso;linarith only[q6,q4]
      ·linarith only[j7,ezr,w4,erz,w9,hz.hw,j3,q1,un,m7,m0,m4,q5,q6,bzero,q2]
      ·linarith only[q6,erz,w8,w9,hz.hw,m2,w4,q1,ut,m7,m0,m4,q5,m6,bzero,q2]
      ·linarith only[q6,erz,w8,w9,q1,m6,q9,ezr,un,m7,m0,m4,q5,w4,bzero,q2]
      ·linarith only[q6,ut,w7,ezr,j3,w9,erz,w4,q1,m7,m0,m4,q5,w8,bzero,q2]
      ·linarith only[q6,w8,m6,un,w9,w4,w7,ezr,q1,m7,m0,m4,q5,erz,bzero,q2]
      ·linarith only[q6,w8,m6,erz,w7,w9,w4,un,q1,m7,m0,m4,q5,ezr,bzero,q2]
     ·linarith only[q5,erz,w4,w8,w9,hz.hw,m6,q1,ut,j7,m0,m4,j5,m2,bzero,q2]
    ·rcases h.vCases with q0|⟨q0,q5,j5,j8,g1,g7⟩
     ·have mixZ:=pickZero73_1 (by decide) q2 mix
      try simp only[TSpec62,psiSpec] at mixZ
      rcases mixZ with ⟨q6,q9⟩|⟨q6,q9,f2⟩
      ·rcases h.zero66 with q7|q7|q7|q7
       ·exfalso;linarith only[q7,q1]
       ·exfalso;linarith only[q4,q7]
       ·rcases h.alignedZero73 q1 q4 with ⟨q8,alignedPay⟩|⟨⟨q8,f4⟩,alignedPay⟩|⟨q8,alignedPay⟩|⟨q8,alignedPay⟩|⟨q8,alignedPay⟩
        ·rcases alignedPay with j4|j4
         ·linarith only[j7,m2,w4,erz,w9,ezr,q8,q1,w7,m7,m0,m4,q9,j4,bzero,q2]
         ·linarith only[j4,w7,w4,m2,w9,erz,m6,q1,ut,m7,m0,m4,q9,w8,bzero,q2]
        ·rcases alignedPay with j4|⟨j4,f7⟩
         ·linarith only[j7,f4,w4,m2,w9,ezr,erz,q1,un,m7,m0,m4,q9,j4,bzero,q2]
         ·linarith only[m6,f7,m2,w8,w9,ezr,erz,q1,ut,m7,m0,m4,q9,w4,bzero,q2]
        ·linarith only[j7,q8,w4,w9,ezr,m2,erz,q1,w7,m7,m0,m4,q9,w8,bzero,q2]
        ·rcases alignedPay with j4|j4
         ·linarith only[q8,m2,w4,erz,w9,ezr,j7,q1,un,m7,m0,m4,q9,j4,bzero,q2]
         ·linarith only[j4,erz,w8,w9,ezr,m6,w4,q1,ut,m7,m0,m4,q9,m2,bzero,q2]
        ·rcases alignedPay with j4|j4
         ·linarith only[q8,m2,j7,w4,w9,ezr,erz,q1,un,m7,m0,m4,q9,j4,bzero,q2]
         ·linarith only[j4,erz,m6,w4,w9,ezr,w8,q1,ut,m7,m0,m4,q9,m2,bzero,q2]
       ·linarith only[j7,q7,w6,erz,w9,q0,m1,q1,ut,m7,m0,m4,q9,re,bzero,q2]
      ·linarith only[q9,re,m1,erz,w9,q0,w6,q1,ut,j7,m0,m4,f2,m6,bzero,q2]
     ·obtain ⟨ve,vr,vw,_⟩:=hz.hv q0
      have mixZ:=pickZero73_1 (by decide) q2 mix
      try simp only[TSpec62,psiSpec] at mixZ
      rcases mixZ with ⟨q6,q9⟩|⟨q6,q9,f2⟩
      ·linarith only[j7,vr,ez,erz,w9,m1,w8,uv,q1,m7,m0,m4,q9,q5,bzero,q2]
      ·linarith only[q9,vr,ez,erz,w9,m1,w8,uv,q1,j7,m0,m4,f2,q5,bzero,q2]
    ·have mixZ:=pickZero73_1 (by decide) q2 mix
     try simp only[TSpec62,psiSpec] at mixZ
     rcases mixZ with ⟨q0,q5⟩|⟨q0,q5,j5⟩
     ·linarith only[j7,w8,ezr,erz,w9,j3,q1,ut,m7,m0,m4,q5,w7,bzero,q2]
     ·linarith only[q5,w8,ezr,erz,w9,j3,q1,ut,j7,m0,m4,j5,w7,bzero,q2]
    ·rcases h.vCases with q0|⟨q0,q5,j5,j8,g1,g7⟩
     ·have mixZ:=pickZero73_1 (by decide) q2 mix
      try simp only[TSpec62,psiSpec] at mixZ
      rcases mixZ with ⟨q6,q9⟩|⟨q6,q9,f2⟩
      ·rcases h.alignedZero73 q1 q4 with ⟨q7,alignedPay⟩|⟨⟨q7,j1⟩,alignedPay⟩|⟨q7,alignedPay⟩|⟨q7,alignedPay⟩|⟨q7,alignedPay⟩
       ·rcases alignedPay with q8|q8
        ·linarith only[j7,q1,w4,ezr,w9,hz.hw,q7,erz,m2,m7,m0,m4,q9,q8,bzero,q2]
        ·linarith only[m6,q8,ez,w7,w9,w4,m2,q1,ut,m7,m0,m4,q9,erz,bzero,q2]
       ·rcases alignedPay with q8|⟨q8,f4⟩
        ·linarith only[j1,erz,q7,w4,w9,m2,ezr,q1,un,m7,m0,m4,q9,q8,bzero,q2]
        ·linarith only[f4,erz,m2,w4,w9,m6,ezr,q1,w7,m7,m0,m4,q9,w8,bzero,q2]
       ·linarith only[j7,q7,w4,w8,w9,erz,m2,q0,q1,ut,m7,m0,m4,q9,bzero,q2]
       ·rcases alignedPay with q8|q8
        ·linarith only[q7,m2,w4,erz,w9,ezr,j7,q1,un,m7,m0,m4,q9,q8,bzero,q2]
        ·linarith only[q8,m2,w4,w8,w9,erz,m6,q0,q1,ut,m7,m0,m4,q9,bzero,q2]
       ·rcases alignedPay with q8|q8
        ·linarith only[q7,m2,w4,ezr,w9,j7,erz,q1,un,m7,m0,m4,q9,q8,bzero,q2]
        ·linarith only[q8,m2,m6,w4,w9,erz,w8,ezr,q1,ut,m7,m0,m4,q9,bzero,q2]
      ·linarith only[q9,q3,ez,q0,w9,re,w6,q1,ut,j7,m0,m4,f2,m6,bzero,q2]
     ·obtain ⟨ve,vr,vw,_⟩:=hz.hv q0
      have mixZ:=pickZero73_1 (by decide) q2 mix
      try simp only[TSpec62,psiSpec] at mixZ
      rcases mixZ with ⟨q6,q9⟩|⟨q6,q9,f2⟩
      ·rcases h.zero67 with q7|q7|q7|⟨q7,j1⟩|q7|q7|q7
       ·exfalso;linarith only[q7,q1]
       ·exfalso;linarith only[q7,q4]
       ·linarith only[j7,m1,q0,ezr,w9,vr,q7,un,q1,m7,m0,m4,q9,q5,bzero,q2]
       ·linarith only[j7,j1,vr,ez,w9,m1,w4,uv,q1,m7,m0,m4,q9,q5,bzero,q2]
       ·linarith only[j7,q7,ez,vr,w9,m1,w8,uv,q1,m7,m0,m4,q9,q5,bzero,q2]
       ·linarith only[q7,vr,ez,w8,w9,m1,j7,uv,q1,m7,m0,m4,q9,q5,bzero,q2]
       ·linarith only[q7,vr,ez,m1,w9,j7,w8,uv,q1,m7,m0,m4,q9,q5,bzero,q2]
      ·linarith only[q9,q3,ez,m1,w9,vr,w8,uv,q1,j7,m0,m4,f2,q5,bzero,q2]
    ·rcases h.vCases with q0|⟨q0,q5,j5,j8,g1,g7⟩
     ·have mixZ:=pickZero73_1 (by decide) q2 mix
      try simp only[TSpec62,psiSpec] at mixZ
      rcases mixZ with ⟨q6,q9⟩|⟨q6,q9,f2⟩
      ·rcases h.alignedZero73 q1 q4 with ⟨q7,alignedPay⟩|⟨⟨q7,j1⟩,alignedPay⟩|⟨q7,alignedPay⟩|⟨q7,alignedPay⟩|⟨q7,alignedPay⟩
       ·rcases alignedPay with q8|q8
        ·linarith only[j7,q1,w4,ezr,w9,erz,q7,m2,hz.hw,m7,m0,m4,q9,q8,bzero,q2]
        ·linarith only[m6,q8,ez,w7,w9,w4,m2,q1,ut,m7,m0,m4,q9,erz,bzero,q2]
       ·rcases alignedPay with q8|⟨q8,f4⟩
        ·linarith only[j7,j1,w4,m2,w9,ezr,erz,q1,un,m7,m0,m4,q9,q8,bzero,q2]
        ·linarith only[f4,w4,m2,m6,w9,ezr,erz,q1,w7,m7,m0,m4,q9,w8,bzero,q2]
       ·linarith only[j7,q7,ezr,m2,w9,erz,w8,q1,ut,m7,m0,m4,q9,w4,bzero,q2]
       ·rcases alignedPay with q8|q8
        ·linarith only[q7,erz,w4,m2,w9,ezr,j7,q1,un,m7,m0,m4,q9,q8,bzero,q2]
        ·linarith only[q8,w8,q0,m2,w9,erz,m6,q1,ut,m7,m0,m4,q9,w4,bzero,q2]
       ·rcases alignedPay with q8|q8
        ·linarith only[q7,ezr,w4,m2,w9,j7,erz,q1,un,m7,m0,m4,q9,q8,bzero,q2]
        ·linarith only[q8,erz,w4,m2,w9,m6,w8,q1,ut,m7,m0,m4,q9,ezr,bzero,q2]
      ·linarith only[q9,q3,ez,q0,w9,re,w6,q1,ut,j7,m0,m4,f2,m6,bzero,q2]
     ·obtain ⟨ve,vr,vw,_⟩:=hz.hv q0
      have mixZ:=pickZero73_1 (by decide) q2 mix
      try simp only[TSpec62,psiSpec] at mixZ
      rcases mixZ with ⟨q6,q9⟩|⟨q6,q9,f2⟩
      ·linarith only[j7,q3,ez,m1,w9,vr,w8,uv,q1,m7,m0,m4,q9,q5,bzero,q2]
      ·linarith only[q9,q3,ez,m1,w9,vr,w8,uv,q1,j7,m0,m4,f2,q5,bzero,q2]
  ·rcases h.noGPay with q3|⟨q3,j0⟩|q3
   ·exfalso;linarith only[x0,hz.hw,az,q3,m9,w7,w8,w4,q2]
   ·rcases h.cash67 with q1|⟨q1,q4⟩
    ·exfalso;linarith only[q3,q1]
    ·have mixZ:=pickZero73_2 (by decide) q2 mix
     try simp only[TSpec62,psiSpec] at mixZ
     rcases mixZ with ⟨q0,q5⟩
     ·linarith only[j0,hz.hw,m2,az,av,w9,bone,q4,w4,q3,m7,m0,m4,q5,erz,q2]
   ·rcases h.zeros60 with ⟨q1,q4⟩|⟨q1,q4⟩|⟨q1,q4,j3,j7⟩|⟨q1,q4,j3,j7⟩|⟨q1,q4,j3,j7⟩|⟨q1,q4,j3,j7⟩|⟨q1,q4,j3,j7⟩
    ·rcases h.cash67 with q0|⟨q0,q5⟩
     ·exfalso;linarith only[q1,q0]
     ·have mixZ:=pickZero73_2 (by decide) q2 mix
      try simp only[TSpec62,psiSpec] at mixZ
      rcases mixZ with ⟨q6,q9⟩
      ·linarith only[q4,hz.hw,q1,az,w4,w9,q5,erz,m2,av,m7,m0,m4,q9,bone,q2]
    ·rcases h.vCases with q0|⟨q0,q5,j5,j8,g1,g7⟩
     ·have mixZ:=pickZero73_2 (by decide) q2 mix
      try simp only[TSpec62,psiSpec] at mixZ
      rcases mixZ with ⟨q6,q9⟩
      ·linarith only[q3,m6,ez,re,w6,w9,q4,q1,ut,m7,m0,m4,q9,q0,bzero,q2]
     ·obtain ⟨ve,vr,vw,_⟩:=hz.hv q0
      have mixZ:=pickZero73_2 (by decide) q2 mix
      try simp only[TSpec62,psiSpec] at mixZ
      rcases mixZ with ⟨q6,q9⟩
      ·linarith only[q3,m1,ez,vr,w8,w9,q4,uv,q1,m7,m0,m4,q9,q5,bzero,q2]
    ·have mixZ:=pickZero73_2 (by decide) q2 mix
     try simp only[TSpec62,psiSpec] at mixZ
     rcases mixZ with ⟨q0,q5⟩
     ·linarith only[j7,erz,w4,w8,w9,hz.hw,m6,q1,ut,m7,m0,m4,q5,m2,bzero,q2]
    ·rcases h.vCases with q0|⟨q0,q5,j5,j8,g1,g7⟩
     ·have mixZ:=pickZero73_2 (by decide) q2 mix
      try simp only[TSpec62,psiSpec] at mixZ
      rcases mixZ with ⟨q6,q9⟩
      ·linarith only[j7,re,m1,erz,w9,q0,w6,q1,ut,m7,m0,m4,q9,m6,bzero,q2]
     ·obtain ⟨ve,vr,vw,_⟩:=hz.hv q0
      have mixZ:=pickZero73_2 (by decide) q2 mix
      try simp only[TSpec62,psiSpec] at mixZ
      rcases mixZ with ⟨q6,q9⟩
      ·linarith only[j7,vr,ez,erz,w9,m1,w8,uv,q1,m7,m0,m4,q9,q5,bzero,q2]
    ·have mixZ:=pickZero73_2 (by decide) q2 mix
     try simp only[TSpec62,psiSpec] at mixZ
     rcases mixZ with ⟨q0,q5⟩
     ·linarith only[j7,w8,ezr,erz,w9,j3,q1,ut,m7,m0,m4,q5,w7,bzero,q2]
    ·rcases h.vCases with q0|⟨q0,q5,j5,j8,g1,g7⟩
     ·have mixZ:=pickZero73_2 (by decide) q2 mix
      try simp only[TSpec62,psiSpec] at mixZ
      rcases mixZ with ⟨q6,q9⟩
      ·linarith only[j7,q3,ez,q0,w9,re,w6,q1,ut,m7,m0,m4,q9,m6,bzero,q2]
     ·obtain ⟨ve,vr,vw,_⟩:=hz.hv q0
      have mixZ:=pickZero73_2 (by decide) q2 mix
      try simp only[TSpec62,psiSpec] at mixZ
      rcases mixZ with ⟨q6,q9⟩
      ·linarith only[j7,q3,ez,m1,w9,vr,w8,uv,q1,m7,m0,m4,q9,q5,bzero,q2]
    ·rcases h.vCases with q0|⟨q0,q5,j5,j8,g1,g7⟩
     ·have mixZ:=pickZero73_2 (by decide) q2 mix
      try simp only[TSpec62,psiSpec] at mixZ
      rcases mixZ with ⟨q6,q9⟩
      ·linarith only[j7,q3,ez,q0,w9,re,w6,q1,ut,m7,m0,m4,q9,m6,bzero,q2]
     ·obtain ⟨ve,vr,vw,_⟩:=hz.hv q0
      have mixZ:=pickZero73_2 (by decide) q2 mix
      try simp only[TSpec62,psiSpec] at mixZ
      rcases mixZ with ⟨q6,q9⟩
      ·linarith only[j7,q3,ez,m1,w9,vr,w8,uv,q1,m7,m0,m4,q9,q5,bzero,q2]
  ·rcases h.noGPay with q3|⟨q3,j0⟩|q3
   ·exfalso;linarith only[x0,hz.hw,az,q3,m9,w7,w8,w4,q2]
   ·rcases h.cash67 with q1|⟨q1,q4⟩
    ·exfalso;linarith only[q3,q1]
    ·have mixZ:=pickZero73_3 (by decide) q2 mix
     try simp only[TSpec62,psiSpec] at mixZ
     rcases mixZ with ⟨q0,q5⟩
     ·linarith only[j0,hz.hw,m2,az,av,w9,bone,q4,w4,q3,m7,m0,m4,q5,erz,q2]
   ·rcases h.zeros60 with ⟨q1,q4⟩|⟨q1,q4⟩|⟨q1,q4,j3,j7⟩|⟨q1,q4,j3,j7⟩|⟨q1,q4,j3,j7⟩|⟨q1,q4,j3,j7⟩|⟨q1,q4,j3,j7⟩
    ·rcases h.cash67 with q0|⟨q0,q5⟩
     ·exfalso;linarith only[q1,q0]
     ·have mixZ:=pickZero73_3 (by decide) q2 mix
      try simp only[TSpec62,psiSpec] at mixZ
      rcases mixZ with ⟨q6,q9⟩
      ·linarith only[q4,hz.hw,q1,az,w4,w9,q5,erz,m2,av,m7,m0,m4,q9,bone,q2]
    ·rcases h.vCases with q0|⟨q0,q5,j5,j8,g1,g7⟩
     ·have mixZ:=pickZero73_3 (by decide) q2 mix
      try simp only[TSpec62,psiSpec] at mixZ
      rcases mixZ with ⟨q6,q9⟩
      ·linarith only[q3,m6,ez,re,w6,w9,q4,q1,ut,m7,m0,m4,q9,q0,bzero,q2]
     ·obtain ⟨ve,vr,vw,_⟩:=hz.hv q0
      have mixZ:=pickZero73_3 (by decide) q2 mix
      try simp only[TSpec62,psiSpec] at mixZ
      rcases mixZ with ⟨q6,q9⟩
      ·linarith only[q3,m1,ez,vr,w8,w9,q4,uv,q1,m7,m0,m4,q9,q5,bzero,q2]
    ·have mixZ:=pickZero73_3 (by decide) q2 mix
     try simp only[TSpec62,psiSpec] at mixZ
     rcases mixZ with ⟨q0,q5⟩
     ·linarith only[j7,erz,w4,w8,w9,hz.hw,m6,q1,ut,m7,m0,m4,q5,m2,bzero,q2]
    ·rcases h.vCases with q0|⟨q0,q5,j5,j8,g1,g7⟩
     ·have mixZ:=pickZero73_3 (by decide) q2 mix
      try simp only[TSpec62,psiSpec] at mixZ
      rcases mixZ with ⟨q6,q9⟩
      ·linarith only[j7,re,m1,erz,w9,q0,w6,q1,ut,m7,m0,m4,q9,m6,bzero,q2]
     ·obtain ⟨ve,vr,vw,_⟩:=hz.hv q0
      have mixZ:=pickZero73_3 (by decide) q2 mix
      try simp only[TSpec62,psiSpec] at mixZ
      rcases mixZ with ⟨q6,q9⟩
      ·linarith only[j7,vr,ez,erz,w9,m1,w8,uv,q1,m7,m0,m4,q9,q5,bzero,q2]
    ·have mixZ:=pickZero73_3 (by decide) q2 mix
     try simp only[TSpec62,psiSpec] at mixZ
     rcases mixZ with ⟨q0,q5⟩
     ·linarith only[j7,w8,ezr,erz,w9,j3,q1,ut,m7,m0,m4,q5,w7,bzero,q2]
    ·rcases h.vCases with q0|⟨q0,q5,j5,j8,g1,g7⟩
     ·have mixZ:=pickZero73_3 (by decide) q2 mix
      try simp only[TSpec62,psiSpec] at mixZ
      rcases mixZ with ⟨q6,q9⟩
      ·linarith only[j7,q3,ez,q0,w9,re,w6,q1,ut,m7,m0,m4,q9,m6,bzero,q2]
     ·obtain ⟨ve,vr,vw,_⟩:=hz.hv q0
      have mixZ:=pickZero73_3 (by decide) q2 mix
      try simp only[TSpec62,psiSpec] at mixZ
      rcases mixZ with ⟨q6,q9⟩
      ·linarith only[j7,q3,ez,m1,w9,vr,w8,uv,q1,m7,m0,m4,q9,q5,bzero,q2]
    ·rcases h.vCases with q0|⟨q0,q5,j5,j8,g1,g7⟩
     ·have mixZ:=pickZero73_3 (by decide) q2 mix
      try simp only[TSpec62,psiSpec] at mixZ
      rcases mixZ with ⟨q6,q9⟩
      ·linarith only[j7,q3,ez,q0,w9,re,w6,q1,ut,m7,m0,m4,q9,m6,bzero,q2]
     ·obtain ⟨ve,vr,vw,_⟩:=hz.hv q0
      have mixZ:=pickZero73_3 (by decide) q2 mix
      try simp only[TSpec62,psiSpec] at mixZ
      rcases mixZ with ⟨q6,q9⟩
      ·linarith only[j7,q3,ez,m1,w9,vr,w8,uv,q1,m7,m0,m4,q9,q5,bzero,q2]
  ·rcases cashZ with q3|q3|⟨q3,j0,j9⟩|⟨q3,j0⟩|q3
   ·rcases h.vCases with q1|⟨q1,q4,j3,j7,f8,o0⟩
    ·have mixZ:=pickZero73_4 (by decide) q2 mix
     try simp only[TSpec62,psiSpec] at mixZ
     rcases mixZ with ⟨q0,q5,j5⟩|⟨q0,q5,j5⟩|⟨q0,q5⟩
     ·linarith only[q3,w6,kwz,w9,m1,uk,w3,bone,q1,m0,q5,j5,um,bzero,q2]
     ·linarith only[q3,w6,kwz,w9,m1,uk,w3,bone,q1,m0,m4,j5,um,bzero,q2]
     ·rcases h.fix with q6|⟨q6,q9,f2⟩
      ·rcases splitGap53 h.q.hp (by decide) (63) with q7|q7
       ·exfalso;linarith only[kwz,q7,w7,ez,q0]
       ·rcases splitMultiple53 hb0 (by decide) (-3) with q8|q8
        ·linarith only[w6,q3,ut,w9,m1,h.q.hK,w3,q6,q1,kwz,m0,m4,q5,bzero,q8]
        ·rcases h.zeros60 with ⟨j4,f7⟩|⟨j4,f7⟩|⟨j4,f7,y5,o1⟩|⟨j4,f7,y5,o1⟩|⟨j4,f7,y5,o1⟩|⟨j4,f7,y5,o1⟩|⟨j4,f7,y5,o1⟩
         ·exfalso;linarith only[j4,q6]
         ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (0) with f3|f3
          ·linarith only[q6,ay,q3,q1,w9,m9,x0,m1,w3,f7,ut,q7,m0,m4,q5,f3,bzero,q8]
          ·rcases step53 k (0) with y0|y0
           ·linarith only[x0,y0,q3,q1,w9,m9,q7,ez,w3,q6,ut,m0,m4,q5,bzero,q8]
           ·linarith only[q1,ez,q3,m1,w9,y0,w3,q6,ut,q7,m0,m4,q5,bzero]
         ·linarith only[ez,q1,x0,q3,w9,m9,y5,h.pay.floor,q6,ut,f7,m0,m4,q5,w6,bzero,q0]
         ·linarith only[o1,m1,x0,q3,w9,m9,y5,q1,q6,ut,f7,m0,m4,q5,w6,bzero,q0]
         ·linarith only[ez,q1,x0,q3,w9,m9,y5,h.pay.floor,q6,ut,f7,m0,m4,q5,w6,bzero,q0]
         ·linarith only[w6,q1,x0,q3,w9,m9,o1,y5,q6,ut,f7,m0,m4,q5,ez,bzero,q0]
         ·linarith only[w6,m1,x0,q3,w9,m9,o1,y5,q6,ut,f7,m0,m4,q5,ez,bzero,q0]
      ·rcases h.uCases with q7|⟨q7,j1,f1,f6,g9⟩
       ·rcases splitGap53 h.q.hp (by decide) (63) with q8|q8
        ·exfalso;linarith only[kwz,w7,q8,ez,q0]
        ·rcases splitGap53 h.modT (by decide) (0) with j4|j4
         ·exfalso;linarith only[q6,q7,j4]
         ·rcases splitMultiple53 hb0 (by decide) (-3) with f3|f3
          ·linarith only[q1,w6,q3,w9,m1,j4,w3,bone,kwz,m0,m4,q5,h.q.hK,un,f3]
          ·linarith only[j4,un,q3,q1,w9,m9,x0,m1,w3,bone,q8,m0,m4,q5,w6,f3]
       ·rcases h.cash67 with q8|⟨q8,f4⟩
        ·exfalso;linarith only[q6,q8]
        ·rcases splitGap53 h.q.hp (by decide) (63) with j4|j4
         ·exfalso;linarith only[kwz,w7,ez,j4,q0]
         ·linarith only[w6,f4,j4,q3,m1,w9,g9,bone,av,q1,m0,m4,q5,q7,bzero,q0]
    ·obtain ⟨ve,vr,vw,_⟩:=hz.hv q1
     have mixZ:=pickZero73_4 (by decide) q2 mix
     try simp only[TSpec62,psiSpec] at mixZ
     rcases mixZ with ⟨q0,q5,j5⟩|⟨q0,q5,j5⟩|⟨q0,q5⟩
     ·linarith only[q3,ez,kwz,m1,w9,kz,w3,f8,q1,ut,m0,q5,j5,bzero,q2]
     ·linarith only[q3,ez,kwz,m1,w9,kz,w3,f8,q1,ut,m0,m4,j5,bzero,q2]
     ·rcases h.neg hz with q6|⟨q6,q9⟩
      ·linarith only[q6,ut,ez,q3,m1,w9,m9,x0,w3,q1,f8,m0,m4,q5,bzero,q0]
      ·rcases splitGap53 h.q.hp (by decide) (64) with q7|q7
       ·exfalso;linarith only[q1,q9,ve,q7,q0]
       ·linarith only[ez,ut,q3,m1,w9,q1,w3,f8,q7,m0,m4,q5,bzero,kz]
   ·rcases h.vCases with q1|⟨q1,q4,j3,j7,f8,o0⟩
    ·have mixZ:=pickZero73_4 (by decide) q2 mix
     try simp only[TSpec62,psiSpec] at mixZ
     rcases mixZ with ⟨q0,q5,j5⟩|⟨q0,q5,j5⟩|⟨q0,q5⟩
     ·exfalso;linarith only[q0,q3]
     ·exfalso;linarith only[q0,q3]
     ·linarith only[w6,kwz,w9,m1,uk,w3,bone,q1,m7,m0,m4,q5,um,bzero,q3]
    ·obtain ⟨ve,vr,vw,_⟩:=hz.hv q1
     have mixZ:=pickZero73_4 (by decide) q2 mix
     try simp only[TSpec62,psiSpec] at mixZ
     rcases mixZ with ⟨q0,q5,j5⟩|⟨q0,q5,j5⟩|⟨q0,q5⟩
     ·exfalso;linarith only[q0,q3]
     ·exfalso;linarith only[q0,q3]
     ·linarith only[ut,ez,kwz,m1,w9,kz,w3,f8,q1,m7,m0,m4,q5,bzero,q3]
   ·linarith only[ez,kwz,w9,m1,kz,w3,uv,bone,m7,m0,m4,j9,uk,q3,bzero]
   ·rcases h.vCases with q1|⟨q1,q4,j3,j7,f8,o0⟩
    ·have mixZ:=pickZero73_4 (by decide) q2 mix
     try simp only[TSpec62,psiSpec] at mixZ
     rcases mixZ with ⟨q0,q5,j5⟩|⟨q0,q5,j5⟩|⟨q0,q5⟩
     ·linarith only[w6,kwz,w9,m1,uk,w3,bone,q1,m7,m0,q5,j5,um,q2,bzero]
     ·linarith only[q5,w6,kwz,w9,m1,uk,w3,bone,q1,m0,m4,j5,um,q2,bzero]
     ·exfalso;linarith only[q3,q0]
    ·obtain ⟨ve,vr,vw,_⟩:=hz.hv q1
     have mixZ:=pickZero73_4 (by decide) q2 mix
     try simp only[TSpec62,psiSpec] at mixZ
     rcases mixZ with ⟨q0,q5,j5⟩|⟨q0,q5,j5⟩|⟨q0,q5⟩
     ·linarith only[ut,ez,kwz,m1,w9,kz,w3,f8,q1,m7,m0,q5,j5,q2,bzero]
     ·linarith only[q5,ez,kwz,m1,w9,kz,w3,f8,q1,ut,m0,m4,j5,q2,bzero]
     ·exfalso;linarith only[q3,q0]
   ·exfalso;linarith only[q3,q2]
 ·intro k r e w a H G c b v i p T u z L xT yT yW yJ h lev hb0 hg ie hw hf hp cost mix jetCost
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have w1:=h.pay.floor;have w3:=h.pay.pos;have w4:=h.q.he.1;have w8:=h.q.hv.2;have w9:=h.q.hc;have m0:=h.q.hL;have m1:=h.q.hi;have m4:=h.q.hX;have m7:=h.cz;have m9:=h.b0;have x0:=h.so
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ef,gr,her,lf⟩:=h.outside hg hw hf
  have bzero : 0 ≤ max (T-2) 0 := le_max_right _ _
  have bone : T-2 ≤ max (T-2) 0 := le_max_left _ _
  simp only[JSpec72,dSpec] at jetCost
  simp only[TSpec62,psiSpec] at mix
  obtain ⟨cost,more⟩:=cost
  rcases cost with ⟨q2,j6⟩|⟨q2,j6⟩|⟨q2,j6,g5⟩|⟨q2,j6,g5⟩|⟨q2,j6⟩
  ·rcases hf with q3|q3
   ·rcases CJet73x16geFarG256Psi73psidx319a0n0T more with q1|q1|q1
    ·rcases costs53 mix hp with ⟨q0,q5⟩|⟨q0,q5,j5⟩|⟨q0,q5,j5⟩|⟨q0,q5⟩
     ·linarith only[x0,q1,ie,m1,w8,w9,m9,q3,w3,uv,bone,m7,m0,m4,q5,bzero,hg]
     ·linarith only[x0,q2,ie,m1,w8,w9,m9,q3,w3,uv,bone,m7,m0,m4,j5,bzero,hg]
     ·exfalso;linarith only[q2,q0]
     ·exfalso;linarith only[q2,q0]
    ·rcases costs53 mix hp with ⟨q0,q5⟩|⟨q0,q5,j5⟩|⟨q0,q5,j5⟩|⟨q0,q5⟩
     ·linarith only[q1,x0,q3,m1,av,w9,m9,ie,w8,w3,uv,bone,m7,m0,m4,q5,bzero,hg]
     ·linarith only[x0,q2,ie,q3,m1,w8,w9,m9,w3,uv,bone,m7,m0,m4,j5,bzero,hg]
     ·exfalso;linarith only[q2,q0]
     ·exfalso;linarith only[q2,q0]
    ·rcases costs53 mix hp with ⟨q0,q5⟩|⟨q0,q5,j5⟩|⟨q0,q5,j5⟩|⟨q0,q5⟩
     ·linarith only[x0,q1,w8,m1,w9,m9,ie,q3,w3,uv,bone,m7,m0,m4,q5,bzero,hg]
     ·linarith only[x0,q2,ie,m1,w8,w9,m9,q1,w3,uv,bone,m7,m0,m4,j5,bzero,hg]
     ·exfalso;linarith only[q2,q0]
     ·exfalso;linarith only[q2,q0]
   ·rcases costs53 mix hp with ⟨q1,q4⟩|⟨q1,q4,j3⟩|⟨q1,q4,j3⟩|⟨q1,q4⟩
    ·linarith only[q2,q3,ie,x0,m1,w9,m9,w4,av,w3,bone,un,m7,m0,m4,q4,bzero,hg]
    ·linarith only[x0,q2,ie,w4,m1,w9,m9,av,q3,w3,bone,un,m7,m0,m4,j3,bzero,hg]
    ·exfalso;linarith only[q2,q1]
    ·exfalso;linarith only[q2,q1]
  ·rcases hf with q3|q3
   ·rcases costs53 mix hp with ⟨q1,q4⟩|⟨q1,q4,j3⟩|⟨q1,q4,j3⟩|⟨q1,q4⟩
    ·exfalso;linarith only[q2,q1]
    ·linarith only[x0,q2,w8,m1,w9,m9,ie,q3,w3,uv,bone,m7,m0,m4,j3,bzero,hg]
    ·exfalso;linarith only[q2,q1]
    ·exfalso;linarith only[q2,q1]
   ·rcases costs53 mix hp with ⟨q1,q4⟩|⟨q1,q4,j3⟩|⟨q1,q4,j3⟩|⟨q1,q4⟩
    ·exfalso;linarith only[q2,q1]
    ·linarith only[x0,q2,ie,w4,m1,w9,m9,av,q3,w3,bone,un,m7,m0,m4,j3,bzero,hg]
    ·exfalso;linarith only[q2,q1]
    ·exfalso;linarith only[q2,q1]
  ·rcases hf with q3|q3
   ·rcases id hp with q1|⟨q1,q4⟩|q1
    ·exfalso;linarith only[q1,q2]
    ·rcases costs53 mix hp with ⟨q0,q5⟩|⟨q0,q5,j5⟩|⟨q0,q5,j5⟩|⟨q0,q5⟩
     ·exfalso;linarith only[q0,q2]
     ·exfalso;linarith only[q5,q2]
     ·linarith only[w3,x0,q3,ie,m1,w9,m9,hg,w8,uv,bone,m7,q4,m4,j5,bzero,q1]
     ·exfalso;linarith only[q1,q0]
    ·rcases costs53 mix hp with ⟨q0,q5⟩|⟨q0,q5,j5⟩|⟨q0,q5,j5⟩|⟨q0,q5⟩
     ·exfalso;linarith only[q0,q1]
     ·exfalso;linarith only[q5,q1]
     ·exfalso;linarith only[q0,q1]
     ·linarith only[w3,x0,q3,ie,m1,w9,m9,hg,w8,uv,bone,m7,m0,m4,q5,bzero,j6]
   ·rcases id hp with q1|⟨q1,q4⟩|q1
    ·exfalso;linarith only[q1,q2]
    ·rcases costs53 mix hp with ⟨q0,q5⟩|⟨q0,q5,j5⟩|⟨q0,q5,j5⟩|⟨q0,q5⟩
     ·exfalso;linarith only[q0,q2]
     ·exfalso;linarith only[q5,q2]
     ·rcases splitGap53 h.modT (by decide) (0) with q6|q6
      ·linarith only[w3,x0,q3,av,ie,m1,w9,m9,w4,hg,q6,un,m7,q4,m4,j5,bzero,q1]
      ·linarith only[q6,x0,q3,bone,ie,m1,w9,m9,w4,hg,un,w3,m7,q4,m4,j5,av,q1]
     ·exfalso;linarith only[q1,q0]
    ·rcases costs53 mix hp with ⟨q0,q5⟩|⟨q0,q5,j5⟩|⟨q0,q5,j5⟩|⟨q0,q5⟩
     ·exfalso;linarith only[q0,q1]
     ·exfalso;linarith only[q5,q1]
     ·exfalso;linarith only[q0,q1]
     ·linarith only[w1,q3,av,ie,m1,hw,her,cm,h.q.he.2,un,bone,m7,m0,m4,q5,bzero,q1]
  ·rcases hf with q3|q3
   ·rcases costs53 mix hp with ⟨q1,q4⟩|⟨q1,q4,j3⟩|⟨q1,q4,j3⟩|⟨q1,q4⟩
    ·exfalso;linarith only[q1,q2]
    ·exfalso;linarith only[q4,q2]
    ·exfalso;linarith only[q1,q2]
    ·linarith only[hw,w1,ie,av,m1,w9,q3,hg,w8,uv,bone,m7,m0,m4,q4,bzero,q2]
   ·rcases costs53 mix hp with ⟨q1,q4⟩|⟨q1,q4,j3⟩|⟨q1,q4,j3⟩|⟨q1,q4⟩
    ·exfalso;linarith only[q1,q2]
    ·exfalso;linarith only[q4,q2]
    ·exfalso;linarith only[q1,q2]
    ·linarith only[w1,q3,av,ie,her,h.q.he.2,hw,cm,m1,bone,un,m7,m0,m4,q4,bzero,q2]
  ·rcases hf with q3|q3
   ·rcases costs53 mix hp with ⟨q1,q4⟩|⟨q1,q4,j3⟩|⟨q1,q4,j3⟩|⟨q1,q4⟩
    ·exfalso;linarith only[q1,q2]
    ·exfalso;linarith only[q4,q2]
    ·exfalso;linarith only[q1,q2]
    ·linarith only[hw,w1,ie,av,m1,w9,q3,hg,w8,uv,bone,m7,m0,m4,q4,bzero,q2]
   ·rcases costs53 mix hp with ⟨q1,q4⟩|⟨q1,q4,j3⟩|⟨q1,q4,j3⟩|⟨q1,q4⟩
    ·exfalso;linarith only[q1,q2]
    ·exfalso;linarith only[q4,q2]
    ·exfalso;linarith only[q1,q2]
    ·linarith only[q2,w1,ie,un,hw,her,h.q.he.2,av,cm,q3,m1,bone,m7,m0,m4,q4,bzero]
 ·intro k r e w a H G c b v i p T u z L xT yT yW yJ h lev hg ie hk hs hv hL hX cost mix jetCost jlog
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have w3:=h.pay.pos;have w4:=h.q.he.1;have w8:=h.q.hv.2;have w9:=h.q.hc;have m1:=h.q.hi;have m7:=h.cz;have m9:=h.b0;have x0:=h.so
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have rv:2*v≤r:=by have :=h.q.hv;have :=h.q.hr;by_cases t:v=1<;>[have :=hv t;skip]<;>omega
  have bzero : 0 ≤ max (T-2) 0 := le_max_right _ _
  have bone : T-2 ≤ max (T-2) 0 := le_max_left _ _
  rcases h.step hg with j2|j2
  ·obtain ⟨M,nu,lmu,xmu,nuq,eqn⟩:=commonBands73 (by decide) j2 cost mix jetCost (by decide) (by decide) (by decide)
   simp only[TSpec62,psiSpec,JSpec72,dSpec,Mode53.spec,gSpec45,pSpec45] at eqn
   rcases eqn with ⟨⟨wax0,wax1⟩,mixCell,jetCell⟩|⟨⟨wax0,wax1,wax2,wax3⟩,mixCell,jetCell⟩|⟨⟨wax0,wax1,wax2,wax3⟩,mixCell,jetCell⟩|⟨⟨wax0,wax1,wax2⟩,mixCell,jetCell⟩
   ·rcases nu with q3|q3
    ·have q1:=q3
     have q0:=q3
     obtain ⟨q6,q9⟩:=mixCell
     linarith only[hk,w4,x0,m1,q3,w9,m9,ie,av,w3,bone,un,m7,wax0,hX,q9,lmu,bzero,hg]
    ·rcases nearDiv53 nuq with q1|⟨q1,q4⟩
     ·have q0:=q3
      have q6:=q3
      obtain ⟨q7,j1⟩:=mixCell
      linarith only[x0,hk,w8,m1,q3,w9,m9,ie,w3,uv,bone,m7,wax0,hX,j1,lmu,bzero,hg]
     ·have q0:=q3
      have q6:=q3
      obtain ⟨q7,j1⟩:=mixCell
      exfalso;linarith only[q4,wax0,hg]
   ·rcases nu with q3|q3
    ·have q1:=q3
     have q0:=q3
     obtain ⟨q6,q9,f2,g3⟩:=mixCell
     linarith only[hk,w4,x0,m1,q3,w9,m9,ie,av,w3,bone,un,m7,wax0,hg,g3,xmu,bzero,wax1]
    ·rcases nearDiv53 nuq with q1|⟨q1,q4⟩
     ·have q0:=q3
      have q6:=q3
      obtain ⟨q7,j1,f1,f6⟩:=mixCell
      linarith only[x0,hk,w8,m1,q3,w9,m9,ie,w3,uv,bone,m7,wax0,hg,f6,xmu,bzero,wax1]
     ·have q0:=q3
      have q6:=q3
      obtain ⟨q7,j1,f1,f6⟩:=mixCell
      exfalso;linarith only[q4,wax0,hg]
   ·rcases nu with q3|q3
    ·have q1:=q3
     have q0:=q3
     obtain ⟨q6,q9,f2,g3⟩:=mixCell
     linarith only[hk,w4,x0,m1,wax0,w9,m9,ie,av,w3,bone,un,m7,hg,q3,xmu,g3,lmu,bzero]
    ·rcases nearDiv53 nuq with q1|⟨q1,q4⟩
     ·have q0:=q3
      have q6:=q3
      obtain ⟨q7,j1,f1,f6⟩:=mixCell
      linarith only[x0,hk,w8,m1,wax0,w9,m9,ie,w3,uv,bone,m7,hg,q3,xmu,f6,lmu,bzero]
     ·have q0:=q3
      have q6:=q3
      obtain ⟨q7,j1,f1,f6⟩:=mixCell
      exfalso;linarith only[q4,wax0,hg]
   ·rcases nu with q3|q3
    ·have q1:=q3
     have q0:=q3
     obtain ⟨q6,q9,f2⟩:=mixCell
     linarith only[hk,re,x0,m1,q3,w9,m9,ie,av,w3,bone,un,m7,rv,cm,f2,xmu,lmu,bzero]
    ·have q1:=q3
     have q0:=q3
     obtain ⟨q6,q9,f2⟩:=mixCell
     obtain ⟨q7,j1,f1⟩:=jetCell
     rcases h.vCases with q8|⟨q8,f4,g4,g2,y6,o5⟩
     ·rcases splitGap53 h.modT (by decide) (0) with j4|j4
      ·linarith only[hk,h.q.hs,w4,q8,j2,h.q.hr,m1,w3,j4,m7,wax1,f2,wax0,ur,cm,bzero]
      ·linarith only[hk,h.q.hs,w4,j4,q8,j2,m1,w3,bone,un,m7,wax1,f2,wax0,h.q.hr,cm]
     ·have vr:=hv q8
      linarith only[x0,hk,j2,m9,m1,ie,w3,uv,y6,m7,wax1,f2,wax0,rv,q8,cm,bzero]
  ·obtain ⟨N,nu3,lmu3,xmu3,nuq3,rest3,eqn3⟩:=jetCost
   obtain ⟨R,nu2,lmu2,xmu2,nuq2,rest2,eqn2⟩:=mix
   obtain ⟨M,nu,lmu,xmu,nuq,rest,eqn⟩:=cost
   have y2:=rest2 (by omega)
   simp only[TSpec62,psiSpec] at y2
   have y3:=rest3 (by omega)
   simp only[JSpec72,dSpec] at y3
   have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   rcases nu3 with q3|q3
   ·rcases nu2 with q1|q1
    ·linarith only[hk,w4,x0,m1,q3,av,m9,ie,cm,w3,bone,un,m7,y2,hX,hL,lmu3,q1,bzero,j2]
    ·linarith only[cm,hk,q1,w4,q3,x0,m9,un,ie,m1,bone,m7,y2,w3,rv,xmu3,av,lmu3,bzero,j2]
   ·rcases nearDiv53 nuq3 with q1|⟨q1,q4⟩
    ·rcases nu2 with q0|q0
     ·linarith only[cm,hk,q3,w4,q0,x0,m9,un,ie,m1,bone,m7,xmu3,w3,lmu2,y2,av,lmu3,bzero,j2]
     ·linarith only[x0,hk,w8,m1,q3,ie,m9,cm,w3,uv,bone,m7,y2,q1,xmu3,lmu3,q0,bzero,j2]
    ·rcases nu2 with q0|q0
     ·linarith only[q1,w4,lmu2,m1,q0,av,m9,ie,cm,w3,bone,un,m7,x0,xmu2,y2,hk,bzero,j2]
     ·linarith only[x0,q1,m1,xmu3,ie,m9,cm,w3,uv,bone,m7,q4,hk,rv,y2,ur,q0,bzero,j2]
 ·intro k r e w a H G c b v i p T u z L xT yT yW yJ h lev hb0 high cost restY mainY restJ mainJ jlog ps73
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have w3:=h.pay.pos;have w4:=h.q.he.1;have m0:=h.q.hL;have m1:=h.q.hi;have m4:=h.q.hX;have m7:=h.cz
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have hg:=high.hi
  have ie:=high.src
  have hw:r+1≤w:=high.hw
  obtain ⟨lm,la,lb⟩:=h.peak high
  have bzero : 0 ≤ max (T-2) 0 := le_max_right _ _
  have bone : T-2 ≤ max (T-2) 0 := le_max_left _ _
  obtain ⟨rest,hb2,hb3,one,se⟩:=cost
  rcases h.bucket hg with j2|⟨j2,f5⟩|⟨j2,f5⟩|⟨j2,f5⟩
  ·have fresh73:4*(k-r+w)≤2*256 ∨ 4*(k-r+w)=3*256 ∧ -3*256≤yW ∨ 4*256≤4*(k-r+w):=by
     have hh73:=ps73 rfl rfl j2
     clear * - hh73 hb0
     omega
   have oneAll:=mainBands73 (by decide) (one j2) (mainY j2) (mainJ j2)
   simp only[JSpec72,dSpec,TSpec62,psiSpec,Mode53.spec,gSpec45,pSpec45] at oneAll
   rcases oneAll with ⟨⟨wax0,wax1,wax2,wax3⟩,mixCell,jetCell⟩|⟨⟨wax0,wax1,wax2⟩,mixCell,jetCell⟩|⟨⟨wax0,wax1,wax2⟩,mixCell,jetCell⟩|⟨⟨wax0,wax1⟩,mixCell,jetCell⟩|⟨⟨wax0,wax1,wax2,wax3⟩,mixCell,jetCell⟩|⟨⟨wax0,wax1,wax2⟩,mixCell,jetCell⟩|⟨⟨wax0,wax1,wax2,_⟩,mixCell,jetCell⟩|⟨⟨wax0,wax1⟩,mixCell,jetCell⟩
   ·exfalso;linarith only[hw,high.eq,h.b0,h.q.hv.2,h.q.hv.1,h.so,h.q.ha,wax0,hg]
   ·exfalso;linarith only[h.q.hv.1,h.q.ha,h.q.hv.2,wax0,h.b0,hw,h.so,high.eq,hg]
   ·obtain ⟨q3,j0,j9⟩:=mixCell
    linarith only[hw,av,h.q.hv.1,bone,ie,h.so,h.q.hc,h.b0,h.q.ha,hg,high.eq,h.pay.pos,h.cz,wax1,h.q.hX,j9,bzero,wax0]
   ·rcases fresh73 with q3|⟨q3,j0⟩|q3
    ·exfalso;linarith only[q3,wax0]
    ·linarith only[ie,high.eq,av,h.so,h.q.he.1,h.q.hi,h.q.hc,h.b0,h.pay.pos,hg,bone,un,h.cz,h.q.hL,h.q.hX,j0,bzero,wax0]
    ·exfalso;linarith only[wax0,q3]
   ·obtain ⟨q3,j0,j9,f0⟩:=jetCell
    obtain ⟨q1,q4,j3,j7⟩:=mixCell
    linarith only[h.b0,high.eq,h.so,h.q.he.1,h.q.hi,h.q.hc,ie,h.pay.pos,av,bone,un,h.cz,wax1,wax2,j7,hg,bzero,wax0]
   ·obtain ⟨q3,j0,j9⟩:=mixCell
    rcases splitGap53 h.modT (by decide) (0) with q1|q1
    ·rcases splitGap53 h.q.hp (by decide) (89) with q0|q0
     ·rcases step53 k (165) with q6|q6
      ·exfalso;linarith only[high.eq,h.q.hv.1,h.q.hv.2,h.q.ha,h.so,h.b0,hg,q6,wax0]
      ·linarith only[la,h.b0,av,q6,high.eq,h.q.hc,h.q.he.2,h.pay.pos,hg,q0,q1,un,h.cz,h.q.hL,wax1,j9,bzero,wax0]
     ·rcases h.uCases with q6|⟨q6,q9,f2,g3,g8⟩
      ·rcases h.vCases with q7|⟨q7,j1,f1,f6,g9,o3⟩
       ·rcases h.highCash64 high with ⟨q8,f4⟩|q8|⟨q8,f4,g4,g2⟩|⟨q8,f4,g4,g2⟩
        ·exfalso;linarith only[q8,q6,q1]
        ·linarith only[high.eq,q0,h.pay.pos,h.q.he.1,h.q.hi,j2,q6,cm,q7,q1,h.cz,h.q.hL,wax1,j9,q8,bzero,wax0]
        ·linarith only[q1,high.eq,h.q.he.1,h.so,h.q.hi,h.q.hc,h.b0,hg,h.pay.pos,q6,f4,h.cz,h.q.hL,wax1,j9,q7,bzero,wax0]
        ·linarith only[h.pay.floor,h.q.he.2,high.eq,h.so,h.q.hv.2,h.q.hc,h.b0,g4,hg,q6,q1,h.cz,h.q.hL,wax1,j9,h.q.hv.1,bzero,wax0]
       ·linarith only[cm,high.eq,q0,h.pay.pos,ie,j2,j1,h.q.hi,q1,h.cz,h.q.hL,wax1,j9,q6,bzero,wax0]
      ·rcases splitGap53 h.q.hp (by decide) (90) with q7|q7
       ·rcases step53 r (180) with q8|q8
        ·exfalso;linarith only[h.b0,high.eq,h.q.hv.1,f2,ie,h.so,q0,hg,q8,wax0]
        ·linarith only[q7,high.eq,q8,f2,uv,h.q.hc,h.pay.pos,h.so,hg,h.q.hv.1,q1,h.cz,h.q.hL,wax1,j9,h.b0,bzero,wax0]
       ·linarith only[h.q.hi,q7,h.so,h.b0,j2,h.q.he.1,uv,q9,cm,q1,h.cz,h.q.hL,wax1,j9,h.pay.pos,bzero,wax0]
    ·rcases splitGap53 h.q.hp (by decide) (89) with q0|q0
     ·rcases step53 k (165) with q6|q6
      ·exfalso;linarith only[high.eq,h.q.hv.1,h.q.hv.2,h.q.ha,h.b0,hg,q6,h.so,wax0]
      ·linarith only[la,h.b0,av,q1,q6,high.eq,h.q.hc,h.q.he.2,h.pay.pos,hg,bone,un,h.cz,h.q.hL,wax1,j9,q0,wax0]
     ·rcases h.vCases with q6|⟨q6,q9,f2,g3,g8,y4⟩
      ·linarith only[bone,q0,h.pay.pos,h.q.he.1,h.q.hi,j2,h.b0,un,q1,q6,cm,h.cz,h.q.hL,wax1,j9,h.so,wax0]
      ·exfalso;linarith only[q1,un,g8]
   ·rcases h.mains60 high with ⟨q3,j0⟩|⟨q3,j0,j9,f0⟩|⟨q3,j0,j9,f0⟩|⟨q3,j0,j9,f0,g0⟩|⟨q3,j0,j9,f0,g0⟩
    ·rcases h.cash67 with q1|⟨q1,q4⟩
     ·exfalso;linarith only[q3,q1]
     ·obtain ⟨q0,q5,j5,_⟩:=mixCell
      linarith only[j0,cm,high.eq,ie,bone,j2,lm,q4,high.w2,av,h.cz,wax1,h.q.hX,j5,uv,h.q.hi,wax0]
    ·obtain ⟨q1,q4,j3,_⟩:=mixCell
     rcases splitGap53 h.q.hp (by decide) (85) with q0|q0
     ·rcases step53 r (170) with q6|q6
      ·exfalso;linarith only[h.q.hv.1,h.q.hv.2,j0,q6,lm,hg,high.eq,h.q.ha]
      ·rcases h.vCases with q7|⟨q7,j1,f1,f6,g9,o3⟩
       ·rcases step53 p (798) with q8|q8
        ·exfalso;linarith only[f0,high.eq,h.q.hv.2,h.q.hv.1,j2,j0,h.q.he.2,q8,q0,wax0]
        ·rcases step53 k (213) with j4|j4
         ·linarith only[high.eq,q0,j4,h.q.hv.2,q6,j2,cm,q8,j9,q3,ut,h.cz,wax1,h.q.hX,j3,bzero,wax0]
         ·linarith only[f0,q0,h.q.hi,av,h.q.he.2,hg,h.q.hc,j4,high.eq,q3,un,h.cz,wax1,h.q.hX,j3,bzero,wax0]
       ·exfalso;linarith only[high.eq,q7,j1,high.w2,hg,h.q.hv.2,q0,h.q.he.2]
     ·rcases h.vCases with q6|⟨q6,q9,f2,g3,g8,y4⟩
      ·linarith only[f0,high.eq,q6,h.q.he.1,h.q.hi,j2,j0,cm,q3,ut,h.cz,wax1,h.q.hX,j3,q0,bzero,wax0]
      ·linarith only[f0,ie,q6,high.eq,j2,h.q.hi,cm,q0,uv,q3,h.cz,wax1,h.q.hX,j3,q9,bzero,wax0]
    ·rcases h.vCases with q1|⟨q1,q4,j3,j7,f8,o0⟩
     ·obtain ⟨q0,q5,j5,_⟩:=mixCell
      rcases step53 k (213) with q6|q6
      ·exfalso;linarith only[lm,q1,j2,h.q.he.2,j0,q6,high.eq,wax0]
      ·linarith only[f0,high.eq,j9,h.q.he.2,cm,h.q.hc,q6,q1,q3,ut,h.cz,wax1,h.q.hX,j5,h.q.hi,bzero,wax0]
     ·exfalso;linarith only[h.q.hi,j9,high.w2,h.q.he.2,q1,q4]
    ·obtain ⟨q1,q4,j3,_⟩:=mixCell
     linarith only[f0,h.q.hi,h.q.he.1,high.eq,lm,j2,j0,cm,q3,ut,h.cz,wax1,h.q.hX,j3,ie,bzero,wax0]
    ·obtain ⟨q1,q4,j3,_⟩:=mixCell
     linarith only[f0,h.q.he.1,cm,j0,high.eq,j2,h.q.hi,lm,q3,ut,h.cz,wax1,h.q.hX,j3,ie,bzero,wax0]
   ·rcases se j2 wax0 with ⟨eq7,y7⟩|ge8
    ·simp only at y7
     rcases h.mains60 high with ⟨q3,j0⟩|⟨q3,j0,j9,f0⟩|⟨q3,j0,j9,f0⟩|⟨q3,j0,j9,f0,g0⟩|⟨q3,j0,j9,f0,g0⟩
     ·rcases h.cash67 with q1|⟨q1,q4⟩
      ·exfalso;linarith only[q3,q1]
      ·obtain ⟨q0,q5⟩:=mixCell
       linarith only[j0,cm,ie,high.eq,j2,bone,q4,high.w2,lm,av,h.cz,h.q.hL,h.q.hX,q5,uv,h.q.hi,wax0]
     ·obtain ⟨q1,q4⟩:=mixCell
      linarith only[f0,high.eq,h.q.hi,j0,h.q.he.1,j2,cm,ie,q3,ut,h.cz,h.q.hL,h.q.hX,q4,high.w2,bzero,wax0]
     ·rcases h.vCases with q1|⟨q1,q4,j3,j7,f8,o0⟩
      ·obtain ⟨q0,q5⟩:=mixCell
       linarith only[f0,cm,h.q.ha,lm,j2,h.q.hi,j0,q1,q3,ut,h.cz,h.q.hL,h.q.hX,q5,high.eq,bzero,wax0]
      ·exfalso;linarith only[h.q.hi,j9,high.w2,h.q.he.2,q1,q4]
     ·obtain ⟨q1,q4⟩:=mixCell
      linarith only[f0,h.q.hi,h.q.he.1,high.eq,lm,j2,j0,cm,q3,ut,h.cz,h.q.hL,h.q.hX,q4,ie,bzero,wax0]
     ·obtain ⟨q1,q4⟩:=mixCell
      linarith only[f0,h.q.hi,cm,j0,h.q.he.1,j2,high.eq,lm,q3,ut,h.cz,h.q.hL,h.q.hX,q4,ie,bzero,wax0]
    ·rcases h.mains60 high with ⟨q3,j0⟩|⟨q3,j0,j9,f0⟩|⟨q3,j0,j9,f0⟩|⟨q3,j0,j9,f0,g0⟩|⟨q3,j0,j9,f0,g0⟩
     ·rcases h.cash67 with q1|⟨q1,q4⟩
      ·exfalso;linarith only[q3,q1]
      ·obtain ⟨q0,q5⟩:=mixCell
       linarith only[j0,cm,ie,high.eq,j2,bone,q4,high.w2,av,lm,h.cz,h.q.hL,h.q.hX,q5,uv,h.q.hi,ge8]
     ·obtain ⟨q1,q4⟩:=mixCell
      linarith only[f0,high.eq,ie,j0,h.q.he.1,j2,cm,h.q.hi,high.w2,q3,ut,h.cz,h.q.hL,h.q.hX,q4,bzero,ge8]
     ·rcases h.vCases with q1|⟨q1,q4,j3,j7,f8,o0⟩
      ·obtain ⟨q0,q5⟩:=mixCell
       linarith only[f0,h.q.hi,cm,h.q.ha,j2,lm,j0,q1,q3,ut,h.cz,h.q.hL,h.q.hX,q5,high.eq,bzero,ge8]
      ·exfalso;linarith only[high.w2,j9,h.q.hi,h.q.he.2,q1,q4]
     ·obtain ⟨q1,q4⟩:=mixCell
      linarith only[f0,lm,h.q.he.1,high.eq,j0,j2,h.q.hi,cm,q3,ut,h.cz,h.q.hL,h.q.hX,q4,ie,bzero,ge8]
     ·obtain ⟨q1,q4⟩:=mixCell
      linarith only[f0,h.q.hi,cm,j0,h.q.he.1,j2,high.eq,lm,q3,ut,h.cz,h.q.hL,h.q.hX,q4,ie,bzero,ge8]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   have y3:=restJ (by omega)
   simp only[JSpec72,dSpec] at y3
   have y2:=restY (by omega)
   simp only[TSpec62,psiSpec] at y2
   rcases hb2 j2 with q3|⟨q3,j0⟩|q3
   ·linarith only[av,high.eq,w4,f5,m1,q3,h.b0,ie,h.so,w3,bone,un,m7,m0,m4,y2,bzero,j2]
   ·linarith only[h.so,m1,av,f5,high.eq,w4,h.b0,w3,j2,ie,bone,un,m7,j0,m4,y2,bzero,q3]
   ·rcases h.mains60 high with ⟨q1,q4⟩|⟨q1,q4,j3,j7⟩|⟨q1,q4,j3,j7⟩|⟨q1,q4,j3,j7,f8⟩|⟨q1,q4,j3,j7,f8⟩
    ·linarith only[q4,f5,high.w2,lm,av,ie,j2,high.eq,bone,m1,m7,m0,m4,y2,uv,h.pay.floor,q3]
    ·rcases splitGap53 h.q.hp (by decide) (170) with q0|q0
     ·rcases step53 p (373) with q6|q6
      ·exfalso;linarith only[j7,h.q.hv.1,h.q.hv.2,q6,high.eq,q4,j2,h.q.he.2,q0,q3]
      ·linarith only[q3,av,j3,f5,h.q.ha,q6,q0,j2,h.q.hv.1,high.eq,q1,high.w2,m7,m0,m4,y2,bzero]
     ·rcases h.vCases with q6|⟨q6,q9,f2,g3,g8,y4⟩
      ·linarith only[j7,high.eq,q6,f5,m1,w4,q4,j2,q1,ut,m7,m0,m4,y2,q0,bzero,q3]
      ·linarith only[j7,high.eq,high.w2,f5,m1,q6,ie,j2,uv,q1,m7,m0,m4,y2,q9,bzero,q3]
    ·rcases h.vCases with q0|⟨q0,q5,j5,j8,g1,g7⟩
     ·linarith only[j7,f5,j2,h.q.ha,lm,m1,q4,q0,q1,ut,m7,m0,m4,y2,high.eq,bzero,q3]
     ·exfalso;linarith only[j3,m1,high.w2,h.q.he.2,q0,q5]
    ·linarith only[j7,m1,j2,high.eq,lm,q4,w4,f5,q1,ut,m7,m0,m4,y2,ie,bzero,q3]
    ·linarith only[j7,f5,m1,q4,high.eq,w4,j2,lm,q1,ut,m7,m0,m4,y2,ie,bzero,q3]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   have y3:=restJ (by omega)
   simp only[JSpec72,dSpec] at y3
   have y2:=restY (by omega)
   simp only[TSpec62,psiSpec] at y2
   rcases hb3 j2 with q3|⟨q3,j0,j9⟩|q3
   ·linarith only[av,f5,w4,q3,m1,high.eq,h.b0,ie,h.so,w3,bone,un,m7,m0,m4,y2,bzero,j2]
   ·linarith only[w3,f5,m1,av,w4,high.eq,high.w2,h.b0,ie,h.q.ha,bone,h.so,m7,j0,j9,y2,bzero,j2]
   ·linarith only[q3,j2,m1,lm,ie,high.eq,h.pay.floor,cm,high.w2,av,bone,m7,m0,m4,y2,uv,bzero]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   have y3:=restJ (by omega)
   simp only[JSpec72,dSpec] at y3
   have y2:=restY (by omega)
   simp only[TSpec62,psiSpec] at y2
   linarith only[av,high.eq,w4,high.w2,f5,ie,h.b0,m1,h.so,w3,bone,un,m7,m0,m4,y2,bzero,j2]
end ProximityPrize.SubmissionBinaryLower.B6430Wall1R.Point39
end
section
namespace ProximityPrize.SubmissionBinaryLower
section
set_option maxHeartbeats 40000000
set_option maxRecDepth 8000
end
end ProximityPrize.SubmissionBinaryLower
namespace ProximityPrize.SubmissionBinaryLower.B6430Wall1R.Point39
set_option autoImplicit false
set_option maxHeartbeats 49000000
set_option maxRecDepth 7200
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
theorem G256Psi73psidx351a0n0R:JRulesB72 .d .psi 256 ⟨6915938453748637455843840,6915938453748637455843840,-9587307834240426411196416,1988631221430746828378960,4766078143645921621139120,-6754709365076668449518080,-1005196336404980139625136,0,174582035465937342788862,0,161916079650425523877376,80614544335984503162880,-3020584298470906373823862,148711431206287369040800,294539215341349587918190,107814317620099500271500,0⟩ 251299084101245034906284 5594989818869655949449:=by
 constructor
 ·intro k r e w a H c b v i p T u z L xT yT yW yJ h lev hb0 hz cost mix jetCost jzero hdz ps73
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have t9:=h.pay.pole.1;have w3:=h.pay.pos;have w4:=h.q.he.1;have w6:=h.q.he.2;have w7:=h.q.hv.1;have w8:=h.q.hv.2;have w9:=h.q.hc;have m0:=h.q.hL;have m1:=h.q.hi;have m2:=h.q.hr;have m4:=h.q.hX;have m6:=h.limit;have m7:=h.cz;have m9:=h.b0;have x0:=h.so
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ez,ezr,erz,kz,kwz,az,ar⟩:=h.noG hz
  have bzero : 0 ≤ max (T-2) 0 := le_max_right _ _
  have bone : T-2 ≤ max (T-2) 0 := le_max_left _ _
  have cashZ : 256≤z ∨ 4*(k-r+w)≤ -3*256 ∨ (4*(k-r+w)= -2*256 ∧ 4*256≤yJ ∧ -4*256≤yW) ∨ (4*(k-r+w)= -256 ∧ 2*256≤yJ) ∨ 0≤4*(k-r+w):=by
    by_cases hz72:z=0
    ·have hh:=jzero rfl hz72
     have hh73:=ps73 rfl hz72
     clear * - hh hb0 hh73
     omega
    have hpz:=h.cz
    clear * - hpz hdz hz72
    omega
  change Zero45 _ _ _ _ _ at cost
  rcases cost with ⟨q2,j6,g5,y1⟩|⟨q2,j6⟩|⟨q2,j6⟩|⟨q2,j6⟩|⟨q2,j6⟩
  ·have mixZ:=pickZero73_0 (by decide) q2 mix
   try simp only[TSpec62,psiSpec] at mixZ
   rcases mixZ with ⟨q3,j0,j9,f0⟩|⟨q3,j0,j9,f0,g0⟩
   ·have jetCostZ:=pickZero73_0 (by decide) q2 jetCost
    try simp only[JSpec72,dSpec] at jetCostZ
    rcases jetCostZ with ⟨q1,q4,j3,j7⟩|⟨q1,q4,j3,j7,f8⟩
    ·linarith only[q2,re,erz,ezr,w9,m1,w3,t9,w7,m7,j6,g5,f0,j7,bzero]
    ·linarith only[q2,re,erz,ezr,w9,m1,w3,t9,w7,j6,g5,f0,f8,bzero,j7]
   ·have jetCostZ:=pickZero73_0 (by decide) q2 jetCost
    try simp only[JSpec72,dSpec] at jetCostZ
    rcases jetCostZ with ⟨q1,q4,j3,j7⟩|⟨q1,q4,j3,j7,f8⟩
    ·linarith only[q2,re,erz,ezr,w9,m1,w3,t9,w7,j6,g5,g0,j7,bzero,f0]
    ·linarith only[q2,re,erz,ezr,w9,m1,w3,t9,w7,j6,g5,g0,f8,bzero,f0]
  ·have mixZ:=pickZero73_1 (by decide) q2 mix
   try simp only[TSpec62,psiSpec] at mixZ
   rcases mixZ with ⟨q3,j0⟩|⟨q3,j0,j9⟩
   ·have jetCostZ:=pickZero73_1 (by decide) q2 jetCost
    try simp only[JSpec72,dSpec] at jetCostZ
    rcases jetCostZ with ⟨q1,q4⟩|⟨q1,q4,j3⟩
    ·rcases h.zeros60 with ⟨q0,q5⟩|⟨q0,q5⟩|⟨q0,q5,j5,j8⟩|⟨q0,q5,j5,j8⟩|⟨q0,q5,j5,j8⟩|⟨q0,q5,j5,j8⟩|⟨q0,q5,j5,j8⟩
     ·linarith only[q5,hz.hw,ez,az,m2,w9,erz,w8,bone,ezr,m7,m0,m4,j0,q4,q0,q2]
     ·linarith only[rb,m6,ez,ezr,w8,w9,q5,q0,ut,m7,m0,m4,j0,m1,q4,bzero,q2]
     ·rcases h.zero67plus with q6|q6|q6|q6|⟨q6,q9⟩|q6|q6|q6
      ·exfalso;linarith only[q6,q0]
      ·exfalso;linarith only[q5,q6]
      ·linarith only[j8,ezr,w7,erz,w9,hz.hw,j5,t9,un,m7,m0,m4,j0,q6,q4,bzero,q2]
      ·linarith only[q6,erz,w8,w9,hz.hw,m2,w4,q0,ut,m7,m0,m4,j0,m6,q4,bzero,q2]
      ·linarith only[q6,t9,w7,w9,ezr,m6,w8,erz,un,m7,m0,m4,j0,w4,q4,bzero,q2]
      ·linarith only[q6,w8,w7,ezr,q0,w9,erz,w4,j5,ut,m7,m0,m4,j0,q4,bzero,q2]
      ·linarith only[q6,w8,t9,m2,w9,w4,erz,ezr,w7,m7,m0,m4,j0,m6,q4,bzero,q2]
      ·linarith only[q6,w8,m6,erz,w7,w9,w4,t9,m2,m7,m0,m4,j0,ezr,q4,bzero,q2]
     ·rcases h.zero66 with q6|q6|q6|q6
      ·exfalso;linarith only[q6,q0]
      ·exfalso;linarith only[q5,q6]
      ·rcases h.zero67plus with q7|q7|q7|q7|⟨q7,j1⟩|q7|q7|q7
       ·exfalso;linarith only[q7,q0]
       ·exfalso;linarith only[q5,q7]
       ·rcases h.zero67 with q8|q8|q8|⟨q8,f4⟩|q8|q8|q8
        ·exfalso;linarith only[q8,q0]
        ·exfalso;linarith only[q5,q8]
        ·linarith only[j8,m2,w4,erz,w9,ezr,q8,t9,w7,m7,m0,m4,j0,q7,q4,bzero,q2]
        ·linarith only[j8,f4,w4,m2,w9,ezr,erz,t9,w7,m7,m0,m4,j0,q7,q4,bzero,q2]
        ·linarith only[j8,q8,w4,m2,w9,ezr,erz,t9,w7,m7,m0,m4,j0,q7,q4,bzero,q2]
        ·linarith only[q8,m2,w4,erz,w9,ezr,j8,t9,w7,m7,m0,m4,j0,q7,q4,bzero,q2]
        ·linarith only[q8,m2,j8,w4,w9,ezr,erz,t9,w7,m7,m0,m4,j0,q7,q4,bzero,q2]
       ·linarith only[q7,w4,w7,m2,w9,w8,m6,q0,ut,m7,m0,m4,j0,erz,q4,bzero,q2]
       ·linarith only[m6,j1,erz,w9,q0,w8,w4,w7,ut,m7,m0,m4,j0,m2,q4,bzero,q2]
       ·linarith only[q7,w4,j8,w9,q0,w8,erz,w7,ut,m7,m0,m4,j0,m2,q4,bzero,q2]
       ·linarith only[q7,erz,w4,w8,w9,q0,m6,w7,ut,m7,m0,m4,j0,m2,q4,bzero,q2]
       ·linarith only[q7,erz,m6,w4,w9,q0,w8,w7,ut,m7,m0,m4,j0,m2,q4,bzero,q2]
      ·linarith only[j8,q6,erz,ezr,w9,m1,w6,t9,un,m7,m0,m4,j0,w7,q4,bzero,q2]
     ·linarith only[j8,w8,q0,erz,w9,j5,ez,w7,ut,m7,m0,m4,j0,m2,q4,bzero,q2]
     ·rcases h.vCases with q6|⟨q6,q9,f2,g3,g8,y4⟩
      ·rcases h.noGPay with q7|⟨q7,j1⟩|q7
       ·exfalso;linarith only[x0,hz.hw,w4,q7,w8,m9,az,w7,q2]
       ·exfalso;linarith only[q7,q0]
       ·rcases h.alignedZero73 q0 q5 with ⟨q8,alignedPay⟩|⟨⟨q8,f4⟩,alignedPay⟩|⟨q8,alignedPay⟩|⟨q8,alignedPay⟩|⟨q8,alignedPay⟩
        ·rcases alignedPay with j4|j4
         ·linarith only[j8,m2,w4,ezr,w9,hz.hw,q8,erz,ut,m7,m0,m4,j0,j4,q4,bzero,q2]
         ·linarith only[m6,j4,ez,w7,w9,w4,m2,q0,ut,m7,m0,m4,j0,erz,q4,bzero,q2]
        ·rcases alignedPay with j4|⟨j4,f7⟩
         ·linarith only[f4,erz,q8,w4,w9,m2,ezr,t9,w7,m7,m0,m4,j0,j4,q4,bzero,q2]
         ·linarith only[f7,erz,m2,w4,w9,m6,ezr,t9,w7,m7,m0,m4,j0,w8,q4,bzero,q2]
        ·linarith only[j8,q8,w4,m2,w9,erz,w8,hz.hw,q0,ut,m7,m0,m4,j0,q4,bzero,q2]
        ·rcases alignedPay with j4|j4
         ·linarith only[q8,m2,w4,erz,w9,ezr,j8,t9,w7,m7,m0,m4,j0,j4,q4,bzero,q2]
         ·linarith only[j4,m2,w7,w8,w9,erz,m6,hz.hw,q0,ut,m7,m0,m4,j0,q4,bzero,q2]
        ·rcases alignedPay with j4|j4
         ·linarith only[q8,m2,w4,ezr,w9,j8,erz,t9,w7,m7,m0,m4,j0,j4,q4,bzero,q2]
         ·linarith only[j4,m2,m6,w7,w9,erz,w8,hz.hw,q0,ut,m7,m0,m4,j0,q4,bzero,q2]
      ·obtain ⟨ve,vr,vw,_⟩:=hz.hv q6
       rcases h.noGPay with q7|⟨q7,j1⟩|q7
       ·exfalso;linarith only[vw,w4,vr,w8,j5,q6,q7,q2]
       ·exfalso;linarith only[q7,q0]
       ·rcases h.zero67 with q8|q8|q8|⟨q8,f4⟩|q8|q8|q8
        ·exfalso;linarith only[q8,q0]
        ·exfalso;linarith only[q8,q5]
        ·linarith only[j8,m1,ez,ezr,w9,vr,q8,un,t9,m7,m0,m4,j0,q9,q4,bzero,q2]
        ·linarith only[j8,f4,vr,ez,w9,m1,w4,uv,ut,m7,m0,m4,j0,q9,q4,bzero,q2]
        ·linarith only[j8,q8,ez,vr,w9,m1,w8,uv,ut,m7,m0,m4,j0,q9,q4,bzero,q2]
        ·linarith only[q8,vr,ez,w8,w9,m1,j8,uv,ut,m7,m0,m4,j0,q9,q4,bzero,q2]
        ·linarith only[q8,vr,ez,m1,w9,j8,w8,uv,ut,m7,m0,m4,j0,q9,q4,bzero,q2]
     ·rcases h.vCases with q6|⟨q6,q9,f2,g3,g8,y4⟩
      ·rcases h.noGPay with q7|⟨q7,j1⟩|q7
       ·exfalso;linarith only[x0,hz.hw,w4,q7,w8,m9,az,w7,q2]
       ·exfalso;linarith only[q7,q0]
       ·rcases h.alignedZero73 q0 q5 with ⟨q8,alignedPay⟩|⟨⟨q8,f4⟩,alignedPay⟩|⟨q8,alignedPay⟩|⟨q8,alignedPay⟩|⟨q8,alignedPay⟩
        ·rcases alignedPay with j4|j4
         ·linarith only[j8,m2,w4,ezr,w9,erz,q8,ut,hz.hw,m7,m0,m4,j0,j4,q4,bzero,q2]
         ·linarith only[m6,j4,ez,w7,w9,w4,m2,q0,ut,m7,m0,m4,j0,erz,q4,bzero,q2]
        ·rcases alignedPay with j4|⟨j4,f7⟩
         ·linarith only[j8,f4,w4,m2,w9,ezr,erz,t9,w7,m7,m0,m4,j0,j4,q4,bzero,q2]
         ·linarith only[f7,w4,m2,m6,w9,ezr,erz,t9,w7,m7,m0,m4,j0,w8,q4,bzero,q2]
        ·linarith only[j8,q8,hz.hw,m2,w9,erz,w8,q0,ut,m7,m0,m4,j0,w4,q4,bzero,q2]
        ·rcases alignedPay with j4|j4
         ·linarith only[q8,erz,w4,m2,w9,ezr,j8,t9,w7,m7,m0,m4,j0,j4,q4,bzero,q2]
         ·linarith only[j4,w8,hz.hw,m2,w9,erz,m6,q0,ut,m7,m0,m4,j0,w7,q4,bzero,q2]
        ·rcases alignedPay with j4|j4
         ·linarith only[q8,ezr,w4,m2,w9,j8,erz,t9,w7,m7,m0,m4,j0,j4,q4,bzero,q2]
         ·linarith only[j4,erz,w7,m2,w9,m6,w8,q0,ut,m7,m0,m4,j0,hz.hw,q4,bzero,q2]
      ·obtain ⟨ve,vr,vw,_⟩:=hz.hv q6
       linarith only[j8,rb,ez,vr,w8,w9,m1,ut,q0,m7,m0,m4,j0,q9,q4,bzero,q2]
    ·rcases h.zeros60 with ⟨q0,q5⟩|⟨q0,q5⟩|⟨q0,q5,j5,j8⟩|⟨q0,q5,j5,j8⟩|⟨q0,q5,j5,j8⟩|⟨q0,q5,j5,j8⟩|⟨q0,q5,j5,j8⟩
     ·linarith only[q4,hz.hw,ez,az,m2,w9,erz,w8,bone,ezr,q5,m0,m4,j0,j3,q0,q2]
     ·linarith only[q4,m6,ez,ezr,w8,w9,q5,q0,ut,rb,m0,m4,j0,m1,j3,bzero,q2]
     ·linarith only[q4,erz,w7,w8,w9,hz.hw,m2,q0,ut,j8,m0,m4,j0,m6,j3,bzero,q2]
     ·linarith only[q4,ezr,ez,erz,w9,w7,w6,t9,un,j8,m0,m4,j0,m6,j3,bzero,q2]
     ·linarith only[q4,w8,q0,erz,w9,j5,ez,w7,ut,j8,m0,m4,j0,m2,j3,bzero,q2]
     ·linarith only[q4,rb,ez,ezr,q0,w9,m6,uv,w4,j8,m0,m4,j0,m1,j3,bzero,q2]
     ·linarith only[q4,rb,ez,ezr,w4,w9,m6,t9,un,j8,m0,m4,j0,m1,j3,bzero,q2]
   ·have jetCostZ:=pickZero73_1 (by decide) q2 jetCost
    try simp only[JSpec72,dSpec] at jetCostZ
    rcases jetCostZ with ⟨q1,q4⟩|⟨q1,q4,j3⟩
    ·linarith only[j0,hz.hw,ez,ezr,w9,uv,w8,um,bone,rb,m0,m4,j9,q4,bzero,q2]
    ·linarith only[j0,hz.hw,ez,ezr,w9,uv,w8,um,bone,rb,m0,m4,j9,j3,bzero,q2]
  ·have mixZ:=pickZero73_2 (by decide) q2 mix
   try simp only[TSpec62,psiSpec] at mixZ
   rcases mixZ with ⟨q3,j0⟩
   ·have jetCostZ:=pickZero73_2 (by decide) q2 jetCost
    try simp only[JSpec72,dSpec] at jetCostZ
    rcases jetCostZ with ⟨q1,q4⟩
    ·rcases h.zeros60 with ⟨q0,q5⟩|⟨q0,q5⟩|⟨q0,q5,j5,j8⟩|⟨q0,q5,j5,j8⟩|⟨q0,q5,j5,j8⟩|⟨q0,q5,j5,j8⟩|⟨q0,q5,j5,j8⟩
     ·linarith only[q5,hz.hw,ez,az,m2,w9,erz,w8,bone,ezr,m7,m0,m4,j0,q4,q0,q2]
     ·linarith only[rb,m6,ez,ezr,w8,w9,q5,q0,ut,m7,m0,m4,j0,m1,q4,bzero,q2]
     ·linarith only[j8,erz,w7,w8,w9,hz.hw,m2,q0,ut,m7,m0,m4,j0,m6,q4,bzero,q2]
     ·linarith only[j8,ezr,ez,erz,w9,w7,w6,t9,un,m7,m0,m4,j0,m6,q4,bzero,q2]
     ·linarith only[j8,w8,q0,erz,w9,j5,ez,w7,ut,m7,m0,m4,j0,m2,q4,bzero,q2]
     ·linarith only[j8,rb,ez,ezr,q0,w9,m6,uv,w4,m7,m0,m4,j0,m1,q4,bzero,q2]
     ·linarith only[j8,rb,ez,ezr,w4,w9,m6,t9,un,m7,m0,m4,j0,m1,q4,bzero,q2]
  ·have mixZ:=pickZero73_3 (by decide) q2 mix
   try simp only[TSpec62,psiSpec] at mixZ
   rcases mixZ with ⟨q3,j0⟩
   ·have jetCostZ:=pickZero73_3 (by decide) q2 jetCost
    try simp only[JSpec72,dSpec] at jetCostZ
    rcases jetCostZ with ⟨q1,q4⟩
    ·linarith only[rb,hz.hw,ezr,w9,uv,w8,um,bone,m7,m0,m4,j0,ez,q4,bzero,q2]
  ·have mixZ:=pickZero73_4 (by decide) q2 mix
   try simp only[TSpec62,psiSpec] at mixZ
   rcases mixZ with ⟨q3,j0,j9⟩|⟨q3,j0,j9⟩|⟨q3,j0⟩
   ·have jetCostZ:=pickZero73_4 (by decide) q2 jetCost
    try simp only[JSpec72,dSpec] at jetCostZ
    rcases jetCostZ with ⟨q1,q4,j3⟩|⟨q1,q4,j3⟩|⟨q1,q4⟩
    ·linarith only[ez,kwz,w9,m1,uk,w3,uv,ut,m7,m0,j0,j9,kz,j3,bzero,q2]
    ·linarith only[q4,ez,kwz,w9,m1,uk,w3,uv,ut,m0,j0,j9,kz,j3,bzero,q2]
    ·exfalso;linarith only[q3,q1]
   ·have jetCostZ:=pickZero73_4 (by decide) q2 jetCost
    try simp only[JSpec72,dSpec] at jetCostZ
    rcases jetCostZ with ⟨q1,q4,j3⟩|⟨q1,q4,j3⟩|⟨q1,q4⟩
    ·linarith only[j0,ez,kwz,w9,m1,uk,w3,uv,ut,m0,q4,j9,kz,j3,bzero,q2]
    ·linarith only[j0,ez,kwz,w9,m1,uk,w3,uv,ut,m0,m4,j9,kz,j3,bzero,q2]
    ·exfalso;linarith only[q3,q1]
   ·have jetCostZ:=pickZero73_4 (by decide) q2 jetCost
    try simp only[JSpec72,dSpec] at jetCostZ
    rcases jetCostZ with ⟨q1,q4,j3⟩|⟨q1,q4,j3⟩|⟨q1,q4⟩
    ·exfalso;linarith only[q1,q3]
    ·exfalso;linarith only[q1,q3]
    ·rcases cashZ with q0|q0|⟨q0,q5,j5⟩|⟨q0,q5⟩|q0
     ·rcases h.vCases with q6|⟨q6,q9,f2,g3,g8,y4⟩
      ·rcases h.fix with q7|⟨q7,j1,f1⟩
       ·rcases splitGap53 h.q.hp (by decide) (63) with q8|q8
        ·exfalso;linarith only[kwz,q8,w7,ez,q3]
        ·rcases splitMultiple53 hb0 (by decide) (-3) with j4|j4
         ·linarith only[w6,q0,ut,w9,m1,h.q.hK,w3,q7,q6,kwz,m0,m4,j0,q4,bzero,j4]
         ·rcases h.zeros60 with ⟨f3,g6⟩|⟨f3,g6⟩|⟨f3,g6,y8,y9⟩|⟨f3,g6,y8,y9⟩|⟨f3,g6,y8,y9⟩|⟨f3,g6,y8,y9⟩|⟨f3,g6,y8,y9⟩
          ·exfalso;linarith only[f3,q7]
          ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (0) with y0|y0
           ·rcases step53 r (128) with f9|f9
            ·linarith only[q7,f9,q0,q6,w9,h.q.hK,m1,w3,ut,q8,m0,m4,j0,q4,bzero]
            ·linarith only[q6,w6,q0,ay,w9,g6,m1,w3,q7,ut,f9,m0,m4,j0,y0,q4,bzero,j4]
           ·rcases step53 k (0) with f9|f9
            ·rcases step53 r (128) with o2|o2
             ·linarith only[q6,q0,o2,w9,q7,m1,w3,uk,ut,q8,m0,m4,j0,q4,bzero]
             ·linarith only[f9,x0,ez,q0,w7,w9,m9,w3,q7,ut,o2,m0,m4,j0,q4,bzero,j4]
            ·linarith only[q6,ez,q0,m1,w9,f9,w3,q7,ut,q8,m0,m4,j0,q4,bzero]
          ·linarith only[ez,m1,x0,q0,w9,m9,y8,h.pay.floor,q7,ut,g6,m0,m4,j0,w6,q4,bzero,q3]
          ·linarith only[y9,ez,x0,q0,w9,m9,y8,m1,q7,ut,g6,m0,m4,j0,w6,q4,bzero,q3]
          ·linarith only[ez,m1,x0,q0,w9,m9,y8,h.pay.floor,q7,ut,g6,m0,m4,j0,w6,q4,bzero,q3]
          ·linarith only[w6,q6,x0,q0,w9,m9,y9,y8,q7,ut,g6,m0,m4,j0,ez,q4,bzero,q3]
          ·linarith only[w6,ez,x0,q0,w9,m9,y9,y8,q7,ut,g6,m0,m4,j0,m1,q4,bzero,q3]
       ·rcases h.uCases with q8|⟨q8,f4,g4,g2,y6⟩
        ·rcases splitGap53 h.q.hp (by decide) (63) with j4|j4
         ·exfalso;linarith only[kwz,w7,j4,ez,q3]
         ·rcases splitGap53 h.modT (by decide) (0) with f3|f3
          ·exfalso;linarith only[q7,q8,f3]
          ·linarith only[f3,h.q.hK,q0,q6,w9,m1,w3,un,bone,j4,m0,m4,j0,w6,q4]
        ·linarith only[g4,w4,q0,f1,w9,bone,uk,kwz,ez,ut,m0,m4,j0,q8,q4,q6,q3]
      ·obtain ⟨ve,vr,vw,_⟩:=hz.hv q6
       rcases h.neg hz with q7|⟨q7,j1⟩
       ·linarith only[q7,ez,q0,m1,w9,m9,x0,w3,uv,ut,m0,m4,j0,q6,q4,bzero,q3]
       ·linarith only[uv,ez,q0,m1,w9,kz,j1,w3,q6,ut,m0,m4,j0,q4,bzero,q3]
     ·linarith only[ez,kwz,w9,m1,uk,w3,uv,ut,m7,m0,m4,j0,kz,q4,bzero,q0]
     ·linarith only[ez,kwz,w9,m1,uk,w3,uv,ut,m7,m0,m4,j5,kz,q3,bzero,q5]
     ·exfalso;linarith only[q0,q3]
     ·exfalso;linarith only[q0,q3]
 ·intro k r e w a H G c b v i p T u z L xT yT yW yJ h lev hb0 hg ie hw hf hp cost mix jetCost
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have t9:=h.pay.pole.1;have w1:=h.pay.floor;have w3:=h.pay.pos;have w6:=h.q.he.2;have w8:=h.q.hv.2;have w9:=h.q.hc;have m0:=h.q.hL;have m1:=h.q.hi;have m4:=h.q.hX;have m7:=h.cz;have m9:=h.b0;have x0:=h.so
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ef,gr,her,lf⟩:=h.outside hg hw hf
  have bzero : 0 ≤ max (T-2) 0 := le_max_right _ _
  have bone : T-2 ≤ max (T-2) 0 := le_max_left _ _
  simp only[JSpec72,dSpec] at jetCost
  simp only[TSpec62,psiSpec] at mix
  obtain ⟨cost,more⟩:=cost
  rcases cost with ⟨q2,j6⟩|⟨q2,j6⟩|⟨q2,j6,g5⟩|⟨q2,j6,g5⟩|⟨q2,j6⟩
  ·rcases costs53 mix hp with ⟨q3,j0⟩|⟨q3,j0,j9⟩|⟨q3,j0,j9⟩|⟨q3,j0⟩
   ·rcases hf with q1|q1
    ·linarith only[m1,q1,w6,h.q.hK,w9,w8,w3,ut,m7,m0,m4,j0,uv,jetCost,bzero,hg]
    ·linarith only[q2,q1,w6,x0,h.q.ha,w9,m9,m1,av,w3,t9,un,m7,m0,m4,j0,jetCost,bzero,hg]
   ·rcases hf with q1|q1
    ·linarith only[x0,q2,w6,m1,w8,w9,m9,q1,w3,uv,ut,m7,m0,m4,j9,jetCost,bzero,hg]
    ·linarith only[x0,q2,w6,h.q.hv.1,m1,w9,m9,av,q1,w3,t9,un,m7,m0,m4,j9,jetCost,bzero,hg]
   ·exfalso;linarith only[q2,q3]
   ·exfalso;linarith only[q2,q3]
  ·rcases costs53 mix hp with ⟨q3,j0⟩|⟨q3,j0,j9⟩|⟨q3,j0,j9⟩|⟨q3,j0⟩
   ·exfalso;linarith only[q2,q3]
   ·rcases hf with q1|q1
    ·linarith only[x0,q2,w8,m1,w9,m9,w6,q1,w3,uv,ut,m7,m0,m4,j9,jetCost,bzero,hg]
    ·linarith only[x0,q2,w6,h.q.hv.1,m1,w9,m9,av,q1,w3,t9,un,m7,m0,m4,j9,jetCost,bzero,hg]
   ·exfalso;linarith only[q2,q3]
   ·exfalso;linarith only[q2,q3]
  ·rcases costs53 mix hp with ⟨q3,j0⟩|⟨q3,j0,j9⟩|⟨q3,j0,j9⟩|⟨q3,j0⟩
   ·exfalso;linarith only[q3,q2]
   ·exfalso;linarith only[j0,q2]
   ·rcases hf with q1|q1
    ·linarith only[w3,x0,q1,w6,m1,w9,m9,hg,w8,uv,ut,m7,j0,m4,j9,jetCost,bzero,q3]
    ·rcases h.vCases with q0|⟨q0,q5,j5,j8,g1,g7⟩
     ·rcases h.bucket hg with q6|⟨q6,q9⟩|⟨q6,q9⟩|⟨q6,q9⟩
      ·rcases h.uCases with q7|⟨q7,j1,f1,f6,g9⟩
       ·rcases step53 k (128) with q8|q8
        ·linarith only[w3,her,cm,q8,ef,q7,q6,q2,q0,m9,ut,m7,j0,m4,j9,jetCost,bzero,m1]
        ·linarith only[w3,her,q0,q8,m1,q6,q7,cm,w6,ut,m7,j0,m4,j9,jetCost,bzero,q3]
       ·rcases splitGap53 h.q.hp (by decide) (128) with q8|q8
        ·exfalso;linarith only[q8,q1,hw,f1,hg,w6]
        ·linarith only[cm,x0,q0,w6,q8,q6,m9,m1,j1,um,m7,j0,m4,j9,w3,jetCost,bzero,q3]
      ·linarith only[q6,x0,q0,m1,q9,w3,h.q.ha,m9,w6,q1,av,ut,m7,j0,m4,j9,jetCost,bzero,q3]
      ·linarith only[q1,q9,w6,h.q.hv.1,q3,x0,m9,av,m1,w3,t9,un,m7,j0,m4,j9,jetCost,bzero,q6]
      ·linarith only[av,q3,w6,h.q.ha,q9,q1,m9,x0,m1,w3,t9,un,m7,j0,m4,j9,jetCost,bzero,q6]
     ·rcases step53 r (257) with q6|q6
      ·exfalso;linarith only[q1,j8,q5,hg,q6,q3]
      ·rcases h.bucket hg with q7|⟨q7,j1⟩|⟨q7,j1⟩|⟨q7,j1⟩
       ·rcases splitGap53 h.q.hp (by decide) (128) with q8|q8
        ·exfalso;linarith only[q8,w6,q6]
        ·linarith only[w6,cm,w3,ie,x0,q7,m9,q8,m1,uv,ut,m7,j0,m4,j9,jetCost,bzero,q3]
       ·linarith only[q7,x0,av,m1,j1,w6,q5,m9,w3,q1,uv,ut,m7,j0,m4,j9,jetCost,bzero,q3]
       ·linarith only[q1,j1,av,q5,q3,x0,m9,m1,w6,w3,uv,ut,m7,j0,m4,j9,jetCost,bzero,q7]
       ·linarith only[q3,x0,w6,m1,j1,q1,m9,av,q5,w3,t9,q0,m7,j0,m4,j9,jetCost,bzero,q7]
   ·linarith only[hw,w1,ie,w6,her,gr,av,cm,m1,uv,ut,m7,m0,m4,j0,jetCost,bzero,q3]
  ·rcases costs53 mix hp with ⟨q3,j0⟩|⟨q3,j0,j9⟩|⟨q3,j0,j9⟩|⟨q3,j0⟩
   ·exfalso;linarith only[q3,q2]
   ·exfalso;linarith only[j0,q2]
   ·exfalso;linarith only[q3,q2]
   ·linarith only[hw,w1,ie,av,w6,her,gr,ut,cm,uv,m1,m7,m0,m4,j0,jetCost,bzero,q2]
  ·rcases costs53 mix hp with ⟨q3,j0⟩|⟨q3,j0,j9⟩|⟨q3,j0,j9⟩|⟨q3,j0⟩
   ·exfalso;linarith only[q3,q2]
   ·exfalso;linarith only[j0,q2]
   ·exfalso;linarith only[q3,q2]
   ·linarith only[hw,w1,ie,av,w6,her,gr,uv,cm,m1,ut,m7,m0,m4,j0,jetCost,bzero,q2]
 ·intro k r e w a H G c b v i p T u z L xT yT yW yJ h lev hg ie hk hs hv hL hX cost mix jetCost jlog
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have t9:=h.pay.pole.1;have w3:=h.pay.pos;have w6:=h.q.he.2;have w8:=h.q.hv.2;have w9:=h.q.hc;have m1:=h.q.hi;have m7:=h.cz;have m9:=h.b0;have x0:=h.so
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have rv:2*v≤r:=by have :=h.q.hv;have :=h.q.hr;by_cases t:v=1<;>[have :=hv t;skip]<;>omega
  have bzero : 0 ≤ max (T-2) 0 := le_max_right _ _
  have bone : T-2 ≤ max (T-2) 0 := le_max_left _ _
  rcases h.step hg with j2|j2
  ·obtain ⟨M,nu,lmu,xmu,nuq,eqn⟩:=commonBands73 (by decide) j2 cost mix jetCost (by decide) (by decide) (by decide)
   simp only[TSpec62,psiSpec,JSpec72,dSpec,Mode53.spec,gSpec45,pSpec45] at eqn
   rcases eqn with ⟨⟨wax0,wax1⟩,mixCell,jetCell⟩|⟨⟨wax0,wax1,wax2,wax3⟩,mixCell,jetCell⟩|⟨⟨wax0,wax1,wax2,wax3⟩,mixCell,jetCell⟩|⟨⟨wax0,wax1,wax2⟩,mixCell,jetCell⟩
   ·obtain ⟨q3,j0⟩:=mixCell
    obtain ⟨q1,q4⟩:=jetCell
    rcases nu with q0|q0
    ·linarith only[hk,m1,x0,h.q.ha,q0,w9,m9,w6,av,w3,t9,un,m7,q1,hX,j0,hg,lmu,bzero,q4]
    ·linarith only[x0,hk,w8,m1,q0,w9,m9,w6,w3,uv,ut,m7,q1,hX,j0,hg,lmu,bzero,q4]
   ·obtain ⟨q3,j0,j9,f0⟩:=mixCell
    obtain ⟨q1,q4,j3,j7⟩:=jetCell
    rcases nu with q0|q0
    ·linarith only[hk,m1,x0,h.q.ha,q0,w9,m9,w6,av,w3,t9,un,m7,q1,j7,f0,hg,xmu,bzero,wax1]
    ·linarith only[x0,hk,w8,m1,q0,w9,m9,w6,w3,uv,ut,m7,q1,j7,f0,hg,xmu,bzero,wax1]
   ·obtain ⟨q3,j0,j9,f0⟩:=mixCell
    obtain ⟨q1,q4,j3,j7⟩:=jetCell
    rcases nu with q0|q0
    ·linarith only[hk,m1,x0,h.q.ha,q1,w9,m9,w6,av,w3,t9,un,m7,j7,q0,xmu,f0,hg,lmu,bzero]
    ·linarith only[x0,hk,w8,m1,q1,w9,m9,w6,w3,uv,ut,m7,j7,q0,xmu,f0,hg,lmu,bzero]
   ·obtain ⟨q3,j0,j9⟩:=mixCell
    obtain ⟨q1,q4,j3⟩:=jetCell
    rcases nu with q0|q0
    ·linarith only[hk,m1,x0,rv,q0,w9,m9,w6,av,w3,t9,un,m7,re,j3,j9,xmu,hg,lmu,bzero]
    ·have q6:=q0
     have q7:=q0
     rcases h.vCases with q8|⟨q8,f4,g4,g2,y6,o5⟩
     ·rcases nearDiv53 nuq with j4|⟨j4,f7⟩
      ·linarith only[x0,hk,w8,q8,q0,j2,m9,w6,w3,ut,m7,wax1,j3,j9,wax0,j4,um,cm,bzero]
      ·have f3:=j4
       have g6:=f7
       have y0:=j4
       have o6:=f7
       rcases step53 k (0) with f9|f9
       ·rcases h.uCases with o2|⟨o2,o8,t2,t3,t1⟩
        ·rcases step53 i (0) with o4|o4
         ·linarith only[re,h.q.hv.1,hk,j2,m9,x0,o2,w3,ut,m7,wax1,j3,j9,wax0,f9,cm,o4,bzero]
         ·linarith only[x0,re,o2,ie,j2,m9,hk,w3,ut,m7,wax1,j3,j9,wax0,o4,w6,cm,bzero]
        ·linarith only[um,t1,o8,j2,w6,ie,w3,t3,f9,m7,wax1,j3,j9,wax0,hk,cm,bzero]
       ·linarith only[hk,re,q8,j2,m1,w3,ut,m7,wax1,j3,j9,wax0,f9,w6,cm,ue,bzero]
     ·have vr:=hv q8
      rcases nearDiv53 nuq with j4|⟨j4,f7⟩
      ·linarith only[x0,hk,w8,q0,j2,m9,m1,w6,w3,uv,ut,m7,wax1,j3,j9,wax0,j4,cm,bzero]
      ·have f3:=j4
       have g6:=f7
       have y0:=j4
       have o6:=f7
       rcases splitGap53 h.q.hp (by decide) (0) with f9|f9
       ·exfalso;linarith only[vr,w6,f9]
       ·linarith only[f9,ie,m1,j2,m9,x0,w3,uv,ut,m7,wax1,j3,j9,wax0,hk,w6,cm,bzero]
  ·obtain ⟨N,nu3,lmu3,xmu3,nuq3,rest3,eqn3⟩:=jetCost
   obtain ⟨R,nu2,lmu2,xmu2,nuq2,rest2,eqn2⟩:=mix
   obtain ⟨M,nu,lmu,xmu,nuq,rest,eqn⟩:=cost
   have y2:=rest2 (by omega)
   simp only[TSpec62,psiSpec] at y2
   have y3:=rest3 (by omega)
   simp only[JSpec72,dSpec] at y3
   have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   rcases nu3 with q3|q3
   ·rcases nu2 with q1|q1
    ·linarith only[hk,m1,x0,h.q.ha,q3,av,m9,w6,cm,w3,t9,un,m7,y2,hX,hL,lmu3,y3,q1,bzero,j2]
    ·linarith only[cm,hk,q1,rv,q3,x0,m9,t9,w6,m1,un,m7,y2,w3,re,xmu3,av,y3,lmu3,bzero,j2]
   ·rcases nu2 with q1|q1
    ·linarith only[cm,hk,q3,h.q.hv.1,q1,x0,m9,m1,w6,t9,un,m7,xmu3,w3,lmu2,y2,av,y3,lmu3,bzero,j2]
    ·linarith only[x0,hk,m1,q3,w6,m9,cm,w3,ue,ut,m7,y2,rv,xmu3,lmu3,uv,y3,q1,bzero,j2]
 ·intro k r e w a H G c b v i p T u z L xT yT yW yJ h lev hb0 high cost restY mainY restJ mainJ jlog ps73
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have t9:=h.pay.pole.1;have w3:=h.pay.pos;have w6:=h.q.he.2;have w8:=h.q.hv.2;have m0:=h.q.hL;have m4:=h.q.hX;have m7:=h.cz
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have hg:=high.hi
  have ie:=high.src
  have hw:r+1≤w:=high.hw
  obtain ⟨lm,la,lb⟩:=h.peak high
  have bzero : 0 ≤ max (T-2) 0 := le_max_right _ _
  have bone : T-2 ≤ max (T-2) 0 := le_max_left _ _
  obtain ⟨rest,hb2,hb3,one,se⟩:=cost
  rcases h.bucket hg with j2|⟨j2,f5⟩|⟨j2,f5⟩|⟨j2,f5⟩
  ·have fresh73:4*(k-r+w)≤2*256 ∨ 4*(k-r+w)=3*256 ∧ -3*256≤yW ∨ 4*256≤4*(k-r+w):=by
     have hh73:=ps73 rfl rfl j2
     clear * - hh73 hb0
     omega
   have oneAll:=mainBands73 (by decide) (one j2) (mainY j2) (mainJ j2)
   simp only[JSpec72,dSpec,TSpec62,psiSpec,Mode53.spec,gSpec45,pSpec45] at oneAll
   rcases oneAll with ⟨⟨wax0,wax1,wax2,wax3⟩,mixCell,jetCell⟩|⟨⟨wax0,wax1,wax2⟩,mixCell,jetCell⟩|⟨⟨wax0,wax1,wax2⟩,mixCell,jetCell⟩|⟨⟨wax0,wax1⟩,mixCell,jetCell⟩|⟨⟨wax0,wax1,wax2,wax3⟩,mixCell,jetCell⟩|⟨⟨wax0,wax1,wax2⟩,mixCell,jetCell⟩|⟨⟨wax0,wax1,wax2,_⟩,mixCell,jetCell⟩|⟨⟨wax0,wax1⟩,mixCell,jetCell⟩
   ·exfalso;linarith only[hw,high.eq,h.b0,h.q.hv.2,h.q.hv.1,h.so,h.q.ha,wax0,hg]
   ·exfalso;linarith only[h.q.hv.1,h.q.ha,h.q.hv.2,wax0,h.b0,hw,h.so,high.eq,hg]
   ·obtain ⟨q3,j0,j9⟩:=mixCell
    obtain ⟨q1,q4,j3⟩:=jetCell
    rcases h.vCases with q0|⟨q0,q5,j5,j8,g1,g7⟩
    ·rcases step53 r (255) with q6|q6
     ·exfalso;linarith only[h.so,h.q.hv.1,h.q.hv.2,h.b0,h.q.ha,hg,q6,high.eq,wax0]
     ·rcases h.uCases with q7|⟨q7,j1,f1,f6,g9⟩
      ·rcases splitGap53 h.q.hp (by decide) (127) with q8|q8
       ·exfalso;linarith only[q8,h.q.he.2,q6]
       ·exfalso;linarith only[h.q.hv.1,h.so,ie,h.b0,q8,hw,h.q.hv.2,wax0]
      ·exfalso;linarith only[h.so,h.b0,h.q.hv.2,f1,high.eq,hg,h.q.hv.1,hw,wax0]
    ·exfalso;linarith only[j8,q5,hg,high.eq,hw,wax0]
   ·obtain ⟨q3,j0⟩:=mixCell
    obtain ⟨q1,q4⟩:=jetCell
    rcases fresh73 with q0|⟨q0,q5⟩|q0
    ·exfalso;linarith only[q0,wax0]
    ·rcases splitGap53 h.q.hp (by decide) (115) with q6|q6
     ·rcases h.vCases with q7|⟨q7,j1,f1,f6,g9,o3⟩
      ·rcases splitGap53 h.q.hp (by decide) (114) with q8|q8
       ·exfalso;linarith only[q8,high.eq,h.q.he.2,h.q.hv.1,h.q.ha,h.so,h.b0,hg,h.q.hv.2,wax0]
       ·rcases h.uCases with j4|⟨j4,f7,y5,o1,o9⟩
        ·linarith only[h.pay.pos,high.eq,h.q.hi,j4,wax0,h.q.hc,h.b0,q7,la,cm,h.q.he.2,ut,h.cz,h.q.hL,h.q.hX,q5,q8,bzero,q4]
        ·exfalso;linarith only[q6,h.so,high.eq,y5,wax0,h.b0,h.q.hv.1,hg,h.q.hv.2,h.q.he.2]
      ·exfalso;linarith only[q6,high.eq,j1,h.q.he.2,f6,hg,wax0]
     ·linarith only[q6,h.so,h.q.hi,cm,j2,h.b0,wax0,h.pay.pos,uv,ut,h.cz,h.q.hL,h.q.hX,q5,h.q.hv.2,h.q.he.2,bzero,q4]
    ·exfalso;linarith only[wax0,q0]
   ·obtain ⟨q3,j0,j9,f0⟩:=mixCell
    obtain ⟨q1,q4,j3,j7⟩:=jetCell
    linarith only[h.b0,high.eq,h.so,la,h.q.hc,h.q.he.2,h.pay.pos,j7,av,h.pay.pole.1,un,h.cz,wax1,wax2,f0,hg,bzero,wax0]
   ·obtain ⟨q3,j0,j9⟩:=mixCell
    obtain ⟨q1,q4,j3⟩:=jetCell
    rcases step53 r (180) with q0|q0
    ·rcases h.vCases with q6|⟨q6,q9,f2,g3,g8,y4⟩
     ·rcases step53 r (178) with q7|q7
      ·exfalso;linarith only[h.b0,h.q.hv.1,h.q.hv.2,h.q.ha,high.eq,h.so,hg,q7,wax0]
      ·rcases h.uCases with q8|⟨q8,f4,g4,g2,y6⟩
       ·rcases step53 i (0) with j4|j4
        ·rcases step53 r (179) with f3|f3
         ·exfalso;linarith only[h.so,high.eq,h.q.ha,j4,h.b0,h.q.hv.1,f3,hg,wax0]
         ·rcases h.highCash64 high with ⟨y0,o6⟩|y0|⟨y0,o6,t4,t7⟩|⟨y0,o6,t4,t7⟩
          ·rcases splitGap53 h.q.hp (by decide) (89) with f9|f9
           ·exfalso;linarith only[f9,f3,h.q.he.2]
           ·linarith only[f9,h.b0,y0,j2,q8,q6,h.q.hi,h.pay.pos,cm,q0,h.cz,h.q.hL,wax1,j9,bone,j3,h.so,wax0]
          ·rcases splitGap53 h.q.hp (by decide) (89) with f9|f9
           ·exfalso;linarith only[h.q.he.2,f3,f9]
           ·linarith only[f9,high.eq,h.q.hi,cm,j2,q6,h.q.he.1,h.pay.pos,q8,ut,h.cz,h.q.hL,wax1,j9,y0,j3,bzero,wax0]
          ·exfalso;linarith only[q0,high.eq,h.so,o6,h.b0,j4,hg,h.q.hv.1,wax0]
          ·exfalso;linarith only[h.b0,h.q.he.2,h.so,q0,h.q.hv.1,t4,hg,high.eq,wax0]
        ·rcases step53 k (165) with f3|f3
         ·exfalso;linarith only[h.q.hv.2,h.so,h.b0,f3,q7,h.q.hv.1,wax0]
         ·linarith only[cm,high.eq,j4,f3,h.q.he.2,j2,q7,q6,h.pay.pos,av,ut,h.cz,h.q.hL,wax1,j9,j3,bzero,wax0]
       ·exfalso;linarith only[h.q.hv.2,high.eq,h.so,g4,h.b0,h.q.hv.1,q0,hg,wax0]
     ·exfalso;linarith only[q9,high.eq,q0,hg,g3,wax0]
    ·rcases h.vCases with q6|⟨q6,q9,f2,g3,g8,y4⟩
     ·linarith only[h.q.he.2,h.pay.pos,h.q.hi,q0,j2,h.b0,q6,high.eq,cm,av,ut,h.cz,h.q.hL,wax1,j9,h.so,j3,bzero,wax0]
     ·linarith only[h.q.he.2,high.eq,h.q.hi,q0,j2,q6,cm,h.pay.pos,uv,ut,h.cz,h.q.hL,wax1,j9,q9,j3,bzero,wax0]
   ·obtain ⟨q3,j0,j9,_⟩:=mixCell
    obtain ⟨q1,q4,j3,_⟩:=jetCell
    rcases h.mains60 high with ⟨q0,q5⟩|⟨q0,q5,j5,j8⟩|⟨q0,q5,j5,j8⟩|⟨q0,q5,j5,j8,g1⟩|⟨q0,q5,j5,j8,g1⟩
    ·linarith only[q5,av,h.q.hv.2,high.w2,lm,j2,h.q.he.2,cm,high.eq,bone,h.cz,wax1,h.q.hX,j9,uv,j3,q0,wax0]
    ·rcases splitGap53 h.q.hp (by decide) (84) with q6|q6
     ·exfalso;linarith only[h.q.hv.1,h.q.hv.2,h.q.ha,lm,hg,h.q.he.2,q6]
     ·rcases h.vCases with q7|⟨q7,j1,f1,f6,g9,o3⟩
      ·rcases step53 a (0) with q8|q8
       ·linarith only[j8,lm,av,q8,high.eq,j2,q5,cm,q6,h.pay.pole.1,un,h.cz,wax1,h.q.hX,j9,j3,bzero,wax0]
       ·rcases step53 p (798) with j4|j4
        ·linarith only[j8,h.q.he.2,h.q.hv.1,h.q.hv.2,high.eq,j2,q5,cm,q0,ut,h.cz,wax1,h.q.hX,j9,j4,j3,bzero,wax0]
        ·rcases step53 k (213) with f3|f3
         ·linarith only[high.eq,h.q.hv.2,f3,cm,q5,j2,q8,j4,j5,q0,ut,h.cz,wax1,h.q.hX,j9,j3,bzero,wax0]
         ·linarith only[j8,high.eq,j5,q7,f3,cm,j2,q8,h.q.he.2,q0,ut,h.cz,wax1,h.q.hX,j9,j3,bzero,wax0]
      ·linarith only[j8,h.q.he.2,high.w2,q7,high.eq,j2,h.q.hv.2,cm,uv,ut,h.cz,wax1,h.q.hX,j9,j1,j3,bzero,wax0]
    ·rcases h.vCases with q6|⟨q6,q9,f2,g3,g8,y4⟩
     ·rcases step53 i (0) with q7|q7
      ·rcases step53 k (213) with q8|q8
       ·exfalso;linarith only[q6,lm,j2,q7,q5,q8,high.eq,wax0]
       ·linarith only[j8,h.q.hi,high.eq,h.q.ha,q8,j2,q6,h.q.he.2,q0,ut,h.cz,wax1,h.q.hX,j9,cm,j3,bzero,wax0]
      ·exfalso;linarith only[q7,h.q.he.2,q5,q6]
     ·exfalso;linarith only[h.q.hi,j5,high.w2,h.q.he.2,q6,q9]
    ·linarith only[j8,h.q.hv.1,h.q.he.2,high.eq,lm,j2,q5,cm,q0,ut,h.cz,wax1,h.q.hX,j9,ie,j3,bzero,wax0]
    ·linarith only[j8,h.q.he.2,cm,q5,high.eq,j2,h.q.hv.1,lm,q0,ut,h.cz,wax1,h.q.hX,j9,ie,j3,bzero,wax0]
   ·rcases se j2 wax0 with ⟨eq7,y7⟩|ge8
    ·simp only at y7
     obtain ⟨q3,j0⟩:=mixCell
     obtain ⟨q1,q4⟩:=jetCell
     rcases h.mains60 high with ⟨q0,q5⟩|⟨q0,q5,j5,j8⟩|⟨q0,q5,j5,j8⟩|⟨q0,q5,j5,j8,g1⟩|⟨q0,q5,j5,j8,g1⟩
     ·linarith only[q5,av,h.q.hv.2,high.w2,h.q.he.2,j2,lm,cm,high.eq,bone,h.cz,h.q.hL,h.q.hX,j0,uv,q4,q0,wax0]
     ·linarith only[j8,high.eq,h.q.he.2,h.q.hv.1,j5,j2,cm,ie,q0,ut,h.cz,h.q.hL,h.q.hX,j0,high.w2,q4,bzero,wax0]
     ·linarith only[j8,h.q.hv.2,cm,high.w5,high.w2,j2,h.q.he.2,q0,uv,ut,h.cz,h.q.hL,h.q.hX,j0,high.eq,q4,bzero,wax0]
     ·linarith only[j8,h.q.hv.1,h.q.he.2,high.eq,lm,j2,q5,cm,q0,ut,h.cz,h.q.hL,h.q.hX,j0,ie,q4,bzero,wax0]
     ·linarith only[j8,h.q.hv.1,cm,q5,h.q.he.2,j2,high.eq,lm,q0,ut,h.cz,h.q.hL,h.q.hX,j0,ie,q4,bzero,wax0]
    ·obtain ⟨q3,j0⟩:=mixCell
     obtain ⟨q1,q4⟩:=jetCell
     linarith only[ge8,h.pay.floor,lm,h.q.hv.2,high.eq,j2,h.q.he.2,cm,high.w2,av,ut,h.cz,h.q.hL,h.q.hX,j0,uv,q4,bzero]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   have y3:=restJ (by omega)
   simp only[JSpec72,dSpec] at y3
   have y2:=restY (by omega)
   simp only[TSpec62,psiSpec] at y2
   rcases hb2 j2 with q3|⟨q3,j0⟩|q3
   ·linarith only[av,high.eq,la,f5,q3,h.b0,w6,h.so,w3,t9,un,m7,m0,m4,y2,y3,bzero,j2]
   ·linarith only[h.so,av,f5,high.eq,la,h.b0,w3,j2,w6,t9,un,m7,j0,m4,y2,y3,bzero,q3]
   ·rcases h.mains60 high with ⟨q1,q4⟩|⟨q1,q4,j3,j7⟩|⟨q1,q4,j3,j7⟩|⟨q1,q4,j3,j7,f8⟩|⟨q1,q4,j3,j7,f8⟩
    ·linarith only[q4,f5,w8,high.w2,lm,av,w6,j2,high.eq,bone,m7,m0,m4,y2,uv,y3,q1,q3]
    ·rcases step53 p (373) with q0|q0
     ·linarith only[j7,j3,f5,h.q.hv.1,high.eq,w6,j2,ie,q1,ut,m7,m0,m4,y2,q0,y3,bzero,q3]
     ·rcases h.vCases with q6|⟨q6,q9,f2,g3,g8,y4⟩
      ·rcases step53 k (362) with q7|q7
       ·linarith only[q7,lm,f5,w8,q0,high.w2,j2,high.eq,w6,av,ut,m7,m0,m4,y2,y3,bzero,q3]
       ·linarith only[j7,q6,j3,f5,h.q.ha,q7,j2,w6,high.eq,q1,ut,m7,m0,m4,y2,y3,bzero,q3]
      ·linarith only[j7,q6,j2,f5,high.w2,w6,high.eq,w8,uv,ut,m7,m0,m4,y2,q9,y3,bzero,q3]
    ·rcases h.vCases with q0|⟨q0,q5,j5,j8,g1,g7⟩
     ·linarith only[j7,f5,j2,h.q.ha,lm,w6,q4,q0,q1,ut,m7,m0,m4,y2,high.eq,y3,bzero,q3]
     ·exfalso;linarith only[j3,h.q.hi,high.w2,w6,q0,q5]
    ·linarith only[j7,h.q.hv.1,j2,high.eq,lm,q4,w6,f5,q1,ut,m7,m0,m4,y2,ie,y3,bzero,q3]
    ·linarith only[j7,f5,h.q.hv.1,q4,high.eq,w6,j2,lm,q1,ut,m7,m0,m4,y2,ie,y3,bzero,q3]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   have y3:=restJ (by omega)
   simp only[JSpec72,dSpec] at y3
   have y2:=restY (by omega)
   simp only[TSpec62,psiSpec] at y2
   rcases hb3 j2 with q3|⟨q3,j0,j9⟩|q3
   ·linarith only[av,f5,la,q3,high.eq,h.b0,w6,h.so,w3,t9,un,m7,m0,m4,y2,y3,bzero,j2]
   ·linarith only[w3,f5,av,la,high.eq,high.w2,h.b0,w6,j2,h.so,ut,m7,j0,j9,y2,y3,bzero,q3]
   ·linarith only[q3,j2,lm,w6,ut,h.pay.floor,av,cm,high.w2,high.eq,w8,m7,m0,m4,y2,uv,y3,bzero]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   have y3:=restJ (by omega)
   simp only[JSpec72,dSpec] at y3
   have y2:=restY (by omega)
   simp only[TSpec62,psiSpec] at y2
   linarith only[av,high.eq,la,high.w2,f5,lm,h.b0,w6,h.so,w3,h.q.hi,ut,m7,m0,m4,y2,y3,bzero,j2]
end ProximityPrize.SubmissionBinaryLower.B6430Wall1R.Point39
end
