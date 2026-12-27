import ProximityPrize.SubmissionBinaryLower.AffineZero68
import ProximityPrize.SubmissionBinaryLower.Extra53
set_option Elab.async false

set_option linter.all false

namespace ProximityPrize.SubmissionBinaryLower.B6430Wall1R.Point39
set_option autoImplicit false
set_option maxHeartbeats 49000000
set_option maxRecDepth 7200
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
theorem wideB128d:JRulesB72 .d .psi 128 ⟨30327891759624478586617128960,30327891759624478586617128960,-35574272000108234429878892544,8105618492873282285834539872,20786400805031908790348704928,-28892019297905191076183244800,-4852385979751417481436056736,0,813044624854599346614904098,45033022369317535979142912000,676033674351216631284367360,-7112810977902223122806452224,-12431071600183353123799067472,1352067348702433262568734720,1210740534312679698256396392,32356991398855002742631248,6059937596724117433784294⟩ 1194916682147682018057661302 133499478739730078647780851:=by
 constructor
 ·intro k r e w a H c b v i p T u z L xT yT yW yJ h lev hb0 hz cost mix jetCost jzero hdz
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ez,ezr,erz,kz,kwz,az,ar⟩:=h.noG hz
  have bzero : 0 ≤ max (T-2) 0 := le_max_right _ _
  have bone : T-2 ≤ max (T-2) 0 := le_max_left _ _
  simp only[Zero,JSpec72,dSpec] at jetCost
  have cashZ : 128≤z ∨ 4*(k-r+w)≤ -3*128 ∨ (4*(k-r+w)= -2*128 ∧ 4*128≤yJ) ∨ (4*(k-r+w)= -128 ∧ 2*128≤yJ) ∨ 0≤4*(k-r+w):=by
    by_cases hz72:z=0
    ·have hh:=jzero rfl hz72
     clear * - hh hb0
     omega
    have hpz:=h.cz
    clear * - hpz hdz hz72
    omega
  simp only[Zero,TSpec62,psiSpec] at mix
  change Zero45 _ _ _ _ _ at cost
  rcases cost with ⟨j3,f2,g1,g6⟩|⟨j3,f2⟩|⟨j3,f2⟩|⟨j3,f2⟩|⟨j3,f2⟩
  ·rcases mix with ⟨j2,j8,f6,f9⟩|⟨j2,j8,f6,f9,g3⟩|⟨j2,j8⟩|⟨j2,j8,f6⟩|⟨j2,j8⟩|⟨j2,j8,f6⟩|⟨j2,j8,f6⟩|⟨j2,j8⟩
   ·rcases jetCost with ⟨q6,q7,j9,f8⟩|⟨q6,q7,j9,f8,g0⟩|⟨q6,q7⟩|⟨q6,q7,j9⟩|⟨q6,q7⟩|⟨q6,q7,j9⟩|⟨q6,q7,j9⟩|⟨q6,q7⟩
    ·rcases splitGap53 h.modT (by decide) (0) with q4|q4
     ·linarith only[j3,ue,h.q.hv.1,erz,h.q.hi,h.q.hc,ezr,h.pay.pos,q4,h.cz,f2,g1,g6,f9,f8,bzero]
     ·linarith only[j3,re,erz,ezr,h.q.hc,h.q.hi,h.pay.pos,bone,un,h.cz,f2,g1,g6,f9,f8,q4]
    ·linarith only[j3,ue,erz,h.q.hi,h.q.hc,re,ezr,h.pay.pos,bone,f2,g1,g6,f9,g0,bzero,f8]
    ·linarith only[j3,q6]
    ·linarith only[j3,q6]
    ·linarith only[j3,q6]
    ·linarith only[j3,q6]
    ·linarith only[j3,q6]
    ·linarith only[j3,q6]
   ·rcases jetCost with ⟨q6,q7,j9,f8⟩|⟨q6,q7,j9,f8,g0⟩|⟨q6,q7⟩|⟨q6,q7,j9⟩|⟨q6,q7⟩|⟨q6,q7,j9⟩|⟨q6,q7,j9⟩|⟨q6,q7⟩
    ·linarith only[j3,ue,erz,h.q.hi,h.q.hc,re,ezr,h.pay.pos,bone,f2,g1,g6,g3,f8,bzero,f9]
    ·linarith only[j3,ue,erz,h.q.hi,h.q.hc,re,ezr,h.pay.pos,bone,f2,g1,g6,g3,g0,bzero,f9]
    ·linarith only[j3,q6]
    ·linarith only[j3,q6]
    ·linarith only[j3,q6]
    ·linarith only[j3,q6]
    ·linarith only[j3,q6]
    ·linarith only[j3,q6]
   ·linarith only[j3,j2]
   ·linarith only[j3,j2]
   ·linarith only[j3,j2]
   ·linarith only[j3,j2]
   ·linarith only[j3,j2]
   ·linarith only[j3,j2]
  ·rcases mix with ⟨j2,j8,f6,f9⟩|⟨j2,j8,f6,f9,g3⟩|⟨j2,j8⟩|⟨j2,j8,f6⟩|⟨j2,j8⟩|⟨j2,j8,f6⟩|⟨j2,j8,f6⟩|⟨j2,j8⟩
   ·linarith only[j2,j3]
   ·linarith only[j2,j3]
   ·rcases jetCost with ⟨q6,q7,j9,f8⟩|⟨q6,q7,j9,f8,g0⟩|⟨q6,q7⟩|⟨q6,q7,j9⟩|⟨q6,q7⟩|⟨q6,q7,j9⟩|⟨q6,q7,j9⟩|⟨q6,q7⟩
    ·linarith only[q6,j3]
    ·linarith only[q6,j3]
    ·rcases h.noGPay with q4|⟨q4,j7⟩|q4
     ·linarith only[hz.hw,h.q.he.1,az,q4,h.b0,h.q.hv.1,h.q.hv.2,h.so,j3]
     ·linarith only[j7,hz.hw,ez,az,h.q.hr,h.q.hc,erz,h.q.hv.2,bone,ezr,h.cz,h.q.hL,h.q.hX,f2,j8,q7,h.pay.floor,j3]
     ·rcases h.zeros60 with ⟨q1,j0⟩|⟨q1,j0⟩|⟨q1,j0,j5,j6⟩|⟨q1,j0,j5,j6⟩|⟨q1,j0,j5,j6⟩|⟨q1,j0,j5,j6⟩|⟨q1,j0,j5,j6⟩
      ·linarith only[j0,hz.hw,ez,az,h.q.hr,h.q.hc,erz,h.q.hv.2,bone,h.cz,h.q.hL,h.q.hX,f2,j8,ezr,q7,q4,j3]
      ·linarith only[q4,h.limit,ez,ezr,q1,h.q.hc,j0,un,re,h.cz,h.q.hL,h.q.hX,f2,j8,h.q.hi,q7,bzero,j3]
      ·rcases h.zero67plus with q2|q2|q2|q2|⟨q2,q3⟩|q2|q2|q2
       ·linarith only[q2,q1]
       ·linarith only[q2,j0]
       ·linarith only[j6,ezr,h.q.hv.1,erz,h.q.hc,hz.hw,j5,q1,un,h.cz,h.q.hL,h.q.hX,f2,j8,q2,q7,bzero,j3]
       ·linarith only[q2,erz,h.q.hv.2,h.q.hc,hz.hw,h.q.hr,h.q.he.1,q1,ut,h.cz,h.q.hL,h.q.hX,f2,j8,h.limit,q7,bzero,j3]
       ·linarith only[q2,h.q.hr,erz,h.q.hc,ezr,h.limit,h.q.hv.2,q1,un,h.cz,h.q.hL,h.q.hX,f2,j8,h.q.hv.1,q7,bzero,j3]
       ·linarith only[q2,h.q.hv.1,ezr,j5,h.q.hc,erz,h.q.he.1,q1,ut,h.cz,h.q.hL,h.q.hX,f2,j8,h.q.hv.2,q7,bzero,j3]
       ·linarith only[q2,h.q.hr,q1,h.q.hc,h.q.he.1,erz,h.q.hv.1,ezr,h.q.hv.2,h.cz,h.q.hL,h.q.hX,f2,j8,h.limit,q7,bzero,j3]
       ·linarith only[q2,q1,h.limit,erz,h.q.hv.2,h.q.hc,h.q.he.1,h.q.hv.1,h.q.hr,h.cz,h.q.hL,h.q.hX,f2,j8,ezr,q7,bzero,j3]
      ·rcases h.zero66 with q2|q2|q2|q2
       ·linarith only[q2,q1]
       ·linarith only[j0,q2]
       ·rcases h.zero67plus with q0|q0|q0|q0|⟨q0,q5⟩|q0|q0|q0
        ·linarith only[q0,q1]
        ·linarith only[j0,q0]
        ·rcases h.zero67 with f0|f0|f0|⟨f0,f3⟩|f0|f0|f0
         ·linarith only[f0,q1]
         ·linarith only[f0,j0]
         ·linarith only[j6,h.q.hr,h.q.he.1,erz,h.q.hc,ezr,f0,q1,h.q.hv.1,h.cz,h.q.hL,h.q.hX,f2,j8,q0,q7,bzero,j3]
         ·linarith only[j6,f3,h.q.he.1,h.q.hr,h.q.hc,ezr,erz,q1,h.q.hv.1,h.cz,h.q.hL,h.q.hX,f2,j8,q0,q7,bzero,j3]
         ·linarith only[j6,f0,h.q.he.1,h.q.hr,h.q.hc,ezr,erz,q1,h.q.hv.1,h.cz,h.q.hL,h.q.hX,f2,j8,q0,q7,bzero,j3]
         ·linarith only[f0,h.q.hr,h.q.he.1,erz,h.q.hc,ezr,j6,q1,h.q.hv.1,h.cz,h.q.hL,h.q.hX,f2,j8,q0,q7,bzero,j3]
         ·linarith only[f0,h.q.hr,j6,h.q.he.1,h.q.hc,ezr,erz,q1,h.q.hv.1,h.cz,h.q.hL,h.q.hX,f2,j8,q0,q7,bzero,j3]
        ·linarith only[q0,erz,ez,h.q.hr,h.q.he.1,h.q.hc,h.q.hv.1,q1,ut,h.cz,h.q.hL,h.q.hX,f2,j8,h.limit,q7,bzero,j3]
        ·linarith only[h.limit,q5,ut,h.q.hr,h.q.hc,h.q.he.1,erz,h.q.hv.1,q1,h.cz,h.q.hL,h.q.hX,f2,j8,ez,q7,bzero,j3]
        ·linarith only[q0,h.q.he.1,j6,h.q.hc,ut,h.q.hv.2,erz,h.q.hv.1,q1,h.cz,h.q.hL,h.q.hX,f2,j8,h.q.hr,q7,bzero,j3]
        ·linarith only[q0,erz,h.q.hv.2,h.q.hc,h.q.hv.1,h.limit,h.q.he.1,q1,ut,h.cz,h.q.hL,h.q.hX,f2,j8,h.q.hr,q7,bzero,j3]
        ·linarith only[q0,h.q.he.1,h.limit,erz,h.q.hc,ut,h.q.hv.2,h.q.hv.1,q1,h.cz,h.q.hL,h.q.hX,f2,j8,h.q.hr,q7,bzero,j3]
       ·linarith only[j6,q2,ez,erz,h.q.hc,h.q.hi,q1,un,re,h.cz,h.q.hL,h.q.hX,f2,j8,ezr,q7,bzero,j3]
      ·linarith only[j6,h.q.hv.2,h.q.hv.1,erz,h.q.hc,j5,ez,q1,ut,h.cz,h.q.hL,h.q.hX,f2,j8,h.q.hr,q7,bzero,j3]
      ·rcases h.zero67 with q2|q2|q2|⟨q2,q3⟩|q2|q2|q2
       ·linarith only[q2,q1]
       ·linarith only[q2,j0]
       ·rcases h.zero67plus with q0|q0|q0|q0|⟨q0,q5⟩|q0|q0|q0
        ·linarith only[q1,q0]
        ·linarith only[q0,j0]
        ·linarith only[j6,q1,ezr,h.q.he.1,h.q.hc,hz.hw,q2,h.q.hr,erz,h.cz,h.q.hL,h.q.hX,f2,j8,q0,q7,bzero,j3]
        ·linarith only[h.limit,q0,ez,erz,h.q.hv.1,h.q.hc,h.q.hr,q1,ut,h.cz,h.q.hL,h.q.hX,f2,j8,h.q.he.1,q7,bzero,j3]
        ·linarith only[ezr,q5,h.q.hr,h.q.hv.1,h.q.hc,h.limit,erz,q1,h.q.he.1,h.cz,h.q.hL,h.q.hX,f2,j8,h.q.hv.2,q7,bzero,j3]
        ·linarith only[j6,q0,ez,q1,re,h.q.hc,h.q.hv.1,ezr,h.q.he.1,h.cz,h.q.hL,h.q.hX,f2,j8,erz,q7,bzero,j3]
        ·linarith only[q0,q1,h.q.hr,h.limit,ez,h.q.hc,erz,ezr,h.q.he.1,h.cz,h.q.hL,h.q.hX,f2,j8,h.q.hv.1,q7,bzero,j3]
        ·linarith only[q0,q1,erz,h.limit,ez,h.q.hc,h.q.he.1,ezr,re,h.cz,h.q.hL,h.q.hX,f2,j8,h.q.hv.1,q7,bzero,j3]
       ·rcases h.zero67plus with q0|q0|q0|q0|⟨q0,q5⟩|q0|q0|q0
        ·linarith only[q0,q1]
        ·linarith only[j0,q0]
        ·linarith only[q3,erz,q2,h.q.he.1,h.q.hc,h.q.hr,ezr,q1,h.q.hv.1,h.cz,h.q.hL,h.q.hX,f2,j8,q0,q7,bzero,j3]
        ·linarith only[h.q.hv.2,h.limit,erz,h.q.hr,h.q.he.1,h.q.hc,ut,q0,q1,h.q.hv.1,h.cz,h.q.hL,h.q.hX,f2,j8,q7,bzero,j3]
        ·linarith only[q5,erz,h.q.hr,h.q.he.1,h.q.hc,h.limit,ezr,q1,h.q.hv.1,h.cz,h.q.hL,h.q.hX,f2,j8,h.q.hv.2,q7,bzero,j3]
        ·linarith only[j6,q0,h.q.hv.1,h.q.hr,h.q.hc,erz,h.q.hv.2,q1,ut,h.cz,h.q.hL,h.q.hX,f2,j8,hz.hw,q7,bzero,j3]
        ·linarith only[q1,h.limit,h.q.hv.1,erz,h.q.he.1,h.q.hc,h.q.hv.2,q0,ezr,h.q.hr,h.cz,h.q.hL,h.q.hX,f2,j8,q7,bzero,j3]
        ·linarith only[q0,h.q.hr,erz,h.q.hv.1,h.q.hc,h.limit,h.q.hv.2,q1,ut,h.cz,h.q.hL,h.q.hX,f2,j8,hz.hw,q7,bzero,j3]
       ·linarith only[j6,q2,h.q.hv.1,hz.hw,h.q.hc,erz,h.q.hr,q1,ut,h.cz,h.q.hL,h.q.hX,f2,j8,h.q.hv.2,q7,bzero,j3]
       ·rcases h.zero67plus with q0|q0|q0|q0|⟨q0,q5⟩|q0|q0|q0
        ·linarith only[q0,q1]
        ·linarith only[j0,q0]
        ·linarith only[q2,h.q.hr,h.q.he.1,erz,h.q.hc,ezr,j6,q1,h.q.hv.1,h.cz,h.q.hL,h.q.hX,f2,j8,q0,q7,bzero,j3]
        ·linarith only[h.q.hr,q1,h.q.he.1,h.limit,erz,h.q.hc,q0,h.q.hv.1,h.q.hv.2,h.cz,h.q.hL,h.q.hX,f2,j8,ut,q7,bzero,j3]
        ·linarith only[ezr,h.q.hr,erz,q5,h.q.he.1,h.q.hc,h.limit,q1,h.q.hv.1,h.cz,h.q.hL,h.q.hX,f2,j8,h.q.hv.2,q7,bzero,j3]
        ·linarith only[h.q.hr,erz,q0,h.q.hv.2,h.q.hc,hz.hw,j6,q1,ut,h.cz,h.q.hL,h.q.hX,f2,j8,h.q.hv.1,q7,bzero,j3]
        ·linarith only[q0,h.q.hr,hz.hw,h.q.hv.2,h.q.hc,erz,h.limit,q1,ut,h.cz,h.q.hL,h.q.hX,f2,j8,h.q.hv.1,q7,bzero,j3]
        ·linarith only[q0,h.q.hr,hz.hw,erz,h.q.hc,h.limit,h.q.hv.2,q1,ut,h.cz,h.q.hL,h.q.hX,f2,j8,h.q.hv.1,q7,bzero,j3]
       ·rcases h.zero67plus with q0|q0|q0|q0|⟨q0,q5⟩|q0|q0|q0
        ·linarith only[q0,q1]
        ·linarith only[j0,q0]
        ·linarith only[q2,h.q.hr,h.q.he.1,erz,h.q.hc,ezr,j6,q1,h.q.hv.1,h.cz,h.q.hL,h.q.hX,f2,j8,q0,q7,bzero,j3]
        ·linarith only[h.q.hr,q1,h.q.hv.1,h.limit,h.q.he.1,h.q.hc,q0,h.q.hv.2,ut,h.cz,h.q.hL,h.q.hX,f2,j8,erz,q7,bzero,j3]
        ·linarith only[h.q.he.1,re,ez,erz,h.q.hc,h.q.hv.1,q5,q1,ut,h.cz,h.q.hL,h.q.hX,f2,j8,h.limit,q7,bzero,j3]
        ·linarith only[ezr,h.q.hv.1,h.q.he.1,h.q.hv.2,h.q.hc,q0,j6,h.q.hr,q1,h.cz,h.q.hL,h.q.hX,f2,j8,erz,q7,bzero,j3]
        ·linarith only[erz,ezr,h.q.hv.2,q0,h.q.hc,h.q.hv.1,h.limit,un,q1,h.cz,h.q.hL,h.q.hX,f2,j8,h.q.he.1,q7,bzero,j3]
        ·linarith only[q0,h.q.hr,hz.hw,erz,h.q.hc,h.limit,h.q.hv.2,q1,ut,h.cz,h.q.hL,h.q.hX,f2,j8,h.q.hv.1,q7,bzero,j3]
      ·rcases h.zero67 with q2|q2|q2|⟨q2,q3⟩|q2|q2|q2
       ·linarith only[q2,q1]
       ·linarith only[q2,j0]
       ·rcases h.zero67plus with q0|q0|q0|q0|⟨q0,q5⟩|q0|q0|q0
        ·linarith only[q0,q1]
        ·linarith only[q0,j0]
        ·linarith only[j6,q1,ezr,h.q.he.1,h.q.hc,hz.hw,q2,h.q.hr,erz,h.cz,h.q.hL,h.q.hX,f2,j8,q0,q7,bzero,j3]
        ·linarith only[h.limit,q0,ez,erz,h.q.hv.1,h.q.hc,h.q.hr,q1,ut,h.cz,h.q.hL,h.q.hX,f2,j8,h.q.he.1,q7,bzero,j3]
        ·linarith only[q5,h.q.hr,h.limit,h.q.hc,h.q.hv.1,erz,ezr,q1,h.q.he.1,h.cz,h.q.hL,h.q.hX,f2,j8,h.q.hv.2,q7,bzero,j3]
        ·linarith only[j6,q0,erz,q1,h.q.hv.1,h.q.hc,h.q.he.1,ez,re,h.cz,h.q.hL,h.q.hX,f2,j8,ezr,q7,bzero,j3]
        ·linarith only[q0,q1,h.limit,ez,h.q.hc,h.q.hr,erz,ezr,h.q.he.1,h.cz,h.q.hL,h.q.hX,f2,j8,h.q.hv.1,q7,bzero,j3]
        ·linarith only[q0,q1,ez,h.limit,h.q.hv.1,h.q.hc,h.q.he.1,ezr,re,h.cz,h.q.hL,h.q.hX,f2,j8,erz,q7,bzero,j3]
       ·rcases h.zero67plus with q0|q0|q0|q0|⟨q0,q5⟩|q0|q0|q0
        ·linarith only[q0,q1]
        ·linarith only[j0,q0]
        ·linarith only[j6,q3,h.q.hr,h.q.he.1,h.q.hc,ezr,erz,q1,h.q.hv.1,h.cz,h.q.hL,h.q.hX,f2,j8,q0,q7,bzero,j3]
        ·linarith only[h.limit,h.q.hv.2,h.q.hr,ut,h.q.hc,h.q.he.1,q0,q1,erz,h.cz,h.q.hL,h.q.hX,f2,j8,hz.hw,q7,bzero,j3]
        ·linarith only[q5,h.q.he.1,h.q.hr,h.limit,h.q.hc,ezr,erz,q1,h.q.hv.1,h.cz,h.q.hL,h.q.hX,f2,j8,h.q.hv.2,q7,bzero,j3]
        ·linarith only[j6,q0,ez,h.q.hr,h.q.hc,erz,h.q.hv.2,q1,ut,h.cz,h.q.hL,h.q.hX,f2,j8,hz.hw,q7,bzero,j3]
        ·linarith only[q1,erz,h.q.hv.2,h.q.hr,h.q.hc,h.q.he.1,h.limit,q0,h.q.hv.1,ut,h.cz,h.q.hL,h.q.hX,f2,j8,q7,bzero,j3]
        ·linarith only[q0,h.q.hv.2,h.q.hr,ez,h.q.hc,erz,h.limit,q1,ut,h.cz,h.q.hL,h.q.hX,f2,j8,hz.hw,q7,bzero,j3]
       ·linarith only[j6,q2,h.q.hv.1,hz.hw,h.q.hc,erz,h.q.hv.2,q1,ut,h.cz,h.q.hL,h.q.hX,f2,j8,h.q.hr,q7,bzero,j3]
       ·rcases h.zero67plus with q0|q0|q0|q0|⟨q0,q5⟩|q0|q0|q0
        ·linarith only[q0,q1]
        ·linarith only[j0,q0]
        ·linarith only[q2,erz,h.q.he.1,h.q.hr,h.q.hc,ezr,j6,q1,h.q.hv.1,h.cz,h.q.hL,h.q.hX,f2,j8,q0,q7,bzero,j3]
        ·linarith only[h.q.hr,q1,h.limit,h.q.he.1,h.q.hc,erz,q0,h.q.hv.1,h.q.hv.2,h.cz,h.q.hL,h.q.hX,f2,j8,ut,q7,bzero,j3]
        ·linarith only[erz,q5,h.q.he.1,h.q.hr,h.limit,h.q.hc,ezr,q1,h.q.hv.1,h.cz,h.q.hL,h.q.hX,f2,j8,h.q.hv.2,q7,bzero,j3]
        ·linarith only[h.q.hv.1,q0,h.q.hv.2,erz,h.q.hc,hz.hw,j6,q1,ut,h.cz,h.q.hL,h.q.hX,f2,j8,h.q.hr,q7,bzero,j3]
        ·linarith only[q0,h.q.hv.2,h.q.hv.1,hz.hw,h.q.hc,erz,h.limit,q1,ut,h.cz,h.q.hL,h.q.hX,f2,j8,h.q.hr,q7,bzero,j3]
        ·linarith only[q0,h.q.hv.2,hz.hw,h.q.hr,h.q.hc,erz,h.limit,q1,ut,h.cz,h.q.hL,h.q.hX,f2,j8,h.q.hv.1,q7,bzero,j3]
       ·rcases h.zero67plus with q0|q0|q0|q0|⟨q0,q5⟩|q0|q0|q0
        ·linarith only[q1,q0]
        ·linarith only[q0,j0]
        ·linarith only[q2,erz,h.q.he.1,h.q.hr,h.q.hc,ezr,j6,q1,h.q.hv.1,h.cz,h.q.hL,h.q.hX,f2,j8,q0,q7,bzero,j3]
        ·linarith only[h.q.hr,q1,h.q.he.1,h.limit,h.q.hc,erz,q0,h.q.hv.1,ut,h.cz,h.q.hL,h.q.hX,f2,j8,h.q.hv.2,q7,bzero,j3]
        ·linarith only[h.q.he.1,h.q.hv.1,re,ez,h.q.hc,ut,erz,q5,q1,h.cz,h.q.hL,h.q.hX,f2,j8,h.limit,q7,bzero,j3]
        ·linarith only[h.q.hv.2,erz,hz.hw,h.q.hv.1,h.q.hc,q0,j6,q1,ut,h.cz,h.q.hL,h.q.hX,f2,j8,h.q.hr,q7,bzero,j3]
        ·linarith only[h.q.hv.1,h.q.hv.2,q0,h.q.he.1,h.q.hc,erz,h.limit,q1,un,h.cz,h.q.hL,h.q.hX,f2,j8,ezr,q7,bzero,j3]
        ·linarith only[q0,h.q.hv.2,h.q.hr,hz.hw,h.q.hc,erz,h.limit,q1,ut,h.cz,h.q.hL,h.q.hX,f2,j8,h.q.hv.1,q7,bzero,j3]
    ·rcases h.noGPay with q4|⟨q4,j7⟩|q4
     ·linarith only[hz.hw,h.q.he.1,az,q4,h.b0,h.q.hv.1,h.q.hv.2,h.so,j3]
     ·linarith only[q7,hz.hw,ez,az,h.q.hr,h.q.hc,erz,h.q.hv.2,bone,ezr,j7,h.q.hL,h.q.hX,f2,j8,j9,h.pay.floor,j3]
     ·linarith only[q7,h.q.hr,ez,az,hz.hw,h.q.hc,h.q.hv.1,erz,bone,q4,h.q.hL,h.q.hX,f2,j8,ezr,j9,bzero,j3]
    ·linarith only[j3,q6]
    ·linarith only[q6,j3]
    ·linarith only[q6,j3]
    ·linarith only[j3,q6]
   ·rcases jetCost with ⟨q6,q7,j9,f8⟩|⟨q6,q7,j9,f8,g0⟩|⟨q6,q7⟩|⟨q6,q7,j9⟩|⟨q6,q7⟩|⟨q6,q7,j9⟩|⟨q6,q7,j9⟩|⟨q6,q7⟩
    ·linarith only[q6,j3]
    ·linarith only[q6,j3]
    ·linarith only[j8,hz.hw,ez,ezr,h.q.hc,h.q.hv.1,h.q.hv.2,um,bone,rb,h.q.hL,h.q.hX,f2,f6,q7,bzero,j3]
    ·linarith only[j8,hz.hw,ez,ezr,h.q.hc,h.q.hv.1,h.q.hv.2,um,bone,rb,h.q.hL,h.q.hX,f2,f6,j9,bzero,j3]
    ·linarith only[j3,q6]
    ·linarith only[q6,j3]
    ·linarith only[q6,j3]
    ·linarith only[j3,q6]
   ·linarith only[j3,j2]
   ·linarith only[j2,j3]
   ·linarith only[j2,j3]
   ·linarith only[j3,j2]
  ·rcases h.noGPay with j2|⟨j2,j8⟩|j2
   ·linarith only[h.so,hz.hw,h.q.he.1,az,j2,h.b0,h.q.hv.1,h.q.hv.2,j3]
   ·rcases h.cash67 with q6|⟨q6,q7⟩
    ·linarith only[j2,q6]
    ·rcases mix with ⟨q4,j7,f1,f7⟩|⟨q4,j7,f1,f7,g4⟩|⟨q4,j7⟩|⟨q4,j7,f1⟩|⟨q4,j7⟩|⟨q4,j7,f1⟩|⟨q4,j7,f1⟩|⟨q4,j7⟩
     ·linarith only[q4,j3]
     ·linarith only[q4,j3]
     ·linarith only[q4,j3]
     ·linarith only[q4,j3]
     ·rcases jetCost with ⟨q1,j0,j5,j6⟩|⟨q1,j0,j5,j6,g2⟩|⟨q1,j0⟩|⟨q1,j0,j5⟩|⟨q1,j0⟩|⟨q1,j0,j5⟩|⟨q1,j0,j5⟩|⟨q1,j0⟩
      ·linarith only[q1,j3]
      ·linarith only[q1,j3]
      ·linarith only[q1,j3]
      ·linarith only[q1,j3]
      ·linarith only[j8,hz.hw,h.q.hr,az,j2,h.q.hc,bone,erz,q7,h.q.hv.1,av,h.cz,h.q.hL,h.q.hX,f2,j7,j0,j3]
      ·linarith only[q1,j3]
      ·linarith only[q1,j3]
      ·linarith only[q1,j3]
     ·linarith only[q4,j3]
     ·linarith only[q4,j3]
     ·linarith only[q4,j3]
   ·rcases mix with ⟨q6,q7,j9,f8⟩|⟨q6,q7,j9,f8,g0⟩|⟨q6,q7⟩|⟨q6,q7,j9⟩|⟨q6,q7⟩|⟨q6,q7,j9⟩|⟨q6,q7,j9⟩|⟨q6,q7⟩
    ·linarith only[q6,j3]
    ·linarith only[q6,j3]
    ·linarith only[q6,j3]
    ·linarith only[q6,j3]
    ·rcases h.zeros60 with ⟨q4,j7⟩|⟨q4,j7⟩|⟨q4,j7,f1,f7⟩|⟨q4,j7,f1,f7⟩|⟨q4,j7,f1,f7⟩|⟨q4,j7,f1,f7⟩|⟨q4,j7,f1,f7⟩
     ·rcases h.cash67 with q1|⟨q1,j0⟩
      ·linarith only[q4,q1]
      ·rcases jetCost with ⟨q2,q3,q8,j1⟩|⟨q2,q3,q8,j1,g5⟩|⟨q2,q3⟩|⟨q2,q3,q8⟩|⟨q2,q3⟩|⟨q2,q3,q8⟩|⟨q2,q3,q8⟩|⟨q2,q3⟩
       ·linarith only[q2,j3]
       ·linarith only[q2,j3]
       ·linarith only[q2,j3]
       ·linarith only[q2,j3]
       ·linarith only[j7,hz.hw,bone,az,av,h.q.hc,j0,erz,q4,h.q.hr,h.cz,h.q.hL,h.q.hX,f2,q7,h.q.hv.1,q3,j3]
       ·linarith only[q2,j3]
       ·linarith only[q2,j3]
       ·linarith only[q2,j3]
     ·rcases jetCost with ⟨q1,j0,j5,j6⟩|⟨q1,j0,j5,j6,g2⟩|⟨q1,j0⟩|⟨q1,j0,j5⟩|⟨q1,j0⟩|⟨q1,j0,j5⟩|⟨q1,j0,j5⟩|⟨q1,j0⟩
      ·linarith only[q1,j3]
      ·linarith only[q1,j3]
      ·linarith only[q1,j3]
      ·linarith only[q1,j3]
      ·linarith only[j2,h.limit,ez,ezr,q4,h.q.hc,j7,un,re,h.cz,h.q.hL,h.q.hX,f2,q7,h.q.hi,j0,bzero,j3]
      ·linarith only[q1,j3]
      ·linarith only[q1,j3]
      ·linarith only[q1,j3]
     ·rcases jetCost with ⟨q1,j0,j5,j6⟩|⟨q1,j0,j5,j6,g2⟩|⟨q1,j0⟩|⟨q1,j0,j5⟩|⟨q1,j0⟩|⟨q1,j0,j5⟩|⟨q1,j0,j5⟩|⟨q1,j0⟩
      ·linarith only[q1,j3]
      ·linarith only[q1,j3]
      ·linarith only[q1,j3]
      ·linarith only[q1,j3]
      ·linarith only[f7,erz,h.q.hv.1,h.q.hv.2,h.q.hc,hz.hw,h.limit,q4,ut,h.cz,h.q.hL,h.q.hX,f2,q7,h.q.hr,j0,bzero,j3]
      ·linarith only[q1,j3]
      ·linarith only[q1,j3]
      ·linarith only[q1,j3]
     ·rcases jetCost with ⟨q1,j0,j5,j6⟩|⟨q1,j0,j5,j6,g2⟩|⟨q1,j0⟩|⟨q1,j0,j5⟩|⟨q1,j0⟩|⟨q1,j0,j5⟩|⟨q1,j0,j5⟩|⟨q1,j0⟩
      ·linarith only[q1,j3]
      ·linarith only[q1,j3]
      ·linarith only[q1,j3]
      ·linarith only[q1,j3]
      ·linarith only[f7,ezr,ez,erz,h.q.hc,h.q.hi,q4,un,re,h.cz,h.q.hL,h.q.hX,f2,q7,h.limit,j0,bzero,j3]
      ·linarith only[q1,j3]
      ·linarith only[q1,j3]
      ·linarith only[q1,j3]
     ·rcases jetCost with ⟨q1,j0,j5,j6⟩|⟨q1,j0,j5,j6,g2⟩|⟨q1,j0⟩|⟨q1,j0,j5⟩|⟨q1,j0⟩|⟨q1,j0,j5⟩|⟨q1,j0,j5⟩|⟨q1,j0⟩
      ·linarith only[q1,j3]
      ·linarith only[q1,j3]
      ·linarith only[q1,j3]
      ·linarith only[q1,j3]
      ·linarith only[f7,h.q.hv.2,h.q.hv.1,erz,h.q.hc,f1,ez,q4,ut,h.cz,h.q.hL,h.q.hX,f2,q7,h.q.hr,j0,bzero,j3]
      ·linarith only[q1,j3]
      ·linarith only[q1,j3]
      ·linarith only[q1,j3]
     ·rcases jetCost with ⟨q1,j0,j5,j6⟩|⟨q1,j0,j5,j6,g2⟩|⟨q1,j0⟩|⟨q1,j0,j5⟩|⟨q1,j0⟩|⟨q1,j0,j5⟩|⟨q1,j0,j5⟩|⟨q1,j0⟩
      ·linarith only[q1,j3]
      ·linarith only[q1,j3]
      ·linarith only[q1,j3]
      ·linarith only[q1,j3]
      ·linarith only[f7,j2,ez,h.q.hi,h.q.hc,ezr,q4,un,re,h.cz,h.q.hL,h.q.hX,f2,q7,h.limit,j0,bzero,j3]
      ·linarith only[q1,j3]
      ·linarith only[q1,j3]
      ·linarith only[q1,j3]
     ·rcases jetCost with ⟨q1,j0,j5,j6⟩|⟨q1,j0,j5,j6,g2⟩|⟨q1,j0⟩|⟨q1,j0,j5⟩|⟨q1,j0⟩|⟨q1,j0,j5⟩|⟨q1,j0,j5⟩|⟨q1,j0⟩
      ·linarith only[q1,j3]
      ·linarith only[q1,j3]
      ·linarith only[q1,j3]
      ·linarith only[q1,j3]
      ·linarith only[f7,j2,ez,h.q.hi,h.q.hc,ezr,q4,un,re,h.cz,h.q.hL,h.q.hX,f2,q7,h.limit,j0,bzero,j3]
      ·linarith only[q1,j3]
      ·linarith only[q1,j3]
      ·linarith only[q1,j3]
    ·linarith only[q6,j3]
    ·linarith only[q6,j3]
    ·linarith only[q6,j3]
  ·rcases h.noGPay with j2|⟨j2,j8⟩|j2
   ·linarith only[h.so,hz.hw,h.q.he.1,az,j2,h.b0,h.q.hv.1,h.q.hv.2,j3]
   ·rcases h.cash67 with q6|⟨q6,q7⟩
    ·linarith only[j2,q6]
    ·rcases mix with ⟨q4,j7,f1,f7⟩|⟨q4,j7,f1,f7,g4⟩|⟨q4,j7⟩|⟨q4,j7,f1⟩|⟨q4,j7⟩|⟨q4,j7,f1⟩|⟨q4,j7,f1⟩|⟨q4,j7⟩
     ·linarith only[q4,j3]
     ·linarith only[q4,j3]
     ·linarith only[q4,j3]
     ·linarith only[q4,j3]
     ·rcases jetCost with ⟨q1,j0,j5,j6⟩|⟨q1,j0,j5,j6,g2⟩|⟨q1,j0⟩|⟨q1,j0,j5⟩|⟨q1,j0⟩|⟨q1,j0,j5⟩|⟨q1,j0,j5⟩|⟨q1,j0⟩
      ·linarith only[q1,j3]
      ·linarith only[q1,j3]
      ·linarith only[q1,j3]
      ·linarith only[q1,j3]
      ·linarith only[j8,hz.hw,h.q.hr,az,j2,h.q.hc,bone,q7,h.q.hv.1,av,h.cz,h.q.hL,h.q.hX,f2,j7,j0,erz,j3]
      ·linarith only[q1,j3]
      ·linarith only[q1,j3]
      ·linarith only[q1,j3]
     ·linarith only[q4,j3]
     ·linarith only[q4,j3]
     ·linarith only[q4,j3]
   ·rcases mix with ⟨q6,q7,j9,f8⟩|⟨q6,q7,j9,f8,g0⟩|⟨q6,q7⟩|⟨q6,q7,j9⟩|⟨q6,q7⟩|⟨q6,q7,j9⟩|⟨q6,q7,j9⟩|⟨q6,q7⟩
    ·linarith only[q6,j3]
    ·linarith only[q6,j3]
    ·linarith only[q6,j3]
    ·linarith only[q6,j3]
    ·rcases h.zeros60 with ⟨q4,j7⟩|⟨q4,j7⟩|⟨q4,j7,f1,f7⟩|⟨q4,j7,f1,f7⟩|⟨q4,j7,f1,f7⟩|⟨q4,j7,f1,f7⟩|⟨q4,j7,f1,f7⟩
     ·rcases h.cash67 with q1|⟨q1,j0⟩
      ·linarith only[q4,q1]
      ·rcases jetCost with ⟨q2,q3,q8,j1⟩|⟨q2,q3,q8,j1,g5⟩|⟨q2,q3⟩|⟨q2,q3,q8⟩|⟨q2,q3⟩|⟨q2,q3,q8⟩|⟨q2,q3,q8⟩|⟨q2,q3⟩
       ·linarith only[q2,j3]
       ·linarith only[q2,j3]
       ·linarith only[q2,j3]
       ·linarith only[q2,j3]
       ·linarith only[j7,hz.hw,q4,az,h.q.hv.1,h.q.hc,j0,erz,h.q.hr,av,h.cz,h.q.hL,h.q.hX,f2,q7,bone,q3,j3]
       ·linarith only[q2,j3]
       ·linarith only[q2,j3]
       ·linarith only[q2,j3]
     ·rcases jetCost with ⟨q1,j0,j5,j6⟩|⟨q1,j0,j5,j6,g2⟩|⟨q1,j0⟩|⟨q1,j0,j5⟩|⟨q1,j0⟩|⟨q1,j0,j5⟩|⟨q1,j0,j5⟩|⟨q1,j0⟩
      ·linarith only[q1,j3]
      ·linarith only[q1,j3]
      ·linarith only[q1,j3]
      ·linarith only[q1,j3]
      ·linarith only[j2,h.limit,ez,ezr,q4,h.q.hc,j7,un,re,h.cz,h.q.hL,h.q.hX,f2,q7,h.q.hi,j0,bzero,j3]
      ·linarith only[q1,j3]
      ·linarith only[q1,j3]
      ·linarith only[q1,j3]
     ·rcases jetCost with ⟨q1,j0,j5,j6⟩|⟨q1,j0,j5,j6,g2⟩|⟨q1,j0⟩|⟨q1,j0,j5⟩|⟨q1,j0⟩|⟨q1,j0,j5⟩|⟨q1,j0,j5⟩|⟨q1,j0⟩
      ·linarith only[q1,j3]
      ·linarith only[q1,j3]
      ·linarith only[q1,j3]
      ·linarith only[q1,j3]
      ·linarith only[f7,erz,h.q.hv.1,h.q.hv.2,h.q.hc,hz.hw,h.limit,q4,ut,h.cz,h.q.hL,h.q.hX,f2,q7,h.q.hr,j0,bzero,j3]
      ·linarith only[q1,j3]
      ·linarith only[q1,j3]
      ·linarith only[q1,j3]
     ·rcases jetCost with ⟨q1,j0,j5,j6⟩|⟨q1,j0,j5,j6,g2⟩|⟨q1,j0⟩|⟨q1,j0,j5⟩|⟨q1,j0⟩|⟨q1,j0,j5⟩|⟨q1,j0,j5⟩|⟨q1,j0⟩
      ·linarith only[q1,j3]
      ·linarith only[q1,j3]
      ·linarith only[q1,j3]
      ·linarith only[q1,j3]
      ·linarith only[f7,ezr,ez,erz,h.q.hc,h.q.hi,q4,un,re,h.cz,h.q.hL,h.q.hX,f2,q7,h.limit,j0,bzero,j3]
      ·linarith only[q1,j3]
      ·linarith only[q1,j3]
      ·linarith only[q1,j3]
     ·rcases jetCost with ⟨q1,j0,j5,j6⟩|⟨q1,j0,j5,j6,g2⟩|⟨q1,j0⟩|⟨q1,j0,j5⟩|⟨q1,j0⟩|⟨q1,j0,j5⟩|⟨q1,j0,j5⟩|⟨q1,j0⟩
      ·linarith only[q1,j3]
      ·linarith only[q1,j3]
      ·linarith only[q1,j3]
      ·linarith only[q1,j3]
      ·linarith only[f7,h.q.hv.2,h.q.hv.1,erz,h.q.hc,f1,ez,q4,ut,h.cz,h.q.hL,h.q.hX,f2,q7,h.q.hr,j0,bzero,j3]
      ·linarith only[q1,j3]
      ·linarith only[q1,j3]
      ·linarith only[q1,j3]
     ·rcases jetCost with ⟨q1,j0,j5,j6⟩|⟨q1,j0,j5,j6,g2⟩|⟨q1,j0⟩|⟨q1,j0,j5⟩|⟨q1,j0⟩|⟨q1,j0,j5⟩|⟨q1,j0,j5⟩|⟨q1,j0⟩
      ·linarith only[q1,j3]
      ·linarith only[q1,j3]
      ·linarith only[q1,j3]
      ·linarith only[q1,j3]
      ·linarith only[f7,j2,ez,h.q.hi,h.q.hc,ezr,q4,un,re,h.cz,h.q.hL,h.q.hX,f2,q7,h.limit,j0,bzero,j3]
      ·linarith only[q1,j3]
      ·linarith only[q1,j3]
      ·linarith only[q1,j3]
     ·rcases jetCost with ⟨q1,j0,j5,j6⟩|⟨q1,j0,j5,j6,g2⟩|⟨q1,j0⟩|⟨q1,j0,j5⟩|⟨q1,j0⟩|⟨q1,j0,j5⟩|⟨q1,j0,j5⟩|⟨q1,j0⟩
      ·linarith only[q1,j3]
      ·linarith only[q1,j3]
      ·linarith only[q1,j3]
      ·linarith only[q1,j3]
      ·linarith only[f7,j2,ez,h.q.hi,h.q.hc,ezr,q4,un,re,h.cz,h.q.hL,h.q.hX,f2,q7,h.limit,j0,bzero,j3]
      ·linarith only[q1,j3]
      ·linarith only[q1,j3]
      ·linarith only[q1,j3]
    ·linarith only[q6,j3]
    ·linarith only[q6,j3]
    ·linarith only[q6,j3]
  ·rcases cashZ with j2|j2|⟨j2,j8⟩|⟨j2,j8⟩|j2
   ·rcases mix with ⟨q6,q7,j9,f8⟩|⟨q6,q7,j9,f8,g0⟩|⟨q6,q7⟩|⟨q6,q7,j9⟩|⟨q6,q7⟩|⟨q6,q7,j9⟩|⟨q6,q7,j9⟩|⟨q6,q7⟩
    ·linarith only[q6,j3]
    ·linarith only[q6,j3]
    ·linarith only[q6,j3]
    ·linarith only[q6,j3]
    ·linarith only[j3,q6]
    ·rcases jetCost with ⟨q4,j7,f1,f7⟩|⟨q4,j7,f1,f7,g4⟩|⟨q4,j7⟩|⟨q4,j7,f1⟩|⟨q4,j7⟩|⟨q4,j7,f1⟩|⟨q4,j7,f1⟩|⟨q4,j7⟩
     ·linarith only[q4,j3]
     ·linarith only[q4,j3]
     ·linarith only[q4,j3]
     ·linarith only[q4,j3]
     ·linarith only[j3,q4]
     ·linarith only[j2,ez,kwz,h.q.hc,h.q.hi,uk,h.pay.pos,uv,bone,h.q.hL,q7,f2,j9,kz,f1,bzero,j3]
     ·linarith only[j2,ez,kwz,h.q.hc,h.q.hi,uk,h.pay.pos,uv,bone,h.q.hL,q7,f2,j9,kz,f1,bzero,j3]
     ·linarith only[q6,q4]
    ·rcases jetCost with ⟨q4,j7,f1,f7⟩|⟨q4,j7,f1,f7,g4⟩|⟨q4,j7⟩|⟨q4,j7,f1⟩|⟨q4,j7⟩|⟨q4,j7,f1⟩|⟨q4,j7,f1⟩|⟨q4,j7⟩
     ·linarith only[q4,j3]
     ·linarith only[q4,j3]
     ·linarith only[q4,j3]
     ·linarith only[q4,j3]
     ·linarith only[j3,q4]
     ·linarith only[j2,ez,kwz,h.q.hc,h.q.hi,uk,h.pay.pos,uv,bone,h.q.hL,j7,f2,j9,kz,f1,bzero,j3]
     ·linarith only[j2,ez,kwz,h.q.hc,h.q.hi,uk,h.pay.pos,uv,bone,h.q.hL,h.q.hX,f2,j9,kz,f1,bzero,j3]
     ·linarith only[q6,q4]
    ·rcases jetCost with ⟨q4,j7,f1,f7⟩|⟨q4,j7,f1,f7,g4⟩|⟨q4,j7⟩|⟨q4,j7,f1⟩|⟨q4,j7⟩|⟨q4,j7,f1⟩|⟨q4,j7,f1⟩|⟨q4,j7⟩
     ·linarith only[q4,q6]
     ·linarith only[q4,q6]
     ·linarith only[q4,q6]
     ·linarith only[q4,q6]
     ·linarith only[q4,q6]
     ·linarith only[q4,q6]
     ·linarith only[q4,q6]
     ·linarith only[ez,j2,h.q.hc,h.q.hi,uk,h.pay.pos,uv,bone,kwz,h.q.hL,h.q.hX,f2,q7,kz,j7,bzero,q6]
   ·rcases mix with ⟨q6,q7,j9,f8⟩|⟨q6,q7,j9,f8,g0⟩|⟨q6,q7⟩|⟨q6,q7,j9⟩|⟨q6,q7⟩|⟨q6,q7,j9⟩|⟨q6,q7,j9⟩|⟨q6,q7⟩
    ·linarith only[q6,j2]
    ·linarith only[q6,j2]
    ·linarith only[q6,j2]
    ·linarith only[q6,j2]
    ·linarith only[q6,j2]
    ·linarith only[q6,j2]
    ·linarith only[q6,j2]
    ·rcases jetCost with ⟨q4,j7,f1,f7⟩|⟨q4,j7,f1,f7,g4⟩|⟨q4,j7⟩|⟨q4,j7,f1⟩|⟨q4,j7⟩|⟨q4,j7,f1⟩|⟨q4,j7,f1⟩|⟨q4,j7⟩
     ·linarith only[q4,j2]
     ·linarith only[q4,j2]
     ·linarith only[q4,j2]
     ·linarith only[q4,j2]
     ·linarith only[q4,j2]
     ·linarith only[q4,j2]
     ·linarith only[q4,j2]
     ·linarith only[ez,kwz,h.q.hc,h.q.hi,uk,h.pay.pos,uv,bone,h.cz,h.q.hL,h.q.hX,f2,q7,kz,j7,bzero,j2]
   ·rcases mix with ⟨q6,q7,j9,f8⟩|⟨q6,q7,j9,f8,g0⟩|⟨q6,q7⟩|⟨q6,q7,j9⟩|⟨q6,q7⟩|⟨q6,q7,j9⟩|⟨q6,q7,j9⟩|⟨q6,q7⟩
    ·linarith only[q6,j2]
    ·linarith only[q6,j2]
    ·linarith only[q6,j2]
    ·linarith only[q6,j2]
    ·linarith only[q6,j2]
    ·linarith only[q6,j2]
    ·linarith only[q6,j2]
    ·rcases h.vCases with q4|⟨q4,j7,f1,f7,g4,y0⟩
     ·rcases h.fix with q1|⟨q1,j0,j5⟩
      ·rcases splitGap53 h.q.hp (by decide) (31) with q2|q2
       ·linarith only[kwz,q2,h.q.hv.1,ez,j2]
       ·rcases h.zeros60 with ⟨q0,q5⟩|⟨q0,q5⟩|⟨q0,q5,q9,j4⟩|⟨q0,q5,q9,j4⟩|⟨q0,q5,q9,j4⟩|⟨q0,q5,q9,j4⟩|⟨q0,q5,q9,j4⟩
        ·linarith only[q0,q1]
        ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (0) with f0|f0
         ·linarith only[q1,ay,q2,q4,h.q.hc,h.b0,h.so,h.q.hi,h.pay.pos,q5,ut,h.cz,h.q.hL,h.q.hX,f2,q7,f0,j2,bzero,j8]
         ·rcases step53 k (0) with g7|g7
          ·linarith only[h.so,g7,h.q.hv.1,h.q.hc,h.b0,q2,ez,h.pay.pos,q1,ut,h.cz,h.q.hL,h.q.hX,f2,q7,j2,bzero,j8]
          ·linarith only[q4,ez,q2,h.q.hi,h.q.hc,g7,h.pay.pos,q1,ut,h.cz,h.q.hL,h.q.hX,f2,q7,bzero,j8]
        ·linarith only[ez,h.q.hv.1,h.so,q5,h.q.hc,h.b0,q9,h.pay.floor,q1,ut,h.cz,h.q.hL,h.q.hX,f2,q7,h.q.he.2,j2,bzero,j8]
        ·linarith only[j4,ez,h.so,q5,h.q.hc,h.b0,q9,h.q.hi,q1,ut,h.cz,h.q.hL,h.q.hX,f2,q7,h.q.he.2,j2,bzero,j8]
        ·linarith only[ez,h.q.hv.1,h.so,q5,h.q.hc,h.b0,q9,h.pay.floor,q1,ut,h.cz,h.q.hL,h.q.hX,f2,q7,h.q.he.2,j2,bzero,j8]
        ·linarith only[h.q.he.2,q4,h.so,q5,h.q.hc,h.b0,j4,q9,q1,ut,h.cz,h.q.hL,h.q.hX,f2,q7,ez,j2,bzero,j8]
        ·linarith only[h.q.he.2,h.q.hv.1,h.so,q5,h.q.hc,h.b0,j4,q9,q1,ut,h.cz,h.q.hL,h.q.hX,f2,q7,ez,j2,bzero,j8]
      ·rcases h.uCases with q2|⟨q2,q3,q8,j1,g5⟩
       ·rcases splitGap53 h.q.hp (by decide) (31) with q0|q0
        ·linarith only[kwz,h.q.hv.1,q0,ez,j2]
        ·rcases splitGap53 h.modT (by decide) (0) with f0|f0
         ·linarith only[q1,q2,f0]
         ·linarith only[f0,un,q0,q4,h.q.hc,h.b0,h.so,h.q.hi,h.pay.pos,bone,h.cz,h.q.hL,h.q.hX,f2,q7,h.q.he.2,j2,j8]
       ·rcases h.cash67 with q0|⟨q0,q5⟩
        ·linarith only[q1,q0]
        ·rcases splitGap53 h.q.hp (by decide) (31) with f0|f0
         ·linarith only[kwz,h.q.hv.1,ez,f0,j2]
         ·linarith only[h.q.he.2,q5,f0,h.q.hi,h.q.hc,g5,bone,av,q4,h.cz,h.q.hL,h.q.hX,f2,q7,q2,j2,bzero,j8]
     ·obtain ⟨ve,vr,vw,_⟩:=hz.hv q4
      rcases h.neg hz with q1|⟨q1,j0⟩
      ·linarith only[q1,ez,g4,h.q.hi,h.q.hc,h.b0,h.so,h.pay.pos,uv,h.cz,h.q.hL,h.q.hX,f2,q7,q4,j2,bzero,j8]
      ·linarith only[uv,ez,h.q.hi,h.q.hc,kz,j0,h.pay.pos,q4,g4,h.cz,h.q.hL,h.q.hX,f2,q7,j2,bzero,j8]
   ·rcases mix with ⟨q6,q7,j9,f8⟩|⟨q6,q7,j9,f8,g0⟩|⟨q6,q7⟩|⟨q6,q7,j9⟩|⟨q6,q7⟩|⟨q6,q7,j9⟩|⟨q6,q7,j9⟩|⟨q6,q7⟩
    ·linarith only[q6,j3]
    ·linarith only[q6,j3]
    ·linarith only[q6,j3]
    ·linarith only[q6,j3]
    ·linarith only[j3,q6]
    ·linarith only[ez,kwz,h.q.hc,h.q.hi,uk,h.pay.pos,uv,bone,h.cz,h.q.hL,q7,f2,j9,kz,j3,bzero,j8]
    ·linarith only[q7,ez,kwz,h.q.hc,h.q.hi,uk,h.pay.pos,uv,bone,h.q.hL,h.q.hX,f2,j9,kz,j3,bzero,j8]
    ·linarith only[j2,q6]
   ·linarith only[j2,j3]
 ·intro k r e w a H G c b v i p T u z L xT yT yW yJ h lev hb0 hg ie hw hf hp cost mix jetCost
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ef,gr,her,lf⟩:=h.outside hg hw hf
  have bzero : 0 ≤ max (T-2) 0 := le_max_right _ _
  have bone : T-2 ≤ max (T-2) 0 := le_max_left _ _
  simp only[JSpec72,dSpec] at jetCost
  simp only[TSpec62,psiSpec] at mix
  obtain ⟨cost,more⟩:=cost
  rcases cost with ⟨j3,f2⟩|⟨j3,f2⟩|⟨j3,f2,g1⟩|⟨j3,f2,g1⟩|⟨j3,f2⟩
  ·rcases hf with j2|j2
   ·rcases costs53 mix hp with ⟨q6,q7⟩|⟨q6,q7,j9⟩|⟨q6,q7,j9⟩|⟨q6,q7⟩
    ·linarith only[h.q.hi,j2,ie,h.q.he.2,h.q.hc,uk,h.pay.pos,bone,h.cz,h.q.hL,h.q.hX,f2,q7,uv,jetCost,bzero,hg]
    ·linarith only[j3,ie,h.q.hv.1,h.q.hc,h.b0,h.q.he.1,j2,h.pay.pos,uv,bone,h.cz,h.q.hL,h.q.hX,f2,j9,h.so,jetCost,bzero,hg]
    ·linarith only[j3,q6]
    ·linarith only[j3,q6]
   ·rcases costs53 mix hp with ⟨q6,q7⟩|⟨q6,q7,j9⟩|⟨q6,q7,j9⟩|⟨q6,q7⟩
    ·linarith only[j3,j2,h.q.hi,h.so,h.q.ha,h.q.hc,h.b0,h.q.he.1,h.q.hv.1,h.pay.pos,av,bone,h.cz,h.q.hL,h.q.hX,f2,q7,jetCost,bzero,hg]
    ·linarith only[h.so,j3,h.q.hv.1,h.q.he.1,h.q.hi,h.q.hc,h.b0,av,j2,h.pay.pos,bone,un,h.cz,h.q.hL,h.q.hX,f2,j9,jetCost,bzero,hg]
    ·linarith only[j3,q6]
    ·linarith only[j3,q6]
  ·rcases hf with j2|j2
   ·rcases costs53 mix hp with ⟨q6,q7⟩|⟨q6,q7,j9⟩|⟨q6,q7,j9⟩|⟨q6,q7⟩
    ·linarith only[j3,q6]
    ·linarith only[j3,h.q.hv.1,h.q.he.1,h.q.hc,h.b0,ie,j2,h.pay.pos,uv,bone,h.cz,h.q.hL,h.q.hX,f2,j9,h.so,jetCost,bzero,hg]
    ·linarith only[j3,q6]
    ·linarith only[j3,q6]
   ·rcases costs53 mix hp with ⟨q6,q7⟩|⟨q6,q7,j9⟩|⟨q6,q7,j9⟩|⟨q6,q7⟩
    ·linarith only[j3,q6]
    ·linarith only[h.so,j3,h.q.hv.1,h.q.he.1,h.q.hi,h.q.hc,h.b0,av,j2,h.pay.pos,bone,un,h.cz,h.q.hL,h.q.hX,f2,j9,jetCost,bzero,hg]
    ·linarith only[j3,q6]
    ·linarith only[j3,q6]
  ·rcases hf with j2|j2
   ·rcases id hp with q6|⟨q6,q7⟩|q6
    ·linarith only[q6,j3]
    ·rcases costs53 mix hp with ⟨q4,j7⟩|⟨q4,j7,f1⟩|⟨q4,j7,f1⟩|⟨q4,j7⟩
     ·linarith only[q4,j3]
     ·linarith only[j7,j3]
     ·linarith only[h.pay.pos,j2,ie,h.q.hv.1,h.q.hc,h.b0,h.q.he.1,hg,uv,bone,h.cz,q7,h.q.hX,g1,f1,h.so,jetCost,bzero,q6]
     ·linarith only[q6,q4]
    ·rcases costs53 mix hp with ⟨q4,j7⟩|⟨q4,j7,f1⟩|⟨q4,j7,f1⟩|⟨q4,j7⟩
     ·linarith only[q4,q6]
     ·linarith only[j7,q6]
     ·linarith only[q4,q6]
     ·linarith only[h.pay.pos,j2,ie,h.q.hi,h.q.hc,h.b0,h.q.he.1,hg,uv,bone,h.cz,h.q.hL,h.q.hX,g1,j7,h.so,jetCost,bzero,ef]
   ·rcases id hp with q6|⟨q6,q7⟩|q6
    ·linarith only[q6,j3]
    ·rcases costs53 mix hp with ⟨q4,j7⟩|⟨q4,j7,f1⟩|⟨q4,j7,f1⟩|⟨q4,j7⟩
     ·linarith only[q4,j3]
     ·linarith only[j7,j3]
     ·rcases splitGap53 h.modT (by decide) (0) with q1|q1
      ·linarith only[h.pay.pos,h.so,j2,av,h.q.hv.1,h.q.hi,h.q.hc,h.b0,h.q.he.1,hg,q1,un,h.cz,q7,h.q.hX,g1,f1,jetCost,bzero,q6]
      ·linarith only[q1,h.so,j2,bone,h.q.hv.1,h.q.hi,h.q.hc,h.b0,h.q.he.1,hg,un,h.pay.pos,h.cz,q7,h.q.hX,g1,f1,jetCost,av,q6]
     ·linarith only[q6,q4]
    ·rcases costs53 mix hp with ⟨q4,j7⟩|⟨q4,j7,f1⟩|⟨q4,j7,f1⟩|⟨q4,j7⟩
     ·linarith only[q4,q6]
     ·linarith only[j7,q6]
     ·linarith only[q4,q6]
     ·linarith only[h.pay.floor,hw,av,ie,h.q.hi,j2,her,cm,h.q.he.2,bone,un,h.cz,h.q.hL,h.q.hX,g1,j7,jetCost,bzero,q6]
  ·rcases hf with j2|j2
   ·rcases costs53 mix hp with ⟨q6,q7⟩|⟨q6,q7,j9⟩|⟨q6,q7,j9⟩|⟨q6,q7⟩
    ·linarith only[q6,j3]
    ·linarith only[q7,j3]
    ·linarith only[q6,j3]
    ·linarith only[hw,h.pay.floor,ie,av,h.q.hi,h.q.hc,j2,hg,uv,bone,h.cz,h.q.hL,h.q.hX,g1,q7,h.q.he.2,jetCost,bzero,j3]
   ·rcases costs53 mix hp with ⟨q6,q7⟩|⟨q6,q7,j9⟩|⟨q6,q7,j9⟩|⟨q6,q7⟩
    ·linarith only[q6,j3]
    ·linarith only[q7,j3]
    ·linarith only[q6,j3]
    ·linarith only[h.pay.floor,hw,av,ie,her,h.q.he.2,j2,cm,h.q.hi,bone,un,h.cz,h.q.hL,h.q.hX,g1,q7,jetCost,bzero,j3]
  ·rcases hf with j2|j2
   ·rcases costs53 mix hp with ⟨q6,q7⟩|⟨q6,q7,j9⟩|⟨q6,q7,j9⟩|⟨q6,q7⟩
    ·linarith only[q6,j3]
    ·linarith only[q7,j3]
    ·linarith only[q6,j3]
    ·linarith only[hw,h.pay.floor,ie,av,h.q.hi,h.q.hc,j2,hg,uv,bone,h.cz,h.q.hL,h.q.hX,f2,q7,h.q.he.2,jetCost,bzero,j3]
   ·rcases costs53 mix hp with ⟨q6,q7⟩|⟨q6,q7,j9⟩|⟨q6,q7,j9⟩|⟨q6,q7⟩
    ·linarith only[q6,j3]
    ·linarith only[q7,j3]
    ·linarith only[q6,j3]
    ·linarith only[j3,h.pay.floor,ie,bone,j2,her,h.q.he.2,av,cm,hw,h.q.hi,un,h.cz,h.q.hL,h.q.hX,f2,q7,jetCost,bzero]
 ·intro k r e w a H G c b v i p T u z L xT yT yW yJ h lev hg ie hk hs hv hL hX cost mix jetCost jlog
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have y9:=h.pay.pos;have o0:=h.q.he.1;have o2:=h.q.hv.1;have o4:=h.q.hc;have o6:=h.q.hi;have o7:=h.q.hr;have o8:=h.q.ha;have t1:=h.cz;have t3:=h.b0;have t4:=h.so
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have rv:2*v≤r:=by have :=h.q.hv;have :=o7;by_cases t:v=1<;>[have :=hv t;skip]<;>omega
  have bzero : 0 ≤ max (T-2) 0 := le_max_right _ _
  have bone : T-2 ≤ max (T-2) 0 := le_max_left _ _
  obtain ⟨N,nu3,lmu3,xmu3,nuq3,rest3,eqn3⟩:=jetCost
  obtain ⟨R,nu2,lmu2,xmu2,nuq2,rest2,eqn2⟩:=mix
  obtain ⟨M,nu,lmu,xmu,nuq,rest,eqn⟩:=cost
  rcases h.step hg with g0x0|g0x0
  ·specialize eqn2 g0x0
   simp only[TSpec62,psiSpec] at eqn2
   specialize eqn3 g0x0
   simp only[JSpec72,dSpec] at eqn3
   specialize eqn g0x0
   simp only[Mode53.spec,gSpec45,pSpec45] at eqn
   rcases eqn with ⟨wax0,wax1⟩|⟨wax0,wax1,wax2,wax3⟩|⟨wax0,wax1,wax2,wax3⟩|⟨wax0,wax1,wax2⟩
   ·rcases nu3 with j2|j2
    ·rcases nu2 with q6|q6
     ·rcases nu with q4|q4
      ·rcases eqn2 with ⟨q1,j0⟩|⟨q1,j0,j5,j6⟩|⟨q1,j0,j5,j6⟩|⟨q1,j0,j5⟩
       ·rcases eqn3 with ⟨q2,q3⟩|⟨q2,q3,q8,j1⟩|⟨q2,q3,q8,j1⟩|⟨q2,q3,q8⟩
        ·linarith only[hk,o0,t4,o8,j2,o4,t3,o6,o2,y9,av,bone,t1,wax0,hX,wax1,j0,lmu3,q4,hg,bzero,q3]
        ·linarith only[hk,o0,t4,o8,o4,t3,o6,o2,y9,av,bone,t1,j1,q8,wax1,j0,wax0,q4,hg,bzero,q3]
        ·linarith only[hk,o0,t4,o8,q8,o4,t3,o6,o2,y9,av,bone,t1,j1,wax1,j0,wax0,q4,hg,bzero,q3]
        ·linarith only[hk,o0,t4,o8,o4,t3,o6,o2,y9,av,bone,t1,q3,q8,wax1,j0,wax0,q4,hg,bzero,q2]
       ·rcases eqn3 with ⟨q2,q3⟩|⟨q2,q3,q8,j1⟩|⟨q2,q3,q8,j1⟩|⟨q2,q3,q8⟩
        ·linarith only[hk,o0,t4,o8,o4,t3,o6,o2,y9,av,bone,t1,q3,j5,wax1,j6,wax0,q4,hg,bzero,j0]
        ·linarith only[hk,o0,t4,o8,o4,t3,o6,o2,y9,av,bone,t1,j1,j5,wax1,j6,wax0,q4,hg,bzero,j0]
        ·linarith only[hk,o0,t4,o8,q8,o4,t3,o6,o2,y9,av,bone,t1,j1,wax1,j6,wax0,q4,hg,bzero,j0]
        ·linarith only[hk,o0,t4,o8,o4,t3,o6,o2,y9,av,bone,t1,q3,q8,wax1,j6,wax0,q4,hg,bzero,q2]
       ·rcases eqn3 with ⟨q2,q3⟩|⟨q2,q3,q8,j1⟩|⟨q2,q3,q8,j1⟩|⟨q2,q3,q8⟩
        ·linarith only[hk,o0,t4,o8,j5,o4,t3,o6,o2,y9,av,bone,t1,q3,wax1,j6,wax0,q4,hg,bzero,j0]
        ·linarith only[hk,o0,t4,o8,j5,o4,t3,o6,o2,y9,av,bone,t1,j1,wax1,j6,wax0,q4,hg,bzero,j0]
        ·linarith only[hk,o0,t4,o8,j5,o4,t3,o6,o2,y9,av,bone,t1,j1,wax1,j6,wax0,q4,hg,bzero,j0]
        ·linarith only[hk,o0,t4,o8,o4,t3,o6,o2,y9,av,bone,t1,q3,q8,wax1,j6,wax0,q4,hg,bzero,q2]
       ·rcases eqn3 with ⟨q2,q3⟩|⟨q2,q3,q8,j1⟩|⟨q2,q3,q8,j1⟩|⟨q2,q3,q8⟩
        ·linarith only[hk,o0,t4,o8,o4,t3,o6,o2,y9,av,bone,t1,j0,q3,wax1,q1,wax0,q4,hg,bzero,j5]
        ·linarith only[hk,o0,t4,o8,o4,t3,o6,o2,y9,av,bone,t1,j0,j1,wax1,q1,wax0,q4,hg,bzero,j5]
        ·linarith only[hk,o0,t4,o8,o4,t3,o6,o2,y9,av,bone,t1,j0,j1,wax1,q1,wax0,q4,hg,bzero,j5]
        ·linarith only[hk,o0,t4,o8,o4,t3,o6,o2,y9,av,bone,t1,j0,q8,wax1,q1,wax0,q4,hg,bzero,j5]
      ·rcases eqn2 with ⟨q1,j0⟩|⟨q1,j0,j5,j6⟩|⟨q1,j0,j5,j6⟩|⟨q1,j0,j5⟩
       ·rcases eqn3 with ⟨q2,q3⟩|⟨q2,q3,q8,j1⟩|⟨q2,q3,q8,j1⟩|⟨q2,q3,q8⟩
        ·linarith only[hk,o2,q4,o4,t3,uv,ie,lmu,bone,t1,wax0,hX,wax1,j0,y9,t4,hg,o0,bzero,q3]
        ·linarith only[hk,o2,q4,o4,t3,uv,ie,wax0,bone,t1,j1,q8,wax1,j0,y9,t4,hg,o0,bzero,q3]
        ·linarith only[hk,o2,q4,q8,o4,t3,uv,ie,wax0,bone,t1,j1,wax1,j0,y9,t4,hg,o0,bzero,q3]
        ·linarith only[hk,o2,q4,o4,t3,uv,ie,wax0,bone,t1,q3,q8,wax1,j0,y9,t4,hg,o0,bzero,q2]
       ·rcases eqn3 with ⟨q2,q3⟩|⟨q2,q3,q8,j1⟩|⟨q2,q3,q8,j1⟩|⟨q2,q3,q8⟩
        ·linarith only[hk,o2,q4,o4,t3,uv,ie,wax0,bone,t1,q3,j5,wax1,j6,y9,t4,hg,o0,bzero,j0]
        ·linarith only[hk,o2,q4,o4,t3,uv,ie,wax0,bone,t1,j1,j5,wax1,j6,y9,t4,hg,o0,bzero,j0]
        ·linarith only[hk,o2,q4,q8,o4,t3,uv,ie,wax0,bone,t1,j1,wax1,j6,y9,t4,hg,o0,bzero,j0]
        ·linarith only[hk,o2,q4,o4,t3,uv,ie,wax0,bone,t1,q3,q8,wax1,j6,y9,t4,hg,o0,bzero,q2]
       ·rcases eqn3 with ⟨q2,q3⟩|⟨q2,q3,q8,j1⟩|⟨q2,q3,q8,j1⟩|⟨q2,q3,q8⟩
        ·linarith only[hk,o2,q4,j5,o4,t3,uv,ie,wax0,bone,t1,q3,wax1,j6,y9,t4,hg,o0,bzero,j0]
        ·linarith only[hk,o2,q4,j5,o4,t3,uv,ie,wax0,bone,t1,j1,wax1,j6,y9,t4,hg,o0,bzero,j0]
        ·linarith only[hk,o2,q4,j5,o4,t3,uv,ie,wax0,bone,t1,j1,wax1,j6,y9,t4,hg,o0,bzero,j0]
        ·linarith only[hk,o2,q4,o4,t3,uv,ie,wax0,bone,t1,q3,q8,wax1,j6,y9,t4,hg,o0,bzero,q2]
       ·rcases eqn3 with ⟨q2,q3⟩|⟨q2,q3,q8,j1⟩|⟨q2,q3,q8,j1⟩|⟨q2,q3,q8⟩
        ·linarith only[hk,o2,q4,o4,t3,uv,ie,wax0,bone,t1,j0,q3,wax1,q1,y9,t4,hg,o0,bzero,j5]
        ·linarith only[hk,o2,q4,o4,t3,uv,ie,wax0,bone,t1,j0,j1,wax1,q1,y9,t4,hg,o0,bzero,j5]
        ·linarith only[hk,o2,q4,o4,t3,uv,ie,wax0,bone,t1,j0,j1,wax1,q1,y9,t4,hg,o0,bzero,j5]
        ·linarith only[hk,o2,q4,o4,t3,uv,ie,wax0,bone,t1,j0,q8,wax1,q1,y9,t4,hg,o0,bzero,j5]
     ·rcases nu with q4|q4
      ·rcases eqn2 with ⟨q1,j0⟩|⟨q1,j0,j5,j6⟩|⟨q1,j0,j5,j6⟩|⟨q1,j0,j5⟩
       ·rcases eqn3 with ⟨q2,q3⟩|⟨q2,q3,q8,j1⟩|⟨q2,q3,q8,j1⟩|⟨q2,q3,q8⟩
        ·linarith only[hk,o2,q6,o4,t3,uv,ie,lmu2,bone,t1,q1,hX,wax1,j0,y9,t4,hg,o0,bzero,q3]
        ·linarith only[hk,o2,q6,o4,t3,uv,ie,q1,bone,t1,j1,q8,wax1,j0,y9,t4,hg,o0,bzero,q3]
        ·linarith only[hk,o2,q6,q8,o4,t3,uv,ie,q1,bone,t1,j1,wax1,j0,y9,t4,hg,o0,bzero,q3]
        ·linarith only[hk,o2,q6,o4,t3,uv,ie,q1,bone,t1,q3,q8,wax1,j0,y9,t4,hg,o0,bzero,q2]
       ·rcases eqn3 with ⟨q2,q3⟩|⟨q2,q3,q8,j1⟩|⟨q2,q3,q8,j1⟩|⟨q2,q3,q8⟩
        ·linarith only[t4,hk,o8,o4,t3,o0,o2,o6,bone,t1,q3,j5,wax1,j6,wax0,y9,av,hg,q4,bzero,j0]
        ·linarith only[t4,hk,o8,o4,t3,o0,o2,o6,bone,t1,j1,j5,wax1,j6,wax0,y9,av,hg,q4,bzero,j0]
        ·linarith only[t4,hk,o8,q8,o4,t3,o0,o2,o6,bone,t1,j1,wax1,j6,wax0,y9,av,hg,q4,bzero,j0]
        ·linarith only[t4,hk,o8,o4,t3,o0,o2,o6,bone,t1,q3,q8,wax1,j6,wax0,y9,av,hg,q4,bzero,q2]
       ·rcases eqn3 with ⟨q2,q3⟩|⟨q2,q3,q8,j1⟩|⟨q2,q3,q8,j1⟩|⟨q2,q3,q8⟩
        ·linarith only[t4,hk,o8,j5,o4,t3,o0,o2,o6,bone,t1,q3,wax1,j6,wax0,y9,av,hg,q4,bzero,j0]
        ·linarith only[t4,hk,o8,j5,o4,t3,o0,o2,o6,bone,t1,j1,wax1,j6,wax0,y9,av,hg,q4,bzero,j0]
        ·linarith only[t4,hk,o8,j5,o4,t3,o0,o2,o6,bone,t1,j1,wax1,j6,wax0,y9,av,hg,q4,bzero,j0]
        ·linarith only[t4,hk,o8,o4,t3,o0,o2,o6,bone,t1,q3,q8,wax1,j6,wax0,y9,av,hg,q4,bzero,q2]
       ·rcases eqn3 with ⟨q2,q3⟩|⟨q2,q3,q8,j1⟩|⟨q2,q3,q8,j1⟩|⟨q2,q3,q8⟩
        ·linarith only[t4,hk,o8,o4,t3,o0,o2,o6,bone,t1,j0,q3,wax1,q1,wax0,y9,av,hg,q4,bzero,j5]
        ·linarith only[t4,hk,o8,o4,t3,o0,o2,o6,bone,t1,j0,j1,wax1,q1,wax0,y9,av,hg,q4,bzero,j5]
        ·linarith only[t4,hk,o8,o4,t3,o0,o2,o6,bone,t1,j0,j1,wax1,q1,wax0,y9,av,hg,q4,bzero,j5]
        ·linarith only[t4,hk,o8,o4,t3,o0,o2,o6,bone,t1,j0,q8,wax1,q1,wax0,y9,av,hg,q4,bzero,j5]
      ·rcases eqn2 with ⟨q1,j0⟩|⟨q1,j0,j5,j6⟩|⟨q1,j0,j5,j6⟩|⟨q1,j0,j5⟩
       ·rcases eqn3 with ⟨q2,q3⟩|⟨q2,q3,q8,j1⟩|⟨q2,q3,q8,j1⟩|⟨q2,q3,q8⟩
        ·linarith only[hk,o2,q6,o4,t3,uv,ie,lmu2,bone,t1,wax0,hX,wax1,j0,y9,q4,t4,hg,o0,bzero,q3]
        ·linarith only[hk,o2,o4,t3,uv,ie,wax0,bone,t1,j1,q8,wax1,j0,y9,q4,t4,hg,o0,bzero,q3]
        ·linarith only[hk,o2,q8,o4,t3,uv,ie,wax0,bone,t1,j1,wax1,j0,y9,q4,t4,hg,o0,bzero,q3]
        ·linarith only[hk,o2,o4,t3,uv,ie,wax0,bone,t1,q3,q8,wax1,j0,y9,q4,t4,hg,o0,bzero,q2]
       ·rcases eqn3 with ⟨q2,q3⟩|⟨q2,q3,q8,j1⟩|⟨q2,q3,q8,j1⟩|⟨q2,q3,q8⟩
        ·linarith only[hk,o2,o4,t3,uv,ie,wax0,bone,t1,q3,j5,wax1,j6,y9,q4,t4,hg,o0,bzero,j0]
        ·linarith only[hk,o2,o4,t3,uv,ie,wax0,bone,t1,j1,j5,wax1,j6,y9,q4,t4,hg,o0,bzero,j0]
        ·linarith only[hk,o2,q8,o4,t3,uv,ie,wax0,bone,t1,j1,wax1,j6,y9,q4,t4,hg,o0,bzero,j0]
        ·linarith only[hk,o2,o4,t3,uv,ie,wax0,bone,t1,q3,q8,wax1,j6,y9,q4,t4,hg,o0,bzero,q2]
       ·rcases eqn3 with ⟨q2,q3⟩|⟨q2,q3,q8,j1⟩|⟨q2,q3,q8,j1⟩|⟨q2,q3,q8⟩
        ·linarith only[hk,o2,j5,o4,t3,uv,ie,wax0,bone,t1,q3,wax1,j6,y9,q4,t4,hg,o0,bzero,j0]
        ·linarith only[hk,o2,j5,o4,t3,uv,ie,wax0,bone,t1,j1,wax1,j6,y9,q4,t4,hg,o0,bzero,j0]
        ·linarith only[hk,o2,j5,o4,t3,uv,ie,wax0,bone,t1,j1,wax1,j6,y9,q4,t4,hg,o0,bzero,j0]
        ·linarith only[hk,o2,o4,t3,uv,ie,wax0,bone,t1,q3,q8,wax1,j6,y9,q4,t4,hg,o0,bzero,q2]
       ·rcases eqn3 with ⟨q2,q3⟩|⟨q2,q3,q8,j1⟩|⟨q2,q3,q8,j1⟩|⟨q2,q3,q8⟩
        ·linarith only[hk,o2,o4,t3,uv,ie,wax0,bone,t1,j0,q3,wax1,q1,y9,q4,t4,hg,o0,bzero,j5]
        ·linarith only[hk,o2,o4,t3,uv,ie,wax0,bone,t1,j0,j1,wax1,q1,y9,q4,t4,hg,o0,bzero,j5]
        ·linarith only[hk,o2,o4,t3,uv,ie,wax0,bone,t1,j0,j1,wax1,q1,y9,q4,t4,hg,o0,bzero,j5]
        ·linarith only[hk,o2,o4,t3,uv,ie,wax0,bone,t1,j0,q8,wax1,q1,y9,q4,t4,hg,o0,bzero,j5]
    ·rcases nearDiv53 nuq3 with q6|⟨q6,q7⟩
     ·rcases nu2 with q4|q4
      ·rcases nu with q1|q1
       ·rcases eqn2 with ⟨q2,q3⟩|⟨q2,q3,q8,j1⟩|⟨q2,q3,q8,j1⟩|⟨q2,q3,q8⟩
        ·rcases eqn3 with ⟨q0,q5⟩|⟨q0,q5,q9,j4⟩|⟨q0,q5,q9,j4⟩|⟨q0,q5,q9⟩
         ·linarith only[hk,o2,j2,o4,t3,uv,ie,lmu3,bone,t1,q0,hX,wax1,q3,o0,t4,hg,y9,bzero,q5]
         ·linarith only[t4,hk,o8,o4,t3,o0,o2,o6,bone,t1,j4,q9,wax1,q3,wax0,q1,av,hg,y9,bzero,q5]
         ·linarith only[t4,hk,o8,q9,o4,t3,o0,o2,o6,bone,t1,j4,wax1,q3,wax0,q1,av,hg,y9,bzero,q5]
         ·linarith only[t4,hk,o8,o4,t3,o0,o2,o6,bone,t1,q5,q9,wax1,q3,wax0,q1,av,hg,y9,bzero,q0]
        ·rcases eqn3 with ⟨q0,q5⟩|⟨q0,q5,q9,j4⟩|⟨q0,q5,q9,j4⟩|⟨q0,q5,q9⟩
         ·linarith only[hk,o2,j2,o4,t3,uv,ie,q0,bone,t1,q5,q8,wax1,j1,o0,t4,hg,y9,bzero,q3]
         ·linarith only[t4,hk,o8,o4,t3,o0,o2,o6,bone,t1,j4,q8,wax1,j1,wax0,q1,av,hg,y9,bzero,q3]
         ·linarith only[t4,hk,o8,q9,o4,t3,o0,o2,o6,bone,t1,j4,wax1,j1,wax0,q1,av,hg,y9,bzero,q3]
         ·linarith only[t4,hk,o8,o4,t3,o0,o2,o6,bone,t1,q5,q9,wax1,j1,wax0,q1,av,hg,y9,bzero,q0]
        ·rcases eqn3 with ⟨q0,q5⟩|⟨q0,q5,q9,j4⟩|⟨q0,q5,q9,j4⟩|⟨q0,q5,q9⟩
         ·linarith only[hk,o2,j2,q8,o4,t3,uv,ie,q0,bone,t1,q5,wax1,j1,o0,t4,hg,y9,bzero,q3]
         ·linarith only[t4,hk,o8,q8,o4,t3,o0,o2,o6,bone,t1,j4,wax1,j1,wax0,q1,av,hg,y9,bzero,q3]
         ·linarith only[t4,hk,o8,q8,o4,t3,o0,o2,o6,bone,t1,j4,wax1,j1,wax0,q1,av,hg,y9,bzero,q3]
         ·linarith only[t4,hk,o8,o4,t3,o0,o2,o6,bone,t1,q5,q9,wax1,j1,wax0,q1,av,hg,y9,bzero,q0]
        ·rcases eqn3 with ⟨q0,q5⟩|⟨q0,q5,q9,j4⟩|⟨q0,q5,q9,j4⟩|⟨q0,q5,q9⟩
         ·linarith only[hk,o2,j2,o4,t3,uv,ie,q0,bone,t1,q3,q5,wax1,q2,o0,t4,hg,y9,bzero,q8]
         ·linarith only[t4,hk,o8,o4,t3,o0,o2,o6,bone,t1,q3,j4,wax1,q2,wax0,q1,av,hg,y9,bzero,q8]
         ·linarith only[t4,hk,o8,o4,t3,o0,o2,o6,bone,t1,q3,j4,wax1,q2,wax0,q1,av,hg,y9,bzero,q8]
         ·linarith only[t4,hk,o8,o4,t3,o0,o2,o6,bone,t1,q3,q9,wax1,q2,wax0,q1,av,hg,y9,bzero,q8]
       ·rcases eqn2 with ⟨q2,q3⟩|⟨q2,q3,q8,j1⟩|⟨q2,q3,q8,j1⟩|⟨q2,q3,q8⟩
        ·rcases eqn3 with ⟨q0,q5⟩|⟨q0,q5,q9,j4⟩|⟨q0,q5,q9,j4⟩|⟨q0,q5,q9⟩
         ·linarith only[hk,o2,j2,o4,t3,uv,ie,lmu3,bone,t1,wax0,hX,wax1,q3,y9,o0,t4,hg,q1,bzero,q5]
         ·linarith only[hk,o2,o4,t3,uv,ie,wax0,bone,t1,j4,q9,wax1,q3,y9,o0,t4,hg,q1,bzero,q5]
         ·linarith only[hk,o2,q9,o4,t3,uv,ie,wax0,bone,t1,j4,wax1,q3,y9,o0,t4,hg,q1,bzero,q5]
         ·linarith only[hk,o2,o4,t3,uv,ie,wax0,bone,t1,q5,q9,wax1,q3,y9,o0,t4,hg,q1,bzero,q0]
        ·rcases eqn3 with ⟨q0,q5⟩|⟨q0,q5,q9,j4⟩|⟨q0,q5,q9,j4⟩|⟨q0,q5,q9⟩
         ·linarith only[hk,o2,o4,t3,uv,ie,wax0,bone,t1,q5,q8,wax1,j1,y9,o0,t4,hg,q1,bzero,q3]
         ·linarith only[hk,o2,o4,t3,uv,ie,wax0,bone,t1,j4,q8,wax1,j1,y9,o0,t4,hg,q1,bzero,q3]
         ·linarith only[hk,o2,q9,o4,t3,uv,ie,wax0,bone,t1,j4,wax1,j1,y9,o0,t4,hg,q1,bzero,q3]
         ·linarith only[hk,o2,o4,t3,uv,ie,wax0,bone,t1,q5,q9,wax1,j1,y9,o0,t4,hg,q1,bzero,q0]
        ·rcases eqn3 with ⟨q0,q5⟩|⟨q0,q5,q9,j4⟩|⟨q0,q5,q9,j4⟩|⟨q0,q5,q9⟩
         ·linarith only[hk,o2,q8,o4,t3,uv,ie,wax0,bone,t1,q5,wax1,j1,y9,o0,t4,hg,q1,bzero,q3]
         ·linarith only[hk,o2,q8,o4,t3,uv,ie,wax0,bone,t1,j4,wax1,j1,y9,o0,t4,hg,q1,bzero,q3]
         ·linarith only[hk,o2,q8,o4,t3,uv,ie,wax0,bone,t1,j4,wax1,j1,y9,o0,t4,hg,q1,bzero,q3]
         ·linarith only[hk,o2,o4,t3,uv,ie,wax0,bone,t1,q5,q9,wax1,j1,y9,o0,t4,hg,q1,bzero,q0]
        ·rcases eqn3 with ⟨q0,q5⟩|⟨q0,q5,q9,j4⟩|⟨q0,q5,q9,j4⟩|⟨q0,q5,q9⟩
         ·linarith only[hk,o2,o4,t3,uv,ie,wax0,bone,t1,q3,q5,wax1,q2,y9,o0,t4,hg,q1,bzero,q8]
         ·linarith only[hk,o2,o4,t3,uv,ie,wax0,bone,t1,q3,j4,wax1,q2,y9,o0,t4,hg,q1,bzero,q8]
         ·linarith only[hk,o2,o4,t3,uv,ie,wax0,bone,t1,q3,j4,wax1,q2,y9,o0,t4,hg,q1,bzero,q8]
         ·linarith only[hk,o2,o4,t3,uv,ie,wax0,bone,t1,q3,q9,wax1,q2,y9,o0,t4,hg,q1,bzero,q8]
      ·rcases nu with q1|q1
       ·rcases eqn2 with ⟨q2,q3⟩|⟨q2,q3,q8,j1⟩|⟨q2,q3,q8,j1⟩|⟨q2,q3,q8⟩
        ·rcases eqn3 with ⟨q0,q5⟩|⟨q0,q5,q9,j4⟩|⟨q0,q5,q9,j4⟩|⟨q0,q5,q9⟩
         ·linarith only[hk,o2,j2,o4,t3,uv,ie,lmu3,bone,t1,q2,hX,wax1,q3,o0,y9,t4,hg,q4,bzero,q5]
         ·linarith only[hk,o2,o4,t3,uv,ie,q2,bone,t1,j4,q9,wax1,q3,o0,y9,t4,hg,q4,bzero,q5]
         ·linarith only[hk,o2,q9,o4,t3,uv,ie,q2,bone,t1,j4,wax1,q3,o0,y9,t4,hg,q4,bzero,q5]
         ·linarith only[hk,o2,o4,t3,uv,ie,q2,bone,t1,q5,q9,wax1,q3,o0,y9,t4,hg,q4,bzero,q0]
        ·rcases eqn3 with ⟨q0,q5⟩|⟨q0,q5,q9,j4⟩|⟨q0,q5,q9,j4⟩|⟨q0,q5,q9⟩
         ·linarith only[hk,o2,j2,o4,t3,uv,ie,q0,bone,t1,q5,q8,wax1,j1,o0,y9,t4,hg,bzero,q3]
         ·linarith only[t4,hk,o8,q1,o4,t3,o0,o2,o6,bone,t1,j4,q8,wax1,j1,wax0,y9,av,hg,bzero,q3]
         ·linarith only[t4,hk,o8,q9,o4,t3,o0,o2,o6,bone,t1,j4,q1,wax1,j1,wax0,y9,av,hg,bzero,q3]
         ·linarith only[t4,hk,o8,q1,o4,t3,o0,o2,o6,bone,t1,q5,q9,wax1,j1,wax0,y9,av,hg,bzero,q0]
        ·rcases eqn3 with ⟨q0,q5⟩|⟨q0,q5,q9,j4⟩|⟨q0,q5,q9,j4⟩|⟨q0,q5,q9⟩
         ·linarith only[hk,o2,j2,q8,o4,t3,uv,ie,q0,bone,t1,q5,wax1,j1,o0,y9,t4,hg,bzero,q3]
         ·linarith only[t4,hk,o8,q8,o4,t3,o0,o2,o6,bone,t1,j4,q1,wax1,j1,wax0,y9,av,hg,bzero,q3]
         ·linarith only[t4,hk,o8,q8,o4,t3,o0,o2,o6,bone,t1,j4,q1,wax1,j1,wax0,y9,av,hg,bzero,q3]
         ·linarith only[t4,hk,o8,q1,o4,t3,o0,o2,o6,bone,t1,q5,q9,wax1,j1,wax0,y9,av,hg,bzero,q0]
        ·rcases eqn3 with ⟨q0,q5⟩|⟨q0,q5,q9,j4⟩|⟨q0,q5,q9,j4⟩|⟨q0,q5,q9⟩
         ·linarith only[hk,o2,j2,o4,t3,uv,ie,q0,bone,t1,q3,q5,wax1,q2,o0,y9,t4,hg,bzero,q8]
         ·linarith only[t4,hk,o8,q1,o4,t3,o0,o2,o6,bone,t1,q3,j4,wax1,q2,wax0,y9,av,hg,bzero,q8]
         ·linarith only[t4,hk,o8,q1,o4,t3,o0,o2,o6,bone,t1,q3,j4,wax1,q2,wax0,y9,av,hg,bzero,q8]
         ·linarith only[t4,hk,o8,q1,o4,t3,o0,o2,o6,bone,t1,q3,q9,wax1,q2,wax0,y9,av,hg,bzero,q8]
       ·rcases eqn2 with ⟨q2,q3⟩|⟨q2,q3,q8,j1⟩|⟨q2,q3,q8,j1⟩|⟨q2,q3,q8⟩
        ·rcases eqn3 with ⟨q0,q5⟩|⟨q0,q5,q9,j4⟩|⟨q0,q5,q9,j4⟩|⟨q0,q5,q9⟩
         ·linarith only[hk,o2,j2,o4,t3,o0,ie,y9,uv,bone,t1,wax0,hX,wax1,q3,lmu3,q1,t4,hg,bzero,q5]
         ·linarith only[hk,o2,o4,t3,o0,ie,y9,uv,bone,t1,j4,q9,wax1,q3,wax0,q1,t4,hg,bzero,q5]
         ·linarith only[hk,o2,q9,o4,t3,o0,ie,y9,uv,bone,t1,j4,wax1,q3,wax0,q1,t4,hg,bzero,q5]
         ·linarith only[hk,o2,o4,t3,o0,ie,y9,uv,bone,t1,q5,q9,wax1,q3,wax0,q1,t4,hg,bzero,q0]
        ·rcases eqn3 with ⟨q0,q5⟩|⟨q0,q5,q9,j4⟩|⟨q0,q5,q9,j4⟩|⟨q0,q5,q9⟩
         ·linarith only[hk,o2,o4,t3,o0,ie,y9,uv,bone,t1,q5,q8,wax1,j1,wax0,q1,t4,hg,bzero,q3]
         ·linarith only[hk,o2,o4,t3,o0,ie,y9,uv,bone,t1,j4,q8,wax1,j1,wax0,q1,t4,hg,bzero,q3]
         ·linarith only[hk,o2,q9,o4,t3,o0,ie,y9,uv,bone,t1,j4,wax1,j1,wax0,q1,t4,hg,bzero,q3]
         ·linarith only[hk,o2,o4,t3,o0,ie,y9,uv,bone,t1,q5,q9,wax1,j1,wax0,q1,t4,hg,bzero,q0]
        ·rcases eqn3 with ⟨q0,q5⟩|⟨q0,q5,q9,j4⟩|⟨q0,q5,q9,j4⟩|⟨q0,q5,q9⟩
         ·linarith only[hk,o2,q8,o4,t3,o0,ie,y9,uv,bone,t1,q5,wax1,j1,wax0,q1,t4,hg,bzero,q3]
         ·linarith only[hk,o2,q8,o4,t3,o0,ie,y9,uv,bone,t1,j4,wax1,j1,wax0,q1,t4,hg,bzero,q3]
         ·linarith only[hk,o2,q8,o4,t3,o0,ie,y9,uv,bone,t1,j4,wax1,j1,wax0,q1,t4,hg,bzero,q3]
         ·linarith only[hk,o2,o4,t3,o0,ie,y9,uv,bone,t1,q5,q9,wax1,j1,wax0,q1,t4,hg,bzero,q0]
        ·rcases eqn3 with ⟨q0,q5⟩|⟨q0,q5,q9,j4⟩|⟨q0,q5,q9,j4⟩|⟨q0,q5,q9⟩
         ·linarith only[hk,o2,o4,t3,o0,ie,y9,uv,bone,t1,q3,q5,wax1,q2,wax0,q1,t4,hg,bzero,q8]
         ·linarith only[hk,o2,o4,t3,o0,ie,y9,uv,bone,t1,q3,j4,wax1,q2,wax0,q1,t4,hg,bzero,q8]
         ·linarith only[hk,o2,o4,t3,o0,ie,y9,uv,bone,t1,q3,j4,wax1,q2,wax0,q1,t4,hg,bzero,q8]
         ·linarith only[hk,o2,o4,t3,o0,ie,y9,uv,bone,t1,q3,q9,wax1,q2,wax0,q1,t4,hg,bzero,q8]
     ·rcases nu2 with q4|q4
      ·rcases nu with q1|q1
       ·rcases eqn2 with ⟨q2,q3⟩|⟨q2,q3,q8,j1⟩|⟨q2,q3,q8,j1⟩|⟨q2,q3,q8⟩
        ·rcases eqn3 with ⟨q0,q5⟩|⟨q0,q5,q9,j4⟩|⟨q0,q5,q9,j4⟩|⟨q0,q5,q9⟩
         ·linarith only[q0,q7,hg]
         ·linarith only[q7,q0,hg]
         ·linarith only[q7,q0,hg]
         ·linarith only[o0,t4,o8,o4,t3,o6,o2,y9,av,bone,t1,q5,q9,wax1,q3,wax0,q1,hg,hk,bzero,q0]
        ·rcases eqn3 with ⟨q0,q5⟩|⟨q0,q5,q9,j4⟩|⟨q0,q5,q9,j4⟩|⟨q0,q5,q9⟩
         ·linarith only[q7,hg,q0]
         ·linarith only[q7,q0,hg]
         ·linarith only[q7,q0,hg]
         ·linarith only[o0,t4,o8,o4,t3,o6,o2,y9,av,bone,t1,q5,q9,wax1,j1,wax0,q1,hg,hk,bzero,q0]
        ·rcases eqn3 with ⟨q0,q5⟩|⟨q0,q5,q9,j4⟩|⟨q0,q5,q9,j4⟩|⟨q0,q5,q9⟩
         ·linarith only[q7,hg,q0]
         ·linarith only[q7,q0,hg]
         ·linarith only[q7,q0,hg]
         ·linarith only[o0,t4,o8,o4,t3,o6,o2,y9,av,bone,t1,q5,q9,wax1,j1,wax0,q1,hg,hk,bzero,q0]
        ·rcases eqn3 with ⟨q0,q5⟩|⟨q0,q5,q9,j4⟩|⟨q0,q5,q9,j4⟩|⟨q0,q5,q9⟩
         ·linarith only[q7,q0,hg]
         ·linarith only[q7,q0,hg]
         ·linarith only[q7,q0,hg]
         ·linarith only[o0,t4,o8,o4,t3,o6,o2,y9,av,bone,t1,q3,q9,wax1,q2,wax0,q1,hg,hk,bzero,q8]
       ·rcases eqn2 with ⟨q2,q3⟩|⟨q2,q3,q8,j1⟩|⟨q2,q3,q8,j1⟩|⟨q2,q3,q8⟩
        ·rcases eqn3 with ⟨q0,q5⟩|⟨q0,q5,q9,j4⟩|⟨q0,q5,q9,j4⟩|⟨q0,q5,q9⟩
         ·linarith only[q0,q7,hg]
         ·linarith only[q7,q0,hg]
         ·linarith only[q7,q0,hg]
         ·linarith only[o2,q1,o4,t3,uv,ie,wax0,bone,t1,q5,q9,wax1,q3,y9,o0,t4,hg,hk,bzero,q0]
        ·rcases eqn3 with ⟨q0,q5⟩|⟨q0,q5,q9,j4⟩|⟨q0,q5,q9,j4⟩|⟨q0,q5,q9⟩
         ·linarith only[q7,hg,q0]
         ·linarith only[q7,q0,hg]
         ·linarith only[q7,q0,hg]
         ·linarith only[o2,q1,o4,t3,uv,ie,wax0,bone,t1,q5,q9,wax1,j1,y9,o0,t4,hg,hk,bzero,q0]
        ·rcases eqn3 with ⟨q0,q5⟩|⟨q0,q5,q9,j4⟩|⟨q0,q5,q9,j4⟩|⟨q0,q5,q9⟩
         ·linarith only[q7,hg,q0]
         ·linarith only[q7,q0,hg]
         ·linarith only[q7,q0,hg]
         ·linarith only[o2,q1,o4,t3,uv,ie,wax0,bone,t1,q5,q9,wax1,j1,y9,o0,t4,hg,hk,bzero,q0]
        ·rcases eqn3 with ⟨q0,q5⟩|⟨q0,q5,q9,j4⟩|⟨q0,q5,q9,j4⟩|⟨q0,q5,q9⟩
         ·linarith only[q7,q0,hg]
         ·linarith only[q7,q0,hg]
         ·linarith only[q0,q7,hg]
         ·linarith only[o2,q1,o4,t3,uv,ie,wax0,bone,t1,q3,q9,wax1,q2,y9,o0,t4,hg,hk,bzero,q8]
      ·rcases nu with q1|q1
       ·rcases eqn2 with ⟨q2,q3⟩|⟨q2,q3,q8,j1⟩|⟨q2,q3,q8,j1⟩|⟨q2,q3,q8⟩
        ·rcases eqn3 with ⟨q0,q5⟩|⟨q0,q5,q9,j4⟩|⟨q0,q5,q9,j4⟩|⟨q0,q5,q9⟩
         ·linarith only[q0,q7,hg]
         ·linarith only[q7,q0,hg]
         ·linarith only[q7,q0,hg]
         ·linarith only[o2,q4,o4,t3,uv,ie,q2,bone,t1,q5,q9,wax1,q3,o0,y9,t4,hg,hk,bzero,q0]
        ·rcases eqn3 with ⟨q0,q5⟩|⟨q0,q5,q9,j4⟩|⟨q0,q5,q9,j4⟩|⟨q0,q5,q9⟩
         ·linarith only[q7,hg,q0]
         ·linarith only[q7,q0,hg]
         ·linarith only[q7,q0,hg]
         ·linarith only[t4,o8,q1,o4,t3,o0,o2,o6,bone,t1,q5,q9,wax1,j1,wax0,y9,av,hg,hk,bzero,q0]
        ·rcases eqn3 with ⟨q0,q5⟩|⟨q0,q5,q9,j4⟩|⟨q0,q5,q9,j4⟩|⟨q0,q5,q9⟩
         ·linarith only[q7,hg,q0]
         ·linarith only[q7,q0,hg]
         ·linarith only[q7,q0,hg]
         ·linarith only[t4,o8,q1,o4,t3,o0,o2,o6,bone,t1,q5,q9,wax1,j1,wax0,y9,av,hg,hk,bzero,q0]
        ·rcases eqn3 with ⟨q0,q5⟩|⟨q0,q5,q9,j4⟩|⟨q0,q5,q9,j4⟩|⟨q0,q5,q9⟩
         ·linarith only[q7,q0,hg]
         ·linarith only[q7,q0,hg]
         ·linarith only[q0,q7,hg]
         ·linarith only[t4,o8,q1,o4,t3,o0,o2,o6,bone,t1,q3,q9,wax1,q2,wax0,y9,av,hg,hk,bzero,q8]
       ·rcases eqn2 with ⟨q2,q3⟩|⟨q2,q3,q8,j1⟩|⟨q2,q3,q8,j1⟩|⟨q2,q3,q8⟩
        ·rcases eqn3 with ⟨q0,q5⟩|⟨q0,q5,q9,j4⟩|⟨q0,q5,q9,j4⟩|⟨q0,q5,q9⟩
         ·linarith only[q0,q7,hg]
         ·linarith only[q7,q0,hg]
         ·linarith only[q7,q0,hg]
         ·linarith only[o2,hk,o4,t3,o0,ie,y9,uv,bone,t1,q5,q9,wax1,q3,wax0,q1,t4,hg,bzero,q0]
        ·rcases eqn3 with ⟨q0,q5⟩|⟨q0,q5,q9,j4⟩|⟨q0,q5,q9,j4⟩|⟨q0,q5,q9⟩
         ·linarith only[q7,hg,q0]
         ·linarith only[q7,q0,hg]
         ·linarith only[q7,q0,hg]
         ·linarith only[o2,hk,o4,t3,o0,ie,y9,uv,bone,t1,q5,q9,wax1,j1,wax0,q1,t4,hg,bzero,q0]
        ·rcases eqn3 with ⟨q0,q5⟩|⟨q0,q5,q9,j4⟩|⟨q0,q5,q9,j4⟩|⟨q0,q5,q9⟩
         ·linarith only[q7,hg,q0]
         ·linarith only[q7,q0,hg]
         ·linarith only[q7,q0,hg]
         ·linarith only[o2,hk,o4,t3,o0,ie,y9,uv,bone,t1,q5,q9,wax1,j1,wax0,q1,t4,hg,bzero,q0]
        ·rcases eqn3 with ⟨q0,q5⟩|⟨q0,q5,q9,j4⟩|⟨q0,q5,q9,j4⟩|⟨q0,q5,q9⟩
         ·linarith only[q7,q0,hg]
         ·linarith only[q7,q0,hg]
         ·linarith only[q7,q0,hg]
         ·linarith only[o2,hk,o4,t3,o0,ie,y9,uv,bone,t1,q3,q9,wax1,q2,wax0,q1,t4,hg,bzero,q8]
   ·rcases nu3 with j2|j2
    ·rcases nu2 with q6|q6
     ·rcases nu with q4|q4
      ·rcases eqn2 with ⟨q1,j0⟩|⟨q1,j0,j5,j6⟩|⟨q1,j0,j5,j6⟩|⟨q1,j0,j5⟩
       ·rcases eqn3 with ⟨q2,q3⟩|⟨q2,q3,q8,j1⟩|⟨q2,q3,q8,j1⟩|⟨q2,q3,q8⟩
        ·linarith only[hk,o0,t4,o8,o4,t3,o6,o2,y9,av,bone,t1,wax3,wax2,q3,j0,q1,hg,q6,bzero,wax1]
        ·linarith only[hk,o0,t4,o8,o4,t3,o6,o2,y9,av,bone,t1,wax3,wax2,j1,j0,q1,hg,q6,bzero,wax1]
        ·linarith only[hk,o0,t4,o8,q8,o4,t3,o6,o2,y9,av,bone,t1,wax3,j1,j0,q1,hg,q6,bzero,wax1]
        ·linarith only[hk,o0,t4,o8,o4,t3,o6,o2,y9,av,bone,t1,q3,wax3,q8,j0,q1,hg,q6,bzero,q2]
       ·rcases eqn3 with ⟨q2,q3⟩|⟨q2,q3,q8,j1⟩|⟨q2,q3,q8,j1⟩|⟨q2,q3,q8⟩
        ·linarith only[hk,o0,t4,o8,j2,o4,t3,o6,o2,y9,av,bone,t1,wax3,wax2,q3,j6,q2,hg,bzero,wax1]
        ·linarith only[hk,o0,t4,o8,j2,o4,t3,o6,o2,y9,av,bone,t1,wax3,wax0,j1,j6,xmu3,q4,hg,bzero,wax1]
        ·linarith only[hk,o0,t4,o8,q8,o4,t3,o6,o2,y9,av,bone,t1,wax3,j1,j6,wax0,q4,hg,bzero,wax1]
        ·linarith only[hk,o0,t4,o8,o4,t3,o6,o2,y9,av,bone,t1,q3,wax3,q8,j6,wax0,q4,hg,bzero,q2]
       ·rcases eqn3 with ⟨q2,q3⟩|⟨q2,q3,q8,j1⟩|⟨q2,q3,q8,j1⟩|⟨q2,q3,q8⟩
        ·linarith only[hk,o0,t4,o8,j5,o4,t3,o6,o2,y9,av,bone,t1,wax3,j2,q3,j6,q2,hg,bzero,wax1]
        ·linarith only[hk,o0,t4,o8,j5,o4,t3,o6,o2,y9,av,bone,t1,wax3,j1,j6,wax0,q4,hg,bzero,wax1]
        ·linarith only[hk,o0,t4,o8,j5,o4,t3,o6,o2,y9,av,bone,t1,wax3,j1,j6,wax0,q4,hg,bzero,wax1]
        ·linarith only[hk,o0,t4,o8,o4,t3,o6,o2,y9,av,bone,t1,q3,wax3,q8,j6,wax0,q4,hg,bzero,q2]
       ·rcases eqn3 with ⟨q2,q3⟩|⟨q2,q3,q8,j1⟩|⟨q2,q3,q8,j1⟩|⟨q2,q3,q8⟩
        ·linarith only[hk,o0,t4,o8,j2,o4,t3,o6,o2,y9,av,bone,t1,j0,wax3,q3,q1,q2,hg,bzero,j5]
        ·linarith only[hk,o0,t4,o8,o4,t3,o6,o2,y9,av,bone,t1,j0,wax3,j1,q1,wax0,q4,hg,bzero,j5]
        ·linarith only[hk,o0,t4,o8,o4,t3,o6,o2,y9,av,bone,t1,j0,wax3,j1,q1,wax0,q4,hg,bzero,j5]
        ·linarith only[hk,o0,t4,o8,o4,t3,o6,o2,y9,av,bone,t1,j0,wax3,q8,q1,wax0,q4,hg,bzero,j5]
      ·rcases eqn2 with ⟨q1,j0⟩|⟨q1,j0,j5,j6⟩|⟨q1,j0,j5,j6⟩|⟨q1,j0,j5⟩
       ·rcases eqn3 with ⟨q2,q3⟩|⟨q2,q3,q8,j1⟩|⟨q2,q3,q8,j1⟩|⟨q2,q3,q8⟩
        ·linarith only[t4,hk,o8,o4,t3,o0,o2,o6,bone,t1,wax3,wax2,q3,j0,y9,q1,av,hg,q6,bzero,wax1]
        ·linarith only[t4,hk,o8,o4,t3,o0,o2,o6,bone,t1,wax3,wax2,j1,j0,y9,q1,av,hg,q6,bzero,wax1]
        ·linarith only[t4,hk,o8,q8,o4,t3,o0,o2,o6,bone,t1,wax3,j1,j0,y9,q1,av,hg,q6,bzero,wax1]
        ·linarith only[t4,hk,o8,o4,t3,o0,o2,o6,bone,t1,q3,wax3,q8,j0,y9,q1,av,hg,q6,bzero,q2]
       ·rcases eqn3 with ⟨q2,q3⟩|⟨q2,q3,q8,j1⟩|⟨q2,q3,q8,j1⟩|⟨q2,q3,q8⟩
        ·linarith only[t4,hk,o8,j2,o4,t3,o0,o2,o6,bone,t1,wax3,wax2,q3,j6,y9,q2,av,hg,bzero,wax1]
        ·linarith only[t4,hk,o0,q4,o4,t3,uv,ie,o2,bone,t1,wax3,wax0,j1,j6,y9,xmu,hg,bzero,wax1]
        ·linarith only[t4,hk,o0,q4,q8,o4,t3,uv,ie,o2,bone,t1,wax3,j1,j6,y9,wax0,hg,bzero,wax1]
        ·linarith only[t4,hk,o0,q4,o4,t3,uv,ie,o2,bone,t1,q3,wax3,q8,j6,y9,wax0,hg,bzero,q2]
       ·rcases eqn3 with ⟨q2,q3⟩|⟨q2,q3,q8,j1⟩|⟨q2,q3,q8,j1⟩|⟨q2,q3,q8⟩
        ·linarith only[t4,hk,o8,j5,o4,t3,o0,o2,o6,bone,t1,wax3,j2,q3,j6,y9,q2,av,hg,bzero,wax1]
        ·linarith only[t4,hk,o0,q4,j5,o4,t3,uv,ie,o2,bone,t1,wax3,j1,j6,y9,wax0,hg,bzero,wax1]
        ·linarith only[t4,hk,o0,q4,j5,o4,t3,uv,ie,o2,bone,t1,wax3,j1,j6,y9,wax0,hg,bzero,wax1]
        ·linarith only[t4,hk,o0,q4,o4,t3,uv,ie,o2,bone,t1,q3,wax3,q8,j6,y9,wax0,hg,bzero,q2]
       ·rcases eqn3 with ⟨q2,q3⟩|⟨q2,q3,q8,j1⟩|⟨q2,q3,q8,j1⟩|⟨q2,q3,q8⟩
        ·linarith only[t4,hk,o8,j2,o4,t3,o0,o2,o6,bone,t1,j0,wax3,q3,q1,y9,q2,av,hg,bzero,j5]
        ·linarith only[t4,hk,o0,q4,o4,t3,uv,ie,o2,bone,t1,j0,wax3,j1,q1,y9,wax0,hg,bzero,j5]
        ·linarith only[t4,hk,o0,q4,o4,t3,uv,ie,o2,bone,t1,j0,wax3,j1,q1,y9,wax0,hg,bzero,j5]
        ·linarith only[t4,hk,o0,q4,o4,t3,uv,ie,o2,bone,t1,j0,wax3,q8,q1,y9,wax0,hg,bzero,j5]
     ·rcases nu with q4|q4
      ·rcases eqn2 with ⟨q1,j0⟩|⟨q1,j0,j5,j6⟩|⟨q1,j0,j5,j6⟩|⟨q1,j0,j5⟩
       ·rcases eqn3 with ⟨q2,q3⟩|⟨q2,q3,q8,j1⟩|⟨q2,q3,q8,j1⟩|⟨q2,q3,q8⟩
        ·linarith only[hk,o2,q6,o4,t3,uv,ie,q1,bone,t1,wax3,wax2,q3,j0,y9,t4,hg,o0,bzero,wax1]
        ·linarith only[hk,o2,q6,o4,t3,uv,ie,q1,bone,t1,wax3,wax2,j1,j0,y9,t4,hg,o0,bzero,wax1]
        ·linarith only[hk,o2,q6,q8,o4,t3,uv,ie,q1,bone,t1,wax3,j1,j0,y9,t4,hg,o0,bzero,wax1]
        ·linarith only[hk,o2,q6,o4,t3,uv,ie,q1,bone,t1,q3,wax3,q8,j0,y9,t4,hg,o0,bzero,q2]
       ·rcases eqn3 with ⟨q2,q3⟩|⟨q2,q3,q8,j1⟩|⟨q2,q3,q8,j1⟩|⟨q2,q3,q8⟩
        ·linarith only[t4,hk,o8,j2,o4,t3,o0,o2,o6,bone,t1,wax3,wax2,q3,j6,q2,y9,av,hg,bzero,wax1]
        ·linarith only[t4,hk,o0,q6,o4,t3,uv,ie,o2,bone,t1,wax3,q1,j1,j6,xmu2,y9,hg,bzero,wax1]
        ·linarith only[t4,hk,o0,q6,q8,o4,t3,uv,ie,o2,bone,t1,wax3,j1,j6,q1,y9,hg,bzero,wax1]
        ·linarith only[t4,hk,o0,q6,o4,t3,uv,ie,o2,bone,t1,q3,wax3,q8,j6,q1,y9,hg,bzero,q2]
       ·rcases eqn3 with ⟨q2,q3⟩|⟨q2,q3,q8,j1⟩|⟨q2,q3,q8,j1⟩|⟨q2,q3,q8⟩
        ·linarith only[t4,hk,o8,j5,o4,t3,o0,o2,o6,bone,t1,wax3,j2,q3,j6,q2,y9,av,hg,bzero,wax1]
        ·linarith only[t4,hk,o8,j5,o4,t3,o0,o2,o6,bone,t1,wax3,j1,j6,wax0,y9,av,hg,q4,bzero,wax1]
        ·linarith only[t4,hk,o8,j5,o4,t3,o0,o2,o6,bone,t1,wax3,j1,j6,wax0,y9,av,hg,q4,bzero,wax1]
        ·linarith only[t4,hk,o8,o4,t3,o0,o2,o6,bone,t1,q3,wax3,q8,j6,wax0,y9,av,hg,q4,bzero,q2]
       ·rcases eqn3 with ⟨q2,q3⟩|⟨q2,q3,q8,j1⟩|⟨q2,q3,q8,j1⟩|⟨q2,q3,q8⟩
        ·linarith only[t4,hk,o8,j2,o4,t3,o0,o2,o6,bone,t1,j0,wax3,q3,q1,q2,y9,av,hg,bzero,j5]
        ·linarith only[t4,hk,o8,o4,t3,o0,o2,o6,bone,t1,j0,wax3,j1,q1,wax0,y9,av,hg,q4,bzero,j5]
        ·linarith only[t4,hk,o8,o4,t3,o0,o2,o6,bone,t1,j0,wax3,j1,q1,wax0,y9,av,hg,q4,bzero,j5]
        ·linarith only[t4,hk,o8,o4,t3,o0,o2,o6,bone,t1,j0,wax3,q8,q1,wax0,y9,av,hg,q4,bzero,j5]
      ·rcases eqn2 with ⟨q1,j0⟩|⟨q1,j0,j5,j6⟩|⟨q1,j0,j5,j6⟩|⟨q1,j0,j5⟩
       ·rcases eqn3 with ⟨q2,q3⟩|⟨q2,q3,q8,j1⟩|⟨q2,q3,q8,j1⟩|⟨q2,q3,q8⟩
        ·linarith only[hk,o2,q6,o4,t3,uv,ie,q1,bone,t1,wax3,wax2,q3,j0,y9,t4,hg,o0,bzero,wax1]
        ·linarith only[hk,o2,q6,o4,t3,uv,ie,q1,bone,t1,wax3,wax2,j1,j0,y9,t4,hg,o0,bzero,wax1]
        ·linarith only[hk,o2,q6,q8,o4,t3,uv,ie,q1,bone,t1,wax3,j1,j0,y9,t4,hg,o0,bzero,wax1]
        ·linarith only[hk,o2,q6,o4,t3,uv,ie,q1,bone,t1,q3,wax3,q8,j0,y9,t4,hg,o0,bzero,q2]
       ·rcases eqn3 with ⟨q2,q3⟩|⟨q2,q3,q8,j1⟩|⟨q2,q3,q8,j1⟩|⟨q2,q3,q8⟩
        ·linarith only[t4,hk,o8,j2,o4,t3,o0,o2,o6,bone,t1,wax3,wax2,q3,j6,y9,av,hg,q2,bzero,wax1]
        ·linarith only[t4,hk,o0,q6,o4,t3,uv,ie,o2,bone,t1,wax3,wax0,j1,j6,y9,q4,hg,xmu2,bzero,wax1]
        ·linarith only[t4,hk,o0,q8,o4,t3,uv,ie,o2,bone,t1,wax3,j1,j6,y9,q4,hg,wax0,bzero,wax1]
        ·linarith only[t4,hk,o0,o4,t3,uv,ie,o2,bone,t1,q3,wax3,q8,j6,y9,q4,hg,wax0,bzero,q2]
       ·rcases eqn3 with ⟨q2,q3⟩|⟨q2,q3,q8,j1⟩|⟨q2,q3,q8,j1⟩|⟨q2,q3,q8⟩
        ·linarith only[t4,hk,o8,j5,o4,t3,o0,o2,o6,bone,t1,wax3,j2,q3,j6,y9,av,hg,q2,bzero,wax1]
        ·linarith only[t4,hk,o0,j5,o4,t3,uv,ie,o2,bone,t1,wax3,j1,j6,y9,q4,hg,wax0,bzero,wax1]
        ·linarith only[t4,hk,o0,j5,o4,t3,uv,ie,o2,bone,t1,wax3,j1,j6,y9,q4,hg,wax0,bzero,wax1]
        ·linarith only[t4,hk,o0,o4,t3,uv,ie,o2,bone,t1,q3,wax3,q8,j6,y9,q4,hg,wax0,bzero,q2]
       ·rcases eqn3 with ⟨q2,q3⟩|⟨q2,q3,q8,j1⟩|⟨q2,q3,q8,j1⟩|⟨q2,q3,q8⟩
        ·linarith only[t4,hk,o8,j2,o4,t3,o0,o2,o6,bone,t1,j0,wax3,q3,q1,y9,av,hg,q2,bzero,j5]
        ·linarith only[t4,hk,o0,o4,t3,uv,ie,o2,bone,t1,j0,wax3,j1,q1,y9,q4,hg,wax0,bzero,j5]
        ·linarith only[t4,hk,o0,o4,t3,uv,ie,o2,bone,t1,j0,wax3,j1,q1,y9,q4,hg,wax0,bzero,j5]
        ·linarith only[t4,hk,o0,o4,t3,uv,ie,o2,bone,t1,j0,wax3,q8,q1,y9,q4,hg,wax0,bzero,j5]
    ·rcases nearDiv53 nuq3 with q6|⟨q6,q7⟩
     ·rcases nu2 with q4|q4
      ·rcases nearDiv53 nuq2 with q1|⟨q1,j0⟩
       ·rcases nu with q2|q2
        ·rcases eqn2 with ⟨q0,q5⟩|⟨q0,q5,q9,j4⟩|⟨q0,q5,q9,j4⟩|⟨q0,q5,q9⟩
         ·rcases eqn3 with ⟨f0,f3⟩|⟨f0,f3,f4,f5⟩|⟨f0,f3,f4,f5⟩|⟨f0,f3,f4⟩
          ·linarith only[hk,o2,j2,o4,t3,uv,ie,f0,bone,t1,wax3,wax2,f3,q5,o0,t4,hg,y9,bzero,wax1]
          ·linarith only[t4,hk,o8,q4,o4,t3,o0,o2,o6,bone,t1,wax3,wax2,f5,q5,q0,av,hg,y9,bzero,wax1]
          ·linarith only[t4,hk,o8,f4,o4,t3,o0,o2,o6,bone,t1,wax3,q4,f5,q5,q0,av,hg,y9,bzero,wax1]
          ·linarith only[t4,hk,o8,q4,o4,t3,o0,o2,o6,bone,t1,f3,wax3,f4,q5,q0,av,hg,y9,bzero,f0]
         ·rcases eqn3 with ⟨f0,f3⟩|⟨f0,f3,f4,f5⟩|⟨f0,f3,f4,f5⟩|⟨f0,f3,f4⟩
          ·linarith only[hk,o2,j2,o4,t3,uv,ie,f0,bone,t1,wax3,wax2,f3,j4,o0,t4,hg,y9,bzero,wax1]
          ·linarith only[t4,hk,o0,j2,o4,t3,uv,ie,o2,bone,t1,wax3,f0,f5,j4,xmu3,hg,y9,bzero,wax1]
          ·linarith only[t4,hk,o8,f4,o4,t3,o0,o2,o6,bone,t1,wax3,f5,j4,wax0,q2,av,hg,y9,bzero,wax1]
          ·linarith only[t4,hk,o8,o4,t3,o0,o2,o6,bone,t1,f3,wax3,f4,j4,wax0,q2,av,hg,y9,bzero,f0]
         ·rcases eqn3 with ⟨f0,f3⟩|⟨f0,f3,f4,f5⟩|⟨f0,f3,f4,f5⟩|⟨f0,f3,f4⟩
          ·linarith only[hk,o2,j2,q9,o4,t3,uv,ie,f0,bone,t1,wax3,f3,j4,o0,t4,hg,y9,bzero,wax1]
          ·linarith only[t4,hk,o0,j2,q9,o4,t3,uv,ie,o2,bone,t1,wax3,f5,j4,f0,hg,y9,bzero,wax1]
          ·linarith only[t4,hk,o8,q9,o4,t3,o0,o2,o6,bone,t1,wax3,f5,j4,wax0,q2,av,hg,y9,bzero,wax1]
          ·linarith only[t4,hk,o8,o4,t3,o0,o2,o6,bone,t1,f3,wax3,f4,j4,wax0,q2,av,hg,y9,bzero,f0]
         ·rcases eqn3 with ⟨f0,f3⟩|⟨f0,f3,f4,f5⟩|⟨f0,f3,f4,f5⟩|⟨f0,f3,f4⟩
          ·linarith only[hk,o2,j2,o4,t3,uv,ie,f0,bone,t1,q5,wax3,f3,q0,o0,t4,hg,y9,bzero,q9]
          ·linarith only[t4,hk,o0,j2,o4,t3,uv,ie,o2,bone,t1,q5,wax3,f5,q0,f0,hg,y9,bzero,q9]
          ·linarith only[t4,hk,o8,o4,t3,o0,o2,o6,bone,t1,q5,wax3,f5,q0,wax0,q2,av,hg,y9,bzero,q9]
          ·linarith only[t4,hk,o8,o4,t3,o0,o2,o6,bone,t1,q5,wax3,f4,q0,wax0,q2,av,hg,y9,bzero,q9]
        ·rcases eqn2 with ⟨q0,q5⟩|⟨q0,q5,q9,j4⟩|⟨q0,q5,q9,j4⟩|⟨q0,q5,q9⟩
         ·rcases eqn3 with ⟨f0,f3⟩|⟨f0,f3,f4,f5⟩|⟨f0,f3,f4,f5⟩|⟨f0,f3,f4⟩
          ·linarith only[hk,o2,j2,o4,t3,uv,ie,f0,bone,t1,wax3,wax2,f3,q5,y9,o0,t4,hg,bzero,wax1]
          ·linarith only[t4,hk,o8,q4,o4,t3,o0,o2,o6,bone,t1,wax3,wax2,f5,q5,y9,q0,av,hg,bzero,wax1]
          ·linarith only[t4,hk,o8,f4,o4,t3,o0,o2,o6,bone,t1,wax3,q4,f5,q5,y9,q0,av,hg,bzero,wax1]
          ·linarith only[t4,hk,o8,q4,o4,t3,o0,o2,o6,bone,t1,f3,wax3,f4,q5,y9,q0,av,hg,bzero,f0]
         ·rcases eqn3 with ⟨f0,f3⟩|⟨f0,f3,f4,f5⟩|⟨f0,f3,f4,f5⟩|⟨f0,f3,f4⟩
          ·linarith only[hk,o2,j2,o4,t3,uv,ie,f0,bone,t1,wax3,wax2,f3,j4,y9,o0,t4,hg,bzero,wax1]
          ·linarith only[t4,hk,o0,j2,o4,t3,uv,ie,o2,bone,t1,wax3,wax0,f5,j4,y9,xmu3,hg,q2,bzero,wax1]
          ·linarith only[t4,hk,o0,f4,o4,t3,uv,ie,o2,bone,t1,wax3,f5,j4,y9,wax0,hg,q2,bzero,wax1]
          ·linarith only[t4,hk,o0,o4,t3,uv,ie,o2,bone,t1,f3,wax3,f4,j4,y9,wax0,hg,q2,bzero,f0]
         ·rcases eqn3 with ⟨f0,f3⟩|⟨f0,f3,f4,f5⟩|⟨f0,f3,f4,f5⟩|⟨f0,f3,f4⟩
          ·linarith only[hk,o2,j2,q9,o4,t3,uv,ie,f0,bone,t1,wax3,f3,j4,y9,o0,t4,hg,bzero,wax1]
          ·linarith only[t4,hk,o0,q9,o4,t3,uv,ie,o2,bone,t1,wax3,f5,j4,y9,wax0,hg,q2,bzero,wax1]
          ·linarith only[t4,hk,o0,q9,o4,t3,uv,ie,o2,bone,t1,wax3,f5,j4,y9,wax0,hg,q2,bzero,wax1]
          ·linarith only[t4,hk,o0,o4,t3,uv,ie,o2,bone,t1,f3,wax3,f4,j4,y9,wax0,hg,q2,bzero,f0]
         ·rcases eqn3 with ⟨f0,f3⟩|⟨f0,f3,f4,f5⟩|⟨f0,f3,f4,f5⟩|⟨f0,f3,f4⟩
          ·linarith only[hk,o2,j2,o4,t3,uv,ie,f0,bone,t1,q5,wax3,f3,q0,y9,o0,t4,hg,bzero,q9]
          ·linarith only[t4,hk,o0,o4,t3,uv,ie,o2,bone,t1,q5,wax3,f5,q0,y9,wax0,hg,q2,bzero,q9]
          ·linarith only[t4,hk,o0,o4,t3,uv,ie,o2,bone,t1,q5,wax3,f5,q0,y9,wax0,hg,q2,bzero,q9]
          ·linarith only[t4,hk,o0,o4,t3,uv,ie,o2,bone,t1,q5,wax3,f4,q0,y9,wax0,hg,q2,bzero,q9]
       ·rcases nu with q2|q2
        ·rcases eqn2 with ⟨q0,q5⟩|⟨q0,q5,q9,j4⟩|⟨q0,q5,q9,j4⟩|⟨q0,q5,q9⟩
         ·linarith only[j0,hg,q0]
         ·linarith only[j0,q0,hg]
         ·linarith only[j0,q0,hg]
         ·rcases eqn3 with ⟨f0,f3⟩|⟨f0,f3,f4,f5⟩|⟨f0,f3,f4,f5⟩|⟨f0,f3,f4⟩
          ·linarith only[o0,hk,uv,o4,t3,y9,ie,um,bone,t1,q5,wax3,f3,q0,j2,t4,hg,f0,bzero,q9]
          ·linarith only[o0,o2,hk,uv,o4,t3,ie,f0,bone,t1,q5,wax3,f5,q0,j2,t4,hg,y9,bzero,q9]
          ·linarith only[t4,hk,o8,o0,o4,t3,wax0,o2,o6,bone,t1,q5,wax3,f5,q0,q2,av,hg,y9,bzero,q9]
          ·linarith only[t4,hk,o8,o0,o4,t3,wax0,o2,o6,bone,t1,q5,wax3,f4,q0,q2,av,hg,y9,bzero,q9]
        ·rcases eqn2 with ⟨q0,q5⟩|⟨q0,q5,q9,j4⟩|⟨q0,q5,q9,j4⟩|⟨q0,q5,q9⟩
         ·linarith only[j0,hg,q0]
         ·linarith only[j0,q0,hg]
         ·linarith only[j0,hg,q0]
         ·rcases eqn3 with ⟨f0,f3⟩|⟨f0,f3,f4,f5⟩|⟨f0,f3,f4,f5⟩|⟨f0,f3,f4⟩
          ·linarith only[o0,hk,y9,o4,t3,uv,ie,um,bone,t1,q5,wax3,f3,q0,f0,j2,t4,hg,bzero,q9]
          ·linarith only[o0,hk,y9,o4,t3,uv,ie,um,bone,t1,q5,wax3,f5,q0,wax0,t4,hg,q2,bzero,q9]
          ·linarith only[o0,hk,y9,o4,t3,uv,ie,um,bone,t1,q5,wax3,f5,q0,wax0,t4,hg,q2,bzero,q9]
          ·linarith only[o0,hk,y9,o4,t3,uv,ie,um,bone,t1,q5,wax3,f4,q0,wax0,t4,hg,q2,bzero,q9]
      ·rcases nu with q1|q1
       ·rcases eqn2 with ⟨q2,q3⟩|⟨q2,q3,q8,j1⟩|⟨q2,q3,q8,j1⟩|⟨q2,q3,q8⟩
        ·rcases eqn3 with ⟨q0,q5⟩|⟨q0,q5,q9,j4⟩|⟨q0,q5,q9,j4⟩|⟨q0,q5,q9⟩
         ·linarith only[hk,o2,o4,t3,uv,ie,q2,bone,t1,wax3,wax2,q5,q3,o0,y9,t4,hg,q4,bzero,wax1]
         ·linarith only[hk,o2,o4,t3,uv,ie,q2,bone,t1,wax3,wax2,j4,q3,o0,y9,t4,hg,q4,bzero,wax1]
         ·linarith only[hk,o2,q9,o4,t3,uv,ie,q2,bone,t1,wax3,j4,q3,o0,y9,t4,hg,q4,bzero,wax1]
         ·linarith only[hk,o2,o4,t3,uv,ie,q2,bone,t1,q5,wax3,q9,q3,o0,y9,t4,hg,q4,bzero,q0]
        ·rcases eqn3 with ⟨q0,q5⟩|⟨q0,q5,q9,j4⟩|⟨q0,q5,q9,j4⟩|⟨q0,q5,q9⟩
         ·linarith only[hk,o2,j2,o4,t3,uv,ie,q0,bone,t1,wax3,wax2,q5,j1,o0,y9,t4,hg,bzero,wax1]
         ·linarith only[t4,hk,o0,j2,o4,t3,uv,ie,o2,bone,t1,wax3,q2,j4,j1,xmu3,y9,hg,q4,bzero,wax1]
         ·linarith only[t4,hk,o0,q9,o4,t3,uv,ie,o2,bone,t1,wax3,j4,j1,q2,y9,hg,q4,bzero,wax1]
         ·linarith only[t4,hk,o0,o4,t3,uv,ie,o2,bone,t1,q5,wax3,q9,j1,q2,y9,hg,q4,bzero,q0]
        ·rcases eqn3 with ⟨q0,q5⟩|⟨q0,q5,q9,j4⟩|⟨q0,q5,q9,j4⟩|⟨q0,q5,q9⟩
         ·linarith only[hk,o2,j2,q8,o4,t3,uv,ie,q0,bone,t1,wax3,q5,j1,o0,y9,t4,hg,bzero,wax1]
         ·linarith only[t4,hk,o0,j2,q8,o4,t3,uv,ie,o2,bone,t1,wax3,j4,j1,q0,y9,hg,bzero,wax1]
         ·linarith only[t4,hk,o8,q8,o4,t3,o0,o2,o6,bone,t1,wax3,q1,j4,j1,wax0,y9,av,hg,bzero,wax1]
         ·linarith only[t4,hk,o8,q1,o4,t3,o0,o2,o6,bone,t1,q5,wax3,q9,j1,wax0,y9,av,hg,bzero,q0]
        ·rcases eqn3 with ⟨q0,q5⟩|⟨q0,q5,q9,j4⟩|⟨q0,q5,q9,j4⟩|⟨q0,q5,q9⟩
         ·linarith only[hk,o2,j2,o4,t3,uv,ie,q0,bone,t1,q3,wax3,q5,q2,o0,y9,t4,hg,bzero,q8]
         ·linarith only[t4,hk,o0,j2,o4,t3,uv,ie,o2,bone,t1,q3,wax3,j4,q2,q0,y9,hg,bzero,q8]
         ·linarith only[t4,hk,o8,q1,o4,t3,o0,o2,o6,bone,t1,q3,wax3,j4,q2,wax0,y9,av,hg,bzero,q8]
         ·linarith only[t4,hk,o8,q1,o4,t3,o0,o2,o6,bone,t1,q3,wax3,q9,q2,wax0,y9,av,hg,bzero,q8]
       ·rcases eqn2 with ⟨q2,q3⟩|⟨q2,q3,q8,j1⟩|⟨q2,q3,q8,j1⟩|⟨q2,q3,q8⟩
        ·rcases eqn3 with ⟨q0,q5⟩|⟨q0,q5,q9,j4⟩|⟨q0,q5,q9,j4⟩|⟨q0,q5,q9⟩
         ·linarith only[hk,o2,o4,t3,o0,ie,y9,uv,bone,t1,wax3,wax2,q5,q3,q2,t4,hg,q4,bzero,wax1]
         ·linarith only[hk,o2,o4,t3,o0,ie,y9,uv,bone,t1,wax3,wax2,j4,q3,q2,t4,hg,q4,bzero,wax1]
         ·linarith only[hk,o2,q9,o4,t3,o0,ie,y9,uv,bone,t1,wax3,j4,q3,q2,t4,hg,q4,bzero,wax1]
         ·linarith only[hk,o2,o4,t3,o0,ie,y9,uv,bone,t1,q5,wax3,q9,q3,q2,t4,hg,q4,bzero,q0]
        ·rcases eqn3 with ⟨q0,q5⟩|⟨q0,q5,q9,j4⟩|⟨q0,q5,q9,j4⟩|⟨q0,q5,q9⟩
         ·linarith only[hk,o2,j2,o4,t3,o0,ie,y9,uv,bone,t1,wax3,wax2,q5,j1,q0,t4,hg,bzero,wax1]
         ·linarith only[hk,o2,j2,o4,t3,o0,ie,y9,uv,bone,t1,wax3,wax0,j4,j1,xmu3,q1,t4,hg,bzero,wax1]
         ·linarith only[hk,o2,q9,o4,t3,o0,ie,y9,uv,bone,t1,wax3,j4,j1,wax0,q1,t4,hg,bzero,wax1]
         ·linarith only[hk,o2,o4,t3,o0,ie,y9,uv,bone,t1,q5,wax3,q9,j1,wax0,q1,t4,hg,bzero,q0]
        ·rcases eqn3 with ⟨q0,q5⟩|⟨q0,q5,q9,j4⟩|⟨q0,q5,q9,j4⟩|⟨q0,q5,q9⟩
         ·linarith only[hk,o2,q8,o4,t3,o0,ie,y9,uv,bone,t1,wax3,j2,q5,j1,q0,t4,hg,bzero,wax1]
         ·linarith only[hk,o2,q8,o4,t3,o0,ie,y9,uv,bone,t1,wax3,j4,j1,wax0,q1,t4,hg,bzero,wax1]
         ·linarith only[hk,o2,q8,o4,t3,o0,ie,y9,uv,bone,t1,wax3,j4,j1,wax0,q1,t4,hg,bzero,wax1]
         ·linarith only[hk,o2,o4,t3,o0,ie,y9,uv,bone,t1,q5,wax3,q9,j1,wax0,q1,t4,hg,bzero,q0]
        ·rcases eqn3 with ⟨q0,q5⟩|⟨q0,q5,q9,j4⟩|⟨q0,q5,q9,j4⟩|⟨q0,q5,q9⟩
         ·linarith only[hk,o2,j2,o4,t3,o0,ie,y9,uv,bone,t1,q3,wax3,q5,q2,q0,t4,hg,bzero,q8]
         ·linarith only[hk,o2,o4,t3,o0,ie,y9,uv,bone,t1,q3,wax3,j4,q2,wax0,q1,t4,hg,bzero,q8]
         ·linarith only[hk,o2,o4,t3,o0,ie,y9,uv,bone,t1,q3,wax3,j4,q2,wax0,q1,t4,hg,bzero,q8]
         ·linarith only[hk,o2,o4,t3,o0,ie,y9,uv,bone,t1,q3,wax3,q9,q2,wax0,q1,t4,hg,bzero,q8]
     ·rcases nu2 with q4|q4
      ·rcases nu with q1|q1
       ·rcases eqn2 with ⟨q2,q3⟩|⟨q2,q3,q8,j1⟩|⟨q2,q3,q8,j1⟩|⟨q2,q3,q8⟩
        ·rcases eqn3 with ⟨q0,q5⟩|⟨q0,q5,q9,j4⟩|⟨q0,q5,q9,j4⟩|⟨q0,q5,q9⟩
         ·linarith only[q7,hg,q0]
         ·linarith only[q7,q0,hg]
         ·linarith only[q7,q0,hg]
         ·linarith only[o0,t4,o8,q4,o4,t3,o6,o2,y9,av,bone,t1,q5,wax3,q9,q3,q2,hg,hk,bzero,q0]
        ·rcases eqn3 with ⟨q0,q5⟩|⟨q0,q5,q9,j4⟩|⟨q0,q5,q9,j4⟩|⟨q0,q5,q9⟩
         ·linarith only[q7,hg,q0]
         ·linarith only[q7,q0,hg]
         ·linarith only[q7,q0,hg]
         ·linarith only[o0,t4,o8,o4,t3,o6,o2,y9,av,bone,t1,q5,wax3,q9,j1,wax0,q1,hg,hk,bzero,q0]
        ·rcases eqn3 with ⟨q0,q5⟩|⟨q0,q5,q9,j4⟩|⟨q0,q5,q9,j4⟩|⟨q0,q5,q9⟩
         ·linarith only[q7,hg,q0]
         ·linarith only[q7,q0,hg]
         ·linarith only[q7,q0,hg]
         ·linarith only[o0,t4,o8,o4,t3,o6,o2,y9,av,bone,t1,q5,wax3,q9,j1,wax0,q1,hg,hk,bzero,q0]
        ·rcases eqn3 with ⟨q0,q5⟩|⟨q0,q5,q9,j4⟩|⟨q0,q5,q9,j4⟩|⟨q0,q5,q9⟩
         ·linarith only[q7,q0,hg]
         ·linarith only[q7,q0,hg]
         ·linarith only[q7,q0,hg]
         ·linarith only[o0,t4,o8,o4,t3,o6,o2,y9,av,bone,t1,q3,wax3,q9,q2,wax0,q1,hg,hk,bzero,q8]
       ·rcases eqn2 with ⟨q2,q3⟩|⟨q2,q3,q8,j1⟩|⟨q2,q3,q8,j1⟩|⟨q2,q3,q8⟩
        ·rcases eqn3 with ⟨q0,q5⟩|⟨q0,q5,q9,j4⟩|⟨q0,q5,q9,j4⟩|⟨q0,q5,q9⟩
         ·linarith only[q7,hg,q0]
         ·linarith only[q7,q0,hg]
         ·linarith only[q7,q0,hg]
         ·linarith only[t4,o8,q4,o4,t3,o0,o2,o6,bone,t1,q5,wax3,q9,q3,y9,q2,av,hg,hk,bzero,q0]
        ·rcases eqn3 with ⟨q0,q5⟩|⟨q0,q5,q9,j4⟩|⟨q0,q5,q9,j4⟩|⟨q0,q5,q9⟩
         ·linarith only[q7,hg,q0]
         ·linarith only[q7,q0,hg]
         ·linarith only[q7,q0,hg]
         ·linarith only[t4,o0,q1,o4,t3,uv,ie,o2,bone,t1,q5,wax3,q9,j1,y9,wax0,hg,hk,bzero,q0]
        ·rcases eqn3 with ⟨q0,q5⟩|⟨q0,q5,q9,j4⟩|⟨q0,q5,q9,j4⟩|⟨q0,q5,q9⟩
         ·linarith only[q7,hg,q0]
         ·linarith only[q7,q0,hg]
         ·linarith only[q7,q0,hg]
         ·linarith only[t4,o0,q1,o4,t3,uv,ie,o2,bone,t1,q5,wax3,q9,j1,y9,wax0,hg,hk,bzero,q0]
        ·rcases eqn3 with ⟨q0,q5⟩|⟨q0,q5,q9,j4⟩|⟨q0,q5,q9,j4⟩|⟨q0,q5,q9⟩
         ·linarith only[q7,q0,hg]
         ·linarith only[q7,q0,hg]
         ·linarith only[q0,q7,hg]
         ·linarith only[t4,o0,q1,o4,t3,uv,ie,o2,bone,t1,q3,wax3,q9,q2,y9,wax0,hg,hk,bzero,q8]
      ·rcases nu with q1|q1
       ·rcases eqn2 with ⟨q2,q3⟩|⟨q2,q3,q8,j1⟩|⟨q2,q3,q8,j1⟩|⟨q2,q3,q8⟩
        ·rcases eqn3 with ⟨q0,q5⟩|⟨q0,q5,q9,j4⟩|⟨q0,q5,q9,j4⟩|⟨q0,q5,q9⟩
         ·linarith only[q7,hg,q0]
         ·linarith only[q7,q0,hg]
         ·linarith only[q7,q0,hg]
         ·linarith only[o2,q4,o4,t3,uv,ie,q2,bone,t1,q5,wax3,q9,q3,o0,y9,t4,hg,hk,bzero,q0]
        ·rcases eqn3 with ⟨q0,q5⟩|⟨q0,q5,q9,j4⟩|⟨q0,q5,q9,j4⟩|⟨q0,q5,q9⟩
         ·linarith only[q7,hg,q0]
         ·linarith only[q7,q0,hg]
         ·linarith only[q7,q0,hg]
         ·linarith only[t4,o0,q4,o4,t3,uv,ie,o2,bone,t1,q5,wax3,q9,j1,q2,y9,hg,hk,bzero,q0]
        ·rcases eqn3 with ⟨q0,q5⟩|⟨q0,q5,q9,j4⟩|⟨q0,q5,q9,j4⟩|⟨q0,q5,q9⟩
         ·linarith only[q7,hg,q0]
         ·linarith only[q7,q0,hg]
         ·linarith only[q7,q0,hg]
         ·linarith only[t4,o8,q1,o4,t3,o0,o2,o6,bone,t1,q5,wax3,q9,j1,wax0,y9,av,hg,hk,bzero,q0]
        ·rcases eqn3 with ⟨q0,q5⟩|⟨q0,q5,q9,j4⟩|⟨q0,q5,q9,j4⟩|⟨q0,q5,q9⟩
         ·linarith only[q7,q0,hg]
         ·linarith only[q7,q0,hg]
         ·linarith only[q0,q7,hg]
         ·linarith only[t4,o8,q1,o4,t3,o0,o2,o6,bone,t1,q3,wax3,q9,q2,wax0,y9,av,hg,hk,bzero,q8]
       ·rcases eqn2 with ⟨q2,q3⟩|⟨q2,q3,q8,j1⟩|⟨q2,q3,q8,j1⟩|⟨q2,q3,q8⟩
        ·rcases eqn3 with ⟨q0,q5⟩|⟨q0,q5,q9,j4⟩|⟨q0,q5,q9,j4⟩|⟨q0,q5,q9⟩
         ·linarith only[q7,q0,hg]
         ·linarith only[q7,q0,hg]
         ·linarith only[q7,q0,hg]
         ·linarith only[o2,hk,o4,t3,o0,ie,y9,uv,bone,t1,q5,wax3,q9,q3,q2,t4,hg,q4,bzero,q0]
        ·rcases eqn3 with ⟨q0,q5⟩|⟨q0,q5,q9,j4⟩|⟨q0,q5,q9,j4⟩|⟨q0,q5,q9⟩
         ·linarith only[q7,hg,q0]
         ·linarith only[q7,q0,hg]
         ·linarith only[q7,q0,hg]
         ·linarith only[o2,hk,o4,t3,o0,ie,y9,uv,bone,t1,q5,wax3,q9,j1,wax0,q1,t4,hg,bzero,q0]
        ·rcases eqn3 with ⟨q0,q5⟩|⟨q0,q5,q9,j4⟩|⟨q0,q5,q9,j4⟩|⟨q0,q5,q9⟩
         ·linarith only[q7,hg,q0]
         ·linarith only[q7,q0,hg]
         ·linarith only[q7,q0,hg]
         ·linarith only[o2,hk,o4,t3,o0,ie,y9,uv,bone,t1,q5,wax3,q9,j1,wax0,q1,t4,hg,bzero,q0]
        ·rcases eqn3 with ⟨q0,q5⟩|⟨q0,q5,q9,j4⟩|⟨q0,q5,q9,j4⟩|⟨q0,q5,q9⟩
         ·linarith only[q7,q0,hg]
         ·linarith only[q7,q0,hg]
         ·linarith only[q7,q0,hg]
         ·linarith only[o2,hk,o4,t3,o0,ie,y9,uv,bone,t1,q3,wax3,q9,q2,wax0,q1,t4,hg,bzero,q8]
   ·rcases nu3 with j2|j2
    ·rcases nu2 with q6|q6
     ·rcases nu with q4|q4
      ·rcases eqn2 with ⟨q1,j0⟩|⟨q1,j0,j5,j6⟩|⟨q1,j0,j5,j6⟩|⟨q1,j0,j5⟩
       ·rcases eqn3 with ⟨q2,q3⟩|⟨q2,q3,q8,j1⟩|⟨q2,q3,q8,j1⟩|⟨q2,q3,q8⟩
        ·linarith only[hk,o0,t4,o8,wax2,o4,t3,o6,o2,y9,av,bone,t1,q3,wax1,j0,q1,hg,q6,bzero,wax3]
        ·linarith only[hk,o0,t4,o8,wax2,o4,t3,o6,o2,y9,av,bone,t1,j1,wax1,j0,q1,hg,q6,bzero,wax3]
        ·linarith only[hk,o0,t4,o8,wax2,o4,t3,o6,o2,y9,av,bone,t1,j1,wax1,j0,q1,hg,q6,bzero,wax3]
        ·linarith only[hk,o0,t4,o8,o4,t3,o6,o2,y9,av,bone,t1,q3,q8,q2,j0,q1,hg,q6,bzero,wax3]
       ·rcases eqn3 with ⟨q2,q3⟩|⟨q2,q3,q8,j1⟩|⟨q2,q3,q8,j1⟩|⟨q2,q3,q8⟩
        ·linarith only[hk,o0,t4,o8,wax2,o4,t3,o6,o2,y9,av,bone,t1,q3,j2,wax1,j6,q2,hg,bzero,wax3]
        ·linarith only[hk,o0,t4,o8,wax2,o4,t3,o6,o2,y9,av,bone,t1,j1,wax1,j6,q1,hg,q6,bzero,wax3]
        ·linarith only[hk,o0,t4,o8,wax2,o4,t3,o6,o2,y9,av,bone,t1,j1,wax1,j6,q1,hg,q6,bzero,wax3]
        ·linarith only[hk,o0,t4,o8,o4,t3,o6,o2,y9,av,bone,t1,q3,q8,q2,j6,q1,hg,q6,bzero,wax3]
       ·rcases eqn3 with ⟨q2,q3⟩|⟨q2,q3,q8,j1⟩|⟨q2,q3,q8,j1⟩|⟨q2,q3,q8⟩
        ·linarith only[hk,o0,t4,o8,wax2,o4,t3,o6,o2,y9,av,bone,t1,q3,j2,wax1,j6,q2,hg,bzero,wax3]
        ·linarith only[hk,o0,t4,o8,wax2,o4,t3,o6,o2,y9,av,bone,t1,j1,j2,wax1,j6,q2,hg,bzero,wax3]
        ·linarith only[hk,o0,t4,o8,wax0,o4,t3,o6,o2,y9,av,bone,t1,j1,j2,xmu3,j6,lmu3,q4,hg,bzero,wax3]
        ·linarith only[hk,o0,t4,o8,o4,t3,o6,o2,y9,av,bone,t1,q3,q8,q2,j6,wax0,q4,hg,bzero,wax3]
       ·rcases eqn3 with ⟨q2,q3⟩|⟨q2,q3,q8,j1⟩|⟨q2,q3,q8,j1⟩|⟨q2,q3,q8⟩
        ·linarith only[hk,o0,t4,o8,j2,o4,t3,o6,o2,y9,av,bone,t1,j0,q3,j5,q1,q2,hg,bzero,wax3]
        ·linarith only[hk,o0,t4,o8,j2,o4,t3,o6,o2,y9,av,bone,t1,j0,j1,j5,q1,q2,hg,bzero,wax3]
        ·linarith only[hk,o0,t4,o8,o4,t3,o6,o2,y9,av,bone,t1,j0,j1,j5,q1,wax0,q4,hg,bzero,wax3]
        ·linarith only[hk,o0,t4,o8,o4,t3,o6,o2,y9,av,bone,t1,j0,q8,j5,q1,wax0,q4,hg,bzero,wax3]
      ·rcases nearDiv53 nuq3 with q1|⟨q1,j0⟩
       ·rcases eqn2 with ⟨q2,q3⟩|⟨q2,q3,q8,j1⟩|⟨q2,q3,q8,j1⟩|⟨q2,q3,q8⟩
        ·rcases eqn3 with ⟨q0,q5⟩|⟨q0,q5,q9,j4⟩|⟨q0,q5,q9,j4⟩|⟨q0,q5,q9⟩
         ·linarith only[t4,hk,o8,wax2,o4,t3,o0,o2,o6,bone,t1,q5,wax1,q3,y9,q2,av,hg,q6,bzero,wax3]
         ·linarith only[t4,hk,o8,wax2,o4,t3,o0,o2,o6,bone,t1,j4,wax1,q3,y9,q2,av,hg,q6,bzero,wax3]
         ·linarith only[t4,hk,o8,wax2,o4,t3,o0,o2,o6,bone,t1,j4,wax1,q3,y9,q2,av,hg,q6,bzero,wax3]
         ·linarith only[t4,hk,o8,o4,t3,o0,o2,o6,bone,t1,q5,q9,q0,q3,y9,q2,av,hg,q6,bzero,wax3]
        ·rcases eqn3 with ⟨q0,q5⟩|⟨q0,q5,q9,j4⟩|⟨q0,q5,q9,j4⟩|⟨q0,q5,q9⟩
         ·linarith only[t4,hk,o8,wax2,o4,t3,o0,o2,o6,bone,t1,q5,j2,wax1,j1,y9,q0,av,hg,bzero,wax3]
         ·linarith only[t4,hk,o8,wax2,o4,t3,o0,o2,o6,bone,t1,j4,wax1,j1,y9,q2,av,hg,q6,bzero,wax3]
         ·linarith only[t4,hk,o8,wax2,o4,t3,o0,o2,o6,bone,t1,j4,wax1,j1,y9,q2,av,hg,q6,bzero,wax3]
         ·linarith only[t4,hk,o8,o4,t3,o0,o2,o6,bone,t1,q5,q9,q0,j1,y9,q2,av,hg,q6,bzero,wax3]
        ·rcases eqn3 with ⟨q0,q5⟩|⟨q0,q5,q9,j4⟩|⟨q0,q5,q9,j4⟩|⟨q0,q5,q9⟩
         ·linarith only[t4,hk,o8,wax2,o4,t3,o0,o2,o6,bone,t1,q5,j2,wax1,j1,y9,q0,av,hg,bzero,wax3]
         ·linarith only[t4,hk,o8,wax2,o4,t3,o0,o2,o6,bone,t1,j4,j2,wax1,j1,y9,q0,av,hg,bzero,wax3]
         ·linarith only[t4,hk,o8,q1,o4,t3,o0,o2,o6,bone,t1,j4,j2,xmu3,j1,y9,lmu3,av,hg,bzero,wax3]
         ·linarith only[t4,hk,o8,j2,o4,t3,o0,o2,o6,bone,t1,q5,q9,q0,j1,y9,q1,av,cm,bzero,wax3]
        ·rcases eqn3 with ⟨q0,q5⟩|⟨q0,q5,q9,j4⟩|⟨q0,q5,q9,j4⟩|⟨q0,q5,q9⟩
         ·linarith only[t4,hk,o8,j2,o4,t3,o0,o2,o6,bone,t1,q3,q5,q8,q2,y9,q0,av,hg,bzero,wax3]
         ·linarith only[t4,hk,o8,j2,o4,t3,o0,o2,o6,bone,t1,q3,j4,q8,q2,y9,q0,av,hg,bzero,wax3]
         ·linarith only[t4,hk,o8,j2,o4,t3,o0,o2,o6,bone,t1,q3,j4,q8,q2,y9,q1,av,cm,bzero,wax3]
         ·linarith only[t4,hk,o8,j2,o4,t3,o0,o2,o6,bone,t1,q3,q9,q8,q2,y9,q1,av,cm,bzero,wax3]
       ·rcases eqn2 with ⟨q2,q3⟩|⟨q2,q3,q8,j1⟩|⟨q2,q3,q8,j1⟩|⟨q2,q3,q8⟩
        ·rcases eqn3 with ⟨q0,q5⟩|⟨q0,q5,q9,j4⟩|⟨q0,q5,q9,j4⟩|⟨q0,q5,q9⟩
         ·linarith only[j0,q0,hg]
         ·linarith only[j0,q0,hg]
         ·linarith only[j0,q0,hg]
         ·linarith only[t4,hk,o8,o2,o4,t3,o0,q2,o6,bone,t1,q5,q9,q0,q3,y9,av,hg,q6,bzero,wax3]
        ·rcases eqn3 with ⟨q0,q5⟩|⟨q0,q5,q9,j4⟩|⟨q0,q5,q9,j4⟩|⟨q0,q5,q9⟩
         ·linarith only[j0,q0,hg]
         ·linarith only[j0,q0,hg]
         ·linarith only[j0,q0,hg]
         ·linarith only[t4,hk,o8,o0,o4,t3,q2,o2,o6,bone,t1,q5,q9,q0,j1,y9,av,hg,q6,bzero,wax3]
        ·rcases eqn3 with ⟨q0,q5⟩|⟨q0,q5,q9,j4⟩|⟨q0,q5,q9,j4⟩|⟨q0,q5,q9⟩
         ·linarith only[j0,q0,hg]
         ·linarith only[j0,q0,hg]
         ·linarith only[j0,q0,hg]
         ·linarith only[t4,hk,o8,av,o4,t3,o0,o2,o6,bone,t1,q5,q9,q0,j1,y9,q2,hg,q6,bzero,wax3]
        ·rcases eqn3 with ⟨q0,q5⟩|⟨q0,q5,q9,j4⟩|⟨q0,q5,q9,j4⟩|⟨q0,q5,q9⟩
         ·linarith only[j0,q0,hg]
         ·linarith only[j0,q0,hg]
         ·linarith only[j0,q0,hg]
         ·linarith only[t4,wax0,o0,hk,o4,t3,uv,ie,o2,bone,t1,q3,q9,q8,q2,y9,q4,hg,bzero,wax3]
     ·rcases nu with q4|q4
      ·rcases eqn2 with ⟨q1,j0⟩|⟨q1,j0,j5,j6⟩|⟨q1,j0,j5,j6⟩|⟨q1,j0,j5⟩
       ·rcases eqn3 with ⟨q2,q3⟩|⟨q2,q3,q8,j1⟩|⟨q2,q3,q8,j1⟩|⟨q2,q3,q8⟩
        ·linarith only[hk,o2,q6,wax2,o4,t3,uv,ie,q1,bone,t1,q3,wax1,j0,y9,t4,hg,o0,bzero,wax3]
        ·linarith only[hk,o2,q6,wax2,o4,t3,uv,ie,q1,bone,t1,j1,wax1,j0,y9,t4,hg,o0,bzero,wax3]
        ·linarith only[hk,o2,q6,wax2,o4,t3,uv,ie,q1,bone,t1,j1,wax1,j0,y9,t4,hg,o0,bzero,wax3]
        ·linarith only[hk,o2,q6,o4,t3,uv,ie,q1,bone,t1,q3,q8,q2,j0,y9,t4,hg,o0,bzero,wax3]
       ·rcases eqn3 with ⟨q2,q3⟩|⟨q2,q3,q8,j1⟩|⟨q2,q3,q8,j1⟩|⟨q2,q3,q8⟩
        ·linarith only[t4,hk,o8,wax2,o4,t3,o0,o2,o6,bone,t1,q3,j2,wax1,j6,q2,y9,av,hg,bzero,wax3]
        ·linarith only[t4,hk,o0,q6,wax2,o4,t3,uv,ie,o2,bone,t1,j1,wax1,j6,q1,y9,hg,bzero,wax3]
        ·linarith only[t4,hk,o0,q6,wax2,o4,t3,uv,ie,o2,bone,t1,j1,wax1,j6,q1,y9,hg,bzero,wax3]
        ·linarith only[t4,hk,o0,q6,o4,t3,uv,ie,o2,bone,t1,q3,q8,q2,j6,q1,y9,hg,bzero,wax3]
       ·rcases eqn3 with ⟨q2,q3⟩|⟨q2,q3,q8,j1⟩|⟨q2,q3,q8,j1⟩|⟨q2,q3,q8⟩
        ·linarith only[t4,hk,o8,wax2,o4,t3,o0,o2,o6,bone,t1,q3,j2,wax1,j6,q2,y9,av,hg,bzero,wax3]
        ·linarith only[t4,hk,o8,wax2,o4,t3,o0,o2,o6,bone,t1,j1,j2,wax1,j6,q2,y9,av,hg,bzero,wax3]
        ·linarith only[t4,hk,o8,wax0,o4,t3,o0,o2,o6,bone,t1,j1,j2,xmu3,j6,lmu3,y9,av,hg,q4,bzero,wax3]
        ·linarith only[t4,hk,o8,o4,t3,o0,o2,o6,bone,t1,q3,q8,q2,j6,wax0,y9,av,hg,q4,bzero,wax3]
       ·rcases eqn3 with ⟨q2,q3⟩|⟨q2,q3,q8,j1⟩|⟨q2,q3,q8,j1⟩|⟨q2,q3,q8⟩
        ·linarith only[t4,hk,o8,j2,o4,t3,o0,o2,o6,bone,t1,j0,q3,j5,q1,q2,y9,av,hg,bzero,wax3]
        ·linarith only[t4,hk,o8,j2,o4,t3,o0,o2,o6,bone,t1,j0,j1,j5,q1,q2,y9,av,hg,bzero,wax3]
        ·linarith only[t4,hk,o8,o4,t3,o0,o2,o6,bone,t1,j0,j1,j5,q1,wax0,y9,av,hg,q4,bzero,wax3]
        ·linarith only[t4,hk,o8,o4,t3,o0,o2,o6,bone,t1,j0,q8,j5,q1,wax0,y9,av,hg,q4,bzero,wax3]
      ·rcases nearDiv53 nuq3 with q1|⟨q1,j0⟩
       ·rcases eqn2 with ⟨q2,q3⟩|⟨q2,q3,q8,j1⟩|⟨q2,q3,q8,j1⟩|⟨q2,q3,q8⟩
        ·rcases eqn3 with ⟨q0,q5⟩|⟨q0,q5,q9,j4⟩|⟨q0,q5,q9,j4⟩|⟨q0,q5,q9⟩
         ·linarith only[hk,o2,q6,wax2,o4,t3,uv,ie,q2,bone,t1,q5,wax1,q3,y9,t4,hg,o0,bzero,wax3]
         ·linarith only[hk,o2,q6,wax2,o4,t3,uv,ie,q2,bone,t1,j4,wax1,q3,y9,t4,hg,o0,bzero,wax3]
         ·linarith only[hk,o2,q6,wax2,o4,t3,uv,ie,q2,bone,t1,j4,wax1,q3,y9,t4,hg,o0,bzero,wax3]
         ·linarith only[hk,o2,q6,o4,t3,uv,ie,q2,bone,t1,q5,q9,q0,q3,y9,t4,hg,o0,bzero,wax3]
        ·rcases eqn3 with ⟨q0,q5⟩|⟨q0,q5,q9,j4⟩|⟨q0,q5,q9,j4⟩|⟨q0,q5,q9⟩
         ·linarith only[t4,hk,o8,wax2,o4,t3,o0,o2,o6,bone,t1,q5,j2,wax1,j1,y9,av,hg,q0,bzero,wax3]
         ·linarith only[t4,hk,o0,q6,wax2,o4,t3,uv,ie,o2,bone,t1,j4,wax1,j1,y9,hg,q2,bzero,wax3]
         ·linarith only[t4,hk,o0,q6,wax2,o4,t3,uv,ie,o2,bone,t1,j4,wax1,j1,y9,hg,q2,bzero,wax3]
         ·linarith only[t4,hk,o0,q6,o4,t3,uv,ie,o2,bone,t1,q5,q9,q0,j1,y9,hg,q2,bzero,wax3]
        ·rcases eqn3 with ⟨q0,q5⟩|⟨q0,q5,q9,j4⟩|⟨q0,q5,q9,j4⟩|⟨q0,q5,q9⟩
         ·linarith only[t4,hk,o8,wax2,o4,t3,o0,o2,o6,bone,t1,q5,j2,wax1,j1,y9,av,hg,q0,bzero,wax3]
         ·linarith only[t4,hk,o8,wax2,o4,t3,o0,o2,o6,bone,t1,j4,j2,wax1,j1,y9,av,hg,q0,bzero,wax3]
         ·linarith only[t4,hk,o8,q1,o4,t3,o0,o2,o6,bone,t1,j4,j2,xmu3,j1,y9,av,hg,lmu3,bzero,wax3]
         ·linarith only[t4,hk,o8,j2,o4,t3,o0,o2,o6,bone,t1,q5,q9,q0,j1,y9,av,cm,q1,bzero,wax3]
        ·rcases eqn3 with ⟨q0,q5⟩|⟨q0,q5,q9,j4⟩|⟨q0,q5,q9,j4⟩|⟨q0,q5,q9⟩
         ·linarith only[t4,hk,o8,j2,o4,t3,o0,o2,o6,bone,t1,q3,q5,q8,q2,y9,av,hg,q0,bzero,wax3]
         ·linarith only[t4,hk,o8,j2,o4,t3,o0,o2,o6,bone,t1,q3,j4,q8,q2,y9,av,hg,q0,bzero,wax3]
         ·linarith only[t4,hk,o8,j2,o4,t3,o0,o2,o6,bone,t1,q3,j4,q8,q2,y9,av,cm,q1,bzero,wax3]
         ·linarith only[t4,hk,o8,j2,o4,t3,o0,o2,o6,bone,t1,q3,q9,q8,q2,y9,av,cm,q1,bzero,wax3]
       ·rcases eqn2 with ⟨q2,q3⟩|⟨q2,q3,q8,j1⟩|⟨q2,q3,q8,j1⟩|⟨q2,q3,q8⟩
        ·rcases eqn3 with ⟨q0,q5⟩|⟨q0,q5,q9,j4⟩|⟨q0,q5,q9,j4⟩|⟨q0,q5,q9⟩
         ·linarith only[j0,q0,hg]
         ·linarith only[j0,q0,hg]
         ·linarith only[j0,q0,hg]
         ·linarith only[o0,hk,y9,o4,t3,uv,ie,um,bone,t1,q5,q9,q0,q3,q2,t4,hg,q6,bzero,wax3]
        ·rcases eqn3 with ⟨q0,q5⟩|⟨q0,q5,q9,j4⟩|⟨q0,q5,q9,j4⟩|⟨q0,q5,q9⟩
         ·linarith only[j0,q0,hg]
         ·linarith only[j0,q0,hg]
         ·linarith only[j0,q0,hg]
         ·linarith only[o0,hk,y9,o4,t3,uv,ie,um,bone,t1,q5,q9,q0,j1,q2,t4,hg,q6,bzero,wax3]
        ·rcases eqn3 with ⟨q0,q5⟩|⟨q0,q5,q9,j4⟩|⟨q0,q5,q9,j4⟩|⟨q0,q5,q9⟩
         ·linarith only[j0,q0,hg]
         ·linarith only[j0,q0,hg]
         ·linarith only[j0,q0,hg]
         ·linarith only[t4,wax0,o0,hk,o4,t3,uv,ie,o2,bone,t1,q5,q9,q0,j1,y9,q4,hg,bzero,wax3]
        ·rcases eqn3 with ⟨q0,q5⟩|⟨q0,q5,q9,j4⟩|⟨q0,q5,q9,j4⟩|⟨q0,q5,q9⟩
         ·linarith only[j0,q0,hg]
         ·linarith only[j0,q0,hg]
         ·linarith only[j0,q0,hg]
         ·linarith only[t4,wax0,o0,hk,o4,t3,uv,ie,o2,bone,t1,q3,q9,q8,q2,y9,q4,hg,bzero,wax3]
    ·rcases nearDiv53 nuq3 with q6|⟨q6,q7⟩
     ·rcases nu2 with q4|q4
      ·rcases nearDiv53 nuq2 with q1|⟨q1,j0⟩
       ·rcases nu with q2|q2
        ·rcases eqn2 with ⟨q0,q5⟩|⟨q0,q5,q9,j4⟩|⟨q0,q5,q9,j4⟩|⟨q0,q5,q9⟩
         ·rcases eqn3 with ⟨f0,f3⟩|⟨f0,f3,f4,f5⟩|⟨f0,f3,f4,f5⟩|⟨f0,f3,f4⟩
          ·linarith only[hk,o2,j2,wax2,o4,t3,uv,ie,f0,bone,t1,f3,wax1,q5,o0,t4,hg,y9,bzero,wax3]
          ·linarith only[t4,hk,o8,wax2,o4,t3,o0,o2,o6,bone,t1,f5,q4,wax1,q5,q0,av,hg,y9,bzero,wax3]
          ·linarith only[t4,hk,o8,wax2,o4,t3,o0,o2,o6,bone,t1,f5,q4,wax1,q5,q0,av,hg,y9,bzero,wax3]
          ·linarith only[t4,hk,o8,q4,o4,t3,o0,o2,o6,bone,t1,f3,f4,f0,q5,q0,av,hg,y9,bzero,wax3]
         ·rcases eqn3 with ⟨f0,f3⟩|⟨f0,f3,f4,f5⟩|⟨f0,f3,f4,f5⟩|⟨f0,f3,f4⟩
          ·linarith only[hk,o2,j2,wax2,o4,t3,uv,ie,f0,bone,t1,f3,wax1,j4,o0,t4,hg,y9,bzero,wax3]
          ·linarith only[t4,hk,o0,j2,wax2,o4,t3,uv,ie,o2,bone,t1,f5,wax1,j4,f0,hg,y9,bzero,wax3]
          ·linarith only[t4,hk,o8,wax2,o4,t3,o0,o2,o6,bone,t1,f5,q4,wax1,j4,q0,av,hg,y9,bzero,wax3]
          ·linarith only[t4,hk,o8,q4,o4,t3,o0,o2,o6,bone,t1,f3,f4,f0,j4,q0,av,hg,y9,bzero,wax3]
         ·rcases eqn3 with ⟨f0,f3⟩|⟨f0,f3,f4,f5⟩|⟨f0,f3,f4,f5⟩|⟨f0,f3,f4⟩
          ·linarith only[hk,o2,j2,wax2,o4,t3,uv,ie,f0,bone,t1,f3,wax1,j4,o0,t4,hg,y9,bzero,wax3]
          ·linarith only[t4,hk,o0,j2,wax2,o4,t3,uv,ie,o2,bone,t1,f5,wax1,j4,f0,hg,y9,bzero,wax3]
          ·linarith only[t4,hk,o8,wax0,o4,t3,o0,o2,o6,bone,t1,f5,q4,xmu2,j4,lmu2,q2,av,hg,y9,bzero,wax3]
          ·linarith only[t4,hk,o8,o4,t3,o0,o2,o6,bone,t1,f3,f4,f0,j4,wax0,q2,av,hg,y9,bzero,wax3]
         ·rcases eqn3 with ⟨f0,f3⟩|⟨f0,f3,f4,f5⟩|⟨f0,f3,f4,f5⟩|⟨f0,f3,f4⟩
          ·linarith only[hk,o2,j2,o4,t3,uv,ie,f0,bone,t1,q5,f3,q9,q0,o0,t4,hg,y9,bzero,wax3]
          ·linarith only[t4,hk,o0,j2,o4,t3,uv,ie,o2,bone,t1,q5,f5,q9,q0,f0,hg,y9,bzero,wax3]
          ·linarith only[t4,hk,o8,o4,t3,o0,o2,o6,bone,t1,q5,f5,q9,q0,wax0,q2,av,hg,y9,bzero,wax3]
          ·linarith only[t4,hk,o8,o4,t3,o0,o2,o6,bone,t1,q5,f4,q9,q0,wax0,q2,av,hg,y9,bzero,wax3]
        ·rcases eqn2 with ⟨q0,q5⟩|⟨q0,q5,q9,j4⟩|⟨q0,q5,q9,j4⟩|⟨q0,q5,q9⟩
         ·rcases eqn3 with ⟨f0,f3⟩|⟨f0,f3,f4,f5⟩|⟨f0,f3,f4,f5⟩|⟨f0,f3,f4⟩
          ·linarith only[hk,o2,j2,wax2,o4,t3,uv,ie,f0,bone,t1,f3,wax1,q5,y9,o0,t4,hg,bzero,wax3]
          ·linarith only[t4,hk,o8,wax2,o4,t3,o0,o2,o6,bone,t1,f5,q4,wax1,q5,y9,q0,av,hg,bzero,wax3]
          ·linarith only[t4,hk,o8,wax2,o4,t3,o0,o2,o6,bone,t1,f5,q4,wax1,q5,y9,q0,av,hg,bzero,wax3]
          ·linarith only[t4,hk,o8,q4,o4,t3,o0,o2,o6,bone,t1,f3,f4,f0,q5,y9,q0,av,hg,bzero,wax3]
         ·rcases eqn3 with ⟨f0,f3⟩|⟨f0,f3,f4,f5⟩|⟨f0,f3,f4,f5⟩|⟨f0,f3,f4⟩
          ·linarith only[hk,o2,j2,wax2,o4,t3,uv,ie,f0,bone,t1,f3,wax1,j4,y9,o0,t4,hg,bzero,wax3]
          ·linarith only[t4,hk,o0,j2,wax2,o4,t3,uv,ie,o2,bone,t1,f5,wax1,j4,y9,f0,hg,bzero,wax3]
          ·linarith only[t4,hk,o8,wax2,o4,t3,o0,o2,o6,bone,t1,f5,q4,wax1,j4,y9,q0,av,hg,bzero,wax3]
          ·linarith only[t4,hk,o8,q4,o4,t3,o0,o2,o6,bone,t1,f3,f4,f0,j4,y9,q0,av,hg,bzero,wax3]
         ·rcases eqn3 with ⟨f0,f3⟩|⟨f0,f3,f4,f5⟩|⟨f0,f3,f4,f5⟩|⟨f0,f3,f4⟩
          ·linarith only[hk,o2,j2,wax2,o4,t3,uv,ie,f0,bone,t1,f3,wax1,j4,y9,o0,t4,hg,bzero,wax3]
          ·linarith only[t4,hk,o0,j2,wax2,o4,t3,uv,ie,o2,bone,t1,f5,wax1,j4,y9,f0,hg,bzero,wax3]
          ·linarith only[t4,hk,o8,q1,o4,t3,o0,o2,o6,bone,t1,f5,q4,xmu2,j4,y9,lmu2,av,hg,bzero,wax3]
          ·linarith only[t4,hk,o8,q4,o4,t3,o0,o2,o6,bone,t1,f3,f4,f0,j4,y9,q1,av,cm,bzero,wax3]
         ·rcases eqn3 with ⟨f0,f3⟩|⟨f0,f3,f4,f5⟩|⟨f0,f3,f4,f5⟩|⟨f0,f3,f4⟩
          ·linarith only[hk,o2,j2,o4,t3,uv,ie,f0,bone,t1,q5,f3,q9,q0,y9,o0,t4,hg,bzero,wax3]
          ·linarith only[t4,hk,o0,j2,o4,t3,uv,ie,o2,bone,t1,q5,f5,q9,q0,y9,f0,hg,bzero,wax3]
          ·linarith only[t4,hk,o8,q4,o4,t3,o0,o2,o6,bone,t1,q5,f5,q9,q0,y9,q1,av,cm,bzero,wax3]
          ·linarith only[t4,hk,o8,q4,o4,t3,o0,o2,o6,bone,t1,q5,f4,q9,q0,y9,q1,av,cm,bzero,wax3]
       ·rcases nu with q2|q2
        ·rcases eqn2 with ⟨q0,q5⟩|⟨q0,q5,q9,j4⟩|⟨q0,q5,q9,j4⟩|⟨q0,q5,q9⟩
         ·linarith only[j0,hg,q0]
         ·linarith only[j0,q0,hg]
         ·linarith only[j0,hg,q0]
         ·rcases eqn3 with ⟨f0,f3⟩|⟨f0,f3,f4,f5⟩|⟨f0,f3,f4,f5⟩|⟨f0,f3,f4⟩
          ·linarith only[o0,hk,t4,o4,t3,uv,ie,um,bone,t1,q5,f3,q9,q0,j2,y9,hg,f0,bzero,wax3]
          ·linarith only[o2,hk,t4,o4,t3,uv,ie,f0,bone,t1,q5,f5,q9,q0,j2,o0,hg,y9,bzero,wax3]
          ·linarith only[t4,hk,o8,av,o4,t3,o0,o2,o6,bone,t1,q5,f5,q9,q0,q2,wax0,hg,y9,bzero,wax3]
          ·linarith only[t4,hk,o8,av,o4,t3,o0,o2,o6,bone,t1,q5,f4,q9,q0,q2,wax0,hg,y9,bzero,wax3]
        ·rcases eqn2 with ⟨q0,q5⟩|⟨q0,q5,q9,j4⟩|⟨q0,q5,q9,j4⟩|⟨q0,q5,q9⟩
         ·linarith only[j0,hg,q0]
         ·linarith only[j0,q0,hg]
         ·linarith only[j0,hg,q0]
         ·rcases eqn3 with ⟨f0,f3⟩|⟨f0,f3,f4,f5⟩|⟨f0,f3,f4,f5⟩|⟨f0,f3,f4⟩
          ·linarith only[o0,hk,y9,o4,t3,uv,ie,um,bone,t1,q5,f3,q9,q0,f0,j2,t4,hg,bzero,wax3]
          ·linarith only[o0,hk,y9,o4,t3,uv,ie,um,bone,t1,q5,f5,q9,q0,f0,j2,t4,hg,bzero,wax3]
          ·linarith only[t4,wax0,o0,hk,o4,t3,uv,ie,o2,bone,t1,q5,f5,q9,q0,y9,hg,q2,bzero,wax3]
          ·linarith only[t4,wax0,o0,hk,o4,t3,uv,ie,o2,bone,t1,q5,f4,q9,q0,y9,hg,q2,bzero,wax3]
      ·rcases nu with q1|q1
       ·rcases eqn2 with ⟨q2,q3⟩|⟨q2,q3,q8,j1⟩|⟨q2,q3,q8,j1⟩|⟨q2,q3,q8⟩
        ·rcases eqn3 with ⟨q0,q5⟩|⟨q0,q5,q9,j4⟩|⟨q0,q5,q9,j4⟩|⟨q0,q5,q9⟩
         ·linarith only[hk,o2,wax2,o4,t3,uv,ie,q2,bone,t1,q5,wax1,q3,o0,y9,t4,hg,q4,bzero,wax3]
         ·linarith only[hk,o2,wax2,o4,t3,uv,ie,q2,bone,t1,j4,wax1,q3,o0,y9,t4,hg,q4,bzero,wax3]
         ·linarith only[hk,o2,wax2,o4,t3,uv,ie,q2,bone,t1,j4,wax1,q3,o0,y9,t4,hg,q4,bzero,wax3]
         ·linarith only[hk,o2,o4,t3,uv,ie,q2,bone,t1,q5,q9,q0,q3,o0,y9,t4,hg,q4,bzero,wax3]
        ·rcases eqn3 with ⟨q0,q5⟩|⟨q0,q5,q9,j4⟩|⟨q0,q5,q9,j4⟩|⟨q0,q5,q9⟩
         ·linarith only[hk,o2,j2,wax2,o4,t3,uv,ie,q0,bone,t1,q5,wax1,j1,o0,y9,t4,hg,bzero,wax3]
         ·linarith only[t4,hk,o0,wax2,o4,t3,uv,ie,o2,bone,t1,j4,wax1,j1,q2,y9,hg,q4,bzero,wax3]
         ·linarith only[t4,hk,o0,wax2,o4,t3,uv,ie,o2,bone,t1,j4,wax1,j1,q2,y9,hg,q4,bzero,wax3]
         ·linarith only[t4,hk,o0,o4,t3,uv,ie,o2,bone,t1,q5,q9,q0,j1,q2,y9,hg,q4,bzero,wax3]
        ·rcases eqn3 with ⟨q0,q5⟩|⟨q0,q5,q9,j4⟩|⟨q0,q5,q9,j4⟩|⟨q0,q5,q9⟩
         ·linarith only[hk,o2,j2,wax2,o4,t3,uv,ie,q0,bone,t1,q5,wax1,j1,o0,y9,t4,hg,bzero,wax3]
         ·linarith only[t4,hk,o0,j2,wax2,o4,t3,uv,ie,o2,bone,t1,j4,wax1,j1,q0,y9,hg,bzero,wax3]
         ·linarith only[t4,hk,o8,wax0,o4,t3,o0,o2,o6,bone,t1,j4,q1,xmu,j1,lmu,y9,av,hg,bzero,wax3]
         ·linarith only[t4,hk,o8,q1,o4,t3,o0,o2,o6,bone,t1,q5,q9,q0,j1,wax0,y9,av,hg,bzero,wax3]
        ·rcases eqn3 with ⟨q0,q5⟩|⟨q0,q5,q9,j4⟩|⟨q0,q5,q9,j4⟩|⟨q0,q5,q9⟩
         ·linarith only[hk,o2,j2,o4,t3,uv,ie,q0,bone,t1,q3,q5,q8,q2,o0,y9,t4,hg,bzero,wax3]
         ·linarith only[t4,hk,o0,j2,o4,t3,uv,ie,o2,bone,t1,q3,j4,q8,q2,q0,y9,hg,bzero,wax3]
         ·linarith only[t4,hk,o8,q1,o4,t3,o0,o2,o6,bone,t1,q3,j4,q8,q2,wax0,y9,av,hg,bzero,wax3]
         ·linarith only[t4,hk,o8,q1,o4,t3,o0,o2,o6,bone,t1,q3,q9,q8,q2,wax0,y9,av,hg,bzero,wax3]
       ·rcases eqn2 with ⟨q2,q3⟩|⟨q2,q3,q8,j1⟩|⟨q2,q3,q8,j1⟩|⟨q2,q3,q8⟩
        ·rcases eqn3 with ⟨q0,q5⟩|⟨q0,q5,q9,j4⟩|⟨q0,q5,q9,j4⟩|⟨q0,q5,q9⟩
         ·linarith only[hk,o2,wax2,o4,t3,o0,ie,y9,uv,bone,t1,q5,wax1,q3,q2,t4,hg,q4,bzero,wax3]
         ·linarith only[hk,o2,wax2,o4,t3,o0,ie,y9,uv,bone,t1,j4,wax1,q3,q2,t4,hg,q4,bzero,wax3]
         ·linarith only[hk,o2,wax2,o4,t3,o0,ie,y9,uv,bone,t1,j4,wax1,q3,q2,t4,hg,q4,bzero,wax3]
         ·linarith only[hk,o2,o4,t3,o0,ie,y9,uv,bone,t1,q5,q9,q0,q3,q2,t4,hg,q4,bzero,wax3]
        ·rcases eqn3 with ⟨q0,q5⟩|⟨q0,q5,q9,j4⟩|⟨q0,q5,q9,j4⟩|⟨q0,q5,q9⟩
         ·linarith only[hk,o2,wax2,o4,t3,o0,ie,y9,uv,bone,t1,q5,j2,wax1,j1,q0,t4,hg,bzero,wax3]
         ·linarith only[hk,o2,wax2,o4,t3,o0,ie,y9,uv,bone,t1,j4,wax1,j1,q2,t4,hg,q4,bzero,wax3]
         ·linarith only[hk,o2,wax2,o4,t3,o0,ie,y9,uv,bone,t1,j4,wax1,j1,q2,t4,hg,q4,bzero,wax3]
         ·linarith only[hk,o2,o4,t3,o0,ie,y9,uv,bone,t1,q5,q9,q0,j1,q2,t4,hg,q4,bzero,wax3]
        ·rcases eqn3 with ⟨q0,q5⟩|⟨q0,q5,q9,j4⟩|⟨q0,q5,q9,j4⟩|⟨q0,q5,q9⟩
         ·linarith only[hk,o2,wax2,o4,t3,o0,ie,y9,uv,bone,t1,q5,j2,wax1,j1,q0,t4,hg,bzero,wax3]
         ·linarith only[hk,o2,wax2,o4,t3,o0,ie,y9,uv,bone,t1,j4,j2,wax1,j1,q0,t4,hg,bzero,wax3]
         ·linarith only[hk,o2,wax0,o4,t3,o0,ie,y9,uv,bone,t1,j4,j2,xmu3,j1,lmu3,q1,t4,hg,bzero,wax3]
         ·linarith only[hk,o2,o4,t3,o0,ie,y9,uv,bone,t1,q5,q9,q0,j1,wax0,q1,t4,hg,bzero,wax3]
        ·rcases eqn3 with ⟨q0,q5⟩|⟨q0,q5,q9,j4⟩|⟨q0,q5,q9,j4⟩|⟨q0,q5,q9⟩
         ·linarith only[hk,o2,j2,o4,t3,o0,ie,y9,uv,bone,t1,q3,q5,q8,q2,q0,t4,hg,bzero,wax3]
         ·linarith only[hk,o2,j2,o4,t3,o0,ie,y9,uv,bone,t1,q3,j4,q8,q2,q0,t4,hg,bzero,wax3]
         ·linarith only[hk,o2,o4,t3,o0,ie,y9,uv,bone,t1,q3,j4,q8,q2,wax0,q1,t4,hg,bzero,wax3]
         ·linarith only[hk,o2,o4,t3,o0,ie,y9,uv,bone,t1,q3,q9,q8,q2,wax0,q1,t4,hg,bzero,wax3]
     ·rcases nu2 with q4|q4
      ·rcases nu with q1|q1
       ·rcases eqn2 with ⟨q2,q3⟩|⟨q2,q3,q8,j1⟩|⟨q2,q3,q8,j1⟩|⟨q2,q3,q8⟩
        ·rcases eqn3 with ⟨q0,q5⟩|⟨q0,q5,q9,j4⟩|⟨q0,q5,q9,j4⟩|⟨q0,q5,q9⟩
         ·linarith only[q7,q0,hg]
         ·linarith only[q7,q0,hg]
         ·linarith only[q7,q0,hg]
         ·linarith only[o0,t4,o8,q4,o4,t3,o6,o2,y9,av,bone,t1,q5,q9,q0,q3,q2,hg,hk,bzero,wax3]
        ·rcases eqn3 with ⟨q0,q5⟩|⟨q0,q5,q9,j4⟩|⟨q0,q5,q9,j4⟩|⟨q0,q5,q9⟩
         ·linarith only[q7,q0,hg]
         ·linarith only[q7,q0,hg]
         ·linarith only[q7,q0,hg]
         ·linarith only[o0,t4,o8,q4,o4,t3,o6,o2,y9,av,bone,t1,q5,q9,q0,j1,q2,hg,hk,bzero,wax3]
        ·rcases eqn3 with ⟨q0,q5⟩|⟨q0,q5,q9,j4⟩|⟨q0,q5,q9,j4⟩|⟨q0,q5,q9⟩
         ·linarith only[q7,q0,hg]
         ·linarith only[q7,q0,hg]
         ·linarith only[q7,q0,hg]
         ·linarith only[o0,t4,o8,o4,t3,o6,o2,y9,av,bone,t1,q5,q9,q0,j1,wax0,q1,hg,hk,bzero,wax3]
        ·rcases eqn3 with ⟨q0,q5⟩|⟨q0,q5,q9,j4⟩|⟨q0,q5,q9,j4⟩|⟨q0,q5,q9⟩
         ·linarith only[q7,q0,hg]
         ·linarith only[q7,q0,hg]
         ·linarith only[q7,q0,hg]
         ·linarith only[o0,t4,o8,o4,t3,o6,o2,y9,av,bone,t1,q3,q9,q8,q2,wax0,q1,hg,hk,bzero,wax3]
       ·rcases eqn2 with ⟨q2,q3⟩|⟨q2,q3,q8,j1⟩|⟨q2,q3,q8,j1⟩|⟨q2,q3,q8⟩
        ·rcases eqn3 with ⟨q0,q5⟩|⟨q0,q5,q9,j4⟩|⟨q0,q5,q9,j4⟩|⟨q0,q5,q9⟩
         ·linarith only[q7,q0,hg]
         ·linarith only[q7,q0,hg]
         ·linarith only[q7,q0,hg]
         ·linarith only[t4,o8,q4,o4,t3,o0,o2,o6,bone,t1,q5,q9,q0,q3,y9,q2,av,hg,hk,bzero,wax3]
        ·rcases eqn3 with ⟨q0,q5⟩|⟨q0,q5,q9,j4⟩|⟨q0,q5,q9,j4⟩|⟨q0,q5,q9⟩
         ·linarith only[q7,q0,hg]
         ·linarith only[q7,q0,hg]
         ·linarith only[q7,q0,hg]
         ·linarith only[t4,o8,q4,o4,t3,o0,o2,o6,bone,t1,q5,q9,q0,j1,y9,q2,av,hg,hk,bzero,wax3]
        ·rcases eqn3 with ⟨q0,q5⟩|⟨q0,q5,q9,j4⟩|⟨q0,q5,q9,j4⟩|⟨q0,q5,q9⟩
         ·linarith only[q7,q0,hg]
         ·linarith only[q7,q0,hg]
         ·linarith only[q7,q0,hg]
         ·linarith only[t4,o8,q4,o4,t3,o0,o2,o6,bone,t1,q5,q9,q0,j1,y9,q2,av,hg,hk,bzero,wax3]
        ·rcases eqn3 with ⟨q0,q5⟩|⟨q0,q5,q9,j4⟩|⟨q0,q5,q9,j4⟩|⟨q0,q5,q9⟩
         ·linarith only[q7,q0,hg]
         ·linarith only[q7,q0,hg]
         ·linarith only[q0,q7,hg]
         ·linarith only[t4,o0,q1,o4,t3,uv,ie,o2,bone,t1,q3,q9,q8,q2,y9,wax0,hg,hk,bzero,wax3]
      ·rcases nu with q1|q1
       ·rcases eqn2 with ⟨q2,q3⟩|⟨q2,q3,q8,j1⟩|⟨q2,q3,q8,j1⟩|⟨q2,q3,q8⟩
        ·rcases eqn3 with ⟨q0,q5⟩|⟨q0,q5,q9,j4⟩|⟨q0,q5,q9,j4⟩|⟨q0,q5,q9⟩
         ·linarith only[q7,q0,hg]
         ·linarith only[q7,q0,hg]
         ·linarith only[q7,q0,hg]
         ·linarith only[o2,q4,o4,t3,uv,ie,q2,bone,t1,q5,q9,q0,q3,o0,y9,t4,hg,hk,bzero,wax3]
        ·rcases eqn3 with ⟨q0,q5⟩|⟨q0,q5,q9,j4⟩|⟨q0,q5,q9,j4⟩|⟨q0,q5,q9⟩
         ·linarith only[q7,q0,hg]
         ·linarith only[q7,q0,hg]
         ·linarith only[q7,q0,hg]
         ·linarith only[t4,o0,q4,o4,t3,uv,ie,o2,bone,t1,q5,q9,q0,j1,q2,y9,hg,hk,bzero,wax3]
        ·rcases eqn3 with ⟨q0,q5⟩|⟨q0,q5,q9,j4⟩|⟨q0,q5,q9,j4⟩|⟨q0,q5,q9⟩
         ·linarith only[q7,q0,hg]
         ·linarith only[q7,q0,hg]
         ·linarith only[q7,q0,hg]
         ·linarith only[t4,o8,q1,o4,t3,o0,o2,o6,bone,t1,q5,q9,q0,j1,wax0,y9,av,hg,hk,bzero,wax3]
        ·rcases eqn3 with ⟨q0,q5⟩|⟨q0,q5,q9,j4⟩|⟨q0,q5,q9,j4⟩|⟨q0,q5,q9⟩
         ·linarith only[q7,q0,hg]
         ·linarith only[q7,q0,hg]
         ·linarith only[q0,q7,hg]
         ·linarith only[t4,o8,q1,o4,t3,o0,o2,o6,bone,t1,q3,q9,q8,q2,wax0,y9,av,hg,hk,bzero,wax3]
       ·rcases eqn2 with ⟨q2,q3⟩|⟨q2,q3,q8,j1⟩|⟨q2,q3,q8,j1⟩|⟨q2,q3,q8⟩
        ·rcases eqn3 with ⟨q0,q5⟩|⟨q0,q5,q9,j4⟩|⟨q0,q5,q9,j4⟩|⟨q0,q5,q9⟩
         ·linarith only[q7,q0,hg]
         ·linarith only[q7,q0,hg]
         ·linarith only[q7,q0,hg]
         ·linarith only[o2,hk,o4,t3,o0,ie,y9,uv,bone,t1,q5,q9,q0,q3,q2,t4,hg,q4,bzero,wax3]
        ·rcases eqn3 with ⟨q0,q5⟩|⟨q0,q5,q9,j4⟩|⟨q0,q5,q9,j4⟩|⟨q0,q5,q9⟩
         ·linarith only[q7,q0,hg]
         ·linarith only[q7,q0,hg]
         ·linarith only[q7,q0,hg]
         ·linarith only[o2,hk,o4,t3,o0,ie,y9,uv,bone,t1,q5,q9,q0,j1,q2,t4,hg,q4,bzero,wax3]
        ·rcases eqn3 with ⟨q0,q5⟩|⟨q0,q5,q9,j4⟩|⟨q0,q5,q9,j4⟩|⟨q0,q5,q9⟩
         ·linarith only[q7,q0,hg]
         ·linarith only[q7,q0,hg]
         ·linarith only[q7,q0,hg]
         ·linarith only[o2,hk,o4,t3,o0,ie,y9,uv,bone,t1,q5,q9,q0,j1,wax0,q1,t4,hg,bzero,wax3]
        ·rcases eqn3 with ⟨q0,q5⟩|⟨q0,q5,q9,j4⟩|⟨q0,q5,q9,j4⟩|⟨q0,q5,q9⟩
         ·linarith only[q7,q0,hg]
         ·linarith only[q7,q0,hg]
         ·linarith only[q7,q0,hg]
         ·linarith only[o2,hk,o4,t3,o0,ie,y9,uv,bone,t1,q3,q9,q8,q2,wax0,q1,t4,hg,bzero,wax3]
   ·rcases nu3 with j2|j2
    ·rcases nu2 with q6|q6
     ·rcases nu with q4|q4
      ·rcases eqn2 with ⟨q1,j0⟩|⟨q1,j0,j5,j6⟩|⟨q1,j0,j5,j6⟩|⟨q1,j0,j5⟩
       ·rcases eqn3 with ⟨q2,q3⟩|⟨q2,q3,q8,j1⟩|⟨q2,q3,q8,j1⟩|⟨q2,q3,q8⟩
        ·linarith only[hk,o0,t4,o8,o4,t3,o6,o2,y9,av,bone,t1,wax1,q3,wax0,j0,q1,hg,q6,bzero,wax2]
        ·linarith only[hk,o0,t4,o8,o4,t3,o6,o2,y9,av,bone,t1,wax1,j1,wax0,j0,q1,hg,q6,bzero,wax2]
        ·linarith only[hk,o0,t4,o8,o4,t3,o6,o2,y9,av,bone,t1,wax1,j1,wax0,j0,q1,hg,q6,bzero,wax2]
        ·linarith only[hk,o0,t4,o8,o4,t3,o6,o2,y9,av,bone,t1,wax1,q8,wax0,j0,q1,hg,q6,bzero,wax2]
       ·rcases eqn3 with ⟨q2,q3⟩|⟨q2,q3,q8,j1⟩|⟨q2,q3,q8,j1⟩|⟨q2,q3,q8⟩
        ·linarith only[hk,o0,t4,o8,j2,o4,t3,o6,o2,y9,av,bone,t1,wax1,q3,wax0,j6,q2,hg,bzero,wax2]
        ·linarith only[hk,o0,t4,o8,o4,t3,o6,o2,y9,av,bone,t1,wax1,j1,wax0,j6,q1,hg,q6,bzero,wax2]
        ·linarith only[hk,o0,t4,o8,o4,t3,o6,o2,y9,av,bone,t1,wax1,j1,wax0,j6,q1,hg,q6,bzero,wax2]
        ·linarith only[hk,o0,t4,o8,o4,t3,o6,o2,y9,av,bone,t1,wax1,q8,wax0,j6,q1,hg,q6,bzero,wax2]
       ·rcases eqn3 with ⟨q2,q3⟩|⟨q2,q3,q8,j1⟩|⟨q2,q3,q8,j1⟩|⟨q2,q3,q8⟩
        ·linarith only[hk,o0,t4,o8,j2,o4,t3,o6,o2,y9,av,bone,t1,wax1,q3,wax0,j6,q2,hg,bzero,wax2]
        ·linarith only[hk,o0,t4,o8,j2,o4,t3,o6,o2,y9,av,bone,t1,wax1,j1,wax0,j6,q2,hg,bzero,wax2]
        ·linarith only[hk,o0,t4,o8,o4,t3,o6,o2,y9,av,bone,t1,wax1,j1,wax0,j6,q1,hg,q6,bzero,wax2]
        ·linarith only[hk,o0,t4,o8,o4,t3,o6,o2,y9,av,bone,t1,wax1,q8,wax0,j6,q1,hg,q6,bzero,wax2]
       ·rcases eqn3 with ⟨q2,q3⟩|⟨q2,q3,q8,j1⟩|⟨q2,q3,q8,j1⟩|⟨q2,q3,q8⟩
        ·linarith only[hk,o0,t4,o8,j2,o4,t3,o6,o2,y9,av,bone,t1,wax1,q3,j5,wax0,q2,hg,bzero,wax2]
        ·linarith only[hk,o0,t4,o8,j2,o4,t3,o6,o2,y9,av,bone,t1,wax1,j1,j5,wax0,q2,hg,bzero,wax2]
        ·linarith only[hk,o0,t4,o8,j2,o4,t3,o6,o2,y9,av,bone,t1,wax1,j1,j5,wax0,q2,hg,bzero,wax2]
        ·linarith only[hk,o0,t4,ie,j2,g0x0,t3,o6,uk,y9,av,bone,t1,o7,q8,j5,xmu3,lmu3,cm,bzero,wax2]
      ·rcases eqn2 with ⟨q1,j0⟩|⟨q1,j0,j5,j6⟩|⟨q1,j0,j5,j6⟩|⟨q1,j0,j5⟩
       ·rcases eqn3 with ⟨q2,q3⟩|⟨q2,q3,q8,j1⟩|⟨q2,q3,q8,j1⟩|⟨q2,q3,q8⟩
        ·linarith only[t4,hk,o8,o4,t3,o0,o2,o6,bone,t1,wax1,q3,wax0,j0,y9,q1,av,hg,q6,bzero,wax2]
        ·linarith only[t4,hk,o8,o4,t3,o0,o2,o6,bone,t1,wax1,j1,wax0,j0,y9,q1,av,hg,q6,bzero,wax2]
        ·linarith only[t4,hk,o8,o4,t3,o0,o2,o6,bone,t1,wax1,j1,wax0,j0,y9,q1,av,hg,q6,bzero,wax2]
        ·linarith only[t4,hk,o8,o4,t3,o0,o2,o6,bone,t1,wax1,q8,wax0,j0,y9,q1,av,hg,q6,bzero,wax2]
       ·rcases eqn3 with ⟨q2,q3⟩|⟨q2,q3,q8,j1⟩|⟨q2,q3,q8,j1⟩|⟨q2,q3,q8⟩
        ·linarith only[t4,hk,o8,j2,o4,t3,o0,o2,o6,bone,t1,wax1,q3,wax0,j6,y9,q2,av,hg,bzero,wax2]
        ·linarith only[t4,hk,o8,o4,t3,o0,o2,o6,bone,t1,wax1,j1,wax0,j6,y9,q1,av,hg,q6,bzero,wax2]
        ·linarith only[t4,hk,o8,o4,t3,o0,o2,o6,bone,t1,wax1,j1,wax0,j6,y9,q1,av,hg,q6,bzero,wax2]
        ·linarith only[t4,hk,o8,o4,t3,o0,o2,o6,bone,t1,wax1,q8,wax0,j6,y9,q1,av,hg,q6,bzero,wax2]
       ·rcases eqn3 with ⟨q2,q3⟩|⟨q2,q3,q8,j1⟩|⟨q2,q3,q8,j1⟩|⟨q2,q3,q8⟩
        ·linarith only[t4,hk,o8,j2,o4,t3,o0,o2,o6,bone,t1,wax1,q3,wax0,j6,y9,q2,av,hg,bzero,wax2]
        ·linarith only[t4,hk,o8,j2,o4,t3,o0,o2,o6,bone,t1,wax1,j1,wax0,j6,y9,q2,av,hg,bzero,wax2]
        ·linarith only[t4,hk,o8,o4,t3,o0,o2,o6,bone,t1,wax1,j1,wax0,j6,y9,q1,av,hg,q6,bzero,wax2]
        ·linarith only[t4,hk,o8,o4,t3,o0,o2,o6,bone,t1,wax1,q8,wax0,j6,y9,q1,av,hg,q6,bzero,wax2]
       ·rcases eqn3 with ⟨q2,q3⟩|⟨q2,q3,q8,j1⟩|⟨q2,q3,q8,j1⟩|⟨q2,q3,q8⟩
        ·linarith only[t4,hk,o8,j2,o4,t3,o0,o2,o6,bone,t1,wax1,q3,j5,wax0,y9,q2,av,hg,bzero,wax2]
        ·linarith only[t4,hk,o8,j2,o4,t3,o0,o2,o6,bone,t1,wax1,j1,j5,wax0,y9,q2,av,hg,bzero,wax2]
        ·linarith only[t4,hk,o8,j2,o4,t3,o0,o2,o6,bone,t1,wax1,j1,j5,wax0,y9,q2,av,hg,bzero,wax2]
        ·linarith only[t4,hk,ie,j2,g0x0,t3,o0,uk,o6,bone,t1,o7,q8,j5,xmu3,y9,lmu3,av,cm,bzero,wax2]
     ·rcases nu with q4|q4
      ·rcases eqn2 with ⟨q1,j0⟩|⟨q1,j0,j5,j6⟩|⟨q1,j0,j5,j6⟩|⟨q1,j0,j5⟩
       ·rcases eqn3 with ⟨q2,q3⟩|⟨q2,q3,q8,j1⟩|⟨q2,q3,q8,j1⟩|⟨q2,q3,q8⟩
        ·linarith only[hk,o2,q6,o4,t3,uv,ie,q1,bone,t1,wax1,q3,wax0,j0,y9,t4,hg,o0,bzero,wax2]
        ·linarith only[hk,o2,q6,o4,t3,uv,ie,q1,bone,t1,wax1,j1,wax0,j0,y9,t4,hg,o0,bzero,wax2]
        ·linarith only[hk,o2,q6,o4,t3,uv,ie,q1,bone,t1,wax1,j1,wax0,j0,y9,t4,hg,o0,bzero,wax2]
        ·linarith only[hk,o2,q6,o4,t3,uv,ie,q1,bone,t1,wax1,q8,wax0,j0,y9,t4,hg,o0,bzero,wax2]
       ·rcases eqn3 with ⟨q2,q3⟩|⟨q2,q3,q8,j1⟩|⟨q2,q3,q8,j1⟩|⟨q2,q3,q8⟩
        ·linarith only[t4,hk,o8,j2,o4,t3,o0,o2,o6,bone,t1,wax1,q3,wax0,j6,q2,y9,av,hg,bzero,wax2]
        ·linarith only[t4,hk,o0,q6,o4,t3,uv,ie,o2,bone,t1,wax1,j1,wax0,j6,q1,y9,hg,bzero,wax2]
        ·linarith only[t4,hk,o0,q6,o4,t3,uv,ie,o2,bone,t1,wax1,j1,wax0,j6,q1,y9,hg,bzero,wax2]
        ·linarith only[t4,hk,o0,q6,o4,t3,uv,ie,o2,bone,t1,wax1,q8,wax0,j6,q1,y9,hg,bzero,wax2]
       ·rcases eqn3 with ⟨q2,q3⟩|⟨q2,q3,q8,j1⟩|⟨q2,q3,q8,j1⟩|⟨q2,q3,q8⟩
        ·linarith only[t4,hk,o8,j2,o4,t3,o0,o2,o6,bone,t1,wax1,q3,wax0,j6,q2,y9,av,hg,bzero,wax2]
        ·linarith only[t4,hk,o8,j2,o4,t3,o0,o2,o6,bone,t1,wax1,j1,wax0,j6,q2,y9,av,hg,bzero,wax2]
        ·linarith only[t4,hk,o8,j2,o4,t3,o0,o2,o6,bone,t1,wax1,j1,wax0,j6,q2,y9,av,hg,bzero,wax2]
        ·linarith only[t4,hk,o0,q6,o4,t3,uv,ie,o2,bone,t1,wax1,q8,wax0,j6,q1,y9,hg,bzero,wax2]
       ·rcases eqn3 with ⟨q2,q3⟩|⟨q2,q3,q8,j1⟩|⟨q2,q3,q8,j1⟩|⟨q2,q3,q8⟩
        ·linarith only[t4,hk,o8,j2,o4,t3,o0,o2,o6,bone,t1,wax1,q3,j5,wax0,q2,y9,av,hg,bzero,wax2]
        ·linarith only[t4,hk,o8,j2,o4,t3,o0,o2,o6,bone,t1,wax1,j1,j5,wax0,q2,y9,av,hg,bzero,wax2]
        ·linarith only[t4,hk,o8,j2,o4,t3,o0,o2,o6,bone,t1,wax1,j1,j5,wax0,q2,y9,av,hg,bzero,wax2]
        ·linarith only[t4,hk,ie,j2,g0x0,t3,o0,uk,o6,bone,t1,o7,q8,j5,xmu3,lmu3,y9,av,cm,bzero,wax2]
      ·rcases eqn2 with ⟨q1,j0⟩|⟨q1,j0,j5,j6⟩|⟨q1,j0,j5,j6⟩|⟨q1,j0,j5⟩
       ·rcases eqn3 with ⟨q2,q3⟩|⟨q2,q3,q8,j1⟩|⟨q2,q3,q8,j1⟩|⟨q2,q3,q8⟩
        ·linarith only[hk,o2,q6,o4,t3,uv,ie,q1,bone,t1,wax1,q3,wax0,j0,y9,t4,hg,o0,bzero,wax2]
        ·linarith only[hk,o2,q6,o4,t3,uv,ie,q1,bone,t1,wax1,j1,wax0,j0,y9,t4,hg,o0,bzero,wax2]
        ·linarith only[hk,o2,q6,o4,t3,uv,ie,q1,bone,t1,wax1,j1,wax0,j0,y9,t4,hg,o0,bzero,wax2]
        ·linarith only[hk,o2,q6,o4,t3,uv,ie,q1,bone,t1,wax1,q8,wax0,j0,y9,t4,hg,o0,bzero,wax2]
       ·rcases eqn3 with ⟨q2,q3⟩|⟨q2,q3,q8,j1⟩|⟨q2,q3,q8,j1⟩|⟨q2,q3,q8⟩
        ·linarith only[t4,hk,o8,j2,o4,t3,o0,o2,o6,bone,t1,wax1,q3,wax0,j6,y9,av,hg,q2,bzero,wax2]
        ·linarith only[t4,hk,o0,q6,o4,t3,uv,ie,o2,bone,t1,wax1,j1,wax0,j6,y9,hg,q1,bzero,wax2]
        ·linarith only[t4,hk,o0,q6,o4,t3,uv,ie,o2,bone,t1,wax1,j1,wax0,j6,y9,hg,q1,bzero,wax2]
        ·linarith only[t4,hk,o0,q6,o4,t3,uv,ie,o2,bone,t1,wax1,q8,wax0,j6,y9,hg,q1,bzero,wax2]
       ·rcases eqn3 with ⟨q2,q3⟩|⟨q2,q3,q8,j1⟩|⟨q2,q3,q8,j1⟩|⟨q2,q3,q8⟩
        ·linarith only[t4,hk,o8,j2,o4,t3,o0,o2,o6,bone,t1,wax1,q3,wax0,j6,y9,av,hg,q2,bzero,wax2]
        ·linarith only[t4,hk,o8,j2,o4,t3,o0,o2,o6,bone,t1,wax1,j1,wax0,j6,y9,av,hg,q2,bzero,wax2]
        ·linarith only[t4,hk,o8,j2,o4,t3,o0,o2,o6,bone,t1,wax1,j1,wax0,j6,y9,av,hg,q2,bzero,wax2]
        ·linarith only[t4,hk,o0,q6,o4,t3,uv,ie,o2,bone,t1,wax1,q8,wax0,j6,y9,hg,q1,bzero,wax2]
       ·rcases eqn3 with ⟨q2,q3⟩|⟨q2,q3,q8,j1⟩|⟨q2,q3,q8,j1⟩|⟨q2,q3,q8⟩
        ·linarith only[t4,hk,o8,j2,o4,t3,o0,o2,o6,bone,t1,wax1,q3,j5,wax0,y9,av,hg,q2,bzero,wax2]
        ·linarith only[t4,hk,o8,j2,o4,t3,o0,o2,o6,bone,t1,wax1,j1,j5,wax0,y9,av,hg,q2,bzero,wax2]
        ·linarith only[t4,hk,o8,j2,o4,t3,o0,o2,o6,bone,t1,wax1,j1,j5,wax0,y9,av,hg,q2,bzero,wax2]
        ·linarith only[t4,hk,ie,j2,g0x0,t3,o0,uk,o6,bone,t1,o7,q8,j5,xmu3,y9,av,cm,lmu3,bzero,wax2]
    ·rcases nu2 with q6|q6
     ·rcases nu with q4|q4
      ·rcases eqn2 with ⟨q1,j0⟩|⟨q1,j0,j5,j6⟩|⟨q1,j0,j5,j6⟩|⟨q1,j0,j5⟩
       ·rcases eqn3 with ⟨q2,q3⟩|⟨q2,q3,q8,j1⟩|⟨q2,q3,q8,j1⟩|⟨q2,q3,q8⟩
        ·linarith only[hk,o2,j2,o4,t3,uv,ie,q2,bone,t1,wax1,q3,wax0,j0,o0,t4,hg,y9,bzero,wax2]
        ·linarith only[t4,hk,o8,q6,o4,t3,o0,o2,o6,bone,t1,wax1,j1,wax0,j0,q1,av,hg,y9,bzero,wax2]
        ·linarith only[t4,hk,o8,q6,o4,t3,o0,o2,o6,bone,t1,wax1,j1,wax0,j0,q1,av,hg,y9,bzero,wax2]
        ·linarith only[t4,hk,o8,q6,o4,t3,o0,o2,o6,bone,t1,wax1,q8,wax0,j0,q1,av,hg,y9,bzero,wax2]
       ·rcases eqn3 with ⟨q2,q3⟩|⟨q2,q3,q8,j1⟩|⟨q2,q3,q8,j1⟩|⟨q2,q3,q8⟩
        ·linarith only[hk,o2,j2,o4,t3,uv,ie,q2,bone,t1,wax1,q3,wax0,j6,o0,t4,hg,y9,bzero,wax2]
        ·linarith only[t4,hk,o0,j2,o4,t3,uv,ie,o2,bone,t1,wax1,j1,wax0,j6,q2,hg,y9,bzero,wax2]
        ·linarith only[t4,hk,o8,q6,o4,t3,o0,o2,o6,bone,t1,wax1,j1,wax0,j6,q1,av,hg,y9,bzero,wax2]
        ·linarith only[t4,hk,o8,q6,o4,t3,o0,o2,o6,bone,t1,wax1,q8,wax0,j6,q1,av,hg,y9,bzero,wax2]
       ·rcases eqn3 with ⟨q2,q3⟩|⟨q2,q3,q8,j1⟩|⟨q2,q3,q8,j1⟩|⟨q2,q3,q8⟩
        ·linarith only[hk,o2,j2,o4,t3,uv,ie,q2,bone,t1,wax1,q3,wax0,j6,o0,t4,hg,y9,bzero,wax2]
        ·linarith only[t4,hk,o0,j2,o4,t3,uv,ie,o2,bone,t1,wax1,j1,wax0,j6,q2,hg,y9,bzero,wax2]
        ·linarith only[t4,hk,o8,q6,o4,t3,o0,o2,o6,bone,t1,wax1,j1,wax0,j6,q1,av,hg,y9,bzero,wax2]
        ·linarith only[t4,hk,o8,q6,o4,t3,o0,o2,o6,bone,t1,wax1,q8,wax0,j6,q1,av,hg,y9,bzero,wax2]
       ·rcases eqn3 with ⟨q2,q3⟩|⟨q2,q3,q8,j1⟩|⟨q2,q3,q8,j1⟩|⟨q2,q3,q8⟩
        ·linarith only[hk,o2,j2,o4,t3,uv,ie,q2,bone,t1,wax1,q3,j5,wax0,o0,t4,hg,y9,bzero,wax2]
        ·linarith only[t4,hk,o0,j2,o4,t3,uv,ie,o2,bone,t1,wax1,j1,j5,wax0,q2,hg,y9,bzero,wax2]
        ·linarith only[t4,hk,o0,j2,o4,t3,uv,ie,o2,bone,t1,wax1,j1,j5,wax0,q2,hg,y9,bzero,wax2]
        ·linarith only[t4,hk,ie,q6,g0x0,t3,o0,uk,o6,bone,t1,o7,q8,j5,xmu2,lmu2,av,cm,y9,bzero,wax2]
      ·rcases eqn2 with ⟨q1,j0⟩|⟨q1,j0,j5,j6⟩|⟨q1,j0,j5,j6⟩|⟨q1,j0,j5⟩
       ·rcases eqn3 with ⟨q2,q3⟩|⟨q2,q3,q8,j1⟩|⟨q2,q3,q8,j1⟩|⟨q2,q3,q8⟩
        ·linarith only[hk,o2,j2,o4,t3,uv,ie,q2,bone,t1,wax1,q3,wax0,j0,y9,o0,t4,hg,bzero,wax2]
        ·linarith only[t4,hk,o8,q6,o4,t3,o0,o2,o6,bone,t1,wax1,j1,wax0,j0,y9,q1,av,hg,bzero,wax2]
        ·linarith only[t4,hk,o8,q6,o4,t3,o0,o2,o6,bone,t1,wax1,j1,wax0,j0,y9,q1,av,hg,bzero,wax2]
        ·linarith only[t4,hk,o8,q6,o4,t3,o0,o2,o6,bone,t1,wax1,q8,wax0,j0,y9,q1,av,hg,bzero,wax2]
       ·rcases eqn3 with ⟨q2,q3⟩|⟨q2,q3,q8,j1⟩|⟨q2,q3,q8,j1⟩|⟨q2,q3,q8⟩
        ·linarith only[hk,o2,j2,o4,t3,uv,ie,q2,bone,t1,wax1,q3,wax0,j6,y9,o0,t4,hg,bzero,wax2]
        ·linarith only[t4,hk,o0,j2,o4,t3,uv,ie,o2,bone,t1,wax1,j1,wax0,j6,y9,q2,hg,bzero,wax2]
        ·linarith only[t4,hk,o8,q6,o4,t3,o0,o2,o6,bone,t1,wax1,j1,wax0,j6,y9,q1,av,hg,bzero,wax2]
        ·linarith only[t4,hk,o8,q6,o4,t3,o0,o2,o6,bone,t1,wax1,q8,wax0,j6,y9,q1,av,hg,bzero,wax2]
       ·rcases eqn3 with ⟨q2,q3⟩|⟨q2,q3,q8,j1⟩|⟨q2,q3,q8,j1⟩|⟨q2,q3,q8⟩
        ·linarith only[hk,o2,j2,o4,t3,uv,ie,q2,bone,t1,wax1,q3,wax0,j6,y9,o0,t4,hg,bzero,wax2]
        ·linarith only[t4,hk,o0,j2,o4,t3,uv,ie,o2,bone,t1,wax1,j1,wax0,j6,y9,q2,hg,bzero,wax2]
        ·linarith only[t4,hk,o8,q6,o4,t3,o0,o2,o6,bone,t1,wax1,j1,wax0,j6,y9,q1,av,hg,bzero,wax2]
        ·linarith only[t4,hk,o8,q6,o4,t3,o0,o2,o6,bone,t1,wax1,q8,wax0,j6,y9,q1,av,hg,bzero,wax2]
       ·rcases eqn3 with ⟨q2,q3⟩|⟨q2,q3,q8,j1⟩|⟨q2,q3,q8,j1⟩|⟨q2,q3,q8⟩
        ·linarith only[hk,o2,j2,o4,t3,uv,ie,q2,bone,t1,wax1,q3,j5,wax0,y9,o0,t4,hg,bzero,wax2]
        ·linarith only[t4,hk,o0,j2,o4,t3,uv,ie,o2,bone,t1,wax1,j1,j5,wax0,y9,q2,hg,bzero,wax2]
        ·linarith only[t4,hk,o0,j2,o4,t3,uv,ie,o2,bone,t1,wax1,j1,j5,wax0,y9,q2,hg,bzero,wax2]
        ·linarith only[t4,hk,ie,q6,g0x0,t3,o0,uk,o6,bone,t1,o7,q8,j5,xmu2,y9,lmu2,av,cm,bzero,wax2]
     ·rcases nu with q4|q4
      ·rcases eqn2 with ⟨q1,j0⟩|⟨q1,j0,j5,j6⟩|⟨q1,j0,j5,j6⟩|⟨q1,j0,j5⟩
       ·rcases eqn3 with ⟨q2,q3⟩|⟨q2,q3,q8,j1⟩|⟨q2,q3,q8,j1⟩|⟨q2,q3,q8⟩
        ·linarith only[hk,o2,o4,t3,uv,ie,q1,bone,t1,wax1,q3,wax0,j0,o0,y9,t4,hg,q6,bzero,wax2]
        ·linarith only[hk,o2,o4,t3,uv,ie,q1,bone,t1,wax1,j1,wax0,j0,o0,y9,t4,hg,q6,bzero,wax2]
        ·linarith only[hk,o2,o4,t3,uv,ie,q1,bone,t1,wax1,j1,wax0,j0,o0,y9,t4,hg,q6,bzero,wax2]
        ·linarith only[hk,o2,o4,t3,uv,ie,q1,bone,t1,wax1,q8,wax0,j0,o0,y9,t4,hg,q6,bzero,wax2]
       ·rcases eqn3 with ⟨q2,q3⟩|⟨q2,q3,q8,j1⟩|⟨q2,q3,q8,j1⟩|⟨q2,q3,q8⟩
        ·linarith only[hk,o2,j2,o4,t3,uv,ie,q2,bone,t1,wax1,q3,wax0,j6,o0,y9,t4,hg,bzero,wax2]
        ·linarith only[t4,hk,o0,o4,t3,uv,ie,o2,bone,t1,wax1,j1,wax0,j6,q1,y9,hg,q6,bzero,wax2]
        ·linarith only[t4,hk,o0,o4,t3,uv,ie,o2,bone,t1,wax1,j1,wax0,j6,q1,y9,hg,q6,bzero,wax2]
        ·linarith only[t4,hk,o0,o4,t3,uv,ie,o2,bone,t1,wax1,q8,wax0,j6,q1,y9,hg,q6,bzero,wax2]
       ·rcases eqn3 with ⟨q2,q3⟩|⟨q2,q3,q8,j1⟩|⟨q2,q3,q8,j1⟩|⟨q2,q3,q8⟩
        ·linarith only[hk,o2,j2,o4,t3,uv,ie,q2,bone,t1,wax1,q3,wax0,j6,o0,y9,t4,hg,bzero,wax2]
        ·linarith only[t4,hk,o0,j2,o4,t3,uv,ie,o2,bone,t1,wax1,j1,wax0,j6,q2,y9,hg,bzero,wax2]
        ·linarith only[t4,hk,o0,o4,t3,uv,ie,o2,bone,t1,wax1,j1,wax0,j6,q1,y9,hg,q6,bzero,wax2]
        ·linarith only[t4,hk,o0,o4,t3,uv,ie,o2,bone,t1,wax1,q8,wax0,j6,q1,y9,hg,q6,bzero,wax2]
       ·rcases eqn3 with ⟨q2,q3⟩|⟨q2,q3,q8,j1⟩|⟨q2,q3,q8,j1⟩|⟨q2,q3,q8⟩
        ·linarith only[hk,o2,j2,o4,t3,uv,ie,q2,bone,t1,wax1,q3,j5,wax0,o0,y9,t4,hg,bzero,wax2]
        ·linarith only[t4,hk,o0,j2,o4,t3,uv,ie,o2,bone,t1,wax1,j1,j5,wax0,q2,y9,hg,bzero,wax2]
        ·linarith only[t4,hk,o0,j2,o4,t3,uv,ie,o2,bone,t1,wax1,j1,j5,wax0,q2,y9,hg,bzero,wax2]
        ·linarith only[t4,hk,ie,q4,g0x0,t3,o0,uk,o6,bone,t1,o7,q8,j5,xmu,lmu,y9,av,cm,bzero,wax2]
      ·rcases eqn2 with ⟨q1,j0⟩|⟨q1,j0,j5,j6⟩|⟨q1,j0,j5,j6⟩|⟨q1,j0,j5⟩
       ·rcases eqn3 with ⟨q2,q3⟩|⟨q2,q3,q8,j1⟩|⟨q2,q3,q8,j1⟩|⟨q2,q3,q8⟩
        ·linarith only[hk,o2,o4,t3,o0,ie,y9,uv,bone,t1,wax1,q3,wax0,j0,q1,t4,hg,q6,bzero,wax2]
        ·linarith only[hk,o2,o4,t3,o0,ie,y9,uv,bone,t1,wax1,j1,wax0,j0,q1,t4,hg,q6,bzero,wax2]
        ·linarith only[hk,o2,o4,t3,o0,ie,y9,uv,bone,t1,wax1,j1,wax0,j0,q1,t4,hg,q6,bzero,wax2]
        ·linarith only[hk,o2,o4,t3,o0,ie,y9,uv,bone,t1,wax1,q8,wax0,j0,q1,t4,hg,q6,bzero,wax2]
       ·rcases eqn3 with ⟨q2,q3⟩|⟨q2,q3,q8,j1⟩|⟨q2,q3,q8,j1⟩|⟨q2,q3,q8⟩
        ·linarith only[hk,o2,j2,o4,t3,o0,ie,y9,uv,bone,t1,wax1,q3,wax0,j6,q2,t4,hg,bzero,wax2]
        ·linarith only[hk,o2,o4,t3,o0,ie,y9,uv,bone,t1,wax1,j1,wax0,j6,q1,t4,hg,q6,bzero,wax2]
        ·linarith only[hk,o2,o4,t3,o0,ie,y9,uv,bone,t1,wax1,j1,wax0,j6,q1,t4,hg,q6,bzero,wax2]
        ·linarith only[hk,o2,o4,t3,o0,ie,y9,uv,bone,t1,wax1,q8,wax0,j6,q1,t4,hg,q6,bzero,wax2]
       ·rcases eqn3 with ⟨q2,q3⟩|⟨q2,q3,q8,j1⟩|⟨q2,q3,q8,j1⟩|⟨q2,q3,q8⟩
        ·linarith only[hk,o2,j2,o4,t3,o0,ie,y9,uv,bone,t1,wax1,q3,wax0,j6,q2,t4,hg,bzero,wax2]
        ·linarith only[hk,o2,j2,o4,t3,o0,ie,y9,uv,bone,t1,wax1,j1,wax0,j6,q2,t4,hg,bzero,wax2]
        ·linarith only[hk,o2,o4,t3,o0,ie,y9,uv,bone,t1,wax1,j1,wax0,j6,q1,t4,hg,q6,bzero,wax2]
        ·linarith only[hk,o2,o4,t3,o0,ie,y9,uv,bone,t1,wax1,q8,wax0,j6,q1,t4,hg,q6,bzero,wax2]
       ·rcases eqn3 with ⟨q2,q3⟩|⟨q2,q3,q8,j1⟩|⟨q2,q3,q8,j1⟩|⟨q2,q3,q8⟩
        ·linarith only[hk,o2,j2,o4,t3,o0,ie,y9,uv,bone,t1,wax1,q3,j5,wax0,q2,t4,hg,bzero,wax2]
        ·linarith only[hk,o2,j2,o4,t3,o0,ie,y9,uv,bone,t1,wax1,j1,j5,wax0,q2,t4,hg,bzero,wax2]
        ·linarith only[hk,o2,j2,o4,t3,o0,ie,y9,uv,bone,t1,wax1,j1,j5,wax0,q2,t4,hg,bzero,wax2]
        ·rcases splitGap53 h.modT (by decide) (0) with q0|q0
         ·linarith only[t4,hk,o6,g0x0,t3,o0,ie,y9,ur,q0,t1,wax1,q8,j5,wax0,rv,cm,bzero,wax2]
         ·linarith only[hk,h.q.hs,o0,q0,o6,g0x0,o2,y9,bone,un,t1,wax1,q8,j5,wax0,rv,cm,wax2]
  ·have y2:=rest2 (by omega)
   simp only[TSpec62,psiSpec] at y2
   have y3:=rest3 (by omega)
   simp only[JSpec72,dSpec] at y3
   have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   rcases nu3 with j2|j2
   ·rcases nu2 with q6|q6
    ·rcases nu with q4|q4
     ·linarith only[hk,o0,t4,o8,j2,o2,t3,o6,cm,y9,av,bone,t1,y2,hX,y,hL,lmu3,q4,y3,q6,bzero,g0x0]
     ·linarith only[cm,hk,q4,o8,j2,t4,t3,o0,o2,o6,bone,t1,y,y9,xmu,lmu3,lmu,y2,av,y3,q6,bzero,g0x0]
    ·rcases nu with q4|q4
     ·linarith only[cm,hk,q6,ie,j2,t4,t3,o0,uk,o6,bone,t1,y2,y9,lmu3,o7,y,xmu3,av,y3,q4,bzero,g0x0]
     ·linarith only[cm,hk,q6,ie,j2,t4,t3,o0,uk,o6,bone,t1,y2,y9,o7,y,xmu3,q4,av,y3,lmu3,bzero,g0x0]
   ·rcases nearDiv53 nuq3 with q6|⟨q6,q7⟩
    ·rcases nu2 with q4|q4
     ·rcases nu with q1|q1
      ·linarith only[cm,hk,j2,o8,q4,t4,t3,o0,o2,o6,bone,t1,xmu3,y9,lmu2,y,y2,q1,av,y3,lmu3,bzero,g0x0]
      ·linarith only[cm,hk,j2,o8,q4,t4,t3,o0,o2,o6,bone,t1,y,y9,xmu3,lmu2,lmu3,y2,av,y3,q1,bzero,g0x0]
     ·rcases nu with q1|q1
      ·linarith only[cm,hk,um,j2,ie,q1,t4,t3,o0,o6,bone,t1,y2,y9,lmu,q6,y,xmu,av,y3,q4,bzero,g0x0]
      ·linarith only[hk,o2,j2,ie,t3,o0,cm,y9,uv,bone,t1,y2,q6,xmu3,y,lmu3,q1,t4,y3,q4,bzero,g0x0]
    ·rcases nu2 with q4|q4
     ·rcases nu with q1|q1
      ·linarith only[q6,o0,lmu2,o8,q4,o2,t3,o6,cm,y9,av,bone,t1,t4,xmu2,y,y2,q1,y3,hk,bzero,g0x0]
      ·linarith only[cm,q6,q1,o8,q4,t4,t3,o0,lmu2,o6,bone,t1,o2,y9,xmu2,y,y2,av,y3,hk,bzero,g0x0]
     ·rcases nu with q1|q1
      ·linarith only[cm,o7,q4,uk,q1,t4,t3,o0,lmu,o6,bone,t1,ie,xmu,y9,y,y2,av,y3,hk,bzero,g0x0]
      ·linarith only[t4,q6,o6,xmu3,ie,t3,o0,cm,y9,ur,bone,t1,q7,hk,y2,rv,y,q1,y3,q4,bzero,g0x0]
 ·intro k r e w a H G c b v i p T u z L xT yT yW yJ h lev hb0 high cost restY mainY restJ mainJ jlog
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have hg:=high.hi
  have ie:=high.src
  have hw:r+1≤w:=high.hw
  obtain ⟨lm,la,lb⟩:=h.peak high
  have bzero : 0 ≤ max (T-2) 0 := le_max_right _ _
  have bone : T-2 ≤ max (T-2) 0 := le_max_left _ _
  obtain ⟨rest,hb2,hb3,one,se⟩:=cost
  rcases h.bucket hg with g0x0|⟨g0x0,g0x1⟩|⟨g0x0,g0x1⟩|⟨g0x0,g0x1⟩
  ·have extraJ:=mainJ g0x0
   simp only[Main,JSpec72,dSpec] at extraJ
   have extra:=mainY g0x0
   simp only[Main,TSpec62,psiSpec] at extra
   specialize one g0x0
   simp only[Main,Mode53.spec,gSpec45,pSpec45] at one
   rcases one with ⟨wax0,wax1,wax2,wax3⟩|⟨wax0,wax1,wax2⟩|⟨wax0,wax1,wax2⟩|⟨wax0,wax1⟩|⟨wax0,wax1,wax2,wax3⟩|⟨wax0,wax1,wax2⟩|⟨wax0,wax1,wax2,_⟩|⟨wax0,wax1⟩
   ·linarith only[hw,high.eq,h.b0,h.q.hv.2,h.q.hv.1,h.so,h.q.ha,wax0,hg]
   ·linarith only[h.q.hv.1,h.q.ha,h.q.hv.2,wax0,h.b0,hw,h.so,high.eq,hg]
   ·rcases extra with ⟨j2,j8,f6,f9⟩|⟨j2,j8,f6⟩|⟨j2,j8,f6⟩|⟨j2,j8⟩|⟨j2,j8,f6,f9⟩|⟨j2,j8,f6⟩|⟨j2,j8,f6,_⟩|⟨j2,j8⟩
    ·linarith only[j2,wax0]
    ·linarith only[j2,wax0]
    ·rcases extraJ with ⟨q6,q7,j9,f8⟩|⟨q6,q7,j9⟩|⟨q6,q7,j9⟩|⟨q6,q7⟩|⟨q6,q7,j9,f8⟩|⟨q6,q7,j9⟩|⟨q6,q7,j9,_⟩|⟨q6,q7⟩
     ·linarith only[q6,wax0]
     ·linarith only[q6,wax0]
     ·linarith only[hw,h.q.hv.1,bone,av,ie,h.so,h.q.hc,h.b0,h.q.ha,hg,high.eq,h.pay.pos,h.cz,wax1,h.q.hX,wax2,f6,j9,bzero,wax0]
     ·linarith only[wax0,q6]
     ·linarith only[wax0,q6]
     ·linarith only[wax0,q6]
     ·linarith only[wax0,q6]
     ·linarith only[wax0,q6]
    ·linarith only[wax0,j2]
    ·linarith only[wax0,j2]
    ·linarith only[wax0,j2]
    ·linarith only[wax0,j2]
    ·linarith only[wax0,j2]
   ·rcases extraJ with ⟨j2,j8,f6,f9⟩|⟨j2,j8,f6⟩|⟨j2,j8,f6⟩|⟨j2,j8⟩|⟨j2,j8,f6,f9⟩|⟨j2,j8,f6⟩|⟨j2,j8,f6,_⟩|⟨j2,j8⟩
    ·linarith only[j2,wax0]
    ·linarith only[j2,wax0]
    ·linarith only[j2,wax0]
    ·rcases extra with ⟨q6,q7,j9,f8⟩|⟨q6,q7,j9⟩|⟨q6,q7,j9⟩|⟨q6,q7⟩|⟨q6,q7,j9,f8⟩|⟨q6,q7,j9⟩|⟨q6,q7,j9,_⟩|⟨q6,q7⟩
     ·linarith only[q6,wax0]
     ·linarith only[q6,wax0]
     ·linarith only[q6,wax0]
     ·rcases splitGap53 h.modT (by decide) (0) with q4|q4
      ·rcases splitGap53 h.q.hp (by decide) (57) with q1|q1
       ·rcases step53 k (69) with q2|q2
        ·linarith only[q2,high.eq,h.q.hv.2,h.q.hv.1,h.q.ha,h.so,h.b0,hg,wax0]
        ·linarith only[high.eq,la,h.q.hv.1,h.q.ha,h.pay.pos,h.q.hc,h.b0,q2,hg,q1,av,q4,h.cz,h.q.hL,h.q.hX,wax1,q7,wax0,bzero,j8]
       ·rcases h.uCases with q2|⟨q2,q3,q8,j1,g5⟩
        ·rcases h.highCash64 high with ⟨q0,q5⟩|q0|⟨q0,q5,q9,j4⟩|⟨q0,q5,q9,j4⟩
         ·linarith only[q0,q2,q4]
         ·linarith only[q1,high.eq,h.q.hi,h.q.he.1,g0x0,wax0,h.pay.pos,ie,q4,q2,h.cz,h.q.hL,h.q.hX,wax1,q7,q0,cm,bzero,j8]
         ·linarith only[wax0,q5,h.so,ie,h.q.hc,h.b0,high.eq,hg,h.pay.pos,q2,q4,h.cz,h.q.hL,h.q.hX,wax1,q7,h.q.he.1,h.q.hi,bzero,j8]
         ·linarith only[h.q.hv.2,high.eq,h.so,h.q.he.2,hw,h.b0,q9,hg,h.q.hv.1,wax0]
        ·rcases splitGap53 h.q.hp (by decide) (58) with q0|q0
         ·rcases step53 r (116) with f0|f0
          ·linarith only[h.so,h.q.hv.1,high.eq,q1,q8,ie,h.b0,wax0,f0,hg]
          ·linarith only[hg,h.so,h.q.hv.1,q0,h.pay.pos,h.q.hc,h.b0,wax0,q8,f0,high.eq,q4,h.cz,h.q.hL,h.q.hX,wax1,q7,uv,bzero,j8]
         ·linarith only[q0,cm,h.so,h.q.he.1,g0x0,h.b0,wax0,uv,h.q.hi,h.q.hv.1,q4,h.cz,h.q.hL,h.q.hX,wax1,q7,h.pay.pos,bzero,j8]
      ·rcases splitGap53 h.q.hp (by decide) (57) with q1|q1
       ·linarith only[q4,high.eq,bone,h.b0,h.so,h.q.hc,h.q.ha,h.q.hv.1,hg,h.pay.pos,ie,q1,h.cz,h.q.hL,h.q.hX,wax1,q7,wax0,un,j8]
       ·linarith only[q4,q1,h.q.hi,bone,g0x0,h.b0,wax0,h.pay.pos,ie,h.q.he.1,h.cz,h.q.hL,h.q.hX,wax1,q7,h.so,cm,un,j8]
     ·linarith only[wax0,q6]
     ·linarith only[wax0,q6]
     ·linarith only[wax0,q6]
     ·linarith only[wax0,q6]
    ·linarith only[wax0,j2]
    ·linarith only[wax0,j2]
    ·linarith only[wax0,j2]
    ·linarith only[wax0,j2]
   ·rcases extraJ with ⟨j2,j8,f6,f9⟩|⟨j2,j8,f6⟩|⟨j2,j8,f6⟩|⟨j2,j8⟩|⟨j2,j8,f6,f9⟩|⟨j2,j8,f6⟩|⟨j2,j8,f6,_⟩|⟨j2,j8⟩
    ·linarith only[j2,wax0]
    ·linarith only[j2,wax0]
    ·linarith only[j2,wax0]
    ·linarith only[j2,wax0]
    ·rcases extra with ⟨q6,q7,j9,f8⟩|⟨q6,q7,j9⟩|⟨q6,q7,j9⟩|⟨q6,q7⟩|⟨q6,q7,j9,f8⟩|⟨q6,q7,j9⟩|⟨q6,q7,j9,_⟩|⟨q6,q7⟩
     ·linarith only[q6,wax0]
     ·linarith only[q6,wax0]
     ·linarith only[q6,wax0]
     ·linarith only[q6,wax0]
     ·linarith only[h.b0,high.eq,h.so,h.q.he.1,h.q.hi,h.q.hc,h.q.hv.1,h.pay.pos,f9,av,bone,un,h.cz,wax1,wax2,wax3,f8,hg,bzero,wax0]
     ·linarith only[wax0,q6]
     ·linarith only[wax0,q6]
     ·linarith only[wax0,q6]
    ·linarith only[wax0,j2]
    ·linarith only[wax0,j2]
    ·linarith only[wax0,j2]
   ·rcases extra with ⟨j2,j8,f6,f9⟩|⟨j2,j8,f6⟩|⟨j2,j8,f6⟩|⟨j2,j8⟩|⟨j2,j8,f6,f9⟩|⟨j2,j8,f6⟩|⟨j2,j8,f6,_⟩|⟨j2,j8⟩
    ·linarith only[j2,wax0]
    ·linarith only[j2,wax0]
    ·linarith only[j2,wax0]
    ·linarith only[j2,wax0]
    ·linarith only[j2,wax0]
    ·rcases extraJ with ⟨q6,q7,j9,f8⟩|⟨q6,q7,j9⟩|⟨q6,q7,j9⟩|⟨q6,q7⟩|⟨q6,q7,j9,f8⟩|⟨q6,q7,j9⟩|⟨q6,q7,j9,_⟩|⟨q6,q7⟩
     ·linarith only[q6,wax0]
     ·linarith only[q6,wax0]
     ·linarith only[q6,wax0]
     ·linarith only[q6,wax0]
     ·linarith only[q6,wax0]
     ·rcases splitGap53 h.modT (by decide) (0) with q4|q4
      ·rcases step53 r (89) with q1|q1
       ·linarith only[h.q.hv.1,h.so,q1,h.q.ha,high.eq,h.q.hc,h.b0,h.pay.pos,hg,ie,av,q4,h.cz,h.q.hL,wax1,wax2,f6,j9,bzero,wax0]
       ·rcases h.uCases with q2|⟨q2,q3,q8,j1,g5⟩
        ·rcases h.vCases with q0|⟨q0,q5,q9,j4,y1,y4⟩
         ·rcases step53 k (83) with f0|f0
          ·linarith only[ie,h.pay.pos,h.q.hv.1,f0,g0x0,h.b0,cm,q1,h.so,q2,q4,h.cz,h.q.hL,wax1,wax2,f6,j9,bzero,wax0]
          ·linarith only[h.q.he.1,h.q.hi,q1,q2,g0x0,q0,cm,h.pay.pos,f0,q4,h.cz,h.q.hL,wax1,wax2,f6,j9,bzero,wax0]
         ·linarith only[ie,high.eq,h.q.hi,h.so,q5,h.pay.pos,h.q.hc,q0,h.b0,hg,q2,q4,h.cz,h.q.hL,wax1,wax2,f6,j9,bzero,wax0]
        ·rcases step53 r (91) with q0|q0
         ·linarith only[high.eq,h.so,q8,h.q.hv.1,h.q.hc,q0,ie,hg,h.b0,um,q4,h.cz,h.q.hL,wax1,wax2,f6,h.pay.pos,j9,bzero,wax0]
         ·linarith only[q0,h.q.hv.1,h.so,uv,g0x0,cm,h.q.hi,h.q.he.1,h.b0,q4,h.cz,h.q.hL,wax1,wax2,f6,h.pay.pos,j9,bzero,wax0]
      ·rcases step53 r (89) with q1|q1
       ·linarith only[h.q.hv.1,h.so,bone,h.q.ha,high.eq,h.q.hc,h.b0,h.pay.pos,hg,q4,un,ie,h.cz,h.q.hL,wax1,wax2,f6,j9,q1,wax0]
       ·rcases h.vCases with q2|⟨q2,q3,q8,j1,g5,g9⟩
        ·rcases step53 k (83) with q0|q0
         ·linarith only[ie,q4,bone,q0,g0x0,h.b0,cm,q1,h.so,un,h.pay.pos,h.cz,h.q.hL,wax1,wax2,f6,j9,h.q.hv.1,wax0]
         ·linarith only[bone,h.q.hi,q1,q0,g0x0,q2,cm,q4,un,h.pay.pos,h.cz,h.q.hL,wax1,wax2,f6,j9,h.q.he.1,wax0]
        ·linarith only[q4,un,g5]
     ·linarith only[wax0,q6]
     ·linarith only[wax0,q6]
    ·linarith only[wax0,j2]
    ·linarith only[wax0,j2]
   ·rcases h.mains60 high with ⟨j2,j8⟩|⟨j2,j8,f6,f9⟩|⟨j2,j8,f6,f9⟩|⟨j2,j8,f6,f9,g3⟩|⟨j2,j8,f6,f9,g3⟩
    ·rcases h.cash67 with q6|⟨q6,q7⟩
     ·linarith only[j2,q6]
     ·rcases extra with ⟨q4,j7,f1,f7⟩|⟨q4,j7,f1⟩|⟨q4,j7,f1⟩|⟨q4,j7⟩|⟨q4,j7,f1,f7⟩|⟨q4,j7,f1⟩|⟨q4,j7,f1,_⟩|⟨q4,j7⟩
      ·linarith only[q4,wax0]
      ·linarith only[q4,wax0]
      ·linarith only[q4,wax0]
      ·linarith only[q4,wax0]
      ·linarith only[q4,wax0]
      ·linarith only[q4,wax0]
      ·rcases extraJ with ⟨q1,j0,j5,j6⟩|⟨q1,j0,j5⟩|⟨q1,j0,j5⟩|⟨q1,j0⟩|⟨q1,j0,j5,j6⟩|⟨q1,j0,j5⟩|⟨q1,j0,j5,_⟩|⟨q1,j0⟩
       ·linarith only[q1,wax0]
       ·linarith only[q1,wax0]
       ·linarith only[q1,wax0]
       ·linarith only[q1,wax0]
       ·linarith only[q1,wax0]
       ·linarith only[q1,wax0]
       ·linarith only[j8,cm,high.eq,ie,bone,g0x0,lm,q7,high.w2,h.q.he.1,av,h.cz,wax1,h.q.hX,wax2,f1,j5,h.q.hi,wax0]
       ·linarith only[wax0,q1]
      ·linarith only[wax0,q4]
    ·rcases extra with ⟨q6,q7,j9,f8⟩|⟨q6,q7,j9⟩|⟨q6,q7,j9⟩|⟨q6,q7⟩|⟨q6,q7,j9,f8⟩|⟨q6,q7,j9⟩|⟨q6,q7,j9,_⟩|⟨q6,q7⟩
     ·linarith only[q6,wax0]
     ·linarith only[q6,wax0]
     ·linarith only[q6,wax0]
     ·linarith only[q6,wax0]
     ·linarith only[q6,wax0]
     ·linarith only[q6,wax0]
     ·rcases extraJ with ⟨q4,j7,f1,f7⟩|⟨q4,j7,f1⟩|⟨q4,j7,f1⟩|⟨q4,j7⟩|⟨q4,j7,f1,f7⟩|⟨q4,j7,f1⟩|⟨q4,j7,f1,_⟩|⟨q4,j7⟩
      ·linarith only[q4,wax0]
      ·linarith only[q4,wax0]
      ·linarith only[q4,wax0]
      ·linarith only[q4,wax0]
      ·linarith only[q4,wax0]
      ·linarith only[q4,wax0]
      ·rcases splitGap53 h.q.hp (by decide) (42) with q1|q1
       ·rcases step53 p (373) with q2|q2
        ·linarith only[f9,h.q.hv.1,h.q.hv.2,j8,q2,high.eq,g0x0,h.q.he.2,q1,wax0]
        ·linarith only[av,f6,q1,h.q.ha,high.eq,h.q.hc,hg,q2,h.q.hv.2,j2,h.q.hv.1,h.cz,wax1,h.q.hX,wax2,j9,f1,bzero,wax0]
       ·rcases h.vCases with q2|⟨q2,q3,q8,j1,g5,g9⟩
        ·rcases step53 p (399) with q0|q0
         ·linarith only[f9,high.eq,q2,q0,ie,g0x0,j8,cm,j2,ut,h.cz,wax1,h.q.hX,wax2,j9,q1,f1,bzero,wax0]
         ·linarith only[q2,high.eq,h.q.hi,q1,g0x0,cm,q0,ie,j2,ut,h.cz,wax1,h.q.hX,wax2,j9,j8,f1,bzero,wax0]
        ·linarith only[f9,high.eq,high.w2,q2,h.q.hi,g0x0,ie,cm,uv,j2,h.cz,wax1,h.q.hX,wax2,j9,q3,f1,bzero,wax0]
      ·linarith only[wax0,q4]
     ·linarith only[wax0,q6]
    ·rcases h.vCases with q6|⟨q6,q7,j9,f8,g0,g8⟩
     ·rcases extra with ⟨q4,j7,f1,f7⟩|⟨q4,j7,f1⟩|⟨q4,j7,f1⟩|⟨q4,j7⟩|⟨q4,j7,f1,f7⟩|⟨q4,j7,f1⟩|⟨q4,j7,f1,_⟩|⟨q4,j7⟩
      ·linarith only[q4,wax0]
      ·linarith only[q4,wax0]
      ·linarith only[q4,wax0]
      ·linarith only[q4,wax0]
      ·linarith only[q4,wax0]
      ·linarith only[q4,wax0]
      ·rcases extraJ with ⟨q1,j0,j5,j6⟩|⟨q1,j0,j5⟩|⟨q1,j0,j5⟩|⟨q1,j0⟩|⟨q1,j0,j5,j6⟩|⟨q1,j0,j5⟩|⟨q1,j0,j5,_⟩|⟨q1,j0⟩
       ·linarith only[q1,wax0]
       ·linarith only[q1,wax0]
       ·linarith only[q1,wax0]
       ·linarith only[q1,wax0]
       ·linarith only[q1,wax0]
       ·linarith only[q1,wax0]
       ·linarith only[f9,cm,h.q.ha,lm,g0x0,h.q.hi,j8,q6,j2,ut,h.cz,wax1,h.q.hX,wax2,f1,high.eq,j5,bzero,wax0]
       ·linarith only[wax0,q1]
      ·linarith only[wax0,q4]
     ·linarith only[h.q.hi,f6,high.w2,h.q.he.2,q6,q7]
    ·rcases extra with ⟨q6,q7,j9,f8⟩|⟨q6,q7,j9⟩|⟨q6,q7,j9⟩|⟨q6,q7⟩|⟨q6,q7,j9,f8⟩|⟨q6,q7,j9⟩|⟨q6,q7,j9,_⟩|⟨q6,q7⟩
     ·linarith only[q6,wax0]
     ·linarith only[q6,wax0]
     ·linarith only[q6,wax0]
     ·linarith only[q6,wax0]
     ·linarith only[q6,wax0]
     ·linarith only[q6,wax0]
     ·rcases extraJ with ⟨q4,j7,f1,f7⟩|⟨q4,j7,f1⟩|⟨q4,j7,f1⟩|⟨q4,j7⟩|⟨q4,j7,f1,f7⟩|⟨q4,j7,f1⟩|⟨q4,j7,f1,_⟩|⟨q4,j7⟩
      ·linarith only[q4,wax0]
      ·linarith only[q4,wax0]
      ·linarith only[q4,wax0]
      ·linarith only[q4,wax0]
      ·linarith only[q4,wax0]
      ·linarith only[q4,wax0]
      ·linarith only[f9,h.q.hv.1,cm,high.eq,lm,j8,g0x0,h.q.he.1,j2,ut,h.cz,wax1,h.q.hX,wax2,j9,ie,f1,bzero,wax0]
      ·linarith only[wax0,q4]
     ·linarith only[wax0,q6]
    ·rcases extra with ⟨q6,q7,j9,f8⟩|⟨q6,q7,j9⟩|⟨q6,q7,j9⟩|⟨q6,q7⟩|⟨q6,q7,j9,f8⟩|⟨q6,q7,j9⟩|⟨q6,q7,j9,_⟩|⟨q6,q7⟩
     ·linarith only[q6,wax0]
     ·linarith only[q6,wax0]
     ·linarith only[q6,wax0]
     ·linarith only[q6,wax0]
     ·linarith only[q6,wax0]
     ·linarith only[q6,wax0]
     ·rcases extraJ with ⟨q4,j7,f1,f7⟩|⟨q4,j7,f1⟩|⟨q4,j7,f1⟩|⟨q4,j7⟩|⟨q4,j7,f1,f7⟩|⟨q4,j7,f1⟩|⟨q4,j7,f1,_⟩|⟨q4,j7⟩
      ·linarith only[q4,wax0]
      ·linarith only[q4,wax0]
      ·linarith only[q4,wax0]
      ·linarith only[q4,wax0]
      ·linarith only[q4,wax0]
      ·linarith only[q4,wax0]
      ·linarith only[f9,h.q.he.1,h.q.hv.1,j8,high.eq,g0x0,cm,lm,j2,ut,h.cz,wax1,h.q.hX,wax2,j9,ie,f1,bzero,wax0]
      ·linarith only[wax0,q4]
     ·linarith only[wax0,q6]
   ·rcases se g0x0 wax0 with ⟨eq7,y7⟩|ge8
    ·simp only at y7
     rcases h.mains60 high with ⟨j2,j8⟩|⟨j2,j8,f6,f9⟩|⟨j2,j8,f6,f9⟩|⟨j2,j8,f6,f9,g3⟩|⟨j2,j8,f6,f9,g3⟩
     ·rcases h.cash67 with q6|⟨q6,q7⟩
      ·linarith only[j2,q6]
      ·rcases extra with ⟨q4,j7,f1,f7⟩|⟨q4,j7,f1⟩|⟨q4,j7,f1⟩|⟨q4,j7⟩|⟨q4,j7,f1,f7⟩|⟨q4,j7,f1⟩|⟨q4,j7,f1,_⟩|⟨q4,j7⟩
       ·linarith only[q4,wax0]
       ·linarith only[q4,wax0]
       ·linarith only[q4,wax0]
       ·linarith only[q4,wax0]
       ·linarith only[q4,wax0]
       ·linarith only[q4,wax0]
       ·linarith only[q4,wax0]
       ·rcases extraJ with ⟨q1,j0,j5,j6⟩|⟨q1,j0,j5⟩|⟨q1,j0,j5⟩|⟨q1,j0⟩|⟨q1,j0,j5,j6⟩|⟨q1,j0,j5⟩|⟨q1,j0,j5,_⟩|⟨q1,j0⟩
        ·linarith only[q1,wax0]
        ·linarith only[q1,wax0]
        ·linarith only[q1,wax0]
        ·linarith only[q1,wax0]
        ·linarith only[q1,wax0]
        ·linarith only[q1,wax0]
        ·linarith only[q1,wax0]
        ·linarith only[j8,cm,high.eq,ie,bone,g0x0,lm,q7,high.w2,h.q.he.1,av,h.cz,h.q.hL,h.q.hX,y7,j7,j0,h.q.hi,wax0]
     ·rcases extra with ⟨q6,q7,j9,f8⟩|⟨q6,q7,j9⟩|⟨q6,q7,j9⟩|⟨q6,q7⟩|⟨q6,q7,j9,f8⟩|⟨q6,q7,j9⟩|⟨q6,q7,j9,_⟩|⟨q6,q7⟩
      ·linarith only[q6,wax0]
      ·linarith only[q6,wax0]
      ·linarith only[q6,wax0]
      ·linarith only[q6,wax0]
      ·linarith only[q6,wax0]
      ·linarith only[q6,wax0]
      ·linarith only[q6,wax0]
      ·rcases extraJ with ⟨q4,j7,f1,f7⟩|⟨q4,j7,f1⟩|⟨q4,j7,f1⟩|⟨q4,j7⟩|⟨q4,j7,f1,f7⟩|⟨q4,j7,f1⟩|⟨q4,j7,f1,_⟩|⟨q4,j7⟩
       ·linarith only[q4,wax0]
       ·linarith only[q4,wax0]
       ·linarith only[q4,wax0]
       ·linarith only[q4,wax0]
       ·linarith only[q4,wax0]
       ·linarith only[q4,wax0]
       ·linarith only[q4,wax0]
       ·linarith only[f9,high.eq,h.q.hv.1,j8,lm,h.q.he.1,g0x0,cm,j2,ut,h.cz,h.q.hL,h.q.hX,y7,q7,high.w2,j7,bzero,wax0]
     ·rcases h.vCases with q6|⟨q6,q7,j9,f8,g0,g8⟩
      ·rcases extra with ⟨q4,j7,f1,f7⟩|⟨q4,j7,f1⟩|⟨q4,j7,f1⟩|⟨q4,j7⟩|⟨q4,j7,f1,f7⟩|⟨q4,j7,f1⟩|⟨q4,j7,f1,_⟩|⟨q4,j7⟩
       ·linarith only[q4,wax0]
       ·linarith only[q4,wax0]
       ·linarith only[q4,wax0]
       ·linarith only[q4,wax0]
       ·linarith only[q4,wax0]
       ·linarith only[q4,wax0]
       ·linarith only[q4,wax0]
       ·rcases extraJ with ⟨q1,j0,j5,j6⟩|⟨q1,j0,j5⟩|⟨q1,j0,j5⟩|⟨q1,j0⟩|⟨q1,j0,j5,j6⟩|⟨q1,j0,j5⟩|⟨q1,j0,j5,_⟩|⟨q1,j0⟩
        ·linarith only[q1,wax0]
        ·linarith only[q1,wax0]
        ·linarith only[q1,wax0]
        ·linarith only[q1,wax0]
        ·linarith only[q1,wax0]
        ·linarith only[q1,wax0]
        ·linarith only[q1,wax0]
        ·linarith only[f9,cm,h.q.ha,lm,g0x0,h.q.hi,j8,q6,j2,ut,h.cz,h.q.hL,h.q.hX,y7,j7,high.eq,j0,bzero,wax0]
      ·linarith only[h.q.hi,f6,high.w2,h.q.he.2,q6,q7]
     ·rcases extra with ⟨q6,q7,j9,f8⟩|⟨q6,q7,j9⟩|⟨q6,q7,j9⟩|⟨q6,q7⟩|⟨q6,q7,j9,f8⟩|⟨q6,q7,j9⟩|⟨q6,q7,j9,_⟩|⟨q6,q7⟩
      ·linarith only[q6,wax0]
      ·linarith only[q6,wax0]
      ·linarith only[q6,wax0]
      ·linarith only[q6,wax0]
      ·linarith only[q6,wax0]
      ·linarith only[q6,wax0]
      ·linarith only[q6,wax0]
      ·rcases extraJ with ⟨q4,j7,f1,f7⟩|⟨q4,j7,f1⟩|⟨q4,j7,f1⟩|⟨q4,j7⟩|⟨q4,j7,f1,f7⟩|⟨q4,j7,f1⟩|⟨q4,j7,f1,_⟩|⟨q4,j7⟩
       ·linarith only[q4,wax0]
       ·linarith only[q4,wax0]
       ·linarith only[q4,wax0]
       ·linarith only[q4,wax0]
       ·linarith only[q4,wax0]
       ·linarith only[q4,wax0]
       ·linarith only[q4,wax0]
       ·linarith only[f9,h.q.hv.1,h.q.he.1,high.eq,lm,g0x0,j8,cm,j2,ut,h.cz,h.q.hL,h.q.hX,y7,q7,ie,j7,bzero,wax0]
     ·rcases extra with ⟨q6,q7,j9,f8⟩|⟨q6,q7,j9⟩|⟨q6,q7,j9⟩|⟨q6,q7⟩|⟨q6,q7,j9,f8⟩|⟨q6,q7,j9⟩|⟨q6,q7,j9,_⟩|⟨q6,q7⟩
      ·linarith only[q6,wax0]
      ·linarith only[q6,wax0]
      ·linarith only[q6,wax0]
      ·linarith only[q6,wax0]
      ·linarith only[q6,wax0]
      ·linarith only[q6,wax0]
      ·linarith only[q6,wax0]
      ·rcases extraJ with ⟨q4,j7,f1,f7⟩|⟨q4,j7,f1⟩|⟨q4,j7,f1⟩|⟨q4,j7⟩|⟨q4,j7,f1,f7⟩|⟨q4,j7,f1⟩|⟨q4,j7,f1,_⟩|⟨q4,j7⟩
       ·linarith only[q4,wax0]
       ·linarith only[q4,wax0]
       ·linarith only[q4,wax0]
       ·linarith only[q4,wax0]
       ·linarith only[q4,wax0]
       ·linarith only[q4,wax0]
       ·linarith only[q4,wax0]
       ·linarith only[f9,h.q.hv.1,cm,j8,h.q.he.1,g0x0,high.eq,lm,j2,ut,h.cz,h.q.hL,h.q.hX,y7,q7,ie,j7,bzero,wax0]
    ·rcases h.mains60 high with ⟨j2,j8⟩|⟨j2,j8,f6,f9⟩|⟨j2,j8,f6,f9⟩|⟨j2,j8,f6,f9,g3⟩|⟨j2,j8,f6,f9,g3⟩
     ·rcases h.cash67 with q6|⟨q6,q7⟩
      ·linarith only[j2,q6]
      ·rcases extra with ⟨q4,j7,f1,f7⟩|⟨q4,j7,f1⟩|⟨q4,j7,f1⟩|⟨q4,j7⟩|⟨q4,j7,f1,f7⟩|⟨q4,j7,f1⟩|⟨q4,j7,f1,_⟩|⟨q4,j7⟩
       ·linarith only[q4,ge8]
       ·linarith only[q4,ge8]
       ·linarith only[q4,ge8]
       ·linarith only[q4,ge8]
       ·linarith only[q4,ge8]
       ·linarith only[q4,ge8]
       ·linarith only[q4,ge8]
       ·rcases extraJ with ⟨q1,j0,j5,j6⟩|⟨q1,j0,j5⟩|⟨q1,j0,j5⟩|⟨q1,j0⟩|⟨q1,j0,j5,j6⟩|⟨q1,j0,j5⟩|⟨q1,j0,j5,_⟩|⟨q1,j0⟩
        ·linarith only[q1,ge8]
        ·linarith only[q1,ge8]
        ·linarith only[q1,ge8]
        ·linarith only[q1,ge8]
        ·linarith only[q1,ge8]
        ·linarith only[q1,ge8]
        ·linarith only[q1,ge8]
        ·linarith only[j8,cm,h.q.he.1,ie,high.eq,g0x0,bone,q7,high.w2,lm,av,h.cz,h.q.hL,h.q.hX,wax1,j7,j0,h.q.hi,ge8]
     ·rcases extra with ⟨q6,q7,j9,f8⟩|⟨q6,q7,j9⟩|⟨q6,q7,j9⟩|⟨q6,q7⟩|⟨q6,q7,j9,f8⟩|⟨q6,q7,j9⟩|⟨q6,q7,j9,_⟩|⟨q6,q7⟩
      ·linarith only[q6,ge8]
      ·linarith only[q6,ge8]
      ·linarith only[q6,ge8]
      ·linarith only[q6,ge8]
      ·linarith only[q6,ge8]
      ·linarith only[q6,ge8]
      ·linarith only[q6,ge8]
      ·rcases extraJ with ⟨q4,j7,f1,f7⟩|⟨q4,j7,f1⟩|⟨q4,j7,f1⟩|⟨q4,j7⟩|⟨q4,j7,f1,f7⟩|⟨q4,j7,f1⟩|⟨q4,j7,f1,_⟩|⟨q4,j7⟩
       ·linarith only[q4,ge8]
       ·linarith only[q4,ge8]
       ·linarith only[q4,ge8]
       ·linarith only[q4,ge8]
       ·linarith only[q4,ge8]
       ·linarith only[q4,ge8]
       ·linarith only[q4,ge8]
       ·linarith only[f9,high.eq,j8,lm,h.q.he.1,g0x0,cm,h.q.hv.1,high.w2,j2,ut,h.cz,h.q.hL,h.q.hX,wax1,q7,j7,bzero,ge8]
     ·rcases h.vCases with q6|⟨q6,q7,j9,f8,g0,g8⟩
      ·rcases extra with ⟨q4,j7,f1,f7⟩|⟨q4,j7,f1⟩|⟨q4,j7,f1⟩|⟨q4,j7⟩|⟨q4,j7,f1,f7⟩|⟨q4,j7,f1⟩|⟨q4,j7,f1,_⟩|⟨q4,j7⟩
       ·linarith only[q4,ge8]
       ·linarith only[q4,ge8]
       ·linarith only[q4,ge8]
       ·linarith only[q4,ge8]
       ·linarith only[q4,ge8]
       ·linarith only[q4,ge8]
       ·linarith only[q4,ge8]
       ·rcases extraJ with ⟨q1,j0,j5,j6⟩|⟨q1,j0,j5⟩|⟨q1,j0,j5⟩|⟨q1,j0⟩|⟨q1,j0,j5,j6⟩|⟨q1,j0,j5⟩|⟨q1,j0,j5,_⟩|⟨q1,j0⟩
        ·linarith only[q1,ge8]
        ·linarith only[q1,ge8]
        ·linarith only[q1,ge8]
        ·linarith only[q1,ge8]
        ·linarith only[q1,ge8]
        ·linarith only[q1,ge8]
        ·linarith only[q1,ge8]
        ·linarith only[f9,h.q.hi,cm,h.q.ha,g0x0,lm,j8,q6,j2,ut,h.cz,h.q.hL,h.q.hX,wax1,j7,high.eq,j0,bzero,ge8]
      ·linarith only[high.w2,f6,h.q.hi,h.q.he.2,q6,q7]
     ·rcases extra with ⟨q6,q7,j9,f8⟩|⟨q6,q7,j9⟩|⟨q6,q7,j9⟩|⟨q6,q7⟩|⟨q6,q7,j9,f8⟩|⟨q6,q7,j9⟩|⟨q6,q7,j9,_⟩|⟨q6,q7⟩
      ·linarith only[q6,ge8]
      ·linarith only[q6,ge8]
      ·linarith only[q6,ge8]
      ·linarith only[q6,ge8]
      ·linarith only[q6,ge8]
      ·linarith only[q6,ge8]
      ·linarith only[q6,ge8]
      ·rcases extraJ with ⟨q4,j7,f1,f7⟩|⟨q4,j7,f1⟩|⟨q4,j7,f1⟩|⟨q4,j7⟩|⟨q4,j7,f1,f7⟩|⟨q4,j7,f1⟩|⟨q4,j7,f1,_⟩|⟨q4,j7⟩
       ·linarith only[q4,ge8]
       ·linarith only[q4,ge8]
       ·linarith only[q4,ge8]
       ·linarith only[q4,ge8]
       ·linarith only[q4,ge8]
       ·linarith only[q4,ge8]
       ·linarith only[q4,ge8]
       ·linarith only[f9,lm,h.q.he.1,high.eq,j8,g0x0,h.q.hv.1,cm,j2,ut,h.cz,h.q.hL,h.q.hX,wax1,q7,ie,j7,bzero,ge8]
     ·rcases extra with ⟨q6,q7,j9,f8⟩|⟨q6,q7,j9⟩|⟨q6,q7,j9⟩|⟨q6,q7⟩|⟨q6,q7,j9,f8⟩|⟨q6,q7,j9⟩|⟨q6,q7,j9,_⟩|⟨q6,q7⟩
      ·linarith only[q6,ge8]
      ·linarith only[q6,ge8]
      ·linarith only[q6,ge8]
      ·linarith only[q6,ge8]
      ·linarith only[q6,ge8]
      ·linarith only[q6,ge8]
      ·linarith only[q6,ge8]
      ·rcases extraJ with ⟨q4,j7,f1,f7⟩|⟨q4,j7,f1⟩|⟨q4,j7,f1⟩|⟨q4,j7⟩|⟨q4,j7,f1,f7⟩|⟨q4,j7,f1⟩|⟨q4,j7,f1,_⟩|⟨q4,j7⟩
       ·linarith only[q4,ge8]
       ·linarith only[q4,ge8]
       ·linarith only[q4,ge8]
       ·linarith only[q4,ge8]
       ·linarith only[q4,ge8]
       ·linarith only[q4,ge8]
       ·linarith only[q4,ge8]
       ·linarith only[f9,h.q.hv.1,cm,j8,h.q.he.1,g0x0,high.eq,lm,j2,ut,h.cz,h.q.hL,h.q.hX,wax1,q7,ie,j7,bzero,ge8]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   have y3:=restJ (by omega)
   simp only[JSpec72,dSpec] at y3
   have y2:=restY (by omega)
   simp only[TSpec62,psiSpec] at y2
   rcases hb2 g0x0 with j2|⟨j2,j8⟩|j2
   ·linarith only[h.q.hv.1,high.eq,h.q.he.1,g0x1,h.q.ha,j2,h.b0,h.q.hi,h.so,h.pay.pos,av,bone,h.cz,h.q.hL,h.q.hX,y,y2,y3,bzero,g0x0]
   ·linarith only[h.so,h.q.hi,av,g0x1,high.eq,h.q.he.1,h.b0,h.pay.pos,g0x0,h.q.hv.1,bone,un,h.cz,j8,h.q.hX,y,y2,y3,bzero,j2]
   ·rcases h.mains60 high with ⟨q6,q7⟩|⟨q6,q7,j9,f8⟩|⟨q6,q7,j9,f8⟩|⟨q6,q7,j9,f8,g0⟩|⟨q6,q7,j9,f8,g0⟩
    ·linarith only[q7,g0x1,h.q.hv.1,h.pay.floor,h.q.he.1,lm,high.w2,ie,g0x0,bone,av,h.cz,h.q.hL,h.q.hX,y,y2,y3,high.eq,j2]
    ·linarith only[f8,h.q.he.1,h.q.hv.1,g0x1,lm,high.eq,q7,g0x0,q6,ut,h.cz,h.q.hL,h.q.hX,y,y2,high.w2,y3,bzero,j2]
    ·linarith only[f8,g0x1,g0x0,high.w5,high.w2,h.q.hi,ie,lm,q6,ut,h.cz,h.q.hL,h.q.hX,y,y2,high.eq,y3,bzero,j2]
    ·linarith only[f8,lm,h.q.hv.1,high.eq,q7,g0x0,g0x1,ie,h.q.he.1,q6,ut,h.cz,h.q.hL,h.q.hX,y,y2,y3,bzero,j2]
    ·linarith only[f8,g0x1,h.q.he.1,q7,ie,high.eq,g0x0,h.q.hv.1,lm,q6,ut,h.cz,h.q.hL,h.q.hX,y,y2,y3,bzero,j2]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   have y3:=restJ (by omega)
   simp only[JSpec72,dSpec] at y3
   have y2:=restY (by omega)
   simp only[TSpec62,psiSpec] at y2
   rcases hb3 g0x0 with j2|⟨j2,j8,f6⟩|j2
   ·linarith only[h.q.hv.1,g0x1,h.q.he.1,j2,h.q.ha,high.eq,h.b0,h.q.hi,h.so,h.pay.pos,av,bone,h.cz,h.q.hL,h.q.hX,y,y2,y3,bzero,g0x0]
   ·rcases splitGap53 h.modT (by decide) (0) with q6|q6
    ·linarith only[h.pay.pos,g0x1,h.q.hi,av,h.q.he.1,high.eq,high.w2,h.b0,h.q.hv.1,g0x0,q6,h.so,h.cz,j8,f6,y,y2,y3,bzero,j2]
    ·linarith only[q6,g0x1,h.q.hi,av,h.q.he.1,high.eq,high.w2,h.b0,bone,h.so,un,h.pay.pos,h.cz,j8,f6,y,y2,y3,h.q.hv.1,g0x0]
   ·linarith only[j2,g0x0,h.q.hv.1,lm,ie,high.eq,h.pay.floor,h.q.he.1,cm,high.w2,av,bone,h.cz,h.q.hL,h.q.hX,y,y2,y3,bzero]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   have y3:=restJ (by omega)
   simp only[JSpec72,dSpec] at y3
   have y2:=restY (by omega)
   simp only[TSpec62,psiSpec] at y2
   linarith only[h.q.hi,high.eq,h.q.he.1,h.q.ha,g0x1,lm,h.b0,ie,h.so,h.pay.pos,av,bone,h.cz,h.q.hL,h.q.hX,y,y2,y3,bzero,g0x0]
end ProximityPrize.SubmissionBinaryLower.B6430Wall1R.Point39
