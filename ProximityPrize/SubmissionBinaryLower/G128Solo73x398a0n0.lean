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
theorem G128Solo73x398a0n0:Rules53 .g 128 ⟨303488856887373598110081999797379607785566208,303488856887373598110081999797379607785566208,-332994717973646031259673305333235958542496256,-14019345778968587444217415865550108300478104,180516704765791603074054068532168087571726232,-166497358986823015629836652666617979271248128,-14019345778968587444217415865550108300478104,0,33414598861862890066504135867614514935827532,349855210022944564488011194210868158975027712,8430246024649266614168944438816100216265728,12501671661553741967602809650744330434348608,-90455414318574207991056233351179523253837222,0,9088858995324990568400893223098608045661488,4021596139060876812319702542412646060424607,4670576657787957253388172536838572543324161⟩:=by
 constructor
 ·intro k r e w a H c b v i p T u z L xT yT h lev hb0 hz cost
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have y1:=h.pay.pole.1;have y3:=h.pay.floor;have y5:=h.q.he.1;have y8:=h.q.hv.1;have y9:=h.q.hv.2;have o0:=h.q.hc;have o1:=h.q.hL;have o2:=h.q.hi;have o3:=h.q.hr;have o5:=h.q.hX;have o6:=h.oddLimit;have o7:=h.limit
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ez,ezr,erz,kz,kwz,az,ar⟩:=h.noG hz
  change Zero45 _ _ _ _ _ at cost
  rcases cost with ⟨q3,q2,f3,g1⟩|⟨q3,q2⟩|⟨q3,q2⟩|⟨q3,q2⟩|⟨q3,q2⟩
  ·linarith only[ezr,o0,q3,o2,h.pay.pos,y1,un,q2,f3,g1]
  ·rcases h.fix with q0|⟨q0,j1,j6⟩
   ·rcases h.noGPay with q4|⟨q4,q7⟩|q4
    ·linarith only[hz.hw,y5,az,q4,h.b0,y8,y9,h.so,q3]
    ·linarith only[q4,q0]
    ·rcases h.zeros60 with ⟨q9,j4⟩|⟨q9,j4⟩|⟨q9,j4,f0,j0⟩|⟨q9,j4,f0,j0⟩|⟨q9,j4,f0,j0⟩|⟨q9,j4,f0,j0⟩|⟨q9,j4,f0,j0⟩
     ·linarith only[q9,q0]
     ·linarith only[q4,o7,ez,ezr,y9,o0,j4,y1,ut,o1,o5,q2,o2,q3]
     ·rcases h.zero67plus with q6|q6|q6|q6|⟨q6,j2⟩|q6|q6|q6
      ·linarith only[q6,q0]
      ·linarith only[q6,j4]
      ·linarith only[j0,ezr,y5,erz,o0,hz.hw,o2,o3,ut,o1,o5,q2,q6,q3]
      ·rcases step53 r (21) with q1|q1
       ·rcases splitGap53 h.q.hp (by decide) (10) with q5|q5
        ·linarith only[q6,y5,o0,hz.hw,q5,erz,q0,ut,o1,o5,q2,o7,q3]
        ·linarith only[y5,q5,q1]
       ·linarith only[q6,y3,q1,o0,erz,q4,y5,q0,ut,o1,o5,q2,y9,q3]
      ·linarith only[ut,o0,y1,o7,j2,ezr,erz,o1,o5,q2,y5,q3]
      ·linarith only[q6,q0,j0,ezr,f0,o0,erz,y5,ut,o1,o5,q2,q3]
      ·linarith only[q6,y1,o0,y5,erz,ezr,ut,o1,o5,q2,o7,q3]
      ·linarith only[q6,erz,o7,y8,o0,y5,y1,ut,o1,o5,q2,ezr,q3]
     ·rcases h.vCases with q6|⟨q6,j2,f7,f8,f9,g0⟩
      ·rcases h.zero67 with q1|q1|q1|⟨q1,j9⟩|q1|q1|q1
       ·linarith only[q1,q0]
       ·linarith only[j4,q1]
       ·rcases h.zero67plus with q5|q5|q5|q5|⟨q5,f4⟩|q5|q5|q5
        ·linarith only[q0,q5]
        ·linarith only[j4,q5]
        ·linarith only[o3,ut,y5,erz,o0,o2,q1,q0,y8,o1,o5,q2,q5,q3]
        ·linarith only[q5,y8,o2,j0,erz,o0,o7,q0,ut,o1,o5,q2,y5,q3]
        ·linarith only[o3,f4,erz,o0,q6,o7,q0,ut,o1,o5,q2,y5,q3]
        ·linarith only[q5,f0,y5,ezr,o0,q6,erz,q0,ut,o1,o5,q2,q3]
        ·linarith only[q5,erz,y5,o7,o0,o3,q6,q0,ut,o1,o5,q2,q3]
        ·linarith only[q5,y5,o7,o0,o3,erz,q0,ut,o1,o5,q2,q6,q3]
       ·linarith only[o7,j9,erz,o0,ezr,y5,y1,ut,o1,o5,q2,q3]
       ·linarith only[j0,q1,y5,o3,o0,ezr,av,erz,y1,ut,o1,o5,q2,q3]
       ·linarith only[q1,erz,y5,o0,ezr,o7,y1,ut,o1,o5,q2,q3]
       ·linarith only[q1,erz,o7,y5,o0,ezr,o3,q0,ut,o1,o5,q2,q3]
      ·obtain ⟨ve,vr,vw,_⟩:=hz.hv q6
       rcases h.zero67 with q1|q1|q1|⟨q1,j9⟩|q1|q1|q1
       ·linarith only[q1,q0]
       ·linarith only[q1,j4]
       ·linarith only[j0,vr,o2,y9,o0,ez,q1,uv,ut,o1,o5,q2,j2,q3]
       ·linarith only[j0,j9,ez,vr,o0,o2,y9,uv,ut,o1,o5,q2,j2,q3]
       ·linarith only[j0,q1,ez,vr,o0,o2,y9,uv,ut,o1,o5,q2,j2,q3]
       ·linarith only[q1,vr,ez,y9,o0,o2,j0,uv,ut,o1,o5,q2,j2,q3]
       ·linarith only[q1,vr,j0,ez,o0,o2,y9,uv,ut,o1,o5,q2,j2,q3]
     ·linarith only[j0,q0,ez,f0,o0,erz,y5,uv,ut,o1,o5,q2,av,q3]
     ·rcases h.vCases with q6|⟨q6,j2,f7,f8,f9,g0⟩
      ·rcases h.zero67 with q1|q1|q1|⟨q1,j9⟩|q1|q1|q1
       ·linarith only[q1,q0]
       ·linarith only[q1,j4]
       ·rcases h.zero67plus with q5|q5|q5|q5|⟨q5,f4⟩|q5|q5|q5
        ·linarith only[q0,q5]
        ·linarith only[q5,j4]
        ·linarith only[o3,o2,q0,y5,o0,hz.hw,q1,ut,erz,o1,o5,q2,q5,q3]
        ·linarith only[j0,q5,o2,y8,y5,o0,o7,q0,ut,o1,o5,q2,erz,q3]
        ·linarith only[ezr,f4,y5,o0,o7,erz,y1,ut,o1,o5,q2,q3]
        ·linarith only[j0,q5,y5,o3,q6,o0,erz,o2,q0,ut,o1,o5,q2,q3]
        ·linarith only[q5,o3,q6,o7,y5,o0,erz,q0,ut,o1,o5,q2,q3]
        ·linarith only[q5,erz,o7,y5,o0,o3,q0,ut,o1,o5,q2,q6,q3]
       ·linarith only[j9,erz,y5,o0,o7,ezr,y1,ut,o1,o5,q2,q3]
       ·linarith only[j0,q1,y5,q6,o3,o0,erz,o2,q0,ut,o1,o5,q2,q3]
       ·linarith only[q1,q6,o3,o0,erz,o7,q0,ut,o1,o5,q2,y5,q3]
       ·linarith only[q1,ezr,o3,o0,erz,o7,q0,ut,o1,o5,q2,y5,q3]
      ·obtain ⟨ve,vr,vw,_⟩:=hz.hv q6
       rcases h.zero67 with q1|q1|q1|⟨q1,j9⟩|q1|q1|q1
       ·linarith only[q1,q0]
       ·linarith only[q1,j4]
       ·linarith only[j0,o2,q6,ezr,o0,vr,q1,y5,y1,o1,o5,q2,j2,q3]
       ·linarith only[j0,j9,vr,ez,o0,o2,y5,uv,ut,o1,o5,q2,j2,q3]
       ·linarith only[j0,q1,ez,vr,o0,o2,y9,uv,ut,o1,o5,q2,j2,q3]
       ·linarith only[q1,vr,ez,y9,o0,o2,j0,uv,ut,o1,o5,q2,j2,q3]
       ·linarith only[q1,vr,ez,y9,o0,o2,j0,uv,ut,o1,o5,q2,j2,q3]
     ·rcases h.vCases with q6|⟨q6,j2,f7,f8,f9,g0⟩
      ·rcases h.zero67 with q1|q1|q1|⟨q1,j9⟩|q1|q1|q1
       ·linarith only[q1,q0]
       ·linarith only[q1,j4]
       ·rcases h.zero67plus with q5|q5|q5|q5|⟨q5,f4⟩|q5|q5|q5
        ·linarith only[q5,q0]
        ·linarith only[q5,j4]
        ·linarith only[o3,o2,q0,hz.hw,o0,q5,q1,ut,y5,o1,o5,q2,erz,q3]
        ·linarith only[j0,q5,y8,y5,o0,o7,q0,ut,o1,o5,q2,erz,q3]
        ·linarith only[f4,ut,o0,y5,erz,ezr,o7,y1,o1,o5,q2,q3]
        ·linarith only[j0,q5,y5,erz,q6,o0,o3,q0,ut,o1,o5,q2,q3]
        ·linarith only[q5,o3,y5,o0,q6,erz,q0,ut,o1,o5,q2,o7,q3]
        ·linarith only[q5,o3,y5,q6,o0,erz,q0,ut,o1,o5,q2,o7,q3]
       ·linarith only[j9,ut,y5,o0,ezr,erz,o7,y1,o1,o5,q2,q3]
       ·linarith only[j0,q1,y5,ezr,o0,erz,o3,q0,ut,o1,o5,q2,q3]
       ·linarith only[q1,o3,y5,q6,o0,erz,q0,ut,o1,o5,q2,o7,q3]
       ·linarith only[q1,o3,o7,ezr,o0,erz,q0,ut,o1,o5,q2,y5,q3]
      ·obtain ⟨ve,vr,vw,_⟩:=hz.hv q6
       rcases h.zero67 with q1|q1|q1|⟨q1,j9⟩|q1|q1|q1
       ·linarith only[q1,q0]
       ·linarith only[q1,j4]
       ·linarith only[j0,o2,y5,ezr,o0,vr,q1,y1,un,o1,o5,q2,j2,q3]
       ·linarith only[j0,j9,vr,ez,o0,o2,y5,uv,ut,o1,o5,q2,j2,q3]
       ·linarith only[j0,q1,ez,vr,o0,o2,y9,uv,ut,o1,o5,q2,j2,q3]
       ·linarith only[q1,y9,ez,vr,o0,o2,j0,uv,ut,o1,o5,q2,j2,q3]
       ·linarith only[q1,y9,ez,vr,o0,o2,j0,uv,ut,o1,o5,q2,j2,q3]
   ·rcases h.cash67 with q4|⟨q4,q7⟩
    ·linarith only[q0,q4]
    ·linarith only[y3,hz.hw,o3,ur,o6,o0,erz,q7,y5,av,o1,o5,q2,yn,q3]
  ·rcases h.noGPay with q0|⟨q0,j1⟩|q0
   ·linarith only[h.so,hz.hw,y5,az,q0,h.b0,y8,y9,q3]
   ·rcases h.cash67 with q4|⟨q4,q7⟩
    ·linarith only[q0,q4]
    ·linarith only[y3,hz.hw,o3,ur,o6,o0,erz,q7,y5,av,o1,o5,q2,yn,q3]
   ·rcases h.zeros60 with ⟨q4,q7⟩|⟨q4,q7⟩|⟨q4,q7,j8,j5⟩|⟨q4,q7,j8,j5⟩|⟨q4,q7,j8,j5⟩|⟨q4,q7,j8,j5⟩|⟨q4,q7,j8,j5⟩
    ·linarith only[q7,hz.hw,ez,az,o3,o0,y9,q0,erz,o1,o5,q2,ezr,q3]
    ·linarith only[q0,o7,ez,ezr,y9,o0,q7,y1,ut,o1,o5,q2,o2,q3]
    ·linarith only[j5,erz,y5,y9,o0,hz.hw,o7,q4,ut,o1,o5,q2,q0,q3]
    ·linarith only[j5,ezr,ez,q0,o0,o2,y9,y1,un,o1,o5,q2,o7,q3]
    ·linarith only[j5,q4,ez,j8,o0,erz,y5,uv,ut,o1,o5,q2,av,q3]
    ·linarith only[j5,q0,ez,o2,o0,ezr,y9,y1,ut,o1,o5,q2,o7,q3]
    ·linarith only[j5,q0,ez,o2,o0,ezr,y9,y1,ut,o1,o5,q2,o7,q3]
  ·rcases h.noGPay with q0|⟨q0,j1⟩|q0
   ·linarith only[h.so,hz.hw,y5,az,q0,h.b0,y8,y9,q3]
   ·rcases h.cash67 with q4|⟨q4,q7⟩
    ·linarith only[q0,q4]
    ·linarith only[y3,hz.hw,o3,ur,o6,o0,erz,q7,y5,av,o1,o5,q2,yn,q3]
   ·rcases h.zeros60 with ⟨q4,q7⟩|⟨q4,q7⟩|⟨q4,q7,j8,j5⟩|⟨q4,q7,j8,j5⟩|⟨q4,q7,j8,j5⟩|⟨q4,q7,j8,j5⟩|⟨q4,q7,j8,j5⟩
    ·linarith only[q7,hz.hw,ez,az,o3,o0,y9,q0,erz,o1,o5,q2,ezr,q3]
    ·linarith only[q0,o7,ez,ezr,y9,o0,q7,y1,ut,o1,o5,q2,o2,q3]
    ·linarith only[j5,erz,y5,y9,o0,hz.hw,o7,q4,ut,o1,o5,q2,q0,q3]
    ·linarith only[j5,ezr,ez,q0,o0,o2,y9,y1,un,o1,o5,q2,o7,q3]
    ·linarith only[j5,q4,ez,j8,o0,erz,y5,uv,ut,o1,o5,q2,av,q3]
    ·linarith only[j5,q0,ez,o2,o0,ezr,y9,y1,ut,o1,o5,q2,o7,q3]
    ·linarith only[j5,q0,ez,o2,o0,ezr,y9,y1,ut,o1,o5,q2,o7,q3]
  ·linarith only[ez,kwz,y9,o0,o2,h.pay.pos,uv,ut,o1,o5,q2,q3]
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hb0 hg ie hw hf hp cost
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have y3:=h.pay.floor;have y4:=h.pay.pos;have y5:=h.q.he.1;have y6:=h.q.he.2;have y8:=h.q.hv.1;have y9:=h.q.hv.2;have o0:=h.q.hc;have o1:=h.q.hL;have o2:=h.q.hi;have o5:=h.q.hX
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ef,gr,her,lf⟩:=h.outside hg hw hf
  obtain ⟨cost,more⟩:=cost
  rcases cost with ⟨q3,q2⟩|⟨q3,q2⟩|⟨q3,q2,f3⟩|⟨q3,q2,f3⟩|⟨q3,q2⟩
  ·rcases h.fix with q0|⟨q0,j1,j6⟩
   ·rcases hf with q4|q4
    ·rcases splitGap53 h.q.hp (by decide) (127) with q9|q9
     ·rcases step53 p (5069) with q6|q6
      ·rcases step53 w (-1286) with q1|q1
       ·linarith only[y8,h.q.ha,y3,q6,ie,y9,h.q.hK,q1]
       ·rcases splitMultiple53 hb0 (by decide) (-49) with q5|q5
        ·linarith only[y6,h.q.hK,y8,q9,y9,q1,q5]
        ·linarith only[y3,q4,y8,h.q.hK,q9,o0,av,y9,q5,q0,ut,o1,o5,q2,hg]
      ·rcases step53 w (-1286) with q1|q1
       ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (0) with q5|q5
        ·rcases step53 p (5073) with f1|f1
         ·linarith only[h.q.hK,q9,lf,y9,f1,y8,q1,q0,uk,y6]
         ·rcases splitMultiple53 hb0 (by decide) (-49) with j7|j7
          ·linarith only[lf,ie,y9,ut,q9,q4,o0,cm,q0,uk,o1,o5,q2,j7]
          ·linarith only[q9,q4,ie,lf,ut,y9,o0,j7,hg,q1,q0,o1,o5,q2]
        ·rcases step53 p (5074) with f1|f1
         ·rcases splitMultiple53 hb0 (by decide) (-49) with j7|j7
          ·linarith only[f1,y6,q5,h.q.hK,ya,q9,y8,y3,y9,j7]
          ·linarith only[y8,lf,j7,y9,q1,q0,ut,f1]
         ·rcases splitMultiple53 hb0 (by decide) (-49) with j7|j7
          ·linarith only[lf,ie,ut,o0,q9,q4,cm,q0,uk,o1,o5,q2,y9,j7]
          ·linarith only[q9,q4,ie,lf,j7,y9,o0,hg,q1,q0,ut,o1,o5,q2]
       ·rcases splitMultiple53 hb0 (by decide) (-49) with q5|q5
        ·linarith only[y6,y8,q9,q1,h.q.hK,y9,q5]
        ·linarith only[q4,y6,q5,q9,o0,y9,hg,q0,ut,o1,o5,q2,q6]
     ·rcases h.bucket hg with q6|⟨q6,j2⟩|⟨q6,j2⟩|⟨q6,j2⟩
      ·rcases splitMultiple53 hb0 (by decide) (-49) with q1|q1
       ·linarith only[cm,y3,y6,q0,ie,q6,av,o2,lf,uk,ut,o1,o5,q2,q1]
       ·linarith only[av,cm,q0,q6,ie,y3,o2,q1,h.q.hK,ut,o1,o5,q2,q9]
      ·linarith only[uk,q6,j2,h.q.hK,y3,q4,ie,av,y9,lf,uv,q0,o1,o5,q2]
      ·linarith only[av,j2,y6,h.q.hK,ie,q4,y3,uk,lf,uv,q0,o1,o5,q2,q6]
      ·linarith only[av,y6,h.q.hK,ie,j2,q4,y3,uk,lf,uv,q0,o1,o5,q2,q6]
    ·linarith only[q3,q4,ie,h.so,o2,o0,h.b0,y5,av,y4,h.pay.pole.1,un,o1,o5,q2,hg]
   ·rcases hf with q4|q4
    ·linarith only[ie,q4,j6,um,j1,y3,o0,av,y5,y4,o1,o5,q2,uk,hg]
    ·linarith only[y5,q4,h.so,q3,j1,q0,o0,h.b0,av,o2,y4,un,o1,o5,q2,hg]
  ·rcases hf with q0|q0
   ·linarith only[q3,y9,o2,o0,ie,q0,y4,uv,ut,o1,o5,q2,hg]
   ·linarith only[h.so,q3,ie,y5,o2,o0,h.b0,av,q0,y4,h.pay.pole.1,un,o1,o5,q2,hg]
  ·linarith only[y4,ie,her,gr,uv,cm,o2,ut,o1,o5,f3,um,q3]
  ·linarith only[hw,y3,ie,uv,her,gr,ut,cm,av,o2,o1,o5,f3,um,q3]
  ·linarith only[hw,y3,ie,uv,her,gr,av,cm,o2,ut,o1,o5,q2,um,q3]
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hg ie hk hs hv hL hX cost
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have y1:=h.pay.pole.1;have y4:=h.pay.pos;have y5:=h.q.he.1;have o0:=h.q.hc;have o2:=h.q.hi
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have rv:2*v≤r:=by have :=h.q.hv;have :=h.q.hr;by_cases t:v=1<;>[have :=hv t;skip]<;>omega
  obtain ⟨M,nu,lmu,xmu,nuq,rest,eqn⟩:=cost
  rcases h.step hg with q8|q8
  ·specialize eqn q8
   simp only[Mode53.spec,gSpec45,pSpec45] at eqn
   rcases eqn with ⟨wax0,wax1⟩|⟨wax0,wax1,wax2,wax3⟩|⟨wax0,wax1,wax2,wax3⟩|⟨wax0,wax1,wax2⟩
   ·rcases nu with q0|q0
    ·linarith only[hk,y5,h.so,o2,q0,o0,h.b0,ie,av,y4,y1,un,wax0,hX,wax1,lmu,hg]
    ·linarith only[hk,h.q.hv.2,o2,q0,o0,ie,y4,uv,ut,wax0,hX,wax1,lmu,hg]
   ·rcases nu with q0|q0
    ·linarith only[hk,y5,h.so,o2,q0,o0,h.b0,ie,av,y4,y1,un,wax3,wax0,hg,xmu,wax1]
    ·linarith only[hk,h.q.hv.2,o2,q0,o0,ie,y4,uv,ut,wax3,wax0,hg,xmu,wax1]
   ·rcases nu with q0|q0
    ·linarith only[hk,y5,h.so,o2,wax0,o0,h.b0,ie,av,y4,y1,un,hg,q0,xmu,lmu,wax3]
    ·linarith only[hk,h.q.hv.2,o2,wax0,o0,ie,y4,uv,ut,hg,q0,xmu,lmu,wax3]
   ·linarith only[ur,re,hk,ie,q8,o2,y4,ue,ut,wax1,cm,wax0,wax2]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   rcases nu with q0|q0
   ·linarith only[hk,y5,h.so,o2,q0,av,h.b0,ie,cm,y4,y1,un,y,hX,xmu,lmu,q8]
   ·linarith only[hk,o2,q0,ie,cm,y4,ur,ut,y,rv,xmu,lmu,uv,q8]
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hb0 high cost
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have y1:=h.pay.pole.1;have y3:=h.pay.floor;have y4:=h.pay.pos;have y5:=h.q.he.1;have y8:=h.q.hv.1;have o0:=h.q.hc;have o1:=h.q.hL;have o2:=h.q.hi;have o4:=h.q.ha;have o5:=h.q.hX;have t0:=h.b0;have t1:=h.so
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have hg:=high.hi
  have ie:=high.src
  have hw:r+1≤w:=high.hw
  obtain ⟨lm,la,lb⟩:=h.peak high
  obtain ⟨rest,hb2,hb3,one,se⟩:=cost
  rcases h.bucket hg with q8|⟨q8,f5⟩|⟨q8,f5⟩|⟨q8,f5⟩
  ·specialize one q8
   simp only[Main,Mode53.spec,gSpec45,pSpec45] at one
   rcases one with ⟨wax0,wax1,wax2,wax3⟩|⟨wax0,wax1,wax2⟩|⟨wax0,wax1,wax2⟩|⟨wax0,wax1⟩|⟨wax0,wax1,wax2,wax3⟩|⟨wax0,wax1,wax2⟩|⟨wax0,wax1,wax2,_⟩|⟨wax0,wax1⟩
   ·linarith only[hw,high.eq,t0,h.q.hv.2,y8,t1,o4,wax0,hg]
   ·linarith only[y8,o4,h.q.hv.2,wax0,t0,hw,t1,high.eq,hg]
   ·linarith only[hw,y8,ut,av,ie,t1,o0,t0,o4,hg,high.eq,y4,wax1,o5,wax2,wax0]
   ·linarith only[ie,high.eq,t1,y5,o2,o0,t0,av,hg,y4,y1,un,o1,o5,wax1,wax0]
   ·linarith only[t0,high.eq,t1,y5,o2,o0,ie,y4,hg,av,y1,un,wax1,wax2,wax3,wax0]
   ·rcases step53 r (89) with q0|q0
    ·linarith only[y8,t1,q0,o4,high.eq,o0,t0,y4,hg,ie,av,ut,o1,wax1,wax2,wax0]
    ·rcases h.vCases with q4|⟨q4,q7,j8,j5,g2,g3⟩
     ·rcases h.uCases with q9|⟨q9,j4,f0,j0,g4⟩
      ·linarith only[y5,o2,q0,q9,q8,q4,cm,y4,ut,o1,wax1,wax2,wax0]
      ·linarith only[o2,high.eq,t1,f0,t0,o0,q4,hg,y4,j4,um,o1,wax1,wax2,y5,wax0]
     ·linarith only[ie,high.eq,o2,t1,q7,y4,o0,av,t0,hg,q4,ut,o1,wax1,wax2,wax0]
   ·rcases h.mains60 high with ⟨q0,j1⟩|⟨q0,j1,j6,j3⟩|⟨q0,j1,j6,j3⟩|⟨q0,j1,j6,j3,f6⟩|⟨q0,j1,j6,j3,f6⟩
    ·rcases h.cash67 with q4|⟨q4,q7⟩
     ·linarith only[q0,q4]
     ·rcases splitGap53 h.q.hp (by decide) (42) with q9|q9
      ·linarith only[y8,o4,h.q.he.2,high.w2,lm,o0,y3,q7,h.q.hv.2,q9,av,wax1,o5,wax2,wax0]
      ·rcases h.uCases with q6|⟨q6,j2,f7,f8,f9⟩
       ·rcases splitGap53 h.modT (by decide) (42) with q1|q1
        ·rcases step53 k (106) with q5|q5
         ·linarith only[y8,cm,high.eq,q5,ie,q9,q8,lm,q7,q1,q6,wax1,o5,wax2,wax0]
         ·linarith only[q1,o2,ie,q9,high.eq,q8,high.w2,q7,q5,q6,wax1,o5,wax2,wax0,cm]
        ·rcases step53 k (106) with q5|q5
         ·linarith only[q5,q9,y8,cm,lm,q8,ie,q7,q6,y3,wax1,o5,wax2,high.eq,wax0]
         ·rcases h.vCases with f1|⟨f1,g6,g7,g8,g5,g9⟩
          ·rcases step53 T (174) with j7|j7
           ·rcases splitGap53 h.modT (by decide) (43) with f2|f2
            ·linarith only[q5,f2,cm,y5,q9,f1,q8,high.eq,q7,q6,wax1,o5,wax2,o2,wax0]
            ·linarith only[j7,f2,un]
           ·rcases splitGap53 h.modT (by decide) (43) with f2|f2
            ·linarith only[q6,f2,j7]
            ·linarith only[q5,q6,cm,q9,y5,o2,q8,f1,y3,f2,wax1,o5,wax2,high.eq,wax0]
          ·linarith only[g5,q1,un]
       ·rcases splitGap53 h.q.hp (by decide) (43) with q1|q1
        ·linarith only[high.eq,cm,f7,ie,q1,q8,y3,q7,lm,q6,wax1,o5,wax2,uv,wax0]
        ·linarith only[y3,cm,high.eq,high.w5,o2,q8,ie,q7,uv,y5,wax1,o5,wax2,q1,wax0]
    ·rcases splitGap53 h.q.hp (by decide) (42) with q4|q4
     ·linarith only[j3,av,lm,j1,high.eq,o0,hg,h.q.he.2,y1,un,wax1,o5,wax2,q4,wax0]
     ·rcases h.vCases with q9|⟨q9,j4,f0,j0,g4,y0⟩
      ·rcases step53 p (399) with q6|q6
       ·linarith only[j3,high.eq,q9,q6,ie,q8,j1,cm,q0,ut,wax1,o5,wax2,q4,wax0]
       ·linarith only[y5,o2,q4,q8,cm,q6,ie,q0,ut,wax1,o5,wax2,wax0]
      ·linarith only[j3,high.eq,high.w2,q9,o2,q8,ie,cm,uv,ut,wax1,o5,wax2,j4,wax0]
    ·rcases h.vCases with q4|⟨q4,q7,j8,j5,g2,g3⟩
     ·linarith only[j3,cm,high.w5,lm,q8,o2,j1,q4,q0,ut,wax1,o5,wax2,high.eq,wax0]
     ·linarith only[o2,j6,high.w2,h.q.he.2,q4,q7]
    ·linarith only[j3,y8,cm,high.eq,lm,j1,q8,y5,q0,ut,wax1,o5,wax2,ie,wax0]
    ·linarith only[j3,y5,y8,j1,high.eq,q8,cm,lm,q0,ut,wax1,o5,wax2,ie,wax0]
   ·rcases se q8 wax0 with ⟨eq7,y7⟩|ge8
    ·simp only at y7
     rcases h.mains60 high with ⟨q0,j1⟩|⟨q0,j1,j6,j3⟩|⟨q0,j1,j6,j3⟩|⟨q0,j1,j6,j3,f6⟩|⟨q0,j1,j6,j3,f6⟩
     ·rcases h.cash67 with q4|⟨q4,q7⟩
      ·linarith only[q0,q4]
      ·linarith only[y3,cm,high.eq,ie,o2,q8,lm,q7,high.w2,y5,av,o1,o5,y7,wax0]
     ·linarith only[j3,high.eq,o2,j1,y5,q8,cm,y8,q0,ut,o1,o5,y7,high.w2,wax0]
     ·linarith only[j3,o2,cm,high.w5,high.w2,q8,ie,q0,uv,ut,o1,o5,y7,high.eq,wax0]
     ·linarith only[j3,y8,y5,high.eq,lm,q8,j1,cm,q0,ut,o1,o5,y7,ie,wax0]
     ·linarith only[j3,y8,cm,j1,y5,q8,high.eq,lm,q0,ut,o1,o5,y7,ie,wax0]
    ·rcases h.mains60 high with ⟨q0,j1⟩|⟨q0,j1,j6,j3⟩|⟨q0,j1,j6,j3⟩|⟨q0,j1,j6,j3,f6⟩|⟨q0,j1,j6,j3,f6⟩
     ·rcases h.cash67 with q4|⟨q4,q7⟩
      ·linarith only[q0,q4]
      ·linarith only[y3,cm,y5,ie,high.eq,q8,o2,q7,high.w2,lm,av,o1,o5,wax1,ge8]
     ·linarith only[j3,high.eq,y8,j1,y5,q8,cm,o2,high.w2,q0,ut,o1,o5,wax1,ge8]
     ·linarith only[j3,ie,cm,high.w5,o2,q8,high.w2,q0,uv,ut,o1,o5,wax1,high.eq,ge8]
     ·linarith only[j3,lm,y5,high.eq,j1,q8,y8,cm,q0,ut,o1,o5,wax1,ie,ge8]
     ·linarith only[j3,y8,cm,j1,y5,q8,high.eq,lm,q0,ut,o1,o5,wax1,ie,ge8]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   linarith only[av,high.eq,y5,f5,high.w2,o4,o2,y3,y4,ie,ut,o1,o5,y,q8]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   linarith only[av,f5,y5,high.w2,o4,high.eq,o2,y3,y4,ie,ut,o1,o5,y,q8]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   linarith only[av,high.eq,y5,high.w2,f5,o4,o2,y3,y4,ie,ut,o1,o5,y,q8]
