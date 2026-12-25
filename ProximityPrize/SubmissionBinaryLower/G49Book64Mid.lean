import ProximityPrize.SubmissionBinaryLower.G49Envelope
import ProximityPrize.SubmissionBinaryLower.Sphere51Row13
import ProximityPrize.SubmissionBinaryLower.GroupOfG45128Mid
import ProximityPrize.SubmissionBinaryLower.G4864MidK3
import ProximityPrize.SubmissionBinaryLower.G4964MidK4
import ProximityPrize.SubmissionBinaryLower.BlockG50128MidU0
set_option linter.all false






set_option Elab.async false
namespace ProximityPrize.SubmissionBinaryLower.B6430Wall1R
set_option maxHeartbeats 11500000
set_option maxRecDepth 5000
open Point39
theorem Point39.validNet4964MidK0:Valid49 64 gSpec45 ⟨10486,14217,6791,7491,17965,909,693,0,0,0,29724,54243,23424,25391,525⟩ 117:=by
 constructor
 ·intro K r w e v i a H c L xT yT b z q range b0 bi so src hz hsp mod16 hw gap hn hv3 cost ρ n0 n1
  have qn50:=q
  rcases q with ⟨hH,hc,hL,hX,he,hi,hv,hr,ha,hK,hs,hv1,he1,hp⟩
  simp only[Weight.localPrice]
  norm_num[Range43] at range
  unfold Point39.Zero45 at cost
  clear hsp
  have zlo:64≤H:=by clear * - range;omega
  obtain ⟨vre,vrw,vk,vw⟩:=numZero50 qn50 hw gap hn hv3
  clear qn50
  have pos:10486*(K-r+w)≤10486*K+14217*r-6791*w-17965*e-29724*v+54243*i-23424*b:=by
   linarith
  have neg: -14217*(K-r+w)-17965≤10486*K+14217*r-6791*w-17965*e-29724*v+54243*i-23424*b:=by
   by_cases vv:v=1
   ·have:=hv3 vv
    linarith
   by_cases ii:i=1
   ·have:=src ii
    linarith
   have ii0:=show i=0 by omega
   have vv0:=show v=0 by omega
   linarith
  rcases cost with h|h|h|h|h
  all_goals linarith
 ·intro K r w G e v i a H c L xT yT b z q range b0 bi so src sv hz evenH hG hstep hw hcase parity hY
  have qn50:=q
  rcases q with ⟨hH,hc,hL,hX,he,hi,hv,hr,ha,hK,hs,hv1,he1,hp⟩
  simp only[Weight.localPrice]
  norm_num[Range43] at range
  clear hstep
  unfold Point39.Far45 at hY
  obtain ⟨va,residual,rG,re⟩:=numFar50 qn50 b0 bi so evenH hG hw hcase
  clear qn50
  have lo:64≤H:=by clear * - range;omega
  have hiH:H≤64:=by clear * - range;omega
  rcases hY with hY|hY|hY|hY|hY<;>rcases hcase with h|h
  ·first | linarith | omega
  ·first | linarith | omega
  ·first | linarith | omega
  ·have hR:11*H+6*v-6*i+2*b+8*v≤10*r:=by linarith
   have hW:6*w≤4*r+H+6*i-2*b-8*v:=by linarith
   have hvv:v+i≤ e:=by
    clear * - src sv hi he hv
    by_cases vv:v=1
    ·have:=sv vv;omega
    by_cases ii:i=1
    ·have:=src ii;omega
    omega
   have rd:70≤ r:=by omega
   rcases (show r=70∨r=71∨r=72∨73≤ r by omega) with rr|rr|rr|rr
   all_goals
    by_cases ii:i=1
    ·by_cases bb:b=1<;>omega
    by_cases vv:v=1
    ·omega
    by_cases ee:e=1
    all_goals
     first | linarith | omega
  ·first | linarith | omega
  ·rcases parity with pa|pa|pa<;>first | linarith | omega
  all_goals first | linarith | omega
 ·intro K r w G e v i a H c L xT yT b z q range b0 bi so src hz hG hkw hs3 hv3 hL0 hX0 hN
  have qn50:=q
  rcases q with ⟨hH,hc,hL,hX,he,hi,hv,hr,ha,hK,hs,hv1,he1,hp⟩
  simp only[Weight.localPrice]
  norm_num[Range43] at range
  simp only[Near,gSpec45] at hN
  obtain ⟨M,hM,hML,hMX,hhi,hY0,hY1⟩:=hN
  obtain ⟨hre,hir,hrv,hw1⟩:=numNear50 qn50 src hs3 hv3
  clear qn50
  have lo:64≤H:=by clear * - range;omega
  have hiH:H≤64:=by clear * - range;omega
  have hf:0≤10486*K+14217*r-6791*w+7426*e-29724*v+54243*i-23424*b:=by
   clear * - hkw he hi hv hr hs3 b0 bi hp hre hrv hw1 src hv3
   by_cases sm:r≤1
   ·by_cases rr:r=1
    ·have:=hw1 rr
     omega
    omega
   by_cases odd:e=1
   ·have ge:3≤ r:=by omega
    by_cases vv:v=1
    ·have nop:i=0∧b=0:=by omega
     by_cases sm3:r=3
     ·have wd:w≤0:=by omega
      linarith
     have ge5:5≤ r:=by omega
     linarith
    have vv0:v=0:=by omega
    linarith
   have even:e=0:=by omega
   first | linarith | omega
  rcases hG with h|h|h
  ·have hd:=hY1 h
   clear hY0 hY1 hhi
   rcases hd with u|u|u|u
   ·rcases hM with hm|hm<;>first | linarith | omega
   ·rcases hM with hm|hm<;>first | linarith | omega
   ·have wr:3*w≤2*r+3*i-4*v-b:=by linarith
    have ve:i+v≤ e:=by
     have vp:=hv3.2
     clear * - hi hv he vp src
     by_cases h:v=1
     ·have:=vp h;omega
     by_cases h:i=1
     ·have:=src h;omega
     omega
    have rh:H≤2*(r+i):=by
     rcases hM with hm|hm
     ·linarith
     ·linarith
    have ev:H+2*e≤2*r+4*i:=by
     obtain ⟨l,hl⟩:=hv3.1
     clear * - hl hp rh he hi
     omega
    linarith
   ·linarith
  ·have hY:=hY0 (by clear * - h hH;omega)
   clear hY0 hY1
   rcases hM with hm|hm<;>by_cases big:4*G-H<M
   ·have hh:=hhi big
    first | linarith | omega
   ·first | linarith | omega
   ·have hh:=hhi big
    first | linarith | omega
   ·first | linarith | omega
  ·have hY:=hY0 (by clear * - h hH;omega)
   clear hY0 hY1
   rcases hM with hm|hm<;>by_cases big:4*G-H<M
   ·have hh:=hhi big
    first | linarith | omega
   ·first | linarith | omega
   ·have hh:=hhi big
    first | linarith | omega
   ·first | linarith | omega
 ·intro K r w G e v i a H c L xT yT b z q range b0 bi so src sv hz hmc hw hwr h2r h5 hmt hmt2 hmt3 ht h7 ρ n0 n1
  have qn50:=q
  rcases q with ⟨hH,hc,hL,hX,he,hi,hv,hr,ha,hK,hs,hv1,he1,hp⟩
  simp only[Weight.localPrice]
  norm_num[Range43] at range
  simp only[Main,gSpec45] at hmt ht
  have rlo:64≤ H:=by clear * - range;omega
  have rhi:H≤64:=by clear * - range;omega
  let s:=2*K-w+3*i-4*v-b
  let y:=3*r-2*G
  obtain ⟨hs0,hy,hy',py,hy3,ext,va,sy,yi,ie⟩:=numMain50 qn50 b0 bi so src sv hwr h2r h5 s y rfl rfl
  clear qn50
  have cutU:0≤503760*s+474660*a+720*H+445560*e+231600*v+1743300*i-901680*b:=by
   clear * - he hi hv b0 bi ie ha va hs0 sy rlo rhi
   clear_value s
   by_cases vv:v=1
   ·have:=va vv
    omega
   by_cases ii:i=1
   ·by_cases bb:b=1<;>omega
   by_cases ee:e=1<;>omega
  unfold s at cutU
  have cutW:0≤-621972*a+503760*y+69858*H+267336*e-1070064*v+1952748*i-843264*b:=by
   clear * - he hi hv b0 bi ie ha va hy hy3 hy' py rlo rhi
   clear_value y
   by_cases vv:v=1
   ·have:=va vv
    omega
   by_cases ii:i=1
   ·by_cases bb:b=1<;>omega
   by_cases ee:e=1<;>omega
  unfold y at cutW
  have cutY:0≤-9288*a+31530*y+5898*H+44556*e-52512*v+231084*i-109086*b:=by
   clear * - he hi hv b0 bi ie ha va hy hy3 hy' py rlo rhi
   clear_value y
   by_cases vv:v=1
   ·have:=va vv
    omega
   by_cases ii:i=1
   ·by_cases bb:b=1<;>omega
   by_cases ee:e=1<;>omega
  unfold y at cutY
  rcases hmc with h|h|h|h
  ·obtain u|u|u|u|u|u|u|u:=ht h
   ·linarith
   ·have modL:(s+3*a-3*i+4*v+b+2-5*e)%10=0:=by
     unfold s
     clear * - hp hwr h range u
     omega
    have cutUM1:0≤503760*s+474660*a-14310*H+445560*e+231600*v+1743300*i-901680*b:=by
     clear * - he hi hv b0 bi ie ha va hs0 modL rlo rhi
     clear_value s
     rcases numOpt50 he hi hv b0 bi ie va with ⟨rfl,rfl,rfl,rfl,rfl⟩|⟨rfl,rfl,rfl,rfl⟩|⟨rfl,rfl,rfl,rfl⟩|⟨rfl,rfl,rfl,rfl⟩|⟨rfl,rfl,rfl,rfl⟩
     ·omega
     all_goals
      rcases numA7 ha with av|av|av|av|av|av|av|av<;>omega
    unfold s at cutUM1
    linarith
   ·linarith
   ·have modL:(s+3*a-3*i+4*v+b+8-5*e)%10=0:=by
     unfold s
     clear * - hp hwr h range u
     omega
    have cutUM3:0≤503760*s+474660*a-14490*H+445560*e+231600*v+1743300*i-901680*b:=by
     clear * - he hi hv b0 bi ie ha va hs0 modL rlo rhi
     clear_value s
     rcases numOpt50 he hi hv b0 bi ie va with ⟨rfl,rfl,rfl,rfl,rfl⟩|⟨rfl,rfl,rfl,rfl⟩|⟨rfl,rfl,rfl,rfl⟩|⟨rfl,rfl,rfl,rfl⟩|⟨rfl,rfl,rfl,rfl⟩
     ·omega
     all_goals
      rcases numA7 ha with av|av|av|av|av|av|av|av<;>omega
    unfold s at cutUM3
    linarith
   ·linarith
   ·have modL:(s+3*a-3*i+4*v+b+4-5*e)%10=0:=by
     unfold s
     clear * - hp hwr h range u
     omega
    have cutUM5:0≤503760*s+474660*a-14670*H+445560*e+231600*v+1743300*i-901680*b:=by
     clear * - he hi hv b0 bi ie ha va hs0 modL rlo rhi
     clear_value s
     rcases numOpt50 he hi hv b0 bi ie va with ⟨rfl,rfl,rfl,rfl,rfl⟩|⟨rfl,rfl,rfl,rfl⟩|⟨rfl,rfl,rfl,rfl⟩|⟨rfl,rfl,rfl,rfl⟩|⟨rfl,rfl,rfl,rfl⟩
     ·omega
     all_goals
      rcases numA7 ha with av|av|av|av|av|av|av|av<;>omega
    unfold s at cutUM5
    linarith
   ·have modH:(y+128)%3=0:=by clear * - yi h range;omega
    have slopeW: -432*a+240*y+48*H-1116*i-1224≤36*ρ:=by unfold y;linarith
    have cutWM1Z6:0≤-621972*a+503760*y-15456*H+267336*e-1070064*v+1952748*i-843264*b+4212*ρ:=by
     clear * - he hi hv b0 bi ie ha va hy hy3 hy' py modH slopeW n0 rlo rhi
     clear_value y
     rcases numOpt50 he hi hv b0 bi ie va with ⟨rfl,rfl,rfl,rfl,rfl⟩|⟨rfl,rfl,rfl,rfl⟩|⟨rfl,rfl,rfl,rfl⟩|⟨rfl,rfl,rfl,rfl⟩|⟨rfl,rfl,rfl,rfl⟩
     ·omega
     all_goals
      rcases numA7 ha with av|av|av|av|av|av|av|av<;>omega
    unfold y at cutWM1Z6
    linarith
   ·rcases h7 h u.1 with h7|h7
    ·have modH:(y+128)%3=0:=by clear * - yi h range;omega
     have slopeW: -432*a+240*y+120*H-1116*i-1224≤36*ρ:=by unfold y;linarith
     have cutWM1Z7:0≤-621972*a+503760*y-21630*H+267336*e-1070064*v+1952748*i-843264*b+4212*ρ:=by
      clear * - he hi hv b0 bi ie ha va hy hy3 hy' py modH slopeW n0 rlo rhi
      clear_value y
      rcases numOpt50 he hi hv b0 bi ie va with ⟨rfl,rfl,rfl,rfl,rfl⟩|⟨rfl,rfl,rfl,rfl⟩|⟨rfl,rfl,rfl,rfl⟩|⟨rfl,rfl,rfl,rfl⟩|⟨rfl,rfl,rfl,rfl⟩
      ·omega
      all_goals
       rcases numA7 ha with av|av|av|av|av|av|av|av<;>omega
     unfold y at cutWM1Z7
     linarith
    ·have slopeW: -432*a+240*y+192*H-1116*i-1224≤36*ρ:=by unfold y;linarith
     have cutWZ8:0≤-621972*a+503760*y-2856*H+267336*e-1070064*v+1952748*i-843264*b+4212*ρ:=by
      clear * - he hi hv b0 bi ie ha va hy hy3 hy' py slopeW n0 rlo rhi
      clear_value y
      rcases numOpt50 he hi hv b0 bi ie va with ⟨rfl,rfl,rfl,rfl,rfl⟩|⟨rfl,rfl,rfl,rfl⟩|⟨rfl,rfl,rfl,rfl⟩|⟨rfl,rfl,rfl,rfl⟩|⟨rfl,rfl,rfl,rfl⟩
      ·omega
      all_goals
       rcases numA7 ha with av|av|av|av|av|av|av|av<;>omega
     unfold y at cutWZ8
     linarith
  ·have vm:=hmt (by linarith)
   rcases hmt2 h.1 with u|u|u
   ·linarith
   ·linarith
   ·have slopeW: -432*a+240*y+24*H-1116*i-1224≤36*ρ:=by unfold y;linarith
    have cutWZ11:0≤-621972*a+503760*y+9714*H+267336*e-1070064*v+1952748*i-843264*b+4212*ρ:=by
     clear * - he hi hv b0 bi ie ha va hy hy3 hy' py slopeW n0 rlo rhi
     clear_value y
     rcases numOpt50 he hi hv b0 bi ie va with ⟨rfl,rfl,rfl,rfl,rfl⟩|⟨rfl,rfl,rfl,rfl⟩|⟨rfl,rfl,rfl,rfl⟩|⟨rfl,rfl,rfl,rfl⟩|⟨rfl,rfl,rfl,rfl⟩
     ·omega
     all_goals
      rcases numA7 ha with av|av|av|av|av|av|av|av<;>omega
    unfold y at cutWZ11
    linarith
  ·have vm:=hmt (by linarith)
   rcases hmt3 h.1 with u|u|u
   ·linarith
   ·linarith
   ·linarith
  ·have vm:=hmt (by linarith)
   by_cases lg:G≤5*H
   all_goals linarith
end ProximityPrize.SubmissionBinaryLower.B6430Wall1R
namespace ProximityPrize.SubmissionBinaryLower.B6430Wall1R.Point39
set_option maxHeartbeats 2400000
set_option maxRecDepth 5200
theorem branchNet4964Mid {db dt back δ H degR zDen degK degU degY nLow nOne nThree K c Λ xT V low joint S:ℤ}
  (hk:2*K=degK)
  (hc:4*c≤4*zDen+degY)
  (hl:Λ ≤ -H)
  (hi:low≤nLow)
  (hs41:4*S≤21*(8*zDen+(degY-4*zDen))+12*max 0 (8*zDen+2*degK-4*degU-4*degR))
  (all: ∀ (t':ℤ) (P:Weight) (Q:ℤ),0≤ Q→Range43 t' H→(t'= -512→zDen=0)→P.V=0→0≤ P.A∧0≤ P.B∧P.C+4*Q≤ P.B →
   Valid49 t' gSpec45 P Q→0≤ P.score (K-2*db-dt) (degU-db-dt) (524288+zDen-degR+db) (524288+zDen) degY c Λ xT V zDen nThree low nOne joint S+Q*back)
  (hx:4*xT≤8*zDen+degY)
  (guard: ∀ (t':ℤ) (P:Weight) (Q:ℤ),0≤ Q→Range43 t' H→(t'= -512→zDen=0)→P.V=0→0≤ P.A∧0≤ P.B∧P.C+4*Q≤ P.B →
   Valid51 t' gSpec45 P Q→0≤ P.score (K-2*db-dt) (degU-db-dt-δ) (524288+zDen-degR+db-δ) (524288+zDen) degY c Λ xT V zDen nThree low nOne joint S+Q*(back+4*δ+8*dt))
  (minY:4*zDen+2*H≤ degY)
  (hh:H=64) (b1:degY≤8576) (cm:3*joint≤8448+degY) (newcm:6*joint+zDen≤3*degY+11880):
  GrowsMove49 db dt back δ degR zDen degK degU degY nLow nOne nThree:=by
 have paid0:=all 64 ⟨10541,14190,7127,7063,17266,912,662,0,0,0,49400,50428,32357,24314,493⟩ 0 (by decide) (by simpa [Range43] using hh) (fun h=> by omega) rfl (by decide) validG4564Mid.fee49
 simp only[Weight.score] at paid0
 have paid1:=all 64 ⟨108515,138516,69676,72641,172322,9018,6644,0,0,0,297174,551762,252416,241147,5121⟩ 0 (by decide) (by simpa [Range43] using hh) (fun h=> by omega) rfl (by decide) validG4864MidK3.fee49
 simp only[Weight.score] at paid1
 have paid2:=all 64 ⟨10537,14172,7123,7078,17265,912,662,0,0,0,29760,18028,-7696,24309,493⟩ 0 (by decide) (by simpa [Range43] using hh) (fun h=> by omega) rfl (by decide) validG4964MidK4.fee49
 simp only[Weight.score] at paid2
 have paid3:=all 64 ⟨10486,14217,6791,7491,17965,909,693,0,0,0,29724,54243,23424,25391,525⟩ 117 (by decide) (by simpa [Range43] using hh) (fun h=> by omega) rfl (by decide) validNet4964MidK0
 simp only[Weight.score] at paid3
 have paid4:=all 64 ⟨104607,142396,67796,75069,180130,9085,6940,0,0,0,297154,489762,264192,254729,5257⟩ 1237 (by decide) (by simpa [Range43] using hh) (fun h=> by omega) rfl (by decide) validG5064MidU0
 simp only[Weight.score] at paid4
 have paid5:=all 64 ⟨1059,1442,676,737,1806,91,70,0,0,0,2972,4528,2076,2556,53⟩ 14 (by decide) (by simpa [Range43] using hh) (fun h=> by omega) rfl (by decide) validG5064MidU1
 simp only[Weight.score] at paid5
 have paidS:=guard 64 ⟨302648490,429768625,191278992,233284613,732416911,23628138,22981039,1597035,0,47593980,958761190,1000000512,217479787,958761192,15174387⟩ 4008238 (by decide) (by simpa [Range43] using hh) (fun h=> by omega) rfl (by decide) validSphere51row3
 simp only[Weight.score] at paidS
 have level:64≤ H:=by clear * - hh;omega
 have b0:4*zDen+128≤ degY:=by linarith only[minY,level]
 rcases le_total (8*zDen+2*degK-4*degU-4*degR) 0 with cut|cut
 ·rw[max_eq_left cut] at hs41
  have q0:88454650368+35100*zDen+76141*degY+592800*nThree+388284*nOne≤63246*(degK-4*db-2*dt)+170280*(degU-db-dt)+85524*(degR-db)+605136*nLow:=by
   linarith only[hk,hc,hl,hi,paid0,hs41,level,cm]
  have q1:887237406720+309096*zDen+753599*degY+3566088*nThree+3028992*nOne≤651090*(degK-4*db-2*dt)+1662192*(degU-db-dt)+836112*(degR-db)+6621144*nLow:=by
   linarith only[hk,hc,hl,hi,paid1,hs41,level,cm]
  have q2:29508008448+11744*zDen+25383*degY+119040*nThree-30784*nOne≤21074*(degK-4*db-2*dt)+56688*(degU-db-dt)+28492*(degR-db)+72112*nLow:=by
   linarith only[hk,hc,hl,hi,paid2,hs41,level,cm]
  have q3:44498547072+14088*zDen+39107*degY+178344*nThree+140544*nOne≤31458*(degK-4*db-2*dt)+85302*(degU-db-dt)+40746*(degR-db)+325458*nLow+702*back:=by
   linarith only[hk,hc,hl,hi,paid3,hs41,level,cm]
  have q4:445113194496+140298*zDen+392099*degY+1782924*nThree+1585152*nOne≤313821*(degK-4*db-2*dt)+854376*(degU-db-dt)+406776*(degR-db)+2938572*nLow+7422*back:=by
   linarith only[hk,hc,hl,hi,paid4,hs41,level,cm]
  have q5:1467251456+418*zDen+1306*degY+5944*nThree+4152*nOne≤1059*(degK-4*db-2*dt)+2884*(degU-db-dt)+1352*(degR-db)+9056*nLow+28*back:=by
   linarith only[hk,hc,hl,hi,paid5,hs41,level,cm]
  have qs:220696726964576+191278822*zDen+167064490*degY+1226344597*db+700351211*dt+222456681*δ+958761190*nThree+217479787*nOne≤151324245*degK+429768625*degU+191278992*degR+1000000512*nLow+4008238*back:=by
   linarith only[hk,hc,hl,hi,hx,paidS,hs41,level,newcm]
  exact .c3m0 (by exact_mod_cast b0) (by exact_mod_cast b1) (by exact_mod_cast cut) (by exact_mod_cast q0) (by exact_mod_cast q1) (by exact_mod_cast q2) (by exact_mod_cast q3) (by exact_mod_cast q4) (by exact_mod_cast q5) (by exact_mod_cast qs)
 ·rw[max_eq_right cut] at hs41
  have q0:88454650368-106884*zDen+76141*degY+592800*nThree+388284*nOne≤98742*(degK-4*db-2*dt)+99288*(degU-db-dt)+14532*(degR-db)+605136*nLow:=by
   linarith only[hk,hc,hl,hi,paid0,hs41,level,cm]
  have q1:887237406720-1165752*zDen+753599*degY+3566088*nThree+3028992*nOne≤1019802*(degK-4*db-2*dt)+924768*(degU-db-dt)+98688*(degR-db)+6621144*nLow:=by
   linarith only[hk,hc,hl,hi,paid1,hs41,level,cm]
  have q2:29508008448-35584*zDen+25383*degY+119040*nThree-30784*nOne≤32906*(degK-4*db-2*dt)+33024*(degU-db-dt)+4828*(degR-db)+72112*nLow:=by
   linarith only[hk,hc,hl,hi,paid2,hs41,level,cm]
  have q3:44498547072-61512*zDen+39107*degY+178344*nThree+140544*nOne≤50358*(degK-4*db-2*dt)+47502*(degU-db-dt)+2946*(degR-db)+325458*nLow+702*back:=by
   linarith only[hk,hc,hl,hi,paid3,hs41,level,cm]
  have q4:445113194496-616710*zDen+392099*degY+1782924*nThree+1585152*nOne≤503073*(degK-4*db-2*dt)+475872*(degU-db-dt)+28272*(degR-db)+2938572*nLow+7422*back:=by
   linarith only[hk,hc,hl,hi,paid4,hs41,level,cm]
  have q5:1467251456-2126*zDen+1306*degY+5944*nThree+4152*nOne≤1695*(degK-4*db-2*dt)+1612*(degU-db-dt)+80*(degR-db)+9056*nLow+28*back:=by
   linarith only[hk,hc,hl,hi,paid5,hs41,level,cm]
  have qs:220696726964576-172906466*zDen+167064490*degY+1226344597*db+700351211*dt+222456681*δ+958761190*nThree+217479787*nOne≤242370567*degK+247675981*degU+9186348*degR+1000000512*nLow+4008238*back:=by
   linarith only[hk,hc,hl,hi,hx,paidS,hs41,level,newcm]
  exact .c3m1 (by exact_mod_cast b0) (by exact_mod_cast b1) (by exact_mod_cast cut) (by exact_mod_cast q0) (by exact_mod_cast q1) (by exact_mod_cast q2) (by exact_mod_cast q3) (by exact_mod_cast q4) (by exact_mod_cast q5) (by exact_mod_cast qs)
