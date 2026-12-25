import ProximityPrize.SubmissionBinaryLower.G49Envelope
import ProximityPrize.SubmissionBinaryLower.Sphere51Row7
import ProximityPrize.SubmissionBinaryLower.G48256OneK3
import ProximityPrize.SubmissionBinaryLower.G49256OneK3
import ProximityPrize.SubmissionBinaryLower.BlockG50256FiveU0
set_option linter.all false





set_option Elab.async false
namespace ProximityPrize.SubmissionBinaryLower.B6430Wall1R
set_option maxHeartbeats 11500000
set_option maxRecDepth 5000
open Point39
theorem Point39.validNet49256OneK0:Valid49 256 gSpec45 ⟨3119,4300,1966,2273,7410,175,217,0,0,0,8917,16285,7032,9951,157⟩ 35:=by
 constructor
 ·intro K r w e v i a H c L xT yT b z q range b0 bi so src hz hsp mod16 hw gap hn hv3 cost ρ n0 n1
  have qn50:=q
  rcases q with ⟨hH,hc,hL,hX,he,hi,hv,hr,ha,hK,hs,hv1,he1,hp⟩
  simp only[Weight.localPrice]
  norm_num[Range43] at range
  unfold Point39.Zero45 at cost
  clear hsp
  have zlo:256≤H:=by clear * - range;omega
  obtain ⟨vre,vrw,vk,vw⟩:=numZero50 qn50 hw gap hn hv3
  clear qn50
  have pos:3119*(K-r+w)≤3119*K+4300*r-1966*w-7410*e-8917*v+16285*i-7032*b:=by
   linarith
  have neg: -4300*(K-r+w)-7410≤3119*K+4300*r-1966*w-7410*e-8917*v+16285*i-7032*b:=by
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
  have lo:256≤H:=by clear * - range;omega
  have hiH:H≤256:=by clear * - range;omega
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
   have rd:281≤ r:=by omega
   rcases (show r=281∨r=282∨r=283∨284≤ r by omega) with rr|rr|rr|rr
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
  have lo:256≤H:=by clear * - range;omega
  have hiH:H≤256:=by clear * - range;omega
  have hf:0≤3119*K+4300*r-1966*w+2541*e-8917*v+16285*i-7032*b:=by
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
  have rlo:256≤ H:=by clear * - range;omega
  have rhi:H≤256:=by clear * - range;omega
  let s:=2*K-w+3*i-4*v-b
  let y:=3*r-2*G
  obtain ⟨hs0,hy,hy',py,hy3,ext,va,sy,yi,ie⟩:=numMain50 qn50 b0 bi so src sv hwr h2r h5 s y rfl rfl
  clear qn50
  have cutU:0≤150048*s+145044*a+2040*H+152460*e+65172*v+526956*i-271872*b:=by
   clear * - he hi hv b0 bi ie ha va hs0 sy rlo rhi
   clear_value s
   by_cases vv:v=1
   ·have:=va vv
    omega
   by_cases ii:i=1
   ·by_cases bb:b=1<;>omega
   by_cases ee:e=1<;>omega
  unfold s at cutU
  have cutW:0≤-183060*a+150048*y+21483*H+91476*e-321012*v+586260*i-253152*b:=by
   clear * - he hi hv b0 bi ie ha va hy hy3 hy' py rlo rhi
   clear_value y
   by_cases vv:v=1
   ·have:=va vv
    omega
   by_cases ii:i=1
   ·by_cases bb:b=1<;>omega
   by_cases ee:e=1<;>omega
  unfold y at cutW
  have cutY:0≤-2439*a+9413*y+1312*H+15246*e-16074*v+69639*i-32835*b:=by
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
   ·have modL:(s+3*a-3*i+4*v+b+8-5*e)%10=0:=by
     unfold s
     clear * - hp hwr h range u
     omega
    have cutUM1:0≤150048*s+145044*a-591*H+152460*e+65172*v+526956*i-271872*b:=by
     clear * - he hi hv b0 bi ie ha va hs0 modL rlo rhi
     clear_value s
     rcases numOpt50 he hi hv b0 bi ie va with ⟨rfl,rfl,rfl,rfl,rfl⟩|⟨rfl,rfl,rfl,rfl⟩|⟨rfl,rfl,rfl,rfl⟩|⟨rfl,rfl,rfl,rfl⟩|⟨rfl,rfl,rfl,rfl⟩
     ·omega
     all_goals
      rcases numA7 ha with av|av|av|av|av|av|av|av<;>omega
    unfold s at cutUM1
    linarith
   ·linarith
   ·have modL:(s+3*a-3*i+4*v+b+2-5*e)%10=0:=by
     unfold s
     clear * - hp hwr h range u
     omega
    have cutUM3:0≤150048*s+145044*a-549*H+152460*e+65172*v+526956*i-271872*b:=by
     clear * - he hi hv b0 bi ie ha va hs0 modL rlo rhi
     clear_value s
     rcases numOpt50 he hi hv b0 bi ie va with ⟨rfl,rfl,rfl,rfl,rfl⟩|⟨rfl,rfl,rfl,rfl⟩|⟨rfl,rfl,rfl,rfl⟩|⟨rfl,rfl,rfl,rfl⟩|⟨rfl,rfl,rfl,rfl⟩
     ·omega
     all_goals
      rcases numA7 ha with av|av|av|av|av|av|av|av<;>omega
    unfold s at cutUM3
    linarith
   ·linarith
   ·have modL:(s+3*a-3*i+4*v+b+6-5*e)%10=0:=by
     unfold s
     clear * - hp hwr h range u
     omega
    have cutUM5:0≤150048*s+145044*a-507*H+152460*e+65172*v+526956*i-271872*b:=by
     clear * - he hi hv b0 bi ie ha va hs0 modL rlo rhi
     clear_value s
     rcases numOpt50 he hi hv b0 bi ie va with ⟨rfl,rfl,rfl,rfl,rfl⟩|⟨rfl,rfl,rfl,rfl⟩|⟨rfl,rfl,rfl,rfl⟩|⟨rfl,rfl,rfl,rfl⟩|⟨rfl,rfl,rfl,rfl⟩
     ·omega
     all_goals
      rcases numA7 ha with av|av|av|av|av|av|av|av<;>omega
    unfold s at cutUM5
    linarith
   ·have modH:(y+512)%3=0:=by clear * - yi h range;omega
    have slopeW: -432*a+240*y+48*H-1116*i-1224≤36*ρ:=by unfold y;linarith
    have cutWM1Z6:0≤-183060*a+150048*y-2034*H+91476*e-321012*v+586260*i-253152*b+1260*ρ:=by
     clear * - he hi hv b0 bi ie ha va hy hy3 hy' py modH slopeW n0 rlo rhi
     clear_value y
     rcases numOpt50 he hi hv b0 bi ie va with ⟨rfl,rfl,rfl,rfl,rfl⟩|⟨rfl,rfl,rfl,rfl⟩|⟨rfl,rfl,rfl,rfl⟩|⟨rfl,rfl,rfl,rfl⟩|⟨rfl,rfl,rfl,rfl⟩
     ·omega
     all_goals
      rcases numA7 ha with av|av|av|av|av|av|av|av<;>omega
    unfold y at cutWM1Z6
    linarith
   ·rcases h7 h u.1 with h7|h7
    ·have modH:(y+512)%3=0:=by clear * - yi h range;omega
     have slopeW: -432*a+240*y+120*H-1116*i-1224≤36*ρ:=by unfold y;linarith
     have cutWM1Z7:0≤-183060*a+150048*y-4383*H+91476*e-321012*v+586260*i-253152*b+1260*ρ:=by
      clear * - he hi hv b0 bi ie ha va hy hy3 hy' py modH slopeW n0 rlo rhi
      clear_value y
      rcases numOpt50 he hi hv b0 bi ie va with ⟨rfl,rfl,rfl,rfl,rfl⟩|⟨rfl,rfl,rfl,rfl⟩|⟨rfl,rfl,rfl,rfl⟩|⟨rfl,rfl,rfl,rfl⟩|⟨rfl,rfl,rfl,rfl⟩
      ·omega
      all_goals
       rcases numA7 ha with av|av|av|av|av|av|av|av<;>omega
     unfold y at cutWM1Z7
     linarith
    ·have slopeW: -432*a+240*y+192*H-1116*i-1224≤36*ρ:=by unfold y;linarith
     have cutWZ8:0≤-183060*a+150048*y+1080*H+91476*e-321012*v+586260*i-253152*b+1260*ρ:=by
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
    have cutWZ11:0≤-183060*a+150048*y+909*H+91476*e-321012*v+586260*i-253152*b+1260*ρ:=by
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
theorem branchNet49256One {db dt back δ H degR zDen degK degU degY nLow nOne nThree K c Λ xT V low joint S:ℤ}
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
  (hh:H=256) (b1:degY=512) (b2:zDen=0) (cm:joint≤1):
  GrowsMove49 db dt back δ degR zDen degK degU degY nLow nOne nThree:=by
 have paid0:=all 256 ⟨10884,13847,6756,7316,24700,568,696,0,0,0,49400,50428,32357,49400,506⟩ 0 (by decide) (by simpa [Range43] using hh) (fun h=> by omega) rfl (by decide) validG45256One.fee49
 simp only[Weight.score] at paid0
 have paid1:=all 256 ⟨108700,138331,67562,73295,247000,5672,6958,0,0,0,297175,552030,252764,335124,5054⟩ 0 (by decide) (by simpa [Range43] using hh) (fun h=> by omega) rfl (by decide) validG48256OneK3.fee49
 simp only[Weight.score] at paid1
 have paid2:=all 256 ⟨10884,13847,6756,7316,24700,568,696,0,0,0,29760,18050,-7696,49006,506⟩ 0 (by decide) (by simpa [Range43] using hh) (fun h=> by omega) rfl (by decide) validG49256OneK3.fee49
 simp only[Weight.score] at paid2
 have paid3:=all 256 ⟨3119,4300,1966,2273,7410,175,217,0,0,0,8917,16285,7032,9951,157⟩ 35 (by decide) (by simpa [Range43] using hh) (fun h=> by omega) rfl (by decide) validNet49256OneK0
 simp only[Weight.score] at paid3
 have paid4:=all 256 ⟨10350,14351,6540,7610,24700,583,724,0,0,0,29716,48835,26595,33145,524⟩ 125 (by decide) (by simpa [Range43] using hh) (fun h=> by omega) rfl (by decide) validG50256OneU0
 simp only[Weight.score] at paid4
 have paidS:=guard 256 ⟨342155905,489294509,208654102,268721426,831450210,18680093,27103528,2581464,0,0,999999998,1000000512,228499739,1491256827,16951450⟩ 4685183 (by decide) (by simpa [Range43] using hh) (fun h=> by omega) rfl (by decide) validSphere51row7
 simp only[Weight.score] at paidS
 have level:256≤ H:=by clear * - hh;omega
 have b0:4*zDen+512≤ degY:=by linarith only[minY,level]
 rcases le_total (8*zDen+2*degK-4*degU-4*degR) 0 with cut|cut
 ·rw[max_eq_left cut] at hs41
  have q0:14755819024+5756*zDen+43803*degY+98800*nThree+64714*nOne≤10884*(degK-4*db-2*dt)+27694*(degU-db-dt)+13512*(degR-db)+100856*nLow:=by
   linarith only[hk,hc,hl,hi,paid0,hs41,level,cm]
  have q1:147702161880+58102*zDen+438097*degY+594350*nThree+505528*nOne≤108700*(degK-4*db-2*dt)+276662*(degU-db-dt)+135124*(degR-db)+1104060*nLow:=by
   linarith only[hk,hc,hl,hi,paid1,hs41,level,cm]
  have q2:14755819812+5756*zDen+43803*degY+59520*nThree-15392*nOne≤10884*(degK-4*db-2*dt)+27694*(degU-db-dt)+13512*(degR-db)+36100*nLow:=by
   linarith only[hk,hc,hl,hi,paid2,hs41,level,cm]
  have q3:4445004866+1534*zDen+13084*degY+17834*nThree+14064*nOne≤3119*(degK-4*db-2*dt)+8600*(degU-db-dt)+3932*(degR-db)+32570*nLow+70*back:=by
   linarith only[hk,hc,hl,hi,paid3,hs41,level,cm]
  have q4:29675309596+10252*zDen+87213*degY+118864*nThree+106380*nOne≤20700*(degK-4*db-2*dt)+57404*(degU-db-dt)+26160*(degR-db)+195340*nLow+500*back:=by
   linarith only[hk,hc,hl,hi,paid4,hs41,level,cm]
  have qs:1001150832281620+390208228*zDen+2948558833*degY+5529041684*db+3175875800*dt+1047598700*δ+3999999992*nThree+913998956*nOne≤684311810*degK+1957178036*degU+834616408*degR+4000002048*nLow+18740732*back:=by
   linarith only[hk,hc,hl,hi,hx,paidS,hs41,level,cm]
  exact .c7m0 (by exact_mod_cast b0) (by exact_mod_cast b1) (by exact_mod_cast b2) (by exact_mod_cast cut) (by exact_mod_cast q0) (by exact_mod_cast q1) (by exact_mod_cast q2) (by exact_mod_cast q3) (by exact_mod_cast q4) (by exact_mod_cast qs)
 ·rw[max_eq_right cut] at hs41
  have q0:14755819024-18532*zDen+43803*degY+98800*nThree+64714*nOne≤16956*(degK-4*db-2*dt)+15550*(degU-db-dt)+1368*(degR-db)+100856*nLow:=by
   linarith only[hk,hc,hl,hi,paid0,hs41,level,cm]
  have q1:147702161880-184490*zDen+438097*degY+594350*nThree+505528*nOne≤169348*(degK-4*db-2*dt)+155366*(degU-db-dt)+13828*(degR-db)+1104060*nLow:=by
   linarith only[hk,hc,hl,hi,paid1,hs41,level,cm]
  have q2:14755819812-18532*zDen+43803*degY+59520*nThree-15392*nOne≤16956*(degK-4*db-2*dt)+15550*(degU-db-dt)+1368*(degR-db)+36100*nLow:=by
   linarith only[hk,hc,hl,hi,paid2,hs41,level,cm]
  have q3:4445004866-6002*zDen+13084*degY+17834*nThree+14064*nOne≤5003*(degK-4*db-2*dt)+4832*(degU-db-dt)+164*(degR-db)+32570*nLow+70*back:=by
   linarith only[hk,hc,hl,hi,paid3,hs41,level,cm]
  have q4:29675309596-40052*zDen+87213*degY+118864*nThree+106380*nOne≤33276*(degK-4*db-2*dt)+32252*(degU-db-dt)+1008*(degR-db)+195340*nLow+500*back:=by
   linarith only[hk,hc,hl,hi,paid4,hs41,level,cm]
  have qs:1001150832281620-1237130972*zDen+2948558833*degY+5529041684*db+3175875800*dt+1047598700*δ+3999999992*nThree+913998956*nOne≤1091146610*degK+1143508436*degU+20946808*degR+4000002048*nLow+18740732*back:=by
   linarith only[hk,hc,hl,hi,hx,paidS,hs41,level,cm]
  exact .c7m1 (by exact_mod_cast b0) (by exact_mod_cast b1) (by exact_mod_cast b2) (by exact_mod_cast cut) (by exact_mod_cast q0) (by exact_mod_cast q1) (by exact_mod_cast q2) (by exact_mod_cast q3) (by exact_mod_cast q4) (by exact_mod_cast qs)
