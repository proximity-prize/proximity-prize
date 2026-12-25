import ProximityPrize.SubmissionBinaryLower.G49Envelope
import ProximityPrize.SubmissionBinaryLower.Sphere51Row13
import ProximityPrize.SubmissionBinaryLower.G45256Three
import ProximityPrize.SubmissionBinaryLower.G48256ThreeK2
import ProximityPrize.SubmissionBinaryLower.G48256ThreeK3
import ProximityPrize.SubmissionBinaryLower.BlockG50256FiveU0
set_option linter.all false






set_option Elab.async false
namespace ProximityPrize.SubmissionBinaryLower.B6430Wall1R
set_option maxHeartbeats 11500000
set_option maxRecDepth 5000
open Point39
theorem Point39.validNet49256ThreeK0:Valid49 256 gSpec45 ⟨10359,14372,6519,7599,24700,533,747,0,0,0,29724,54284,23441,18588,515⟩ 117:=by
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
  have pos:10359*(K-r+w)≤10359*K+14372*r-6519*w-24700*e-29724*v+54284*i-23441*b:=by
   linarith
  have neg: -14372*(K-r+w)-24700≤10359*K+14372*r-6519*w-24700*e-29724*v+54284*i-23441*b:=by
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
   first | linarith | (by_cases ee:e=1<;>by_cases ii:i=1<;>by_cases vv:v=1<;>omega)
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
  have hf:0≤10359*K+14372*r-6519*w-6112*e-29724*v+54284*i-23441*b:=by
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
  have cutU:0≤499308*s+485244*a+1521*H-366720*e+213792*v+1759116*i-907152*b:=by
   clear * - he hi hv b0 bi ie ha va hs0 sy rlo rhi
   clear_value s
   by_cases vv:v=1
   ·have:=va vv
    omega
   by_cases ii:i=1
   ·by_cases bb:b=1<;>omega
   by_cases ee:e=1<;>omega
  unfold s at cutU
  have cutW:0≤-607608*a+499308*y+70299*H-220032*e-1070064*v+1954224*i-843876*b:=by
   clear * - he hi hv b0 bi ie ha va hy hy3 hy' py rlo rhi
   clear_value y
   rcases numOpt50 he hi hv b0 bi ie va with ⟨rfl,rfl,rfl,rfl,rfl⟩|⟨rfl,rfl,rfl,rfl⟩|⟨rfl,rfl,rfl,rfl⟩|⟨rfl,rfl,rfl,rfl⟩|⟨rfl,rfl,rfl,rfl⟩
   ·omega
   all_goals
    rcases numA7 ha with av|av|av|av|av|av|av|av<;>omega
  unfold y at cutW
  have cutY:0≤-8037*a+31423*y+3752*H-36672*e-54036*v+232473*i-109569*b:=by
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
   ·linarith
   ·linarith
   ·linarith
   ·linarith
   ·have modL:(s+3*a-3*i+4*v+b+6-5*e)%10=0:=by
     unfold s
     clear * - hp hwr h range u
     omega
    have cutUM5:0≤499308*s+485244*a-1617*H-366720*e+213792*v+1759116*i-907152*b:=by
     clear * - he hi hv b0 bi ie ha va hs0 modL rlo rhi
     clear_value s
     rcases numOpt50 he hi hv b0 bi ie va with ⟨rfl,rfl,rfl,rfl,rfl⟩|⟨rfl,rfl,rfl,rfl⟩|⟨rfl,rfl,rfl,rfl⟩|⟨rfl,rfl,rfl,rfl⟩|⟨rfl,rfl,rfl,rfl⟩
     ·omega
     all_goals
      rcases numA4 ha with av|av|av|av|av<;>omega
    unfold s at cutUM5
    linarith
   ·have slopeW: -432*a+240*y+48*H-1116*i-1224≤36*ρ:=by unfold y;linarith
    have cutWZ6:0≤-607608*a+499308*y-4938*H-220032*e-1070064*v+1954224*i-843876*b+4212*ρ:=by
     clear * - he hi hv b0 bi ie ha va hy hy3 hy' py slopeW n0 rlo rhi
     clear_value y
     rcases numOpt50 he hi hv b0 bi ie va with ⟨rfl,rfl,rfl,rfl,rfl⟩|⟨rfl,rfl,rfl,rfl⟩|⟨rfl,rfl,rfl,rfl⟩|⟨rfl,rfl,rfl,rfl⟩|⟨rfl,rfl,rfl,rfl⟩
     ·omega
     all_goals
      rcases numA7 ha with av|av|av|av|av|av|av|av<;>omega
    unfold y at cutWZ6
    linarith
   ·rcases h7 h u.1 with h7|h7
    ·have slopeW: -432*a+240*y+120*H-1116*i-1224≤36*ρ:=by unfold y;linarith
     have cutWZ7:0≤-607608*a+499308*y-12759*H-220032*e-1070064*v+1954224*i-843876*b+4212*ρ:=by
      clear * - he hi hv b0 bi ie ha va hy hy3 hy' py slopeW n0 rlo rhi
      clear_value y
      rcases numOpt50 he hi hv b0 bi ie va with ⟨rfl,rfl,rfl,rfl,rfl⟩|⟨rfl,rfl,rfl,rfl⟩|⟨rfl,rfl,rfl,rfl⟩|⟨rfl,rfl,rfl,rfl⟩|⟨rfl,rfl,rfl,rfl⟩
      ·omega
      all_goals
       rcases numA7 ha with av|av|av|av|av|av|av|av<;>omega
     unfold y at cutWZ7
     linarith
    ·have slopeW: -432*a+240*y+192*H-1116*i-1224≤36*ρ:=by unfold y;linarith
     have cutWZ8:0≤-607608*a+499308*y+6312*H-220032*e-1070064*v+1954224*i-843876*b+4212*ρ:=by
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
    have cutWZ11:0≤-607608*a+499308*y+1077*H-220032*e-1070064*v+1954224*i-843876*b+4212*ρ:=by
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
theorem branchNet49256Three {db dt back δ H degR zDen degK degU degY nLow nOne nThree K c Λ xT V low joint S:ℤ}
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
  (hh:H=256) (b1:degY=1536) (b2:zDen=256) (cm:joint≤460):
  GrowsMove49 db dt back δ degR zDen degK degU degY nLow nOne nThree:=by
 have paid0:=all 256 ⟨10832,13885,6778,7296,24700,569,696,0,0,0,49400,50414,32357,31799,503⟩ 0 (by decide) (by simpa [Range43] using hh) (fun h=> by omega) rfl (by decide) validG45256Three.fee49
 simp only[Weight.score] at paid0
 have paid1:=all 256 ⟨32504,41627,20178,22032,74100,1567,2157,0,0,0,89152,165627,75825,58429,1492⟩ 0 (by decide) (by simpa [Range43] using hh) (fun h=> by omega) rfl (by decide) validG48256ThreeK2.fee49
 simp only[Weight.score] at paid1
 have paid2:=all 256 ⟨10832,13885,6778,7296,24700,569,696,0,0,0,29743,17618,-9757,31799,503⟩ 0 (by decide) (by simpa [Range43] using hh) (fun h=> by omega) rfl (by decide) validG48256ThreeK3.fee49
 simp only[Weight.score] at paid2
 have paid3:=all 256 ⟨10359,14372,6519,7599,24700,533,747,0,0,0,29724,54284,23441,18588,515⟩ 117 (by decide) (by simpa [Range43] using hh) (fun h=> by omega) rfl (by decide) validNet49256ThreeK0
 simp only[Weight.score] at paid3
 have paid4:=all 256 ⟨10336,14373,6529,7612,24700,565,733,0,0,0,29716,48837,26617,27189,521⟩ 125 (by decide) (by simpa [Range43] using hh) (fun h=> by omega) rfl (by decide) validG50256ThreeU0
 simp only[Weight.score] at paid4
 have paidS:=guard 256 ⟨338981115,489424511,208927762,266507529,828405422,18067407,26981807,2575637,0,0,999999998,943827473,167892437,1090337013,16761502⟩ 4641274 (by decide) (by simpa [Range43] using hh) (fun h=> by omega) rfl (by decide) validSphere51row9
 simp only[Weight.score] at paidS
 have level:256≤ H:=by clear * - hh;omega
 have b0:4*zDen+512≤ degY:=by linarith only[minY,level]
 rcases le_total (8*zDen+2*degK-4*degU-4*degR) 0 with cut|cut
 ·rw[max_eq_left cut] at hs41
  have q0:7363743968+2942*zDen+21917*degY+49400*nThree+32357*nOne≤5416*(degK-4*db-2*dt)+13885*(degU-db-dt)+6778*(degR-db)+50414*nLow:=by
   linarith only[hk,hc,hl,hi,paid0,hs41,level,cm]
  have q1:88410811008+37244*zDen+263501*degY+356608*nThree+303300*nOne≤65008*(degK-4*db-2*dt)+166508*(degU-db-dt)+80712*(degR-db)+662508*nLow:=by
   linarith only[hk,hc,hl,hi,paid1,hs41,level,cm]
  have q2:7363743968+2942*zDen+21917*degY+29743*nThree-9757*nOne≤5416*(degK-4*db-2*dt)+13885*(degU-db-dt)+6778*(degR-db)+17618*nLow:=by
   linarith only[hk,hc,hl,hi,paid2,hs41,level,cm]
  have q3:14786333952+5540*zDen+43726*degY+59448*nThree+46882*nOne≤10359*(degK-4*db-2*dt)+28744*(degU-db-dt)+13038*(degR-db)+108568*nLow+234*back:=by
   linarith only[hk,hc,hl,hi,paid3,hs41,level,cm]
  have q4:14802187072+5270*zDen+43647*degY+59432*nThree+53234*nOne≤10336*(degK-4*db-2*dt)+28746*(degU-db-dt)+13058*(degR-db)+97674*nLow+250*back:=by
   linarith only[hk,hc,hl,hi,paid4,hs41,level,cm]
  have qs:497540740328840+200450136*zDen+1470493551*degY+2752629006*db+1582550868*dt+523863306*δ+1999999996*nThree+335784874*nOne≤338981115*degK+978849022*degU+417855524*degR+1887654946*nLow+9282548*back:=by
   linarith only[hk,hc,hl,hi,hx,paidS,hs41,level,cm]
  exact .c9m0 (by exact_mod_cast b0) (by exact_mod_cast b1) (by exact_mod_cast b2) (by exact_mod_cast cut) (by exact_mod_cast q0) (by exact_mod_cast q1) (by exact_mod_cast q2) (by exact_mod_cast q3) (by exact_mod_cast q4) (by exact_mod_cast qs)
 ·rw[max_eq_right cut] at hs41
  have q0:7363743968-9130*zDen+21917*degY+49400*nThree+32357*nOne≤8434*(degK-4*db-2*dt)+7849*(degU-db-dt)+742*(degR-db)+50414*nLow:=by
   linarith only[hk,hc,hl,hi,paid0,hs41,level,cm]
  have q1:88410811008-105988*zDen+263501*degY+356608*nThree+303300*nOne≤100816*(degK-4*db-2*dt)+94892*(degU-db-dt)+9096*(degR-db)+662508*nLow:=by
   linarith only[hk,hc,hl,hi,paid1,hs41,level,cm]
  have q2:7363743968-9130*zDen+21917*degY+29743*nThree-9757*nOne≤8434*(degK-4*db-2*dt)+7849*(degU-db-dt)+742*(degR-db)+17618*nLow:=by
   linarith only[hk,hc,hl,hi,paid2,hs41,level,cm]
  have q3:14786333952-19180*zDen+43726*degY+59448*nThree+46882*nOne≤16539*(degK-4*db-2*dt)+16384*(degU-db-dt)+678*(degR-db)+108568*nLow+234*back:=by
   linarith only[hk,hc,hl,hi,paid3,hs41,level,cm]
  have q4:14802187072-19738*zDen+43647*degY+59432*nThree+53234*nOne≤16588*(degK-4*db-2*dt)+16242*(degU-db-dt)+554*(degR-db)+97674*nLow+250*back:=by
   linarith only[hk,hc,hl,hi,paid4,hs41,level,cm]
  have qs:497540740328840-604101960*zDen+1470493551*degY+2752629006*db+1582550868*dt+523863306*δ+1999999996*nThree+335784874*nOne≤540119139*degK+576572974*degU+15579476*degR+1887654946*nLow+9282548*back:=by
   linarith only[hk,hc,hl,hi,hx,paidS,hs41,level,cm]
  exact .c9m1 (by exact_mod_cast b0) (by exact_mod_cast b1) (by exact_mod_cast b2) (by exact_mod_cast cut) (by exact_mod_cast q0) (by exact_mod_cast q1) (by exact_mod_cast q2) (by exact_mod_cast q3) (by exact_mod_cast q4) (by exact_mod_cast qs)
