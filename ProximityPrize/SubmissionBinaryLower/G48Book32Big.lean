import ProximityPrize.SubmissionBinaryLower.G48Envelope
import ProximityPrize.SubmissionBinaryLower.G4832BigK2
import ProximityPrize.SubmissionBinaryLower.G4832BigK4
import ProximityPrize.SubmissionBinaryLower.G4832BigK6
set_option linter.all false




set_option Elab.async false
namespace ProximityPrize.SubmissionBinaryLower.B6430Wall1R
set_option maxHeartbeats 11500000
set_option maxRecDepth 5000
open Point39
theorem Point39.validG4832BigK5:Valid45 32 gSpec45 ⟨31806,42311,20062,20893,74100,625,1723,0,0,0,89152,165546,75738,0,1557⟩:=by
 constructor
 ·intro K r w e v i a H c L xT yT b z q range b0 bi so src hz hsp mod16 hw gap hn hv3 cost
  have qn50:=q
  rcases q with ⟨hH,hc,hL,hX,he,hi,hv,hr,ha,hK,hs,hv1,he1,hp⟩
  simp only[Weight.localPrice]
  norm_num[Range43] at range
  unfold Point39.Zero45 at cost
  clear hsp
  have zlo:32≤H:=by clear * - range;omega
  obtain ⟨vre,vrw,vk,vw⟩:=numZero50 qn50 hw gap hn hv3
  clear qn50
  have pos:31806*(K-r+w)≤31806*K+42311*r-20062*w-74100*e-89152*v+165546*i-75738*b:=by
   linarith
  have neg: -42311*(K-r+w)-74100≤31806*K+42311*r-20062*w-74100*e-89152*v+165546*i-75738*b:=by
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
  have lo:32≤H:=by clear * - range;omega
  have hiH:H≤32:=by clear * - range;omega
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
  have lo:32≤H:=by clear * - range;omega
  have hiH:H≤32:=by clear * - range;omega
  have hf:0≤31806*K+42311*r-20062*w-74100*e-89152*v+165546*i-75738*b:=by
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
 ·intro K r w G e v i a H c L xT yT b z q range b0 bi so src sv hz hmc hw hwr h2r h5 hmt hmt2 hmt3 ht h7
  have qn50:=q
  rcases q with ⟨hH,hc,hL,hX,he,hi,hv,hr,ha,hK,hs,hv1,he1,hp⟩
  simp only[Weight.localPrice]
  norm_num[Range43] at range
  simp only[Main,gSpec45] at hmt ht
  have rlo:32≤ H:=by clear * - range;omega
  have rhi:H≤32:=by clear * - range;omega
  let s:=2*K-w+3*i-4*v-b
  let y:=3*r-2*G
  obtain ⟨hs0,hy,hy',py,hy3,ext,va,sy,yi,ie⟩:=numMain50 qn50 b0 bi so src sv hwr h2r h5 s y rfl rfl
  clear qn50
  have cutU:0≤1511820*s+1423380*a+95700*H-4446000*e+698160*v+5397300*i-3032460*b:=by
   clear * - he hi hv b0 bi ie ha va hs0 sy rlo rhi
   clear_value s
   by_cases vv:v=1
   ·have:=va vv
    omega
   by_cases ii:i=1
   ·by_cases bb:b=1<;>omega
   by_cases ee:e=1<;>omega
  unfold s at cutU
  have cutW:0≤-1867248*a+1511820*y+37602*H-2667600*e-3209472*v+5959656*i-2726568*b:=by
   clear * - he hi hv b0 bi ie ha va hy hy3 hy' py rlo rhi
   clear_value y
   rcases numOpt50 he hi hv b0 bi ie va with ⟨rfl,rfl,rfl,rfl,rfl⟩|⟨rfl,rfl,rfl,rfl⟩|⟨rfl,rfl,rfl,rfl⟩|⟨rfl,rfl,rfl,rfl⟩|⟨rfl,rfl,rfl,rfl⟩
   ·omega
   all_goals
    rcases numA7 ha with av|av|av|av|av|av|av|av<;>omega
  unfold y at cutW
  have cutY:0≤-24954*a+92940*y+19092*H-444600*e-153240*v+707022*i-359010*b:=by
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
   ·have modL:(s+3*a-3*i+4*v+b+6-5*e)%10=0:=by
     unfold s
     clear * - hp hwr h range u
     omega
    have cutUM1:0≤1511820*s+1423380*a+89940*H-4446000*e+698160*v+5397300*i-3032460*b:=by
     clear * - he hi hv b0 bi ie ha va hs0 modL rlo rhi
     clear_value s
     rcases numOpt50 he hi hv b0 bi ie va with ⟨rfl,rfl,rfl,rfl,rfl⟩|⟨rfl,rfl,rfl,rfl⟩|⟨rfl,rfl,rfl,rfl⟩|⟨rfl,rfl,rfl,rfl⟩|⟨rfl,rfl,rfl,rfl⟩
     ·omega
     all_goals
      rcases numA7 ha with av|av|av|av|av|av|av|av<;>omega
    unfold s at cutUM1
    linarith
   ·linarith
   ·have modL:(s+3*a-3*i+4*v+b+4-5*e)%10=0:=by
     unfold s
     clear * - hp hwr h range u
     omega
    have cutUM3:0≤1511820*s+1423380*a+92820*H-4446000*e+698160*v+5397300*i-3032460*b:=by
     clear * - he hi hv b0 bi ie ha va hs0 modL rlo rhi
     clear_value s
     rcases numOpt50 he hi hv b0 bi ie va with ⟨rfl,rfl,rfl,rfl,rfl⟩|⟨rfl,rfl,rfl,rfl⟩|⟨rfl,rfl,rfl,rfl⟩|⟨rfl,rfl,rfl,rfl⟩|⟨rfl,rfl,rfl,rfl⟩
     ·omega
     all_goals
      rcases numA7 ha with av|av|av|av|av|av|av|av<;>omega
    unfold s at cutUM3
    linarith
   ·linarith
   ·linarith
   ·have modH:(y+64)%3=0:=by clear * - yi h range;omega
    have cutWM1:0≤-1867248*a+1511820*y+30312*H-2667600*e-3209472*v+5959656*i-2726568*b:=by
     clear * - he hi hv b0 bi ie ha va hy hy3 hy' py modH rlo rhi
     clear_value y
     rcases numOpt50 he hi hv b0 bi ie va with ⟨rfl,rfl,rfl,rfl,rfl⟩|⟨rfl,rfl,rfl,rfl⟩|⟨rfl,rfl,rfl,rfl⟩|⟨rfl,rfl,rfl,rfl⟩|⟨rfl,rfl,rfl,rfl⟩
     ·omega
     all_goals
      rcases numA7 ha with av|av|av|av|av|av|av|av<;>omega
    unfold y at cutWM1
    linarith
   ·rcases h7 h u.1 with h7|h7
    ·have modH:(y+64)%3=0:=by clear * - yi h range;omega
     have cutWM1:0≤-1867248*a+1511820*y+30312*H-2667600*e-3209472*v+5959656*i-2726568*b:=by
      clear * - he hi hv b0 bi ie ha va hy hy3 hy' py modH rlo rhi
      clear_value y
      rcases numOpt50 he hi hv b0 bi ie va with ⟨rfl,rfl,rfl,rfl,rfl⟩|⟨rfl,rfl,rfl,rfl⟩|⟨rfl,rfl,rfl,rfl⟩|⟨rfl,rfl,rfl,rfl⟩|⟨rfl,rfl,rfl,rfl⟩
      ·omega
      all_goals
       rcases numA7 ha with av|av|av|av|av|av|av|av<;>omega
     unfold y at cutWM1
     linarith
    ·linarith
  ·have vm:=hmt (by linarith)
   rcases hmt2 h.1 with u|u|u
   ·linarith
   ·linarith
   ·linarith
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
theorem branch32Big {db dt H degR zDen degK degU degY nLow nOne nThree K c Λ xT V low joint S:ℤ}
  (hk:2*K=degK)
  (hc:4*c≤4*zDen+degY)
  (hl:Λ ≤ -H)
  (hi:low≤nLow)
  (hs41:4*S≤21*(8*zDen+(degY-4*zDen))+12*max 0 (8*zDen+2*degK-4*degU-4*degR))
  (all: ∀ (t':ℤ) (P:Weight),Range43 t' H→(t'= -512→zDen=0)→P.V=0→0≤ P.A∧0≤ P.B∧P.C≤ P.B →
   Valid45 t' gSpec45 P→0≤ P.score (K-2*db-dt) (degU-db-dt) (524288+zDen-degR+db) (524288+zDen) degY c Λ xT V zDen nThree low nOne joint S)
  (minY:4*zDen+2*H≤ degY)
  (hh:H=32) (b1:15104≤ degY):
  GrowsMove48 db dt degR zDen degK degU degY nLow nOne nThree:=by
 have paid0:=all 32 ⟨108701,138308,61447,74645,247000,227,7719,0,0,0,295165,493723,323570,0,4864⟩ (by simpa [Range43] using hh) (fun h=> by omega) rfl (by decide) validG4832BigK2
 simp only[Weight.score] at paid0
 have paid1:=all 32 ⟨10869,13862,6152,7440,24700,24,772,0,0,0,49070,64744,32357,0,486⟩ (by simpa [Range43] using hh) (fun h=> by omega) rfl (by decide) validG4832BigK4
 simp only[Weight.score] at paid1
 have paid2:=all 32 ⟨31806,42311,20062,20893,74100,625,1723,0,0,0,89152,165546,75738,0,1557⟩ (by simpa [Range43] using hh) (fun h=> by omega) rfl (by decide) validG4832BigK5
 simp only[Weight.score] at paid2
 have paid3:=all 32 ⟨31932,42199,19824,21104,74100,544,1810,0,0,0,89210,84144,0,0,1543⟩ (by simpa [Range43] using hh) (fun h=> by omega) rfl (by decide) validG4832BigK6
 simp only[Weight.score] at paid3
 have level:32≤ H:=by clear * - hh;omega
 have b0:4*zDen+64≤ degY:=by linarith only[minY,level]
 rcases le_total (8*zDen+2*degK-4*degU-4*degR) 0 with cut|cut
 ·rw[max_eq_left cut] at hs41
  have q0:285406598016+134884*zDen+885629*degY+1180660*nThree+1294280*nOne≤217402*(degK-4*db-2*dt)+553232*(degU-db-dt)+245788*(degR-db)+1974892*nLow:=by
   linarith only[hk,hc,hl,hi,paid0,hs41,level]
  have q1:14252294400+6724*zDen+44285*degY+98140*nThree+64714*nOne≤10869*(degK-4*db-2*dt)+27724*(degU-db-dt)+12304*(degR-db)+129488*nLow:=by
   linarith only[hk,hc,hl,hi,paid1,hs41,level]
  have q2:42944540352+15266*zDen+131539*degY+178304*nThree+151476*nOne≤31806*(degK-4*db-2*dt)+84622*(degU-db-dt)+40124*(degR-db)+331092*nLow:=by
   linarith only[hk,hc,hl,hi,paid2,hs41,level]
  have q3:85832468736+31924*zDen+263453*degY+356840*nThree≤63864*(degK-4*db-2*dt)+168796*(degU-db-dt)+79296*(degR-db)+336576*nLow:=by
   linarith only[hk,hc,hl,hi,paid3,hs41,level]
  exact .c2m0 (by exact_mod_cast b0) (by exact_mod_cast b1) (by exact_mod_cast cut) (by exact_mod_cast q0) (by exact_mod_cast q1) (by exact_mod_cast q2) (by exact_mod_cast q3)
 ·rw[max_eq_right cut] at hs41
  have q0:285406598016-332060*zDen+885629*degY+1180660*nThree+1294280*nOne≤334138*(degK-4*db-2*dt)+319760*(degU-db-dt)+12316*(degR-db)+1974892*nLow:=by
   linarith only[hk,hc,hl,hi,paid0,hs41,level]
  have q1:14252294400-16604*zDen+44285*degY+98140*nThree+64714*nOne≤16701*(degK-4*db-2*dt)+16060*(degU-db-dt)+640*(degR-db)+129488*nLow:=by
   linarith only[hk,hc,hl,hi,paid1,hs41,level]
  have q2:42944540352-59470*zDen+131539*degY+178304*nThree+151476*nOne≤50490*(degK-4*db-2*dt)+47254*(degU-db-dt)+2756*(degR-db)+331092*nLow:=by
   linarith only[hk,hc,hl,hi,paid2,hs41,level]
  have q3:85832468736-116204*zDen+263453*degY+356840*nThree≤100896*(degK-4*db-2*dt)+94732*(degU-db-dt)+5232*(degR-db)+336576*nLow:=by
   linarith only[hk,hc,hl,hi,paid3,hs41,level]
  exact .c2m1 (by exact_mod_cast b0) (by exact_mod_cast b1) (by exact_mod_cast cut) (by exact_mod_cast q0) (by exact_mod_cast q1) (by exact_mod_cast q2) (by exact_mod_cast q3)
