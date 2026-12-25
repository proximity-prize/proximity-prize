import ProximityPrize.SubmissionBinaryLower.PriceFacts50
import ProximityPrize.SubmissionBinaryLower.EDApplyFast47
set_option linter.all false

set_option Elab.async false
namespace ProximityPrize.SubmissionBinaryLower.B6430Wall1R
set_option maxHeartbeats 16000000
set_option maxRecDepth 5000
open Point39
section
theorem Point39.validPE48High128BigR0:ValidED47 128 3 (dSpec47 3) ⟨3311518,4098783,2648968,1533736,7410000,444415,0,15571,0,0,10965549,13311590,6971917,0,17705⟩:=by
 constructor
 ·intro K r w e v i a H c L xT yT b z q range b0 bi so src hz hsp mod16 hw gap hn hv3 cost
  rcases q with ⟨hH,hc,hL,hX,he,hi,hv,hr,ha,hK,hs,hv1,he1,hp⟩
  simp only[Weight.localPrice]
  norm_num[Range43] at range
  norm_num[ZeroED47,oneED47] at cost
  clear hsp
  have zlo:128≤H:=by clear * - range;omega
  have vre:e+2*v≤r:=by clear * - hr hp he hv hv3 hi;by_cases h:v=1<;>omega
  have vrw:e+2*v-i≤r-w:=by clear * - hi hv hw hv3 gap he;by_cases h:v=1<;>omega
  have vk:2*v-i≤K:=by clear * - hi hK hv hv1 hv3;omega
  have vw:v-i≤K+w:=by
   clear * - hi hK hn hv hv3 vk
   by_cases vv:v=1
   ·have:=hv3 vv
    by_cases neg:w<0
    ·have:=(hv3 vv).2.2.2 neg
     omega
    omega
   omega
  have vi0:i+v+e≤1:=by
   clear * - hi hv hv3 src he
   by_cases vv:v=1
   ·have:=hv3 vv;omega
   by_cases ii:i=1
   ·have:=src ii;omega
   omega
  have pos:3311518*(K-r+w)≤3311518*K+4098783*r-2648968*w-7410000*e-10965549*v+13311590*i-6971917*b:=by
   linarith
  have neg: -4098783*(K-r+w)-7410000≤3311518*K+4098783*r-2648968*w-7410000*e-10965549*v+13311590*i-6971917*b:=by
   linarith
  have negE:(K-r+w)%2=0 → -4098783*(K-r+w)≤3311518*K+4098783*r-2648968*w-7410000*e-10965549*v+13311590*i-6971917*b:=by
   intro tm
   have hk:e+2*v-i≤K:=by
    clear * - vk tm hi hv hp he so b0 hn hv3 src
    by_cases h:v=1
    ·have:=hv3 h;omega
    by_cases h:i=1
    ·have:=src h;omega
    omega
   have hu:e+2*v≤K+w:=by
    clear * - tm hp he vw vi0 hi hv
    omega
   linarith
  rcases cost with h|h|h|h|h|h
  ·have bg:=negE (by clear * - h mod16;omega)
   linarith
  ·linarith
  ·linarith
  ·have bg:=negE (by clear * - h mod16;omega)
   linarith
  ·have bg:=negE (by clear * - h mod16;omega)
   linarith
  ·by_cases eq:4*(K-r+w)= -2*H
   ·have bg:=negE (by clear * - eq mod16;omega)
    linarith
   have more:4*(K-r+w)≤ -2*H-4:=by clear * - h eq mod16;omega
   linarith
 ·intro K r w G e v i a H c L xT yT b z q range b0 bi so src sv hz evenH hG hw hcase parity hfar hY
  have qn50:=q
  rcases q with ⟨hH,hc,hL,hX,he,hi,hv,hr,ha,hK,hs,hv1,he1,hp⟩
  simp only[Weight.localPrice]
  norm_num[Range43] at range
  norm_num[FarED47] at hY
  obtain ⟨va,residual,rG,re⟩:=numFar50 qn50 b0 bi so evenH hG hw hcase
  clear qn50
  have lo:128≤H:=by clear * - range;omega
  have hiH:H≤128:=by clear * - range;omega
  rcases hY with hY|hY
  ·have hq:=hfar (by clear * - hH hY;omega)
   rcases hq with xf|xf<;>rcases hcase with h|h <;>
    linarith
  rcases hcase with h|h
  ·linarith
  ·rcases parity with pa|pa|pa<;>linarith
 ·intro K r w G e v i a H c L xT yT b z q range b0 bi so src hz hG hkw hs3 hv3 hL0 hX0 hN
  have qn50:=q
  rcases q with ⟨hH,hc,hL,hX,he,hi,hv,hr,ha,hK,hs,hv1,he1,hp⟩
  simp only[Weight.localPrice]
  norm_num[Range43] at range
  simp only[Near,dSpec47] at hN
  obtain ⟨M,hM,hML,hMX,hhi,hY0,hY1⟩:=hN
  obtain ⟨hre,hir,hrv,hw1⟩:=numNear50 qn50 src hs3 hv3
  clear qn50
  have lo:128≤H:=by clear * - range;omega
  have hiH:H≤128:=by clear * - range;omega
  have hf:0≤3311518*K+4098783*r-2648968*w-7410000*e-10965549*v+13311590*i-6971917*b:=by
   have hpe2:e+2*v≤r∧e+2*v-i≤r-w:=by
    clear * - he hr hs3 hp hv3 hi hv
    by_cases vv:v=1
    ·have u:=hv3.2 vv
     omega
    omega
   linarith
  rcases hG with h|h|h
  ·have hd:=hY1 h
   clear hY0 hY1 hhi
   rcases hd with u|u|u|u
   ·rcases hM with hm|hm<;>linarith
   ·rcases hM with hm|hm<;>linarith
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
    linarith
   ·linarith
   ·have hh:=hhi big
    linarith
   ·linarith
  ·have hY:=hY0 (by clear * - h hH;omega)
   clear hY0 hY1
   rcases hM with hm|hm<;>by_cases big:4*G-H<M
   ·have hh:=hhi big
    linarith
   ·linarith
   ·have hh:=hhi big
    linarith
   ·linarith
 ·intro K r w G e v i a H c L xT yT b z q range b0 bi so src sv hz hmc hw hwr h2r h5 hmt hmt2 hmt3 ht h7
  have qn50:=q
  rcases q with ⟨hH,hc,hL,hX,he,hi,hv,hr,ha,hK,hs,hv1,he1,hp⟩
  simp only[Weight.localPrice]
  norm_num[Range43] at range
  simp only[Main,dSpec47] at hmt ht
  have rlo:128≤ H:=by clear * - range;omega
  have rhi:H≤128:=by clear * - range;omega
  let s:=2*K-w+3*i-4*v-b
  let y:=3*r-2*G
  obtain ⟨hs0,hy,hy',py,hy3,ext,va,sy,yi,ie⟩:=numMain50 qn50 b0 bi so src sv hwr h2r h5 s y rfl rfl
  clear qn50
  have cutU:0≤160449444*s+123719172*a+2654424*H-444600000*e-16135164*v+317347068*i-257865576*b:=by
   clear * - he hi hv b0 bi ie ha va hs0 sy rlo rhi
   clear_value s
   by_cases vv:v=1
   ·have:=va vv
    omega
   by_cases ii:i=1
   ·by_cases bb:b=1<;>first | omega | (rcases numA7 ha with av|av|av|av|av|av|av|av<;>omega)
   by_cases ee:e=1<;>omega
  unfold s at cutU
  have cutW:0≤-214577496*a+160449444*y+1966842*H-266760000*e-394759764*v+479217240*i-250989012*b:=by
   clear * - he hi hv b0 bi ie ha va hy hy3 hy' py rlo rhi
   clear_value y
   by_cases vv:v=1
   ·have:=va vv
    omega
   by_cases ii:i=1
   ·by_cases bb:b=1<;>first | omega | (rcases numA7 ha with av|av|av|av|av|av|av|av<;>omega)
   rcases numA7 ha with av|av|av|av|av|av|av|av<;>by_cases ee:e=1<;>omega
  unfold y at cutW
  have cutY:0≤-5959254*a+10183984*y+3739888*H-44460000*e-26055078*v+50065878*i-31896948*b:=by
   clear * - he hi hv b0 bi ie ha va hy hy3 hy' py rlo rhi
   clear_value y
   by_cases vv:v=1
   ·have:=va vv
    omega
   by_cases ii:i=1
   ·by_cases bb:b=1<;>first | omega | (rcases numA7 ha with av|av|av|av|av|av|av|av<;>omega)
   by_cases ee:e=1<;>omega
  unfold y at cutY
  rcases hmc with h|h|h|h
  ·obtain u|u|u|u|u|u|u|u:=ht h
   ·linarith
   ·linarith
   ·linarith
   ·linarith
   ·have modL:(s+3*a-3*i+4*v+b+2-5*e)%10=0:=by
     unfold s
     clear * - hp hwr h range u
     omega
    have cutUM4:0≤160449444*s+123719172*a+2527716*H-444600000*e-16135164*v+317347068*i-257865576*b:=by
     clear * - he hi hv b0 bi ie ha va hs0 modL rlo rhi
     clear_value s
     rcases numOpt50 he hi hv b0 bi ie va with ⟨rfl,rfl,rfl,rfl,rfl⟩|⟨rfl,rfl,rfl,rfl⟩|⟨rfl,rfl,rfl,rfl⟩|⟨rfl,rfl,rfl,rfl⟩|⟨rfl,rfl,rfl,rfl⟩
     ·omega
     all_goals
      rcases numA4 ha with av|av|av|av|av<;>omega
    unfold s at cutUM4
    linarith
   ·linarith
   ·linarith
   ·rcases h7 h u.1 with h7|h7
    ·linarith
    ·linarith
  ·have vm:=hmt (by linarith)
   rcases hmt2 h.1 with u|u|u
   ·linarith
   ·linarith
   ·linarith
  ·have vm:=hmt (by linarith)
   rcases hmt3 h.1 with u|u|u
   ·linarith
   ·have modL:(s+3*a-3*i+4*v+b+0-5*e)%10=0:=by
     unfold s
     clear * - hp hwr h range u
     omega
    have cutUM16:0≤160449444*s+123719172*a+62460*H-444600000*e-16135164*v+317347068*i-257865576*b:=by
     clear * - he hi hv b0 bi ie ha va hs0 modL rlo rhi
     clear_value s
     rcases numOpt50 he hi hv b0 bi ie va with ⟨rfl,rfl,rfl,rfl,rfl⟩|⟨rfl,rfl,rfl,rfl⟩|⟨rfl,rfl,rfl,rfl⟩|⟨rfl,rfl,rfl,rfl⟩|⟨rfl,rfl,rfl,rfl⟩
     ·omega
     all_goals
      rcases numA4 ha with av|av|av|av|av<;>omega
    unfold s at cutUM16
    linarith
   ·linarith
  ·have vm:=hmt (by linarith)
   by_cases lg:G≤5*H
   all_goals linarith
end
section
theorem Point39.validPE48High128MidR2:ValidED47 128 3 (dSpec47 3) ⟨1104368,1366233,898158,517212,2433763,187071,2653,4607,0,0,2951650,5664524,3193923,2915414,5871⟩:=by
 constructor
 ·intro K r w e v i a H c L xT yT b z q range b0 bi so src hz hsp mod16 hw gap hn hv3 cost
  rcases q with ⟨hH,hc,hL,hX,he,hi,hv,hr,ha,hK,hs,hv1,he1,hp⟩
  simp only[Weight.localPrice]
  norm_num[Range43] at range
  norm_num[ZeroED47,oneED47] at cost
  clear hsp
  have zlo:128≤H:=by clear * - range;omega
  have vre:e+2*v≤r:=by clear * - hr hp he hv hv3 hi;by_cases h:v=1<;>omega
  have vrw:e+2*v-i≤r-w:=by clear * - hi hv hw hv3 gap he;by_cases h:v=1<;>omega
  have vk:2*v-i≤K:=by clear * - hi hK hv hv1 hv3;omega
  have vw:v-i≤K+w:=by
   clear * - hi hK hn hv hv3 vk
   by_cases vv:v=1
   ·have:=hv3 vv
    by_cases neg:w<0
    ·have:=(hv3 vv).2.2.2 neg
     omega
    omega
   omega
  have vi0:i+v+e≤1:=by
   clear * - hi hv hv3 src he
   by_cases vv:v=1
   ·have:=hv3 vv;omega
   by_cases ii:i=1
   ·have:=src ii;omega
   omega
  have pos:1104368*(K-r+w)≤1104368*K+1366233*r-898158*w-2433763*e-2951650*v+5664524*i-3193923*b:=by
   linarith
  have neg: -1366233*(K-r+w)-2433763≤1104368*K+1366233*r-898158*w-2433763*e-2951650*v+5664524*i-3193923*b:=by
   linarith
  have negE:(K-r+w)%2=0 → -1366233*(K-r+w)≤1104368*K+1366233*r-898158*w-2433763*e-2951650*v+5664524*i-3193923*b:=by
   intro tm
   have hk:e+2*v-i≤K:=by
    clear * - vk tm hi hv hp he so b0 hn hv3 src
    by_cases h:v=1
    ·have:=hv3 h;omega
    by_cases h:i=1
    ·have:=src h;omega
    omega
   have hu:e+2*v≤K+w:=by
    clear * - tm hp he vw vi0 hi hv
    omega
   linarith
  rcases cost with h|h|h|h|h|h
  ·have bg:=negE (by clear * - h mod16;omega)
   linarith
  ·linarith
  ·linarith
  ·have bg:=negE (by clear * - h mod16;omega)
   linarith
  ·have bg:=negE (by clear * - h mod16;omega)
   linarith
  ·by_cases eq:4*(K-r+w)= -2*H
   ·have bg:=negE (by clear * - eq mod16;omega)
    linarith
   have more:4*(K-r+w)≤ -2*H-4:=by clear * - h eq mod16;omega
   linarith
 ·intro K r w G e v i a H c L xT yT b z q range b0 bi so src sv hz evenH hG hw hcase parity hfar hY
  have qn50:=q
  rcases q with ⟨hH,hc,hL,hX,he,hi,hv,hr,ha,hK,hs,hv1,he1,hp⟩
  simp only[Weight.localPrice]
  norm_num[Range43] at range
  norm_num[FarED47] at hY
  obtain ⟨va,residual,rG,re⟩:=numFar50 qn50 b0 bi so evenH hG hw hcase
  clear qn50
  have lo:128≤H:=by clear * - range;omega
  have hiH:H≤128:=by clear * - range;omega
  rcases hY with hY|hY
  ·have hq:=hfar (by clear * - hH hY;omega)
   rcases hq with xf|xf<;>rcases hcase with h|h <;>
    linarith
  rcases hcase with h|h
  ·linarith
  ·rcases parity with pa|pa|pa<;>linarith
 ·intro K r w G e v i a H c L xT yT b z q range b0 bi so src hz hG hkw hs3 hv3 hL0 hX0 hN
  have qn50:=q
  rcases q with ⟨hH,hc,hL,hX,he,hi,hv,hr,ha,hK,hs,hv1,he1,hp⟩
  simp only[Weight.localPrice]
  norm_num[Range43] at range
  simp only[Near,dSpec47] at hN
  obtain ⟨M,hM,hML,hMX,hhi,hY0,hY1⟩:=hN
  obtain ⟨hre,hir,hrv,hw1⟩:=numNear50 qn50 src hs3 hv3
  clear qn50
  have lo:128≤H:=by clear * - range;omega
  have hiH:H≤128:=by clear * - range;omega
  have hf:0≤1104368*K+1366233*r-898158*w+481651*e-2951650*v+5664524*i-3193923*b:=by
   clear * - hkw he hi hv hr hs3 b0 bi hp hre hrv hw1 src hv3
   by_cases sm:r≤1
   ·by_cases rr:r=1
    ·have:=hw1 rr
     omega
    omega
   by_cases odd:e=1
   ·have ge:3≤ r:=by omega
    linarith
   have even:e=0:=by omega
   linarith
  rcases hG with h|h|h
  ·have hd:=hY1 h
   clear hY0 hY1 hhi
   rcases hd with u|u|u|u
   ·rcases hM with hm|hm<;>linarith
   ·rcases hM with hm|hm<;>linarith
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
    linarith
   ·linarith
   ·have hh:=hhi big
    linarith
   ·linarith
  ·have hY:=hY0 (by clear * - h hH;omega)
   clear hY0 hY1
   rcases hM with hm|hm<;>by_cases big:4*G-H<M
   ·have hh:=hhi big
    linarith
   ·linarith
   ·have hh:=hhi big
    linarith
   ·linarith
 ·intro K r w G e v i a H c L xT yT b z q range b0 bi so src sv hz hmc hw hwr h2r h5 hmt hmt2 hmt3 ht h7
  have qn50:=q
  rcases q with ⟨hH,hc,hL,hX,he,hi,hv,hr,ha,hK,hs,hv1,he1,hp⟩
  simp only[Weight.localPrice]
  norm_num[Range43] at range
  simp only[Main,dSpec47] at hmt ht
  have rlo:128≤ H:=by clear * - range;omega
  have rhi:H≤128:=by clear * - range;omega
  let s:=2*K-w+3*i-4*v-b
  let y:=3*r-2*G
  obtain ⟨hs0,hy,hy',py,hy3,ext,va,sy,yi,ie⟩:=numMain50 qn50 b0 bi so src sv hwr h2r h5 s y rfl rfl
  clear qn50
  have cutU:0≤53677524*s+40881012*a+40140*H+28899060*e+37611096*v+178838868*i-137957856*b:=by
   clear * - he hi hv b0 bi ie ha va hs0 sy rlo rhi
   clear_value s
   by_cases vv:v=1
   ·have:=va vv
    omega
   by_cases ii:i=1
   ·by_cases bb:b=1<;>first | omega | (rcases numA7 ha with av|av|av|av|av|av|av|av<;>omega)
   by_cases ee:e=1<;>omega
  unfold s at cutU
  have cutW:0≤-72090936*a+53677524*y+3857712*H+17339436*e-106259400*v+203922864*i-114981228*b:=by
   clear * - he hi hv b0 bi ie ha va hy hy3 hy' py rlo rhi
   clear_value y
   by_cases vv:v=1
   ·have:=va vv
    omega
   by_cases ii:i=1
   ·by_cases bb:b=1<;>first | omega | (rcases numA7 ha with av|av|av|av|av|av|av|av<;>omega)
   by_cases ee:e=1<;>omega
  unfold y at cutW
  have cutY:0≤-2075844*a+3424414*y+1401514*H+2889906*e-4457484*v+24047832*i-15850434*b:=by
   clear * - he hi hv b0 bi ie ha va hy hy3 hy' py rlo rhi
   clear_value y
   by_cases vv:v=1
   ·have:=va vv
    omega
   by_cases ii:i=1
   ·by_cases bb:b=1<;>first | omega | (rcases numA7 ha with av|av|av|av|av|av|av|av<;>omega)
   by_cases ee:e=1<;>omega
  unfold y at cutY
  rcases hmc with h|h|h|h
  ·obtain u|u|u|u|u|u|u|u:=ht h
   ·linarith
   ·linarith
   ·linarith
   ·linarith
   ·have modL:(s+3*a-3*i+4*v+b+2-5*e)%10=0:=by
     unfold s
     clear * - hp hwr h range u
     omega
    have cutUM4:0≤53677524*s+40881012*a-503364*H+28899060*e+37611096*v+178838868*i-137957856*b:=by
     clear * - he hi hv b0 bi ie ha va hs0 modL rlo rhi
     clear_value s
     by_cases vv:v=1
     ·have:=va vv
      omega
     by_cases ii:i=1
     ·by_cases bb:b=1<;>first | omega | (rcases numA7 ha with av|av|av|av|av|av|av|av<;>omega)
     rcases numA7 ha with av|av|av|av|av|av|av|av<;>by_cases ee:e=1<;>omega
    unfold s at cutUM4
    linarith
   ·have modL:(s+3*a-3*i+4*v+b+8-5*e)%10=0:=by
     unfold s
     clear * - hp hwr h range u
     omega
    have cutUM5:0≤53677524*s+40881012*a-796086*H+28899060*e+37611096*v+178838868*i-137957856*b:=by
     clear * - he hi hv b0 bi ie ha va hs0 modL rlo rhi
     clear_value s
     rcases numOpt50 he hi hv b0 bi ie va with ⟨rfl,rfl,rfl,rfl,rfl⟩|⟨rfl,rfl,rfl,rfl⟩|⟨rfl,rfl,rfl,rfl⟩|⟨rfl,rfl,rfl,rfl⟩|⟨rfl,rfl,rfl,rfl⟩
     ·omega
     all_goals
      rcases numA4 ha with av|av|av|av|av<;>omega
    unfold s at cutUM5
    linarith
   ·linarith
   ·rcases h7 h u.1 with h7|h7
    ·have modH:(y+256)%3=0:=by clear * - yi h range;omega
     have cutWM1:0≤-72090936*a+53677524*y-247980*H+17339436*e-106259400*v+203922864*i-114981228*b:=by
      clear * - he hi hv b0 bi ie ha va hy hy3 hy' py modH rlo rhi
      clear_value y
      by_cases vv:v=1
      ·have:=va vv
       omega
      by_cases ii:i=1
      ·by_cases bb:b=1<;>first | omega | (rcases numA7 ha with av|av|av|av|av|av|av|av<;>omega)
      rcases numA7 ha with av|av|av|av|av|av|av|av<;>by_cases ee:e=1<;>omega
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
end
section
theorem Point39.validPE49Flat1024OneR0:ValidED47 1024 0 (dSpec47 0) ⟨116133,131068,56573,84456,247000,4940,9151,3872,0,0,363190,436558,176859,363191,433⟩:=by
 constructor
 ·intro K r w e v i a H c L xT yT b z q range b0 bi so src hz hsp mod16 hw gap hn hv3 cost
  rcases q with ⟨hH,hc,hL,hX,he,hi,hv,hr,ha,hK,hs,hv1,he1,hp⟩
  simp only[Weight.localPrice]
  norm_num[Range43] at range
  norm_num[ZeroED47,oneED47] at cost
  clear hsp
  have zlo:1024≤H:=by clear * - range;omega
  have vre:e+2*v≤r:=by clear * - hr hp he hv hv3 hi;by_cases h:v=1<;>omega
  have vrw:e+2*v-i≤r-w:=by clear * - hi hv hw hv3 gap he;by_cases h:v=1<;>omega
  have vk:2*v-i≤K:=by clear * - hi hK hv hv1 hv3;omega
  have vw:v-i≤K+w:=by
   clear * - hi hK hn hv hv3 vk
   by_cases vv:v=1
   ·have:=hv3 vv
    by_cases neg:w<0
    ·have:=(hv3 vv).2.2.2 neg
     omega
    omega
   omega
  have vi0:i+v+e≤1:=by
   clear * - hi hv hv3 src he
   by_cases vv:v=1
   ·have:=hv3 vv;omega
   by_cases ii:i=1
   ·have:=src ii;omega
   omega
  have pos:116133*(K-r+w)≤116133*K+131068*r-56573*w-247000*e-363190*v+436558*i-176859*b:=by
   linarith
  have neg: -131068*(K-r+w)-247000≤116133*K+131068*r-56573*w-247000*e-363190*v+436558*i-176859*b:=by
   linarith
  have negE:(K-r+w)%2=0 → -131068*(K-r+w)≤116133*K+131068*r-56573*w-247000*e-363190*v+436558*i-176859*b:=by
   intro tm
   have hk:e+2*v-i≤K:=by
    clear * - vk tm hi hv hp he so b0 hn hv3 src
    by_cases h:v=1
    ·have:=hv3 h;omega
    by_cases h:i=1
    ·have:=src h;omega
    omega
   have hu:e+2*v≤K+w:=by
    clear * - tm hp he vw vi0 hi hv
    omega
   linarith
  rcases cost with h|h|h|h|h|h
  ·have bg:=negE (by clear * - h mod16;omega)
   linarith
  ·linarith
  ·linarith
  ·have bg:=negE (by clear * - h mod16;omega)
   linarith
  ·have bg:=negE (by clear * - h mod16;omega)
   linarith
  ·by_cases eq:4*(K-r+w)= -2*H
   ·have bg:=negE (by clear * - eq mod16;omega)
    linarith
   have more:4*(K-r+w)≤ -2*H-4:=by clear * - h eq mod16;omega
   linarith
 ·intro K r w G e v i a H c L xT yT b z q range b0 bi so src sv hz evenH hG hw hcase parity hfar hY
  have qn50:=q
  rcases q with ⟨hH,hc,hL,hX,he,hi,hv,hr,ha,hK,hs,hv1,he1,hp⟩
  simp only[Weight.localPrice]
  norm_num[Range43] at range
  norm_num[FarED47] at hY
  obtain ⟨va,residual,rG,re⟩:=numFar50 qn50 b0 bi so evenH hG hw hcase
  clear qn50
  have lo:1024≤H:=by clear * - range;omega
  have hiH:H≤1024:=by clear * - range;omega
  rcases hY with hY|hY
  ·have hq:=hfar (by clear * - hH hY;omega)
   rcases hq with xf|xf<;>rcases hcase with h|h <;>
    linarith
  rcases hcase with h|h
  ·linarith
  ·rcases parity with pa|pa|pa<;>linarith
 ·intro K r w G e v i a H c L xT yT b z q range b0 bi so src hz hG hkw hs3 hv3 hL0 hX0 hN
  have qn50:=q
  rcases q with ⟨hH,hc,hL,hX,he,hi,hv,hr,ha,hK,hs,hv1,he1,hp⟩
  simp only[Weight.localPrice]
  norm_num[Range43] at range
  simp only[Near,dSpec47] at hN
  obtain ⟨M,hM,hML,hMX,hhi,hY0,hY1⟩:=hN
  obtain ⟨hre,hir,hrv,hw1⟩:=numNear50 qn50 src hs3 hv3
  clear qn50
  have lo:1024≤H:=by clear * - range;omega
  have hiH:H≤1024:=by clear * - range;omega
  have hf:0≤116133*K+131068*r-56573*w+116191*e-363190*v+436558*i-176859*b:=by
   clear * - hkw he hi hv hr hs3 b0 bi hp hre hrv hw1 src hv3
   by_cases sm:r≤1
   ·by_cases rr:r=1
    ·have:=hw1 rr
     omega
    omega
   by_cases odd:e=1
   ·have ge:3≤ r:=by omega
    linarith
   have even:e=0:=by omega
   linarith
  rcases hG with h|h|h
  ·have hd:=hY1 h
   clear hY0 hY1 hhi
   rcases hd with u|u|u|u
   ·rcases hM with hm|hm<;>linarith
   ·rcases hM with hm|hm<;>linarith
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
    linarith
   ·linarith
   ·have hh:=hhi big
    linarith
   ·linarith
  ·have hY:=hY0 (by clear * - h hH;omega)
   clear hY0 hY1
   rcases hM with hm|hm<;>by_cases big:4*G-H<M
   ·have hh:=hhi big
    linarith
   ·linarith
   ·have hh:=hhi big
    linarith
   ·linarith
 ·intro K r w G e v i a H c L xT yT b z q range b0 bi so src sv hz hmc hw hwr h2r h5 hmt hmt2 hmt3 ht h7
  have qn50:=q
  rcases q with ⟨hH,hc,hL,hX,he,hi,hv,hr,ha,hK,hs,hv1,he1,hp⟩
  simp only[Weight.localPrice]
  norm_num[Range43] at range
  simp only[Main,dSpec47] at hmt ht
  have rlo:1024≤ H:=by clear * - range;omega
  have rhi:H≤1024:=by clear * - range;omega
  let s:=2*K-w+3*i-4*v-b
  let y:=3*r-2*G
  obtain ⟨hs0,hy,hy',py,hy3,ext,va,sy,yi,ie⟩:=numMain50 qn50 b0 bi so src sv hwr h2r h5 s y rfl rfl
  clear qn50
  have cutU:0≤5038884*s+4754292*a+4023*H+6971460*e-1635864*v+11076828*i-5572656*b:=by
   clear * - he hi hv b0 bi ie ha va hs0 sy rlo rhi
   clear_value s
   by_cases vv:v=1
   ·have:=va vv
    omega
   by_cases ii:i=1
   ·by_cases bb:b=1<;>first | omega | (rcases numA7 ha with av|av|av|av|av|av|av|av<;>omega)
   by_cases ee:e=1<;>omega
  unfold s at cutU
  have cutW:0≤-6217416*a+5038884*y+1287*H+4182876*e-13074840*v+15716088*i-6366924*b:=by
   clear * - he hi hv b0 bi ie ha va hy hy3 hy' py rlo rhi
   clear_value y
   by_cases vv:v=1
   ·have:=va vv
    omega
   by_cases ii:i=1
   ·by_cases bb:b=1<;>first | omega | (rcases numA7 ha with av|av|av|av|av|av|av|av<;>omega)
   by_cases ee:e=1<;>omega
  unfold y at cutW
  have cutY:0≤8961*a+259149*y+62382*H+697146*e-785544*v+1574151*i-712755*b:=by
   clear * - he hi hv b0 bi ie ha va hy hy3 hy' py rlo rhi
   clear_value y
   by_cases vv:v=1
   ·have:=va vv
    omega
   by_cases ii:i=1
   ·by_cases bb:b=1<;>first | omega | (rcases numA7 ha with av|av|av|av|av|av|av|av<;>omega)
   by_cases ee:e=1<;>omega
  unfold y at cutY
  rcases hmc with h|h|h|h
  ·obtain u|u|u|u|u|u|u|u:=ht h
   ·linarith
   ·linarith
   ·linarith
   ·linarith
   ·linarith
   ·linarith
   ·linarith
   ·rcases h7 h u.1 with h7|h7
    ·linarith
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
end
section
theorem Point39.validPE49Flat256FiveR0:ValidED47 256 0 (dSpec47 0) ⟨115792,131409,56601,84729,247000,5064,9342,3760,0,0,376801,436670,170854,228386,431⟩:=by
 constructor
 ·intro K r w e v i a H c L xT yT b z q range b0 bi so src hz hsp mod16 hw gap hn hv3 cost
  rcases q with ⟨hH,hc,hL,hX,he,hi,hv,hr,ha,hK,hs,hv1,he1,hp⟩
  simp only[Weight.localPrice]
  norm_num[Range43] at range
  norm_num[ZeroED47,oneED47] at cost
  clear hsp
  have zlo:256≤H:=by clear * - range;omega
  have vre:e+2*v≤r:=by clear * - hr hp he hv hv3 hi;by_cases h:v=1<;>omega
  have vrw:e+2*v-i≤r-w:=by clear * - hi hv hw hv3 gap he;by_cases h:v=1<;>omega
  have vk:2*v-i≤K:=by clear * - hi hK hv hv1 hv3;omega
  have vw:v-i≤K+w:=by
   clear * - hi hK hn hv hv3 vk
   by_cases vv:v=1
   ·have:=hv3 vv
    by_cases neg:w<0
    ·have:=(hv3 vv).2.2.2 neg
     omega
    omega
   omega
  have vi0:i+v+e≤1:=by
   clear * - hi hv hv3 src he
   by_cases vv:v=1
   ·have:=hv3 vv;omega
   by_cases ii:i=1
   ·have:=src ii;omega
   omega
  have pos:115792*(K-r+w)≤115792*K+131409*r-56601*w-247000*e-376801*v+436670*i-170854*b:=by
   linarith
  have neg: -131409*(K-r+w)-247000≤115792*K+131409*r-56601*w-247000*e-376801*v+436670*i-170854*b:=by
   linarith
  have negE:(K-r+w)%2=0 → -131409*(K-r+w)≤115792*K+131409*r-56601*w-247000*e-376801*v+436670*i-170854*b:=by
   intro tm
   have hk:e+2*v-i≤K:=by
    clear * - vk tm hi hv hp he so b0 hn hv3 src
    by_cases h:v=1
    ·have:=hv3 h;omega
    by_cases h:i=1
    ·have:=src h;omega
    omega
   have hu:e+2*v≤K+w:=by
    clear * - tm hp he vw vi0 hi hv
    omega
   linarith
  rcases cost with h|h|h|h|h|h
  ·have bg:=negE (by clear * - h mod16;omega)
   linarith
  ·linarith
  ·linarith
  ·have bg:=negE (by clear * - h mod16;omega)
   linarith
  ·have bg:=negE (by clear * - h mod16;omega)
   linarith
  ·by_cases eq:4*(K-r+w)= -2*H
   ·have bg:=negE (by clear * - eq mod16;omega)
    linarith
   have more:4*(K-r+w)≤ -2*H-4:=by clear * - h eq mod16;omega
   linarith
 ·intro K r w G e v i a H c L xT yT b z q range b0 bi so src sv hz evenH hG hw hcase parity hfar hY
  have qn50:=q
  rcases q with ⟨hH,hc,hL,hX,he,hi,hv,hr,ha,hK,hs,hv1,he1,hp⟩
  simp only[Weight.localPrice]
  norm_num[Range43] at range
  norm_num[FarED47] at hY
  obtain ⟨va,residual,rG,re⟩:=numFar50 qn50 b0 bi so evenH hG hw hcase
  clear qn50
  have lo:256≤H:=by clear * - range;omega
  have hiH:H≤256:=by clear * - range;omega
  rcases hY with hY|hY
  ·have hq:=hfar (by clear * - hH hY;omega)
   rcases hq with xf|xf<;>rcases hcase with h|h <;>
    linarith
  rcases hcase with h|h
  ·linarith
  ·rcases parity with pa|pa|pa<;>linarith
 ·intro K r w G e v i a H c L xT yT b z q range b0 bi so src hz hG hkw hs3 hv3 hL0 hX0 hN
  have qn50:=q
  rcases q with ⟨hH,hc,hL,hX,he,hi,hv,hr,ha,hK,hs,hv1,he1,hp⟩
  simp only[Weight.localPrice]
  norm_num[Range43] at range
  simp only[Near,dSpec47] at hN
  obtain ⟨M,hM,hML,hMX,hhi,hY0,hY1⟩:=hN
  obtain ⟨hre,hir,hrv,hw1⟩:=numNear50 qn50 src hs3 hv3
  clear qn50
  have lo:256≤H:=by clear * - range;omega
  have hiH:H≤256:=by clear * - range;omega
  have hf:0≤115792*K+131409*r-56601*w-18614*e-376801*v+436670*i-170854*b:=by
   clear * - hkw he hi hv hr hs3 b0 bi hp hre hrv hw1 src hv3
   by_cases sm:r≤1
   ·by_cases rr:r=1
    ·have:=hw1 rr
     omega
    omega
   by_cases odd:e=1
   ·have ge:3≤ r:=by omega
    linarith
   have even:e=0:=by omega
   linarith
  rcases hG with h|h|h
  ·have hd:=hY1 h
   clear hY0 hY1 hhi
   rcases hd with u|u|u|u
   ·rcases hM with hm|hm<;>linarith
   ·rcases hM with hm|hm<;>linarith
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
    linarith
   ·linarith
   ·have hh:=hhi big
    linarith
   ·linarith
  ·have hY:=hY0 (by clear * - h hH;omega)
   clear hY0 hY1
   rcases hM with hm|hm<;>by_cases big:4*G-H<M
   ·have hh:=hhi big
    linarith
   ·linarith
   ·have hh:=hhi big
    linarith
   ·linarith
 ·intro K r w G e v i a H c L xT yT b z q range b0 bi so src sv hz hmc hw hwr h2r h5 hmt hmt2 hmt3 ht h7
  have qn50:=q
  rcases q with ⟨hH,hc,hL,hX,he,hi,hv,hr,ha,hK,hs,hv1,he1,hp⟩
  simp only[Weight.localPrice]
  norm_num[Range43] at range
  simp only[Main,dSpec47] at hmt ht
  have rlo:256≤ H:=by clear * - range;omega
  have rhi:H≤256:=by clear * - range;omega
  let s:=2*K-w+3*i-4*v-b
  let y:=3*r-2*G
  obtain ⟨hs0,hy,hy',py,hy3,ext,va,sy,yi,ie⟩:=numMain50 qn50 b0 bi so src sv hwr h2r h5 s y rfl rfl
  clear qn50
  have cutU:0≤5035128*s+4761804*a+255060*H-1116840*e-2467548*v+11094816*i-5216112*b:=by
   clear * - he hi hv b0 bi ie ha va hs0 sy rlo rhi
   clear_value s
   by_cases vv:v=1
   ·have:=va vv
    omega
   by_cases ii:i=1
   ·by_cases bb:b=1<;>first | omega | (rcases numA7 ha with av|av|av|av|av|av|av|av<;>omega)
   by_cases ee:e=1<;>omega
  unfold s at cutU
  have cutW:0≤-6206148*a+5035128*y+1968*H-670104*e-13564836*v+15720120*i-6150744*b:=by
   clear * - he hi hv b0 bi ie ha va hy hy3 hy' py rlo rhi
   clear_value y
   by_cases vv:v=1
   ·have:=va vv
    omega
   by_cases ii:i=1
   ·by_cases bb:b=1<;>first | omega | (rcases numA7 ha with av|av|av|av|av|av|av|av<;>omega)
   rcases numA7 ha with av|av|av|av|av|av|av|av<;>by_cases ee:e=1<;>omega
  unfold y at cutW
  have cutY:0≤7770*a+260228*y+58444*H-111684*e-871302*v+1577892*i-677748*b:=by
   clear * - he hi hv b0 bi ie ha va hy hy3 hy' py rlo rhi
   clear_value y
   by_cases vv:v=1
   ·have:=va vv
    omega
   by_cases ii:i=1
   ·by_cases bb:b=1<;>first | omega | (rcases numA7 ha with av|av|av|av|av|av|av|av<;>omega)
   by_cases ee:e=1<;>omega
  unfold y at cutY
  rcases hmc with h|h|h|h
  ·obtain u|u|u|u|u|u|u|u:=ht h
   ·linarith
   ·linarith
   ·linarith
   ·have modL:(s+3*a-3*i+4*v+b+2-5*e)%10=0:=by
     unfold s
     clear * - hp hwr h range u
     omega
    have cutUM3:0≤5035128*s+4761804*a-24*H-1116840*e-2467548*v+11094816*i-5216112*b:=by
     clear * - he hi hv b0 bi ie ha va hs0 modL rlo rhi
     clear_value s
     by_cases vv:v=1
     ·have:=va vv
      omega
     by_cases ii:i=1
     ·by_cases bb:b=1<;>first | omega | (rcases numA7 ha with av|av|av|av|av|av|av|av<;>omega)
     rcases numA7 ha with av|av|av|av|av|av|av|av<;>by_cases ee:e=1<;>omega
    unfold s at cutUM3
    linarith
   ·linarith
   ·have modL:(s+3*a-3*i+4*v+b+6-5*e)%10=0:=by
     unfold s
     clear * - hp hwr h range u
     omega
    have cutUM5:0≤5035128*s+4761804*a-24072*H-1116840*e-2467548*v+11094816*i-5216112*b:=by
     clear * - he hi hv b0 bi ie ha va hs0 modL rlo rhi
     clear_value s
     rcases numOpt50 he hi hv b0 bi ie va with ⟨rfl,rfl,rfl,rfl,rfl⟩|⟨rfl,rfl,rfl,rfl⟩|⟨rfl,rfl,rfl,rfl⟩|⟨rfl,rfl,rfl,rfl⟩|⟨rfl,rfl,rfl,rfl⟩
     ·omega
     all_goals
      rcases numA4 ha with av|av|av|av|av<;>omega
    unfold s at cutUM5
    linarith
   ·linarith
   ·rcases h7 h u.1 with h7|h7
    ·have modH:(y+512)%3=0:=by clear * - yi h range;omega
     have cutWM1:0≤-6206148*a+5035128*y-7764*H-670104*e-13564836*v+15720120*i-6150744*b:=by
      clear * - he hi hv b0 bi ie ha va hy hy3 hy' py modH rlo rhi
      clear_value y
      by_cases vv:v=1
      ·have:=va vv
       omega
      by_cases ii:i=1
      ·by_cases bb:b=1<;>first | omega | (rcases numA7 ha with av|av|av|av|av|av|av|av<;>omega)
      rcases numA7 ha with av|av|av|av|av|av|av|av<;>by_cases ee:e=1<;>omega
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
