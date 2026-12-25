import ProximityPrize.SubmissionBinaryLower.PriceFacts50
import ProximityPrize.SubmissionBinaryLower.GroupOfP45256Two
set_option linter.all false

set_option Elab.async false
namespace ProximityPrize.SubmissionBinaryLower.B6430Wall1R
set_option maxHeartbeats 16000000
set_option maxRecDepth 5000
open Point39
section
theorem Point39.validPE49P256OneR0:ValidP45 256 pSpec45 ⟨113820,133241,42117,99194,247000,43696,6600,0,0,0,377985,432708,174266,478235,2428⟩:=by
 constructor
 ·intro K r w e v i a H c L xT yT b z q range b0 bi so src hz hsp mod16 hw gap hn hv3 cost
  rcases q with ⟨hH,hc,hL,hX,he,hi,hv,hr,ha,hK,hs,hv1,he1,hp⟩
  simp only[Weight.localPrice]
  norm_num[Range43] at range
  unfold Point39.ZeroP45 at cost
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
  have pos:113820*(K-r+w)≤113820*K+133241*r-42117*w-247000*e-377985*v+432708*i-174266*b:=by
   linarith
  have neg: -133241*(K-r+w)-247000≤113820*K+133241*r-42117*w-247000*e-377985*v+432708*i-174266*b:=by
   linarith
  have negE:(K-r+w)%2=0 → -133241*(K-r+w)≤113820*K+133241*r-42117*w-247000*e-377985*v+432708*i-174266*b:=by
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
  rcases cost with h|h|h
  ·linarith
  ·linarith
  ·rcases h with ⟨eq|le,hy⟩
   ·have bg:=negE (by clear * - eq mod16;omega)
    linarith
   ·linarith
 ·intro K r w G e v i a H c L xT yT b z q range b0 bi so src sv hz evenH hG hw hcase parity hfar hY
  have qn50:=q
  rcases q with ⟨hH,hc,hL,hX,he,hi,hv,hr,ha,hK,hs,hv1,he1,hp⟩
  simp only[Weight.localPrice]
  norm_num[Range43] at range
  unfold Point39.FarP45 at hY
  obtain ⟨va,residual,rG,re⟩:=numFar50 qn50 b0 bi so evenH hG hw hcase
  clear qn50
  have lo:256≤H:=by clear * - range;omega
  have hiH:H≤256:=by clear * - range;omega
  rcases hY with hY|hY
  ·have hq:=hfar (by clear * - hH hY;omega)
   rcases hq with xf|xf<;>rcases hcase with h|h <;>
    first | linarith | omega
  rcases hcase with h|h
  ·first | linarith | omega
  ·rcases parity with pa|pa|pa<;>first | linarith | omega
 ·intro K r w G e v i a H c L xT yT b z q range b0 bi so src hz hG hkw hs3 hv3 hL0 hX0 hN
  have qn50:=q
  rcases q with ⟨hH,hc,hL,hX,he,hi,hv,hr,ha,hK,hs,hv1,he1,hp⟩
  simp only[Weight.localPrice]
  norm_num[Range43] at range
  simp only[Near,pSpec45] at hN
  obtain ⟨M,hM,hML,hMX,hhi,hY0,hY1⟩:=hN
  obtain ⟨hre,hir,hrv,hw1⟩:=numNear50 qn50 src hs3 hv3
  clear qn50
  have lo:256≤H:=by clear * - range;omega
  have hiH:H≤256:=by clear * - range;omega
  have hf:0≤113820*K+133241*r-42117*w+231235*e-377985*v+432708*i-174266*b:=by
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
    have comb:(e=0∧v=0∧i=0∧b=0)∨(e=1∧v=0∧i=0∧b=0) ∨
      (e=1∧v=0∧i=1∧b=0)∨(e=1∧v=0∧i=1∧b=1)∨(e=1∧v=1∧i=0∧b=0):=by
     clear * - he hi hv ve b0 bi
     omega
    rcases comb with c1|c1|c1|c1|c1
    ·have uv:128≤ r∧w+128≤ r+85:=by
      clear * - ev wr c1 lo hiH
      omega
     linarith
    ·have uv:129≤ r∧w+129≤ r+86:=by
      clear * - ev wr c1 lo hiH
      omega
     linarith
    ·have uv:127≤ r∧w+127≤ r+85:=by
      clear * - ev wr c1 lo hiH
      omega
     linarith
    ·have uv:127≤ r∧w+127≤ r+85:=by
      clear * - ev wr c1 lo hiH
      omega
     linarith
    ·have uv:129≤ r∧w+129≤ r+84:=by
      clear * - ev wr c1 lo hiH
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
  simp only[Main,pSpec45] at hmt ht
  have rlo:256≤ H:=by clear * - range;omega
  have rhi:H≤256:=by clear * - range;omega
  let s:=2*K-w+3*i-4*v-b
  let y:=3*r-2*G
  obtain ⟨hs0,hy,hy',py,hy3,ext,va,sy,yi,ie⟩:=numMain50 qn50 b0 bi so src sv hwr h2r h5 s y rfl rfl
  clear qn50
  have cutU:0≤4835976*s+5151708*a+1217664*H+13874100*e-3335196*v+11454552*i-5619984*b:=by
   clear * - he hi hv b0 bi ie ha va hs0 sy rlo rhi
   clear_value s
   by_cases vv:v=1
   ·have:=va vv
    omega
   by_cases ii:i=1
   ·by_cases bb:b=1<;>first | omega | (rcases numA7 ha with av|av|av|av|av|av|av|av<;>omega)
   by_cases ee:e=1<;>omega
  unfold s at cutU
  have cutW:0≤-5613732*a+4835976*y+1019892*H+8324460*e-13607460*v+15577488*i-6273576*b:=by
   clear * - he hi hv b0 bi ie ha va hy hy3 hy' py rlo rhi
   clear_value y
   by_cases vv:v=1
   ·have:=va vv
    omega
   by_cases ii:i=1
   ·by_cases bb:b=1<;>first | omega | (rcases numA7 ha with av|av|av|av|av|av|av|av<;>omega)
   by_cases ee:e=1<;>omega
  unfold y at cutW
  have cutY:0≤88758*a+236896*y+1146272*H+1387410*e-902070*v+1571868*i-704136*b:=by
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
    have cutUM3:0≤4835976*s+5151708*a-70128*H+13874100*e-3335196*v+11454552*i-5619984*b:=by
     clear * - he hi hv b0 bi ie ha va hs0 modL rlo rhi
     clear_value s
     rcases numOpt50 he hi hv b0 bi ie va with ⟨rfl,rfl,rfl,rfl,rfl⟩|⟨rfl,rfl,rfl,rfl⟩|⟨rfl,rfl,rfl,rfl⟩|⟨rfl,rfl,rfl,rfl⟩|⟨rfl,rfl,rfl,rfl⟩
     ·omega
     all_goals
      rcases numA4 ha with av|av|av|av|av<;>omega
    unfold s at cutUM3
    linarith
   ·linarith
   ·have modL:(s+3*a-3*i+4*v+b+6-5*e)%10=0:=by
     unfold s
     clear * - hp hwr h range u
     omega
    have cutUM5:0≤4835976*s+5151708*a-34704*H+13874100*e-3335196*v+11454552*i-5619984*b:=by
     clear * - he hi hv b0 bi ie ha va hs0 modL rlo rhi
     clear_value s
     by_cases vv:v=1
     ·have:=va vv
      omega
     by_cases ii:i=1
     ·by_cases bb:b=1<;>first | omega | (rcases numA7 ha with av|av|av|av|av|av|av|av<;>omega)
     rcases numA7 ha with av|av|av|av|av|av|av|av<;>by_cases ee:e=1<;>omega
    unfold s at cutUM5
    linarith
   ·have modH:(y+512)%3=0:=by clear * - yi h range;omega
    have cutWM1:0≤-5613732*a+4835976*y-29112*H+8324460*e-13607460*v+15577488*i-6273576*b:=by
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
theorem Point39.validPE49P256ThreeR0:ValidP45 256 pSpec45 ⟨113042,133975,42683,98584,247000,43324,6597,0,0,0,371317,436039,177520,338283,2407⟩:=by
 constructor
 ·intro K r w e v i a H c L xT yT b z q range b0 bi so src hz hsp mod16 hw gap hn hv3 cost
  rcases q with ⟨hH,hc,hL,hX,he,hi,hv,hr,ha,hK,hs,hv1,he1,hp⟩
  simp only[Weight.localPrice]
  norm_num[Range43] at range
  unfold Point39.ZeroP45 at cost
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
  have pos:113042*(K-r+w)≤113042*K+133975*r-42683*w-247000*e-371317*v+436039*i-177520*b:=by
   linarith
  have neg: -133975*(K-r+w)-247000≤113042*K+133975*r-42683*w-247000*e-371317*v+436039*i-177520*b:=by
   linarith
  have negE:(K-r+w)%2=0 → -133975*(K-r+w)≤113042*K+133975*r-42683*w-247000*e-371317*v+436039*i-177520*b:=by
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
  rcases cost with h|h|h
  ·linarith
  ·linarith
  ·rcases h with ⟨eq|le,hy⟩
   ·have bg:=negE (by clear * - eq mod16;omega)
    linarith
   ·linarith
 ·intro K r w G e v i a H c L xT yT b z q range b0 bi so src sv hz evenH hG hw hcase parity hfar hY
  have qn50:=q
  rcases q with ⟨hH,hc,hL,hX,he,hi,hv,hr,ha,hK,hs,hv1,he1,hp⟩
  simp only[Weight.localPrice]
  norm_num[Range43] at range
  unfold Point39.FarP45 at hY
  obtain ⟨va,residual,rG,re⟩:=numFar50 qn50 b0 bi so evenH hG hw hcase
  clear qn50
  have lo:256≤H:=by clear * - range;omega
  have hiH:H≤256:=by clear * - range;omega
  rcases hY with hY|hY
  ·have hq:=hfar (by clear * - hH hY;omega)
   rcases hq with xf|xf<;>rcases hcase with h|h <;>
    first | linarith | omega
  rcases hcase with h|h
  ·first | linarith | omega
  ·rcases parity with pa|pa|pa<;>first | linarith | omega
 ·intro K r w G e v i a H c L xT yT b z q range b0 bi so src hz hG hkw hs3 hv3 hL0 hX0 hN
  have qn50:=q
  rcases q with ⟨hH,hc,hL,hX,he,hi,hv,hr,ha,hK,hs,hv1,he1,hp⟩
  simp only[Weight.localPrice]
  norm_num[Range43] at range
  simp only[Near,pSpec45] at hN
  obtain ⟨M,hM,hML,hMX,hhi,hY0,hY1⟩:=hN
  obtain ⟨hre,hir,hrv,hw1⟩:=numNear50 qn50 src hs3 hv3
  clear qn50
  have lo:256≤H:=by clear * - range;omega
  have hiH:H≤256:=by clear * - range;omega
  have hf:0≤113042*K+133975*r-42683*w+91283*e-371317*v+436039*i-177520*b:=by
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
    have comb:(e=0∧v=0∧i=0∧b=0)∨(e=1∧v=0∧i=0∧b=0) ∨
      (e=1∧v=0∧i=1∧b=0)∨(e=1∧v=0∧i=1∧b=1)∨(e=1∧v=1∧i=0∧b=0):=by
     clear * - he hi hv ve b0 bi
     omega
    rcases comb with c1|c1|c1|c1|c1
    ·have uv:128≤ r∧w+128≤ r+85:=by
      clear * - ev wr c1 lo hiH
      omega
     linarith
    ·have uv:129≤ r∧w+129≤ r+86:=by
      clear * - ev wr c1 lo hiH
      omega
     linarith
    ·have uv:127≤ r∧w+127≤ r+85:=by
      clear * - ev wr c1 lo hiH
      omega
     linarith
    ·have uv:127≤ r∧w+127≤ r+85:=by
      clear * - ev wr c1 lo hiH
      omega
     linarith
    ·have uv:129≤ r∧w+129≤ r+84:=by
      clear * - ev wr c1 lo hiH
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
  simp only[Main,pSpec45] at hmt ht
  have rlo:256≤ H:=by clear * - range;omega
  have rhi:H≤256:=by clear * - range;omega
  let s:=2*K-w+3*i-4*v-b
  let y:=3*r-2*G
  obtain ⟨hs0,hy,hy',py,hy3,ext,va,sy,yi,ie⟩:=numMain50 qn50 b0 bi so src sv hwr h2r h5 s y rfl rfl
  clear qn50
  have cutU:0≤4832904*s+5155212*a+1223256*H+5476980*e-2947404*v+11663628*i-5818296*b:=by
   clear * - he hi hv b0 bi ie ha va hs0 sy rlo rhi
   clear_value s
   by_cases vv:v=1
   ·have:=va vv
    omega
   by_cases ii:i=1
   ·by_cases bb:b=1<;>first | omega | (rcases numA7 ha with av|av|av|av|av|av|av|av<;>omega)
   by_cases ee:e=1<;>omega
  unfold s at cutU
  have cutW:0≤-5606100*a+4832904*y+1008870*H+3286188*e-13367412*v+15697404*i-6390720*b:=by
   clear * - he hi hv b0 bi ie ha va hy hy3 hy' py rlo rhi
   clear_value y
   by_cases vv:v=1
   ·have:=va vv
    omega
   by_cases ii:i=1
   ·by_cases bb:b=1<;>first | omega | (rcases numA7 ha with av|av|av|av|av|av|av|av<;>omega)
   by_cases ee:e=1<;>omega
  unfold y at cutW
  have cutY:0≤83028*a+240274*y+1133942*H+547698*e-871398*v+1598856*i-725994*b:=by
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
    have cutUM3:0≤4832904*s+5155212*a-40362*H+5476980*e-2947404*v+11663628*i-5818296*b:=by
     clear * - he hi hv b0 bi ie ha va hs0 modL rlo rhi
     clear_value s
     rcases numOpt50 he hi hv b0 bi ie va with ⟨rfl,rfl,rfl,rfl,rfl⟩|⟨rfl,rfl,rfl,rfl⟩|⟨rfl,rfl,rfl,rfl⟩|⟨rfl,rfl,rfl,rfl⟩|⟨rfl,rfl,rfl,rfl⟩
     ·omega
     all_goals
      rcases numA4 ha with av|av|av|av|av<;>omega
    unfold s at cutUM3
    linarith
   ·linarith
   ·have modL:(s+3*a-3*i+4*v+b+6-5*e)%10=0:=by
     unfold s
     clear * - hp hwr h range u
     omega
    have cutUM5:0≤4832904*s+5155212*a-37806*H+5476980*e-2947404*v+11663628*i-5818296*b:=by
     clear * - he hi hv b0 bi ie ha va hs0 modL rlo rhi
     clear_value s
     rcases numOpt50 he hi hv b0 bi ie va with ⟨rfl,rfl,rfl,rfl,rfl⟩|⟨rfl,rfl,rfl,rfl⟩|⟨rfl,rfl,rfl,rfl⟩|⟨rfl,rfl,rfl,rfl⟩|⟨rfl,rfl,rfl,rfl⟩
     ·omega
     all_goals
      rcases numA4 ha with av|av|av|av|av<;>omega
    unfold s at cutUM5
    linarith
   ·have modH:(y+512)%3=0:=by clear * - yi h range;omega
    have cutWM1:0≤-5606100*a+4832904*y-30972*H+3286188*e-13367412*v+15697404*i-6390720*b:=by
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
theorem Point39.validPE49P32BigR0:ValidP45 32 pSpec45 ⟨31785,42376,13518,27485,74100,12716,1581,0,0,0,89176,163514,71158,0,707⟩:=by
 constructor
 ·intro K r w e v i a H c L xT yT b z q range b0 bi so src hz hsp mod16 hw gap hn hv3 cost
  have qn50:=q
  rcases q with ⟨hH,hc,hL,hX,he,hi,hv,hr,ha,hK,hs,hv1,he1,hp⟩
  simp only[Weight.localPrice]
  norm_num[Range43] at range
  unfold Point39.ZeroP45 at cost
  clear hsp
  have zlo:32≤H:=by clear * - range;omega
  obtain ⟨vre,vrw,vk,vw⟩:=numZero50 qn50 hw gap hn hv3
  clear qn50
  have pos:31785*(K-r+w)≤31785*K+42376*r-13518*w-74100*e-89176*v+163514*i-71158*b:=by
   linarith
  have neg: -42376*(K-r+w)-74100≤31785*K+42376*r-13518*w-74100*e-89176*v+163514*i-71158*b:=by
   linarith
  rcases cost with h|h|h
  ·linarith
  ·linarith
  ·rcases h with ⟨eq|le,hy⟩
   ·by_cases ee:e=1
    ·have vi:v=0∧i=0:=by
      clear * - hi hv hv3 src ee
      by_cases v1:v=1
      ·have:=hv3 v1;omega
      by_cases i1:i=1
      ·have:=src i1;omega
      omega
     have strong:1≤ K∧1≤ K+w:=by
      clear * - ee vi so hK hn eq hp mod16 b0
      by_cases wd:w<0
      ·have:=hn wd;omega
      omega
     linarith
    have ez:e=0:=by clear * - ee he;omega
    linarith
   ·linarith
 ·intro K r w G e v i a H c L xT yT b z q range b0 bi so src sv hz evenH hG hw hcase parity hfar hY
  have qn50:=q
  rcases q with ⟨hH,hc,hL,hX,he,hi,hv,hr,ha,hK,hs,hv1,he1,hp⟩
  simp only[Weight.localPrice]
  norm_num[Range43] at range
  unfold Point39.FarP45 at hY
  obtain ⟨va,residual,rG,re⟩:=numFar50 qn50 b0 bi so evenH hG hw hcase
  clear qn50
  have lo:32≤H:=by clear * - range;omega
  have hiH:H≤32:=by clear * - range;omega
  rcases hY with hY|hY
  ·have hq:=hfar (by clear * - hH hY;omega)
   rcases hq with xf|xf<;>rcases hcase with h|h <;>
    first | linarith | omega
  rcases hcase with h|h
  ·first | linarith | omega
  ·rcases parity with pa|pa|pa<;>first | linarith | omega
 ·intro K r w G e v i a H c L xT yT b z q range b0 bi so src hz hG hkw hs3 hv3 hL0 hX0 hN
  have qn50:=q
  rcases q with ⟨hH,hc,hL,hX,he,hi,hv,hr,ha,hK,hs,hv1,he1,hp⟩
  simp only[Weight.localPrice]
  norm_num[Range43] at range
  simp only[Near,pSpec45] at hN
  obtain ⟨M,hM,hML,hMX,hhi,hY0,hY1⟩:=hN
  obtain ⟨hre,hir,hrv,hw1⟩:=numNear50 qn50 src hs3 hv3
  clear qn50
  have lo:32≤H:=by clear * - range;omega
  have hiH:H≤32:=by clear * - range;omega
  have hf:0≤31785*K+42376*r-13518*w-74100*e-89176*v+163514*i-71158*b:=by
   clear * - hkw he hi hv hr hs3 b0 bi hp hre hrv hw1 src hv3
   by_cases sm:r≤1
   ·by_cases rr:r=1
    ·have:=hw1 rr
     omega
    omega
   by_cases odd:e=1
   ·have ge:3≤ r:=by omega
    first | linarith | omega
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
  simp only[Main,pSpec45] at hmt ht
  have rlo:32≤ H:=by clear * - range;omega
  have rhi:H≤32:=by clear * - range;omega
  let s:=2*K-w+3*i-4*v-b
  let y:=3*r-2*G
  obtain ⟨hs0,hy,hy',py,hy3,ext,va,sy,yi,ie⟩:=numMain50 qn50 b0 bi so src sv hwr h2r h5 s y rfl rfl
  clear qn50
  rcases hmc with h|h|h|h
  ·obtain u|u|u|u|u|u|u|u:=ht h
   ·have modL:(s+3*a-3*i+4*v+b+2-5*e)%10=0:=by
     unfold s
     clear * - hp hwr h range u
     omega
    have cut:0≤1433568*s+1582524*a+1091748*H-4446000*e+383712*v+5510136*i-2835912*b:=by
     clear * - he hi hv b0 bi ie ha va hs0 modL rlo rhi
     clear_value s
     by_cases vv:v=1
     ·have:=va vv
      omega
     by_cases ii:i=1
     ·by_cases bb:b=1<;>omega
     by_cases ee:e=1<;>first | omega | (rcases numA4 ha with av|av|av|av|av<;>omega)
    unfold s at cut
    linarith
   ·have modL:(s+3*a-3*i+4*v+b+6-5*e)%10=0:=by
     unfold s
     clear * - hp hwr h range u
     omega
    have cut:0≤1433568*s+1582524*a+1053819*H-4446000*e+383712*v+5510136*i-2835912*b:=by
     clear * - he hi hv b0 bi ie ha va hs0 modL rlo rhi
     clear_value s
     by_cases vv:v=1
     ·have:=va vv
      omega
     by_cases ii:i=1
     ·by_cases bb:b=1<;>omega
     by_cases ee:e=1<;>first | omega | (rcases numA4 ha with av|av|av|av|av<;>omega)
    unfold s at cut
    linarith
   ·have modL:(s+3*a-3*i+4*v+b+0-5*e)%10=0:=by
     unfold s
     clear * - hp hwr h range u
     omega
    have cut:0≤1433568*s+1582524*a+1035930*H-4446000*e+383712*v+5510136*i-2835912*b:=by
     clear * - he hi hv b0 bi ie ha va hs0 modL rlo rhi
     clear_value s
     by_cases vv:v=1
     ·have:=va vv
      omega
     by_cases ii:i=1
     ·by_cases bb:b=1<;>omega
     by_cases ee:e=1<;>first | omega | (rcases numA4 ha with av|av|av|av|av<;>omega)
    unfold s at cut
    linarith
   ·have modL:(s+3*a-3*i+4*v+b+4-5*e)%10=0:=by
     unfold s
     clear * - hp hwr h range u
     omega
    have cut:0≤1433568*s+1582524*a+149601*H-4446000*e+383712*v+5510136*i-2835912*b:=by
     clear * - he hi hv b0 bi ie ha va hs0 modL rlo rhi
     clear_value s
     by_cases vv:v=1
     ·have:=va vv
      omega
     by_cases ii:i=1
     ·by_cases bb:b=1<;>omega
     by_cases ee:e=1<;>first | omega | (rcases numA4 ha with av|av|av|av|av<;>omega)
    unfold s at cut
    linarith
   ·have modL:(s+3*a-3*i+4*v+b+8-5*e)%10=0:=by
     unfold s
     clear * - hp hwr h range u
     omega
    have cut:0≤1433568*s+1582524*a+471072*H-4446000*e+383712*v+5510136*i-2835912*b:=by
     clear * - he hi hv b0 bi ie ha va hs0 modL rlo rhi
     clear_value s
     by_cases vv:v=1
     ·have:=va vv
      omega
     by_cases ii:i=1
     ·by_cases bb:b=1<;>omega
     by_cases ee:e=1<;>first | omega | (rcases numA4 ha with av|av|av|av|av<;>omega)
    unfold s at cut
    linarith
   ·have modL:(s+3*a-3*i+4*v+b+2-5*e)%10=0:=by
     unfold s
     clear * - hp hwr h range u
     omega
    have cut:0≤1433568*s+1582524*a+93783*H-4446000*e+383712*v+5510136*i-2835912*b:=by
     clear * - he hi hv b0 bi ie ha va hs0 modL rlo rhi
     clear_value s
     by_cases vv:v=1
     ·have:=va vv
      omega
     by_cases ii:i=1
     ·by_cases bb:b=1<;>omega
     by_cases ee:e=1<;>first | omega | (rcases numA4 ha with av|av|av|av|av<;>omega)
    unfold s at cut
    linarith
   ·have modH:(y+64)%3=0:=by clear * - yi h range;omega
    have cut:0≤-1630908*a+1433568*y+26826*H-2667600*e-3210336*v+5886504*i-2561688*b:=by
     clear * - he hi hv b0 bi ie ha va hy hy3 py modH rlo rhi
     clear_value y
     by_cases vv:v=1
     ·have:=va vv
      omega
     by_cases ii:i=1
     ·by_cases bb:b=1<;>omega
     by_cases ee:e=1<;>first | omega | (rcases numA4 ha with av|av|av|av|av<;>omega)
    unfold y at cut
    linarith
   ·rcases h7 h u.1 with h7|h7
    ·have modH:(y+64)%3=0:=by clear * - yi h range;omega
     have cut:0≤-1630908*a+1433568*y+332331*H-2667600*e-3210336*v+5886504*i-2561688*b:=by
      clear * - he hi hv b0 bi ie ha va hy hy3 py modH rlo rhi
      clear_value y
      by_cases vv:v=1
      ·have:=va vv
       omega
      by_cases ii:i=1
      ·by_cases bb:b=1<;>omega
      by_cases ee:e=1<;>first | omega | (rcases numA4 ha with av|av|av|av|av<;>omega)
     unfold y at cut
     linarith
    ·have modH:(y+64)%3=0:=by clear * - yi h range;omega
     have cut:0≤-1630908*a+1433568*y+465684*H-2667600*e-3210336*v+5886504*i-2561688*b:=by
      clear * - he hi hv b0 bi ie ha va hy hy3 py modH rlo rhi
      clear_value y
      by_cases vv:v=1
      ·have:=va vv
       omega
      by_cases ii:i=1
      ·by_cases bb:b=1<;>omega
      by_cases ee:e=1<;>first | omega | (rcases numA4 ha with av|av|av|av|av<;>omega)
     unfold y at cut
     linarith
  ·have vm:=hmt (by omega)
   rcases hmt2 h.1 with u|u|u
   ·have cut:0≤1433568*s+1582524*a+2048355*H-4446000*e+383712*v+5510136*i-2835912*b:=by
     clear * - he hi hv b0 bi ie ha va hs0 sy rlo rhi
     clear_value s
     by_cases vv:v=1
     ·have:=va vv
      omega
     by_cases ii:i=1
     ·by_cases bb:b=1<;>omega
     by_cases ee:e=1<;>first | omega | (rcases numA4 ha with av|av|av|av|av<;>omega)
    unfold s at cut
    linarith
   ·have cut:0≤1433568*s+1582524*a+1903206*H-4446000*e+383712*v+5510136*i-2835912*b:=by
     clear * - he hi hv b0 bi ie ha va hs0 sy rlo rhi
     clear_value s
     by_cases vv:v=1
     ·have:=va vv
      omega
     by_cases ii:i=1
     ·by_cases bb:b=1<;>omega
     by_cases ee:e=1<;>first | omega | (rcases numA4 ha with av|av|av|av|av<;>omega)
    unfold s at cut
    linarith
   ·have modH:(y+128)%3=0:=by clear * - yi h range;omega
    have cut:0≤-1630908*a+1433568*y+1084359*H-2667600*e-3210336*v+5886504*i-2561688*b:=by
     clear * - he hi hv b0 bi ie ha va hy hy3 py modH rlo rhi
     clear_value y
     by_cases vv:v=1
     ·have:=va vv
      omega
     by_cases ii:i=1
     ·by_cases bb:b=1<;>omega
     by_cases ee:e=1<;>first | omega | (rcases numA4 ha with av|av|av|av|av<;>omega)
    unfold y at cut
    linarith
  ·have vm:=hmt (by omega)
   rcases hmt3 h.1 with u|u|u
   ·have cut:0≤1433568*s+1582524*a+2124249*H-4446000*e+383712*v+5510136*i-2835912*b:=by
     clear * - he hi hv b0 bi ie ha va hs0 sy rlo rhi
     clear_value s
     by_cases vv:v=1
     ·have:=va vv
      omega
     by_cases ii:i=1
     ·by_cases bb:b=1<;>omega
     by_cases ee:e=1<;>first | omega | (rcases numA4 ha with av|av|av|av|av<;>omega)
    unfold s at cut
    linarith
   ·have cut:0≤1433568*s+1582524*a+1979100*H-4446000*e+383712*v+5510136*i-2835912*b:=by
     clear * - he hi hv b0 bi ie ha va hs0 sy rlo rhi
     clear_value s
     by_cases vv:v=1
     ·have:=va vv
      omega
     by_cases ii:i=1
     ·by_cases bb:b=1<;>omega
     by_cases ee:e=1<;>first | omega | (rcases numA4 ha with av|av|av|av|av<;>omega)
    unfold s at cut
    linarith
   ·have modH:(y+192)%3=0:=by clear * - yi h range;omega
    have cut:0≤-1630908*a+1433568*y+1416609*H-2667600*e-3210336*v+5886504*i-2561688*b:=by
     clear * - he hi hv b0 bi ie ha va hy hy3 py modH rlo rhi
     clear_value y
     by_cases vv:v=1
     ·have:=va vv
      omega
     by_cases ii:i=1
     ·by_cases bb:b=1<;>omega
     by_cases ee:e=1<;>first | omega | (rcases numA4 ha with av|av|av|av|av<;>omega)
    unfold y at cut
    linarith
  ·have vm:=hmt (by omega)
   by_cases lg:G≤5*H
   ·have cut:0≤95355*s+14247*a+80003*y+364606*H-444600*e-153636*v+695019*i-331593*b:=by
     clear * - he hi hv b0 bi ie ha va hy hy3 py hs0 sy rlo rhi
     clear_value s y
     by_cases vv:v=1
     ·have:=va vv
      omega
     by_cases ii:i=1
     ·by_cases bb:b=1<;>omega
     by_cases ee:e=1<;>first | omega | (rcases numA4 ha with av|av|av|av|av<;>omega)
    unfold s y at cut
    linarith
   ·have cut:0≤95355*s+14247*a+80003*y+388196*H-444600*e-153636*v+695019*i-331593*b:=by
     clear * - he hi hv b0 bi ie ha va hy hy3 py hs0 sy rlo rhi
     clear_value s y
     by_cases vv:v=1
     ·have:=va vv
      omega
     by_cases ii:i=1
     ·by_cases bb:b=1<;>omega
     by_cases ee:e=1<;>first | omega | (rcases numA4 ha with av|av|av|av|av<;>omega)
    unfold s y at cut
    linarith
