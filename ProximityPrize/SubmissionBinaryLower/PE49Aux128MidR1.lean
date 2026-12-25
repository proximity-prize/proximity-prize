import ProximityPrize.SubmissionBinaryLower.PackOfJEApply45
set_option linter.all false
set_option Elab.async false
namespace ProximityPrize.SubmissionBinaryLower.B6430Wall1R
set_option maxHeartbeats 16000000
set_option maxRecDepth 5000
open Point39
section
theorem Point39.validPE49Aux1024OneR0:Valid43 1024 auxSpecE45 ⟨12366,12366,2367,11725,24700,7604,655,0,0,3654,37429,43660,18030,34683,609⟩:=by
 constructor
 ·intro K r w e v i a H c L xT yT b z q range b0 bi so src hz hsp mod16 hw gap hn hv3 cost
  rcases q with ⟨hH,hc,hL,hX,he,hi,hv,hr,ha,hK,hs,hv1,he1,hp⟩
  simp only[Weight.localPrice]
  norm_num[Range43] at range
  simp only[Point39.Zero,auxSpecE45,zero_mul] at cost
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
  have pos:12366*(K-r+w)≤12366*K+12366*r-2367*w-24700*e-37429*v+43660*i-18030*b:=by
   linarith
  have neg: -12366*(K-r+w)-24700≤12366*K+12366*r-2367*w-24700*e-37429*v+43660*i-18030*b:=by
   linarith
  have negE:(K-r+w)%2=0 → -12366*(K-r+w)≤12366*K+12366*r-2367*w-24700*e-37429*v+43660*i-18030*b:=by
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
  rcases cost with h|h|h|h|h|h|h|h
  ·have bg:=negE (by clear * - h mod16;omega)
   linarith
  ·have bg:=negE (by clear * - h mod16;omega)
   linarith
  ·linarith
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
 ·intro K r w G e v i a H c L xT yT b z q range b0 bi so src sv hz evenH hG hw hcase parity hY
  have qn50:=q
  rcases q with ⟨hH,hc,hL,hX,he,hi,hv,hr,ha,hK,hs,hv1,he1,hp⟩
  simp only[Weight.localPrice]
  norm_num[Range43] at range
  simp only[auxSpecE45,zero_mul,add_zero] at hY
  obtain ⟨va,residual,rG,re⟩:=numFar50 qn50 b0 bi so evenH hG hw hcase
  clear qn50
  have lo:1024≤H:=by clear * - range;omega
  have hiH:H≤1024:=by clear * - range;omega
  rcases hcase with h|h
  ·linarith
  ·rcases parity with pa|pa|pa<;>linarith
 ·intro K r w G e v i a H c L xT yT b z q range b0 bi so src hz hG hkw hs3 hv3 hL0 hX0 hN
  have qn50:=q
  rcases q with ⟨hH,hc,hL,hX,he,hi,hv,hr,ha,hK,hs,hv1,he1,hp⟩
  simp only[Weight.localPrice]
  norm_num[Range43] at range
  simp only[Near,auxSpecE45] at hN
  obtain ⟨M,hM,hML,hMX,hhi,hY0,hY1⟩:=hN
  obtain ⟨hre,hir,hrv,hw1⟩:=numNear50 qn50 src hs3 hv3
  clear qn50
  have lo:1024≤H:=by clear * - range;omega
  have hiH:H≤1024:=by clear * - range;omega
  have hf:0≤12366*K+12366*r-2367*w+9983*e-37429*v+43660*i-18030*b:=by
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
 ·intro K r w G e v i a H c L xT yT b z q range b0 bi so src sv hz hmc hw hwr h2r h5 hmt hmt2 hmt3 ht
  have qn50:=q
  rcases q with ⟨hH,hc,hL,hX,he,hi,hv,hr,ha,hK,hs,hv1,he1,hp⟩
  simp only[Weight.localPrice]
  norm_num[Range43] at range
  simp only[Main,auxSpecE45] at hmt ht
  have rlo:1024≤ H:=by clear * - range;omega
  have rhi:H≤1024:=by clear * - range;omega
  let s:=2*K-w+3*i-4*v-b
  let y:=3*r-2*G
  obtain ⟨hs0,hy,hy',py,hy3,ext,va,sy,yi,ie⟩:=numMain50 qn50 b0 bi so src sv hwr h2r h5 s y rfl rfl
  clear qn50
  have cutU:0≤473580*s+536760*a+1140*H+598980*e-351420*v+1198860*i-608220*b:=by
   clear * - he hi hv b0 bi ie ha va hs0 sy rlo rhi
   clear_value s
   by_cases vv:v=1
   ·have:=va vv
    omega
   by_cases ii:i=1
   ·by_cases bb:b=1<;>first | omega | (rcases numA7 ha with av|av|av|av|av|av|av|av<;>omega)
   by_cases ee:e=1<;>omega
  unfold s at cutU
  have cutW:0≤-530388*a+473580*y+504*H+359388*e-1347444*v+1571760*i-649080*b:=by
   clear * - he hi hv b0 bi ie ha va hy hy3 hy' py rlo rhi
   clear_value y
   by_cases vv:v=1
   ·have:=va vv
    omega
   by_cases ii:i=1
   ·by_cases bb:b=1<;>first | omega | (rcases numA7 ha with av|av|av|av|av|av|av|av<;>omega)
   by_cases ee:e=1<;>omega
  unfold y at cutW
  have cutY:0≤22896*a+17100*y+202518*H+59898*e-76182*v+150666*i-71082*b:=by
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
theorem Point39.validPE49Aux128BigR0:Valid43 128 auxSpecE45 ⟨37052,37052,6715,35195,74100,23162,1851,0,0,11118,115496,113574,39469,0,1853⟩:=by
 constructor
 ·intro K r w e v i a H c L xT yT b z q range b0 bi so src hz hsp mod16 hw gap hn hv3 cost
  rcases q with ⟨hH,hc,hL,hX,he,hi,hv,hr,ha,hK,hs,hv1,he1,hp⟩
  simp only[Weight.localPrice]
  norm_num[Range43] at range
  simp only[Point39.Zero,auxSpecE45,zero_mul] at cost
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
  have pos:37052*(K-r+w)≤37052*K+37052*r-6715*w-74100*e-115496*v+113574*i-39469*b:=by
   linarith
  have neg: -37052*(K-r+w)-74100≤37052*K+37052*r-6715*w-74100*e-115496*v+113574*i-39469*b:=by
   linarith
  have negE:(K-r+w)%2=0 → -37052*(K-r+w)≤37052*K+37052*r-6715*w-74100*e-115496*v+113574*i-39469*b:=by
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
  rcases cost with h|h|h|h|h|h|h|h
  ·have bg:=negE (by clear * - h mod16;omega)
   linarith
  ·have bg:=negE (by clear * - h mod16;omega)
   linarith
  ·linarith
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
 ·intro K r w G e v i a H c L xT yT b z q range b0 bi so src sv hz evenH hG hw hcase parity hY
  have qn50:=q
  rcases q with ⟨hH,hc,hL,hX,he,hi,hv,hr,ha,hK,hs,hv1,he1,hp⟩
  simp only[Weight.localPrice]
  norm_num[Range43] at range
  simp only[auxSpecE45,zero_mul,add_zero] at hY
  obtain ⟨va,residual,rG,re⟩:=numFar50 qn50 b0 bi so evenH hG hw hcase
  clear qn50
  have lo:128≤H:=by clear * - range;omega
  have hiH:H≤128:=by clear * - range;omega
  rcases hcase with h|h
  ·linarith
  ·rcases parity with pa|pa|pa<;>linarith
 ·intro K r w G e v i a H c L xT yT b z q range b0 bi so src hz hG hkw hs3 hv3 hL0 hX0 hN
  have qn50:=q
  rcases q with ⟨hH,hc,hL,hX,he,hi,hv,hr,ha,hK,hs,hv1,he1,hp⟩
  simp only[Weight.localPrice]
  norm_num[Range43] at range
  simp only[Near,auxSpecE45] at hN
  obtain ⟨M,hM,hML,hMX,hhi,hY0,hY1⟩:=hN
  obtain ⟨hre,hir,hrv,hw1⟩:=numNear50 qn50 src hs3 hv3
  clear qn50
  have lo:128≤H:=by clear * - range;omega
  have hiH:H≤128:=by clear * - range;omega
  have hf:0≤37052*K+37052*r-6715*w-74100*e-115496*v+113574*i-39469*b:=by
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
 ·intro K r w G e v i a H c L xT yT b z q range b0 bi so src sv hz hmc hw hwr h2r h5 hmt hmt2 hmt3 ht
  have qn50:=q
  rcases q with ⟨hH,hc,hL,hX,he,hi,hv,hr,ha,hK,hs,hv1,he1,hp⟩
  simp only[Weight.localPrice]
  norm_num[Range43] at range
  simp only[Main,auxSpecE45] at hmt ht
  have rlo:128≤ H:=by clear * - range;omega
  have rhi:H≤128:=by clear * - range;omega
  let s:=2*K-w+3*i-4*v-b
  let y:=3*r-2*G
  obtain ⟨hs0,hy,hy',py,hy3,ext,va,sy,yi,ie⟩:=numMain50 qn50 b0 bi so src sv hwr h2r h5 s y rfl rfl
  clear qn50
  have cutU:0≤1414452*s+1617336*a+32322*H-4446000*e-1271952*v+2571084*i-953688*b:=by
   clear * - he hi hv b0 bi ie ha va hs0 sy rlo rhi
   clear_value s
   by_cases vv:v=1
   ·have:=va vv
    omega
   by_cases ii:i=1
   ·by_cases bb:b=1<;>first | omega | (rcases numA7 ha with av|av|av|av|av|av|av|av<;>omega)
   by_cases ee:e=1<;>omega
  unfold s at cutU
  have cutW:0≤-1575612*a+1414452*y+11220*H-2667600*e-4157856*v+4088664*i-1420884*b:=by
   clear * - he hi hv b0 bi ie ha va hy hy3 hy' py rlo rhi
   clear_value y
   by_cases vv:v=1
   ·have:=va vv
    omega
   by_cases ii:i=1
   ·by_cases bb:b=1<;>first | omega | (rcases numA7 ha with av|av|av|av|av|av|av|av<;>omega)
   rcases numA7 ha with av|av|av|av|av|av|av|av<;>by_cases ee:e=1<;>omega
  unfold y at cutW
  have cutY:0≤70866*a+50482*y+626414*H-444600*e-248352*v+347976*i-125658*b:=by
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
theorem Point39.validPE49Aux128MidR0:Valid43 128 auxSpecE45 ⟨370516,370516,71565,351976,741000,231344,18596,0,0,111048,1154962,1124033,383000,741000,18508⟩:=by
 constructor
 ·intro K r w e v i a H c L xT yT b z q range b0 bi so src hz hsp mod16 hw gap hn hv3 cost
  rcases q with ⟨hH,hc,hL,hX,he,hi,hv,hr,ha,hK,hs,hv1,he1,hp⟩
  simp only[Weight.localPrice]
  norm_num[Range43] at range
  simp only[Point39.Zero,auxSpecE45,zero_mul] at cost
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
  have pos:370516*(K-r+w)≤370516*K+370516*r-71565*w-741000*e-1154962*v+1124033*i-383000*b:=by
   linarith
  have neg: -370516*(K-r+w)-741000≤370516*K+370516*r-71565*w-741000*e-1154962*v+1124033*i-383000*b:=by
   linarith
  have negE:(K-r+w)%2=0 → -370516*(K-r+w)≤370516*K+370516*r-71565*w-741000*e-1154962*v+1124033*i-383000*b:=by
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
  rcases cost with h|h|h|h|h|h|h|h
  ·have bg:=negE (by clear * - h mod16;omega)
   linarith
  ·have bg:=negE (by clear * - h mod16;omega)
   linarith
  ·linarith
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
 ·intro K r w G e v i a H c L xT yT b z q range b0 bi so src sv hz evenH hG hw hcase parity hY
  have qn50:=q
  rcases q with ⟨hH,hc,hL,hX,he,hi,hv,hr,ha,hK,hs,hv1,he1,hp⟩
  simp only[Weight.localPrice]
  norm_num[Range43] at range
  simp only[auxSpecE45,zero_mul,add_zero] at hY
  obtain ⟨va,residual,rG,re⟩:=numFar50 qn50 b0 bi so evenH hG hw hcase
  clear qn50
  have lo:128≤H:=by clear * - range;omega
  have hiH:H≤128:=by clear * - range;omega
  rcases hcase with h|h
  ·linarith
  ·rcases parity with pa|pa|pa<;>linarith
 ·intro K r w G e v i a H c L xT yT b z q range b0 bi so src hz hG hkw hs3 hv3 hL0 hX0 hN
  have qn50:=q
  rcases q with ⟨hH,hc,hL,hX,he,hi,hv,hr,ha,hK,hs,hv1,he1,hp⟩
  simp only[Weight.localPrice]
  norm_num[Range43] at range
  simp only[Near,auxSpecE45] at hN
  obtain ⟨M,hM,hML,hMX,hhi,hY0,hY1⟩:=hN
  obtain ⟨hre,hir,hrv,hw1⟩:=numNear50 qn50 src hs3 hv3
  clear qn50
  have lo:128≤H:=by clear * - range;omega
  have hiH:H≤128:=by clear * - range;omega
  have hf:0≤370516*K+370516*r-71565*w-1154962*v+1124033*i-383000*b:=by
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
 ·intro K r w G e v i a H c L xT yT b z q range b0 bi so src sv hz hmc hw hwr h2r h5 hmt hmt2 hmt3 ht
  have qn50:=q
  rcases q with ⟨hH,hc,hL,hX,he,hi,hv,hr,ha,hK,hs,hv1,he1,hp⟩
  simp only[Weight.localPrice]
  norm_num[Range43] at range
  simp only[Main,auxSpecE45] at hmt ht
  have rlo:128≤ H:=by clear * - range;omega
  have rhi:H≤128:=by clear * - range;omega
  let s:=2*K-w+3*i-4*v-b
  let y:=3*r-2*G
  obtain ⟨hs0,hy,hy',py,hy3,ext,va,sy,yi,ie⟩:=numMain50 qn50 b0 bi so src sv hwr h2r h5 s y rfl rfl
  clear qn50
  have cutU:0≤14197356*s+16067208*a+1271100*H-12508296*v+24849912*i-8782644*b:=by
   clear * - he hi hv b0 bi ie ha va hs0 sy rlo rhi
   clear_value s
   by_cases vv:v=1
   ·have:=va vv
    omega
   by_cases ii:i=1
   ·by_cases bb:b=1<;>first | omega | (rcases numA7 ha with av|av|av|av|av|av|av|av<;>omega)
   by_cases ee:e=1<;>omega
  unfold s at cutU
  have cutW:0≤-15914916*a+14197356*y+2569068*H-41578632*v+40465188*i-13788000*b:=by
   clear * - he hi hv b0 bi ie ha va hy hy3 hy' py rlo rhi
   clear_value y
   by_cases vv:v=1
   ·have:=va vv
    omega
   by_cases ii:i=1
   ·by_cases bb:b=1<;>first | omega | (rcases numA7 ha with av|av|av|av|av|av|av|av<;>omega)
   by_cases ee:e=1<;>omega
  unfold y at cutW
  have cutY:0≤682158*a+513646*y+6115496*H-2483580*v+3409554*i-1186452*b:=by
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
   ·have modL:(s+3*a-3*i+4*v+b+8-5*e)%10=0:=by
     unfold s
     clear * - hp hwr h range u
     omega
    have cutUM5:0≤14197356*s+16067208*a-25554*H-12508296*v+24849912*i-8782644*b:=by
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
   ·have modH:(y+256)%3=0:=by clear * - yi h range;omega
    have cutWM1:0≤-15914916*a+14197356*y-96120*H-41578632*v+40465188*i-13788000*b:=by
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
theorem Point39.validPE49Aux128MidR1:Valid43 128 auxSpecE45 ⟨37066,37066,7255,35209,74100,22805,1966,0,0,10950,89182,162663,84592,74317,1825⟩:=by
 constructor
 ·intro K r w e v i a H c L xT yT b z q range b0 bi so src hz hsp mod16 hw gap hn hv3 cost
  rcases q with ⟨hH,hc,hL,hX,he,hi,hv,hr,ha,hK,hs,hv1,he1,hp⟩
  simp only[Weight.localPrice]
  norm_num[Range43] at range
  simp only[Point39.Zero,auxSpecE45,zero_mul] at cost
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
  have pos:37066*(K-r+w)≤37066*K+37066*r-7255*w-74100*e-89182*v+162663*i-84592*b:=by
   linarith
  have neg: -37066*(K-r+w)-74100≤37066*K+37066*r-7255*w-74100*e-89182*v+162663*i-84592*b:=by
   linarith
  have negE:(K-r+w)%2=0 → -37066*(K-r+w)≤37066*K+37066*r-7255*w-74100*e-89182*v+162663*i-84592*b:=by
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
  rcases cost with h|h|h|h|h|h|h|h
  ·have bg:=negE (by clear * - h mod16;omega)
   linarith
  ·have bg:=negE (by clear * - h mod16;omega)
   linarith
  ·linarith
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
 ·intro K r w G e v i a H c L xT yT b z q range b0 bi so src sv hz evenH hG hw hcase parity hY
  have qn50:=q
  rcases q with ⟨hH,hc,hL,hX,he,hi,hv,hr,ha,hK,hs,hv1,he1,hp⟩
  simp only[Weight.localPrice]
  norm_num[Range43] at range
  simp only[auxSpecE45,zero_mul,add_zero] at hY
  obtain ⟨va,residual,rG,re⟩:=numFar50 qn50 b0 bi so evenH hG hw hcase
  clear qn50
  have lo:128≤H:=by clear * - range;omega
  have hiH:H≤128:=by clear * - range;omega
  rcases hcase with h|h
  ·linarith
  ·rcases parity with pa|pa|pa<;>linarith
 ·intro K r w G e v i a H c L xT yT b z q range b0 bi so src hz hG hkw hs3 hv3 hL0 hX0 hN
  have qn50:=q
  rcases q with ⟨hH,hc,hL,hX,he,hi,hv,hr,ha,hK,hs,hv1,he1,hp⟩
  simp only[Weight.localPrice]
  norm_num[Range43] at range
  simp only[Near,auxSpecE45] at hN
  obtain ⟨M,hM,hML,hMX,hhi,hY0,hY1⟩:=hN
  obtain ⟨hre,hir,hrv,hw1⟩:=numNear50 qn50 src hs3 hv3
  clear qn50
  have lo:128≤H:=by clear * - range;omega
  have hiH:H≤128:=by clear * - range;omega
  have hf:0≤37066*K+37066*r-7255*w+217*e-89182*v+162663*i-84592*b:=by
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
 ·intro K r w G e v i a H c L xT yT b z q range b0 bi so src sv hz hmc hw hwr h2r h5 hmt hmt2 hmt3 ht
  have qn50:=q
  rcases q with ⟨hH,hc,hL,hX,he,hi,hv,hr,ha,hK,hs,hv1,he1,hp⟩
  simp only[Weight.localPrice]
  norm_num[Range43] at range
  simp only[Main,auxSpecE45] at hmt ht
  have rlo:128≤ H:=by clear * - range;omega
  have rhi:H≤128:=by clear * - range;omega
  let s:=2*K-w+3*i-4*v-b
  let y:=3*r-2*G
  obtain ⟨hs0,hy,hy',py,hy3,ext,va,sy,yi,ie⟩:=numMain50 qn50 b0 bi so src sv hwr h2r h5 s y rfl rfl
  clear qn50
  have cutU:0≤1421436*s+1605048*a+131100*H+13020*e+334824*v+5495472*i-3654084*b:=by
   clear * - he hi hv b0 bi ie ha va hs0 sy rlo rhi
   clear_value s
   by_cases vv:v=1
   ·have:=va vv
    omega
   by_cases ii:i=1
   ·by_cases bb:b=1<;>first | omega | (rcases numA7 ha with av|av|av|av|av|av|av|av<;>omega)
   by_cases ee:e=1<;>omega
  unfold s at cutU
  have cutW:0≤-1595556*a+1421436*y+254418*H+7812*e-3210552*v+5855868*i-3045312*b:=by
   clear * - he hi hv b0 bi ie ha va hy hy3 hy' py rlo rhi
   clear_value y
   by_cases vv:v=1
   ·have:=va vv
    omega
   by_cases ii:i=1
   ·by_cases bb:b=1<;>first | omega | (rcases numA7 ha with av|av|av|av|av|av|av|av<;>omega)
   by_cases ee:e=1<;>omega
  unfold y at cutW
  have cutY:0≤67668*a+51576*y+600660*H+1302*e-90300*v+642384*i-396354*b:=by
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
   ·have modL:(s+3*a-3*i+4*v+b+8-5*e)%10=0:=by
     unfold s
     clear * - hp hwr h range u
     omega
    have cutUM5:0≤1421436*s+1605048*a-13044*H+13020*e+334824*v+5495472*i-3654084*b:=by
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
   ·have modH:(y+256)%3=0:=by clear * - yi h range;omega
    have cutWM1:0≤-1595556*a+1421436*y-8400*H+7812*e-3210552*v+5855868*i-3045312*b:=by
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
