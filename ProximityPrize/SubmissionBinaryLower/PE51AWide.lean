import ProximityPrize.SubmissionBinaryLower.PackOfJEApply45
set_option Elab.async false
namespace ProximityPrize.SubmissionBinaryLower.B6430Wall1R
section
set_option maxHeartbeats 16000000
set_option maxRecDepth 5000
open Point39
theorem Point39.validPE49Aux16BigR0:Valid43 16 auxSpecE45 ⟨12380,12380,2893,11800,8852,6489,1012,0,0,3120,29516,64774,32357,0,520⟩:=by
 constructor
 ·intro K r w e v i a H c L xT yT b z q range b0 bi so src hz hsp mod16 hw gap hn hv3 cost
  rcases q with ⟨hH,hc,hL,hX,he,hi,hv,hr,ha,hK,hs,hv1,he1,hp⟩
  simp only[Weight.localPrice]
  norm_num[Range43] at range
  simp only[Point39.Zero,auxSpecE45,zero_mul] at cost
  clear hsp
  have zlo:16≤H:=by clear * - range;omega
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
  have pos:12380*(K-r+w)≤12380*K+12380*r-2893*w-8852*e-29516*v+64774*i-32357*b:=by
   linarith
  have neg: -12380*(K-r+w)-8852≤12380*K+12380*r-2893*w-8852*e-29516*v+64774*i-32357*b:=by
   linarith
  have negE:(K-r+w)%2=0 → -12380*(K-r+w)≤12380*K+12380*r-2893*w-8852*e-29516*v+64774*i-32357*b:=by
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
  have lo:16≤H:=by clear * - range;omega
  have hiH:H≤16:=by clear * - range;omega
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
  have lo:16≤H:=by clear * - range;omega
  have hiH:H≤16:=by clear * - range;omega
  have hf:0≤12380*K+12380*r-2893*w-8852*e-29516*v+64774*i-32357*b:=by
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
  have rlo:16≤ H:=by clear * - range;omega
  have rhi:H≤16:=by clear * - range;omega
  let s:=2*K-w+3*i-4*v-b
  let y:=3*r-2*G
  obtain ⟨hs0,hy,hy',py,hy3,ext,va,sy,yi,ie⟩:=numMain50 qn50 b0 bi so src sv hwr h2r h5 s y rfl rfl
  clear qn50
  have cutU:0≤480396*s+524808*a+39198*H-531120*e+150624*v+2445252*i-1461024*b:=by
   clear * - he hi hv b0 bi ie ha va hs0 sy rlo rhi
   clear_value s
   by_cases vv:v=1
   ·have:=va vv
    omega
   by_cases ii:i=1
   ·by_cases bb:b=1<;>first | omega | (rcases numA7 ha with av|av|av|av|av|av|av|av<;>omega)
   by_cases ee:e=1<;>omega
  unfold s at cutU
  have cutW:0≤-549828*a+480396*y+67524*H-318672*e-1062576*v+2331864*i-1164852*b:=by
   clear * - he hi hv b0 bi ie ha va hy hy3 hy' py rlo rhi
   clear_value y
   by_cases vv:v=1
   ·have:=va vv
    omega
   by_cases ii:i=1
   ·by_cases bb:b=1<;>first | omega | (rcases numA7 ha with av|av|av|av|av|av|av|av<;>omega)
   by_cases ee:e=1<;>omega
  unfold y at cutW
  have cutY:0≤19782*a+18166*y+157568*H-53112*e-28536*v+277224*i-157002*b:=by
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
   ·have modL:(s+3*a-3*i+4*v+b+6-5*e)%10=0:=by
     unfold s
     clear * - hp hwr h range u
     omega
    have cutUM5:0≤480396*s+524808*a-53994*H-531120*e+150624*v+2445252*i-1461024*b:=by
     clear * - he hi hv b0 bi ie ha va hs0 modL rlo rhi
     clear_value s
     rcases numOpt50 he hi hv b0 bi ie va with ⟨rfl,rfl,rfl,rfl,rfl⟩|⟨rfl,rfl,rfl,rfl⟩|⟨rfl,rfl,rfl,rfl⟩|⟨rfl,rfl,rfl,rfl⟩|⟨rfl,rfl,rfl,rfl⟩
     ·omega
     all_goals
      rcases numA4 ha with av|av|av|av|av<;>omega
    unfold s at cutUM5
    linarith
   ·have modH:(y+32)%3=0:=by clear * - yi h range;omega
    have cutWM1:0≤-549828*a+480396*y-7464*H-318672*e-1062576*v+2331864*i-1164852*b:=by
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
open Point39
set_option maxHeartbeats 10000000
set_option maxRecDepth 6500
section
theorem Point39.pePricea32:ValidE50 32 auxSpecE45 ⟨65,64,12,60,125,37,3,1,0,18,132,167,-9,0,3⟩ 1:=by
 constructor
 ·intro K r w e v i a H c L xT yT b z q range b0 bi so src hz hsp mod16 hw gap hn hv3 cost ρ qn qh
  obtain ⟨vre,vrw,vk,_⟩:=numZero50 q hw gap hn hv3
  rcases q with ⟨_,hc,hL,hX,⟨en,eu⟩,hi,⟨vn,iv⟩,hr,ha,hK,hs,hv1,_,hp⟩
  simp only[Weight.localPrice]
  norm_num[Range43] at range
  have lo:32≤H:=by omega
  have up:H≤32:=by omega
  have re:e ≤ r:=by clear * - en eu hr hp; omega
  have ze:e+i+v≤1:=by clear * - en eu hi vn iv hv3 src; by_cases vv:v=1<;>by_cases iz:i=1<;>omega
  have vw:v-i≤K+w:=by clear * - hi vn iv hv3 hn vk; by_cases vv:v=1<;>by_cases neg:w<0<;>omega
  simp only[Zero,auxSpecE45] at cost
  rcases cost with ⟨ct,l1,x1,y1⟩|⟨ct,l1,x1,z1,y1⟩|⟨ct,y1⟩|⟨ct,z1,y1⟩|⟨ct,y1⟩|⟨ct,x1,y1⟩|⟨ct,z1,y1⟩|⟨ct,y1⟩
  ·linarith only[hc,hi,vn,hs,b0,hz,re,qn,vrw,ct,l1,x1,y1]
  ·linarith only[hc,hi,vn,hs,b0,re,qn,vrw,ct,l1,x1,z1,y1]
  ·linarith only[lo,hc,hL,hX,hi,vn,hr,hs,b0,hz,re,qh,vrw,ct,y1]
  ·linarith only[lo,hc,hL,hX,eu,hi,hs,b0,re,qh,vrw,vw,ct,z1,y1]
  ·linarith only[lo,hc,hL,hX,eu,hi,hs,b0,hz,re,qh,vrw,vw,ct,y1]
  ·have zk:e+2*v≤K+i:=by
    clear * - en eu hp hi vn iv vk so hn src hv3 mod16 ct b0
    by_cases iz:i=1<;>by_cases vv:v=1<;>by_cases neg:w<0<;>omega
   have zw:e≤K+w+i:=by clear * - en eu hp hi vw mod16 ct src lo hr vn iv; omega
   linarith only[hc,hL,hi,vn,hK,b0,hz,qn,ct,x1,y1,zk,zw]
  ·linarith only[lo,hc,hL,hX,eu,hs,b0,so,qh,vre,vk,vw,ct,z1,y1]
  ·linarith only[lo,hc,hL,hX,eu,hs,b0,so,hz,qn,qh,ze,vw,ct,y1]
 ·intro K r w G e v i a H c L xT yT b z q range b0 bi so src sv hz evenH hG hw hcase parity fy
  obtain ⟨va,residual,rG,reH⟩:=numFar50 q b0 bi so evenH hG hw hcase
  rcases q with ⟨_,hc,hL,hX,⟨en,eu⟩,hi,⟨vn,iv⟩,hr,ha,hK,hs,hv1,_,hp⟩
  simp only[Weight.localPrice]
  norm_num[Range43] at range
  have lo:32≤H:=by omega
  have up:H≤32:=by omega
  have re:e ≤ r:=by clear * - en eu hr hp; omega
  simp only[auxSpecE45,zero_mul,add_zero] at fy
  rcases hcase with alt|alt<;>rcases parity with arg|⟨arg,argL⟩|arg
  ·linarith only[lo,hc,hL,hX,eu,hi,iv,hK,b0,so,hz,re,reH,fy,alt]
  ·linarith only[lo,hc,hX,eu,hi,iv,b0,so,hz,re,reH,fy,alt,arg,argL]
  ·linarith only[lo,hc,hL,hX,eu,hi,iv,b0,so,hz,re,reH,fy,alt,arg]
  ·linarith only[lo,hc,hL,hX,eu,hi,vn,ha,b0,so,hz,residual,reH,fy,alt,arg]
  ·linarith only[lo,hc,hX,eu,hi,hs,b0,hz,va,re,residual,reH,fy,alt,arg,argL]
  ·linarith only[lo,hc,hL,hX,eu,hi,hs,b0,hz,va,re,residual,reH,fy,alt,arg]
 ·intro K r w G e v i a H c L xT yT b z q range b0 bi so src hz hG ke ww hv3 l0 x0 hN
  rcases q with ⟨_,hc,hL,hX,⟨en,eu⟩,hi,⟨vn,iv⟩,hr,ha,hK,hs,hv1,_,hp⟩
  simp only[Weight.localPrice]
  norm_num[Range43] at range
  have lo:32≤H:=by omega
  have up:H≤32:=by omega
  have va:v≤a:=by clear * - vn iv hi ha hv1; by_cases vv:v=1<;>omega
  have re:e ≤ r:=by clear * - en eu hr hp; omega
  have reV:e+2*v ≤ r:=by clear * - hr en eu hi vn iv hp hv3; by_cases vv:v=1<;>omega
  have nk:e+2*v≤K+i:=by clear * - hr en eu hi vn iv hp hv3 so ke b0; by_cases vv:v=1<;>omega
  simp only[Near,auxSpecE45] at hN
  obtain ⟨M,hm,me,mx,large,rest,near⟩:=hN
  rcases hG with ge|⟨ge,gc⟩|⟨ge,gc⟩
  ·rcases near ge with ⟨mt,ny⟩|⟨mt,nl,nx,ny⟩|⟨mt,nl,nx,ny⟩|⟨nl,nx,ny⟩<;>rcases hm with mb|mb
   ·linarith only[lo,hc,eu,hi,hs,b0,so,hz,va,ww,reV,me,mx,ge,mb,mt,ny]
   ·have nex:3*H+2*e≤2*r+4*i:=by
     obtain ⟨d,hd⟩:=hv3.1
     clear * - en eu hp hi vn iv ge mb mt hd
     by_cases iz:i=1<;>omega
    linarith only[lo,hc,eu,hi,hs,b0,so,hz,ke,reV,me,mx,mb,mt,ny,nex]
   ·linarith only[lo,hc,eu,hi,hs,b0,so,hz,va,ww,reV,mx,ge,mb,mt,nl,ny]
   ·have nex:2*H+2*e≤2*r+4*i:=by
     obtain ⟨d,hd⟩:=hv3.1
     clear * - en eu hp hi vn iv ge mb mt hd
     by_cases iz:i=1<;>omega
    linarith only[lo,hc,eu,hi,hs,b0,so,hz,ke,reV,mx,mb,mt,nl,ny,nex]
   ·linarith only[lo,hc,hL,eu,hi,hs,b0,so,hz,va,ww,reV,me,mx,mb,mt,ny]
   ·have nex:1*H+2*e≤2*r+4*i:=by
     obtain ⟨d,hd⟩:=hv3.1
     clear * - en eu hp hi vn iv ge mb mt hd
     by_cases iz:i=1<;>omega
    linarith only[lo,hc,eu,iv,b0,so,hz,ke,reV,me,mx,ge,mb,mt,ny,nex]
   ·linarith only[lo,hc,hL,eu,hi,hs,b0,so,hz,va,ke,reV,me,mx,ge,mb,ny]
   ·linarith only[hc,hi,vn,b0,hz,re,ke,ww,ge,nl,nx,ny,nk]
  ·have ny:=rest (by omega)
   rcases hm with mb|mb<;>rcases le_or_gt M (4*G-H) with mG|mG
   ·linarith only[lo,hc,eu,hi,hs,b0,so,hz,va,ww,l0,x0,reV,ge,gc,mb,ny]
   ·obtain ⟨mL,mG⟩:=large mG
    linarith only[lo,hc,eu,hi,hs,b0,so,hz,ke,x0,reV,ge,gc,ny,mL,mG]
   ·linarith only[lo,eu,hi,hs,b0,so,hz,ke,l0,x0,reV,me,ge,gc,mb,ny]
   ·obtain ⟨mL,mG⟩:=large mG
    linarith only[lo,eu,hi,hs,b0,so,hz,ke,l0,x0,reV,ge,gc,mb,ny,mL]
  ·have ny:=rest (by omega)
   rcases hm with mb|mb<;>rcases le_or_gt M (4*G-H) with mG|mG
   ·linarith only[lo,hc,eu,hi,hs,b0,so,hz,va,ww,l0,x0,reV,ge,gc,mb,ny]
   ·obtain ⟨mL,mG⟩:=large mG
    linarith only[lo,eu,hi,hs,b0,so,hz,va,ke,reV,mx,ge,gc,mb,ny,mL,mG]
   ·linarith only[lo,eu,hi,hs,b0,so,hz,ke,reV,me,mx,ge,gc,mb,ny,mG]
   ·obtain ⟨mL,mG⟩:=large mG
    linarith only[hi,vn,b0,hz,re,ke,ww,mx,ge,gc,ny,nk,mL,mG]
 ·intro K r w G e v i a H c L xT yT b z q range b0 bi so src sv hz hmc hw geq h2r h5 hmt hmt2 hmt3 ht ρ qn qh
  obtain ⟨_,k1,k2,_,k3,k4,vK,_,_,ie⟩:=numMain50 q b0 bi so src sv geq h2r h5 _ _ rfl rfl
  rcases q with ⟨_,hc,hL,hX,⟨en,eu⟩,hi,⟨vn,iv⟩,hr,ha,hK,hs,hv1,_,hp⟩
  simp only[Weight.localPrice]
  norm_num[Range43] at range
  have lo:32≤H:=by omega
  have up:H≤32:=by omega
  have va:v≤a:=by clear * - vn iv hi ha hv1; by_cases vv:v=1<;>omega
  have re:e ≤ r:=by clear * - en eu hr hp; omega
  have wr:r+1≤w:=by omega
  rcases hmc with ge|⟨ge,gc⟩|⟨ge,gc⟩|⟨ge,gc,gc2⟩
  ·have mh:=ht ge
   simp only[Main,auxSpecE45] at mh
   rcases mh with ⟨arg,nl,nx,ny⟩|⟨arg,nx,ny⟩|⟨arg,nl,ny⟩|⟨arg,ny⟩|⟨arg,nl,nx,ny⟩|⟨arg,nx,ny⟩|⟨arg,nl,ny,_⟩|⟨arg,ny⟩
   ·linarith only[lo,hc,eu,ha,hs,b0,so,hz,va,qh,wr,geq,ge,arg,ny,nl,nx]
   ·linarith only[lo,hc,hL,eu,vn,ha,hs,b0,hz,qn,qh,geq,k4,ge,arg,ny,nx]
   ·linarith only[lo,hc,hX,eu,vn,ha,hs,b0,hz,qn,qh,geq,k4,ge,arg,ny,nl]
   ·linarith only[lo,hc,hL,hX,eu,ha,hs,b0,so,hz,qh,geq,k2,k4,ge,arg,ny]
   ·linarith only[lo,hc,hL,hX,eu,hs,b0,so,hz,va,qh,wr,k2,ge,arg,ny,nl]
   ·have choices:=numOpt50 ⟨en,eu⟩ hi ⟨vn,iv⟩ b0 bi ie vK
    have mc6:0≤3*r+3*e-6*v-72:=by
     clear * - choices up lo so wr geq k1 k2 hp ha ge arg
     rcases choices with a0|a0|a0|a0|a0<;>omega
    linarith only[hc,hL,eu,hi,vn,b0,hz,up,qn,geq,k4,ge,arg,ny,nx,mc6]
   ·have choices:=numOpt50 ⟨en,eu⟩ hi ⟨vn,iv⟩ b0 bi ie vK
    have mc1:0≤2*r-a+i-2*v-43:=by
     clear * - choices up lo so wr geq k1 k2 hp ha ge arg
     rcases choices with a0|a0|a0|a0|a0<;>omega
    have mc4:0≤3*r-e-a+3*i-2*v-65:=by
     clear * - choices up lo so wr geq k1 k2 hp ha ge arg
     rcases choices with a0|a0|a0|a0|a0<;>omega
    linarith only[hc,hX,eu,b0,hz,up,qn,geq,k1,k3,ge,arg,ny,nl,mc1,mc4]
   ·linarith only[lo,hc,hL,hX,eu,hi,b0,so,hz,va,qh,geq,k1,k2,ge,arg,ny]
  ·have ny:=hmt (by omega)
   simp only[auxSpecE45] at ny
   rcases hmt2 ge with arg|⟨arg,nl⟩|arg
   ·linarith only[lo,hL,hX,eu,hs,b0,so,hz,va,re,qh,wr,geq,k2,ny,ge,gc]
   ·linarith only[lo,hc,hL,hX,eu,hs,b0,so,hz,va,re,qh,wr,k2,ny,gc,arg]
   ·linarith only[lo,hc,hL,hX,eu,hs,b0,so,hz,va,re,qh,wr,k2,ny,gc,arg]
  ·have ny:=hmt (by omega)
   simp only[auxSpecE45] at ny
   rcases hmt3 ge with ⟨_,arg|arg⟩|⟨arg,nl,nx⟩|arg
   ·linarith only[lo,hL,hX,eu,hs,b0,so,hz,va,re,qh,wr,geq,k2,ny,ge,gc]
   ·linarith only[lo,hL,hX,eu,hi,hs,b0,so,hz,va,re,qh,wr,k2,ny,gc,arg]
   ·linarith only[lo,eu,hi,hs,b0,so,hz,va,re,qh,wr,k2,ny,gc,arg,nl,nx]
   ·linarith only[lo,hL,hX,eu,hi,hs,b0,so,hz,va,re,qh,wr,k2,ny,gc,arg]
  ·have ny:=hmt (by omega)
   simp only[auxSpecE45] at ny
   linarith only[lo,hL,hX,eu,hs,b0,so,hz,va,re,qh,wr,geq,k2,ny,gc,gc2]
theorem Point39.pePricea64C:ValidE50 64 auxSpecE45 ⟨12,20,0,19,1,13,1,0,0,6,0,72,2,5,1⟩ 2:=by
 constructor
 ·intro K r w e v i a H c L xT yT b z q range b0 bi so src hz hsp mod16 hw gap hn hv3 cost ρ qn qh
  obtain ⟨vre,vrw,vk,_⟩:=numZero50 q hw gap hn hv3
  rcases q with ⟨_,hc,hL,hX,⟨en,eu⟩,hi,⟨vn,iv⟩,hr,ha,hK,hs,hv1,_,hp⟩
  simp only[Weight.localPrice]
  norm_num[Range43] at range
  have lo:64≤H:=by omega
  have up:H≤64:=by omega
  have re:e ≤ r:=by clear * - en eu hr hp; omega
  have vw:v-i≤K+w:=by clear * - hi vn iv hv3 hn vk; by_cases vv:v=1<;>by_cases neg:w<0<;>omega
  simp only[Zero,auxSpecE45] at cost
  rcases cost with ⟨ct,l1,x1,y1⟩|⟨ct,l1,x1,z1,y1⟩|⟨ct,y1⟩|⟨ct,z1,y1⟩|⟨ct,y1⟩|⟨ct,x1,y1⟩|⟨ct,z1,y1⟩|⟨ct,y1⟩
  ·linarith only[hc,hi,vn,hr,hs,bi,hz,re,qn,vw,l1,y1]
  ·linarith only[hc,hi,vn,hr,hs,bi,re,qn,vw,l1,z1,y1]
  ·linarith only[lo,hc,hL,en,vn,iv,hr,bi,hz,qn,qh,vrw,ct,y1]
  ·linarith only[lo,hc,hL,en,vn,hr,hs,bi,qn,qh,vrw,ct,z1,y1]
  ·linarith only[lo,hc,hL,en,vn,hr,hs,bi,hz,qn,qh,vrw,ct,y1]
  ·have zw:e≤K+w+i:=by clear * - en eu hp hi vw mod16 ct src lo hr vn iv; omega
   linarith only[hc,hL,hi,vn,hK,bi,hz,qn,vw,ct,y1,zw]
  ·linarith only[lo,hc,hL,vn,hr,hs,bi,re,qn,qh,vw,ct,z1,y1]
  ·linarith only[lo,hc,hL,vn,hr,hs,bi,hz,re,qn,qh,vw,ct,y1]
 ·intro K r w G e v i a H c L xT yT b z q range b0 bi so src sv hz evenH hG hw hcase parity fy
  obtain ⟨va,residual,rG,reH⟩:=numFar50 q b0 bi so evenH hG hw hcase
  rcases q with ⟨_,hc,hL,hX,⟨en,eu⟩,hi,⟨vn,iv⟩,hr,ha,hK,hs,hv1,_,hp⟩
  simp only[Weight.localPrice]
  norm_num[Range43] at range
  have lo:64≤H:=by omega
  have up:H≤64:=by omega
  simp only[auxSpecE45,zero_mul,add_zero] at fy
  rcases hcase with alt|alt<;>rcases parity with arg|⟨arg,argL⟩|arg
  ·linarith only[hc,hL,en,hi,hr,hK,bi,hz,hG,fy,alt]
  ·linarith only[hc,en,hi,hr,hs,bi,hz,hG,fy,alt,arg,argL]
  ·linarith only[hc,hL,en,hi,hr,hs,bi,hz,hG,fy,alt,arg]
  ·linarith only[hc,hL,en,hi,vn,ha,hs,b0,so,hz,hG,fy,alt,arg]
  ·linarith only[hc,en,hi,vn,hs,bi,hz,residual,rG,reH,fy,arg,argL]
  ·linarith only[hc,hL,en,hi,hs,bi,hz,hG,hw,rG,fy,arg]
 ·intro K r w G e v i a H c L xT yT b z q range b0 bi so src hz hG ke ww hv3 l0 x0 hN
  rcases q with ⟨_,hc,hL,hX,⟨en,eu⟩,hi,⟨vn,iv⟩,hr,ha,hK,hs,hv1,_,hp⟩
  simp only[Weight.localPrice]
  norm_num[Range43] at range
  have lo:64≤H:=by omega
  have up:H≤64:=by omega
  simp only[Near,auxSpecE45] at hN
  obtain ⟨M,hm,me,mx,large,rest,near⟩:=hN
  rcases hG with ge|⟨ge,gc⟩|⟨ge,gc⟩
  ·rcases near ge with ⟨mt,ny⟩|⟨mt,nl,nx,ny⟩|⟨mt,nl,nx,ny⟩|⟨nl,nx,ny⟩<;>rcases hm with mb|mb
   ·linarith only[hc,en,hi,ha,hs,bi,hz,ke,me,ge,mb,mt,ny]
   ·linarith only[hc,en,hi,hr,hs,bi,hz,ke,me,ge,mb,mt,ny]
   ·linarith only[hc,en,hi,hr,ha,hs,bi,hz,ke,ge,mb,mt,nl,ny]
   ·linarith only[hc,en,hi,hr,hs,bi,hz,ke,me,ge,mb,mt,ny]
   ·linarith only[hc,hL,en,hi,hr,ha,hs,bi,hz,ke,me,mb,mt,ny]
   ·linarith only[hc,en,hi,hr,hs,bi,hz,ke,me,ge,mb,mt,ny]
   ·linarith only[hc,hL,en,hi,hr,ha,hs,bi,hz,ke,me,ge,mb,ny]
   ·linarith only[hc,en,hi,hr,hs,bi,hz,ke,ge,nl,ny]
  ·have ny:=rest (by omega)
   rcases hm with mb|mb<;>rcases le_or_gt M (4*G-H) with mG|mG
   ·linarith only[hc,en,hi,ha,hs,bi,hz,ke,l0,ge,gc,mb,ny,mG]
   ·obtain ⟨mL,mG⟩:=large mG
    linarith only[hc,en,hi,hr,ha,hs,bi,hz,ke,l0,me,ge,mb,ny]
   ·linarith only[hc,en,hi,hs,bi,hz,ke,me,ge,gc,mb,ny,mG]
   ·obtain ⟨mL,mG⟩:=large mG
    linarith only[hc,en,hi,hr,hs,bi,hz,ke,me,ge,gc,mb,ny]
  ·have ny:=rest (by omega)
   rcases hm with mb|mb<;>rcases le_or_gt M (4*G-H) with mG|mG
   ·linarith only[hc,en,hi,hr,ha,hs,bi,hz,ke,l0,ge,gc,mb,ny]
   ·obtain ⟨mL,mG⟩:=large mG
    linarith only[hc,en,hi,hr,ha,hs,bi,hz,ke,l0,ge,gc,mb,ny]
   ·linarith only[hL,en,hi,hr,hs,bi,hz,ke,me,gc,mb,ny,mG]
   ·obtain ⟨mL,mG⟩:=large mG
    linarith only[en,hi,hr,hs,bi,hz,ke,me,ge,gc,mb,ny]
 ·intro K r w G e v i a H c L xT yT b z q range b0 bi so src sv hz hmc hw geq h2r h5 hmt hmt2 hmt3 ht ρ qn qh
  obtain ⟨_,k1,k2,_,k3,k4,vK,_,_,ie⟩:=numMain50 q b0 bi so src sv geq h2r h5 _ _ rfl rfl
  rcases q with ⟨_,hc,hL,hX,⟨en,eu⟩,hi,⟨vn,iv⟩,hr,ha,hK,hs,hv1,_,hp⟩
  simp only[Weight.localPrice]
  norm_num[Range43] at range
  have lo:64≤H:=by omega
  have up:H≤64:=by omega
  have wr:r+1≤w:=by omega
  rcases hmc with ge|⟨ge,gc⟩|⟨ge,gc⟩|⟨ge,gc,gc2⟩
  ·have mh:=ht ge
   simp only[Main,auxSpecE45] at mh
   rcases mh with ⟨arg,nl,nx,ny⟩|⟨arg,nx,ny⟩|⟨arg,nl,ny⟩|⟨arg,ny⟩|⟨arg,nl,nx,ny⟩|⟨arg,nx,ny⟩|⟨arg,nl,ny,_⟩|⟨arg,ny⟩
   ·linarith only[lo,hc,en,ha,hs,bi,hz,qn,qh,wr,geq,ge,arg,ny,nl]
   ·linarith only[lo,hc,hL,en,vn,ha,hs,b0,so,hz,qn,qh,geq,ge,arg,ny]
   ·linarith only[lo,hc,en,vn,ha,hs,b0,so,hz,qn,qh,geq,ge,arg,ny,nl]
   ·linarith only[lo,hc,hL,en,vn,ha,hs,b0,so,hz,qn,qh,geq,ge,arg,ny]
   ·linarith only[lo,hc,hL,en,hr,ha,hs,bi,hz,qn,qh,geq,k2,arg,ny]
   ·have choices:=numOpt50 ⟨en,eu⟩ hi ⟨vn,iv⟩ b0 bi ie vK
    have mc6:0≤3*r+3*e-6*v-138:=by
     clear * - choices up lo so wr geq k1 k2 hp ha ge arg
     rcases choices with a0|a0|a0|a0|a0<;>omega
    linarith only[hc,hL,hi,vn,ha,b0,hz,up,qn,geq,k4,ge,arg,ny,mc6]
   ·have choices:=numOpt50 ⟨en,eu⟩ hi ⟨vn,iv⟩ b0 bi ie vK
    have mc1:0≤2*r-a+i-3*v-86:=by
     clear * - choices up lo so wr geq k1 k2 hp ha ge arg
     rcases choices with a0|a0|a0|a0|a0<;>omega
    have mc5:0≤4*r+2*e-a+i-7*v-174:=by
     clear * - choices up lo so wr geq k1 k2 hp ha ge arg
     rcases choices with a0|a0|a0|a0|a0<;>omega
    linarith only[hc,eu,vn,iv,bi,hz,up,qh,geq,ge,arg,ny,nl,mc1,mc5]
   ·linarith only[lo,hc,hL,en,ha,hs,bi,hz,qn,qh,geq,k2,ge,arg,ny]
  ·have ny:=hmt (by omega)
   simp only[auxSpecE45] at ny
   rcases hmt2 ge with arg|⟨arg,nl⟩|arg
   ·linarith only[lo,hc,hL,en,hr,ha,hs,bi,hz,qn,qh,geq,ny,ge,gc]
   ·linarith only[lo,hL,en,hr,ha,hs,bi,hz,qn,qh,geq,ny,gc,arg,nl]
   ·linarith only[lo,hL,en,hr,ha,hs,bi,hz,qn,qh,geq,k2,ny,gc,arg]
  ·have ny:=hmt (by omega)
   simp only[auxSpecE45] at ny
   rcases hmt3 ge with ⟨_,arg|arg⟩|⟨arg,nl,nx⟩|arg
   ·linarith only[lo,hL,en,hr,ha,hs,bi,hz,qn,qh,geq,k2,ny,ge,gc]
   ·linarith only[lo,hL,en,hr,ha,hs,bi,hz,qn,qh,geq,k2,ny,gc,arg]
   ·linarith only[lo,en,hr,ha,hs,bi,hz,qn,qh,geq,k2,ny,gc,arg,nl]
   ·linarith only[lo,hL,en,hr,ha,hs,bi,hz,qn,qh,geq,k2,ny,gc,arg]
  ·have ny:=hmt (by omega)
   simp only[auxSpecE45] at ny
   linarith only[lo,hc,hL,en,hr,ha,hs,bi,hz,qn,qh,geq,ny,gc,gc2]
theorem Point39.pePricea64L:ValidE50 64 auxSpecE45 ⟨129,133,24,124,259,74,7,2,0,36,270,246,-18,0,6⟩ 2:=by
 constructor
 ·intro K r w e v i a H c L xT yT b z q range b0 bi so src hz hsp mod16 hw gap hn hv3 cost ρ qn qh
  obtain ⟨vre,vrw,vk,_⟩:=numZero50 q hw gap hn hv3
  rcases q with ⟨_,hc,hL,hX,⟨en,eu⟩,hi,⟨vn,iv⟩,hr,ha,hK,hs,hv1,_,hp⟩
  simp only[Weight.localPrice]
  norm_num[Range43] at range
  have lo:64≤H:=by omega
  have up:H≤64:=by omega
  have re:e ≤ r:=by clear * - en eu hr hp; omega
  have ze:e+i+v≤1:=by clear * - en eu hi vn iv hv3 src; by_cases vv:v=1<;>by_cases iz:i=1<;>omega
  have vw:v-i≤K+w:=by clear * - hi vn iv hv3 hn vk; by_cases vv:v=1<;>by_cases neg:w<0<;>omega
  simp only[Zero,auxSpecE45] at cost
  rcases cost with ⟨ct,l1,x1,y1⟩|⟨ct,l1,x1,z1,y1⟩|⟨ct,y1⟩|⟨ct,z1,y1⟩|⟨ct,y1⟩|⟨ct,x1,y1⟩|⟨ct,z1,y1⟩|⟨ct,y1⟩
  ·linarith only[hc,hi,vn,hs,b0,hz,re,qn,vrw,ct,l1,x1,y1]
  ·linarith only[hc,hi,vn,hs,b0,re,qn,vrw,ct,l1,x1,z1,y1]
  ·linarith only[lo,hc,hL,hX,hi,vn,hr,hs,b0,hz,re,qh,vrw,ct,y1]
  ·linarith only[lo,hc,hL,hX,eu,hs,b0,hz,re,qh,vrw,vw,ct,z1,y1]
  ·linarith only[lo,hc,hL,hX,eu,hs,b0,hz,re,qh,vre,vrw,vw,ct,y1]
  ·have zk:e+2*v≤K+i:=by
    clear * - en eu hp hi vn iv vk so hn src hv3 mod16 ct b0
    by_cases iz:i=1<;>by_cases vv:v=1<;>by_cases neg:w<0<;>omega
   have zw:e≤K+w+i:=by clear * - en eu hp hi vw mod16 ct src lo hr vn iv; omega
   linarith only[lo,hc,hL,vn,hK,b0,hz,qn,ze,ct,x1,y1,zk,zw]
  ·linarith only[lo,hc,hL,hX,eu,hs,b0,qh,ze,vre,vk,vw,ct,z1,y1]
  ·linarith only[lo,hc,hL,hX,eu,hs,b0,so,hz,qh,ze,vre,vw,ct,y1]
 ·intro K r w G e v i a H c L xT yT b z q range b0 bi so src sv hz evenH hG hw hcase parity fy
  obtain ⟨va,residual,rG,reH⟩:=numFar50 q b0 bi so evenH hG hw hcase
  rcases q with ⟨_,hc,hL,hX,⟨en,eu⟩,hi,⟨vn,iv⟩,hr,ha,hK,hs,hv1,_,hp⟩
  simp only[Weight.localPrice]
  norm_num[Range43] at range
  have lo:64≤H:=by omega
  have up:H≤64:=by omega
  have re:e ≤ r:=by clear * - en eu hr hp; omega
  simp only[auxSpecE45,zero_mul,add_zero] at fy
  rcases hcase with alt|alt<;>rcases parity with arg|⟨arg,argL⟩|arg
  ·linarith only[lo,hc,hL,hX,eu,hi,iv,hK,b0,so,hz,re,reH,fy,alt]
  ·linarith only[lo,hc,hX,eu,hi,iv,b0,so,hz,re,reH,fy,alt,arg,argL]
  ·linarith only[lo,hc,hL,hX,eu,hi,iv,b0,so,hz,re,reH,fy,alt,arg]
  ·linarith only[lo,hc,hL,hX,eu,hi,ha,b0,so,hz,va,residual,reH,fy,alt,arg]
  ·linarith only[lo,hc,hX,eu,hi,hs,b0,hz,va,re,residual,reH,fy,alt,arg,argL]
  ·linarith only[lo,hc,hL,hX,eu,hi,hs,b0,hz,va,re,residual,reH,fy,alt,arg]
 ·intro K r w G e v i a H c L xT yT b z q range b0 bi so src hz hG ke ww hv3 l0 x0 hN
  rcases q with ⟨_,hc,hL,hX,⟨en,eu⟩,hi,⟨vn,iv⟩,hr,ha,hK,hs,hv1,_,hp⟩
  simp only[Weight.localPrice]
  norm_num[Range43] at range
  have lo:64≤H:=by omega
  have up:H≤64:=by omega
  have va:v≤a:=by clear * - vn iv hi ha hv1; by_cases vv:v=1<;>omega
  have re:e ≤ r:=by clear * - en eu hr hp; omega
  have reV:e+2*v ≤ r:=by clear * - hr en eu hi vn iv hp hv3; by_cases vv:v=1<;>omega
  have nk:e+2*v≤K+i:=by clear * - hr en eu hi vn iv hp hv3 so ke b0; by_cases vv:v=1<;>omega
  simp only[Near,auxSpecE45] at hN
  obtain ⟨M,hm,me,mx,large,rest,near⟩:=hN
  rcases hG with ge|⟨ge,gc⟩|⟨ge,gc⟩
  ·rcases near ge with ⟨mt,ny⟩|⟨mt,nl,nx,ny⟩|⟨mt,nl,nx,ny⟩|⟨nl,nx,ny⟩<;>rcases hm with mb|mb
   ·linarith only[lo,hc,eu,hi,hs,b0,so,hz,va,ww,reV,me,mx,ge,mb,mt,ny]
   ·linarith only[lo,hc,eu,iv,hs,b0,so,hz,ke,reV,me,mx,ge,mb,mt,ny]
   ·linarith only[lo,hc,eu,hi,hs,b0,so,hz,va,ww,reV,mx,ge,mb,mt,nl,ny]
   ·linarith only[lo,hc,eu,iv,hs,b0,so,hz,ke,reV,mx,ge,mb,mt,nl,ny]
   ·linarith only[lo,hc,hL,eu,hi,hs,b0,so,hz,va,ww,reV,me,mx,mb,mt,ny]
   ·linarith only[lo,hc,eu,iv,hs,b0,so,hz,ke,reV,me,mx,ge,mb,mt,ny]
   ·linarith only[lo,hc,hL,eu,hi,hs,b0,so,hz,va,ke,reV,me,mx,ge,mb,ny]
   ·linarith only[hc,hi,vn,b0,hz,re,ke,ww,ge,nl,nx,ny,nk]
  ·have ny:=rest (by omega)
   rcases hm with mb|mb<;>rcases le_or_gt M (4*G-H) with mG|mG
   ·linarith only[lo,hc,eu,hi,hs,b0,so,hz,va,ww,l0,x0,reV,ge,gc,mb,ny]
   ·obtain ⟨mL,mG⟩:=large mG
    linarith only[lo,hc,eu,hi,hs,b0,so,hz,ke,x0,reV,ge,gc,ny,mL,mG]
   ·linarith only[lo,eu,hi,hs,b0,so,hz,ke,l0,x0,reV,me,ge,gc,mb,ny]
   ·obtain ⟨mL,mG⟩:=large mG
    linarith only[lo,eu,hi,hs,b0,so,hz,ke,l0,x0,reV,ge,gc,mb,ny,mL]
  ·have ny:=rest (by omega)
   rcases hm with mb|mb<;>rcases le_or_gt M (4*G-H) with mG|mG
   ·linarith only[lo,hc,eu,hi,hs,b0,so,hz,va,ww,l0,x0,reV,ge,gc,mb,ny]
   ·obtain ⟨mL,mG⟩:=large mG
    linarith only[lo,eu,hi,hs,b0,so,hz,va,ke,x0,reV,ge,gc,mb,ny,mL,mG]
   ·linarith only[lo,eu,hi,hs,b0,so,hz,ke,reV,me,mx,ge,gc,mb,ny,mG]
   ·obtain ⟨mL,mG⟩:=large mG
    linarith only[hi,vn,b0,hz,re,ke,ww,mx,ge,gc,ny,nk,mL,mG]
 ·intro K r w G e v i a H c L xT yT b z q range b0 bi so src sv hz hmc hw geq h2r h5 hmt hmt2 hmt3 ht ρ qn qh
  obtain ⟨_,k1,k2,_,k3,k4,vK,_,_,ie⟩:=numMain50 q b0 bi so src sv geq h2r h5 _ _ rfl rfl
  rcases q with ⟨_,hc,hL,hX,⟨en,eu⟩,hi,⟨vn,iv⟩,hr,ha,hK,hs,hv1,_,hp⟩
  simp only[Weight.localPrice]
  norm_num[Range43] at range
  have lo:64≤H:=by omega
  have up:H≤64:=by omega
  have va:v≤a:=by clear * - vn iv hi ha hv1; by_cases vv:v=1<;>omega
  have re:e ≤ r:=by clear * - en eu hr hp; omega
  have wr:r+1≤w:=by omega
  rcases hmc with ge|⟨ge,gc⟩|⟨ge,gc⟩|⟨ge,gc,gc2⟩
  ·have mh:=ht ge
   simp only[Main,auxSpecE45] at mh
   rcases mh with ⟨arg,nl,nx,ny⟩|⟨arg,nx,ny⟩|⟨arg,nl,ny⟩|⟨arg,ny⟩|⟨arg,nl,nx,ny⟩|⟨arg,nx,ny⟩|⟨arg,nl,ny,_⟩|⟨arg,ny⟩
   ·linarith only[lo,hc,eu,hs,b0,so,hz,va,qn,qh,geq,k2,ge,arg,ny,nl,nx]
   ·linarith only[lo,hc,hL,eu,ha,hs,b0,so,hz,va,qn,qh,geq,ge,arg,ny,nx]
   ·linarith only[lo,hc,hX,eu,vn,ha,hs,b0,so,hz,qn,qh,geq,ge,arg,ny,nl]
   ·linarith only[lo,hc,hL,hX,eu,ha,hs,b0,so,hz,va,qn,qh,geq,k2,ge,ny]
   ·linarith only[lo,hc,hL,hX,eu,hs,b0,so,hz,va,re,qn,qh,k2,ge,arg,ny]
   ·have choices:=numOpt50 ⟨en,eu⟩ hi ⟨vn,iv⟩ b0 bi ie vK
    have mc4:0≤3*r+e-a+i-5*v-136:=by
     clear * - choices up lo so wr geq k1 k2 hp ha ge arg
     rcases choices with a0|a0|a0|a0|a0<;>omega
    have mc5:0≤4*r+2*e-a+i-7*v-182:=by
     clear * - choices up lo so wr geq k1 k2 hp ha ge arg
     rcases choices with a0|a0|a0|a0|a0<;>omega
    linarith only[hc,hL,eu,vn,b0,hz,up,qn,geq,k4,ge,arg,ny,nx,mc4,mc5]
   ·have choices:=numOpt50 ⟨en,eu⟩ hi ⟨vn,iv⟩ b0 bi ie vK
    have mc1:0≤2*r-a+i-3*v-86:=by
     clear * - choices up lo so wr geq k1 k2 hp ha ge arg
     rcases choices with a0|a0|a0|a0|a0<;>omega
    have mc4:0≤3*r+e-a+i-5*v-130:=by
     clear * - choices up lo so wr geq k1 k2 hp ha ge arg
     rcases choices with a0|a0|a0|a0|a0<;>omega
    linarith only[hc,hX,eu,hi,vn,b0,hz,up,qh,geq,k3,ge,arg,ny,nl,mc1,mc4]
   ·linarith only[lo,hc,hL,hX,eu,b0,so,hz,va,qn,qh,geq,k1,k2,ge,arg,ny]
  ·have ny:=hmt (by omega)
   simp only[auxSpecE45] at ny
   rcases hmt2 ge with arg|⟨arg,nl⟩|arg
   ·linarith only[lo,hL,hX,eu,hs,b0,so,hz,va,re,qn,qh,wr,geq,ny,ge,gc]
   ·linarith only[lo,hL,hX,eu,hs,b0,so,hz,va,re,qn,qh,geq,k2,ny,gc,arg]
   ·linarith only[lo,hL,hX,eu,hs,b0,so,hz,va,re,qn,qh,geq,k2,ny,gc,arg]
  ·have ny:=hmt (by omega)
   simp only[auxSpecE45] at ny
   rcases hmt3 ge with ⟨_,arg|arg⟩|⟨arg,nl,nx⟩|arg
   ·linarith only[lo,hL,hX,eu,hs,b0,so,hz,va,re,qn,qh,geq,k2,ny,ge,gc]
   ·linarith only[lo,hL,hX,eu,hs,b0,so,hz,va,re,qn,qh,geq,k2,ny,gc,arg]
   ·linarith only[lo,hL,hX,eu,hs,b0,so,hz,va,re,qn,qh,geq,k2,ny,gc,arg]
   ·linarith only[lo,hL,hX,eu,hs,b0,so,hz,va,re,qn,qh,geq,k2,ny,gc,arg]
  ·have ny:=hmt (by omega)
   simp only[auxSpecE45] at ny
   linarith only[lo,hL,hX,eu,hs,b0,so,hz,va,re,qn,qh,wr,geq,ny,gc,gc2]
end
section
theorem Point39.pePricea128G (T:ℤ) (bound:128≤T):ValidE50 T auxSpecE45 ⟨78,124,0,118,113,75,7,0,0,36,243,330,6,0,6⟩ 7:=by
 constructor
 ·intro K r w e v i a H c L xT yT b z q range b0 bi so src hz hsp mod16 hw gap hn hv3 cost ρ qn qh
  obtain ⟨vre,vrw,vk,_⟩:=numZero50 q hw gap hn hv3
  rcases q with ⟨_,hc,hL,hX,⟨en,eu⟩,hi,⟨vn,iv⟩,hr,ha,hK,hs,hv1,_,hp⟩
  simp only[Weight.localPrice]
  have heq:H=T:=by clear * - range bound; unfold Range43 at range; split_ifs at range<;>omega
  have lo:128≤H:=by omega
  have re:e ≤ r:=by clear * - en eu hr hp; omega
  have ze:e+i+v≤1:=by clear * - en eu hi vn iv hv3 src; by_cases vv:v=1<;>by_cases iz:i=1<;>omega
  have vw:v-i≤K+w:=by clear * - hi vn iv hv3 hn vk; by_cases vv:v=1<;>by_cases neg:w<0<;>omega
  simp only[Zero,auxSpecE45] at cost
  rcases cost with ⟨ct,l1,x1,y1⟩|⟨ct,l1,x1,z1,y1⟩|⟨ct,y1⟩|⟨ct,z1,y1⟩|⟨ct,y1⟩|⟨ct,x1,y1⟩|⟨ct,z1,y1⟩|⟨ct,y1⟩
  ·linarith only[hc,hi,hs,bi,hz,re,qn,vrw,vw,ct,l1,y1]
  ·linarith only[hc,hi,hs,bi,re,qn,vrw,vw,ct,l1,z1,y1]
  ·linarith only[lo,hc,hL,en,vn,iv,hr,bi,hz,qn,qh,vrw,ct,y1]
  ·linarith only[lo,hc,hL,hr,hs,bi,so,qn,qh,vre,vrw,ct,z1,y1]
  ·linarith only[lo,hc,hL,hr,hs,bi,so,hz,qn,qh,vre,vrw,ct,y1]
  ·have zk:e+2*v≤K+i:=by
    clear * - en eu hp hi vn iv vk so hn src hv3 mod16 ct b0
    by_cases iz:i=1<;>by_cases vv:v=1<;>by_cases neg:w<0<;>omega
   have zw:e≤K+w+i:=by clear * - en eu hp hi vw mod16 ct src lo hr vn iv; omega
   linarith only[hc,hL,hi,bi,so,hz,qn,vw,ct,y1,zk,zw]
  ·linarith only[lo,hc,hL,eu,hs,so,qn,qh,ze,vre,vw,ct,z1,y1]
  ·linarith only[lo,hc,hL,eu,hs,so,hz,qn,qh,ze,vre,vw,ct,y1]
 ·intro K r w G e v i a H c L xT yT b z q range b0 bi so src sv hz evenH hG hw hcase parity fy
  obtain ⟨va,residual,rG,reH⟩:=numFar50 q b0 bi so evenH hG hw hcase
  rcases q with ⟨_,hc,hL,hX,⟨en,eu⟩,hi,⟨vn,iv⟩,hr,ha,hK,hs,hv1,_,hp⟩
  simp only[Weight.localPrice]
  have heq:H=T:=by clear * - range bound; unfold Range43 at range; split_ifs at range<;>omega
  have lo:128≤H:=by omega
  have re:e ≤ r:=by clear * - en eu hr hp; omega
  simp only[auxSpecE45,zero_mul,add_zero] at fy
  rcases hcase with alt|alt<;>rcases parity with arg|⟨arg,argL⟩|arg
  ·linarith only[lo,hc,hL,eu,hi,iv,hK,bi,hz,re,reH,fy,alt]
  ·linarith only[lo,hc,eu,hi,iv,b0,so,hz,re,reH,fy,alt,arg,argL]
  ·linarith only[lo,hc,hL,eu,hi,iv,b0,so,hz,re,reH,fy,alt,arg]
  ·linarith only[lo,hc,hL,eu,hi,b0,so,hz,va,re,hG,reH,fy,alt,arg]
  ·linarith only[lo,hc,eu,hi,b0,so,hz,va,re,hG,reH,fy,alt,arg,argL]
  ·linarith only[lo,hc,hL,eu,hi,iv,b0,so,hz,va,re,residual,reH,fy,alt]
 ·intro K r w G e v i a H c L xT yT b z q range b0 bi so src hz hG ke ww hv3 l0 x0 hN
  rcases q with ⟨_,hc,hL,hX,⟨en,eu⟩,hi,⟨vn,iv⟩,hr,ha,hK,hs,hv1,_,hp⟩
  simp only[Weight.localPrice]
  have heq:H=T:=by clear * - range bound; unfold Range43 at range; split_ifs at range<;>omega
  have lo:128≤H:=by omega
  have va:v≤a:=by clear * - vn iv hi ha hv1; by_cases vv:v=1<;>omega
  have reV:e+2*v ≤ r:=by clear * - hr en eu hi vn iv hp hv3; by_cases vv:v=1<;>omega
  simp only[Near,auxSpecE45] at hN
  obtain ⟨M,hm,me,mx,large,rest,near⟩:=hN
  rcases hG with ge|⟨ge,gc⟩|⟨ge,gc⟩
  ·rcases near ge with ⟨mt,ny⟩|⟨mt,nl,nx,ny⟩|⟨mt,nl,nx,ny⟩|⟨nl,nx,ny⟩<;>rcases hm with mb|mb
   ·linarith only[lo,hc,eu,hi,hs,b0,so,hz,va,ww,reV,me,ge,mb,mt,ny]
   ·have nex:3*H+2*e≤2*r+4*i:=by
     obtain ⟨d,hd⟩:=hv3.1
     clear * - en eu hp hi vn iv ge mb mt hd
     by_cases iz:i=1<;>omega
    linarith only[lo,hc,eu,hi,iv,b0,so,hz,ke,reV,me,mb,mt,ny,nex]
   ·linarith only[lo,hc,eu,hi,hs,b0,so,hz,va,ww,reV,ge,mb,mt,nl,ny]
   ·have nex:2*H+2*e≤2*r+4*i:=by
     obtain ⟨d,hd⟩:=hv3.1
     clear * - en eu hp hi vn iv ge mb mt hd
     by_cases iz:i=1<;>omega
    linarith only[lo,hc,eu,hi,iv,b0,so,hz,ke,reV,mb,mt,nl,ny,nex]
   ·linarith only[lo,hc,hL,eu,hi,hs,b0,so,hz,va,ww,reV,me,mb,mt,ny]
   ·have nex:1*H+2*e≤2*r+4*i:=by
     obtain ⟨d,hd⟩:=hv3.1
     clear * - en eu hp hi vn iv ge mb mt hd
     by_cases iz:i=1<;>omega
    linarith only[lo,hc,eu,hi,iv,b0,so,hz,ke,reV,me,mb,mt,ny,nex]
   ·linarith only[lo,hc,hL,eu,hi,hs,bi,so,hz,va,ke,reV,me,ge,mb,ny]
   ·linarith only[hc,hi,hr,hs,bi,so,hz,ke,reV,ge,nl,ny]
  ·have ny:=rest (by omega)
   rcases hm with mb|mb<;>rcases le_or_gt M (4*G-H) with mG|mG
   ·linarith only[lo,hc,eu,hi,hs,b0,so,hz,va,ww,l0,reV,ge,gc,mb,ny]
   ·obtain ⟨mL,mG⟩:=large mG
    linarith only[lo,hc,eu,hi,hs,so,hz,va,ke,l0,reV,ge,gc,mb,ny,mG]
   ·linarith only[lo,eu,hi,hs,so,hz,ke,l0,reV,me,ge,gc,mb,ny,mG]
   ·obtain ⟨mL,mG⟩:=large mG
    linarith only[lo,hc,eu,hi,hs,so,hz,ke,reV,me,ge,gc,mb,ny,mL]
  ·have ny:=rest (by omega)
   rcases hm with mb|mb<;>rcases le_or_gt M (4*G-H) with mG|mG
   ·linarith only[lo,hc,hL,eu,hi,hs,b0,so,hz,va,ww,reV,ge,gc,mb,ny]
   ·obtain ⟨mL,mG⟩:=large mG
    linarith only[lo,eu,hi,hs,so,hz,va,ke,l0,reV,ge,gc,mb,ny,mL,mG]
   ·linarith only[lo,eu,hi,hs,b0,so,hz,ke,reV,me,ge,gc,mb,ny,mG]
   ·obtain ⟨mL,mG⟩:=large mG
    linarith only[hi,hr,hs,bi,so,hz,ke,reV,ge,gc,mb,ny,mL]
 ·intro K r w G e v i a H c L xT yT b z q range b0 bi so src sv hz hmc hw geq h2r h5 hmt hmt2 hmt3 ht ρ qn qh
  obtain ⟨_,k1,k2,_,k3,k4,vK,_,_,ie⟩:=numMain50 q b0 bi so src sv geq h2r h5 _ _ rfl rfl
  rcases q with ⟨_,hc,hL,hX,⟨en,eu⟩,hi,⟨vn,iv⟩,hr,ha,hK,hs,hv1,_,hp⟩
  simp only[Weight.localPrice]
  have heq:H=T:=by clear * - range bound; unfold Range43 at range; split_ifs at range<;>omega
  have lo:128≤H:=by omega
  have va:v≤a:=by clear * - vn iv hi ha hv1; by_cases vv:v=1<;>omega
  have re:e ≤ r:=by clear * - en eu hr hp; omega
  have wr:r+1≤w:=by omega
  rcases hmc with ge|⟨ge,gc⟩|⟨ge,gc⟩|⟨ge,gc,gc2⟩
  ·have mh:=ht ge
   simp only[Main,auxSpecE45] at mh
   rcases mh with ⟨arg,nl,nx,ny⟩|⟨arg,nx,ny⟩|⟨arg,nl,ny⟩|⟨arg,ny⟩|⟨arg,nl,nx,ny⟩|⟨arg,nx,ny⟩|⟨arg,nl,ny,_⟩|⟨arg,ny⟩
   ·linarith only[lo,hc,eu,hs,b0,so,hz,va,qn,qh,geq,k2,ge,arg,ny,nl]
   ·linarith only[lo,hc,hL,eu,ha,hs,b0,so,hz,va,qn,qh,geq,ge,arg,ny]
   ·linarith only[lo,hc,eu,ha,hs,b0,so,hz,va,qn,qh,geq,ge,arg,ny,nl]
   ·linarith only[lo,hc,hL,eu,hs,b0,so,hz,va,qn,qh,geq,k2,ge,arg,ny]
   ·linarith only[lo,hc,hL,eu,b0,so,hz,va,re,qn,qh,geq,k2,ge,arg,ny]
   ·linarith only[lo,hc,hL,eu,hi,ha,b0,hz,va,qn,qh,geq,k4,ge,arg,ny]
   ·linarith only[lo,hc,eu,iv,bi,hz,va,qh,geq,k1,k3,ge,arg,ny,nl]
   ·linarith only[lo,hc,hL,eu,b0,so,hz,va,qn,qh,geq,k1,k2,ge,arg,ny]
  ·have ny:=hmt (by omega)
   simp only[auxSpecE45] at ny
   rcases hmt2 ge with arg|⟨arg,nl⟩|arg
   ·linarith only[lo,hL,eu,hs,b0,so,hz,va,re,qn,qh,wr,geq,ny,ge,gc]
   ·linarith only[lo,hL,eu,b0,so,hz,va,re,qn,qh,geq,k1,k2,ny,gc,arg]
   ·linarith only[lo,hc,hL,b0,so,hz,va,re,qn,qh,wr,geq,k1,ny,gc,arg]
  ·have ny:=hmt (by omega)
   simp only[auxSpecE45] at ny
   rcases hmt3 ge with ⟨_,arg|arg⟩|⟨arg,nl,nx⟩|arg
   ·linarith only[lo,hL,eu,hs,b0,so,hz,va,re,qn,qh,geq,k2,ny,ge,gc]
   ·linarith only[lo,hL,eu,hs,b0,so,hz,va,re,qn,qh,geq,k2,ny,gc,arg]
   ·linarith only[lo,hL,eu,hs,b0,so,hz,va,re,qn,qh,geq,k2,ny,gc,arg]
   ·linarith only[lo,hL,eu,hs,b0,so,hz,va,re,qn,qh,geq,k2,ny,gc,arg]
  ·have ny:=hmt (by omega)
   simp only[auxSpecE45] at ny
   linarith only[lo,hL,eu,hs,b0,so,hz,va,re,qn,qh,wr,geq,ny,gc,gc2]
