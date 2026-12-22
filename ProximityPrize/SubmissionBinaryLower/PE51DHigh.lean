import ProximityPrize.SubmissionBinaryLower.PriceFacts50
import ProximityPrize.SubmissionBinaryLower.EDApplyFast47

set_option Elab.async false
namespace ProximityPrize.SubmissionBinaryLower.B6430Wall1R
open Point39
set_option maxHeartbeats 10000000
set_option maxRecDepth 6500
section
theorem Point39.pePriced264C:ValidD50 64 2 (dSpec47 2) ⟨199,261,167,99,451,39,0,5,0,0,510,485,-3,545,1⟩ 3:=by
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
  norm_num[ZeroED47,oneED47] at cost
  rcases cost with ⟨ct,l1,x1,y1⟩|⟨ct,y1⟩|⟨ct,y1⟩|⟨ct,x1,y1⟩|⟨ct,y1⟩|⟨ct,y1⟩
  ·linarith only[hc,hi,vn,hs,b0,re,qn,vrw,ct,x1,y1]
  ·linarith only[lo,hc,hX,vn,hr,b0,re,qh,ze,vrw,ct,y1]
  ·linarith only[lo,hc,hX,eu,vn,hs,b0,re,qn,qh,vrw,ct,y1]
  ·linarith only[lo,hc,eu,hs,b0,qh,ze,vre,vk,vw,ct,x1,y1]
  ·linarith only[lo,hc,hX,eu,hs,b0,so,qh,ze,vre,vk,ct,y1]
  ·linarith only[lo,hc,hX,eu,hK,hs,b0,so,qn,ze,vw,ct,y1]
 ·intro K r w G e v i a H c L xT yT b z q range b0 bi so src sv hz evenH hG hw hcase parity hfar hY
  obtain ⟨va,residual,rG,reH⟩:=numFar50 q b0 bi so evenH hG hw hcase
  rcases q with ⟨_,hc,hL,hX,⟨en,eu⟩,hi,⟨vn,iv⟩,hr,ha,hK,hs,hv1,_,hp⟩
  simp only[Weight.localPrice]
  norm_num[Range43] at range
  have lo:64≤H:=by omega
  have up:H≤64:=by omega
  have ie:i+v≤e:=by clear * - vn iv hi en src sv; by_cases vv:v=1<;>by_cases iz:i=1<;>omega
  rcases hY with ⟨dt,fy⟩|⟨dt,fy⟩
  ·have neg:K-r+w<0:=by omega
   rcases hcase with alt|alt<;>rcases hfar neg with cond|cond
   ·linarith only[hc,hX,en,hi,hr,b0,so,va,hG,dt,fy,alt,cond]
   ·linarith only[hc,hX,en,hi,hr,b0,so,ie,hG,fy,alt,cond]
   ·linarith only[hc,hX,en,hi,hr,hs,b0,so,va,hG,dt,fy,alt]
   ·linarith only[hc,hX,en,hi,hr,hs,b0,so,va,hG,dt,fy,alt]
  rcases hcase with alt|alt<;>rcases parity with arg|⟨arg,argL⟩|arg
  ·linarith only[hc,hX,en,hi,hr,b0,so,ie,hG,fy,alt,arg]
  ·linarith only[hc,hX,en,hi,hr,b0,so,ie,hG,fy,alt,arg]
  ·linarith only[hc,hX,en,hi,hr,b0,so,ie,hG,residual,fy,alt]
  ·linarith only[hc,hX,en,hi,hr,hs,b0,so,va,hG,fy,alt,arg]
  ·linarith only[hc,hX,en,hi,hs,b0,va,hG,residual,rG,fy,alt,arg]
  ·linarith only[hc,hX,en,hi,hr,b0,va,ie,hG,residual,rG,fy,alt]
 ·intro K r w G e v i a H c L xT yT b z q range b0 bi so src hz hG ke ww hv3 l0 x0 hN
  rcases q with ⟨_,hc,hL,hX,⟨en,eu⟩,hi,⟨vn,iv⟩,hr,ha,hK,hs,hv1,_,hp⟩
  simp only[Weight.localPrice]
  norm_num[Range43] at range
  have lo:64≤H:=by omega
  have up:H≤64:=by omega
  have va:v≤a:=by clear * - vn iv hi ha hv1; by_cases vv:v=1<;>omega
  have ie:i+v≤e:=by clear * - vn iv hi en src hv3; by_cases vv:v=1<;>by_cases iz:i=1<;>omega
  have reV:e+2*v ≤ r:=by clear * - hr en eu hi vn iv hp hv3; by_cases vv:v=1<;>omega
  simp only[Near,dSpec47] at hN
  obtain ⟨M,hm,me,mx,large,rest,near⟩:=hN
  rcases hG with ge|⟨ge,gc⟩|⟨ge,gc⟩
  ·rcases near ge with ⟨mt,ny⟩|⟨mt,nl,nx,ny⟩|⟨mt,nl,nx,ny⟩|⟨nl,nx,ny⟩<;>rcases hm with mb|mb
   ·linarith only[hc,en,hi,hs,b0,so,va,ww,reV,mx,ge,mb,mt,ny]
   ·linarith only[hc,en,hi,hs,b0,so,ww,reV,mx,ge,mb,mt,ny]
   ·linarith only[hc,en,hi,hs,b0,so,va,ww,reV,mx,ge,mb,mt,ny]
   ·linarith only[hc,en,hi,hs,b0,so,ww,reV,mx,ge,mb,mt,ny]
   ·linarith only[hc,hX,en,hi,hs,b0,so,va,ww,reV,ge,mb,mt,ny]
   ·linarith only[hc,hX,en,hi,hs,b0,so,ww,reV,mx,mb,mt,ny]
   ·linarith only[hc,hX,en,hi,hs,b0,so,va,ww,reV,mx,ge,mb,ny]
   ·linarith only[hc,en,hi,hs,b0,so,ww,reV,ge,nx,ny]
  ·have ny:=rest (by omega)
   rcases hm with mb|mb<;>rcases le_or_gt M (4*G-H) with mG|mG
   ·linarith only[hc,hX,en,hi,ha,hs,b0,so,va,ww,ge,gc,mb,ny]
   ·obtain ⟨mL,mG⟩:=large mG
    linarith only[hc,hX,en,hi,hs,b0,so,va,ww,ge,gc,mb,ny,mG]
   ·linarith only[hc,hX,en,hs,b0,so,ie,ww,reV,gc,mb,ny,mG]
   ·obtain ⟨mL,mG⟩:=large mG
    linarith only[hc,en,hi,hs,b0,so,ww,x0,reV,mx,ge,mb,ny]
  ·have ny:=rest (by omega)
   rcases hm with mb|mb<;>rcases le_or_gt M (4*G-H) with mG|mG
   ·linarith only[lo,hc,hX,en,hi,ha,hs,b0,so,va,ww,ge,mb,ny]
   ·obtain ⟨mL,mG⟩:=large mG
    linarith only[lo,hc,hX,en,hi,hr,b0,so,ww,reV,ge,ny,mG]
   ·linarith only[lo,hc,hX,en,hi,hs,b0,so,ww,reV,ge,mb,ny]
   ·obtain ⟨mL,mG⟩:=large mG
    linarith only[lo,hc,hX,en,hi,hs,b0,so,ww,reV,ge,mb,ny]
 ·intro K r w G e v i a H c L xT yT b z q range b0 bi so src sv hz hmc hw geq h2r h5 hmt hmt2 hmt3 ht h7 ρ qn qh
  obtain ⟨_,k1,k2,_,k3,k4,vK,_,_,ie⟩:=numMain50 q b0 bi so src sv geq h2r h5 _ _ rfl rfl
  rcases q with ⟨_,hc,hL,hX,⟨en,eu⟩,hi,⟨vn,iv⟩,hr,ha,hK,hs,hv1,_,hp⟩
  simp only[Weight.localPrice]
  norm_num[Range43] at range
  have lo:64≤H:=by omega
  have up:H≤64:=by omega
  have va:v≤a:=by clear * - vn iv hi ha hv1; by_cases vv:v=1<;>omega
  have wr:r+1≤w:=by omega
  rcases hmc with ge|⟨ge,gc⟩|⟨ge,gc⟩|⟨ge,gc,gc2⟩
  ·have mh:=ht ge
   simp only[Main,dSpec47] at mh
   rcases mh with ⟨arg,nl,nx,ny⟩|⟨arg,nx,ny⟩|⟨arg,nl,ny⟩|⟨arg,ny⟩|⟨arg,nl,nx,ny⟩|⟨arg,nx,ny⟩|⟨arg,nl,ny,_⟩|⟨arg,ny⟩
   ·linarith only[lo,hc,hs,b0,so,va,ie,qn,qh,geq,k1,ge,arg,ny,nx]
   ·linarith only[lo,hc,en,hs,b0,so,va,ie,qn,qh,geq,ge,arg,ny,nx]
   ·linarith only[hc,hX,en,vn,ha,hs,b0,so,ie,qn,geq,ge,arg,ny]
   ·linarith only[hc,hX,en,vn,ha,hs,b0,so,ie,qn,geq,ge,arg,ny]
   ·have choices:=numOpt50 ⟨en,eu⟩ hi ⟨vn,iv⟩ b0 bi ie vK
    have mc1:0≤2*r-a+i-2*v-103:=by
     clear * - choices up lo so wr geq k1 k2 hp ha ge arg
     rcases choices with a0|a0|a0|a0|a0<;>omega
    have mc4:0≤3*r-e-a+3*i-2*v-155:=by
     clear * - choices up lo so wr geq k1 k2 hp ha ge arg
     rcases choices with a0|a0|a0|a0|a0<;>omega
    linarith only[hc,en,vn,b0,so,up,ie,qn,geq,ge,arg,ny,nx,mc1,mc4]
   ·have choices:=numOpt50 ⟨en,eu⟩ hi ⟨vn,iv⟩ b0 bi ie vK
    have mc1:0≤2*r-a+i-3*v-90:=by
     clear * - choices up lo so wr geq k1 k2 hp ha ge arg
     rcases choices with a0|a0|a0|a0|a0<;>omega
    have mc5:0≤4*r+2*e-a+i-7*v-182:=by
     clear * - choices up lo so wr geq k1 k2 hp ha ge arg
     rcases choices with a0|a0|a0|a0|a0<;>omega
    linarith only[hc,hi,vn,b0,up,qn,geq,ge,arg,ny,nx,mc1,mc5]
   ·linarith only[lo,hc,hX,en,b0,so,va,qn,qh,geq,k1,k2,ge,arg,ny]
   ·rcases h7 ge arg with ⟨arg,ny⟩|arg
    ·have choices:=numOpt50 ⟨en,eu⟩ hi ⟨vn,iv⟩ b0 bi ie vK
     have mc1:0≤2*r-a+i-3*v-86:=by
      clear * - choices up lo so wr geq k1 k2 hp ha ge arg
      rcases choices with a0|a0|a0|a0|a0<;>omega
     have mc5:0≤4*r+2*e-a+i-7*v-174:=by
      clear * - choices up lo so wr geq k1 k2 hp ha ge arg
      rcases choices with a0|a0|a0|a0|a0<;>omega
     linarith only[hc,hX,en,vn,b0,up,ie,qh,geq,k3,ge,arg,ny,mc1,mc5]
    ·linarith only[lo,hc,hX,en,b0,so,va,ie,qh,geq,k1,k2,ge,arg,ny]
  ·have ny:=hmt (by omega)
   simp only[dSpec47] at ny
   rcases hmt2 ge with arg|⟨arg,nl⟩|arg
   ·linarith only[lo,hX,en,hs,b0,so,va,ie,qn,qh,k2,ny,ge,gc,arg]
   ·linarith only[lo,hX,en,hs,b0,so,va,ie,qn,qh,k2,ny,ge,gc,arg]
   ·linarith only[lo,hX,en,hs,b0,so,va,ie,qn,qh,geq,k2,ny,ge,gc]
  ·have ny:=hmt (by omega)
   simp only[dSpec47] at ny
   rcases hmt3 ge with ⟨_,arg|arg⟩|⟨arg,nl,nx⟩|arg
   ·linarith only[lo,hX,en,ha,hs,b0,so,va,qn,qh,k2,ny,ge,gc,arg]
   ·linarith only[lo,hX,en,ha,hs,b0,so,va,qn,qh,k2,ny,ge,gc,arg]
   ·linarith only[en,hi,ha,b0,so,va,qn,k3,ny,ge,gc,arg,nx]
   ·linarith only[lo,hX,en,b0,so,va,qn,qh,geq,k1,k2,ny,ge,gc,arg]
  ·have ny:=hmt (by omega)
   simp only[dSpec47] at ny
   linarith only[lo,hX,en,hs,b0,so,va,ie,qn,qh,geq,k2,ny,gc,gc2]
theorem Point39.pePriced264L:ValidD50 64 2 (dSpec47 2) ⟨3,44,4,24,46,4,3,4,0,0,0,306,-12,0,0⟩ 7:=by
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
  norm_num[ZeroED47,oneED47] at cost
  rcases cost with ⟨ct,l1,x1,y1⟩|⟨ct,y1⟩|⟨ct,y1⟩|⟨ct,x1,y1⟩|⟨ct,y1⟩|⟨ct,y1⟩
  ·linarith only[hc,hi,vn,hs,b0,re,qn,vrw,ct,l1,x1]
  ·linarith only[lo,hc,hL,hX,en,vn,iv,hr,b0,qh,vrw,ct]
  ·linarith only[lo,hc,hL,hX,en,vn,hr,hs,b0,qn,qh,vrw,ct]
  ·linarith only[lo,hc,hL,eu,hi,vn,hK,b0,qn,qh,vw,ct,x1]
  ·have zk:e+2*v≤K+i:=by
    clear * - en eu hp hi vn iv vk so hn src hv3 mod16 ct b0
    by_cases iz:i=1<;>by_cases vv:v=1<;>by_cases neg:w<0<;>omega
   have zw:e≤K+w+i:=by clear * - en eu hp hi vw mod16 ct src lo hr vn iv; omega
   linarith only[hc,hL,hX,hi,vn,hK,b0,qn,ct,zk,zw]
  ·linarith only[lo,hc,hL,hX,eu,vn,hs,b0,re,qn,qh,vw,ct]
 ·intro K r w G e v i a H c L xT yT b z q range b0 bi so src sv hz evenH hG hw hcase parity hfar hY
  obtain ⟨va,residual,rG,reH⟩:=numFar50 q b0 bi so evenH hG hw hcase
  rcases q with ⟨_,hc,hL,hX,⟨en,eu⟩,hi,⟨vn,iv⟩,hr,ha,hK,hs,hv1,_,hp⟩
  simp only[Weight.localPrice]
  norm_num[Range43] at range
  have lo:64≤H:=by omega
  have up:H≤64:=by omega
  have re:e ≤ r:=by clear * - en eu hr hp; omega
  rcases hY with ⟨dt,fy⟩|⟨dt,fy⟩
  ·have neg:K-r+w<0:=by omega
   rcases hcase with alt|alt<;>rcases hfar neg with cond|cond
   ·linarith only[lo,hc,hL,hX,eu,hi,hs,b0,re,reH,dt,alt]
   ·linarith only[lo,hc,hL,hX,eu,hi,hs,b0,re,reH,dt,alt]
   ·linarith only[lo,hc,hL,hX,eu,hi,ha,hs,b0,re,reH,dt,alt]
   ·linarith only[lo,hc,hL,hX,eu,hi,hs,b0,re,reH,dt,cond]
  rcases hcase with alt|alt<;>rcases parity with arg|⟨arg,argL⟩|arg
  ·linarith only[lo,hc,hL,hX,eu,hi,hs,b0,re,reH,alt,arg]
  ·linarith only[lo,hc,hX,eu,hi,hs,b0,re,reH,alt,arg,argL]
  ·linarith only[lo,hc,hL,hX,eu,hi,hs,b0,re,hw,reH,alt]
  ·linarith only[lo,hc,hL,hX,eu,hi,ha,hs,b0,re,reH,alt,arg]
  ·linarith only[lo,hc,hX,eu,hi,ha,hs,b0,re,reH,alt,arg,argL]
  ·linarith only[lo,hc,hL,hX,eu,hi,hs,b0,re,hw,rG,reH]
 ·intro K r w G e v i a H c L xT yT b z q range b0 bi so src hz hG ke ww hv3 l0 x0 hN
  rcases q with ⟨_,hc,hL,hX,⟨en,eu⟩,hi,⟨vn,iv⟩,hr,ha,hK,hs,hv1,_,hp⟩
  simp only[Weight.localPrice]
  norm_num[Range43] at range
  have lo:64≤H:=by omega
  have up:H≤64:=by omega
  have re:e ≤ r:=by clear * - en eu hr hp; omega
  have nk:e+2*v≤K+i:=by clear * - hr en eu hi vn iv hp hv3 so ke b0; by_cases vv:v=1<;>omega
  simp only[Near,dSpec47] at hN
  obtain ⟨M,hm,me,mx,large,rest,near⟩:=hN
  rcases hG with ge|⟨ge,gc⟩|⟨ge,gc⟩
  ·rcases near ge with ⟨mt,ny⟩|⟨mt,nl,nx,ny⟩|⟨mt,nl,nx,ny⟩|⟨nl,nx,ny⟩<;>rcases hm with mb|mb
   ·linarith only[lo,hc,eu,hi,ha,hs,b0,re,ke,l0,me,mx,ge,mb]
   ·have nex:3*H+2*e≤2*r+4*i:=by
     obtain ⟨d,hd⟩:=hv3.1
     clear * - en eu hp hi vn iv ge mb mt hd
     by_cases iz:i=1<;>omega
    linarith only[lo,hc,eu,hi,hs,b0,re,ke,me,mx,ge,mb,nex]
   ·linarith only[lo,hc,eu,hi,ha,hs,b0,re,ke,mx,ge,mb,nl,nx]
   ·have nex:2*H+2*e≤2*r+4*i:=by
     obtain ⟨d,hd⟩:=hv3.1
     clear * - en eu hp hi vn iv ge mb mt hd
     by_cases iz:i=1<;>omega
    linarith only[lo,hc,eu,hi,hs,b0,re,ke,mx,mb,mt,nl,nex]
   ·linarith only[lo,hc,eu,hi,ha,hs,b0,re,ke,x0,mx,mb,nl,nx]
   ·have nex:1*H+2*e≤2*r+4*i:=by
     obtain ⟨d,hd⟩:=hv3.1
     clear * - en eu hp hi vn iv ge mb mt hd
     by_cases iz:i=1<;>omega
    linarith only[lo,hc,eu,hi,hs,b0,re,ke,me,mx,ge,mb,nex]
   ·linarith only[lo,hc,eu,hi,ha,hs,b0,re,ke,x0,me,mx,mb,nl]
   ·linarith only[hc,hi,vn,b0,re,ke,ww,ge,nl,nx,nk]
  ·have ny:=rest (by omega)
   rcases hm with mb|mb<;>rcases le_or_gt M (4*G-H) with mG|mG
   ·linarith only[lo,eu,hi,ha,hs,b0,re,ke,l0,x0,me,ge,gc,mb]
   ·obtain ⟨mL,mG⟩:=large mG
    linarith only[lo,eu,hi,hs,b0,re,ke,x0,mx,ge,gc,mL,mG]
   ·linarith only[lo,hc,eu,hi,hs,b0,re,ke,x0,me,mx,mb,mG]
   ·obtain ⟨mL,mG⟩:=large mG
    linarith only[lo,hc,eu,hi,hs,b0,re,ke,me,mx,ge,gc,mb]
  ·have ny:=rest (by omega)
   rcases hm with mb|mb<;>rcases le_or_gt M (4*G-H) with mG|mG
   ·linarith only[lo,eu,hi,ha,hs,b0,re,ke,l0,x0,me,ge,gc,mb]
   ·obtain ⟨mL,mG⟩:=large mG
    linarith only[lo,eu,hi,hs,b0,re,ke,x0,mx,ge,gc,mL,mG]
   ·linarith only[lo,eu,hi,hs,b0,re,ke,x0,me,mx,gc,mb,mG]
   ·obtain ⟨mL,mG⟩:=large mG
    linarith only[lo,eu,hi,hs,b0,re,ke,x0,me,mx,ge,gc,mb]
 ·intro K r w G e v i a H c L xT yT b z q range b0 bi so src sv hz hmc hw geq h2r h5 hmt hmt2 hmt3 ht h7 ρ qn qh
  obtain ⟨_,k1,k2,_,k3,k4,vK,_,_,ie⟩:=numMain50 q b0 bi so src sv geq h2r h5 _ _ rfl rfl
  rcases q with ⟨_,hc,hL,hX,⟨en,eu⟩,hi,⟨vn,iv⟩,hr,ha,hK,hs,hv1,_,hp⟩
  simp only[Weight.localPrice]
  norm_num[Range43] at range
  have lo:64≤H:=by omega
  have up:H≤64:=by omega
  have wr:r+1≤w:=by omega
  rcases hmc with ge|⟨ge,gc⟩|⟨ge,gc⟩|⟨ge,gc,gc2⟩
  ·have mh:=ht ge
   simp only[Main,dSpec47] at mh
   rcases mh with ⟨arg,nl,nx,ny⟩|⟨arg,nx,ny⟩|⟨arg,nl,ny⟩|⟨arg,ny⟩|⟨arg,nl,nx,ny⟩|⟨arg,nx,ny⟩|⟨arg,nl,ny,_⟩|⟨arg,ny⟩
   ·linarith only[lo,hc,eu,ha,hs,b0,qn,qh,wr,geq,ge,arg,nl,nx]
   ·linarith only[lo,hc,hL,eu,vn,ha,hs,b0,so,qn,qh,geq,ge,arg,nx]
   ·linarith only[lo,hc,hX,eu,vn,ha,hs,b0,so,qn,qh,geq,ge,arg,nl]
   ·linarith only[lo,hc,hL,hX,eu,hi,vn,ha,b0,qn,qh,geq,k4,ge,arg]
   ·linarith only[lo,hc,eu,vn,hs,b0,so,qn,qh,geq,k4,ge,arg,nl,nx]
   ·linarith only[lo,hc,hL,eu,hi,vn,ha,b0,qn,geq,k4,ge,arg,nx]
   ·have choices:=numOpt50 ⟨en,eu⟩ hi ⟨vn,iv⟩ b0 bi ie vK
    have mc1:0≤2*r-a+i-3*v-86:=by
     clear * - choices up lo so wr geq k1 k2 hp ha ge arg
     rcases choices with a0|a0|a0|a0|a0<;>omega
    have mc4:0≤3*r+e-a+i-5*v-130:=by
     clear * - choices up lo so wr geq k1 k2 hp ha ge arg
     rcases choices with a0|a0|a0|a0|a0<;>omega
    linarith only[hc,hX,eu,vn,iv,b0,up,qh,geq,k3,ge,arg,nl,mc1,mc4]
   ·rcases h7 ge arg with ⟨arg,ny⟩|arg
    ·linarith only[lo,hc,hL,hX,eu,ha,hs,b0,qn,qh,geq,k2,ge,arg]
    ·linarith only[lo,hc,hL,hX,eu,ha,hs,b0,qn,qh,geq,k2,ge,arg]
  ·have ny:=hmt (by omega)
   simp only[dSpec47] at ny
   rcases hmt2 ge with arg|⟨arg,nl⟩|arg
   ·linarith only[lo,hL,hX,eu,vn,ha,b0,so,qn,qh,geq,k2,ge,gc,arg]
   ·linarith only[lo,hX,eu,vn,ha,b0,so,qn,qh,geq,k2,k4,ge,gc,nl]
   ·linarith only[lo,hL,hX,eu,ha,hs,b0,qn,qh,geq,k2,ge,gc,arg]
  ·have ny:=hmt (by omega)
   simp only[dSpec47] at ny
   rcases hmt3 ge with ⟨_,arg|arg⟩|⟨arg,nl,nx⟩|arg
   ·linarith only[lo,hL,hX,eu,vn,ha,b0,so,qn,qh,geq,k2,ge,gc,arg]
   ·linarith only[lo,hL,hX,eu,vn,b0,so,qn,qh,geq,k2,k4,ge,gc,arg]
   ·linarith only[lo,eu,vn,ha,hs,b0,so,qn,qh,geq,k2,gc,arg,nl,nx]
   ·linarith only[lo,hL,hX,eu,ha,hs,b0,qn,qh,geq,k2,ge,gc,arg]
  ·have ny:=hmt (by omega)
   simp only[dSpec47] at ny
   linarith only[lo,hL,hX,eu,vn,ha,hs,b0,so,qn,qh,geq,k2,gc,gc2]
end
section
theorem Point39.pePriced0128G (T:ℤ) (bound:128≤T):ValidD50 T 0 (dSpec47 0) ⟨0,314,51,147,0,34,6,13,0,0,0,155,17,0,1⟩ 44:=by
 constructor
 ·intro K r w e v i a H c L xT yT b z q range b0 bi so src hz hsp mod16 hw gap hn hv3 cost ρ qn qh
  obtain ⟨vre,vrw,vk,_⟩:=numZero50 q hw gap hn hv3
  rcases q with ⟨_,hc,hL,hX,⟨en,eu⟩,hi,⟨vn,iv⟩,hr,ha,hK,hs,hv1,_,hp⟩
  simp only[Weight.localPrice]
  have heq:H=T:=by clear * - range bound; unfold Range43 at range; split_ifs at range<;>omega
  have lo:128≤H:=by omega
  have vw:v-i≤K+w:=by clear * - hi vn iv hv3 hn vk; by_cases vv:v=1<;>by_cases neg:w<0<;>omega
  norm_num[ZeroED47,oneED47] at cost
  rcases cost with ⟨ct,l1,x1,y1⟩|⟨ct,y1⟩|⟨ct,y1⟩|⟨ct,x1,y1⟩|⟨ct,y1⟩|⟨ct,y1⟩
  ·linarith only[hc,hi,hr,hs,bi,qn,ct,l1,x1,y1]
  ·linarith only[lo,hc,hL,hX,en,vn,iv,hr,bi,qn,qh,vrw,ct,y1]
  ·linarith only[lo,hc,hL,hX,en,vn,iv,hr,bi,qn,qh,vrw,ct,y1]
  ·linarith only[lo,hc,hL,vn,iv,hr,hK,bi,qn,vw,ct,x1,y1]
  ·linarith only[hc,hL,hX,vn,hr,hK,hs,bi,qn,vw,ct,y1]
  ·linarith only[lo,hc,hL,hX,vn,iv,hr,hK,bi,qn,vw,ct,y1]
 ·intro K r w G e v i a H c L xT yT b z q range b0 bi so src sv hz evenH hG hw hcase parity hfar hY
  obtain ⟨va,residual,rG,reH⟩:=numFar50 q b0 bi so evenH hG hw hcase
  rcases q with ⟨_,hc,hL,hX,⟨en,eu⟩,hi,⟨vn,iv⟩,hr,ha,hK,hs,hv1,_,hp⟩
  simp only[Weight.localPrice]
  have heq:H=T:=by clear * - range bound; unfold Range43 at range; split_ifs at range<;>omega
  have lo:128≤H:=by omega
  rcases hY with ⟨dt,fy⟩|⟨dt,fy⟩
  ·have neg:K-r+w<0:=by omega
   rcases hcase with alt|alt<;>rcases hfar neg with cond|cond
   ·linarith only[hc,hL,hX,en,hr,ha,hs,bi,hG,reH,fy,alt,cond]
   ·linarith only[hc,hL,hX,en,hr,hs,bi,hG,reH,dt,fy,cond]
   ·linarith only[hc,hL,hX,en,hr,ha,hs,bi,hG,reH,dt,fy,alt]
   ·linarith only[hc,hL,hX,en,hr,hs,bi,hG,reH,dt,fy,cond]
  rcases hcase with alt|alt<;>rcases parity with arg|⟨arg,argL⟩|arg
  ·linarith only[hc,hL,hX,en,hr,hs,bi,hG,reH,fy,alt,arg]
  ·linarith only[hc,hX,en,hr,hs,bi,hG,reH,fy,alt,arg,argL]
  ·linarith only[hc,hL,hX,hi,hr,bi,hG,hw,fy,alt]
  ·linarith only[hc,hL,hX,en,ha,hs,bi,hG,reH,fy,alt,arg]
  ·linarith only[hc,hX,en,hi,hs,bi,hw,rG,reH,fy,arg,argL]
  ·linarith only[hc,hL,hX,hi,bi,hG,hw,rG,fy]
 ·intro K r w G e v i a H c L xT yT b z q range b0 bi so src hz hG ke ww hv3 l0 x0 hN
  rcases q with ⟨_,hc,hL,hX,⟨en,eu⟩,hi,⟨vn,iv⟩,hr,ha,hK,hs,hv1,_,hp⟩
  simp only[Weight.localPrice]
  have heq:H=T:=by clear * - range bound; unfold Range43 at range; split_ifs at range<;>omega
  have lo:128≤H:=by omega
  have re:e ≤ r:=by clear * - en eu hr hp; omega
  have ie:i+v≤e:=by clear * - vn iv hi en src hv3; by_cases vv:v=1<;>by_cases iz:i=1<;>omega
  simp only[Near,dSpec47] at hN
  obtain ⟨M,hm,me,mx,large,rest,near⟩:=hN
  rcases hG with ge|⟨ge,gc⟩|⟨ge,gc⟩
  ·rcases near ge with ⟨mt,ny⟩|⟨mt,nl,nx,ny⟩|⟨mt,nl,nx,ny⟩|⟨nl,nx,ny⟩<;>rcases hm with mb|mb
   ·linarith only[hc,vn,hr,ha,hs,bi,re,ie,ke,me,mx,ge,mb,mt,ny]
   ·linarith only[hc,vn,hr,hs,bi,re,ie,ke,me,mx,ge,mb,mt,ny]
   ·linarith only[hc,hi,hr,ha,hs,bi,ke,me,mx,ge,mb,mt,ny]
   ·linarith only[hc,vn,hr,hs,bi,re,ie,ke,mx,ge,mb,mt,nl,ny]
   ·linarith only[hc,hL,hX,hi,hr,ha,hs,bi,ke,mx,mb,mt,ny]
   ·linarith only[hc,hi,hr,hs,bi,ke,me,mx,ge,mb,mt,ny]
   ·linarith only[hc,hX,hi,hr,ha,hs,bi,ke,me,mx,ge,mb,ny]
   ·linarith only[hc,hi,hr,hs,bi,ke,ge,nl,nx,ny]
  ·have ny:=rest (by omega)
   rcases hm with mb|mb<;>rcases le_or_gt M (4*G-H) with mG|mG
   ·linarith only[hc,hL,hX,vn,hr,ha,hs,bi,re,ie,ke,ge,gc,mb,ny]
   ·obtain ⟨mL,mG⟩:=large mG
    linarith only[hc,hi,hr,ha,hs,bi,ke,l0,x0,ge,mb,ny,mG]
   ·linarith only[hc,hr,hs,bi,ke,x0,me,ge,gc,mb,ny,mG]
   ·obtain ⟨mL,mG⟩:=large mG
    linarith only[hc,hr,hs,bi,ke,x0,me,mx,ge,gc,mb,ny]
  ·have ny:=rest (by omega)
   rcases hm with mb|mb<;>rcases le_or_gt M (4*G-H) with mG|mG
   ·linarith only[lo,hc,hL,hX,vn,iv,hr,ha,hs,bi,ke,ge,mb,ny]
   ·obtain ⟨mL,mG⟩:=large mG
    linarith only[hc,hL,hi,hr,ha,hs,bi,ke,x0,ge,mb,ny,mG]
   ·linarith only[hr,hs,bi,ke,x0,me,mx,ge,gc,mb,ny,mG]
   ·obtain ⟨mL,mG⟩:=large mG
    linarith only[hi,hr,hs,bi,ke,x0,me,mx,ge,gc,mb,ny]
 ·intro K r w G e v i a H c L xT yT b z q range b0 bi so src sv hz hmc hw geq h2r h5 hmt hmt2 hmt3 ht h7 ρ qn qh
  obtain ⟨_,k1,k2,_,k3,k4,vK,_,_,ie⟩:=numMain50 q b0 bi so src sv geq h2r h5 _ _ rfl rfl
  rcases q with ⟨_,hc,hL,hX,⟨en,eu⟩,hi,⟨vn,iv⟩,hr,ha,hK,hs,hv1,_,hp⟩
  simp only[Weight.localPrice]
  have heq:H=T:=by clear * - range bound; unfold Range43 at range; split_ifs at range<;>omega
  have lo:128≤H:=by omega
  have re:e ≤ r:=by clear * - en eu hr hp; omega
  have wr:r+1≤w:=by omega
  rcases hmc with ge|⟨ge,gc⟩|⟨ge,gc⟩|⟨ge,gc,gc2⟩
  ·have mh:=ht ge
   simp only[Main,dSpec47] at mh
   rcases mh with ⟨arg,nl,nx,ny⟩|⟨arg,nx,ny⟩|⟨arg,nl,ny⟩|⟨arg,ny⟩|⟨arg,nl,nx,ny⟩|⟨arg,nx,ny⟩|⟨arg,nl,ny,_⟩|⟨arg,ny⟩
   ·linarith only[hc,vn,hr,ha,hs,bi,re,ie,qn,geq,ge,arg,ny,nl,nx]
   ·linarith only[lo,hc,hL,vn,iv,ha,hs,bi,re,ie,qn,geq,ge,arg,ny,nx]
   ·linarith only[lo,hc,hX,vn,iv,ha,hs,b0,so,qn,geq,ge,arg,ny,nl]
   ·linarith only[lo,hc,hL,hX,vn,iv,ha,hs,b0,so,qn,geq,ge,arg,ny]
   ·linarith only[lo,hc,vn,iv,ha,hs,b0,so,qn,geq,ge,arg,ny,nl,nx]
   ·linarith only[lo,hc,hL,vn,iv,ha,b0,so,qn,geq,ge,arg,ny,nx]
   ·linarith only[lo,hc,hX,vn,iv,ha,bi,ie,qn,qh,geq,k3,ge,arg,ny,nl]
   ·rcases h7 ge arg with ⟨arg,ny⟩|arg
    ·linarith only[lo,hc,hL,hX,vn,iv,ha,bi,ie,qn,qh,geq,k3,ge,arg,ny]
    ·linarith only[lo,hc,hL,hX,vn,iv,ha,bi,ie,qn,qh,geq,k3,ge,arg,ny]
  ·have ny:=hmt (by omega)
   simp only[dSpec47] at ny
   rcases hmt2 ge with arg|⟨arg,nl⟩|arg
   ·linarith only[lo,hL,hX,vn,iv,ha,hs,bi,ie,qn,k3,k4,ny,ge,gc,arg]
   ·linarith only[hX,en,vn,ha,hs,bi,so,ie,qn,k3,ny,ge,gc,arg,nl]
   ·linarith only[lo,hL,hX,vn,iv,ha,bi,ie,qn,qh,geq,k3,ny,ge,gc,arg]
  ·have ny:=hmt (by omega)
   simp only[dSpec47] at ny
   rcases hmt3 ge with ⟨_,arg|arg⟩|⟨arg,nl,nx⟩|arg
   ·linarith only[hL,hX,en,vn,ha,hs,bi,so,ie,qn,k3,ny,ge,gc,arg]
   ·linarith only[hL,hX,en,vn,ha,b0,so,ie,qn,geq,k3,ny,ge,gc,arg]
   ·linarith only[en,vn,ha,hs,bi,ie,qn,geq,k3,ny,ge,gc,arg,nl,nx]
   ·linarith only[lo,hL,hX,vn,iv,ha,bi,ie,qn,qh,geq,k3,ny,ge,gc,arg]
  ·have ny:=hmt (by omega)
   simp only[dSpec47] at ny
   linarith only[hL,hX,en,vn,hr,ha,bi,ie,qn,geq,k3,ny,gc,gc2]
end
section
theorem Point39.pePriced3128:ValidD50 128 3 (dSpec47 3) ⟨8,227,62,84,14,29,0,0,0,0,278,261,-1,0,1⟩ 30:=by
 constructor
 ·intro K r w e v i a H c L xT yT b z q range b0 bi so src hz hsp mod16 hw gap hn hv3 cost ρ qn qh
  obtain ⟨vre,vrw,vk,_⟩:=numZero50 q hw gap hn hv3
  rcases q with ⟨_,hc,hL,hX,⟨en,eu⟩,hi,⟨vn,iv⟩,hr,ha,hK,hs,hv1,_,hp⟩
  simp only[Weight.localPrice]
  norm_num[Range43] at range
  have lo:128≤H:=by omega
  have up:H≤128:=by omega
  have ze:e+i+v≤1:=by clear * - en eu hi vn iv hv3 src; by_cases vv:v=1<;>by_cases iz:i=1<;>omega
  have vw:v-i≤K+w:=by clear * - hi vn iv hv3 hn vk; by_cases vv:v=1<;>by_cases neg:w<0<;>omega
  norm_num[ZeroED47,oneED47] at cost
  rcases cost with ⟨ct,l1,x1,y1⟩|⟨ct,y1⟩|⟨ct,y1⟩|⟨ct,x1,y1⟩|⟨ct,y1⟩|⟨ct,y1⟩
  ·linarith only[hc,hi,hs,b0,so,qn,vrw,vw,ct,y1]
  ·linarith only[lo,hc,en,vn,iv,hr,b0,qn,qh,vrw,ct,y1]
  ·linarith only[lo,hc,en,vn,iv,hr,b0,qn,qh,vrw,ct,y1]
  ·linarith only[lo,hc,hr,hs,b0,qn,qh,vre,vk,vw,ct,y1]
  ·linarith only[lo,hc,en,hr,hs,b0,qn,qh,vre,vrw,ct,y1]
  ·linarith only[lo,hc,eu,hs,b0,so,qn,qh,ze,vw,ct,y1]
 ·intro K r w G e v i a H c L xT yT b z q range b0 bi so src sv hz evenH hG hw hcase parity hfar hY
  obtain ⟨va,residual,rG,reH⟩:=numFar50 q b0 bi so evenH hG hw hcase
  rcases q with ⟨_,hc,hL,hX,⟨en,eu⟩,hi,⟨vn,iv⟩,hr,ha,hK,hs,hv1,_,hp⟩
  simp only[Weight.localPrice]
  norm_num[Range43] at range
  have lo:128≤H:=by omega
  have up:H≤128:=by omega
  have re:e ≤ r:=by clear * - en eu hr hp; omega
  have ie:i+v≤e:=by clear * - vn iv hi en src sv; by_cases vv:v=1<;>by_cases iz:i=1<;>omega
  rcases hY with ⟨dt,fy⟩|⟨dt,fy⟩
  ·have neg:K-r+w<0:=by omega
   rcases hcase with alt|alt<;>rcases hfar neg with cond|cond
   ·linarith only[hc,hi,hr,b0,so,va,re,ie,hG,dt,fy,cond]
   ·linarith only[lo,hc,hi,iv,b0,so,re,ie,reH,fy,alt,cond]
   ·linarith only[hc,hi,hr,b0,so,va,re,hG,reH,dt,fy,alt]
   ·linarith only[hc,hi,hr,b0,so,va,re,hG,reH,dt,fy,alt]
  rcases hcase with alt|alt<;>rcases parity with arg|⟨arg,argL⟩|arg
  ·linarith only[lo,hc,hi,iv,b0,so,re,ie,reH,fy,alt,arg]
  ·linarith only[lo,hc,hi,iv,b0,so,re,ie,reH,fy,alt,arg]
  ·linarith only[lo,hc,hi,iv,b0,re,ie,hw,residual,reH,fy,alt]
  ·linarith only[hc,hi,hr,hs,b0,so,va,hG,residual,fy,alt,arg]
  ·linarith only[hc,en,hi,hs,b0,so,va,hG,residual,fy,alt,arg]
  ·linarith only[lo,hc,hi,iv,b0,va,ie,hw,residual,reH,fy,alt,arg]
 ·intro K r w G e v i a H c L xT yT b z q range b0 bi so src hz hG ke ww hv3 l0 x0 hN
  rcases q with ⟨_,hc,hL,hX,⟨en,eu⟩,hi,⟨vn,iv⟩,hr,ha,hK,hs,hv1,_,hp⟩
  simp only[Weight.localPrice]
  norm_num[Range43] at range
  have lo:128≤H:=by omega
  have up:H≤128:=by omega
  have va:v≤a:=by clear * - vn iv hi ha hv1; by_cases vv:v=1<;>omega
  have re:e ≤ r:=by clear * - en eu hr hp; omega
  have reV:e+2*v ≤ r:=by clear * - hr en eu hi vn iv hp hv3; by_cases vv:v=1<;>omega
  simp only[Near,dSpec47] at hN
  obtain ⟨M,hm,me,mx,large,rest,near⟩:=hN
  rcases hG with ge|⟨ge,gc⟩|⟨ge,gc⟩
  ·rcases near ge with ⟨mt,ny⟩|⟨mt,nl,nx,ny⟩|⟨mt,nl,nx,ny⟩|⟨nl,nx,ny⟩<;>rcases hm with mb|mb
   ·linarith only[hc,hi,hr,hs,b0,va,re,ww,reV,ge,mb,mt,ny]
   ·linarith only[hc,en,hi,hs,b0,so,ww,reV,ge,mb,mt,ny]
   ·linarith only[hc,en,hi,hr,b0,so,va,ww,reV,ge,mb,mt,ny]
   ·linarith only[hc,en,hi,hr,hs,b0,ww,reV,ge,mb,mt,ny]
   ·linarith only[hc,en,hi,hr,hs,b0,ww,reV,ge,ny]
   ·linarith only[hc,en,hi,hr,hs,b0,ww,reV,ge,ny]
   ·linarith only[hc,en,hi,hr,b0,so,ww,reV,ge,ny]
   ·linarith only[hc,en,hi,hr,b0,so,ww,reV,ge,ny]
  ·have ny:=rest (by omega)
   rcases hm with mb|mb<;>rcases le_or_gt M (4*G-H) with mG|mG
   ·linarith only[lo,hc,eu,hi,ha,hs,b0,so,va,ww,ge,gc,mb,ny]
   ·obtain ⟨mL,mG⟩:=large mG
    linarith only[hc,hi,hr,hs,b0,va,ww,reV,ge,gc,mb,ny,mG]
   ·linarith only[hc,en,hi,b0,so,ww,reV,ge,gc,mb,ny,mG]
   ·obtain ⟨mL,mG⟩:=large mG
    linarith only[hc,en,hi,hr,hs,b0,ww,reV,ge,gc,mb,ny]
  ·have ny:=rest (by omega)
   rcases hm with mb|mb<;>rcases le_or_gt M (4*G-H) with mG|mG
   ·linarith only[lo,hc,eu,hi,ha,hs,b0,so,va,ww,ge,mb,ny]
   ·obtain ⟨mL,mG⟩:=large mG
    linarith only[lo,hc,en,hi,hr,hs,b0,ww,reV,ge,ny,mG]
   ·linarith only[lo,hc,en,hi,hr,hs,b0,ww,reV,ge,mb,ny]
   ·obtain ⟨mL,mG⟩:=large mG
    linarith only[lo,hc,en,hi,hr,hs,b0,ww,reV,ge,mb,ny]
 ·intro K r w G e v i a H c L xT yT b z q range b0 bi so src sv hz hmc hw geq h2r h5 hmt hmt2 hmt3 ht h7 ρ qn qh
  obtain ⟨_,k1,k2,_,k3,k4,vK,_,_,ie⟩:=numMain50 q b0 bi so src sv geq h2r h5 _ _ rfl rfl
  rcases q with ⟨_,hc,hL,hX,⟨en,eu⟩,hi,⟨vn,iv⟩,hr,ha,hK,hs,hv1,_,hp⟩
  simp only[Weight.localPrice]
  norm_num[Range43] at range
  have lo:128≤H:=by omega
  have up:H≤128:=by omega
  have va:v≤a:=by clear * - vn iv hi ha hv1; by_cases vv:v=1<;>omega
  have wr:r+1≤w:=by omega
  rcases hmc with ge|⟨ge,gc⟩|⟨ge,gc⟩|⟨ge,gc,gc2⟩
  ·have mh:=ht ge
   simp only[Main,dSpec47] at mh
   rcases mh with ⟨arg,nl,nx,ny⟩|⟨arg,nx,ny⟩|⟨arg,nl,ny⟩|⟨arg,ny⟩|⟨arg,nl,nx,ny⟩|⟨arg,nx,ny⟩|⟨arg,nl,ny,_⟩|⟨arg,ny⟩
   ·linarith only[lo,hc,hs,b0,so,va,qn,qh,geq,k1,k2,ge,arg,ny]
   ·linarith only[lo,hc,eu,hs,b0,so,va,qn,qh,geq,k2,ge,arg,ny]
   ·linarith only[lo,hc,eu,ha,hs,b0,so,va,qn,qh,geq,ge,arg,ny]
   ·linarith only[lo,hc,eu,ha,b0,so,va,qn,qh,geq,k2,ge,arg,ny]
   ·linarith only[hc,hi,ha,b0,so,va,qn,geq,k4,ge,arg,ny]
   ·have choices:=numOpt50 ⟨en,eu⟩ hi ⟨vn,iv⟩ b0 bi ie vK
    have mc5:0≤4*r-2*e-a+6*i-5*b-v-360:=by
     clear * - choices up lo so wr geq k1 k2 hp ha ge arg
     rcases choices with a0|a0|a0|a0|a0<;>omega
    linarith only[hc,ha,b0,so,va,up,ie,qn,geq,ge,arg,ny,mc5]
   ·linarith only[lo,hc,vn,iv,ha,b0,ie,qn,qh,geq,k3,ge,arg,ny]
   ·rcases h7 ge arg with ⟨arg,ny⟩|arg
    ·linarith only[lo,hc,vn,iv,ha,b0,ie,qn,qh,geq,k3,ge,arg,ny]
    ·linarith only[lo,hc,vn,iv,ha,b0,ie,qn,qh,geq,k3,ge,arg,ny]
  ·have ny:=hmt (by omega)
   simp only[dSpec47] at ny
   rcases hmt2 ge with arg|⟨arg,nl⟩|arg
   ·linarith only[lo,hc,hs,b0,so,va,qn,qh,k1,k2,ny,ge,gc,arg]
   ·linarith only[lo,hc,hs,b0,so,va,qn,qh,k1,k2,ny,ge,gc,arg]
   ·linarith only[lo,hs,b0,so,va,ie,qn,qh,geq,k1,k2,ny,ge,gc]
  ·have ny:=hmt (by omega)
   simp only[dSpec47] at ny
   rcases hmt3 ge with ⟨_,arg|arg⟩|⟨arg,nl,nx⟩|arg
   ·linarith only[lo,hs,b0,so,va,ie,qn,qh,k1,k2,ny,ge,gc,arg]
   ·linarith only[lo,hs,b0,so,va,ie,qn,qh,k1,k2,ny,ge,gc,arg]
   ·linarith only[en,hi,b0,so,va,qn,k1,k3,ny,ge,gc,arg]
   ·linarith only[lo,b0,so,va,ie,qn,qh,geq,k1,k2,ny,ge,gc,arg]
  ·have ny:=hmt (by omega)
   simp only[dSpec47] at ny
   linarith only[lo,hc,hs,b0,va,ie,qn,qh,geq,k1,k2,ny,gc,gc2]
theorem Point39.pePriced3256 (T:ℤ) (bound:256≤T):ValidD50 T 3 (dSpec47 3) ⟨0,232,58,87,9,29,0,1,0,0,1,183,116,0,1⟩ 28:=by
 constructor
 ·intro K r w e v i a H c L xT yT b z q range b0 bi so src hz hsp mod16 hw gap hn hv3 cost ρ qn qh
  obtain ⟨vre,vrw,vk,_⟩:=numZero50 q hw gap hn hv3
  rcases q with ⟨_,hc,hL,hX,⟨en,eu⟩,hi,⟨vn,iv⟩,hr,ha,hK,hs,hv1,_,hp⟩
  simp only[Weight.localPrice]
  have heq:H=T:=by clear * - range bound; unfold Range43 at range; split_ifs at range<;>omega
  have lo:256≤H:=by omega
  have re:e ≤ r:=by clear * - en eu hr hp; omega
  have ze:e+i+v≤1:=by clear * - en eu hi vn iv hv3 src; by_cases vv:v=1<;>by_cases iz:i=1<;>omega
  have vw:v-i≤K+w:=by clear * - hi vn iv hv3 hn vk; by_cases vv:v=1<;>by_cases neg:w<0<;>omega
  norm_num[ZeroED47,oneED47] at cost
  rcases cost with ⟨ct,l1,x1,y1⟩|⟨ct,y1⟩|⟨ct,y1⟩|⟨ct,x1,y1⟩|⟨ct,y1⟩|⟨ct,y1⟩
  ·linarith only[hc,hi,hr,hs,bi,re,qn,vw,ct,x1,y1]
  ·linarith only[lo,hc,hX,en,vn,iv,hr,bi,qn,qh,vrw,ct,y1]
  ·linarith only[lo,hc,hX,en,vn,iv,hr,bi,qn,qh,vrw,ct,y1]
  ·linarith only[lo,hc,vn,iv,hr,hK,bi,qn,ze,vw,ct,x1,y1]
  ·linarith only[lo,hc,hX,en,vn,hr,hs,bi,qn,qh,vrw,ct,y1]
  ·linarith only[lo,hc,hX,vn,iv,hK,bi,re,qn,ze,vw,ct,y1]
 ·intro K r w G e v i a H c L xT yT b z q range b0 bi so src sv hz evenH hG hw hcase parity hfar hY
  obtain ⟨va,residual,rG,reH⟩:=numFar50 q b0 bi so evenH hG hw hcase
  rcases q with ⟨_,hc,hL,hX,⟨en,eu⟩,hi,⟨vn,iv⟩,hr,ha,hK,hs,hv1,_,hp⟩
  simp only[Weight.localPrice]
  have heq:H=T:=by clear * - range bound; unfold Range43 at range; split_ifs at range<;>omega
  have lo:256≤H:=by omega
  have ie:i+v≤e:=by clear * - vn iv hi en src sv; by_cases vv:v=1<;>by_cases iz:i=1<;>omega
  rcases hY with ⟨dt,fy⟩|⟨dt,fy⟩
  ·have neg:K-r+w<0:=by omega
   rcases hcase with alt|alt<;>rcases hfar neg with cond|cond
   ·linarith only[hc,hX,en,vn,hr,ha,hs,bi,ie,rG,reH,fy,cond]
   ·linarith only[hc,hX,en,hr,hs,bi,so,rG,reH,fy,alt,cond]
   ·linarith only[hc,hX,en,vn,hr,ha,hs,bi,ie,rG,reH,fy,cond]
   ·linarith only[hc,hX,en,hr,hs,bi,so,rG,reH,dt,fy,cond]
  rcases hcase with alt|alt<;>rcases parity with arg|⟨arg,argL⟩|arg
  ·linarith only[hc,hX,en,hr,hs,bi,ie,rG,reH,fy,alt,arg]
  ·linarith only[hc,hX,en,hr,hs,bi,ie,rG,reH,fy,alt,arg]
  ·linarith only[hc,hX,en,hr,bi,ie,hG,hw,reH,fy,alt]
  ·linarith only[hc,hX,en,hr,ha,hs,bi,va,rG,reH,fy,alt,arg]
  ·linarith only[hc,hX,en,hi,hs,bi,hw,residual,rG,reH,fy,arg]
  ·linarith only[hc,hX,hi,hr,bi,va,hG,hw,rG,reH,fy,alt]
 ·intro K r w G e v i a H c L xT yT b z q range b0 bi so src hz hG ke ww hv3 l0 x0 hN
  rcases q with ⟨_,hc,hL,hX,⟨en,eu⟩,hi,⟨vn,iv⟩,hr,ha,hK,hs,hv1,_,hp⟩
  simp only[Weight.localPrice]
  have heq:H=T:=by clear * - range bound; unfold Range43 at range; split_ifs at range<;>omega
  have lo:256≤H:=by omega
  have re:e ≤ r:=by clear * - en eu hr hp; omega
  have ie:i+v≤e:=by clear * - vn iv hi en src hv3; by_cases vv:v=1<;>by_cases iz:i=1<;>omega
  simp only[Near,dSpec47] at hN
  obtain ⟨M,hm,me,mx,large,rest,near⟩:=hN
  rcases hG with ge|⟨ge,gc⟩|⟨ge,gc⟩
  ·rcases near ge with ⟨mt,ny⟩|⟨mt,nl,nx,ny⟩|⟨mt,nl,nx,ny⟩|⟨nl,nx,ny⟩<;>rcases hm with mb|mb
   ·linarith only[lo,hc,vn,iv,ha,hs,bi,re,ie,ke,mx,ge,mb,mt,ny]
   ·linarith only[lo,hc,vn,iv,hs,bi,re,ie,ke,mx,ge,mb,mt,ny]
   ·linarith only[hc,vn,hr,ha,hs,bi,re,ie,ke,mx,ge,mb,mt,ny]
   ·linarith only[hc,vn,hr,hs,bi,re,ie,ke,mx,ge,mb,mt,ny]
   ·linarith only[hc,hX,hi,hr,ha,hs,bi,re,ke,ww,ge,mb,mt,ny]
   ·linarith only[hc,hX,hr,hs,bi,re,ie,ke,ge,mb,mt,ny]
   ·linarith only[hc,hX,hi,hr,ha,hs,bi,re,ke,ww,mx,ge,mb,ny]
   ·linarith only[hc,hi,hr,hs,bi,re,ke,ww,ge,nx,ny]
  ·have ny:=rest (by omega)
   rcases hm with mb|mb<;>rcases le_or_gt M (4*G-H) with mG|mG
   ·linarith only[lo,hc,hX,eu,vn,iv,ha,hs,bi,so,ke,ge,gc,mb,ny]
   ·obtain ⟨mL,mG⟩:=large mG
    linarith only[hc,hX,hi,hr,hs,bi,re,ke,ww,ge,gc,ny,mG]
   ·linarith only[hc,hX,vn,hr,hs,bi,re,ie,ke,ge,gc,mb,ny]
   ·obtain ⟨mL,mG⟩:=large mG
    linarith only[hc,hX,hr,hs,bi,so,re,ke,ge,gc,mb,ny,mG]
  ·have ny:=rest (by omega)
   rcases hm with mb|mb<;>rcases le_or_gt M (4*G-H) with mG|mG
   ·linarith only[lo,hc,hX,eu,vn,iv,ha,hs,bi,so,ke,ge,mb,ny]
   ·obtain ⟨mL,mG⟩:=large mG
    linarith only[lo,hc,hX,hi,hr,hs,bi,re,ke,ww,ge,ny,mG]
   ·linarith only[lo,hc,hX,vn,iv,hr,hs,bi,re,ke,ge,mb,ny]
   ·obtain ⟨mL,mG⟩:=large mG
    linarith only[lo,hc,hX,vn,iv,hr,hs,bi,re,ke,ge,mb,ny]
 ·intro K r w G e v i a H c L xT yT b z q range b0 bi so src sv hz hmc hw geq h2r h5 hmt hmt2 hmt3 ht h7 ρ qn qh
  obtain ⟨_,k1,k2,_,k3,k4,vK,_,_,ie⟩:=numMain50 q b0 bi so src sv geq h2r h5 _ _ rfl rfl
  rcases q with ⟨_,hc,hL,hX,⟨en,eu⟩,hi,⟨vn,iv⟩,hr,ha,hK,hs,hv1,_,hp⟩
  simp only[Weight.localPrice]
  have heq:H=T:=by clear * - range bound; unfold Range43 at range; split_ifs at range<;>omega
  have lo:256≤H:=by omega
  have re:e ≤ r:=by clear * - en eu hr hp; omega
  have wr:r+1≤w:=by omega
  rcases hmc with ge|⟨ge,gc⟩|⟨ge,gc⟩|⟨ge,gc,gc2⟩
  ·have mh:=ht ge
   simp only[Main,dSpec47] at mh
   rcases mh with ⟨arg,nl,nx,ny⟩|⟨arg,nx,ny⟩|⟨arg,nl,ny⟩|⟨arg,ny⟩|⟨arg,nl,nx,ny⟩|⟨arg,nx,ny⟩|⟨arg,nl,ny,_⟩|⟨arg,ny⟩
   ·linarith only[lo,hc,vn,iv,ha,hs,bi,re,ie,qn,geq,ge,arg,ny,nx]
   ·linarith only[lo,hc,eu,vn,iv,ha,hs,bi,re,qn,geq,ge,arg,ny,nx]
   ·linarith only[lo,hc,hX,vn,iv,ha,hs,bi,ie,qn,geq,k4,ge,arg,ny]
   ·linarith only[lo,hc,hX,vn,iv,ha,hs,bi,ie,qn,geq,k4,ge,arg,ny]
   ·linarith only[hc,vn,ha,ie,qn,geq,k4,ge,arg,ny,nx]
   ·linarith only[hc,vn,ha,ie,qn,geq,k4,ge,arg,ny,nx]
   ·linarith only[lo,hc,hX,vn,iv,ha,bi,ie,qn,qh,geq,k3,ge,arg,ny]
   ·rcases h7 ge arg with ⟨arg,ny⟩|arg
    ·linarith only[lo,hc,hX,vn,iv,ha,bi,ie,qn,qh,geq,k3,ge,arg,ny]
    ·linarith only[lo,hc,hX,vn,iv,ha,bi,ie,qn,qh,geq,k3,ge,arg,ny]
  ·have ny:=hmt (by omega)
   simp only[dSpec47] at ny
   rcases hmt2 ge with arg|⟨arg,nl⟩|arg
   ·linarith only[lo,hX,vn,iv,ha,hs,bi,re,ie,qn,k3,ny,ge,gc,arg]
   ·linarith only[lo,hX,vn,iv,ha,hs,bi,re,ie,qn,k3,ny,ge,gc,arg]
   ·linarith only[lo,hX,vn,iv,ha,bi,re,ie,qn,geq,k3,ny,ge,gc]
  ·have ny:=hmt (by omega)
   simp only[dSpec47] at ny
   rcases hmt3 ge with ⟨_,arg|arg⟩|⟨arg,nl,nx⟩|arg
   ·linarith only[lo,hX,vn,iv,ha,hs,bi,ie,qn,k3,k4,ny,ge,gc,arg]
   ·linarith only[lo,hX,vn,iv,ha,hs,bi,ie,qn,k3,k4,ny,ge,gc,arg]
   ·linarith only[vn,ha,ie,qn,geq,k4,ny,ge,gc,arg,nx]
   ·linarith only[lo,hX,vn,iv,ha,bi,ie,qn,qh,geq,k3,ny,ge,gc,arg]
  ·have ny:=hmt (by omega)
   simp only[dSpec47] at ny
   linarith only[lo,hX,vn,iv,ha,bi,re,ie,qn,geq,k3,ny,gc,gc2]
theorem Point39.pePriced332:ValidD50 32 3 (dSpec47 3) ⟨79,229,99,84,79,30,0,0,0,0,4,1337,0,0,1⟩ 27:=by
 constructor
 ·intro K r w e v i a H c L xT yT b z q range b0 bi so src hz hsp mod16 hw gap hn hv3 cost ρ qn qh
  obtain ⟨vre,vrw,vk,_⟩:=numZero50 q hw gap hn hv3
  rcases q with ⟨_,hc,hL,hX,⟨en,eu⟩,hi,⟨vn,iv⟩,hr,ha,hK,hs,hv1,_,hp⟩
  simp only[Weight.localPrice]
  norm_num[Range43] at range
  have lo:32≤H:=by omega
  have up:H≤32:=by omega
  have re:e ≤ r:=by clear * - en eu hr hp; omega
  have vw:v-i≤K+w:=by clear * - hi vn iv hv3 hn vk; by_cases vv:v=1<;>by_cases neg:w<0<;>omega
  norm_num[ZeroED47,oneED47] at cost
  rcases cost with ⟨ct,l1,x1,y1⟩|⟨ct,y1⟩|⟨ct,y1⟩|⟨ct,x1,y1⟩|⟨ct,y1⟩|⟨ct,y1⟩
  ·linarith only[hc,hi,hr,hs,re,qn,vw,ct,y1]
  ·linarith only[lo,hc,en,vn,hr,hs,qn,qh,vrw,ct,y1]
  ·linarith only[lo,hc,en,vn,hr,hs,qn,qh,vrw,ct,y1]
  ·linarith only[lo,hc,eu,hi,vn,hK,qn,qh,vw,ct,y1]
  ·linarith only[lo,hc,eu,vn,hs,re,qn,qh,vw,ct,y1]
  ·linarith only[lo,hc,eu,hi,vn,hK,qn,qh,vw,ct,y1]
 ·intro K r w G e v i a H c L xT yT b z q range b0 bi so src sv hz evenH hG hw hcase parity hfar hY
  obtain ⟨va,residual,rG,reH⟩:=numFar50 q b0 bi so evenH hG hw hcase
  rcases q with ⟨_,hc,hL,hX,⟨en,eu⟩,hi,⟨vn,iv⟩,hr,ha,hK,hs,hv1,_,hp⟩
  simp only[Weight.localPrice]
  norm_num[Range43] at range
  have lo:32≤H:=by omega
  have up:H≤32:=by omega
  rcases hY with ⟨dt,fy⟩|⟨dt,fy⟩
  ·have neg:K-r+w<0:=by omega
   rcases hcase with alt|alt<;>rcases hfar neg with cond|cond
   ·linarith only[hc,hi,hr,ha,hs,va,hG,reH,fy,alt,cond]
   ·linarith only[hc,hi,hr,hs,b0,so,hG,reH,fy,alt,cond]
   ·linarith only[hc,hi,ha,hs,va,hG,reH,dt,fy,alt,cond]
   ·linarith only[hc,hi,hr,ha,hs,va,reH,dt,fy,alt,cond]
  rcases hcase with alt|alt<;>rcases parity with arg|⟨arg,argL⟩|arg
  ·linarith only[hc,hi,hr,hs,b0,hG,residual,reH,fy,alt,arg]
  ·linarith only[hc,hi,hr,hs,b0,hG,residual,reH,fy,alt,arg]
  ·linarith only[hc,hi,hr,hs,b0,hG,hw,residual,reH,fy,alt]
  ·linarith only[hc,hi,vn,ha,hs,b0,so,hG,reH,fy,alt,arg]
  ·linarith only[hc,hi,vn,hs,b0,hw,residual,rG,reH,fy,arg]
  ·linarith only[hc,hi,vn,hs,b0,hw,residual,rG,reH,fy,arg]
 ·intro K r w G e v i a H c L xT yT b z q range b0 bi so src hz hG ke ww hv3 l0 x0 hN
  rcases q with ⟨_,hc,hL,hX,⟨en,eu⟩,hi,⟨vn,iv⟩,hr,ha,hK,hs,hv1,_,hp⟩
  simp only[Weight.localPrice]
  norm_num[Range43] at range
  have lo:32≤H:=by omega
  have up:H≤32:=by omega
  have re:e ≤ r:=by clear * - en eu hr hp; omega
  simp only[Near,dSpec47] at hN
  obtain ⟨M,hm,me,mx,large,rest,near⟩:=hN
  rcases hG with ge|⟨ge,gc⟩|⟨ge,gc⟩
  ·rcases near ge with ⟨mt,ny⟩|⟨mt,nl,nx,ny⟩|⟨mt,nl,nx,ny⟩|⟨nl,nx,ny⟩<;>rcases hm with mb|mb
   ·linarith only[lo,hc,eu,hi,ha,hs,re,ke,ww,ge,mb,mt,ny]
   ·have nex:3*H+2*e≤2*r+4*i:=by
     obtain ⟨d,hd⟩:=hv3.1
     clear * - en eu hp hi vn iv ge mb mt hd
     by_cases iz:i=1<;>omega
    linarith only[hc,hi,hs,re,ke,ww,ge,mb,mt,ny,nex]
   ·linarith only[lo,hc,eu,hi,ha,hs,re,ke,ww,ge,mb,mt,ny]
   ·linarith only[hc,hi,hr,hs,re,ke,ww,ge,mb,mt,ny]
   ·linarith only[hc,hi,hr,hs,re,ke,ww,ge,ny]
   ·linarith only[hc,hi,hr,hs,re,ke,ww,ge,ny]
   ·linarith only[hc,hi,hr,hs,re,ke,ww,ge,ny]
   ·linarith only[hc,hi,hr,hs,re,ke,ww,ge,ny]
  ·have ny:=rest (by omega)
   rcases hm with mb|mb<;>rcases le_or_gt M (4*G-H) with mG|mG
   ·linarith only[lo,hc,eu,hi,vn,ha,hs,b0,so,ww,ge,gc,mb,ny]
   ·obtain ⟨mL,mG⟩:=large mG
    linarith only[hc,hi,hr,hs,re,ke,ww,ge,gc,ny,mG]
   ·linarith only[hc,hi,hs,re,ke,ww,ge,gc,mb,ny,mG]
   ·obtain ⟨mL,mG⟩:=large mG
    linarith only[hc,hi,hr,hs,re,ke,ww,ge,gc,mb,ny]
  ·have ny:=rest (by omega)
   rcases hm with mb|mb<;>rcases le_or_gt M (4*G-H) with mG|mG
   ·linarith only[lo,hc,eu,hi,vn,ha,hs,b0,so,ww,ge,mb,ny]
   ·obtain ⟨mL,mG⟩:=large mG
    linarith only[lo,hc,hi,hr,hs,re,ke,ww,ge,ny,mG]
   ·linarith only[lo,hc,hi,hr,hs,re,ke,ww,ge,mb,ny]
   ·obtain ⟨mL,mG⟩:=large mG
    linarith only[lo,hc,hi,hr,hs,re,ke,ww,ge,mb,ny]
 ·intro K r w G e v i a H c L xT yT b z q range b0 bi so src sv hz hmc hw geq h2r h5 hmt hmt2 hmt3 ht h7 ρ qn qh
  obtain ⟨_,k1,k2,_,k3,k4,vK,_,_,ie⟩:=numMain50 q b0 bi so src sv geq h2r h5 _ _ rfl rfl
  rcases q with ⟨_,hc,hL,hX,⟨en,eu⟩,hi,⟨vn,iv⟩,hr,ha,hK,hs,hv1,_,hp⟩
  simp only[Weight.localPrice]
  norm_num[Range43] at range
  have lo:32≤H:=by omega
  have up:H≤32:=by omega
  have wr:r+1≤w:=by omega
  rcases hmc with ge|⟨ge,gc⟩|⟨ge,gc⟩|⟨ge,gc,gc2⟩
  ·have mh:=ht ge
   simp only[Main,dSpec47] at mh
   rcases mh with ⟨arg,nl,nx,ny⟩|⟨arg,nx,ny⟩|⟨arg,nl,ny⟩|⟨arg,ny⟩|⟨arg,nl,nx,ny⟩|⟨arg,nx,ny⟩|⟨arg,nl,ny,_⟩|⟨arg,ny⟩
   ·linarith only[lo,hc,eu,ha,hs,b0,so,qn,qh,wr,geq,ge,arg,ny]
   ·linarith only[lo,hc,vn,ha,hs,b0,so,qn,qh,geq,k4,ge,arg,ny]
   ·linarith only[lo,hc,hi,vn,ha,b0,so,qn,qh,geq,k4,ge,arg,ny]
   ·linarith only[lo,hc,hi,vn,ha,b0,so,qn,qh,geq,k4,ge,arg,ny]
   ·have choices:=numOpt50 ⟨en,eu⟩ hi ⟨vn,iv⟩ b0 bi ie vK
    have mc5:0≤4*r-2*e-a+6*i-5*b-v-104:=by
     clear * - choices up lo so wr geq k1 k2 hp ha ge arg
     rcases choices with a0|a0|a0|a0|a0<;>omega
    linarith only[hc,hi,vn,ha,b0,so,up,qn,geq,k4,ge,arg,ny,mc5]
   ·have choices:=numOpt50 ⟨en,eu⟩ hi ⟨vn,iv⟩ b0 bi ie vK
    have mc6:0≤3*r+3*e-6*v-72:=by
     clear * - choices up lo so wr geq k1 k2 hp ha ge arg
     rcases choices with a0|a0|a0|a0|a0<;>omega
    linarith only[hc,eu,hi,vn,ha,b0,up,qn,geq,k4,ge,arg,ny,mc6]
   ·linarith only[lo,hc,en,ha,hs,b0,so,qn,qh,geq,k2,ge,arg,ny]
   ·rcases h7 ge arg with ⟨arg,ny⟩|arg
    ·linarith only[lo,hc,en,ha,hs,b0,so,qn,qh,geq,k2,ge,arg,ny]
    ·linarith only[lo,hc,en,ha,hs,b0,so,qn,qh,geq,k2,ge,arg,ny]
  ·have ny:=hmt (by omega)
   simp only[dSpec47] at ny
   rcases hmt2 ge with arg|⟨arg,nl⟩|arg
   ·linarith only[lo,vn,ha,hs,b0,so,qn,qh,k2,k4,ny,ge,gc,arg]
   ·linarith only[lo,hi,vn,ha,b0,so,qn,qh,k2,k4,ny,ge,gc,arg]
   ·linarith only[lo,hi,vn,ha,b0,so,qn,qh,geq,k2,ny,ge,gc,arg]
  ·have ny:=hmt (by omega)
   simp only[dSpec47] at ny
   rcases hmt3 ge with ⟨_,arg|arg⟩|⟨arg,nl,nx⟩|arg
   ·linarith only[lo,vn,ha,b0,so,qn,qh,geq,k2,k4,ny,ge,gc,arg]
   ·linarith only[lo,hi,vn,ha,b0,so,qn,qh,k2,k4,ny,ge,gc,arg]
   ·linarith only[hi,vn,ha,b0,so,qn,geq,k3,k4,ny,gc,arg]
   ·linarith only[lo,en,vn,ha,b0,so,qn,qh,geq,k2,ny,ge,gc,arg]
  ·have ny:=hmt (by omega)
   simp only[dSpec47] at ny
   linarith only[lo,eu,vn,ha,hs,b0,so,qn,qh,geq,k2,ny,gc,gc2]
