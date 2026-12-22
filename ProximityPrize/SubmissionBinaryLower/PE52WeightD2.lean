import ProximityPrize.SubmissionBinaryLower.PriceFacts50
import ProximityPrize.SubmissionBinaryLower.EDApplyFast47

set_option Elab.async false
namespace ProximityPrize.SubmissionBinaryLower.B6430Wall1R
open Point39
set_option maxHeartbeats 10000000
set_option maxRecDepth 6500
section
theorem Point39.pePay52d0_128_128:ValidD50 128 0 (dSpec47 0) ⟨166,321,39,247,183,3,37,5,0,0,0,867,80,0,1⟩ 12:=by
 constructor
 ·intro K r w e v i a H c L xT yT b z q range b0 bi so src hz hsp mod16 hw gap hn hv3 cost ρ qn qh
  have q52:=qh.2 (by decide)
  obtain ⟨qh,_⟩:=qh
  obtain ⟨vre,vrw,vk,_⟩:=numZero50 q hw gap hn hv3
  rcases q with ⟨_,hc,hL,hX,⟨en,eu⟩,hi,⟨vn,iv⟩,hr,ha,hK,hs,hv1,_,hp⟩
  simp only[Weight.localPrice]
  norm_num[Range43] at range
  have lo:128≤H:=by omega
  have up:H≤128:=by omega
  have re:e ≤ r:=by clear * - en eu hr hp; omega
  have vw:v-i≤K+w:=by clear * - hi vn iv hv3 hn vk; by_cases vv:v=1<;>by_cases neg:w<0<;>omega
  norm_num[ZeroED47,oneED47] at cost
  rcases cost with ⟨ct,l1,x1,y1⟩|⟨ct,y1⟩|⟨ct,y1⟩|⟨ct,x1,y1⟩|⟨ct,y1⟩|⟨ct,y1⟩
  ·linarith only[hc,hi,vn,hr,hs,bi,re,qn,vw,l1,x1,y1]
  ·by_cases gain:0<8*K-4*w-34-31*i
   ·have pay:=q52 gain
    linarith only[lo,hc,hL,hX,en,vn,iv,hr,bi,vrw,ct,y1,gain,pay]
   ·linarith only[lo,hc,hL,hX,en,vn,iv,hr,bi,qh,vrw,ct,y1,gain]
  ·by_cases gain:0<8*K-4*w-34-31*i
   ·have pay:=q52 gain
    linarith only[lo,hc,hL,hX,en,vn,hr,hs,bi,vrw,ct,y1,gain,pay]
   ·linarith only[lo,hc,hL,hX,en,vn,hr,hs,bi,qh,vrw,ct,y1,gain]
  ·linarith only[lo,hc,hL,eu,vn,hK,hs,bi,qn,qh,vw,ct,x1,y1]
  ·linarith only[lo,hc,hL,hX,eu,vn,hs,bi,re,qn,qh,vw,ct,y1]
  ·linarith only[lo,hc,hL,hX,eu,hi,vn,hK,bi,qn,qh,vw,ct,y1]
 ·intro K r w G e v i a H c L xT yT b z q range b0 bi so src sv hz evenH hG hw hcase parity hfar hY
  obtain ⟨va,residual,rG,reH⟩:=numFar50 q b0 bi so evenH hG hw hcase
  rcases q with ⟨_,hc,hL,hX,⟨en,eu⟩,hi,⟨vn,iv⟩,hr,ha,hK,hs,hv1,_,hp⟩
  simp only[Weight.localPrice]
  norm_num[Range43] at range
  have lo:128≤H:=by omega
  have up:H≤128:=by omega
  have re:e ≤ r:=by clear * - en eu hr hp; omega
  rcases hY with ⟨dt,fy⟩|⟨dt,fy⟩
  ·have neg:K-r+w<0:=by omega
   rcases hcase with alt|alt<;>rcases hfar neg with cond|cond
   ·linarith only[lo,hc,hL,hX,eu,hi,ha,hs,bi,re,reH,fy,alt,cond]
   ·linarith only[hc,hL,hX,hi,hr,hs,bi,re,reH,fy,alt,cond]
   ·linarith only[lo,hc,hL,hX,eu,hi,ha,hs,bi,hG,reH,dt,fy,cond]
   ·linarith only[hc,hL,hX,hi,ha,hs,bi,re,reH,dt,fy,alt,cond]
  rcases hcase with alt|alt<;>rcases parity with arg|⟨arg,argL⟩|arg
  ·linarith only[hc,hL,hX,hi,hr,hs,bi,re,reH,dt,fy,alt]
  ·linarith only[hc,hX,hi,hr,hs,bi,re,reH,fy,alt,arg,argL]
  ·linarith only[hc,hL,hX,hi,hr,hs,bi,re,reH,dt,fy,alt]
  ·linarith only[lo,hc,hL,hX,eu,hi,vn,ha,b0,so,hG,reH,fy,alt,arg]
  ·linarith only[lo,hc,hX,eu,hi,vn,ha,hs,bi,residual,rG,reH,fy,alt,argL]
  ·linarith only[lo,hc,hL,hX,eu,hi,vn,hs,bi,residual,rG,reH,fy,arg]
 ·intro K r w G e v i a H c L xT yT b z q range b0 bi so src hz hG ke ww hv3 l0 x0 hN
  rcases q with ⟨_,hc,hL,hX,⟨en,eu⟩,hi,⟨vn,iv⟩,hr,ha,hK,hs,hv1,_,hp⟩
  simp only[Weight.localPrice]
  norm_num[Range43] at range
  have lo:128≤H:=by omega
  have up:H≤128:=by omega
  have re:e ≤ r:=by clear * - en eu hr hp; omega
  simp only[Near,dSpec47] at hN
  obtain ⟨M,hm,me,mx,large,rest,near⟩:=hN
  rcases hG with ge|⟨ge,gc⟩|⟨ge,gc⟩
  ·rcases near ge with ⟨mt,ny⟩|⟨mt,nl,nx,ny⟩|⟨mt,nl,nx,ny⟩|⟨nl,nx,ny⟩<;>rcases hm with mb|mb
   ·linarith only[lo,hc,eu,hi,vn,ha,hs,bi,ke,ww,me,mx,ge,mb,mt,ny]
   ·have nex:3*H+2*e≤2*r+4*i:=by
     obtain ⟨d,hd⟩:=hv3.1
     clear * - en eu hp hi vn iv ge mb mt hd
     by_cases iz:i=1<;>omega
    linarith only[hc,hi,hs,bi,re,ke,me,mx,ge,mb,mt,ny,nex]
   ·linarith only[lo,hc,eu,hi,ha,hs,bi,re,ke,me,mx,mb,mt,nl,ny]
   ·have nex:2*H+2*e≤2*r+4*i:=by
     obtain ⟨d,hd⟩:=hv3.1
     clear * - en eu hp hi vn iv ge mb mt hd
     by_cases iz:i=1<;>omega
    linarith only[hc,hi,hs,bi,re,ke,mx,ge,mb,mt,nl,ny,nex]
   ·linarith only[lo,hc,hL,eu,hi,ha,hs,bi,re,ke,me,mx,mb,mt,ny]
   ·have nex:1*H+2*e≤2*r+4*i:=by
     obtain ⟨d,hd⟩:=hv3.1
     clear * - en eu hp hi vn iv ge mb mt hd
     by_cases iz:i=1<;>omega
    linarith only[hc,hi,hs,bi,re,ke,me,mx,ge,mb,mt,ny,nex]
   ·linarith only[lo,hc,hL,eu,hi,ha,hs,bi,re,ke,me,mx,ge,mb,ny]
   ·linarith only[hc,hi,hr,hs,bi,re,ke,ge,nl,nx,ny]
  ·have ny:=rest (by omega)
   rcases hm with mb|mb<;>rcases le_or_gt M (4*G-H) with mG|mG
   ·linarith only[lo,eu,hi,ha,hs,bi,re,ke,l0,x0,me,ge,gc,mb,ny]
   ·obtain ⟨mL,mG⟩:=large mG
    linarith only[hc,hi,ha,hs,bi,re,ke,l0,x0,ge,mb,ny,mL,mG]
   ·linarith only[lo,hc,eu,hi,hs,bi,re,ke,l0,me,mx,mb,ny,mG]
   ·obtain ⟨mL,mG⟩:=large mG
    linarith only[lo,eu,hi,hs,bi,re,ke,me,mx,ge,gc,mb,ny,mL]
  ·have ny:=rest (by omega)
   rcases hm with mb|mb<;>rcases le_or_gt M (4*G-H) with mG|mG
   ·linarith only[lo,eu,hi,ha,hs,bi,re,ke,l0,x0,mx,ge,gc,mb,ny]
   ·obtain ⟨mL,mG⟩:=large mG
    linarith only[hi,ha,hs,bi,re,ke,l0,x0,ge,gc,mb,ny,mL,mG]
   ·linarith only[lo,eu,hi,hs,bi,re,ke,l0,x0,me,gc,mb,ny,mG]
   ·obtain ⟨mL,mG⟩:=large mG
    linarith only[lo,eu,hi,hs,bi,re,ke,x0,me,mx,ge,gc,mb,ny]
 ·intro K r w G e v i a H c L xT yT b z q range b0 bi so src sv hz hmc hw geq h2r h5 hmt hmt2 hmt3 ht h7 ρ qn qh
  obtain ⟨_,k1,k2,_,k3,k4,vK,_,_,ie⟩:=numMain50 q b0 bi so src sv geq h2r h5 _ _ rfl rfl
  rcases q with ⟨_,hc,hL,hX,⟨en,eu⟩,hi,⟨vn,iv⟩,hr,ha,hK,hs,hv1,_,hp⟩
  simp only[Weight.localPrice]
  norm_num[Range43] at range
  have lo:128≤H:=by omega
  have up:H≤128:=by omega
  have wr:r+1≤w:=by omega
  rcases hmc with ge|⟨ge,gc⟩|⟨ge,gc⟩|⟨ge,gc,gc2⟩
  ·have mh:=ht ge
   simp only[Main,dSpec47] at mh
   rcases mh with ⟨arg,nl,nx,ny⟩|⟨arg,nx,ny⟩|⟨arg,nl,ny⟩|⟨arg,ny⟩|⟨arg,nl,nx,ny⟩|⟨arg,nx,ny⟩|⟨arg,nl,ny,_⟩|⟨arg,ny⟩
   ·linarith only[lo,hc,eu,ha,hs,bi,qn,qh,wr,geq,ge,arg,ny,nl,nx]
   ·linarith only[lo,hc,hL,eu,vn,ha,hs,b0,so,qn,qh,geq,ge,arg,ny,nx]
   ·linarith only[lo,hc,hX,eu,vn,ha,hs,b0,so,qn,qh,geq,ge,arg,ny,nl]
   ·linarith only[lo,hc,hL,hX,eu,hi,vn,ha,b0,qn,qh,geq,k4,ge,arg,ny]
   ·linarith only[lo,hc,eu,vn,ha,hs,b0,so,qn,qh,geq,ge,arg,ny,nl,nx]
   ·have choices:=numOpt50 ⟨en,eu⟩ hi ⟨vn,iv⟩ b0 bi ie vK
    have mc1:0≤2*r-a+2*i-b-v-180:=by
     clear * - choices up lo so wr geq k1 k2 hp ha ge arg
     rcases choices with a0|a0|a0|a0|a0<;>omega
    have mc5:0≤4*r-2*e-a+6*i-5*b-v-360:=by
     clear * - choices up lo so wr geq k1 k2 hp ha ge arg
     rcases choices with a0|a0|a0|a0|a0<;>omega
    linarith only[hc,hL,vn,b0,so,up,ie,qn,geq,ge,arg,ny,nx,mc1,mc5]
   ·linarith only[lo,hc,hX,eu,vn,ha,hs,qn,qh,geq,k2,k4,ge,arg,ny,nl]
   ·rcases h7 ge arg with ⟨arg,ny⟩|arg
    ·linarith only[lo,hc,hL,hX,eu,vn,iv,ha,bi,qn,qh,geq,k3,ge,arg,ny]
    ·linarith only[lo,hc,hL,hX,eu,ha,hs,bi,qn,qh,geq,k2,ge,arg,ny]
  ·have ny:=hmt (by omega)
   simp only[dSpec47] at ny
   rcases hmt2 ge with arg|⟨arg,nl⟩|arg
   ·linarith only[lo,hL,hX,eu,vn,ha,b0,so,qn,qh,geq,k2,ny,ge,gc,arg]
   ·linarith only[lo,hX,eu,vn,ha,hs,b0,so,qn,qh,k2,ny,ge,gc,arg,nl]
   ·linarith only[lo,hL,hX,eu,ha,bi,qn,qh,geq,k2,k3,ny,ge,gc,arg]
  ·have ny:=hmt (by omega)
   simp only[dSpec47] at ny
   rcases hmt3 ge with ⟨_,arg|arg⟩|⟨arg,nl,nx⟩|arg
   ·linarith only[lo,hL,hX,eu,vn,ha,hs,b0,so,qn,qh,geq,k2,ny,ge,gc]
   ·linarith only[lo,hL,hX,eu,vn,ha,b0,so,qn,qh,geq,k2,ny,ge,gc,arg]
   ·linarith only[lo,eu,vn,ha,hs,so,qn,qh,k2,k4,ny,ge,gc,arg,nl,nx]
   ·linarith only[lo,hL,hX,eu,vn,ha,hs,qn,qh,geq,k2,k4,ny,ge,gc,arg]
  ·have ny:=hmt (by omega)
   simp only[dSpec47] at ny
   linarith only[lo,hL,hX,eu,vn,ha,hs,b0,so,qn,qh,geq,k2,ny,ge,gc]
theorem Point39.pePay52d0_256_4096C (T:ℤ) (bound:256≤T):ValidD50 T 0 (dSpec47 0) ⟨144,342,19,268,405,2,40,8,0,0,0,519,18,250,1⟩ 16:=by
 constructor
 ·intro K r w e v i a H c L xT yT b z q range b0 bi so src hz hsp mod16 hw gap hn hv3 cost ρ qn qh
  have q52:=qh.2 (by decide)
  obtain ⟨qh,_⟩:=qh
  obtain ⟨vre,vrw,vk,_⟩:=numZero50 q hw gap hn hv3
  rcases q with ⟨_,hc,hL,hX,⟨en,eu⟩,hi,⟨vn,iv⟩,hr,ha,hK,hs,hv1,_,hp⟩
  simp only[Weight.localPrice]
  have heq:H=T:=by clear * - range bound; unfold Range43 at range; split_ifs at range<;>omega
  have lo:256≤H:=by omega
  have re:e ≤ r:=by clear * - en eu hr hp; omega
  have vw:v-i≤K+w:=by clear * - hi vn iv hv3 hn vk; by_cases vv:v=1<;>by_cases neg:w<0<;>omega
  norm_num[ZeroED47,oneED47] at cost
  rcases cost with ⟨ct,l1,x1,y1⟩|⟨ct,y1⟩|⟨ct,y1⟩|⟨ct,x1,y1⟩|⟨ct,y1⟩|⟨ct,y1⟩
  ·linarith only[hc,hi,vn,hs,bi,re,qn,vrw,ct,l1,x1,y1]
  ·by_cases gain:0<8*K-4*w-34-31*i
   ·have pay:=q52 gain
    linarith only[lo,hc,hL,hX,en,vn,iv,hr,bi,vrw,ct,y1,gain,pay]
   ·linarith only[lo,hc,hL,hX,en,vn,iv,hr,bi,qh,vrw,ct,y1,gain]
  ·by_cases gain:0<8*K-4*w-34-31*i
   ·have pay:=q52 gain
    linarith only[lo,hc,hL,hX,vn,iv,hr,bi,re,vrw,ct,y1,gain,pay]
   ·linarith only[lo,hc,hL,hX,vn,iv,hr,bi,re,qh,vrw,ct,y1,gain]
  ·linarith only[lo,hc,hL,eu,vn,hK,hs,bi,re,qn,vw,ct,x1,y1]
  ·linarith only[lo,hc,hL,hX,eu,vn,hs,bi,re,qn,qh,vw,ct,y1]
  ·linarith only[lo,hc,hL,hX,eu,vn,hK,hs,bi,qn,qh,vw,ct,y1]
 ·intro K r w G e v i a H c L xT yT b z q range b0 bi so src sv hz evenH hG hw hcase parity hfar hY
  obtain ⟨va,residual,rG,reH⟩:=numFar50 q b0 bi so evenH hG hw hcase
  rcases q with ⟨_,hc,hL,hX,⟨en,eu⟩,hi,⟨vn,iv⟩,hr,ha,hK,hs,hv1,_,hp⟩
  simp only[Weight.localPrice]
  have heq:H=T:=by clear * - range bound; unfold Range43 at range; split_ifs at range<;>omega
  have lo:256≤H:=by omega
  have re:e ≤ r:=by clear * - en eu hr hp; omega
  rcases hY with ⟨dt,fy⟩|⟨dt,fy⟩
  ·have neg:K-r+w<0:=by omega
   rcases hcase with alt|alt<;>rcases hfar neg with cond|cond
   ·linarith only[hc,hL,hX,hi,hr,ha,hs,bi,re,reH,fy,alt,cond]
   ·linarith only[hc,hL,hX,hi,hr,hs,bi,re,reH,fy,alt,cond]
   ·linarith only[lo,hc,hL,hX,eu,hi,ha,hs,bi,hG,reH,dt,fy,cond]
   ·linarith only[hc,hL,hX,hi,ha,hs,bi,re,reH,dt,fy,alt,cond]
  rcases hcase with alt|alt<;>rcases parity with arg|⟨arg,argL⟩|arg
  ·linarith only[hc,hL,hX,hi,hr,hs,bi,re,reH,dt,fy,alt]
  ·linarith only[hc,hX,hi,hr,hs,bi,re,reH,fy,alt,arg,argL]
  ·linarith only[hc,hL,hX,hi,hr,hs,bi,re,reH,dt,fy,alt]
  ·linarith only[hc,hL,hX,hi,vn,ha,hs,b0,so,residual,reH,fy,alt,arg]
  ·linarith only[lo,hc,hX,eu,hi,vn,ha,hs,residual,rG,reH,fy,alt,arg,argL]
  ·linarith only[lo,hc,hL,hX,eu,hi,vn,hs,b0,residual,rG,reH,fy,arg]
 ·intro K r w G e v i a H c L xT yT b z q range b0 bi so src hz hG ke ww hv3 l0 x0 hN
  rcases q with ⟨_,hc,hL,hX,⟨en,eu⟩,hi,⟨vn,iv⟩,hr,ha,hK,hs,hv1,_,hp⟩
  simp only[Weight.localPrice]
  have heq:H=T:=by clear * - range bound; unfold Range43 at range; split_ifs at range<;>omega
  have lo:256≤H:=by omega
  have re:e ≤ r:=by clear * - en eu hr hp; omega
  simp only[Near,dSpec47] at hN
  obtain ⟨M,hm,me,mx,large,rest,near⟩:=hN
  rcases hG with ge|⟨ge,gc⟩|⟨ge,gc⟩
  ·rcases near ge with ⟨mt,ny⟩|⟨mt,nl,nx,ny⟩|⟨mt,nl,nx,ny⟩|⟨nl,nx,ny⟩<;>rcases hm with mb|mb
   ·linarith only[lo,hc,eu,hi,ha,hs,bi,re,ke,x0,me,mx,ge,mb,ny]
   ·have nex:3*H+2*e≤2*r+4*i:=by
     obtain ⟨d,hd⟩:=hv3.1
     clear * - en eu hp hi vn iv ge mb mt hd
     by_cases iz:i=1<;>omega
    linarith only[hc,hi,hs,bi,re,ke,me,mx,ge,mb,mt,ny,nex]
   ·linarith only[lo,hc,eu,hi,ha,hs,bi,re,ke,me,mx,mb,nl,nx,ny]
   ·linarith only[hc,hi,hr,hs,bi,re,ke,mx,ge,mb,mt,nl,ny]
   ·linarith only[lo,hc,hL,eu,hi,ha,hs,bi,re,ke,me,mx,mb,mt,ny]
   ·linarith only[hc,hi,hr,hs,bi,re,ke,me,mx,ge,mb,mt,ny]
   ·linarith only[lo,hc,hL,eu,hi,ha,hs,bi,re,ke,me,mx,ge,mb,ny]
   ·linarith only[hc,hi,hr,hs,bi,re,ke,ge,nl,nx,ny]
  ·have ny:=rest (by omega)
   rcases hm with mb|mb<;>rcases le_or_gt M (4*G-H) with mG|mG
   ·linarith only[lo,eu,hi,ha,hs,bi,re,ke,l0,x0,me,ge,gc,mb,ny]
   ·obtain ⟨mL,mG⟩:=large mG
    linarith only[hi,ha,hs,bi,re,ke,l0,x0,ge,gc,mb,ny,mL,mG]
   ·linarith only[lo,hc,eu,hi,hs,bi,re,ke,l0,me,mx,mb,ny,mG]
   ·obtain ⟨mL,mG⟩:=large mG
    linarith only[hi,hr,hs,bi,re,ke,me,mx,ge,gc,mb,ny,mL]
  ·have ny:=rest (by omega)
   rcases hm with mb|mb<;>rcases le_or_gt M (4*G-H) with mG|mG
   ·linarith only[lo,eu,hi,ha,hs,bi,re,ke,l0,x0,mx,ge,gc,mb,ny]
   ·obtain ⟨mL,mG⟩:=large mG
    linarith only[hi,ha,hs,bi,re,ke,l0,x0,ge,gc,mb,ny,mL,mG]
   ·linarith only[lo,eu,hi,hs,bi,re,ke,l0,x0,me,gc,mb,ny,mG]
   ·obtain ⟨mL,mG⟩:=large mG
    linarith only[hi,hr,hs,bi,re,ke,x0,me,mx,ge,gc,mb,ny]
 ·intro K r w G e v i a H c L xT yT b z q range b0 bi so src sv hz hmc hw geq h2r h5 hmt hmt2 hmt3 ht h7 ρ qn qh
  obtain ⟨_,k1,k2,_,k3,k4,vK,_,_,ie⟩:=numMain50 q b0 bi so src sv geq h2r h5 _ _ rfl rfl
  rcases q with ⟨_,hc,hL,hX,⟨en,eu⟩,hi,⟨vn,iv⟩,hr,ha,hK,hs,hv1,_,hp⟩
  simp only[Weight.localPrice]
  have heq:H=T:=by clear * - range bound; unfold Range43 at range; split_ifs at range<;>omega
  have lo:256≤H:=by omega
  have wr:r+1≤w:=by omega
  rcases hmc with ge|⟨ge,gc⟩|⟨ge,gc⟩|⟨ge,gc,gc2⟩
  ·have mh:=ht ge
   simp only[Main,dSpec47] at mh
   rcases mh with ⟨arg,nl,nx,ny⟩|⟨arg,nx,ny⟩|⟨arg,nl,ny⟩|⟨arg,ny⟩|⟨arg,nl,nx,ny⟩|⟨arg,nx,ny⟩|⟨arg,nl,ny,_⟩|⟨arg,ny⟩
   ·linarith only[lo,hc,eu,ha,hs,bi,qn,qh,geq,k2,ge,arg,ny,nl,nx]
   ·linarith only[lo,hc,hL,eu,vn,ha,hs,b0,so,qn,qh,geq,ge,arg,ny,nx]
   ·linarith only[lo,hc,hX,eu,vn,ha,hs,b0,so,qn,qh,geq,ge,arg,ny,nl]
   ·linarith only[lo,hc,hL,hX,eu,vn,ha,b0,so,qn,qh,geq,k4,ge,arg,ny]
   ·linarith only[lo,hc,eu,vn,ha,hs,b0,so,qn,qh,geq,ge,arg,ny,nl,nx]
   ·linarith only[lo,hc,hL,eu,vn,ha,b0,qn,qh,geq,k2,k4,ge,arg,ny,nx]
   ·linarith only[lo,hc,hX,eu,vn,ha,hs,qn,qh,geq,k2,k4,ge,arg,ny,nl]
   ·rcases h7 ge arg with ⟨arg,ny⟩|arg
    ·linarith only[lo,hc,hL,hX,vn,iv,ha,bi,ie,qn,qh,geq,k3,ge,arg,ny]
    ·linarith only[lo,hc,hL,hX,en,ha,hs,bi,qn,qh,geq,k2,ge,arg,ny]
  ·have ny:=hmt (by omega)
   simp only[dSpec47] at ny
   rcases hmt2 ge with arg|⟨arg,nl⟩|arg
   ·linarith only[lo,hL,hX,eu,vn,ha,b0,so,qn,qh,geq,k2,ny,ge,gc,arg]
   ·linarith only[lo,hX,eu,vn,ha,hs,b0,so,qn,qh,k2,ny,ge,gc,arg,nl]
   ·linarith only[lo,hL,hX,vn,iv,ha,bi,ie,qn,qh,geq,k3,ny,ge,gc,arg]
  ·have ny:=hmt (by omega)
   simp only[dSpec47] at ny
   rcases hmt3 ge with ⟨_,arg|arg⟩|⟨arg,nl,nx⟩|arg
   ·linarith only[lo,hL,hX,eu,vn,ha,hs,b0,so,qn,qh,geq,k2,ny,ge,gc]
   ·linarith only[lo,hL,hX,eu,vn,ha,hs,b0,so,qn,qh,k2,ny,ge,gc,arg]
   ·linarith only[lo,eu,vn,ha,hs,so,qn,qh,k2,k4,ny,ge,gc,arg,nl,nx]
   ·linarith only[lo,hL,hX,eu,vn,ha,hs,qn,qh,geq,k2,k4,ny,ge,gc,arg]
  ·have ny:=hmt (by omega)
   simp only[dSpec47] at ny
   linarith only[lo,hL,hX,eu,vn,ha,hs,b0,so,qn,qh,geq,k2,ny,ge,gc]
theorem Point39.pePay52d0_256_4096L (T:ℤ) (bound:256≤T):ValidD50 T 0 (dSpec47 0) ⟨134,334,14,262,0,0,40,6,0,0,0,200,-1,0,1⟩ 16:=by
 constructor
 ·intro K r w e v i a H c L xT yT b z q range b0 bi so src hz hsp mod16 hw gap hn hv3 cost ρ qn qh
  have q52:=qh.2 (by decide)
  obtain ⟨qh,_⟩:=qh
  obtain ⟨vre,vrw,vk,_⟩:=numZero50 q hw gap hn hv3
  rcases q with ⟨_,hc,hL,hX,⟨en,eu⟩,hi,⟨vn,iv⟩,hr,ha,hK,hs,hv1,_,hp⟩
  simp only[Weight.localPrice]
  have heq:H=T:=by clear * - range bound; unfold Range43 at range; split_ifs at range<;>omega
  have lo:256≤H:=by omega
  have vw:v-i≤K+w:=by clear * - hi vn iv hv3 hn vk; by_cases vv:v=1<;>by_cases neg:w<0<;>omega
  norm_num[ZeroED47,oneED47] at cost
  rcases cost with ⟨ct,l1,x1,y1⟩|⟨ct,y1⟩|⟨ct,y1⟩|⟨ct,x1,y1⟩|⟨ct,y1⟩|⟨ct,y1⟩
  ·linarith only[hi,vn,hr,hs,b0,qn,vw,l1,x1,y1]
  ·by_cases gain:0<8*K-4*w-34-31*i
   ·have pay:=q52 gain
    linarith only[lo,hL,hX,en,vn,iv,hr,b0,vrw,ct,y1,gain,pay]
   ·linarith only[lo,hL,hX,en,vn,iv,hr,b0,qh,vrw,ct,y1,gain]
  ·by_cases gain:0<8*K-4*w-34-31*i
   ·have pay:=q52 gain
    linarith only[lo,hL,hX,en,vn,iv,hr,b0,vrw,ct,y1,gain,pay]
   ·linarith only[lo,hL,hX,en,vn,iv,hr,b0,qh,vrw,ct,y1,gain]
  ·linarith only[lo,hL,vn,iv,hr,hK,b0,qn,vw,ct,x1,y1]
  ·linarith only[lo,hL,hX,vn,iv,hr,hK,b0,qn,vw,ct,y1]
  ·linarith only[lo,hL,hX,vn,iv,hr,hK,b0,qn,vw,ct,y1]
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
   ·linarith only[hL,hX,en,vn,ha,hs,b0,ie,rG,reH,fy,alt,cond]
   ·linarith only[hL,hX,en,hs,b0,rG,reH,dt,fy,alt,cond]
   ·linarith only[hL,hX,en,vn,ha,hs,b0,ie,rG,reH,dt,fy,cond]
   ·linarith only[hL,hX,en,hr,hs,b0,rG,reH,dt,fy,cond]
  rcases hcase with alt|alt<;>rcases parity with arg|⟨arg,argL⟩|arg
  ·linarith only[hL,hX,en,vn,hs,b0,ie,rG,reH,dt,fy,alt]
  ·linarith only[hX,en,hr,hs,b0,rG,reH,fy,alt,arg,argL]
  ·linarith only[hL,hX,en,hr,hs,b0,rG,reH,fy,alt,arg]
  ·linarith only[hL,hX,en,vn,ha,b0,so,ie,rG,reH,fy,alt,arg]
  ·linarith only[hX,en,hi,ha,hs,b0,rG,reH,fy,alt,arg,argL]
  ·linarith only[hL,hX,en,hi,hs,b0,hw,rG,reH,fy,arg]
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
   ·linarith only[lo,vn,iv,ha,hs,b0,re,ie,ke,me,mx,ge,mb,mt,ny]
   ·linarith only[lo,vn,iv,hs,b0,re,ie,ke,me,mx,ge,mb,mt,ny]
   ·linarith only[vn,hr,ha,hs,b0,re,ie,ke,me,mx,ge,mb,nl,ny]
   ·linarith only[vn,hr,hs,b0,re,ie,ke,mx,ge,mb,mt,nl,ny]
   ·linarith only[vn,hr,ha,hs,b0,re,ie,ke,me,mx,ge,mb,nl,ny]
   ·linarith only[vn,hr,hs,b0,re,ie,ke,me,mx,ge,mb,mt,ny]
   ·linarith only[vn,hr,ha,hs,b0,re,ie,l0,me,ge,mb,nl,nx,ny]
   ·linarith only[hi,hr,hs,b0,ke,ge,nl,nx,ny]
  ·have ny:=rest (by omega)
   rcases hm with mb|mb<;>rcases le_or_gt M (4*G-H) with mG|mG
   ·linarith only[lo,vn,iv,ha,hs,b0,re,ie,ke,l0,me,mx,ge,mb,ny]
   ·obtain ⟨mL,mG⟩:=large mG
    linarith only[hr,ha,hs,b0,ke,l0,x0,ge,mb,ny,mL,mG]
   ·linarith only[vn,hr,hs,b0,re,ie,ke,me,mx,ge,mb,ny,mG]
   ·obtain ⟨mL,mG⟩:=large mG
    linarith only[hr,hs,b0,ke,x0,mx,ge,mb,ny,mL,mG]
  ·have ny:=rest (by omega)
   rcases hm with mb|mb<;>rcases le_or_gt M (4*G-H) with mG|mG
   ·linarith only[vn,hr,ha,hs,b0,re,ie,ke,l0,me,mx,ge,mb,ny]
   ·obtain ⟨mL,mG⟩:=large mG
    linarith only[hr,ha,hs,b0,ke,l0,x0,ge,mb,ny,mL,mG]
   ·linarith only[vn,hr,hs,b0,re,ie,ke,x0,me,mx,ge,mb,ny]
   ·obtain ⟨mL,mG⟩:=large mG
    linarith only[hr,hs,b0,ke,x0,mx,ge,mb,ny,mL,mG]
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
   ·linarith only[lo,vn,iv,ha,hs,b0,re,ie,qn,geq,ge,arg,ny,nl,nx]
   ·linarith only[lo,hL,vn,iv,ha,hs,b0,so,qn,geq,ge,arg,ny,nx]
   ·linarith only[lo,hX,vn,iv,ha,hs,b0,so,qn,geq,ge,arg,ny,nl]
   ·linarith only[lo,hL,hX,vn,iv,ha,hs,b0,so,qn,geq,ge,arg,ny]
   ·linarith only[lo,vn,iv,ha,hs,b0,so,qn,geq,ge,arg,ny,nl,nx]
   ·linarith only[lo,hL,vn,iv,ha,b0,so,ie,qn,geq,k3,ge,arg,ny,nx]
   ·linarith only[lo,hX,vn,iv,ha,hs,b0,ie,qn,geq,k3,ge,arg,ny,nl]
   ·rcases h7 ge arg with ⟨arg,ny⟩|arg
    ·linarith only[lo,hL,hX,vn,iv,ha,b0,ie,qh,geq,k3,ge,arg,ny]
    ·linarith only[lo,hL,hX,vn,iv,ha,b0,ie,qn,qh,geq,k3,ge,arg,ny]
  ·have ny:=hmt (by omega)
   simp only[dSpec47] at ny
   rcases hmt2 ge with arg|⟨arg,nl⟩|arg
   ·linarith only[lo,hL,hX,vn,iv,ha,b0,so,ie,qn,geq,k3,ny,ge,arg]
   ·linarith only[lo,hX,vn,iv,ha,hs,b0,so,ie,qn,k3,ny,ge,arg,nl]
   ·linarith only[lo,hL,hX,vn,iv,ha,b0,ie,qh,geq,k3,ny,ge,arg]
  ·have ny:=hmt (by omega)
   simp only[dSpec47] at ny
   rcases hmt3 ge with ⟨_,arg|arg⟩|⟨arg,nl,nx⟩|arg
   ·linarith only[lo,hL,hX,vn,iv,ha,hs,b0,so,ie,qn,geq,k3,ny,ge]
   ·linarith only[lo,hL,hX,vn,iv,ha,hs,b0,so,ie,qn,k3,ny,ge,arg]
   ·linarith only[lo,vn,iv,ha,hs,b0,ie,qn,geq,k3,ny,ge,arg,nl,nx]
   ·linarith only[lo,hL,hX,vn,iv,ha,hs,b0,ie,qn,geq,k3,ny,ge,arg]
  ·have ny:=hmt (by omega)
   simp only[dSpec47] at ny
   linarith only[lo,hL,hX,vn,iv,ha,hs,b0,so,ie,qn,geq,k3,ny,ge]
theorem Point39.pePay52d0_64_64:ValidD50 64 0 (dSpec47 0) ⟨155,290,49,211,0,4,31,1,0,0,0,469,-10,0,1⟩ 11:=by
 constructor
 ·intro K r w e v i a H c L xT yT b z q range b0 bi so src hz hsp mod16 hw gap hn hv3 cost ρ qn qh
  have q52:=qh.2 (by decide)
  obtain ⟨qh,_⟩:=qh
  obtain ⟨vre,vrw,vk,_⟩:=numZero50 q hw gap hn hv3
  rcases q with ⟨_,hc,hL,hX,⟨en,eu⟩,hi,⟨vn,iv⟩,hr,ha,hK,hs,hv1,_,hp⟩
  simp only[Weight.localPrice]
  norm_num[Range43] at range
  have lo:64≤H:=by omega
  have up:H≤64:=by omega
  have vw:v-i≤K+w:=by clear * - hi vn iv hv3 hn vk; by_cases vv:v=1<;>by_cases neg:w<0<;>omega
  norm_num[ZeroED47,oneED47] at cost
  rcases cost with ⟨ct,l1,x1,y1⟩|⟨ct,y1⟩|⟨ct,y1⟩|⟨ct,x1,y1⟩|⟨ct,y1⟩|⟨ct,y1⟩
  ·linarith only[hc,hi,vn,hr,hs,b0,qn,vw,l1,x1,y1]
  ·by_cases gain:0<8*K-4*w-34-31*i
   ·have pay:=q52 gain
    linarith only[lo,hc,hL,hX,en,vn,iv,hr,b0,vrw,ct,y1,gain,pay]
   ·linarith only[lo,hc,hL,hX,en,vn,iv,hr,b0,qh,vrw,ct,y1,gain]
  ·by_cases gain:0<8*K-4*w-34-31*i
   ·have pay:=q52 gain
    linarith only[lo,hc,hL,hX,en,vn,iv,hr,b0,vrw,ct,y1,gain,pay]
   ·linarith only[lo,hc,hL,hX,en,vn,iv,hr,b0,qh,vrw,ct,y1,gain]
  ·linarith only[lo,hc,hL,vn,hr,hs,b0,qn,qh,vw,ct,x1,y1]
  ·linarith only[lo,hc,hL,hX,vn,hr,hs,b0,qn,qh,vw,ct,y1]
  ·linarith only[hc,hL,hX,hi,vn,hK,b0,qn,vw,ct,y1]
 ·intro K r w G e v i a H c L xT yT b z q range b0 bi so src sv hz evenH hG hw hcase parity hfar hY
  obtain ⟨va,residual,rG,reH⟩:=numFar50 q b0 bi so evenH hG hw hcase
  rcases q with ⟨_,hc,hL,hX,⟨en,eu⟩,hi,⟨vn,iv⟩,hr,ha,hK,hs,hv1,_,hp⟩
  simp only[Weight.localPrice]
  norm_num[Range43] at range
  have lo:64≤H:=by omega
  have up:H≤64:=by omega
  rcases hY with ⟨dt,fy⟩|⟨dt,fy⟩
  ·have neg:K-r+w<0:=by omega
   rcases hcase with alt|alt<;>rcases hfar neg with cond|cond
   ·linarith only[hc,hL,hX,hi,hr,ha,hs,b0,hG,fy,alt,cond]
   ·linarith only[hc,hL,hX,hi,hr,hs,b0,hG,fy,alt,cond]
   ·linarith only[hc,hL,hX,hi,ha,hs,b0,hG,dt,fy,alt,cond]
   ·linarith only[hc,hL,hX,hi,hr,hs,b0,hG,dt,fy,cond]
  rcases hcase with alt|alt<;>rcases parity with arg|⟨arg,argL⟩|arg
  ·linarith only[hc,hL,hX,hi,hr,hs,b0,hG,dt,fy,alt]
  ·linarith only[hc,hX,hi,hr,hs,b0,hG,fy,alt,arg,argL]
  ·linarith only[hc,hL,hX,hi,hr,hs,b0,hG,fy,alt,arg]
  ·linarith only[hc,hL,hX,hi,vn,ha,hs,b0,so,hG,fy,alt,arg]
  ·linarith only[hc,hX,en,hi,hs,b0,hw,rG,reH,fy,arg,argL]
  ·linarith only[hc,hL,hX,en,hi,hs,b0,hw,rG,reH,fy,arg]
 ·intro K r w G e v i a H c L xT yT b z q range b0 bi so src hz hG ke ww hv3 l0 x0 hN
  rcases q with ⟨_,hc,hL,hX,⟨en,eu⟩,hi,⟨vn,iv⟩,hr,ha,hK,hs,hv1,_,hp⟩
  simp only[Weight.localPrice]
  norm_num[Range43] at range
  have lo:64≤H:=by omega
  have up:H≤64:=by omega
  simp only[Near,dSpec47] at hN
  obtain ⟨M,hm,me,mx,large,rest,near⟩:=hN
  rcases hG with ge|⟨ge,gc⟩|⟨ge,gc⟩
  ·rcases near ge with ⟨mt,ny⟩|⟨mt,nl,nx,ny⟩|⟨mt,nl,nx,ny⟩|⟨nl,nx,ny⟩<;>rcases hm with mb|mb
   ·linarith only[hc,hi,vn,ha,hs,b0,ke,ww,me,mx,ge,mb,mt,ny]
   ·linarith only[hc,hi,hr,hs,b0,ke,me,mx,ge,mb,mt,ny]
   ·linarith only[hc,hi,hr,ha,hs,b0,ke,me,mx,ge,mb,nl,ny]
   ·linarith only[hc,hi,hr,hs,b0,ke,me,mx,ge,mb,mt,ny]
   ·linarith only[hc,hL,hX,hi,hr,ha,hs,b0,ke,me,mb,mt,ny]
   ·linarith only[hc,hi,hr,hs,b0,ke,me,mx,ge,mb,mt,ny]
   ·linarith only[hc,hL,hi,hr,ha,hs,b0,ke,me,mx,ge,mb,ny]
   ·linarith only[hc,hi,hr,hs,b0,ke,ge,nl,nx,ny]
  ·have ny:=rest (by omega)
   rcases hm with mb|mb<;>rcases le_or_gt M (4*G-H) with mG|mG
   ·linarith only[hc,hi,hr,ha,hs,b0,ke,l0,x0,ge,mb,ny,mG]
   ·obtain ⟨mL,mG⟩:=large mG
    linarith only[hc,hi,hr,ha,hs,b0,ke,l0,x0,me,ge,mb,ny]
   ·linarith only[hc,hL,hX,hr,hs,b0,ke,me,ge,mb,ny,mG]
   ·obtain ⟨mL,mG⟩:=large mG
    linarith only[hc,hi,hr,hs,b0,ke,me,mx,ge,gc,mb,ny]
  ·have ny:=rest (by omega)
   rcases hm with mb|mb<;>rcases le_or_gt M (4*G-H) with mG|mG
   ·linarith only[hL,hi,hr,ha,hs,b0,ke,l0,x0,ge,gc,mb,ny]
   ·obtain ⟨mL,mG⟩:=large mG
    linarith only[hc,hi,hr,ha,hs,b0,ke,l0,x0,ge,mb,ny,mG]
   ·linarith only[hL,hi,hr,hs,b0,ke,me,mx,gc,mb,ny,mG]
   ·obtain ⟨mL,mG⟩:=large mG
    linarith only[hi,hr,hs,b0,ke,l0,x0,me,ge,gc,mb,ny]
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
   ·linarith only[lo,hc,ha,hs,b0,qn,qh,wr,geq,ge,arg,ny,nl,nx]
   ·linarith only[lo,hc,hL,vn,ha,hs,b0,so,qn,qh,geq,ge,arg,ny,nx]
   ·linarith only[lo,hc,hX,vn,ha,hs,b0,so,qn,qh,geq,ge,arg,ny,nl]
   ·linarith only[lo,hc,hL,hX,vn,ha,hs,b0,so,qn,qh,geq,ge,arg,ny]
   ·linarith only[lo,hc,vn,ha,hs,b0,so,qn,qh,geq,ge,arg,ny,nl,nx]
   ·have choices:=numOpt50 ⟨en,eu⟩ hi ⟨vn,iv⟩ b0 bi ie vK
    have mc6:0≤3*r+3*e-6*v-138:=by
     clear * - choices up lo so wr geq k1 k2 hp ha ge arg
     rcases choices with a0|a0|a0|a0|a0<;>omega
    linarith only[hc,hL,hi,vn,ha,b0,so,up,qn,geq,k4,ge,arg,ny,nx,mc6]
   ·linarith only[lo,hc,hX,en,ha,hs,b0,qn,qh,geq,k2,ge,arg,ny,nl]
   ·rcases h7 ge arg with ⟨arg,ny⟩|arg
    ·have choices:=numOpt50 ⟨en,eu⟩ hi ⟨vn,iv⟩ b0 bi ie vK
     have mc1:0≤2*r-a+i-3*v-86:=by
      clear * - choices up lo so wr geq k1 k2 hp ha ge arg
      rcases choices with a0|a0|a0|a0|a0<;>omega
     have mc4:0≤3*r+e-a+i-5*v-130:=by
      clear * - choices up lo so wr geq k1 k2 hp ha ge arg
      rcases choices with a0|a0|a0|a0|a0<;>omega
     linarith only[hc,hL,hX,eu,vn,iv,b0,up,qh,geq,k3,ge,arg,ny,mc1,mc4]
    ·linarith only[lo,hc,hL,hX,en,ha,hs,b0,qn,qh,geq,k2,ge,arg,ny]
  ·have ny:=hmt (by omega)
   simp only[dSpec47] at ny
   rcases hmt2 ge with arg|⟨arg,nl⟩|arg
   ·linarith only[lo,hL,hX,en,vn,ha,b0,so,qn,qh,geq,k2,ny,ge,gc,arg]
   ·linarith only[lo,hX,en,vn,ha,hs,b0,so,qn,qh,k2,ny,ge,gc,arg,nl]
   ·linarith only[lo,hL,hX,en,ha,b0,qn,qh,geq,k2,k3,ny,ge,gc,arg]
  ·have ny:=hmt (by omega)
   simp only[dSpec47] at ny
   rcases hmt3 ge with ⟨_,arg|arg⟩|⟨arg,nl,nx⟩|arg
   ·linarith only[lo,hL,hX,en,vn,ha,hs,b0,so,qn,qh,geq,k2,ny,ge,gc]
   ·linarith only[lo,hL,hX,en,vn,ha,hs,b0,so,qn,qh,k2,ny,ge,gc,arg]
   ·linarith only[lo,en,vn,ha,hs,b0,so,qn,qh,k2,ny,ge,gc,arg,nl,nx]
   ·linarith only[lo,hL,hX,en,vn,ha,hs,b0,so,qn,qh,k2,ny,ge,gc,arg]
  ·have ny:=hmt (by omega)
   simp only[dSpec47] at ny
   linarith only[lo,hL,hX,en,vn,ha,hs,b0,so,qn,qh,geq,k2,ny,ge,gc]
end
section
theorem Point39.pePay52d2_64_64C:ValidD50 64 2 (dSpec47 2) ⟨221,285,178,115,487,41,1,9,0,0,580,574,0,578,1⟩ 3:=by
 constructor
 ·intro K r w e v i a H c L xT yT b z q range b0 bi so src hz hsp mod16 hw gap hn hv3 cost ρ qn qh
  have q52:=qh.2 (by decide)
  obtain ⟨qh,_⟩:=qh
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
  ·linarith only[hc,hi,vn,hs,re,qn,vrw,ct,l1,x1,y1]
  ·by_cases gain:0<8*K-4*w-34-31*i
   ·have pay:=q52 gain
    linarith only[lo,hc,hL,hX,vn,iv,hr,re,vrw,ct,y1,pay]
   ·linarith only[lo,hc,hL,hX,vn,iv,hr,qh,ze,vrw,ct,y1,gain]
  ·linarith only[lo,hc,hL,hX,eu,hi,vn,hs,re,qh,vrw,ct,y1]
  ·linarith only[lo,hc,hL,eu,hs,qh,ze,vre,vk,vw,ct,x1,y1]
  ·linarith only[lo,hc,hL,hX,eu,hs,b0,so,qh,vre,vk,vw,ct,y1]
  ·linarith only[lo,hc,hL,hX,eu,hK,hs,b0,so,qn,ze,vw,ct,y1]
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
   ·linarith only[hc,hL,hX,en,hi,hr,b0,so,va,hG,dt,fy,alt,cond]
   ·linarith only[hc,hL,hX,en,hi,hr,b0,so,ie,hG,fy,alt,cond]
   ·linarith only[hc,hL,hX,en,hi,hr,hs,b0,so,va,hG,dt,fy,alt]
   ·linarith only[hc,hL,hX,en,hi,hr,hs,b0,so,va,hG,dt,fy,alt]
  rcases hcase with alt|alt<;>rcases parity with arg|⟨arg,argL⟩|arg
  ·linarith only[hc,hL,hX,en,hi,hr,b0,so,ie,hG,fy,alt,arg]
  ·linarith only[hc,hX,en,hi,hr,b0,so,ie,hG,fy,alt,arg,argL]
  ·linarith only[hc,hL,hX,en,hi,hr,b0,so,ie,hG,residual,fy,alt]
  ·linarith only[hc,hL,hX,en,hi,hr,hs,b0,so,va,hG,fy,alt,arg]
  ·linarith only[hc,hX,en,hi,hs,b0,va,hG,residual,reH,fy,alt,arg,argL]
  ·linarith only[hc,hL,hX,en,hi,b0,va,ie,hG,residual,rG,fy,alt,arg]
 ·intro K r w G e v i a H c L xT yT b z q range b0 bi so src hz hG ke ww hv3 l0 x0 hN
  rcases q with ⟨_,hc,hL,hX,⟨en,eu⟩,hi,⟨vn,iv⟩,hr,ha,hK,hs,hv1,_,hp⟩
  simp only[Weight.localPrice]
  norm_num[Range43] at range
  have lo:64≤H:=by omega
  have up:H≤64:=by omega
  have va:v≤a:=by clear * - vn iv hi ha hv1; by_cases vv:v=1<;>omega
  have reV:e+2*v ≤ r:=by clear * - hr en eu hi vn iv hp hv3; by_cases vv:v=1<;>omega
  simp only[Near,dSpec47] at hN
  obtain ⟨M,hm,me,mx,large,rest,near⟩:=hN
  rcases hG with ge|⟨ge,gc⟩|⟨ge,gc⟩
  ·rcases near ge with ⟨mt,ny⟩|⟨mt,nl,nx,ny⟩|⟨mt,nl,nx,ny⟩|⟨nl,nx,ny⟩<;>rcases hm with mb|mb
   ·linarith only[hc,en,hi,hr,hs,b0,so,va,ww,me,mx,ge,mb,mt,ny]
   ·linarith only[hc,en,hi,hs,b0,so,ww,reV,me,mx,ge,mb,mt,ny]
   ·linarith only[hc,en,hi,hs,b0,so,va,ww,reV,me,mx,ge,mb,mt,ny]
   ·linarith only[hc,en,hi,hr,b0,so,ww,reV,me,mx,ge,mb,mt,ny]
   ·linarith only[hc,hL,hX,en,hi,hs,b0,so,va,ww,reV,ge,mb,mt,ny]
   ·linarith only[hc,hL,hX,en,hi,hr,b0,so,ww,reV,mx,mb,mt,ny]
   ·linarith only[hc,hL,hX,en,hi,hs,b0,so,va,ww,reV,mx,ge,mb,ny]
   ·linarith only[hc,en,hi,hs,b0,so,ww,reV,ge,nl,nx,ny]
  ·have ny:=rest (by omega)
   rcases hm with mb|mb<;>rcases le_or_gt M (4*G-H) with mG|mG
   ·linarith only[hc,hL,hX,en,hi,hs,b0,so,va,ww,reV,ge,gc,mb,ny]
   ·obtain ⟨mL,mG⟩:=large mG
    linarith only[hc,hL,hX,en,hi,hr,hs,b0,so,va,ww,ge,gc,mb,ny]
   ·linarith only[hc,hL,hX,en,hs,b0,so,ww,reV,ge,gc,mb,ny,mG]
   ·obtain ⟨mL,mG⟩:=large mG
    linarith only[hc,en,hi,hs,b0,so,ww,x0,reV,me,mx,ge,mb,ny]
  ·have ny:=rest (by omega)
   rcases hm with mb|mb<;>rcases le_or_gt M (4*G-H) with mG|mG
   ·linarith only[lo,hc,hL,hX,en,hi,hs,b0,so,va,ww,reV,ge,mb,ny]
   ·obtain ⟨mL,mG⟩:=large mG
    linarith only[hc,hL,hX,en,hi,hr,b0,so,va,ww,reV,ge,mb,ny,mG]
   ·linarith only[hc,hL,hX,en,hi,hs,b0,so,ww,reV,gc,mb,ny,mG]
   ·obtain ⟨mL,mG⟩:=large mG
    linarith only[hc,en,hi,hs,b0,so,ww,l0,x0,reV,ge,gc,mb,ny]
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
   ·linarith only[lo,hc,en,hs,b0,so,va,ie,qh,geq,k1,ge,arg,ny,nl,nx]
   ·linarith only[lo,hc,hL,en,hs,b0,so,va,ie,qh,geq,k1,ge,arg,ny,nx]
   ·linarith only[lo,hc,hX,en,vn,ha,hs,b0,so,qn,qh,geq,ge,arg,ny,nl]
   ·linarith only[lo,hc,hL,hX,en,vn,ha,hs,b0,so,qn,qh,geq,ge,arg,ny]
   ·have choices:=numOpt50 ⟨en,eu⟩ hi ⟨vn,iv⟩ b0 bi ie vK
    have mc1:0≤2*r-a+i-2*v-103:=by
     clear * - choices up lo so wr geq k1 k2 hp ha ge arg
     rcases choices with a0|a0|a0|a0|a0<;>omega
    have mc4:0≤3*r-e-a+3*i-2*v-155:=by
     clear * - choices up lo so wr geq k1 k2 hp ha ge arg
     rcases choices with a0|a0|a0|a0|a0<;>omega
    linarith only[hc,en,vn,b0,so,up,ie,qn,geq,ge,arg,ny,nl,nx,mc1,mc4]
   ·have choices:=numOpt50 ⟨en,eu⟩ hi ⟨vn,iv⟩ b0 bi ie vK
    have mc1:0≤2*r-a+i-3*v-90:=by
     clear * - choices up lo so wr geq k1 k2 hp ha ge arg
     rcases choices with a0|a0|a0|a0|a0<;>omega
    have mc4:0≤3*r+e-a+i-5*v-136:=by
     clear * - choices up lo so wr geq k1 k2 hp ha ge arg
     rcases choices with a0|a0|a0|a0|a0<;>omega
    linarith only[hc,hL,hi,vn,b0,up,qn,geq,k4,ge,arg,ny,nx,mc1,mc4]
   ·linarith only[lo,hc,hX,en,hi,b0,so,va,qh,geq,k1,k2,ge,arg,ny,nl]
   ·rcases h7 ge arg with ⟨arg,ny⟩|arg
    ·have choices:=numOpt50 ⟨en,eu⟩ hi ⟨vn,iv⟩ b0 bi ie vK
     have mc1:0≤2*r-a+i-3*v-86:=by
      clear * - choices up lo so wr geq k1 k2 hp ha ge arg
      rcases choices with a0|a0|a0|a0|a0<;>omega
     have mc4:0≤3*r+e-a+i-5*v-130:=by
      clear * - choices up lo so wr geq k1 k2 hp ha ge arg
      rcases choices with a0|a0|a0|a0|a0<;>omega
     linarith only[hc,hL,hX,en,hi,vn,up,qh,geq,k3,ge,arg,ny,mc1,mc4]
    ·linarith only[lo,hc,hL,hX,en,hi,b0,so,va,qh,geq,k1,k2,ge,arg,ny]
  ·have ny:=hmt (by omega)
   simp only[dSpec47] at ny
   rcases hmt2 ge with arg|⟨arg,nl⟩|arg
   ·linarith only[lo,hL,hX,en,hs,b0,so,va,ie,qn,qh,k2,ny,ge,gc,arg]
   ·linarith only[lo,hX,en,ha,hs,b0,so,va,qn,qh,k2,ny,ge,gc,arg,nl]
   ·linarith only[lo,hL,hX,en,hs,b0,so,va,ie,qn,qh,geq,k2,ny,ge,gc]
  ·have ny:=hmt (by omega)
   simp only[dSpec47] at ny
   rcases hmt3 ge with ⟨_,arg|arg⟩|⟨arg,nl,nx⟩|arg
   ·linarith only[lo,hL,hX,en,ha,hs,b0,so,va,qn,qh,k2,ny,ge,gc,arg]
   ·linarith only[lo,hL,hX,en,ha,b0,so,va,qn,qh,geq,k2,ny,ge,gc,arg]
   ·linarith only[en,hi,ha,b0,so,va,qn,k3,ny,ge,gc,arg,nl,nx]
   ·linarith only[lo,hL,hX,en,b0,so,va,qn,qh,geq,k1,k2,ny,ge,gc,arg]
  ·have ny:=hmt (by omega)
   simp only[dSpec47] at ny
   linarith only[lo,hL,hX,en,hs,b0,so,va,ie,qn,qh,geq,k2,ny,gc,gc2]
theorem Point39.pePay52d2_64_64L:ValidD50 64 2 (dSpec47 2) ⟨181,269,139,118,353,24,4,6,0,0,259,622,0,0,1⟩ 6:=by
 constructor
 ·intro K r w e v i a H c L xT yT b z q range b0 bi so src hz hsp mod16 hw gap hn hv3 cost ρ qn qh
  have q52:=qh.2 (by decide)
  obtain ⟨qh,_⟩:=qh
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
  ·linarith only[hc,hi,vn,hs,re,qn,vrw,ct,l1,x1,y1]
  ·by_cases gain:0<8*K-4*w-34-31*i
   ·have pay:=q52 gain
    linarith only[lo,hc,hL,hX,en,vn,iv,hr,vrw,ct,y1,pay]
   ·linarith only[lo,hc,hL,hX,en,vn,iv,hr,qh,vrw,ct,y1,gain]
  ·linarith only[lo,hc,hL,hX,en,hi,vn,hr,hs,qh,vrw,ct,y1]
  ·linarith only[lo,hc,hL,eu,hs,qn,qh,ze,vre,vw,ct,x1,y1]
  ·linarith only[lo,hc,hL,hX,eu,hs,re,qn,qh,vre,vw,ct,y1]
  ·linarith only[lo,hc,hL,hX,eu,hi,hK,b0,so,qn,qh,vw,ct,y1]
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
   ·linarith only[lo,hc,hL,hX,eu,hi,hs,b0,va,re,residual,reH,fy,alt,cond]
   ·linarith only[lo,hc,hL,hX,eu,hi,hs,b0,re,residual,reH,fy,alt,cond]
   ·linarith only[lo,hc,hL,hX,eu,hi,ha,hs,b0,so,residual,reH,dt,fy,cond]
   ·linarith only[lo,hc,hL,hX,eu,hi,hs,b0,re,residual,reH,dt,fy,cond]
  rcases hcase with alt|alt<;>rcases parity with arg|⟨arg,argL⟩|arg
  ·linarith only[lo,hc,hL,hX,eu,hi,hs,b0,re,residual,reH,dt,fy,alt]
  ·linarith only[lo,hc,hX,eu,hi,hs,b0,re,residual,reH,fy,alt,arg,argL]
  ·linarith only[lo,hc,hL,hX,eu,hi,hs,b0,re,residual,reH,fy,alt,arg]
  ·linarith only[lo,hc,hL,hX,eu,hi,vn,ha,hs,b0,residual,reH,fy,alt,arg]
  ·linarith only[lo,hc,hX,eu,hi,vn,hs,b0,residual,rG,reH,fy,arg,argL]
  ·linarith only[lo,hc,hL,hX,eu,hi,vn,hs,b0,residual,rG,reH,fy,arg]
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
  simp only[Near,dSpec47] at hN
  obtain ⟨M,hm,me,mx,large,rest,near⟩:=hN
  rcases hG with ge|⟨ge,gc⟩|⟨ge,gc⟩
  ·rcases near ge with ⟨mt,ny⟩|⟨mt,nl,nx,ny⟩|⟨mt,nl,nx,ny⟩|⟨nl,nx,ny⟩<;>rcases hm with mb|mb
   ·linarith only[lo,hc,eu,hi,ha,hs,va,ww,reV,me,mx,ge,mb,mt,ny]
   ·have nex:3*H+2*e≤2*r+4*i:=by
     obtain ⟨d,hd⟩:=hv3.1
     clear * - en eu hp hi vn iv ge mb mt hd
     by_cases iz:i=1<;>omega
    linarith only[lo,hc,eu,hi,hs,b0,so,ww,reV,me,mx,mb,mt,ny,nex]
   ·linarith only[lo,hc,eu,hi,hs,va,re,ww,reV,mx,ge,mb,mt,nl,ny]
   ·have nex:2*H+2*e≤2*r+4*i:=by
     obtain ⟨d,hd⟩:=hv3.1
     clear * - en eu hp hi vn iv ge mb mt hd
     by_cases iz:i=1<;>omega
    linarith only[lo,hc,eu,hi,hs,b0,so,ww,reV,mx,mb,mt,nl,ny,nex]
   ·linarith only[lo,hc,hL,hX,eu,hi,hs,va,re,ww,reV,ge,mb,mt,ny]
   ·linarith only[lo,hc,hL,eu,hi,hs,re,ww,reV,me,mx,mb,mt,ny]
   ·linarith only[lo,hc,hL,eu,hi,ha,hs,re,ww,reV,me,mx,ge,mb,ny]
   ·linarith only[hc,hi,vn,b0,so,re,ww,ge,nl,nx,ny,nk]
  ·have ny:=rest (by omega)
   rcases hm with mb|mb<;>rcases le_or_gt M (4*G-H) with mG|mG
   ·linarith only[lo,hc,hL,hX,eu,hi,ha,hs,va,ww,reV,ge,gc,mb,ny]
   ·obtain ⟨mL,mG⟩:=large mG
    linarith only[lo,hc,eu,hi,hs,re,ww,x0,reV,ge,gc,ny,mL,mG]
   ·linarith only[lo,hc,eu,hi,hs,ww,x0,reV,me,mx,ge,mb,ny,mG]
   ·obtain ⟨mL,mG⟩:=large mG
    linarith only[lo,hc,eu,hi,hs,re,ww,x0,reV,me,mx,ge,mb,ny]
  ·have ny:=rest (by omega)
   rcases hm with mb|mb<;>rcases le_or_gt M (4*G-H) with mG|mG
   ·linarith only[lo,hc,hL,hX,eu,hi,ha,hs,va,re,ww,ge,mb,ny]
   ·obtain ⟨mL,mG⟩:=large mG
    linarith only[lo,eu,hi,hs,re,ww,l0,x0,reV,ge,gc,ny,mL,mG]
   ·linarith only[lo,eu,hi,hs,re,ww,l0,x0,reV,ge,gc,mb,ny,mG]
   ·obtain ⟨mL,mG⟩:=large mG
    linarith only[lo,eu,hi,hs,re,ww,l0,x0,reV,me,ge,gc,mb,ny]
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
   ·linarith only[lo,hc,eu,ha,hs,b0,so,va,qn,qh,geq,ge,arg,ny,nl,nx]
   ·linarith only[lo,hc,hL,eu,vn,ha,hs,b0,so,qn,qh,geq,ge,arg,ny,nx]
   ·linarith only[lo,hc,hX,eu,vn,ha,b0,so,qn,qh,geq,k4,ge,arg,ny,nl]
   ·linarith only[lo,hc,hL,hX,eu,vn,hs,b0,so,qn,qh,geq,k4,ge,arg,ny]
   ·linarith only[lo,hc,eu,vn,hs,b0,so,qn,qh,geq,k4,ge,arg,ny,nl,nx]
   ·have choices:=numOpt50 ⟨en,eu⟩ hi ⟨vn,iv⟩ b0 bi ie vK
    have mc1:0≤2*r-a+i-3*v-90:=by
     clear * - choices up lo so wr geq k1 k2 hp ha ge arg
     rcases choices with a0|a0|a0|a0|a0<;>omega
    linarith only[hc,hL,eu,hi,vn,b0,so,up,qn,geq,k4,ge,arg,ny,nx,mc1]
   ·linarith only[lo,hc,hX,eu,ha,b0,so,va,qn,qh,geq,k2,ge,arg,ny,nl]
   ·rcases h7 ge arg with ⟨arg,ny⟩|arg
    ·have choices:=numOpt50 ⟨en,eu⟩ hi ⟨vn,iv⟩ b0 bi ie vK
     have mc1:0≤2*r-a+i-3*v-86:=by
      clear * - choices up lo so wr geq k1 k2 hp ha ge arg
      rcases choices with a0|a0|a0|a0|a0<;>omega
     have mc5:0≤4*r+2*e-a+i-7*v-174:=by
      clear * - choices up lo so wr geq k1 k2 hp ha ge arg
      rcases choices with a0|a0|a0|a0|a0<;>omega
     linarith only[hc,hL,hX,eu,hi,vn,up,qh,geq,k3,ge,arg,ny,mc1,mc5]
    ·linarith only[lo,hc,hL,hX,eu,b0,so,va,qn,qh,geq,k1,k2,ge,arg,ny]
  ·have ny:=hmt (by omega)
   simp only[dSpec47] at ny
   rcases hmt2 ge with arg|⟨arg,nl⟩|arg
   ·linarith only[lo,hL,hX,eu,vn,ha,hs,b0,so,qn,qh,k2,ny,ge,gc,arg]
   ·linarith only[lo,hX,eu,vn,ha,b0,qn,qh,geq,k2,k4,ny,ge,gc,arg,nl]
   ·linarith only[lo,hL,hX,eu,ha,b0,so,va,qn,qh,geq,k2,ny,ge,gc,arg]
  ·have ny:=hmt (by omega)
   simp only[dSpec47] at ny
   rcases hmt3 ge with ⟨_,arg|arg⟩|⟨arg,nl,nx⟩|arg
   ·linarith only[lo,hL,hX,eu,vn,ha,hs,b0,so,qn,qh,k2,ny,ge,gc,arg]
   ·linarith only[lo,hL,hX,eu,vn,ha,b0,qn,qh,geq,k2,k4,ny,ge,gc,arg]
   ·linarith only[lo,eu,hi,vn,ha,b0,qn,geq,k2,k3,k4,ny,gc,arg,nl,nx]
   ·linarith only[lo,hL,hX,eu,ha,hs,b0,so,qn,qh,geq,k2,ny,ge,gc,arg]
  ·have ny:=hmt (by omega)
   simp only[dSpec47] at ny
   linarith only[lo,hL,hX,eu,vn,ha,hs,b0,so,qn,qh,geq,k2,ny,gc,gc2]
