import ProximityPrize.SubmissionBinaryLower.Net4964BigK0
set_option Elab.async false
namespace ProximityPrize.SubmissionBinaryLower.B6430Wall1R.Point39
set_option maxHeartbeats 2900000
set_option maxRecDepth 5100
variable {K r w e v i a H G c L xT u ρ:ℤ}
theorem poleFacts51 (p:Point6435 K r w e v i a H G c L xT) (d:Reserve51 K r w a v i u ρ) :
  0≤u∧u≤1∧u+v≤1∧3*u≤a∧u≤K+i∧2*u≤r+i ∧
  v+3*u≤a∧e+u≤r+i:=by
 obtain ⟨_,_,_,_,he,hi,hv,hr,ha,hK,_,hv1,_,hp⟩:=p
 have va:v≤a:=by
  by_cases h:v=1
  ·have:=hv1 h;omega
  omega
 rcases d.pole with h|h<;>omega
theorem poleZero51 (p:Point6435 K r w e v i a H 0 c L xT) (d:Reserve51 K r w a v i u ρ)
  (src:i=1 → e=0) (hv3:v=1 → e=0∧2≤r∧w≤0∧(w<0 → 1-w≤ K)) :
  e+i≤1∧e+2*u+2*v≤r:=by
 obtain ⟨_,_,_,_,he,hi,hv,hr,_,_,_,_,_,hp⟩:=p
 have ui:e+i≤1:=by
  by_cases h:i=1
  ·have:=src h;omega
  omega
 by_cases h:v=1
 ·have:=hv3 h
  rcases d.pole with h|h<;>omega
 rcases d.pole with q|q<;>omega
theorem polePositive51 (d:Reserve51 K r w a v i u ρ) (hr:2≤r):
  5*(8*K-4*w-34-31*i)-40*r+66≤3*ρ:=by
 by_cases h:0<8*K-4*w-34-31*i
 ·exact d.large h
 have:=d.pos
 omega
theorem poleHeight51 (p:Point6435 K r w e v i a H 0 c L xT) (d:Reserve51 K r w a v i u ρ)
  (hw:w≤r+i) (tq:4*(K-r+w)=H) (high:64≤H) :
  10*H-60*w-104-155*i≤3*ρ:=by
 have:=p.hv
 by_cases h:0<8*K-4*w-34-31*i
 ·have:=d.large h;omega
 have:=d.pos
 omega
theorem poleLow51 (p:Point6435 K r w e v i a H 0 c L xT) (d:Reserve51 K r w a v i u ρ)
  (hw:w≤r+i) (vrw:e+2*v-i≤r-w) (ui:e+i≤1) (tq:4*(K-r+w)=H) (hh:H=32) :
  72-72*i≤ρ+20*w∧72-72*i+20*e≤ρ+20*r:=by
 have:=p.hv
 have:=p.hi
 have:=p.he
 have:=p.hr
 have:=d.pos
 by_cases h:0<8*K-4*w-34-31*i
 ·have:=d.large h;omega
 omega
end ProximityPrize.SubmissionBinaryLower.B6430Wall1R.Point39
namespace ProximityPrize.SubmissionBinaryLower.B6430Wall1R
set_option maxHeartbeats 11500000
set_option maxRecDepth 7200
open Point39
section
theorem Point39.validSphere51row16:Valid51 0 gSpec45 ⟨292821341,707180859,165428815,417859371,999999996,22616943,50503191,14839965,0,0,999999998,1000005512,541751164,0,19219251⟩ 27087602:=by
 constructor
 ·intro K r w e v i a H c L xT yT b z q range b0 bi so src hz hsp mod16 hw gap hn hv3 cost u ρ paid
  have qn50:=q
  have pd:=paid
  obtain ⟨uu,um,uv,ua,uk,ur,va0,ue⟩:=poleFacts51 q paid
  rcases q with ⟨hH,hc,hL,hX,⟨he0,he1a⟩,hi,⟨hv0,hv1a⟩,hr,ha,hK,hs,hv1,he1,hp⟩
  rcases paid with ⟨rp,rf,rb,rl,ru⟩
  simp only[Weight.localPrice]
  norm_num[Range43] at range
  have hh:512≤H:=by clear * - range;omega
  obtain ⟨vre,vrw,vk,vw⟩:=numZero50 qn50 hw gap hn hv3
  obtain ⟨ui,ue⟩:=poleZero51 qn50 pd src hv3
  unfold Point39.Zero45 at cost
  rcases cost with ⟨tq,tl,tx,ty⟩|⟨tq,ty⟩|⟨tq,ty⟩|⟨tq,ty⟩|⟨tq,ty⟩
  ·linarith only[hc,hi,hv0,bi,so,rp,vre,vrw,tq,tl,tx,ty,ue]
  ·have rf0:=poleHeight51 qn50 pd hw tq (by clear * - hh;omega)
   have rf1:1672-51*i≤ρ+20*w:=by clear * - hh hi hv0 hv1a rf0;omega
   have rf3:13*H+32-204*i≤4*ρ+80*w:=by clear * - range hi hv0 hv1a rf0 rf1;omega
   linarith only[hc,hL,hX,he0,hv0,bi,um,vrw,tq,ty,ui,ue,rf3,rf1]
  ·linarith only[hh,hc,hL,hX,hv1a,bi,rb,um,hw,vrw,tq,ty,ui,ue]
  ·linarith only[hh,hc,hL,hX,he0,bi,rb,um,hw,vrw,tq,ty,ui,ue]
  ·linarith only[hh,hc,hL,hX,he1a,bi,rp,uv,uk,vk,vw,tq,ty,ui]
 ·intro K r w G e v i a H c L xT yT b z q range b0 bi so src sv hz evenH hG hstep hw hcase parity hY u ρ paid
  have qn50:=q
  have pd:=paid
  obtain ⟨uu,um,uv,ua,uk,ur,va0,ue⟩:=poleFacts51 q paid
  rcases q with ⟨hH,hc,hL,hX,⟨he0,he1a⟩,hi,⟨hv0,hv1a⟩,hr,ha,hK,hs,hv1,he1,hp⟩
  rcases paid with ⟨rp,rf,rb,rl,ru⟩
  simp only[Weight.localPrice]
  norm_num[Range43] at range
  have hh:512≤H:=by clear * - range;omega
  obtain ⟨va,re,rG,rh⟩:=numFar50 qn50 b0 bi so evenH hG hw hcase
  have iv:i+v≤e:=by clear * - src sv hi hv0 hv1a he0;by_cases u0:i=1<;>by_cases v0:v=1<;>omega
  have rb2:=polePositive51 pd (by clear * - hH rh he0;omega)
  unfold Point39.Far45 at hY
  rcases hY with ⟨tq,ty⟩|⟨tq,ty⟩|⟨tq,tu,ty⟩|⟨tq,tu,ty⟩|⟨tq,ty⟩<;>rcases hcase with hcase|hcase
  ·linarith only[hh,hc,hL,hX,he1a,hv0,hv1a,bi,rp,rf,uu,uk,hG,ty,hcase]
  ·linarith only[hh,hc,hL,hX,he1a,hv0,hv1a,ha,bi,so,rp,hG,tq,ty,hcase,va0]
  ·linarith only[hh,hc,hL,hX,he1a,hv0,hv1a,bi,so,rp,um,hG,tq,ty,hcase]
  ·linarith only[hh,hc,hL,hX,he1a,hv0,hv1a,ha,bi,so,rp,hG,tq,ty,hcase,va0]
  ·have px: -9*H≤yT+L:=by clear * - hH hL tq ty parity;omega
   linarith only[hh,hc,hL,hX,he1a,hv0,bi,so,rp,um,hG,iv,ty,hcase,px]
  ·have px: -9*H≤yT+L:=by clear * - hH hL tq ty parity;omega
   linarith only[hh,hc,hL,hX,he1a,hi,bi,rp,uu,hw,re,rh,iv,hcase,va0,px]
  ·linarith only[hh,hc,hL,hX,he1a,bi,rf,um,uv,hG,hw,iv,tq,ty,hcase]
  ·linarith only[hh,hc,hL,hX,he1a,hi,hv1a,bi,rf,uu,hw,rh,tq,ty,hcase,va0]
  ·linarith only[hh,hc,hL,hX,he1a,hv1a,bi,rf,um,uv,hG,hw,tq,ty,hcase]
  ·linarith only[hh,hc,hL,hX,he1a,hi,hv1a,bi,rf,uu,hw,rh,tq,ty,hcase,va0]
 ·intro K r w G e v i a H c L xT yT b z q range b0 bi so src hz hG hkw hs3 hv3 hL0 hX0 hN u ρ paid
  have qn50:=q
  have pd:=paid
  obtain ⟨uu,um,uv,ua,uk,ur,va0,ue⟩:=poleFacts51 q paid
  rcases q with ⟨hH,hc,hL,hX,⟨he0,he1a⟩,hi,⟨hv0,hv1a⟩,hr,ha,hK,hs,hv1,he1,hp⟩
  rcases paid with ⟨rp,rf,rb,rl,ru⟩
  simp only[Weight.localPrice]
  norm_num[Range43] at range
  have hh:512≤H:=by clear * - range;omega
  simp only[Near,gSpec45] at hN
  obtain ⟨M,hM,hML,hMX,hhi,hY0,hY1⟩:=hN
  obtain ⟨vre,hir,hrv,hw1⟩:=numNear50 qn50 src hs3 hv3
  have iv:i+v≤e:=by have vx:=hv3.2;clear * - src vx hi hv0 hv1a he0;by_cases u0:i=1<;>by_cases v0:v=1<;>omega
  have ku:e+2*v≤K+i:=by clear * - hkw hs3 hp he0 he1a hv0 hi hv1a hrv hr;omega
  rcases hG with hg | ⟨hg,cg⟩ | ⟨hg,cg⟩
  ·rcases hY1 hg with ⟨tm,ty⟩|⟨tm,tl,tx,ty⟩|⟨tm,tl,tx,ty⟩|⟨tl,tx,ty⟩<;>rcases hM with hcase|hcase
   ·linarith only[hh,hc,he1a,hv0,hv1a,bi,so,rp,uu,hkw,hX0,hML,hg,tm,ty,hcase,va0]
   ·linarith only[hh,hc,he1a,hv0,bi,so,rp,um,hkw,iv,hML,hMX,hg,tm,ty,hcase]
   ·linarith only[hh,hc,he1a,hv0,hv1a,ha,bi,so,rp,hkw,hg,tm,tl,tx,ty,hcase,va0]
   ·linarith only[hh,hc,he1a,hv0,bi,so,rp,um,hkw,iv,hMX,hg,tm,tl,ty,hcase]
   ·linarith only[hh,hc,he1a,hv0,ha,bi,so,rp,hkw,iv,hML,hg,tm,tx,ty,hcase,va0]
   ·linarith only[hh,hc,he1a,hv0,bi,so,rp,um,hkw,iv,hML,hMX,hg,tm,ty,hcase]
   ·linarith only[hh,hc,he1a,hv0,ha,bi,rp,ua,hkw,vre,iv,hML,hMX,hg,ty,hcase,ku]
   ·linarith only[hh,hc,hv1a,bi,rp,um,uk,hkw,vre,hg,tl,tx,ty,ku,ue]
  ·have ty:=hY0 (by clear * - hH hg;omega)
   rcases hM with hcase|hcase
   ·linarith only[hh,he1a,hv0,hv1a,ha,bi,so,rp,ua,hkw,hL0,hX0,hML,hg,cg,ty,hcase]
   ·linarith only[hh,he1a,hv1a,bi,rp,um,hkw,hir,hML,hMX,hg,cg,ty,hcase,ku,ue]
  ·have ty:=hY0 (by clear * - hH hg;omega)
   rcases hM with hcase|hcase
   ·linarith only[hh,he1a,hv0,hv1a,bi,so,rp,uu,hkw,hL0,hX0,hML,hg,cg,ty,hcase,va0]
   ·linarith only[hh,he1a,hv1a,bi,rp,um,hkw,hir,hML,hMX,hg,cg,ty,hcase,ku,ue]
 ·intro K r w G e v i a H c L xT yT b z q range b0 bi so src sv hz hmc hw hwr h2r h5 hmt hmt2 hmt3 ht h7 u ρ paid
  have qn50:=q
  have pd:=paid
  obtain ⟨uu,um,uv,ua,uk,ur,va0,ue⟩:=poleFacts51 q paid
  rcases q with ⟨hH,hc,hL,hX,⟨he0,he1a⟩,hi,⟨hv0,hv1a⟩,hr,ha,hK,hs,hv1,he1,hp⟩
  rcases paid with ⟨rp,rf,rb,rl,ru⟩
  simp only[Weight.localPrice]
  norm_num[Range43] at range
  have hh:512≤H:=by clear * - range;omega
  simp only[Main,gSpec45] at hmt ht
  obtain ⟨hs0,hy,hya,py,hy3,ext,vv,sy,yi,iv⟩:=numMain50 qn50 b0 bi so src sv hwr h2r h5 (2*K-w+3*i-4*v-b) (3*r-2*G) rfl rfl
  have va:v≤a:=by clear * - va0 uu;omega
  rcases hmc with hg|⟨hg,cg⟩|⟨hg,cg⟩|⟨hg,cg,cg2⟩
  ·rcases ht hg with ⟨tq,tl,tx,ty⟩|⟨tq,tx,ty⟩|⟨tq,tl,ty⟩|⟨tq,ty⟩|⟨tq,tl,tx,ty⟩|⟨tq,tx,ty⟩|⟨tq,tl,ty,_⟩|⟨tq0,ty0⟩
   ·linarith only[tq,hg,hH,ha,so,hwr,h2r,hw,hv0,hv1a,b0]
   ·linarith only[tq,hg,hH,ha,so,hwr,h2r,hw,hv0,hv1a,b0]
   ·linarith only[hh,hc,hX,he1a,hv0,hv1a,b0,so,rp,hwr,ext,hg,tq,ty,tl,va0]
   ·linarith only[hh,hc,hL,hX,he1a,hv0,hv1a,b0,so,rp,hwr,ext,hg,tq,ty,va0]
   ·linarith only[hh,hc,he1a,hv0,hv1a,b0,so,rp,hwr,ext,hg,tq,ty,tl,tx,va0]
   ·linarith only[hh,hc,hL,he1a,hv0,hv1a,b0,so,rp,hwr,ext,hg,tq,ty,tx,va0]
   ·linarith only[hh,hc,hX,he1a,hv0,hv1a,bi,rf,hwr,h2r,hy3,hg,tq,ty,tl,va0]
   ·rcases h7 hg tq0 with ⟨tq,ty⟩|tq
    ·linarith only[hh,hc,hL,hX,he1a,hv0,hv1a,bi,rf,hwr,h2r,hy3,hg,tq,ty,va0]
    ·have ty:=ty0
     linarith only[hh,hc,hL,hX,he1a,hv0,hv1a,bi,rf,hwr,h2r,hy3,hg,tq,ty,va0]
  ·have ty:=hmt (by clear * - hg;omega)
   rcases hmt2 hg with limit|⟨limit,tl⟩|limit
   ·linarith only[hh,hL,hX,he1a,hv0,hv1a,b0,so,rp,hwr,ext,hg,cg,ty,va0,limit]
   ·linarith only[hh,hX,he1a,hv0,hv1a,b0,so,rp,hwr,ext,hg,cg,ty,va0,limit,tl]
   ·linarith only[hh,hL,hX,he1a,hv0,hv1a,bi,rf,hwr,h2r,hy3,hg,cg,ty,va0,limit]
  ·have ty:=hmt (by clear * - hH hg;omega)
   rcases hmt3 hg with ⟨_,limit|limit⟩|⟨limit,tl,tx⟩|limit
   ·linarith only[hh,hL,hX,he1a,hv0,hv1a,b0,so,rp,hwr,ext,hg,cg,ty,va0,limit]
   ·linarith only[hh,hL,hX,he1a,hv0,hv1a,b0,so,rp,hwr,ext,hg,cg,ty,va0,limit]
   ·linarith only[hh,he1a,hv0,hv1a,so,rp,hwr,hy3,ext,hg,cg,ty,va0,limit,tl,tx]
   ·linarith only[hh,hL,hX,he1a,hv0,hv1a,bi,rf,hwr,h2r,hy3,hg,cg,ty,va0,limit]
  ·have ty:=hmt (by clear * - hH hg;omega)
   linarith only[hh,hL,hX,he1a,hv0,hv1a,bi,rp,h2r,hy,hy3,ext,hg,cg,ty,va0]
end
section
theorem Point39.validSphere51row15:Valid51 1024 gSpec45 ⟨392929066,588005189,238694888,323505352,980934051,19719223,33854726,4289055,0,0,999999998,1000000512,81239716,1540785554,19468824⟩ 6748883:=by
 constructor
 ·intro K r w e v i a H c L xT yT b z q range b0 bi so src hz hsp mod16 hw gap hn hv3 cost u ρ paid
  have qn50:=q
  have pd:=paid
  obtain ⟨uu,um,uv,ua,uk,ur,va0,ue⟩:=poleFacts51 q paid
  rcases q with ⟨hH,hc,hL,hX,⟨he0,he1a⟩,hi,⟨hv0,hv1a⟩,hr,ha,hK,hs,hv1,he1,hp⟩
  rcases paid with ⟨rp,rf,rb,rl,ru⟩
  simp only[Weight.localPrice]
  norm_num[Range43] at range
  have hh:=range
  obtain ⟨vre,vrw,vk,vw⟩:=numZero50 qn50 hw gap hn hv3
  obtain ⟨ui,ue⟩:=poleZero51 qn50 pd src hv3
  unfold Point39.Zero45 at cost
  rcases cost with ⟨tq,tl,tx,ty⟩|⟨tq,ty⟩|⟨tq,ty⟩|⟨tq,ty⟩|⟨tq,ty⟩
  ·linarith only[hc,hi,hv0,hs,bi,rp,uu,vrw,tq,tl,tx,ty,ue]
  ·have rf0:=poleHeight51 qn50 pd hw tq (by clear * - hh;omega)
   have rf1:3379-52*i≤ρ+20*w:=by clear * - hh hi hv0 hv1a rf0;omega
   have aux0:0≤4*w-8*e-1365*v+39*i+ρ-2014:=by clear * - hi hv1a rl hh vrw rf tq hv3 he0;first | omega | lia
   have aux1:0≤12*w-5*e-677*v+47*i+ρ-2702:=by clear * - rf hv1a hv0 hi hp he1a he0 hv3 hh hw src vrw rl tq;first | omega | lia
   linarith only[hh,hc,hL,hX,hv0,hv1a,hr,bi,uu,vrw,tq,ty,ue,rf0]
  ·linarith only[hh,hc,hL,hX,he0,hv0,hr,bi,rb,vrw,tq,ty,ui,ue]
  ·linarith only[hh,hc,hL,hX,he0,hv0,hr,bi,rb,vrw,tq,ty,ui,ue]
  ·linarith only[hh,hc,hL,hX,he1a,bi,rp,uv,uk,vk,vw,tq,ty,ui]
 ·intro K r w G e v i a H c L xT yT b z q range b0 bi so src sv hz evenH hG hstep hw hcase parity hY u ρ paid
  have qn50:=q
  have pd:=paid
  obtain ⟨uu,um,uv,ua,uk,ur,va0,ue⟩:=poleFacts51 q paid
  rcases q with ⟨hH,hc,hL,hX,⟨he0,he1a⟩,hi,⟨hv0,hv1a⟩,hr,ha,hK,hs,hv1,he1,hp⟩
  rcases paid with ⟨rp,rf,rb,rl,ru⟩
  simp only[Weight.localPrice]
  norm_num[Range43] at range
  have hh:=range
  obtain ⟨va,re,rG,rh⟩:=numFar50 qn50 b0 bi so evenH hG hw hcase
  have iv:i+v≤e:=by clear * - src sv hi hv0 hv1a he0;by_cases u0:i=1<;>by_cases v0:v=1<;>omega
  have rb2:=polePositive51 pd (by clear * - hH rh he0;omega)
  unfold Point39.Far45 at hY
  rcases hY with ⟨tq,ty⟩|⟨tq,ty⟩|⟨tq,tu,ty⟩|⟨tq,tu,ty⟩|⟨tq,ty⟩<;>rcases hcase with hcase|hcase
  ·linarith only[hh,hc,hL,hX,hi,bi,so,rp,uu,uv,uk,hG,iv,ty,hcase]
  ·linarith only[hh,hc,hL,hX,he0,hi,hv0,b0,so,rp,uu,ua,hG,tq,ty,hcase]
  ·linarith only[hh,hc,hL,hX,he0,hv0,b0,so,rp,um,hG,iv,tq,ty,hcase]
  ·linarith only[hh,hc,hL,hX,he0,hi,hv0,b0,so,rp,uu,hG,tq,ty,hcase,va0]
  ·have px: -9*H≤yT+L:=by clear * - hH hL tq ty parity;omega
   linarith only[hh,hc,hL,hX,he0,hv0,b0,so,rp,um,hG,iv,ty,hcase,px]
  ·have px: -9*H≤yT+L:=by clear * - hH hL tq ty parity;omega
   linarith only[hh,hc,hL,hX,he0,hi,hv0,b0,rp,hG,hw,va,re,hcase,va0,px]
  ·linarith only[hh,hc,hL,hX,hi,bi,rf,uu,uv,hG,hw,iv,tq,ty,hcase]
  ·linarith only[hh,hc,hL,hX,he1a,hi,bi,rp,rf,uu,hw,iv,tq,ty,hcase,va0]
  ·linarith only[hh,hc,hL,hX,hi,bi,rf,uu,uv,hG,hw,iv,tq,ty,hcase]
  ·linarith only[hh,hc,hL,hX,he1a,hi,bi,rp,rf,uu,hw,iv,tq,ty,hcase,va0]
 ·intro K r w G e v i a H c L xT yT b z q range b0 bi so src hz hG hkw hs3 hv3 hL0 hX0 hN u ρ paid
  have qn50:=q
  have pd:=paid
  obtain ⟨uu,um,uv,ua,uk,ur,va0,ue⟩:=poleFacts51 q paid
  rcases q with ⟨hH,hc,hL,hX,⟨he0,he1a⟩,hi,⟨hv0,hv1a⟩,hr,ha,hK,hs,hv1,he1,hp⟩
  rcases paid with ⟨rp,rf,rb,rl,ru⟩
  simp only[Weight.localPrice]
  norm_num[Range43] at range
  have hh:=range
  simp only[Near,gSpec45] at hN
  obtain ⟨M,hM,hML,hMX,hhi,hY0,hY1⟩:=hN
  obtain ⟨vre,hir,hrv,hw1⟩:=numNear50 qn50 src hs3 hv3
  have iv:i+v≤e:=by have vx:=hv3.2;clear * - src vx hi hv0 hv1a he0;by_cases u0:i=1<;>by_cases v0:v=1<;>omega
  have ku:e+2*v≤K+i:=by clear * - hkw hs3 hp he0 he1a hv0 hi hv1a hrv hr;omega
  rcases hG with hg | ⟨hg,cg⟩ | ⟨hg,cg⟩
  ·rcases hY1 hg with ⟨tm,ty⟩|⟨tm,tl,tx,ty⟩|⟨tm,tl,tx,ty⟩|⟨tl,tx,ty⟩<;>rcases hM with hcase|hcase
   ·linarith only[hh,hc,he0,hi,hv0,b0,so,rp,uu,ua,hs3,hL0,hX0,hg,tm,ty,hcase]
   ·linarith only[hh,hc,he0,hv0,b0,so,rp,um,hs3,iv,hL0,hX0,hg,tm,ty,hcase]
   ·linarith only[hh,hc,he0,hi,hv0,b0,so,rp,uu,ua,hs3,hg,tm,tl,tx,ty,hcase]
   ·linarith only[hh,hc,he0,hv0,b0,so,rp,um,hs3,iv,hg,tm,tl,tx,ty,hcase]
   ·linarith only[hh,hc,he0,hi,hv0,b0,so,rp,uu,ua,hs3,hg,tm,tl,tx,ty,hcase]
   ·linarith only[hh,hc,he0,hv0,b0,so,rp,um,hs3,iv,hg,tm,tl,tx,ty,hcase]
   ·linarith only[hh,hc,he0,hi,hr,hs,bi,rp,uu,hs3,hML,hMX,hg,ty,hcase,ku,va0]
   ·linarith only[hh,hc,he0,hi,hr,hs,bi,rp,ur,hs3,hg,tl,tx,ty,ku]
  ·have ty:=hY0 (by clear * - hH hg;omega)
   rcases hM with hcase|hcase
   ·linarith only[hh,he0,hi,hv0,b0,so,rp,uu,hs3,hL0,hX0,hML,hg,cg,ty,hcase,va0]
   ·linarith only[hh,he0,hv0,hr,bi,rp,ur,hs3,iv,hML,hMX,hg,cg,ty,hcase,ku]
  ·have ty:=hY0 (by clear * - hH hg;omega)
   rcases hM with hcase|hcase
   ·linarith only[hh,he0,hi,hv0,b0,so,rp,uu,hs3,hL0,hX0,hML,hg,cg,ty,hcase,va0]
   ·linarith only[hh,he0,hv0,hr,bi,rp,ur,hs3,iv,hML,hMX,hg,cg,ty,hcase,ku]
 ·intro K r w G e v i a H c L xT yT b z q range b0 bi so src sv hz hmc hw hwr h2r h5 hmt hmt2 hmt3 ht h7 u ρ paid
  have qn50:=q
  have pd:=paid
  obtain ⟨uu,um,uv,ua,uk,ur,va0,ue⟩:=poleFacts51 q paid
  rcases q with ⟨hH,hc,hL,hX,⟨he0,he1a⟩,hi,⟨hv0,hv1a⟩,hr,ha,hK,hs,hv1,he1,hp⟩
  rcases paid with ⟨rp,rf,rb,rl,ru⟩
  simp only[Weight.localPrice]
  norm_num[Range43] at range
  have hh:=range
  simp only[Main,gSpec45] at hmt ht
  obtain ⟨hs0,hy,hya,py,hy3,ext,vv,sy,yi,iv⟩:=numMain50 qn50 b0 bi so src sv hwr h2r h5 (2*K-w+3*i-4*v-b) (3*r-2*G) rfl rfl
  have va:v≤a:=by clear * - va0 uu;omega
  rcases hmc with hg|⟨hg,cg⟩|⟨hg,cg⟩|⟨hg,cg,cg2⟩
  ·rcases ht hg with ⟨tq,tl,tx,ty⟩|⟨tq,tx,ty⟩|⟨tq,tl,ty⟩|⟨tq,ty⟩|⟨tq,tl,tx,ty⟩|⟨tq,tx,ty⟩|⟨tq,tl,ty,_⟩|⟨tq0,ty0⟩
   ·linarith only[tq,hg,hH,ha,so,hwr,h2r,hw,hv0,hv1a,b0]
   ·linarith only[tq,hg,hH,ha,so,hwr,h2r,hw,hv0,hv1a,b0]
   ·linarith only[hh,hc,hX,hv0,b0,so,rp,hw,hwr,ext,iv,hg,tq,ty,tl,va0]
   ·linarith only[hh,hc,hL,hX,he0,hv0,b0,so,rp,ua,hwr,ext,iv,hg,tq,ty]
   ·linarith only[hh,hc,he0,hv0,b0,so,rp,ua,hwr,ext,iv,hg,tq,ty,tl,tx]
   ·have aux0:0≤r+e-2*v-2*u-718:=by clear * - iv hp he0 ha hh uv tq va hg hi so b0 um ua hwr he1a hv0 ext;first | omega | lia
    linarith only[hh,hc,hL,hi,hv0,b0,so,rp,uu,hwr,ext,hg,tq,ty,tx,aux0]
   ·linarith only[hh,hc,hX,he0,hi,bi,rf,ua,hwr,h2r,hy3,iv,hg,tq,ty,tl]
   ·rcases h7 hg tq0 with ⟨tq,ty⟩|tq
    ·linarith only[hh,hc,hL,hX,he0,hi,bi,rf,ua,hwr,h2r,hy3,iv,hg,tq,ty]
    ·have ty:=ty0
     linarith only[hh,hc,hL,hX,he0,hi,bi,rf,ua,hwr,h2r,hy3,iv,hg,tq,ty]
  ·have ty:=hmt (by clear * - hg;omega)
   rcases hmt2 hg with limit|⟨limit,tl⟩|limit
   ·linarith only[hh,hL,hX,he0,hv0,b0,so,rp,ua,hwr,ext,iv,hg,cg,ty,limit]
   ·linarith only[hh,hX,he0,hv0,b0,so,rp,ua,hwr,ext,iv,hg,cg,ty,limit,tl]
   ·linarith only[hh,hL,hX,he0,hi,bi,rf,ua,hwr,h2r,hy3,iv,hg,cg,ty,limit]
  ·have ty:=hmt (by clear * - hH hg;omega)
   rcases hmt3 hg with ⟨_,limit|limit⟩|⟨limit,tl,tx⟩|limit
   ·linarith only[hh,hL,hX,he0,hv0,b0,so,rp,ua,hwr,ext,iv,hg,cg,ty,limit]
   ·linarith only[hh,hL,hX,he0,hv0,b0,so,rp,ua,hwr,ext,iv,hg,cg,ty,limit]
   ·linarith only[hh,he0,hi,hv0,b0,so,rp,h2r,hy,ext,hg,cg,ty,va0,tl,tx]
   ·linarith only[hh,hL,hX,he0,hi,bi,rf,ua,hwr,h2r,hy3,iv,hg,cg,ty,limit]
  ·have ty:=hmt (by clear * - hH hg;omega)
   linarith only[hh,hL,hX,he0,hi,hv0,b0,so,rp,ua,h2r,hy,ext,hg,cg,ty]
end
section
theorem Point39.validSphere51row9:Valid51 256 gSpec45 ⟨338981115,489424511,208927762,266507529,828405422,18067407,26981807,2575637,0,0,999999998,943827473,167892437,1090337013,16761502⟩ 4641274:=by
 constructor
 ·intro K r w e v i a H c L xT yT b z q range b0 bi so src hz hsp mod16 hw gap hn hv3 cost u ρ paid
  have qn50:=q
  have pd:=paid
  obtain ⟨uu,um,uv,ua,uk,ur,va0,ue⟩:=poleFacts51 q paid
  rcases q with ⟨hH,hc,hL,hX,⟨he0,he1a⟩,hi,⟨hv0,hv1a⟩,hr,ha,hK,hs,hv1,he1,hp⟩
  rcases paid with ⟨rp,rf,rb,rl,ru⟩
  simp only[Weight.localPrice]
  norm_num[Range43] at range
  have hh:=range
  obtain ⟨vre,vrw,vk,vw⟩:=numZero50 qn50 hw gap hn hv3
  obtain ⟨ui,ue⟩:=poleZero51 qn50 pd src hv3
  unfold Point39.Zero45 at cost
  rcases cost with ⟨tq,tl,tx,ty⟩|⟨tq,ty⟩|⟨tq,ty⟩|⟨tq,ty⟩|⟨tq,ty⟩
  ·linarith only[hc,hi,hv0,hs,bi,rp,uu,vrw,tq,tl,tx,ty,ue]
  ·have rf0:=poleHeight51 qn50 pd hw tq (by clear * - hh;omega)
   have rf1:819-52*i≤ρ+20*w:=by clear * - hh hi hv0 hv1a rf0;omega
   linarith only[hh,hc,hL,hX,he0,hv0,hr,bi,vrw,tq,ty,ui,ue,rf0]
  ·linarith only[hh,hc,hL,hX,he0,hv0,hr,bi,rb,vrw,tq,ty,ui,ue]
  ·linarith only[hh,hc,hL,hX,he0,hv0,hr,bi,rb,vrw,tq,ty,ui,ue]
  ·linarith only[hh,hc,hL,hX,he1a,bi,rp,uv,uk,vk,vw,tq,ty,ui]
 ·intro K r w G e v i a H c L xT yT b z q range b0 bi so src sv hz evenH hG hstep hw hcase parity hY u ρ paid
  have qn50:=q
  have pd:=paid
  obtain ⟨uu,um,uv,ua,uk,ur,va0,ue⟩:=poleFacts51 q paid
  rcases q with ⟨hH,hc,hL,hX,⟨he0,he1a⟩,hi,⟨hv0,hv1a⟩,hr,ha,hK,hs,hv1,he1,hp⟩
  rcases paid with ⟨rp,rf,rb,rl,ru⟩
  simp only[Weight.localPrice]
  norm_num[Range43] at range
  have hh:=range
  obtain ⟨va,re,rG,rh⟩:=numFar50 qn50 b0 bi so evenH hG hw hcase
  have iv:i+v≤e:=by clear * - src sv hi hv0 hv1a he0;by_cases u0:i=1<;>by_cases v0:v=1<;>omega
  have rb2:=polePositive51 pd (by clear * - hH rh he0;omega)
  unfold Point39.Far45 at hY
  rcases hY with ⟨tq,ty⟩|⟨tq,ty⟩|⟨tq,tu,ty⟩|⟨tq,tu,ty⟩|⟨tq,ty⟩<;>rcases hcase with hcase|hcase
  ·linarith only[hh,hc,hL,hX,hi,hK,bi,so,rp,uu,uv,hG,iv,ty,hcase]
  ·linarith only[hh,hc,hL,hX,he0,hi,hv0,b0,so,rp,hG,va,tq,ty,hcase,va0]
  ·linarith only[hh,hc,hL,hX,hi,b0,so,rp,um,uv,hG,iv,tq,ty,hcase]
  ·linarith only[hh,hc,hL,hX,he0,hi,hv0,b0,so,rp,hG,va,tq,ty,hcase,va0]
  ·have px: -9*H≤yT+L:=by clear * - hH hL tq ty parity;omega
   linarith only[hh,hc,hL,hX,hi,b0,so,rp,um,uv,hG,iv,ty,hcase,px]
  ·have px: -9*H≤yT+L:=by clear * - hH hL tq ty parity;omega
   linarith only[hh,hc,hL,hX,he0,hi,b0,rp,uu,hG,hw,re,iv,hcase,va0,px]
  ·linarith only[hh,hc,hL,hX,hi,hv1a,bi,rf,uv,hG,hw,iv,tq,ty,hcase]
  ·linarith only[hh,hc,hL,hX,hi,hv1a,bi,rp,rf,hw,va,iv,tq,ty,hcase,va0]
  ·linarith only[hh,hc,hL,hX,hi,hv1a,bi,rf,uv,hG,hw,iv,tq,ty,hcase]
  ·linarith only[hh,hc,hL,hX,hi,hv1a,bi,rp,rf,uu,hw,iv,tq,ty,hcase,va0]
 ·intro K r w G e v i a H c L xT yT b z q range b0 bi so src hz hG hkw hs3 hv3 hL0 hX0 hN u ρ paid
  have qn50:=q
  have pd:=paid
  obtain ⟨uu,um,uv,ua,uk,ur,va0,ue⟩:=poleFacts51 q paid
  rcases q with ⟨hH,hc,hL,hX,⟨he0,he1a⟩,hi,⟨hv0,hv1a⟩,hr,ha,hK,hs,hv1,he1,hp⟩
  rcases paid with ⟨rp,rf,rb,rl,ru⟩
  simp only[Weight.localPrice]
  norm_num[Range43] at range
  have hh:=range
  simp only[Near,gSpec45] at hN
  obtain ⟨M,hM,hML,hMX,hhi,hY0,hY1⟩:=hN
  obtain ⟨vre,hir,hrv,hw1⟩:=numNear50 qn50 src hs3 hv3
  have iv:i+v≤e:=by have vx:=hv3.2;clear * - src vx hi hv0 hv1a he0;by_cases u0:i=1<;>by_cases v0:v=1<;>omega
  have ku:e+2*v≤K+i:=by clear * - hkw hs3 hp he0 he1a hv0 hi hv1a hrv hr;omega
  rcases hG with hg | ⟨hg,cg⟩ | ⟨hg,cg⟩
  ·rcases hY1 hg with ⟨tm,ty⟩|⟨tm,tl,tx,ty⟩|⟨tm,tl,tx,ty⟩|⟨tl,tx,ty⟩<;>rcases hM with hcase|hcase
   ·linarith only[hh,hc,he0,hi,hv0,b0,so,rp,uu,hs3,hL0,hX0,hg,tm,ty,hcase,va0]
   ·linarith only[hh,hc,he0,b0,so,rp,um,uv,hkw,iv,hL0,hX0,hg,tm,ty,hcase]
   ·linarith only[hh,hc,he0,hi,hv0,b0,so,rp,uu,hs3,hg,tm,tl,tx,ty,hcase,va0]
   ·linarith only[hh,hc,he0,b0,so,rp,um,uv,hkw,iv,hg,tm,tl,tx,ty,hcase]
   ·linarith only[hh,hc,he0,hi,hv0,b0,so,rp,uu,hs3,hg,tm,tl,tx,ty,hcase,va0]
   ·linarith only[hh,hc,he0,b0,so,rp,um,uv,hkw,iv,hg,tm,tl,tx,ty,hcase]
   ·linarith only[hh,hc,he0,hi,hv0,hr,bi,rp,uu,hs3,hML,hMX,hg,ty,hcase,ku,va0]
   ·linarith only[hh,hc,he0,hi,hr,b0,so,rp,ur,hkw,hrv,hg,tl,tx,ty]
  ·have ty:=hY0 (by clear * - hH hg;omega)
   rcases hM with hcase|hcase
   ·linarith only[hh,he0,hi,hv0,b0,so,rp,uu,hs3,hL0,hX0,hML,hg,cg,ty,hcase,va0]
   ·linarith only[hh,hi,hr,b0,so,rp,ur,hkw,iv,hML,hMX,hg,cg,ty,hcase,ku]
  ·have ty:=hY0 (by clear * - hH hg;omega)
   rcases hM with hcase|hcase
   ·linarith only[hh,he0,hi,hv0,b0,so,rp,uu,hs3,hL0,hX0,hML,hg,cg,ty,hcase,va0]
   ·linarith only[hh,hi,hr,b0,so,rp,ur,hkw,iv,hML,hMX,hg,cg,ty,hcase,ku]
 ·intro K r w G e v i a H c L xT yT b z q range b0 bi so src sv hz hmc hw hwr h2r h5 hmt hmt2 hmt3 ht h7 u ρ paid
  have qn50:=q
  have pd:=paid
  obtain ⟨uu,um,uv,ua,uk,ur,va0,ue⟩:=poleFacts51 q paid
  rcases q with ⟨hH,hc,hL,hX,⟨he0,he1a⟩,hi,⟨hv0,hv1a⟩,hr,ha,hK,hs,hv1,he1,hp⟩
  rcases paid with ⟨rp,rf,rb,rl,ru⟩
  simp only[Weight.localPrice]
  norm_num[Range43] at range
  have hh:=range
  simp only[Main,gSpec45] at hmt ht
  obtain ⟨hs0,hy,hya,py,hy3,ext,vv,sy,yi,iv⟩:=numMain50 qn50 b0 bi so src sv hwr h2r h5 (2*K-w+3*i-4*v-b) (3*r-2*G) rfl rfl
  have va:v≤a:=by clear * - va0 uu;omega
  rcases hmc with hg|⟨hg,cg⟩|⟨hg,cg⟩|⟨hg,cg,cg2⟩
  ·rcases ht hg with ⟨tq,tl,tx,ty⟩|⟨tq,tx,ty⟩|⟨tq,tl,ty⟩|⟨tq,ty⟩|⟨tq,tl,tx,ty⟩|⟨tq,tx,ty⟩|⟨tq,tl,ty,_⟩|⟨tq0,ty0⟩
   ·linarith only[tq,hg,hH,ha,so,hwr,h2r,hw,hv0,hv1a,b0]
   ·linarith only[tq,hg,hH,ha,so,hwr,h2r,hw,hv0,hv1a,b0]
   ·linarith only[hh,hc,hX,hv0,b0,so,rp,uu,ua,hw,hwr,iv,hg,tq,ty,tl]
   ·have aux0:0≤r+e-2*v-2*u-232:=by clear * - um tq ru hv0 va he0 iv hv1a ua uv ext hh src he1a hi hg b0 ha hwr hp so;first | omega | lia
    linarith only[hh,hc,hL,hX,hi,hv0,b0,so,rp,uu,hwr,ext,hg,tq,ty,aux0]
   ·linarith only[hh,hc,he0,hv0,b0,so,rp,uu,ua,hwr,ext,hg,tq,ty,tl,tx]
   ·have aux0:0≤K-2*v+i-167:=by clear * - b0 hh hg he1a hwr ext iv tq so;first | omega | lia
    have aux1:0≤r-e+2*i-180:=by clear * - ext ha ua hwr b0 hg hv0 so hi hp uu he1a tq hh;first | omega | lia
    have aux2:0≤r+e-2*v-2*u-180:=by clear * - so ext b0 ua hg uv um tq hi iv hp he0 hwr hh;first | omega | lia
    linarith only[hh,hc,hL,he0,hv0,bi,rp,uu,hg,tq,ty,tx,aux0,aux1,aux2]
   ·have aux0:0≤K-3*v+i-214:=by clear * - hg hy3 hi h2r iv va hv1 tq hh hwr he1a;first | omega | lia
    have aux1:0≤r+e-2*v-2*u-172:=by clear * - uv ha hwr iv ua hg h2r hv0 hi he1a hp hy3 um ru he0 va hh;first | omega | lia
    linarith only[hh,hc,hX,he1a,hi,hv0,bi,rf,uu,hg,tq,ty,tl,aux0,aux1]
   ·rcases h7 hg tq0 with ⟨tq,ty⟩|tq
    ·have aux0:0≤K-3*v+i-278:=by clear * - hh hg hi hy3 h2r hv1 hwr iv he1a tq va;first | omega | lia
     have aux1:0≤r+e-2*v-2*u-172:=by clear * - hy3 um va ua hp ha ru hv0 hwr hi h2r iv uv he1a he0 hg hh;first | omega | lia
     linarith only[hh,hc,hL,hX,he1a,hi,hv0,bi,rf,uu,hg,tq,ty,aux0,aux1]
    ·have ty:=ty0
     linarith only[hh,hc,hL,hX,hi,bi,rf,uv,hwr,h2r,hy3,iv,hg,tq,ty,va0]
  ·have ty:=hmt (by clear * - hg;omega)
   rcases hmt2 hg with limit|⟨limit,tl⟩|limit
   ·linarith only[hh,hL,hX,he0,hv0,b0,so,rp,uu,ua,hwr,ext,hg,cg,ty,limit]
   ·linarith only[hh,hX,he0,hv0,b0,so,rp,uu,ua,hwr,ext,hg,cg,ty,limit,tl]
   ·have aux0:0≤K-2*v+i-363:=by clear * - hh uv uu hv1 hy3 iv hi hwr h2r limit hg;first | omega | lia
    have aux1:0≤r+e-2*v-2*u-342:=by clear * - um hwr ha h2r ru hi uv hp hy3 h5 he0 hg ua hh iv;first | omega | lia
    linarith only[hh,hL,hX,he0,hi,hv0,bi,rf,uu,hwr,hy3,hg,cg,ty,aux0,aux1]
  ·have ty:=hmt (by clear * - hH hg;omega)
   rcases hmt3 hg with ⟨_,limit|limit⟩|⟨limit,tl,tx⟩|limit
   ·linarith only[hh,hL,hX,he0,hv0,b0,so,rp,uu,ua,hwr,ext,hg,cg,ty,limit]
   ·linarith only[hh,hL,hX,he0,hv0,b0,so,rp,uu,ua,hwr,ext,hg,cg,ty,limit]
   ·linarith only[hh,he0,hi,b0,so,rp,h2r,hy,hy3,ext,hg,cg,ty,va0,tl,tx]
   ·linarith only[hh,hL,hX,hi,bi,rf,uv,hwr,h2r,hy3,iv,hg,cg,ty,va0,limit]
  ·have ty:=hmt (by clear * - hH hg;omega)
   linarith only[hh,hL,hX,he0,hi,hv0,b0,so,rp,ua,h2r,hy,ext,hg,cg,ty]
end
section
theorem Point39.validSphere51row3:Valid51 64 gSpec45 ⟨302648490,429768625,191278992,233284613,732416911,23628138,22981039,1597035,0,47593980,958761190,1000000512,217479787,958761192,15174387⟩ 4008238:=by
 constructor
 ·intro K r w e v i a H c L xT yT b z q range b0 bi so src hz hsp mod16 hw gap hn hv3 cost u ρ paid
  have qn50:=q
  have pd:=paid
  obtain ⟨uu,um,uv,ua,uk,ur,va0,ue⟩:=poleFacts51 q paid
  rcases q with ⟨hH,hc,hL,hX,⟨he0,he1a⟩,hi,⟨hv0,hv1a⟩,hr,ha,hK,hs,hv1,he1,hp⟩
  rcases paid with ⟨rp,rf,rb,rl,ru⟩
  simp only[Weight.localPrice]
  norm_num[Range43] at range
  have hh:=range
  obtain ⟨vre,vrw,vk,vw⟩:=numZero50 qn50 hw gap hn hv3
  obtain ⟨ui,ue⟩:=poleZero51 qn50 pd src hv3
  unfold Point39.Zero45 at cost
  rcases cost with ⟨tq,tl,tx,ty⟩|⟨tq,ty⟩|⟨tq,ty⟩|⟨tq,ty⟩|⟨tq,ty⟩
  ·linarith only[hc,hi,hv0,hs,bi,hz,rp,uu,vrw,tq,tl,tx,ty,ue]
  ·have rf0:=poleHeight51 qn50 pd hw tq (by clear * - hh;omega)
   have rf1:179-52*i≤ρ+20*w:=by clear * - hh hi hv0 hv1a rf0;omega
   linarith only[hh,hc,hL,hX,he0,hv0,bi,hz,uu,ur,vrw,tq,ty,ue,rf1]
  ·linarith only[hh,hc,hL,hX,hi,hv0,bi,hz,rb,uu,ur,vrw,tq,ty,ue]
  ·linarith only[hh,hc,hL,hX,hi,hv0,hr,bi,hz,rb,vre,vrw,tq,ty,ue]
  ·linarith only[hh,hc,hL,hX,he1a,hi,bi,hz,rp,uv,uk,vk,vw,tq,ty]
 ·intro K r w G e v i a H c L xT yT b z q range b0 bi so src sv hz evenH hG hstep hw hcase parity hY u ρ paid
  have qn50:=q
  have pd:=paid
  obtain ⟨uu,um,uv,ua,uk,ur,va0,ue⟩:=poleFacts51 q paid
  rcases q with ⟨hH,hc,hL,hX,⟨he0,he1a⟩,hi,⟨hv0,hv1a⟩,hr,ha,hK,hs,hv1,he1,hp⟩
  rcases paid with ⟨rp,rf,rb,rl,ru⟩
  simp only[Weight.localPrice]
  norm_num[Range43] at range
  have hh:=range
  obtain ⟨va,re,rG,rh⟩:=numFar50 qn50 b0 bi so evenH hG hw hcase
  have iv:i+v≤e:=by clear * - src sv hi hv0 hv1a he0;by_cases u0:i=1<;>by_cases v0:v=1<;>omega
  have rb2:=polePositive51 pd (by clear * - hH rh he0;omega)
  unfold Point39.Far45 at hY
  rcases hY with ⟨tq,ty⟩|⟨tq,ty⟩|⟨tq,tu,ty⟩|⟨tq,tu,ty⟩|⟨tq,ty⟩<;>rcases hcase with hcase|hcase
  ·linarith only[hh,hc,hL,hX,hi,bi,so,hz,rp,uu,uv,uk,hG,iv,ty,hcase]
  ·linarith only[hh,hc,hL,hX,he0,hi,hv0,b0,so,hz,rp,hG,va,tq,ty,hcase,va0]
  ·linarith only[hh,hc,hL,hX,he0,hi,bi,so,hz,rp,uv,hG,iv,tq,ty,hcase]
  ·have aux0:0≤K+e-2*v+i-30:=by clear * - ha hv0 hh so he0 iv b0 hG hp hcase hi tq;first | omega | lia
   linarith only[hh,hc,hL,hX,he1a,hi,hv0,bi,hz,rp,hG,va,tq,ty,hcase,va0,aux0]
  ·have px: -9*H≤yT+L:=by clear * - hH hL tq ty parity;omega
   linarith only[hh,hc,hL,hX,hi,bi,so,hz,rp,um,uv,hG,iv,ty,hcase,px]
  ·have px: -9*H≤yT+L:=by clear * - hH hL tq ty parity;omega
   linarith only[hh,hc,hL,hX,he0,hi,bi,so,hz,rp,hG,hw,va,iv,hcase,va0,px]
  ·linarith only[hh,hc,hL,hX,hi,hv1a,bi,hz,rf,uv,hG,hw,iv,tq,ty,hcase]
  ·linarith only[hh,hc,hL,hX,hi,hv1a,bi,hz,rp,rf,hw,va,iv,tq,ty,hcase,va0]
  ·linarith only[hh,hc,hL,hX,hi,hv1a,bi,hz,rf,uv,hG,hw,iv,tq,ty,hcase]
  ·linarith only[hh,hc,hL,hX,hi,hv1a,bi,hz,rp,rf,uu,hw,iv,tq,ty,hcase,va0]
 ·intro K r w G e v i a H c L xT yT b z q range b0 bi so src hz hG hkw hs3 hv3 hL0 hX0 hN u ρ paid
  have qn50:=q
  have pd:=paid
  obtain ⟨uu,um,uv,ua,uk,ur,va0,ue⟩:=poleFacts51 q paid
  rcases q with ⟨hH,hc,hL,hX,⟨he0,he1a⟩,hi,⟨hv0,hv1a⟩,hr,ha,hK,hs,hv1,he1,hp⟩
  rcases paid with ⟨rp,rf,rb,rl,ru⟩
  simp only[Weight.localPrice]
  norm_num[Range43] at range
  have hh:=range
  simp only[Near,gSpec45] at hN
  obtain ⟨M,hM,hML,hMX,hhi,hY0,hY1⟩:=hN
  obtain ⟨vre,hir,hrv,hw1⟩:=numNear50 qn50 src hs3 hv3
  have iv:i+v≤e:=by have vx:=hv3.2;clear * - src vx hi hv0 hv1a he0;by_cases u0:i=1<;>by_cases v0:v=1<;>omega
  have ku:e+2*v≤K+i:=by clear * - hkw hs3 hp he0 he1a hv0 hi hv1a hrv hr;omega
  rcases hG with hg | ⟨hg,cg⟩ | ⟨hg,cg⟩
  ·rcases hY1 hg with ⟨tm,ty⟩|⟨tm,tl,tx,ty⟩|⟨tm,tl,tx,ty⟩|⟨tl,tx,ty⟩<;>rcases hM with hcase|hcase
   ·linarith only[hh,hc,he0,hi,hv0,bi,so,hz,rp,uu,hs3,hL0,hX0,hg,tm,ty,hcase,va0]
   ·linarith only[hh,hc,he0,hi,bi,so,hz,rp,uv,hs3,iv,hL0,hX0,hg,tm,ty,hcase]
   ·linarith only[hh,hc,he0,hi,hv0,bi,so,hz,rp,uu,hs3,hg,tm,tl,tx,ty,hcase,va0]
   ·linarith only[hh,hc,he0,hi,bi,so,hz,rp,uv,hs3,iv,hg,tm,tl,tx,ty,hcase]
   ·linarith only[hh,hc,he0,hi,hv0,bi,so,hz,rp,uu,hs3,hg,tm,tl,tx,ty,hcase,va0]
   ·linarith only[hh,hc,he0,hi,bi,so,hz,rp,uv,hs3,iv,hg,tm,tl,tx,ty,hcase]
   ·linarith only[hh,hc,he0,hi,hr,bi,so,hz,rp,uu,hs3,hrv,hML,hMX,hg,ty,hcase,va0]
   ·linarith only[hh,hc,he0,hi,hr,bi,so,hz,rp,ur,hs3,hrv,hg,tl,tx,ty]
  ·have ty:=hY0 (by clear * - hH hg;omega)
   rcases hM with hcase|hcase
   ·linarith only[hh,he0,hi,hv0,bi,so,hz,rp,uu,hs3,hL0,hX0,hML,hg,cg,ty,hcase,va0]
   ·linarith only[hh,he0,hi,hr,bi,so,hz,rp,ur,hkw,hrv,hML,hMX,hg,cg,ty,hcase]
  ·have ty:=hY0 (by clear * - hH hg;omega)
   rcases hM with hcase|hcase
   ·linarith only[hh,he0,hi,hv0,bi,so,hz,rp,uu,hs3,hL0,hX0,hML,hg,cg,ty,hcase,va0]
   ·linarith only[hh,he0,hi,hr,bi,so,hz,rp,ur,hkw,hrv,hML,hMX,hg,cg,ty,hcase]
 ·intro K r w G e v i a H c L xT yT b z q range b0 bi so src sv hz hmc hw hwr h2r h5 hmt hmt2 hmt3 ht h7 u ρ paid
  have qn50:=q
  have pd:=paid
  obtain ⟨uu,um,uv,ua,uk,ur,va0,ue⟩:=poleFacts51 q paid
  rcases q with ⟨hH,hc,hL,hX,⟨he0,he1a⟩,hi,⟨hv0,hv1a⟩,hr,ha,hK,hs,hv1,he1,hp⟩
  rcases paid with ⟨rp,rf,rb,rl,ru⟩
  simp only[Weight.localPrice]
  norm_num[Range43] at range
  have hh:=range
  simp only[Main,gSpec45] at hmt ht
  obtain ⟨hs0,hy,hya,py,hy3,ext,vv,sy,yi,iv⟩:=numMain50 qn50 b0 bi so src sv hwr h2r h5 (2*K-w+3*i-4*v-b) (3*r-2*G) rfl rfl
  have va:v≤a:=by clear * - va0 uu;omega
  rcases hmc with hg|⟨hg,cg⟩|⟨hg,cg⟩|⟨hg,cg,cg2⟩
  ·rcases ht hg with ⟨tq,tl,tx,ty⟩|⟨tq,tx,ty⟩|⟨tq,tl,ty⟩|⟨tq,ty⟩|⟨tq,tl,tx,ty⟩|⟨tq,tx,ty⟩|⟨tq,tl,ty,_⟩|⟨tq0,ty0⟩
   ·linarith only[tq,hg,hH,ha,so,hwr,h2r,hw,hv0,hv1a,b0]
   ·linarith only[tq,hg,hH,ha,so,hwr,h2r,hw,hv0,hv1a,b0]
   ·linarith only[hh,hc,hX,hv0,b0,so,hz,rp,hw,hwr,ext,iv,hg,tq,ty,tl,va0]
   ·have aux0:0≤K-v+2*i-36:=by clear * - hh hi hv0 ha b0 so hwr tq hg;first | omega | lia
    have aux2:0≤r+w-v-3*u-128:=by clear * - uv ua hwr hg va hh;first | omega | lia
    have aux3:0≤K-v+2*i-b-36:=by clear * - tq hg ha hv0 hi hwr hh so bi;first | omega | lia
    linarith only[hh,hc,hL,hX,he0,ha,hz,rp,hwr,iv,va,hg,tq,ty,va0,aux0,aux3]
   ·linarith only[hh,hc,he0,hi,hv0,b0,so,hz,rp,hwr,ext,hg,tq,ty,tl,tx,va0]
   ·have aux0:0≤K-3*v+i-u-42:=by clear * - hg hv1a ua tq he1a uv hp hh hv1 um hv0 b0 hi iv hwr so src;first | omega | lia
    have aux1:0≤r+e-2*v-2*u-46:=by clear * - iv ua ext tq so b0 hg um va ha hp uv hwr hv0 hi he1a he0 hh;first | omega | lia
    linarith only[hh,hc,hL,hi,hv0,bi,hz,rp,uu,hwr,ext,hg,tq,ty,tx,aux0,aux1]
   ·have aux0:0≤K-3*v+i-54:=by clear * - hy3 tq va hv1 hg hwr h2r hh he1a hi iv;first | omega | lia
    have aux1:0≤r+e-2*v-2*u-44:=by clear * - hp uv hy3 hwr ha hg ua um h2r hv0 hi he1a he0 va ru hh iv;first | omega | lia
    linarith only[hh,hc,hX,he0,hi,hv0,bi,hz,rf,uu,hg,tq,ty,tl,aux0,aux1]
   ·rcases h7 hg tq0 with ⟨tq,ty⟩|tq
    ·have aux0:0≤K-3*v+i-70:=by clear * - h2r hv1 hy3 hg iv va hi tq hwr hh he1a;first | omega | lia
     have aux1:0≤r+e-2*v-2*u-44:=by clear * - ua ha ru hwr h2r hv0 hi iv he1a hg he0 hy3 um hh hp va uv;first | omega | lia
     linarith only[hh,hc,hL,hX,he0,hi,hv0,bi,hz,rf,uu,hg,tq,ty,aux0,aux1]
    ·have ty:=ty0
     linarith only[hh,hc,hL,hX,hi,bi,hz,rf,uv,hwr,h2r,hy3,iv,hg,tq,ty,va0]
  ·have ty:=hmt (by clear * - hg;omega)
   rcases hmt2 hg with limit|⟨limit,tl⟩|limit
   ·linarith only[hh,hL,hX,he0,hi,hv0,b0,so,hz,rp,hwr,ext,hg,cg,ty,va0,limit]
   ·linarith only[hh,hX,he0,hi,hv0,b0,so,hz,rp,hwr,ext,hg,cg,ty,va0,limit,tl]
   ·linarith only[hh,hL,hX,hi,bi,hz,rf,uv,hwr,h2r,hy3,iv,hg,cg,ty,va0,limit]
  ·have ty:=hmt (by clear * - hH hg;omega)
   rcases hmt3 hg with ⟨_,limit|limit⟩|⟨limit,tl,tx⟩|limit
   ·linarith only[hh,hL,hX,he0,hi,hv0,b0,so,hz,rp,hwr,ext,hg,cg,ty,va0,limit]
   ·linarith only[hh,hL,hX,he0,hi,hv0,b0,so,hz,rp,hwr,ext,hg,cg,ty,va0,limit]
   ·linarith only[hh,he0,hi,hv0,b0,so,hz,rp,hy,ext,hg,cg,ty,va0,limit,tl,tx]
   ·linarith only[hh,hL,hX,hi,bi,hz,rf,uv,hwr,h2r,hy3,iv,hg,cg,ty,va0,limit]
  ·have ty:=hmt (by clear * - hH hg;omega)
   linarith only[hh,hL,hX,he0,hi,hv0,bi,so,hz,rp,ua,h2r,hy,ext,cg,cg2,ty]
end
section
theorem Point39.validSphere51row13:Valid51 512 gSpec45 ⟨339553084,491899669,206795996,270112816,831452550,16991132,28262948,2869089,0,0,999999998,861539965,75929784,1662905107,16494876⟩ 4677097:=by
 constructor
 ·intro K r w e v i a H c L xT yT b z q range b0 bi so src hz hsp mod16 hw gap hn hv3 cost u ρ paid
  have qn50:=q
  have pd:=paid
  obtain ⟨uu,um,uv,ua,uk,ur,va0,ue⟩:=poleFacts51 q paid
  rcases q with ⟨hH,hc,hL,hX,⟨he0,he1a⟩,hi,⟨hv0,hv1a⟩,hr,ha,hK,hs,hv1,he1,hp⟩
  rcases paid with ⟨rp,rf,rb,rl,ru⟩
  simp only[Weight.localPrice]
  norm_num[Range43] at range
  have hh:=range
  obtain ⟨vre,vrw,vk,vw⟩:=numZero50 qn50 hw gap hn hv3
  obtain ⟨ui,ue⟩:=poleZero51 qn50 pd src hv3
  unfold Point39.Zero45 at cost
  rcases cost with ⟨tq,tl,tx,ty⟩|⟨tq,ty⟩|⟨tq,ty⟩|⟨tq,ty⟩|⟨tq,ty⟩
  ·linarith only[hc,hi,hv0,hs,bi,rp,uu,vrw,tq,tl,tx,ty,ue]
  ·have rf0:=poleHeight51 qn50 pd hw tq (by clear * - hh;omega)
   have rf1:1672-51*i≤ρ+20*w:=by clear * - hh hi hv0 hv1a rf0;omega
   linarith only[hh,hc,hL,hX,he0,hv0,hr,bi,vrw,tq,ty,ui,ue,rf1]
  ·linarith only[hh,hc,hL,hX,he0,hv0,hr,bi,rb,vrw,tq,ty,ui,ue]
  ·linarith only[hh,hc,hL,hX,he0,hv0,hr,bi,rb,vrw,tq,ty,ui,ue]
  ·linarith only[hh,hc,hL,hX,he1a,bi,rp,uv,uk,vk,vw,tq,ty,ui]
 ·intro K r w G e v i a H c L xT yT b z q range b0 bi so src sv hz evenH hG hstep hw hcase parity hY u ρ paid
  have qn50:=q
  have pd:=paid
  obtain ⟨uu,um,uv,ua,uk,ur,va0,ue⟩:=poleFacts51 q paid
  rcases q with ⟨hH,hc,hL,hX,⟨he0,he1a⟩,hi,⟨hv0,hv1a⟩,hr,ha,hK,hs,hv1,he1,hp⟩
  rcases paid with ⟨rp,rf,rb,rl,ru⟩
  simp only[Weight.localPrice]
  norm_num[Range43] at range
  have hh:=range
  obtain ⟨va,re,rG,rh⟩:=numFar50 qn50 b0 bi so evenH hG hw hcase
  have iv:i+v≤e:=by clear * - src sv hi hv0 hv1a he0;by_cases u0:i=1<;>by_cases v0:v=1<;>omega
  have rb2:=polePositive51 pd (by clear * - hH rh he0;omega)
  unfold Point39.Far45 at hY
  rcases hY with ⟨tq,ty⟩|⟨tq,ty⟩|⟨tq,tu,ty⟩|⟨tq,tu,ty⟩|⟨tq,ty⟩<;>rcases hcase with hcase|hcase
  ·linarith only[hh,hc,hL,hX,hi,bi,so,rp,uu,uv,uk,hG,iv,ty,hcase]
  ·linarith only[hh,hc,hL,hX,he0,hi,hv0,b0,so,rp,hG,va,tq,ty,hcase,va0]
  ·linarith only[hh,hc,hL,hX,he0,hi,b0,so,rp,um,hG,iv,tq,ty,hcase]
  ·linarith only[hh,hc,hL,hX,he0,hi,hv0,b0,so,rp,hG,va,tq,ty,hcase,va0]
  ·have px: -9*H≤yT+L:=by clear * - hH hL tq ty parity;omega
   linarith only[hh,hc,hL,hX,he0,hi,b0,so,rp,um,hG,iv,ty,hcase,px]
  ·have px: -9*H≤yT+L:=by clear * - hH hL tq ty parity;omega
   linarith only[hh,hc,hL,hX,hi,bi,rp,uu,hG,hw,re,iv,tq,hcase,va0,px]
  ·linarith only[hh,hc,hL,hX,hi,bi,rf,um,uv,hG,hw,iv,tq,ty,hcase]
  ·linarith only[hh,hc,hL,hX,hi,bi,rp,rf,uv,hw,va,iv,tq,ty,hcase,va0]
  ·linarith only[hh,hc,hL,hX,hi,bi,rf,um,uv,hG,hw,iv,tq,ty,hcase]
  ·linarith only[hh,hc,hL,hX,hi,bi,rp,rf,uu,uv,hw,iv,tq,ty,hcase,va0]
 ·intro K r w G e v i a H c L xT yT b z q range b0 bi so src hz hG hkw hs3 hv3 hL0 hX0 hN u ρ paid
  have qn50:=q
  have pd:=paid
  obtain ⟨uu,um,uv,ua,uk,ur,va0,ue⟩:=poleFacts51 q paid
  rcases q with ⟨hH,hc,hL,hX,⟨he0,he1a⟩,hi,⟨hv0,hv1a⟩,hr,ha,hK,hs,hv1,he1,hp⟩
  rcases paid with ⟨rp,rf,rb,rl,ru⟩
  simp only[Weight.localPrice]
  norm_num[Range43] at range
  have hh:=range
  simp only[Near,gSpec45] at hN
  obtain ⟨M,hM,hML,hMX,hhi,hY0,hY1⟩:=hN
  obtain ⟨vre,hir,hrv,hw1⟩:=numNear50 qn50 src hs3 hv3
  have iv:i+v≤e:=by have vx:=hv3.2;clear * - src vx hi hv0 hv1a he0;by_cases u0:i=1<;>by_cases v0:v=1<;>omega
  have ku:e+2*v≤K+i:=by clear * - hkw hs3 hp he0 he1a hv0 hi hv1a hrv hr;omega
  rcases hG with hg | ⟨hg,cg⟩ | ⟨hg,cg⟩
  ·rcases hY1 hg with ⟨tm,ty⟩|⟨tm,tl,tx,ty⟩|⟨tm,tl,tx,ty⟩|⟨tl,tx,ty⟩<;>rcases hM with hcase|hcase
   ·linarith only[hh,hc,he0,hi,hv0,b0,so,rp,uu,hs3,hL0,hX0,hg,tm,ty,hcase,va0]
   ·linarith only[hh,hc,he0,b0,bi,so,rp,um,hs3,iv,hL0,hX0,hg,tm,ty,hcase]
   ·linarith only[hh,hc,he0,hi,hv0,b0,so,rp,uu,hs3,hg,tm,tl,tx,ty,hcase,va0]
   ·linarith only[hh,hc,he0,b0,bi,so,rp,um,hs3,iv,hg,tm,tl,tx,ty,hcase]
   ·linarith only[hh,hc,he0,hi,hv0,b0,so,rp,uu,hs3,hg,tm,tl,tx,ty,hcase,va0]
   ·linarith only[hh,hc,he0,b0,bi,so,rp,um,hs3,iv,hg,tm,tl,tx,ty,hcase]
   ·linarith only[hh,hc,he0,hi,hv0,hr,bi,rp,uu,hs3,hML,hMX,hg,ty,hcase,ku,va0]
   ·linarith only[hh,hc,he0,hi,hr,bi,rp,ur,hs3,hrv,hg,tl,tx,ty,ku]
  ·have ty:=hY0 (by clear * - hH hg;omega)
   rcases hM with hcase|hcase
   ·linarith only[hh,he0,hi,hv0,b0,so,rp,uu,hs3,hL0,hX0,hML,hg,cg,ty,hcase,va0]
   ·linarith only[hh,he0,hi,hr,b0,so,rp,ur,hkw,hrv,hML,hMX,hg,cg,ty,hcase]
  ·have ty:=hY0 (by clear * - hH hg;omega)
   rcases hM with hcase|hcase
   ·linarith only[hh,he0,hi,hv0,b0,so,rp,uu,hs3,hL0,hX0,hML,hg,cg,ty,hcase,va0]
   ·linarith only[hh,he0,hi,hr,b0,so,rp,ur,hkw,hrv,hML,hMX,hg,cg,ty,hcase]
 ·intro K r w G e v i a H c L xT yT b z q range b0 bi so src sv hz hmc hw hwr h2r h5 hmt hmt2 hmt3 ht h7 u ρ paid
  have qn50:=q
  have pd:=paid
  obtain ⟨uu,um,uv,ua,uk,ur,va0,ue⟩:=poleFacts51 q paid
  rcases q with ⟨hH,hc,hL,hX,⟨he0,he1a⟩,hi,⟨hv0,hv1a⟩,hr,ha,hK,hs,hv1,he1,hp⟩
  rcases paid with ⟨rp,rf,rb,rl,ru⟩
  simp only[Weight.localPrice]
  norm_num[Range43] at range
  have hh:=range
  simp only[Main,gSpec45] at hmt ht
  obtain ⟨hs0,hy,hya,py,hy3,ext,vv,sy,yi,iv⟩:=numMain50 qn50 b0 bi so src sv hwr h2r h5 (2*K-w+3*i-4*v-b) (3*r-2*G) rfl rfl
  have va:v≤a:=by clear * - va0 uu;omega
  rcases hmc with hg|⟨hg,cg⟩|⟨hg,cg⟩|⟨hg,cg,cg2⟩
  ·rcases ht hg with ⟨tq,tl,tx,ty⟩|⟨tq,tx,ty⟩|⟨tq,tl,ty⟩|⟨tq,ty⟩|⟨tq,tl,tx,ty⟩|⟨tq,tx,ty⟩|⟨tq,tl,ty,_⟩|⟨tq0,ty0⟩
   ·linarith only[tq,hg,hH,ha,so,hwr,h2r,hw,hv0,hv1a,b0]
   ·linarith only[tq,hg,hH,ha,so,hwr,h2r,hw,hv0,hv1a,b0]
   ·linarith only[hh,hc,hX,hv0,b0,so,rp,hw,hwr,ext,iv,hg,tq,ty,tl,va0]
   ·have aux0:0≤K-3*v+i-u-282:=by clear * - hp hg src iv uv hi um he1a hv0 ua b0 hh hv1a hwr tq hv1 so;first | omega | lia
    have aux1:0≤r+e-2*v-2*u-462:=by clear * - um tq so b0 ha hp iv hv0 hi ext ua he1a he0 hh uv hg hwr va;first | omega | lia
    linarith only[hh,hc,hL,hX,he0,hi,hv0,bi,rp,uu,hg,tq,ty,aux0,aux1]
   ·linarith only[hh,hc,he0,hv0,b0,so,rp,ua,hwr,ext,iv,hg,tq,ty,tl,tx]
   ·have aux0:0≤K+e-4*v+i-334:=by clear * - hg he1a ha hi so hh iv hv0 va b0 hwr tq hv1 hp he0;first | omega | lia
    have aux1:0≤r+e-2*v-2*u-360:=by clear * - so b0 hp iv tq hi hg uv hwr ua hh;first | omega | lia
    linarith only[hh,hc,hL,hi,hv0,bi,rp,uu,hwr,ext,hg,tq,ty,tx,aux0,aux1]
   ·have aux0:0≤K-2*v+i-427:=by clear * - tq h2r iv hwr he1a hy3 hg hi hh hv1;first | omega | lia
    have aux1:0≤r+e-2*v-2*u-342:=by clear * - ha um hy3 uv ua hg hwr ru hi hp he0 h5 h2r iv hh;first | omega | lia
    linarith only[hh,hc,hX,he0,hi,hv0,bi,rf,uu,hg,tq,ty,tl,aux0,aux1]
   ·rcases h7 hg tq0 with ⟨tq,ty⟩|tq
    ·have aux0:0≤K-2*v+i-555:=by clear * - he1a h2r tq iv hi hg hv1 hy3 hh hwr;first | omega | lia
     have aux1:0≤r+e-2*v-2*u-342:=by clear * - hwr ua ha h5 uv ru h2r hi iv hp he0 hy3 um hg hh;first | omega | lia
     linarith only[hh,hc,hL,hX,he0,hi,hv0,bi,rf,uu,hg,tq,ty,aux0,aux1]
    ·have ty:=ty0
     linarith only[hh,hc,hL,hX,he0,hi,bi,rf,ua,hwr,h2r,hy3,iv,hg,tq,ty]
  ·have ty:=hmt (by clear * - hg;omega)
   rcases hmt2 hg with limit|⟨limit,tl⟩|limit
   ·linarith only[hh,hL,hX,he0,hv0,b0,so,rp,ua,hwr,ext,iv,hg,cg,ty,limit]
   ·linarith only[hh,hX,he0,hv0,b0,so,rp,hwr,ext,iv,hg,cg,ty,va0,limit,tl]
   ·have aux0:0≤K-3*v+i-726:=by clear * - uv hh hwr va hg h2r hv1 uu hv1a hp iv limit he1a hi hy3;first | omega | lia
    have aux1:0≤r+e-2*v-2*u-684:=by clear * - hwr va ua uv ha hv0 hp hy3 hi he1a ru h5 iv h2r he0 um hg hh;first | omega | lia
    have aux2:0≤r-w-3*v+i+682:=by clear * - hv1 hp iv h2r hy3 hg hwr hv1a hi he1a hh h5;first | omega | lia
    linarith only[hh,hL,hX,he0,hi,hv0,bi,rf,uu,hg,cg,ty,limit,aux1,aux2]
  ·have ty:=hmt (by clear * - hH hg;omega)
   rcases hmt3 hg with ⟨_,limit|limit⟩|⟨limit,tl,tx⟩|limit
   ·linarith only[hh,hL,hX,he0,hv0,b0,so,rp,hwr,ext,iv,hg,cg,ty,va0,limit]
   ·linarith only[hh,hL,hX,he0,hv0,b0,so,rp,hwr,ext,iv,hg,cg,ty,va0,limit]
   ·linarith only[hh,he0,hi,hv0,b0,so,rp,ua,hy,ext,hg,cg,ty,limit,tl,tx]
   ·linarith only[hh,hL,hX,he0,hi,bi,rf,ua,hwr,h2r,hy3,iv,hg,cg,ty,limit]
  ·have ty:=hmt (by clear * - hH hg;omega)
   linarith only[hh,hL,hX,he0,hi,hv0,b0,so,rp,h2r,hy,ext,hg,cg,ty,va0]
