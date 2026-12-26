import ProximityPrize.SubmissionBinaryLower.Extra53
import ProximityPrize.SubmissionBinaryLower.FarkasCore
section _FQCerts
set_option linter.all false
set_option maxHeartbeats 40000000
set_option maxRecDepth 8000
open ProximityPrize.SubmissionBinaryLower
private noncomputable def _fqr0:FQ.R:=.eq (.mul 4 (.add (.sub (.v 0) (.v 1)) (.v 2))) (.mul 0 (.v 3))
private noncomputable def _fqr1:FQ.R:=.eq (.v 4) (.v 3)
private noncomputable def _fqr2:FQ.R:=.le (.k 16) (.v 3)
private noncomputable def _fqr3:FQ.R:=.le (.k 0) (.v 5)
private noncomputable def _fqr4:FQ.R:=.le (.add (.sub (.mul 4 (.v 6)) (.mul 3 (.v 7))) (.v 8)) (.sub (.mul 2 (.v 0)) (.v 2))
private noncomputable def _fqr5:FQ.R:=.eq (.v 2) (.sub (.add (.mul 2 (.v 4)) (.v 5)) (.v 1))
private noncomputable def _fqr6:FQ.R:=.lt (.v 1) (.v 2)
private noncomputable def _fqr7:FQ.R:=.le (.k 0) (.v 6)
private noncomputable def _fqr8:FQ.R:=.le (.add (.v 7) (.v 6)) (.k 1)
private noncomputable def _fqr9:FQ.R:=.le (.k 0) (.v 8)
private noncomputable def _fqr10:FQ.R:=.eq (.mul 4 (.add (.sub (.v 0) (.v 1)) (.v 2))) (.mul 1 (.v 3))
private noncomputable def _fqr11:FQ.R:=.lt (.v 0) (.add (.mul 4 (.v 1)) (.k 32))
private noncomputable def _fqr12:FQ.R:=.le (.add (.mul 4 (.v 1)) (.mul 2 (.v 2))) (.v 0)
private noncomputable def _fqr13:FQ.R:=.le (.k 16) (.v 2)
@[reducible] private noncomputable def _fqc0:List FQ.C:=[⟨[_fqr11,_fqr12,_fqr13],[1,1,2]⟩]
private theorem _fqk0:FQ.allOk 3 _fqc0=true:=by decide +kernel
@[reducible] private noncomputable def _fqc1:List FQ.C:=[⟨[_fqr0,_fqr1,_fqr2,_fqr3,_fqr4,_fqr5,_fqr6,_fqr7,_fqr8,_fqr9],[1,(-2),2,1,2,(-1),5,14,6,2]⟩,⟨[_fqr10,_fqr1,_fqr2,_fqr3,_fqr4,_fqr5,_fqr6,_fqr7,_fqr8,_fqr9],[1,(-2),1,1,2,(-1),5,14,6,2]⟩]
private theorem _fqk1:FQ.allOk 9 _fqc1=true:=by decide +kernel
end _FQCerts


set_option linter.all false

section
namespace ProximityPrize.SubmissionBinaryLower.B6430Wall1R
set_option maxHeartbeats 11500000
set_option maxRecDepth 5000
open Point39
theorem Point39.validG4816Score62:Valid45 16 gSpec45 ⟨1043499360,1483606285,727803222,764886300,859292725,135533047,101667410,0,0,0,3080560000,6448000000,3194642842,0,39801855⟩:=by
 constructor
 ·intro K r w e v i a H c L xT yT b z q range b0 bi so src hz hsp mod16 hw gap hn hv3 cost
  have qn50:=q
  rcases q with ⟨hH,hc,hL,hX,he,hi,hv,hr,ha,hK,hs,hv1,he1,hp⟩
  simp only[Weight.localPrice]
  norm_num[Range43] at range
  unfold Point39.Zero45 at cost
  clear hsp
  have zlo:16≤H:=by clear * - range;omega
  obtain ⟨vre,vrw,vk,vw⟩:=numZero50 qn50 hw gap hn hv3
  clear qn50
  have pos:1043499360*(K-r+w)≤1043499360*K+1483606285*r-727803222*w-859292725*e-3080560000*v+6448000000*i-3194642842*b:=by
   linarith
  have neg: -1483606285*(K-r+w)-859292725≤1043499360*K+1483606285*r-727803222*w-859292725*e-3080560000*v+6448000000*i-3194642842*b:=by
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
  have lo:16≤H:=by clear * - range;omega
  have hiH:H≤16:=by clear * - range;omega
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
  have lo:16≤H:=by clear * - range;omega
  have hiH:H≤16:=by clear * - range;omega
  have hf:0≤1043499360*K+1483606285*r-727803222*w-859292725*e-3080560000*v+6448000000*i-3194642842*b:=by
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
  have rlo:16≤ H:=by clear * - range;omega
  have rhi:H≤16:=by clear * - range;omega
  let s:=2*K-w+3*i-4*v-b
  let y:=3*r-2*G
  obtain ⟨hs0,hy,hy',py,hy3,ext,va,sy,yi,ie⟩:=numMain50 qn50 b0 bi so src sv hwr h2r h5 s y rfl rfl
  clear qn50
  have cutU:0≤504636*s+474588*a+3702*H-499800*e+247584*v+2354892*i-1436784*b:=by
   clear * - he hi hv b0 bi ie ha va hs0 sy rlo rhi
   clear_value s
   by_cases vv:v=1
   ·have:=va vv
    omega
   by_cases ii:i=1
   ·by_cases bb:b=1<;>omega
   by_cases ee:e=1<;>omega
  unfold s at cutU
  have cutW:0≤-623592*a+504636*y+15432*H-299880*e-1062576*v+2321280*i-1164852*b:=by
   clear * - he hi hv b0 bi ie ha va hy hy3 hy' py rlo rhi
   clear_value y
   rcases numOpt50 he hi hv b0 bi ie va with ⟨rfl,rfl,rfl,rfl,rfl⟩|⟨rfl,rfl,rfl,rfl⟩|⟨rfl,rfl,rfl,rfl⟩|⟨rfl,rfl,rfl,rfl⟩|⟨rfl,rfl,rfl,rfl⟩
   ·omega
   all_goals
    rcases numA7 ha with av|av|av|av|av|av|av|av<;>omega
  unfold y at cutW
  have cutY:0≤-12060*a+33066*y+5094*H-49980*e-54600*v+295008*i-163518*b:=by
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
    have cutUM5:0≤504636*s+474588*a-55374*H-499800*e+247584*v+2354892*i-1436784*b:=by
     clear * - he hi hv b0 bi ie ha va hs0 modL rlo rhi
     clear_value s
     rcases numOpt50 he hi hv b0 bi ie va with ⟨rfl,rfl,rfl,rfl,rfl⟩|⟨rfl,rfl,rfl,rfl⟩|⟨rfl,rfl,rfl,rfl⟩|⟨rfl,rfl,rfl,rfl⟩|⟨rfl,rfl,rfl,rfl⟩
     ·omega
     all_goals
      rcases numA4 ha with av|av|av|av|av<;>omega
    unfold s at cutUM5
    clear * - he hi hv b0 bi ie va ha hL hc so hw hwr h2r h5 hp range h u
    rcases numOpt50 he hi hv b0 bi ie va with ⟨rfl,rfl,rfl,rfl,rfl⟩|⟨rfl,rfl,rfl,rfl⟩|⟨rfl,rfl,rfl,rfl⟩|⟨rfl,rfl,rfl,rfl⟩|⟨rfl,rfl,rfl,rfl⟩
    all_goals first | omega | (rcases numA7 ha with av|av|av|av|av|av|av|av <;> omega)
   ·have modH:(y+32)%3=0:=by clear * - yi h range;omega
    have cutWM1:0≤-623592*a+504636*y-11436*H-299880*e-1062576*v+2321280*i-1164852*b:=by
     clear * - he hi hv b0 bi ie ha va hy hy3 hy' py modH rlo rhi
     clear_value y
     rcases numOpt50 he hi hv b0 bi ie va with ⟨rfl,rfl,rfl,rfl,rfl⟩|⟨rfl,rfl,rfl,rfl⟩|⟨rfl,rfl,rfl,rfl⟩|⟨rfl,rfl,rfl,rfl⟩|⟨rfl,rfl,rfl,rfl⟩
     ·omega
     all_goals
      rcases numA7 ha with av|av|av|av|av|av|av|av<;>omega
    unfold y at cutWM1
    clear * - he hi hv b0 bi ie va ha hL hc so hw hwr h2r h5 hp range h u
    rcases numOpt50 he hi hv b0 bi ie va with ⟨rfl,rfl,rfl,rfl,rfl⟩|⟨rfl,rfl,rfl,rfl⟩|⟨rfl,rfl,rfl,rfl⟩|⟨rfl,rfl,rfl,rfl⟩|⟨rfl,rfl,rfl,rfl⟩
    all_goals first | omega | (rcases numA7 ha with av|av|av|av|av|av|av|av <;> omega)
   ·rcases h7 h u.1 with h7|h7
    ·have modH:(y+32)%3=0:=by clear * - yi h range;omega
     have cutWM1:0≤-623592*a+504636*y-11436*H-299880*e-1062576*v+2321280*i-1164852*b:=by
      clear * - he hi hv b0 bi ie ha va hy hy3 hy' py modH rlo rhi
      clear_value y
      rcases numOpt50 he hi hv b0 bi ie va with ⟨rfl,rfl,rfl,rfl,rfl⟩|⟨rfl,rfl,rfl,rfl⟩|⟨rfl,rfl,rfl,rfl⟩|⟨rfl,rfl,rfl,rfl⟩|⟨rfl,rfl,rfl,rfl⟩
      ·omega
      all_goals
       rcases numA7 ha with av|av|av|av|av|av|av|av<;>omega
     unfold y at cutWM1
     clear * - he hi hv b0 bi ie va ha hL hc so hw hwr h2r h5 hp range h u h7
     rcases numOpt50 he hi hv b0 bi ie va with ⟨rfl,rfl,rfl,rfl,rfl⟩|⟨rfl,rfl,rfl,rfl⟩|⟨rfl,rfl,rfl,rfl⟩|⟨rfl,rfl,rfl,rfl⟩|⟨rfl,rfl,rfl,rfl⟩
     all_goals first | omega | (rcases numA7 ha with av|av|av|av|av|av|av|av <;> omega)
    ·linarith
  ·have vm:=hmt (by linarith)
   rcases hmt2 h.1 with u|u|u
   ·linarith
   ·linarith
   ·linarith
  ·have vm:=hmt (by linarith)
   rcases hmt3 h.1 with u|u|u
   ·linarith
   ·clear * - he hi hv b0 bi ie va ha hL hc so hw hwr h2r h5 hp range h u vm
    rcases numOpt50 he hi hv b0 bi ie va with ⟨rfl,rfl,rfl,rfl,rfl⟩|⟨rfl,rfl,rfl,rfl⟩|⟨rfl,rfl,rfl,rfl⟩|⟨rfl,rfl,rfl,rfl⟩|⟨rfl,rfl,rfl,rfl⟩
    all_goals first | omega | (rcases numA7 ha with av|av|av|av|av|av|av|av <;> omega)
   ·linarith
  ·have vm:=hmt (by linarith)
   by_cases lg:G≤5*H
   all_goals linarith
end ProximityPrize.SubmissionBinaryLower.B6430Wall1R
end
section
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
end
section
namespace ProximityPrize.SubmissionBinaryLower.B6430Wall1R
set_option maxHeartbeats 11500000
set_option maxRecDepth 7200
open Point39
section
theorem Point39.validSphere51row2:Valid51 32 gSpec45 ⟨342977477,488534454,202262233,258914472,831511727,5259253,25844542,1253704,0,0,999999998,1000000512,38514443,0,16863924⟩ 4472571:=by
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
  ·linarith only[hc,hi,hv0,hs,bi,rp,vre,vrw,tq,tl,tx,ty,ue]
  ·obtain ⟨rf1,rf2⟩:=poleLow51 qn50 pd hw vrw ui tq hh
   linarith only[hh,hc,hL,hX,hi,hv0,bi,hw,vre,vrw,tq,ty,ue,rf1]
  ·linarith only[hh,hc,hL,hX,hi,hv0,bi,rb,hw,vre,vrw,tq,ty,ue]
  ·linarith only[hh,hc,hL,hX,hi,hv0,bi,rb,hw,vre,vrw,tq,ty,ue]
  ·linarith only[hh,hc,hL,hX,he1a,hi,bi,rp,uv,uk,vk,vw,tq,ty]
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
  ·linarith only[hh,hc,hL,hX,he1a,hi,hK,bi,rp,rf,uu,uv,hG,ty,hcase]
  ·linarith only[hh,hc,hL,hX,he1a,hi,hv0,b0,so,rp,hG,va,tq,ty,hcase,va0]
  ·linarith only[hh,hc,hL,hX,he1a,hv1a,b0,so,rp,um,uv,hG,tq,ty,hcase]
  ·have aux0:0≤K-2*v+i-15:=by clear * - hcase hh hv1a va hG tq so b0;first | omega | lia
   linarith only[hh,hc,hL,hX,he1a,hi,hv0,bi,rp,hG,va,tq,ty,hcase,va0,aux0]
  ·have px: -9*H≤yT+L:=by clear * - hH hL tq ty parity;omega
   linarith only[hh,hc,hL,hX,he1a,hv1a,b0,so,rp,um,uv,hG,ty,hcase,px]
  ·have px: -9*H≤yT+L:=by clear * - hH hL tq ty parity;omega
   linarith only[hh,hc,hL,hX,he1a,hi,hv1a,b0,so,rp,uu,re,rh,hcase,va0,px]
  ·linarith only[hh,hc,hL,hX,he1a,hi,hv1a,bi,rf,uv,hG,hw,tq,ty,hcase]
  ·linarith only[hh,hc,hL,hX,he1a,hi,hv1a,bi,rf,uu,hw,rh,tq,ty,hcase,va0]
  ·linarith only[hh,hc,hL,hX,he1a,hi,hv1a,bi,rf,uv,hG,hw,tq,ty,hcase]
  ·linarith only[hh,hc,hL,hX,he1a,hi,hv1a,bi,rf,uu,hw,rh,tq,ty,hcase,va0]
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
   ·linarith only[hh,hc,he1a,hi,hv0,b0,so,rp,uu,hs3,hL0,hX0,hg,tm,ty,hcase,va0]
   ·linarith only[hh,hc,he1a,hv1a,b0,so,rp,um,uv,hs3,hL0,hX0,hg,tm,ty,hcase]
   ·linarith only[hh,hc,he1a,hi,hv0,b0,so,rp,uu,hs3,hg,tm,tl,tx,ty,hcase,va0]
   ·linarith only[hh,hc,he1a,hv1a,b0,so,rp,um,uv,hs3,hg,tm,tl,tx,ty,hcase]
   ·linarith only[hh,hc,he1a,hi,hv0,b0,so,rp,uu,hs3,hg,tm,tl,tx,ty,hcase,va0]
   ·linarith only[hh,hc,he1a,hv1a,b0,so,rp,um,uv,hs3,hg,tm,tl,tx,ty,hcase]
   ·linarith only[hh,hc,he1a,hi,hv0,bi,rp,uu,hkw,vre,hML,hMX,hg,ty,hcase,ku,va0]
   ·linarith only[hh,hc,hi,hv0,hs,bi,rp,hkw,vre,hg,tl,tx,ty,ku,ue]
  ·have ty:=hY0 (by clear * - hH hg;omega)
   rcases hM with hcase|hcase
   ·linarith only[hh,he1a,hi,hv0,b0,so,rp,uu,hs3,hL0,hX0,hML,hg,cg,ty,hcase,va0]
   ·linarith only[hh,he1a,hi,bi,rp,uv,uk,hkw,hML,hMX,hg,cg,ty,hcase,ku,ue]
  ·have ty:=hY0 (by clear * - hH hg;omega)
   rcases hM with hcase|hcase
   ·linarith only[hh,he1a,hi,hv0,b0,so,rp,uu,hs3,hL0,hX0,hML,hg,cg,ty,hcase,va0]
   ·linarith only[hh,he1a,hi,bi,rp,um,uk,hkw,hML,hMX,hg,cg,ty,hcase,ku,ue]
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
   ·exact False.elim (ProximityPrize.SubmissionBinaryLower.FQ.f9 _fqk1 0 tq hg hH ha so hwr hw hv0 hv1a b0)
   ·exact False.elim (ProximityPrize.SubmissionBinaryLower.FQ.f9 _fqk1 1 tq hg hH ha so hwr hw hv0 hv1a b0)
   ·linarith only[hh,hc,hX,he1a,hv0,ha,b0,so,rp,hwr,ext,hg,tq,ty,tl,va0]
   ·have aux0:0≤K-3*v+i-u-18:=by clear * - ua hp hwr src hv1a hv0 hv1 so uv iv hg b0 tq um hh he1a hi;first | omega | lia
    linarith only[hh,hc,hL,hX,he1a,hi,hv0,ha,bi,rp,uu,hwr,hg,tq,ty,aux0]
   ·linarith only[hh,hc,he1a,hv0,ha,b0,so,rp,hwr,ext,hg,tq,ty,tl,tx,va0]
   ·have aux0:0≤K-4*v+i-u-21:=by clear * - uv hv1 sv hh hg iv hi hv1a so ua tq hp hwr b0 he1a;first | omega | lia
    have aux1:0≤r+e-2*v-2*u-24:=by clear * - uv ua so hg hp tq b0 hv1 ha iv hwr hv1a hv0 hi he1a src um he0 hh;first | omega | lia
    linarith only[hh,hc,hL,he1a,hi,hv0,bi,rp,uu,hg,tq,ty,tx,aux0,aux1]
   ·have aux0:0≤K-2*v+i-27:=by clear * - hh hg hwr h2r hy3 iv he1a hi tq hv1;first | omega | lia
    have aux1:0≤K+r-e-2*v+3*i-49:=by clear * - ha h2r hp hy3 hwr tq hg hv0 hi he1a he0 hh;first | omega | lia
    have aux5:0≤2*w-2*e-20*v+10*i+ρ-92:=by clear * - h5 hv1 tq iv h2r hwr hg ha hv1a hy3 hi rf rp he1a he0 hh;first | omega | lia
    linarith only[hh,hc,hX,he1a,hi,hv0,bi,hy3,hg,tq,ty,tl,va0,aux0,aux1,aux5]
   ·rcases h7 hg tq0 with ⟨tq,ty⟩|tq
    ·have aux0:0≤K-2*v+i-35:=by clear * - hv1 h2r hwr he1a hh hi hy3 iv hg tq;first | omega | lia
     have aux1:0≤r-e+2*i-22:=by clear * - h2r ha hg hwr hp hv0 hi he1a hh hy hy3;first | omega | lia
     linarith only[hh,hc,hL,hX,he1a,hv0,bi,rf,hy,hy3,hg,tq,ty,va0,aux0,aux1]
    ·have ty:=ty0
     linarith only[hh,hc,hL,hX,he1a,hi,bi,rf,uv,hwr,h2r,hy3,hg,tq,ty,va0]
  ·have ty:=hmt (by clear * - hg;omega)
   rcases hmt2 hg with limit|⟨limit,tl⟩|limit
   ·linarith only[hh,hL,hX,he1a,hv0,ha,b0,so,rp,hwr,ext,hg,cg,ty,va0,limit]
   ·linarith only[hh,hX,he1a,hv0,ha,b0,so,rp,hwr,ext,hg,cg,ty,va0,limit,tl]
   ·have aux0:0≤K-3*v+i-46:=by clear * - uv hp hv1a h2r limit va iv hg hy3 hh hv1 uu he1a hwr hi;first | omega | lia
    have aux1:0≤K+r+e-5*v+i-2*u-90:=by clear * - bi um b0 h5 hv1 hg ha h2r hp ua hv1a hy3 hv0 hwr iv src hi he1a limit he0 uu hh uv hy;first | omega | lia
    have aux2:0≤r-w-3*v+i+42:=by clear * - h5 hp hv1 h2r va hy3 iv ha hv1a hi he1a hwr hg hh;first | omega | lia
    linarith only[hh,hL,hX,he1a,hi,hv0,bi,rp,uu,hg,cg,ty,aux0,aux1,aux2]
  ·have ty:=hmt (by clear * - hH hg;omega)
   rcases hmt3 hg with ⟨_,limit|limit⟩|⟨limit,tl,tx⟩|limit
   ·linarith only[hh,hL,hX,he1a,hv0,ha,b0,so,rp,hwr,ext,hg,cg,ty,va0,limit]
   ·linarith only[hh,hL,hX,he1a,hv0,ha,b0,so,rp,hwr,ext,hg,cg,ty,va0,limit]
   ·linarith only[hh,he1a,hi,b0,so,rp,hwr,hy3,ext,hg,cg,ty,va0,limit,tl,tx]
   ·linarith only[hh,hL,hX,he1a,hi,bi,rf,uv,hwr,h2r,hy3,hg,cg,ty,va0,limit]
  ·have ty:=hmt (by clear * - hH hg;omega)
   linarith only[hh,hL,hX,he1a,hi,b0,so,rp,hwr,hy,hy3,ext,hg,cg,ty,va0]
end
section
theorem Point39.validSphere51row4:Valid51 64 gSpec45 ⟨282280080,404855930,169839572,217559213,687135806,10298078,21354053,1497627,0,0,826391150,1000000512,277251146,0,14183361⟩ 3758745:=by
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
  ·linarith only[hc,hi,hv0,bi,so,rp,vre,vrw,tq,tl,tx,ty,ue]
  ·have rf0:=poleHeight51 qn50 pd hw tq (by clear * - hh;omega)
   have rf1:179-52*i≤ρ+20*w:=by clear * - hh hi hv0 hv1a rf0;omega
   linarith only[hh,hc,hL,hX,hv0,bi,ur,hw,vre,vrw,tq,ty,ue,rf1]
  ·linarith only[hh,hc,hL,hX,hi,hv0,bi,rb,ur,vre,vrw,tq,ty,ue]
  ·linarith only[hh,hc,hL,hX,hi,hv0,bi,rb,ur,vre,vrw,tq,ty,ue]
  ·linarith only[hh,hc,hL,hX,he1a,hi,bi,rp,uv,uk,vk,vw,tq,ty]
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
  ·linarith only[hh,hc,hL,hX,he1a,hi,hv1a,hK,bi,rp,rf,uv,hG,ty,hcase]
  ·linarith only[hh,hc,hL,hX,he1a,hi,hv0,bi,so,rp,uu,ua,hG,tq,ty,hcase]
  ·linarith only[hh,hc,hL,hX,he1a,hi,bi,so,rp,uv,hG,iv,tq,ty,hcase]
  ·have aux0:0≤r+e-2*v-2*u-72:=by clear * - uv hG he1a ua va hcase src hp so iv tq hv0 ha he0 hh hi hv1a b0 um;first | omega | lia
   have aux1:0≤r+e-G-2*v-2*u-8:=by clear * - tq hG um so b0 hv1 iv ha uv ua hp hv1a hv0 hi he1a src he0 hstep hcase hh;first | omega | lia
   linarith only[hh,hc,hL,hX,he1a,hi,hv0,bi,so,rp,uu,tq,ty,aux0,aux1]
  ·have px: -9*H≤yT+L:=by clear * - hH hL tq ty parity;omega
   linarith only[hh,hc,hL,hX,he1a,hi,bi,so,rp,uv,hG,iv,ty,hcase,px]
  ·have px: -9*H≤yT+L:=by clear * - hH hL tq ty parity;omega
   linarith only[hh,hc,hL,hX,he1a,hi,bi,rp,uu,hG,re,rh,iv,hcase,va0,px]
  ·linarith only[hh,hc,hL,hX,he1a,hi,bi,rf,uv,hG,hw,iv,tq,ty,hcase]
  ·linarith only[hh,hc,hL,hX,he1a,hi,bi,rf,hw,va,rh,iv,tq,ty,hcase,va0]
  ·linarith only[hh,hc,hL,hX,he1a,hi,bi,rf,uv,hG,hw,iv,tq,ty,hcase]
  ·linarith only[hh,hc,hL,hX,he1a,hi,hv1a,bi,rf,uu,hw,rh,tq,ty,hcase,va0]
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
   ·linarith only[hh,hc,he1a,hi,hv0,bi,so,rp,uu,hs3,hL0,hX0,hg,tm,ty,hcase,va0]
   ·linarith only[hh,hc,he1a,hi,hv1a,bi,so,rp,uv,hkw,hL0,hX0,hg,tm,ty,hcase]
   ·linarith only[hh,hc,he1a,hi,hv0,bi,so,rp,uu,hs3,hg,tm,tl,tx,ty,hcase,va0]
   ·linarith only[hh,hc,he1a,hi,hv1a,bi,so,rp,uv,hkw,hg,tm,tl,tx,ty,hcase]
   ·linarith only[hh,hc,he1a,hi,hv0,bi,so,rp,uu,hs3,hg,tm,tl,tx,ty,hcase,va0]
   ·linarith only[hh,hc,he1a,hi,hv1a,bi,so,rp,uv,hkw,hg,tm,tl,tx,ty,hcase]
   ·linarith only[hh,hc,he1a,hi,hv0,bi,rp,uu,hkw,hML,hMX,hg,ty,hcase,ku,ue,va0]
   ·linarith only[hh,hc,hi,hv0,hs,bi,rp,uu,hkw,hg,tl,tx,ty,ku,ue]
  ·have ty:=hY0 (by clear * - hH hg;omega)
   rcases hM with hcase|hcase
   ·linarith only[hh,he1a,hi,hv0,bi,so,rp,uu,hs3,hL0,hX0,hML,hg,cg,ty,hcase,va0]
   ·linarith only[hh,he1a,hi,bi,rp,uv,uk,hkw,hML,hMX,hg,cg,ty,hcase,ku,ue]
  ·have ty:=hY0 (by clear * - hH hg;omega)
   rcases hM with hcase|hcase
   ·linarith only[hh,he1a,hi,hv0,bi,so,rp,uu,hs3,hL0,hX0,hML,hg,cg,ty,hcase,va0]
   ·linarith only[hh,he1a,hi,bi,rp,um,uk,hkw,hML,hMX,hg,cg,ty,hcase,ku,ue]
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
   ·exact False.elim (ProximityPrize.SubmissionBinaryLower.FQ.f9 _fqk1 0 tq hg hH ha so hwr hw hv0 hv1a b0)
   ·exact False.elim (ProximityPrize.SubmissionBinaryLower.FQ.f9 _fqk1 1 tq hg hH ha so hwr hw hv0 hv1a b0)
   ·linarith only[hh,hc,hX,he1a,hv0,b0,so,rp,hw,hwr,ext,hg,tq,ty,tl,va0]
   ·have aux0:0≤K+r-2*e-v+4*i-3*u-93:=by clear * - hi ua hv0 b0 hwr ext va ha hp tq he1a um so hh hg uu;first | omega | lia
    linarith only[hh,hc,hL,hX,he1a,hv0,hv1a,so,rp,uu,hwr,ext,hg,tq,ty,aux0]
   ·linarith only[hh,hc,he1a,hi,hv0,b0,so,rp,hwr,ext,hg,tq,ty,tl,tx,va0]
   ·have aux0:0≤K-3*v+i-u-42:=by clear * - hh hi tq hg um hv0 hv1 ua iv uv so hp hv1a he1a src b0 hwr;first | omega | lia
    have aux1:0≤r+e-2*v-2*u-46:=by clear * - hg iv so b0 hp ext ha tq hv0 hi he1a hwr he0 va hh uv um ua;first | omega | lia
    linarith only[hh,hc,hL,he1a,hi,hv0,b0,rp,hwr,ext,hg,tq,ty,tx,aux0,aux1]
   ·have aux0:0≤K-3*v+i-54:=by clear * - hi iv hv1 tq va hy3 hg h2r hwr hh he1a;first | omega | lia
    have aux1:0≤r+e-2*v-2*u-44:=by clear * - ru hy3 ha hwr iv um hv0 ua hi he1a uv h2r he0 va hg hh hp;first | omega | lia
    linarith only[hh,hc,hX,he1a,hv0,ha,bi,rf,ua,hwr,hg,tq,ty,tl,aux0,aux1]
   ·rcases h7 hg tq0 with ⟨tq,ty⟩|tq
    ·have aux0:0≤K-3*v+i-70:=by clear * - he1a hv1 hh va hwr hy3 h2r hg iv tq hi;first | omega | lia
     have aux1:0≤r+e-2*v-2*u-44:=by clear * - ru hy3 um ha uv hp ua hv0 hi hwr h2r iv va he1a he0 hg hh;first | omega | lia
     linarith only[hh,hc,hL,hX,he1a,hv0,ha,bi,rf,ua,hwr,hg,tq,ty,aux0,aux1]
    ·have ty:=ty0
     linarith only[hh,hc,hL,hX,he1a,hi,bi,rf,uv,hwr,h2r,hy3,hg,tq,ty,va0]
  ·have ty:=hmt (by clear * - hg;omega)
   rcases hmt2 hg with limit|⟨limit,tl⟩|limit
   ·linarith only[hh,hL,hX,he1a,hi,hv0,b0,so,rp,hwr,ext,hg,cg,ty,va0,limit]
   ·linarith only[hh,hX,he1a,hi,hv0,b0,so,rp,hwr,ext,hg,cg,ty,va0,limit,tl]
   ·have aux1:0≤K+r-e-2*v+4*i-b-177:=by clear * - h2r hy3 ha hwr hp bi hv0 limit hi h5 he1a he0 hh hg iv;first | omega | lia
    have aux2:0≤K+r+e-4*v+2*i-b-2*u-177:=by clear * - hwr hp h2r uv bi hy3 hy um hg ha iv h5 hv0 hi he0 ua limit hh;first | omega | lia
    have aux3:0≤r-w-2*v+2*i-b+85:=by clear * - hwr hv1 h5 bi hg iv hv1a h2r hi hh;first | omega | lia
    have aux5:0≤2*r-2*e-24*v+10*i+ρ-178:=by clear * - limit bi h5 b0 h2r ha hwr uv uu hv1a hv1 hg he1a rf he0 hy3 rp hh;first | omega | lia
    linarith only[hh,hL,hX,he1a,hv0,rp,hwr,hy3,hg,cg,ty,limit,aux1,aux2,aux3,aux5]
  ·have ty:=hmt (by clear * - hH hg;omega)
   rcases hmt3 hg with ⟨_,limit|limit⟩|⟨limit,tl,tx⟩|limit
   ·linarith only[hh,hL,hX,he1a,hi,hv0,b0,so,rp,hwr,ext,hg,cg,ty,va0,limit]
   ·linarith only[hh,hL,hX,he1a,hi,hv0,b0,so,rp,ua,hwr,ext,hg,cg,ty,limit]
   ·linarith only[hh,he1a,hi,b0,so,rp,hwr,hy3,ext,hg,cg,ty,va0,limit,tl,tx]
   ·linarith only[hh,hL,hX,he1a,hi,bi,rf,uv,hwr,h2r,hy3,hg,cg,ty,va0,limit]
  ·have ty:=hmt (by clear * - hH hg;omega)
   linarith only[hh,hL,hX,he1a,hi,bi,so,rp,hwr,hy,hy3,ext,hg,cg,ty,va0]
end
section
theorem Point39.validSphere51row6:Valid51 128 gSpec45 ⟨284149130,403619219,167467967,223408676,687768145,11064048,23211629,2001171,0,0,827153274,1000000512,280932892,0,13839864⟩ 3766907:=by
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
  ·linarith only[hc,hi,hv0,bi,so,rp,vre,vrw,tq,tl,tx,ty,ue]
  ·have rf0:=poleHeight51 qn50 pd hw tq (by clear * - hh;omega)
   have rf1:392-51*i≤ρ+20*w:=by clear * - hh hi hv0 hv1a rf0;omega
   linarith only[hh,hc,hL,hX,hi,hv0,hr,bi,vre,vrw,tq,ty,ue,rf1]
  ·linarith only[hh,hc,hL,hX,hv0,hr,bi,rb,vre,vrw,tq,ty,ui,ue]
  ·linarith only[hh,hc,hL,hX,hv0,hr,bi,rb,vre,vrw,tq,ty,ui,ue]
  ·linarith only[hh,hc,hL,hX,he1a,hi,bi,rp,uv,uk,vk,vw,tq,ty]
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
  ·linarith only[hh,hc,hL,hX,he1a,hi,hv1a,hK,bi,so,rp,uv,hG,ty,hcase]
  ·linarith only[hh,hc,hL,hX,he1a,hi,hv0,bi,so,rp,uu,ua,hG,tq,ty,hcase]
  ·linarith only[hh,hc,hL,hX,he1a,hi,bi,so,rp,uv,hG,iv,tq,ty,hcase]
  ·have aux0:0≤K-2*v+i-u-58:=by clear * - hv1a um hG b0 hp hh iv ua hv0 uv hcase tq he1a so;first | omega | lia
   linarith only[hh,hc,hL,hX,he1a,hi,hv0,bi,rp,uu,hG,va,tq,ty,hcase,aux0]
  ·have px: -9*H≤yT+L:=by clear * - hH hL tq ty parity;omega
   linarith only[hh,hc,hL,hX,he1a,hi,bi,so,rp,uv,hG,iv,ty,hcase,px]
  ·have px: -9*H≤yT+L:=by clear * - hH hL tq ty parity;omega
   linarith only[hh,hc,hL,hX,he1a,hi,hv1a,bi,rp,uu,hG,re,rh,hcase,va0,px]
  ·linarith only[hh,hc,hL,hX,he1a,hi,bi,rf,uv,hG,hw,iv,tq,ty,hcase]
  ·linarith only[hh,hc,hL,hX,he1a,hi,bi,rp,rf,hw,va,iv,tq,ty,hcase,va0]
  ·linarith only[hh,hc,hL,hX,he1a,hi,bi,rf,uv,hG,hw,iv,tq,ty,hcase]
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
   ·linarith only[hh,hc,he1a,hi,hv0,bi,so,rp,uu,hs3,hL0,hX0,hg,tm,ty,hcase,va0]
   ·linarith only[hh,hc,he1a,hi,hv1a,bi,so,rp,uv,hkw,hL0,hX0,hg,tm,ty,hcase]
   ·linarith only[hh,hc,he1a,hi,hv0,bi,so,rp,uu,hs3,hg,tm,tl,tx,ty,hcase,va0]
   ·linarith only[hh,hc,he1a,hi,hv1a,bi,so,rp,uv,hkw,hg,tm,tl,tx,ty,hcase]
   ·linarith only[hh,hc,he1a,hi,hv0,bi,so,rp,uu,hs3,hg,tm,tl,tx,ty,hcase,va0]
   ·linarith only[hh,hc,he1a,hi,hv1a,bi,so,rp,uv,hkw,hg,tm,tl,tx,ty,hcase]
   ·linarith only[hh,hc,he1a,hi,hv0,bi,rp,uu,hkw,hML,hMX,hg,ty,hcase,ku,ue,va0]
   ·linarith only[hh,hc,hi,hv0,hs,bi,rp,uu,hkw,hg,tl,tx,ty,ku,ue]
  ·have ty:=hY0 (by clear * - hH hg;omega)
   rcases hM with hcase|hcase
   ·linarith only[hh,he1a,hi,hv0,bi,so,rp,uu,hs3,hL0,hX0,hML,hg,cg,ty,hcase,va0]
   ·linarith only[hh,he1a,hi,bi,rp,uv,uk,hkw,hML,hMX,hg,cg,ty,hcase,ku,ue]
  ·have ty:=hY0 (by clear * - hH hg;omega)
   rcases hM with hcase|hcase
   ·linarith only[hh,he1a,hi,hv0,bi,so,rp,uu,hs3,hL0,hX0,hML,hg,cg,ty,hcase,va0]
   ·linarith only[hh,he1a,hi,bi,rp,um,uk,hkw,hML,hMX,hg,cg,ty,hcase,ku,ue]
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
   ·exact False.elim (ProximityPrize.SubmissionBinaryLower.FQ.f9 _fqk1 0 tq hg hH ha so hwr hw hv0 hv1a b0)
   ·exact False.elim (ProximityPrize.SubmissionBinaryLower.FQ.f9 _fqk1 1 tq hg hH ha so hwr hw hv0 hv1a b0)
   ·linarith only[hh,hc,hX,he1a,hv0,b0,so,rp,hw,hwr,ext,hg,tq,ty,tl,va0]
   ·have aux0:0≤K-2*v+i-71:=by clear * - tq he1a hh iv hwr so ext b0 hg;first | omega | lia
    have aux1:0≤r-e+2*i-116:=by clear * - hwr ha hp tq hv0 hi b0 uu he1a ext ua hg hh so;first | omega | lia
    linarith only[hh,hc,hL,hX,he1a,hv0,bi,so,rp,hwr,hg,tq,ty,va0,aux0,aux1]
   ·linarith only[hh,hc,he1a,hi,hv0,b0,so,rp,hwr,ext,hg,tq,ty,tl,tx,va0]
   ·have aux0:0≤K-e-v+2*i-u-83:=by clear * - hp ua hh um b0 hg tq hv0 he1a hwr so hi;first | omega | lia
    have aux1:0≤r-e+2*i-2*u-90:=by clear * - b0 hwr so ha hp hg hv0 tq hi he1a um hh ua;first | omega | lia
    linarith only[hh,hc,hL,he1a,hv0,rp,uu,hwr,ext,iv,hg,tq,ty,tx,aux0,aux1]
   ·have aux0:0≤K-2*v+i-107:=by clear * - tq iv he1a hi hwr hh hg h2r hv1 hy3;first | omega | lia
    linarith only[hh,hc,hX,he1a,hv1a,ha,bi,rf,ua,hwr,hy3,hg,tq,ty,tl,aux0]
   ·rcases h7 hg tq0 with ⟨tq,ty⟩|tq
    ·have aux0:0≤K-2*v+i-139:=by clear * - iv he1a h2r tq hv1 hh hy3 hwr hg hi;first | omega | lia
     linarith only[hh,hc,hL,hX,he1a,ha,bi,rf,ua,hwr,hy3,iv,hg,tq,ty,aux0]
    ·have ty:=ty0
     linarith only[hh,hc,hL,hX,he1a,hi,bi,rf,uv,hwr,h2r,hy3,hg,tq,ty,va0]
  ·have ty:=hmt (by clear * - hg;omega)
   rcases hmt2 hg with limit|⟨limit,tl⟩|limit
   ·linarith only[hh,hL,hX,he1a,hi,hv0,b0,so,rp,hwr,ext,hg,cg,ty,va0,limit]
   ·linarith only[hh,hX,he1a,hi,hv0,b0,so,rp,hwr,ext,hg,cg,ty,va0,limit,tl]
   ·have aux1:0≤r+e-2*v-2*u-172:=by clear * - iv ru uv hwr h2r h5 va ha um hp hy3 hg ua hv0 hi he1a he0 hh;first | omega | lia
    have aux2:0≤r-w-3*v+i+170:=by clear * - hv1 h2r h5 hy3 hv1a hwr hi hp hg he1a iv hh;first | omega | lia
    linarith only[hh,hL,hX,he1a,hv0,ha,bi,rf,ua,hwr,hg,cg,ty,limit,aux1,aux2]
  ·have ty:=hmt (by clear * - hH hg;omega)
   rcases hmt3 hg with ⟨_,limit|limit⟩|⟨limit,tl,tx⟩|limit
   ·linarith only[hh,hL,hX,he1a,hi,hv0,b0,so,rp,hwr,ext,hg,cg,ty,va0,limit]
   ·linarith only[hh,hL,hX,he1a,hi,hv0,b0,so,rp,ua,hwr,ext,hg,cg,ty,limit]
   ·linarith only[hh,he1a,hi,b0,so,rp,hwr,hy3,ext,hg,cg,ty,va0,limit,tl,tx]
   ·linarith only[hh,hL,hX,he1a,hi,bi,rf,uv,hwr,h2r,hy3,hg,cg,ty,va0,limit]
  ·have ty:=hmt (by clear * - hH hg;omega)
   linarith only[hh,hL,hX,he1a,hi,bi,so,rp,hwr,hy,hy3,ext,hg,cg,ty,va0]
end
end ProximityPrize.SubmissionBinaryLower.B6430Wall1R
end
section
namespace ProximityPrize.SubmissionBinaryLower.B6430Wall1R
set_option maxHeartbeats 16000000
set_option maxRecDepth 5000
open Point39
section
theorem Point39.validPE49P16BigR0:ValidP45 16 pSpec45 ⟨10603,14130,5188,9480,7667,3272,1012,0,0,0,29516,64746,32357,0,182⟩:=by
 constructor
 ·intro K r w e v i a H c L xT yT b z q range b0 bi so src hz hsp mod16 hw gap hn hv3 cost
  rcases q with ⟨hH,hc,hL,hX,he,hi,hv,hr,ha,hK,hs,hv1,he1,hp⟩
  simp only[Weight.localPrice]
  norm_num[Range43] at range
  unfold Point39.ZeroP45 at cost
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
  have pos:10603*(K-r+w)≤10603*K+14130*r-5188*w-7667*e-29516*v+64746*i-32357*b:=by
   linarith
  have neg: -14130*(K-r+w)-7667≤10603*K+14130*r-5188*w-7667*e-29516*v+64746*i-32357*b:=by
   linarith
  have negE:(K-r+w)%2=0 → -14130*(K-r+w)≤10603*K+14130*r-5188*w-7667*e-29516*v+64746*i-32357*b:=by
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
  have lo:16≤H:=by clear * - range;omega
  have hiH:H≤16:=by clear * - range;omega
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
  have lo:16≤H:=by clear * - range;omega
  have hiH:H≤16:=by clear * - range;omega
  have hf:0≤10603*K+14130*r-5188*w-7667*e-29516*v+64746*i-32357*b:=by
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
    ·have uv:8≤ r∧w+8≤ r+5:=by
      clear * - ev wr c1 lo hiH
      omega
     linarith
    ·have uv:9≤ r∧w+9≤ r+6:=by
      clear * - ev wr c1 lo hiH
      omega
     linarith
    ·have uv:7≤ r∧w+7≤ r+5:=by
      clear * - ev wr c1 lo hiH
      omega
     linarith
    ·have uv:7≤ r∧w+7≤ r+5:=by
      clear * - ev wr c1 lo hiH
      omega
     linarith
    ·have uv:9≤ r∧w+9≤ r+4:=by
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
  have rlo:16≤ H:=by clear * - range;omega
  have rhi:H≤16:=by clear * - range;omega
  let s:=2*K-w+3*i-4*v-b
  let y:=3*r-2*G
  obtain ⟨hs0,hy,hy',py,hy3,ext,va,sy,yi,ie⟩:=numMain50 qn50 b0 bi so src sv hwr h2r h5 s y rfl rfl
  clear qn50
  have cutU:0≤486288*s+511404*a+95772*H-460020*e+174192*v+2425896*i-1455132*b:=by
   clear * - he hi hv b0 bi ie ha va hs0 sy rlo rhi
   clear_value s
   by_cases vv:v=1
   ·have:=va vv
    omega
   by_cases ii:i=1
   ·by_cases bb:b=1<;>first | omega | (rcases numA7 ha with av|av|av|av|av|av|av|av<;>omega)
   by_cases ee:e=1<;>omega
  unfold s at cutU
  have cutW:0≤-568476*a+486288*y+66933*H-276012*e-1062576*v+2330856*i-1164852*b:=by
   clear * - he hi hv b0 bi ie ha va hy hy3 hy' py rlo rhi
   clear_value y
   by_cases vv:v=1
   ·have:=va vv
    omega
   by_cases ii:i=1
   ·by_cases bb:b=1<;>first | omega | (rcases numA7 ha with av|av|av|av|av|av|av|av<;>omega)
   rcases numA7 ha with av|av|av|av|av|av|av|av<;>by_cases ee:e=1<;>omega
  unfold y at cutW
  have cutY:0≤681*a+28033*y+68096*H-46002*e-49860*v+293049*i-162333*b:=by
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
    have cutUM3:0≤486288*s+511404*a-969*H-460020*e+174192*v+2425896*i-1455132*b:=by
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
    have cutUM5:0≤486288*s+511404*a-59967*H-460020*e+174192*v+2425896*i-1455132*b:=by
     clear * - he hi hv b0 bi ie ha va hs0 modL rlo rhi
     clear_value s
     rcases numOpt50 he hi hv b0 bi ie va with ⟨rfl,rfl,rfl,rfl,rfl⟩|⟨rfl,rfl,rfl,rfl⟩|⟨rfl,rfl,rfl,rfl⟩|⟨rfl,rfl,rfl,rfl⟩|⟨rfl,rfl,rfl,rfl⟩
     ·omega
     all_goals
      rcases numA4 ha with av|av|av|av|av<;>omega
    unfold s at cutUM5
    linarith
   ·have modH:(y+32)%3=0:=by clear * - yi h range;omega
    have cutWM1:0≤-568476*a+486288*y-11718*H-276012*e-1062576*v+2330856*i-1164852*b:=by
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
end ProximityPrize.SubmissionBinaryLower.B6430Wall1R
end
namespace ProximityPrize.SubmissionBinaryLower.B6430Wall1R.Point39
set_option maxHeartbeats 3600000
set_option maxRecDepth 5400
theorem beginG53 (t:Window)
  (db dt back δ H degR zDen degK degU degY nLow nOne nThree K c Λ xT V low joint S:ℤ)
  (hk:2*K=degK)
  (hc:4*c≤4*zDen+degY)
  (hl:Λ ≤ -H)
  (hx:4*xT≤8*zDen+degY)
  (hi:low≤nLow)
  (hs41:4*S≤21*(8*zDen+(degY-4*zDen))+12*max 0 (8*zDen+2*degK-4*degU-4*degR))
  (range:t.bound H)
  (minY:4*zDen+2*H≤ degY)
  (all: ∀ (t':ℤ) (P:Weight) (Q:ℤ),0≤ Q→Range43 t' H→(t'= -512→zDen=0)→P.V=0→0≤ P.A∧0≤ P.B∧P.C+4*Q≤ P.B →
   Valid49 t' gSpec45 P Q→0≤ P.score (K-2*db-dt) (degU-db-dt) (524288+zDen-degR+db) (524288+zDen) degY c Λ xT V zDen nThree low nOne joint S+Q*back)
  (guard: ∀ (t':ℤ) (P:Weight) (Q:ℤ),0≤ Q→Range43 t' H→(t'= -512→zDen=0)→P.V=0→0≤ P.A∧0≤ P.B∧P.C+4*Q≤ P.B →
   Valid51 t' gSpec45 P Q→0≤ P.score (K-2*db-dt) (degU-db-dt-δ) (524288+zDen-degR+db-δ) (524288+zDen) degY c Λ xT V zDen nThree low nOne joint S+Q*(back+4*δ+8*dt)):
  (H=16 ∧ Early53 db dt back δ degR zDen degK degU degY nLow nOne nThree) ∨
  (32≤H∧Guard53 (min H 2048) db dt back δ degR zDen degK degU degY nLow nOne nThree):=by
 by_cases hh:H=16
 ·left
  refine ⟨hh,?_⟩
  have paid0:=all 16 ⟨1043499360,1483606285,727803222,764886300,859292725,135533047,101667410,0,0,0,3080560000,6448000000,3194642842,0,39801855⟩ 0 (by decide) (by simpa [Range43] using hh) (fun h=> by omega) rfl (by decide) validG4816Score62.fee49
  simp only[Weight.score] at paid0
  have level:16≤ H:=by clear * - hh;omega
  have b0:4*zDen+32≤ degY:=by exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f3 _fqk0 0 ζ minY level)
  rcases le_total (8*zDen+2*degK-4*degU-4*degR) 0 with cut|cut
  ·rw[max_eq_left cut] at hs41
   have q0:3130403323155584+2085270080*zDen+2465798898*degY+12322240000*nThree+12778571368*nOne≤2086998720*(degK-4*db-2*dt)+5934425140*(degU-db-dt)+2911212888*(degR-db)+25792000000*nLow:=by
    linarith only[hk,hc,hl,hi,paid0,hs41,level]
   exact ⟨by exact_mod_cast b0,.inl ⟨by exact_mod_cast cut,by exact_mod_cast q0⟩⟩
  ·rw[max_eq_right cut] at hs41
   have q0:3130403323155584-1735708000*zDen+2465798898*degY+12322240000*nThree+12778571368*nOne≤3042243240*(degK-4*db-2*dt)+4023936100*(degU-db-dt)+1000723848*(degR-db)+25792000000*nLow:=by
    linarith only[hk,hc,hl,hi,paid0,hs41,level]
   exact ⟨by exact_mod_cast b0,.inr ⟨by exact_mod_cast cut,by exact_mod_cast q0⟩⟩
 have h32:32≤ H:=by
  clear * - range hh
  cases t<;>simp only[Window.bound] at range<;>omega
 right
 refine ⟨h32,?_,?_,?_⟩
 ·intro hp
  have hh:H=32:=by clear * - hp;omega
  have paidS:=guard 32 ⟨342977477,488534454,202262233,258914472,831511727,5259253,25844542,1253704,0,0,999999998,1000000512,38514443,0,16863924⟩ 4472571 (by decide) (by simpa [Range43] using hh) (fun h=> by omega) rfl (by decide) validSphere51row2
  simp only[Weight.score] at paidS
  have level:32≤ H:=by clear * - hh;omega
  constructor
  ·intro cutQ
   have cut:8*zDen+2*degK-4*degU-4*degR≤0:=by exact_mod_cast cutQ
   rw[max_eq_left cut] at hs41
   have fee:967160957345536+397070560*zDen+2965391547*degY+5507006564*db+3182925452*dt+1073527748*δ+3999999992*nThree+154057772*nOne≤685954954*degK+1954137816*degU+809048932*degR+4000002048*nLow+17890284*back:=by
    linarith only[hk,hc,hl,hi,hx,paidS,hs41,level]
   exact_mod_cast fee
  ·intro cutQ
   have cut:0≤8*zDen+2*degK-4*degU-4*degR:=by exact_mod_cast cutQ
   rw[max_eq_right cut] at hs41
   have fee:967160957345536-1221866144*zDen+2965391547*degY+5507006564*db+3182925452*dt+1073527748*δ+3999999992*nThree+154057772*nOne≤1090689130*degK+1144669464*degU-419420*degR+4000002048*nLow+17890284*back:=by
    linarith only[hk,hc,hl,hi,hx,paidS,hs41,level]
   exact_mod_cast fee
 ·intro hp
  have hh:H=64:=by clear * - hp;omega
  have paidS:=guard 64 ⟨282280080,404855930,169839572,217559213,687135806,10298078,21354053,1497627,0,0,826391150,1000000512,277251146,0,14183361⟩ 3758745 (by decide) (by simpa [Range43] using hh) (fun h=> by omega) rfl (by decide) validSphere51row4
  simp only[Weight.score] at paidS
  have level:64≤ H:=by clear * - hh;omega
  constructor
  ·intro cutQ
   have cut:8*zDen+2*degK-4*degU-4*degR≤0:=by exact_mod_cast cutQ
   rw[max_eq_left cut] at hs41
   have fee:406219801698944+152509744*zDen+1219448469*degY+2278511324*db+1314132100*dt+439962756*δ+1652782300*nThree+554502292*nOne≤282280080*degK+809711860*degU+339679144*degR+2000001024*nLow+7517490*back:=by
    linarith only[hk,hc,hl,hi,hx,paidS,hs41,level]
   exact_mod_cast fee
  ·intro cutQ
   have cut:0≤8*zDen+2*degK-4*degU-4*degR:=by exact_mod_cast cutQ
   rw[max_eq_right cut] at hs41
   have fee:406219801698944-528291584*zDen+1219448469*degY+2278511324*db+1314132100*dt+439962756*δ+1652782300*nThree+554502292*nOne≤452480412*degK+469311196*degU-721520*degR+2000001024*nLow+7517490*back:=by
    linarith only[hk,hc,hl,hi,hx,paidS,hs41,level]
   exact_mod_cast fee
 ·intro hp
  have hh:H=128:=by clear * - hp;omega
  have paidS:=guard 128 ⟨284149130,403619219,167467967,223408676,687768145,11064048,23211629,2001171,0,0,827153274,1000000512,280932892,0,13839864⟩ 3766907 (by decide) (by simpa [Range43] using hh) (fun h=> by omega) rfl (by decide) validSphere51row6
  simp only[Weight.score] at paidS
  have level:128≤ H:=by clear * - hh;omega
  constructor
  ·intro cutQ
   have cut:8*zDen+2*degK-4*degU-4*degR≤0:=by exact_mod_cast cutQ
   rw[max_eq_left cut] at hs41
   have fee:819739617974784+340692436*zDen+2447370217*degY+4557541784*db+2630532372*dt+884334496*δ+3308613096*nThree+1123731568*nOne≤568298260*degK+1614476876*degU+669871868*degR+4000002048*nLow+15067628*back:=by
    linarith only[hk,hc,hl,hi,hx,paidS,hs41,level]
   exact_mod_cast fee
  ·intro cutQ
   have cut:0≤8*zDen+2*degK-4*degU-4*degR:=by exact_mod_cast cutQ
   rw[max_eq_right cut] at hs41
   have fee:819739617974784-987934508*zDen+2447370217*degY+4557541784*db+2630532372*dt+884334496*δ+3308613096*nThree+1123731568*nOne≤900454996*degK+950163404*degU+5558396*degR+4000002048*nLow+15067628*back:=by
    linarith only[hk,hc,hl,hi,hx,paidS,hs41,level]
   exact_mod_cast fee
theorem beginP53 (t:Window)
  (H degR zDen degK degU degY nLow nOne nThree K c Λ xT V low joint S:ℤ)
  (db dt back:ℤ) (dbn:0≤ db) (dtn:0≤ dt)
  (hk:2*K=degK)
  (hc:4*c≤4*zDen+degY)
  (hl:Λ ≤ -H)
  (hx:4*xT≤8*zDen+degY)
  (hi:low≤nLow)
  (hs41:4*S≤24*(8*zDen+(degY-4*zDen))+8*max 0 (8*zDen+2*degK-4*degU-4*degR))
  (range:t.bound H)
  (minY:4*zDen+2*H≤ degY)
  (all: ∀ (t':ℤ) (P:Weight) (Q:ℤ),0≤ Q→Range43 t' H→(t'= -512→zDen=0)→P.V=0 →
   ValidP50 t' pSpec45 P Q→0≤ P.A∧0≤ P.B∧P.C+4*Q≤ P.B→0≤ P.score (K-2*db-dt) (degU-db-dt) (524288+zDen-degR+db) (524288+zDen) degY c Λ xT V zDen nThree low nOne joint S+Q*back)
  (credit65:H=16→ledgerF65 degR zDen degK degU degY nLow nOne nThree):
  H=16 ∨ 32≤H:=by
 have lo:16≤H:=by
  clear * - range
  cases t<;>simp only[Window.bound] at range<;>omega
 by_cases eq:H=16
 ·exact Or.inl eq
 right
 clear * - range eq
 cases t<;>simp only[Window.bound] at range<;>omega
