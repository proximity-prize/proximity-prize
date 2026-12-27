import ProximityPrize.SubmissionBinaryLower.EvenBase72
import ProximityPrize.SubmissionBinaryLower.TZH4New66
import ProximityPrize.SubmissionBinaryLower.Root67
import ProximityPrize.SubmissionBinaryLower.PayD53
set_option Elab.async false
set_option linter.all false
set_option maxHeartbeats 3600000
set_option maxRecDepth 6000
namespace ProximityPrize.SubmissionBinaryLower.AlphaTerminalLog6430
variable {i b v k r e w a g c D:ℤ}
theorem even_mid72 (h:EvenSlot72 true i b v k r e w a g c D):
  53*v-49*i-5*b≤28*k+15*r-21*w-31*e+5*(a-a%2)+7*c+35*(if 0<g then e else 0)-5*g+40*D:=by
  obtain ⟨⟨⟨ii,bi,bn,vn,iv,en,eu,er,rn,kn,so⟩,an,av,cn,km,gd,cs⟩,gn,hc,fr⟩:=h
  simp only[if_true] at fr
  obtain ⟨z,u,n,_,_,zn,_,zd,ord,lo,parts⟩:=fr
  norm_num at parts zd ord
  rcases parts with ⟨zero,wi,neg,three,away⟩|⟨gp,zz,ve,pp⟩
  ·subst g
   simp only[lt_self_iff_false,if_false]
   by_cases hv:v=1
   ·specialize three hv
    omega
   have hv0:v=0:=by omega
   have r3:r≤3*(k+i)-b-(k-r+w):=by omega
   have loD:-1≤D:=by omega
   by_cases hp:8≤k-r+w
   ·omega
   by_cases hm:k-r+w≤ -8
   ·omega
   have eq:k-r+w=0:=by omega
   have re:e≤r:=by clear * - rn er eu;omega
   have ke:e≤k+i:=by by_cases h:k+i=0 <;> omega
   omega
  have pos:0<g:=by clear * - gp;omega
  simp only[if_pos pos]
  have hgc:g≤c+16:=by clear * - hc;omega
  rcases pp with ⟨gr,wg,ff,w1,w2⟩|⟨kr,nd,vr,hu,hn,alt⟩|⟨wr,wl,ww,va⟩
  ·clear wg ff w1 w2
   rcases cs with hw|⟨we,wu,wp,hg⟩
   ·have rg:16≤r:=by clear * - gr gp gd;omega
    have loD:-1≤D:=by omega
    by_cases hp:8≤k-r+w
    ·by_cases h:k-r+w=8 <;> omega
    by_cases hm:k-r+w≤ -8
    ·by_cases h:k-r+w= -8 <;> omega
    have eq:k-r+w=0:=by omega
    omega
   rcases hg with hg|⟨ge,grc⟩
   ·subst g
    by_cases h:u≤1
    ·by_cases h':u≤0 <;> omega
    by_cases h':u=2 <;> omega
   by_cases g32:g=32
   ·subst g;omega
   by_cases g48:g=48
   ·subst g;omega
   omega
  ·have n2:8≤r ∨ 2≤n:=by clear * - alt kr ii iv vn kn an gd gp;omega
   have d2:8≤r ∨ 2≤D:=by clear * - n2 nd;omega
   have nr:0≤D:=by clear * - hn nd;omega
   have re:e≤r:=by clear * - rn er eu;omega
   have k3:r+4*v+b≤3*(k+i):=by clear * - kr so;omega
   have ke:e≤k+i:=by clear * - re k3 vn bn eu;by_cases h:k+i=0 <;> omega
   clear * - d2 re k3 ke nr ii bi bn iv vn en eu er rn kn kr hgc cn an
   by_cases rs:r≤2 <;> omega
  rcases cs with hw|⟨we,wu,wp,hg⟩
  ·have hs:g≤r+i:=by omega
   omega
  rcases hg with hg|⟨ge,gr⟩
  ·subst g
   by_cases hv:v=1
   ·specialize va hv
    by_cases h:u≤1
    ·by_cases h':u≤0 <;> omega
    by_cases h':u=2 <;> omega
   have hv0:v=0:=by omega
   have re:e≤r:=by clear * - rn er eu;omega
   have loD:-1≤D:=by omega
   have lead:a-1≤a-a%2:=by omega
   have wr0:w-r≤10+i:=by
    by_cases small:r≤10
    ·omega
    have h:12≤r+2*e:=by by_cases h:e=0 <;> omega
    omega
   clear * - hv0 ii iv bi bn an er en eu rn so ord lo re zz wr wl ww wu wp loD wr0 lead cn
   have kx:k=r-w+8*u:=by omega
   have ws:3*(w-r)≤16*u-r+3*i:=by omega
   have rs:96-16*u-3*i≤5*r:=by omega
   have il:i≤1:=by omega
   by_cases h:u≤0
   ·linarith only[rs,ws,kx,lead,wr,h,bn,ii,il,en,eu,cn,hv0,loD]
   by_cases h1:u=1
   ·have hr:16≤r:=by omega
    have w0:w-r≤ i :=by omega
    omega
   by_cases h2:u=2
   ·have hr:13≤r:=by omega
    have w0:w-r≤6+i:=by omega
    by_cases q1:w-r=6+i
    ·by_cases hr1:r=13
     ·by_cases hi:i=0 <;> omega
     by_cases hr2:r=14
     ·by_cases hi:i=0 <;> omega
     omega
    omega
   by_cases h3:u=3
   ·by_cases q1:w-r=10+i
    ·by_cases hr1:r=11
     ·by_cases hi:i=0 <;> omega
     by_cases hr2:r=12
     ·by_cases hi:i=0 <;> omega
     have hr:13≤r:=by omega
     omega
    omega
   omega
  by_cases g32:g=32
  ·subst g;omega
  by_cases g48:g=48
  ·subst g
   by_cases h:u≤7
   ·by_cases h1:u≤6 <;> omega
   by_cases h2:u=8 <;> omega
  by_cases g64:g=64
  ·subst g;omega
  omega
end ProximityPrize.SubmissionBinaryLower.AlphaTerminalLog6430
