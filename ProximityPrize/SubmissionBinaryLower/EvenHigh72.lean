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
theorem even_high72 (h:EvenSlot72 true i b v k r e w a g c D):
  26*v-23*i-3*b≤13*k+8*r-10*w-12*e+(a-a%2)+2*c-2*g+16*D:=by
  obtain ⟨⟨⟨ii,bi,bn,vn,iv,en,eu,er,rn,kn,so⟩,an,av,cn,km,gd,cs⟩,gn,hc,fr⟩:=h
  simp only[if_true] at fr
  obtain ⟨z,u,n,_,_,zn,_,zd,ord,lo,parts⟩:=fr
  norm_num at parts zd ord
  rcases parts with ⟨zero,wi,neg,three,away⟩|⟨gp,zz,ve,pp⟩
  ·subst g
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
   have v3:v=1→3≤r:=by intro h;specialize ve h;specialize vr h;omega
   clear * - v3 d2 re k3 ke nr ii bi bn iv vn en eu er rn kn kr hgc cn an
   by_cases hv:v=1
   ·specialize v3 hv;omega
   by_cases rs:r≤2 <;> omega
  rcases cs with hw|⟨we,wu,wp,hg⟩
  ·have hs:g≤r+i:=by clear * - wr hw an ii;omega
   have rg:15≤r:=by clear * - hs gd gp vn iv;omega
   have loD:-1≤D:=by clear * - lo;omega
   clear * - rg hw loD an ii iv vn bi bn eu en hgc ord zz so kn
   by_cases hn:u≤ -2
   ·omega
   by_cases hp:2≤u
   ·omega
   have lm: -1≤u:=by omega
   have hm:u≤1:=by omega
   interval_cases u <;> omega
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
  ·subst g
   have rg:21≤r:=by omega
   by_cases h:u≤4
   ·by_cases h3:u≤3 <;> omega
   by_cases h:u=5
   ·by_cases hv:v=1
    ·have hw:w-r≤18+i:=by omega
     omega
    have hw:w-r≤19+i:=by omega
    omega
   by_cases h:u=6
   ·by_cases hv:v=1 <;> omega
   by_cases h:u=7 <;> omega
  by_cases g48:g=48
  ·subst g
   by_cases h:u≤7
   ·by_cases h1:u≤6 <;> omega
   by_cases h2:u=8
   ·have rg:32≤r:=by omega
    by_cases hv:v=1
    ·have hw:w-r≤30+i:=by omega
     omega
    by_cases h3:r=32
    ·have he:e=0:=by omega
     by_cases hi:i=0 <;> omega
    have hw:w-r≤31+i:=by omega
    omega
   omega
  have loD:-1≤D:=by clear * - lo;omega
  by_cases g64:g=64
  ·subst g;omega
  by_cases g80:g=80
  ·subst g
   clear * - ord zz so ii iv vn bi bn wr an wl hgc eu en loD
   by_cases ul:u≤13 <;> omega
  have gbig:96≤g:=by clear * - ge gd g32 g48 g64 g80;omega
  clear * - so wr an ii iv vn bn bi wl eu en loD hgc gbig
  omega
end ProximityPrize.SubmissionBinaryLower.AlphaTerminalLog6430
