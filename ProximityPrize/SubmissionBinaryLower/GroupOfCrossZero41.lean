import ProximityPrize.SubmissionBinaryLower.GroupOfNativeCompanionCuts6430
import ProximityPrize.SubmissionBinaryLower.GroupOfCutC45
set_option Elab.async false
set_option linter.all false
section
section
set_option maxHeartbeats 6000000
set_option maxRecDepth 6800
namespace ProximityPrize.SubmissionBinaryLower.ubQ.O5
variable {o g a h y m k Q l R T θ G j d Z π₀ zd i e b v:ℤ}
local notation "Rows" => asK o g a h y m k Q l R T θ G j d Z π₀ zd i e
section
variable {r s:ℤ}
end
end ProximityPrize.SubmissionBinaryLower.ubQ.O5
end
section
set_option maxHeartbeats 1200000
set_option maxRecDepth 6800
namespace ProximityPrize.SubmissionBinaryLower.ubQ.O5
variable {o g a h y m k Q l R T θ G j d Z π₀ zd i e b v:ℤ}
local notation "Rows" => asK o g a h y m k Q l R T θ G j d Z π₀ zd i e
section
end
section
end
section
lemma bgU (p:Rows) (yy:y=j) (gg:G=g) (g0:0<=g)
  (wa:l<=2*Z-o) (W:l%2=y) (f:(k+2*a)%4=0) (w:0<=T+k+3*i)
  (B:o+g-a-R-(max 0 (θ-(m+1)/2-a-e+i)+1)/2<=Q)
  (K:e=1->y=(if 0< g then 1 else 0))
  (J:(R-T)%4=0) (go:(g-zd)%4=0) (H ξ ψ:ℤ) (V:0<=H) (hc:H+i<=1)
  (xe:4*ξ=k+4*H-2*a-4*R) (ye:4*ψ=θ-l-2*a-4*R)
  (lc:T-ψ%2<=v) (lv:T+ξ-ξ%2-ψ<=v):
  0<=4*k-2*l+a+13*i+zd+2*v:=by
 by_contra x
 have hm:=p.plane
 have hu:=p.plane_upper
 have kd:=p.determinant
 have hl:=p.OU
 have t:=p.leading
 have hh:=p.middle
 have hy:0<=y/\y<=1:=by have:=p.source;omega
 have u:0<=i/\i<=e/\e<=1:=by have:=p.site;omega
 have P:o=2*d+y:=by have:=p.second_factor;omega
 have hf:=p.factor
 have r:=p.wronskian
 have A:=p.denominator
 have kk:m-2*i<=k:=by clear*-kd;omega
 have O:2*θ-m>=0:=by omega
 have U:0<2*m-θ\/k+2*i=0:=by
  clear*-hl f t hm kk lc w x u A
  omega
 rcases U with q|b
 ·rw[max_eq_right q.le] at hl
  have n:5*(k+2*i-m)+3*(2*m-θ+2*i-l)+(2*θ-m)+2*a+2*zd+4*H+4*(T+k+3*i)<4+2*i:=
   by clear*-lv x xe ye w;omega
  have c:0<=k+2*i-m/\0<=2*m-θ+2*i-l:=by clear*-kk hl;omega
  have hp:=p.polar
  have E:H=0:=by clear*-c n O t A V w hc u;omega
  have s:k+2*i=m:=by
   clear*-n O t A V w c q kd f u
   omega
  have wb:0< Z->Z<=max (-(zd+R)) (-(g+T)):=by intro z;have h:=(p.second_companion z).1;rwa [gg] at h
  have hq:=p.second_wronskian
  have D:a<=2*o+y+i:=by clear*-hh hf;omega
  have S:θ-m<(m+1)/2:=by
   clear*-s n O t A V w c q kd f u K go r P hy g0 D
   grind -ring
  have S:=hp S
  have ll:l=2*m-θ+2*i:=by clear*-s n O t A V w c u W r P;omega
  have eq:2*θ=m∧ψ=0∧ξ%2=1:=by
   clear*-s ll n O t A E w S xe ye lv x u f
   by_cases it:i=0<;>by_cases aa:a=0<;>omega
  have y1:y=1:=by clear*-eq P r s xe S E hy;omega
  have F:4*g>=y+m+i-a:=by
   have z:max 0 (θ-(m+1)/2-a-e+i)=0:=by clear*-eq t u;omega
   rw[z] at B
   clear*-B gg hq P S r
   omega
  have C:i=1/\a=0/\o= -1:=by
   clear*-eq u F r t y1 P D s f n A E w c;omega
  have L:zd=0\/zd=1\/zd=2:=by clear*-s n O t A V w c u;omega
  clear*-C go J w eq n s O A E S r ll t L
  rcases L with z|z|z<;>omega
 ·have m0:m=0:=by clear*-kk hm b;omega
  have N:l<=2*i/\a+zd<=2:=by
   clear*-hl m0 hu b lc w x u A t f;omega
  have tl: -i<=T:=by clear*-b w;omega
  have ro:=p.polar_lower
  have D:a<=2*o+y+i:=by clear*-hh hf;omega
  have M:i=1->y=(if 0< g then 1 else 0):=by
   intro ii;exact K (by clear*-ii u;omega)
  have pz:0< Z->Z<=max (-(zd+R)) (-(g+T)):=by intro z;have h:=(p.second_companion z).1;rwa [gg] at h
  clear*-wa pz W hc tl x b lc f A xe ye N r P hy m0 ro hu J go M D t u lv g0
  by_cases I:i=0<;>by_cases G0:g=0<;>grind -ring
end
end ProximityPrize.SubmissionBinaryLower.ubQ.O5
end
section
set_option maxHeartbeats 3000000
set_option maxRecDepth 6800
namespace ProximityPrize.SubmissionBinaryLower.ubQ.O5
variable {o g a h y m k Q l R T θ G j d Z π₀ zd i e b v:ℤ}
local notation "Rows" => asK o g a h y m k Q l R T θ G j d Z π₀ zd i e
lemma mgA (p:Rows) (yy:y=j) (G:0<=b/\b<=i)
  (o:k%2=0) (E:0<=T+k+3*i)
  (lI:b=1->a=0->m+1<=k+2*i)
  (C:e=1->y=(if 0< g then 1 else 0))
  (Q: -π₀-1+e<=4*R)
  (c:R+T-(R+T)%2<=v):
  0<=6*k+3*a-a%2+20*i-2*b+4*v:=by
 by_contra r
 have w:=p.leading
 have H:=p.middle
 have D:=p.plane
 have L:=p.plane_upper
 have x:=p.determinant
 have u:=p.site
 have J:0<=i/\i<=1:=by clear*-u;omega
 have M:=p.polar_lower
 have q:=p.quartic
 have t: -m-2*i-2*a<=4*R:=by clear*-L M D;omega
 have l:k+(a-a%2)+4*i-2*b<4:=by
  clear*-x t c E r;omega
 have d:0<=k+2*i/\0<=a-a%2:=by clear*-w x D;omega
 have n:m=0 → -a-3*i-1+e<=4*R:=by
  intro z;clear*-Q q z u H w;omega
 have s:i=0/\k=2/\m=2/\a=1/\R= -1:=by
  clear*-l w x J D o G c E r lI n u t d
  by_cases zero:m=0
  ·have h:=n zero
   clear*-h zero u l w x o G c E r lI d
   rcases u with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩<;>by_cases K:k= -2<;>by_cases A:a=0<;>by_cases B:a=1<;>by_cases V:k=0<;>omega
  ·clear*-zero l w x J D o G c E r lI t d
   by_cases I:i=0<;>by_cases A:a=0<;>by_cases B:a=1<;>by_cases K:k=0<;>omega
 have S:θ=1:=by clear*-L M s;omega
 have N:=p.parity37
 have f:=p.factor
 have U:=p.wronskian
 have O:=p.second_factor
 have P:=p.second_source
 clear*-s S u N f U O P yy C H
 omega
