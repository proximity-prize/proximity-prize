import ProximityPrize.SubmissionBinaryLower.GroupOfNativeCompanionCuts6430
import ProximityPrize.SubmissionBinaryLower.GroupOfCutC45
set_option Elab.async false
set_option linter.all false
section
section
set_option maxHeartbeats 6000000
set_option maxRecDepth 6800
namespace ProximityPrize.SubmissionBinaryLower.ubQ.ucs
variable {o g a h y m k Q l R T θ G j d Z π₀ zd i e b v:ℤ}
local notation "Rows" => AlphaCompanionOrderRows o g a h y m k Q l R T θ G j d Z π₀ zd i e
section
variable {r s:ℤ}
end
end ProximityPrize.SubmissionBinaryLower.ubQ.ucs
end
section
set_option maxHeartbeats 1200000
set_option maxRecDepth 6800
namespace ProximityPrize.SubmissionBinaryLower.ubQ.ucs
variable {o g a h y m k Q l R T θ G j d Z π₀ zd i e b v:ℤ}
local notation "Rows" => AlphaCompanionOrderRows o g a h y m k Q l R T θ G j d Z π₀ zd i e
section
end
section
end
section
lemma tilt41 (p:Rows)(yy:y=j)(gg:G=g)(g0:0≤ g)(am:l≤2*Z-o)(ag:l%2=y)(q:(k+2*a)%4=0)(c:0≤ T+k+3*i)(ac:o+g-a-R-(max 0 (θ-(m+1)/2-a-e+i)+1)/2≤Q)(ae:e=1 → y=(if 0< g then 1 else 0))(ad:(R-T)%4=0)(go:(g-zd)%4=0)(H ξ ψ:ℤ)(hn:0≤ H)(hc:H+i≤1)(xe:4*ξ=k+4*H-2*a-4*R)(ye:4*ψ=θ-l-2*a-4*R)(lc:T-ψ%2≤ v)(lv:T+ξ-ξ%2-ψ≤ v) :
  0≤4*k-2*l+a+13*i+zd+2*v:=by
 by_contra bad
 have hm:=p.plane
 have hu:=p.plane_upper
 have kd:=p.determinant
 have hl:=p.companion
 have ha:=p.leading
 have hh:=p.middle
 have hy:0≤ y∧y≤1:=by have:=p.source;omega
 have b:0≤ i∧i≤ e∧e≤1:=by have:=p.site;omega
 have w:o=2*d+y:=by have:=p.second_factor;omega
 have hf:=p.factor
 have r:=p.wronskian
 have f:=p.denominator
 have kk:m-2*i≤k:=by clear*-kd;omega
 have x0:2*θ-m≥0:=by omega
 have ak:0<2*m-θ∨k+2*i=0:=by
  clear*-hl q ha hm kk lc c bad b f
  omega
 rcases ak with heavy|shallow
 ·rw[max_eq_right heavy.le] at hl
  have n:5*(k+2*i-m)+3*(2*m-θ+2*i-l)+(2*θ-m)+2*a+2*zd+4*H+4*(T+k+3*i)<4+2*i :=
   by clear*-lv bad xe ye c;omega
  have t:0≤ k+2*i-m∧0≤2*m-θ+2*i-l:=by clear*-kk hl;omega
  have hp:=p.polar
  have ab:H=0:=by clear*-t n x0 ha f hn c hc b;omega
  have s:k+2*i=m:=by
   clear*-n x0 ha f hn c t heavy kd q b
   omega
  have an:0< Z → Z ≤ max (-(zd+R)) (-(g+T)):=by intro z;have h:=(p.second_companion z).1;rwa [gg] at h
  have hq:=p.second_wronskian
  have fee:a≤2*o+y+i:=by clear*-hh hf;omega
  have x:θ-m<(m+1)/2:=by
   clear*-s n x0 ha f hn c t heavy kd q b ae go r w hy g0 fee
   grind -ring
  have x:=hp x
  have ll:l=2*m-θ+2*i:=by clear*-s n x0 ha f hn c t b ag r w;omega
  have eq:2*θ=m∧ψ=0∧ξ%2=1:=by
   clear*-s ll n x0 ha f ab c x xe ye lv bad b q
   by_cases it:i=0<;>by_cases aa:a=0<;>omega
  have y1:y=1:=by clear*-eq w r s xe x ab hy;omega
  have al:4*g≥y+m+i-a:=by
   have z:max 0 (θ-(m+1)/2-a-e+i)=0:=by clear*-eq ha b;omega
   rw[z] at ac
   clear*-ac gg hq w x r
   omega
  have ah:i=1∧a=0∧o= -1:=by
   clear*-eq b al r ha y1 w fee s q n f ab c t;omega
  have af:zd=0∨zd=1∨zd=2:=by clear*-s n x0 ha f hn c t b;omega
  clear*-ah go ad c eq n s x0 f ab x r ll ha af
  rcases af with z|z|z<;>omega
 ·have m0:m=0:=by clear*-kk hm shallow;omega
  have aj:l≤2*i∧a+zd≤2:=by
   clear*-hl m0 hu shallow lc c bad b f ha q;omega
  have tl : -i≤ T:=by clear*-shallow c;omega
  have ro:=p.polar_lower
  have fee:a≤2*o+y+i:=by clear*-hh hf;omega
  have ai:i=1 → y=(if 0< g then 1 else 0):=by
   intro ii;exact ae (by clear*-ii b;omega)
  have pz:0< Z → Z ≤ max (-(zd+R)) (-(g+T)):=by intro z;have h:=(p.second_companion z).1;rwa [gg] at h
  clear*-am pz ag hc tl bad shallow lc q f xe ye aj r w hy m0 ro hu ad go ai fee ha b lv g0
  by_cases I:i=0<;>by_cases G0:g=0<;>grind -ring
end
end ProximityPrize.SubmissionBinaryLower.ubQ.ucs
end
section
set_option maxHeartbeats 3000000
set_option maxRecDepth 6800
namespace ProximityPrize.SubmissionBinaryLower.ubQ.ucs
variable {o g a h y m k Q l R T θ G j d Z π₀ zd i e b v:ℤ}
local notation "Rows" => AlphaCompanionOrderRows o g a h y m k Q l R T θ G j d Z π₀ zd i e
lemma uDAE (p:Rows)(yy:y=j)(x:0≤ b∧b≤ i)(t:k%2=0)(o:0≤ T+k+3*i)(boost:b=1 → a=0 → m+1≤k+2*i)(ab:e=1 → y=(if 0< g then 1 else 0))(ro : -π₀-1+e≤4*R)(l:R+T-(R+T)%2≤v) :
  0≤6*k+3*a-a%2+20*i-2*b+4*v:=by
 by_contra bad
 have ha:=p.leading
 have hh:=p.middle
 have n:=p.plane
 have mt:=p.plane_upper
 have d:=p.determinant
 have c:=p.site
 have hi:0≤ i∧i≤1:=by clear*-c;omega
 have rl:=p.polar_lower
 have q:=p.quartic
 have pol : -m-2*i-2*a≤4*R:=by clear*-mt rl n;omega
 have s:k+(a-a%2)+4*i-2*b<4:=by
  clear*-d pol l o bad;omega
 have r:0≤ k+2*i∧0≤ a-a%2:=by clear*-ha d n;omega
 have bound:m=0 → -a-3*i-1+e≤4*R:=by
  intro z;clear*-ro q z c hh ha;omega
 have aa:i=0∧k=2∧m=2∧a=1∧R= -1:=by
  clear*-s ha d hi n t x l o bad boost bound c pol r
  by_cases w:m=0
  ·have h:=bound w
   clear*-h w c s ha d t x l o bad boost r
   rcases c with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩<;>by_cases K:k= -2<;>by_cases A:a=0<;>by_cases B:a=1<;>by_cases KK:k=0<;>omega
  ·clear*-w s ha d hi n t x l o bad boost pol r
   by_cases I:i=0<;>by_cases A:a=0<;>by_cases B:a=1<;>by_cases K:k=0<;>omega
 have th:θ=1:=by clear*-mt rl aa;omega
 have ep:=p.parity37
 have f:=p.factor
 have wk:=p.wronskian
 have hd:=p.second_factor
 have hj:=p.second_source
 clear*-aa th c ep f wk hd hj yy ab hh
 omega
