import ProximityPrize.SubmissionBinaryLower.BetaSite62
set_option Elab.async false
namespace ProximityPrize.SubmissionBinaryLower.BetaDirect6430.J60
open B6407NativePlace
set_option maxRecDepth 8000
set_option maxHeartbeats 6800000
theorem mixThirty063L0K0 {l:ℕ} {a H ρ τ y t φ i m:ℤ}
 (s:Site 0 l a H ρ τ y t φ i m) (dv:32∣τ) (jl:l=0):
 864759*(a%2)≤497871*(8*a+20*ρ-8*τ)+17032*H+494601*y-17427*τ+21785*max 0 (τ-32)+58874*φ+6927126+148240*i+814926*m:=by
 have ha:=s.ha;have ht:=s.ht;have tt:=s.intt;have hn:=s.nn;have mn:=s.mn
 have mh:=s.low (by decide);obtain ⟨d,pol⟩:=s.z rfl;have hy:=s.node (by decide)
 have f:=s.fl (by omega)
 have pl:=f.a jl
 clear s f
 have weak : -1≤φ:=by clear * - pl;omega
 by_cases lo:8*a+20*ρ-8*τ= -12
 ·rw[lo]
  by_cases zero:τ=0
  ·subst τ
   have aa:a=1:=by clear * - ha pol lo;omega
   have rr:ρ= -1:=by clear * - aa lo;omega
   omega
  have gt:0<τ:=by clear * - ht zero;omega
  have big:32≤τ:=by clear * - dv gt;omega
  rw[ite_eq_left gt] at hy
  subst y
  rw[max_eq_right (show 0≤τ-32 by omega)]
  have cap:a≤H+ 1:=by clear * - pol mh gt lo;omega
  by_contra bad
  have high:τ≤32:=by clear * - dv bad weak cap big mh hn mn;omega
  rcases (show τ= 32 by clear * - big dv high;omega) with eqτ
  ·subst τ
   have hh:H≤1:=by clear * - bad weak cap big mh hn mn;omega
   have aa:a≤2:=by clear * - lo pol hh;omega
   clear * - ha aa lo;omega
 have high: -8≤8*a+20*ρ-8*τ:=by clear * - d lo;omega
 have gg:a≤8*a+20*ρ-8*τ+H+14:=by clear * - pol mh high;omega
 clear * - high gg ht mh weak hn mn dv hy
 omega
theorem mixThirty063L0K1 {l:ℕ} {a H ρ τ y t φ i m:ℤ}
 (s:Site 1 l a H ρ τ y t φ i m) (dv:32∣τ) (jl:l=0):
 864759*(a%2)≤497871*(8*a+20*ρ-8*τ)+17032*H+494601*y-17427*τ+21785*max 0 (τ-32)+58874*φ+3404929+148240*i+814926*m:=by
 have ha:=s.ha;have ht:=s.ht;have tt:=s.intt;have hn:=s.nn;have mn:=s.mn
 have mh:=s.low (by decide);obtain ⟨d,pol,pos,first,tr⟩:=s.o rfl;have hy:=s.node (by decide)
 have pay:=s.one rfl;have fresh1:=s.fresh1 rfl
 have f:=s.fl (by omega)
 have pl:=f.a jl
 clear f
 by_cases hrd:8*a+20*ρ-8*τ= -8∧0<τ
 ·obtain ⟨hard,gt⟩:=hrd;rw[ite_eq_left gt] at hy
  have hi:8≤τ:=by clear * - dv gt;omega
  have b:=s.hard (by omega) hi (Or.inl ⟨rfl,hard⟩)
  have hbA:=b.A jl
  clear b s
  have bound:a+1≤H:=(pos hard).2
  subst y
  rw[hard]
  obtain ⟨v,hv⟩:2∣ρ:=by clear * - hard;omega
  subst ρ
  have ea:a=τ-5*v-1:=by clear * - hard;omega
  have large:32≤τ:=by clear * - dv gt;omega
  rw[max_eq_right (show 0≤τ-32 by omega)]
  have weak : -1≤φ:=by clear * - pl;omega
  have charged:2≤a→1 ≤ i :=fun hm=>pay hm (by omega) (by omega)
  have hh:a+1≤t:=by clear * - tt bound;omega
  let z:=a+1+2*v-2*τ
  have linear:5*z=3*a+3-8*τ:=by dsimp only[z];clear * - ea;omega
  have fee:z<0→1≤a∨t+z<0→ -z≤φ∨t+z≤2*(φ+z+1):=hbA
  clear * - weak bound large ha hn mn hh linear fee tt charged
  by_cases lo:z<0
  ·by_cases hi:1≤a∨t+z<0
   ·rcases fee lo hi with low|high
    ·omega
    have flag:1≤a→25≤φ:=by clear * - high linear hh large;omega
    omega
   omega
  omega
 clear s
 have weak : -1≤φ:=by clear * - pl;omega
 by_cases lo:8*a+20*ρ-8*τ= -4
 ·rw[lo]
  by_cases zero:τ=0
  ·subst τ
   have aa:a=2∨a=7:=by clear * - ha pol lo;omega
   omega
  have gt:0<τ:=by clear * - ht zero;omega
  have big:32≤τ:=by clear * - dv gt;omega
  rw[ite_eq_left gt] at hy
  subst y
  rw[max_eq_right (show 0≤τ-32 by omega)]
  have cap:a≤H+ 2:=by clear * - pol mh gt lo;omega
  clear * - cap big weak mh hn mn;omega
 have high: 0≤8*a+20*ρ-8*τ:=by clear * - d lo pos hrd;omega
 have gg:a≤8*a+20*ρ-8*τ+H+14:=by clear * - pol mh high;omega
 clear * - high gg ht mh weak hn mn dv hy
 omega
theorem mixThirty063L0K2 {l:ℕ} {a H ρ τ y t φ i m:ℤ}
 (s:Site 2 l a H ρ τ y t φ i m) (dv:32∣τ) (jl:l=0):
 864759*(a%2)+(if 1≤a then 114671 else 0)≤497871*(8*a+20*ρ-8*τ)+17032*H+494601*y-17427*τ+21785*max 0 (τ-32)+58874*φ+148240*i+814926*m:=by
 have ha:=s.ha;have ht:=s.ht;have tt:=s.intt;have hn:=s.nn;have mn:=s.mn
 have mh:=s.mid (by decide);obtain ⟨d,pol,pos,mi,tr,no4⟩:=s.d rfl;have hy:=s.node (by decide)
 have pay:=s.two rfl
 have f:=s.fl (by omega)
 have pl:=f.a jl
 have fresh:=s.fresh rfl
 clear f
 by_cases hrd:8*a+20*ρ-8*τ= 0∧0<τ
 ·obtain ⟨hard,gt⟩:=hrd;rw[ite_eq_left gt] at hy
  have hi:8≤τ:=by clear * - dv gt;omega
  have b:=s.hard (by omega) hi (Or.inr ⟨rfl,hard⟩)
  have hbA:=b.A jl
  clear b s
  have bound:a+1≤H:=(pos hard).1 gt
  subst y
  rw[hard]
  obtain ⟨v,hv⟩:2∣ρ:=by clear * - hard;omega
  subst ρ
  have ea:a=τ-5*v:=by clear * - hard;omega
  have large:32≤τ:=by clear * - dv gt;omega
  rw[max_eq_right (show 0≤τ-32 by omega)]
  have weak : -1≤φ:=by clear * - pl;omega
  have hh:a+1≤t:=by clear * - tt bound;omega
  let z:=a+1+2*v-2*τ
  have linear:5*z=3*a+5-8*τ:=by dsimp only[z];clear * - ea;omega
  have fee:z<0→1≤a∨t+z<0→ -z≤φ∨t+z≤2*(φ+z+1):=hbA
  clear * - weak bound large ha hn mn hh linear fee tt
  by_cases lo:z<0
  ·by_cases hi:1≤a∨t+z<0
   ·rcases fee lo hi with low|high
    ·omega
    have flag:1≤a→24≤φ:=by clear * - high linear hh large;omega
    omega
   omega
  omega
 clear s
 have weak : -1≤φ:=by clear * - pl;omega
 by_cases corner:8*a+20*ρ-8*τ=0
 ·have z0:τ=0:=by clear * - corner hrd ht;omega
  have aa:=(pos corner).2 z0
  have rr:ρ=0:=by clear * - corner z0 aa;omega
  rw[corner]
  omega
 by_cases lo:8*a+20*ρ-8*τ= 4
 ·rw[lo]
  by_cases zero:τ=0
  ·subst τ
   omega
  have gt:0<τ:=by clear * - ht zero;omega
  have big:32≤τ:=by clear * - dv gt;omega
  rw[ite_eq_left gt] at hy
  subst y
  rw[max_eq_right (show 0≤τ-32 by omega)]
  have cap:a≤H+ 4:=by clear * - pol mh gt lo;omega
  clear * - cap big weak mh hn mn;omega
 have high: 8≤8*a+20*ρ-8*τ:=by clear * - d lo corner;omega
 have gg:a≤8*a+20*ρ-8*τ+H+14:=by clear * - pol mh high;omega
 clear * - high gg ht mh weak hn mn dv hy
 omega
theorem mixThirty063L0K3 {l:ℕ} {a H ρ τ y t φ i m:ℤ}
 (s:Site 3 l a H ρ τ y t φ i m) (dv:32∣τ) (jl:l=0):
 864759*(a%2)≤497871*(8*a+20*ρ-8*τ)+17032*H+494601*y-17427*τ+21785*max 0 (τ-32)+58874*φ-3588514+148240*i+814926*m:=by
 have ha:=s.ha;have ht:=s.ht;have tt:=s.intt;have hn:=s.nn;have mn:=s.mn
 have mh:=s.mid (by decide);obtain ⟨d,sim,tr⟩:=s.tri rfl;have hy:=s.node (by decide)
 have f:=s.fl (by omega)
 have pl:=f.a jl
 clear s f
 grind -ring (liaSteps:=4800) (splits:=34)
theorem mixThirty063L0K4 {l:ℕ} {a H ρ τ y t φ i m:ℤ}
 (s:Site 4 l a H ρ τ y t φ i m) (dv:32∣τ) (jl:l=0):
 864759*(a%2)≤497871*(8*a+20*ρ-8*τ)+17032*H+494601*y-17427*τ+21785*max 0 (τ-32)+58874*φ+148240*i+814926*m:=by
 have ha:=s.ha;have ht:=s.ht;have tt:=s.intt;have hn:=s.nn;have mn:=s.mn
 have mh:=s.mid (by decide);obtain ⟨⟨yl,yh⟩,yu,d,do0,pol,pos,mi,tr1,tr2⟩:=s.out rfl
 have f:=s.fl (by omega)
 have pl:=f.a jl
 have boost:=s.boost rfl
 have deep:=s.deep rfl
 clear f
 by_cases corner:8*a+20*ρ-8*τ=0
 ·have weak : -1≤φ:=by clear * - pl;omega
  by_cases zero:τ=0
  ·subst τ
   have even:a%2=0:=by clear * - do0 corner;omega
   rw[corner,even]
   have ge:a≤H+3*y:=by clear * - pol mh yl corner;omega
   by_cases big:4≤H
   ·clear * - weak big yl hn mn;omega
   by_cases yes:0<y
   ·clear * - weak yes mh hn mn;omega
   have eq:a=0:=by clear * - big yes ge ha corner;omega
   have rr:ρ=0:=by clear * - eq corner;omega
   omega
  have big:32≤τ:=by clear * - ht zero dv;omega
  have ey:=yu (by omega)
  subst y
  have ge:=(pos (by omega) corner).1
  rw[corner,max_eq_right (show 0≤τ-32 by omega)]
  by_cases more:a%2=1
  ·have hh:86≤a:=by have hi:=((pos (by omega) corner).2 more).2;omega
   have hi:87≤a:=by clear * - more hh;omega
   clear * - hi ge weak big hn mn;omega
  have even:a%2=0:=by omega
  rw[even]
  by_cases tp:0<t
  ·have hard:=s.extHard63 rfl (by omega) (by omega) corner tp
   have hh:a≤t:=by clear * - tt ge;omega
   let z:=a+0+ρ-2*τ
   have linear:5*z=3*a-8*τ:=by dsimp only[z];clear * - corner;omega
   have fee:z<0→1≤a∨t+z<0→ -z≤φ∨t+z≤2*(φ+z+1):=hard.A jl
   clear * - weak ge big ha hn mn hh linear fee tt
   by_cases lo:z<0
   ·by_cases hi:1≤a∨t+z<0
    ·rcases fee lo hi with low|high<;>omega
    omega
   omega
  have aa:a=0:=by clear * - tp tt mh ha;omega
  have large:160≤τ:=by clear * - big aa corner dv;omega
  have evenz:(a+0+ρ-2*τ)%2=0:=by clear * - aa corner;omega
  rw[evenz] at pl
  clear * - pl large mh hn mn;omega
 clear s
 have weak : -1≤φ:=by clear * - pl;omega
 by_cases lo:8*a+20*ρ-8*τ= 4
 ·rw[lo]
  by_cases zero:τ=0
  ·subst τ
   omega
  have gt:0<τ:=by clear * - ht zero;omega
  have big:32≤τ:=by clear * - dv gt;omega
  have ey:=yu gt
  subst y
  rw[max_eq_right (show 0≤τ-32 by omega)]
  have cap:a≤H+ 4:=by clear * - pol mh gt lo;omega
  clear * - cap big weak mh hn mn;omega
 have high: 8≤8*a+20*ρ-8*τ:=by clear * - d lo corner;omega
 have gg:a≤8*a+20*ρ-8*τ+H+14:=by clear * - pol mh high yh;omega
 clear * - high gg ht mh weak hn mn dv yl
 omega
theorem certmixThirty063 {h:ℤ} {l:ℕ} (level:h=32) (jl:l=0):
 Check ⟨497871,17032,0,494601,-17427,21785,58874⟩ tall h l:=by
 intro k a H ρ τ y t φ i m row dv
 subst h
 have cap:=row.kind
 interval_cases k
 ·have v0:=mixThirty063L0K0 row dv jl
  simp[Rate.pen,Rate.node,Mix.eval,tall];omega
 ·have v0:=mixThirty063L0K1 row dv jl
  simp[Rate.pen,Rate.node,Mix.eval,tall];omega
 ·have v0:=mixThirty063L0K2 row dv jl
  simp[Rate.pen,Rate.node,Mix.eval,tall];omega
 ·have v0:=mixThirty063L0K3 row dv jl
  simp[Rate.pen,Rate.node,Mix.eval,tall];omega
 ·have v0:=mixThirty063L0K4 row dv jl
  simp[Rate.pen,Rate.node,Mix.eval,tall];omega
theorem paymixThirty063 {W A R H Y₀ S U C B n0 n1 v den E i m h:ℤ} {l:ℕ}
 (b:Bounds W A R H Y₀ S U C B)
 (invoice:∀ (p:Mix) (r:Rate),Check p r h l→
    r.total (p.eval (8*A+20*R-8*(262144+U)) H A Y₀ (262144+U) C B) n0 n1 v den E i m)
 (level:h=32) (jl:l=0):
 Rate.paid tall 3999554 W n0 n1 v den E i m:=by
 have data:=invoice _ _ (certmixThirty063 level jl)
 obtain ⟨hm,hu,hy,he,hc,hn,hb,ha⟩:=b
 unfold Rate.paid;simp only[Rate.total,Mix.eval] at data
 rcases ha with ha|ha<;>linarith only[hm,hu,hy,he,hc,hn,hb,data,ha]
end ProximityPrize.SubmissionBinaryLower.BetaDirect6430.J60
