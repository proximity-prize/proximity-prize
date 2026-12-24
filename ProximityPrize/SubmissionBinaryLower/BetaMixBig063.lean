import ProximityPrize.SubmissionBinaryLower.BetaSite62
set_option Elab.async false
namespace ProximityPrize.SubmissionBinaryLower.BetaDirect6430.J60
open B6407NativePlace
set_option maxRecDepth 8000
set_option maxHeartbeats 6800000
theorem mixBig063L0K0 {l:ℕ} {a H ρ τ y t φ i m:ℤ}
 (s:Site 0 l a H ρ τ y t φ i m) (dv:64∣τ) (jl:l=0):
 877620*(a%2)≤499369*(8*a+20*ρ-8*τ)+5048*H+499368*y+16795*φ+6877097+122869*i+454277*m:=by
 have ha:=s.ha;have ht:=s.ht;have tt:=s.intt;have hn:=s.nn;have mn:=s.mn
 have mh:=s.low (by decide);obtain ⟨d,pol⟩:=s.z rfl;have hy:=s.node (by decide)
 have f:=s.fl (by omega)
 have pl:=f.a jl
 clear s f
 have weak : -1≤φ:=by clear * - pl;omega
 by_cases lo:8*a+20*ρ-8*τ= -12
 ·by_cases z:τ=0
  ·have aa:a=1:=by clear * - pol lo z ha;omega
   have rr:ρ= -1:=by clear * - aa lo z;omega
   omega
  have yy:y=1:=by clear * - z hy ht;omega
  rw[lo];omega
 have high: -8≤8*a+20*ρ-8*τ:=by clear * - lo d;omega
 clear * - weak hn mn mh hy high
 omega
theorem mixBig063L0K1 {l:ℕ} {a H ρ τ y t φ i m:ℤ}
 (s:Site 1 l a H ρ τ y t φ i m) (dv:64∣τ) (jl:l=0):
 877620*(a%2)≤499369*(8*a+20*ρ-8*τ)+5048*H+499368*y+16795*φ+3373696+122869*i+454277*m:=by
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
  have large:64≤τ:=by clear * - dv gt;omega
  have weak : -1≤φ:=by clear * - pl;omega
  have hh:a+1≤t:=by clear * - tt bound;omega
  let z:=a+1+2*v-2*τ
  have linear:5*z=3*a+3-8*τ:=by dsimp only[z];clear * - ea;omega
  have fee:z<0→1≤a∨t+z<0→ -z≤φ∨t+z≤2*(φ+z+1):=hbA
  have charged:2≤a→1 ≤ i :=fun hm=>pay hm (by omega) (by omega)
  have one:a=1→128≤τ:=by
   intro eq
   by_contra! hiτ
   have et:τ=64:=by clear * - dv hiτ large;omega
   clear * - ea et eq;omega
  have dense:a%2=1→0≤φ:=by clear * - pl;omega
  have bigH:z≥0→a%2=1→174≤H:=by
   intro lo odd
   by_cases high:128≤τ
   ·clear * - high lo linear bound;omega
   have et:τ=64:=by clear * - dv high large;omega
   have jp:2∣v:=by clear * - odd ea et;omega
   clear * - jp linear ea et bound lo;omega
  clear * - large weak hh linear fee bound charged one dense bigH tt hn mn ha
  by_cases lo:z<0
  ·by_cases cond:1≤a∨t+z<0
   ·rcases fee lo cond with left|right
    ·have oddcut:a%2=1→z≤ -2:=by clear * - lo linear;omega
     omega
    have strong:3≤a→51≤φ:=by clear * - right linear hh large;omega
    omega
   omega
  omega
 clear s
 have weak : -1≤φ:=by clear * - pl;omega
 have big : -4≤8*a+20*ρ-8*τ:=by clear * - pos hrd d;omega
 clear * - weak hn mn mh hy big
 omega
theorem mixBig063L0K2 {l:ℕ} {a H ρ τ y t φ i m:ℤ}
 (s:Site 2 l a H ρ τ y t φ i m) (dv:64∣τ) (jl:l=0):
 877620*(a%2)+(if 1≤a then 127167 else 0)≤499369*(8*a+20*ρ-8*τ)+5048*H+499368*y+16795*φ+122869*i+454277*m:=by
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
  have large:64≤τ:=by clear * - dv gt;omega
  have weak : -1≤φ:=by clear * - pl;omega
  have hh:a+1≤t:=by clear * - tt bound;omega
  let z:=a+1+2*v-2*τ
  have linear:5*z=3*a+5-8*τ:=by dsimp only[z];clear * - ea;omega
  have fee:z<0→1≤a∨t+z<0→ -z≤φ∨t+z≤2*(φ+z+1):=hbA
  clear * - large weak hh linear fee bound tt hn mn ha
  by_cases lo:z<0
  ·by_cases cond:1≤a∨t+z<0
   ·rcases fee lo cond with left|right<;>omega
   omega
  omega
 clear s
 have weak : -1≤φ:=by clear * - pl;omega
 by_cases corner:8*a+20*ρ-8*τ=0
 ·have z0:τ=0:=by clear * - corner hrd ht;omega
  have aa:=(pos corner).2 z0
  have rr:ρ=0:=by clear * - corner z0 aa;omega
  rw[corner];omega
 have big:4≤8*a+20*ρ-8*τ:=by clear * - d corner;omega
 clear * - weak hn mn mh hy big
 omega
theorem mixBig063L0K3 {l:ℕ} {a H ρ τ y t φ i m:ℤ}
 (s:Site 3 l a H ρ τ y t φ i m) (dv:64∣τ) (jl:l=0):
 877620*(a%2)≤499369*(8*a+20*ρ-8*τ)+5048*H+499368*y+16795*φ-3573933+122869*i+454277*m:=by
 have ha:=s.ha;have ht:=s.ht;have tt:=s.intt;have hn:=s.nn;have mn:=s.mn
 have mh:=s.mid (by decide);obtain ⟨d,sim,tr⟩:=s.tri rfl;have hy:=s.node (by decide)
 have f:=s.fl (by omega)
 have pl:=f.a jl
 clear s f
 have weak : -1≤φ:=by clear * - pl;omega
 clear * - weak hn mn mh hy d
 omega
theorem mixBig063L0K4 {l:ℕ} {a H ρ τ y t φ i m:ℤ}
 (s:Site 4 l a H ρ τ y t φ i m) (dv:64∣τ) (jl:l=0):
 877620*(a%2)≤499369*(8*a+20*ρ-8*τ)+5048*H+499368*y+16795*φ+122869*i+454277*m:=by
 have ha:=s.ha;have ht:=s.ht;have tt:=s.intt;have hn:=s.nn;have mn:=s.mn
 have mh:=s.mid (by decide);obtain ⟨⟨yl,yh⟩,yu,d,do0,pol,pos,mi,tr1,tr2⟩:=s.out rfl
 have f:=s.fl (by omega)
 have pl:=f.a jl
 have boost:=s.boost rfl
 have deep:=s.deep rfl
 clear f
 have weak : -1≤φ:=by clear * - pl;omega
 by_cases corner:8*a+20*ρ-8*τ=0
 ·rw[corner]
  have ge:a≤H+3*y:=by clear * - pol mh yl corner;omega
  by_cases zero:τ=0
  ·subst τ
   have even:a%2=0:=by clear * - do0 corner;omega
   rw[even]
   by_cases big:4≤H
   ·clear * - weak big yl hn mn;omega
   by_cases yes:0<y
   ·clear * - weak yes mh hn mn;omega
   have eq:a=0:=by clear * - big yes ge ha corner;omega
   have rr:ρ=0:=by clear * - eq corner;omega
   omega
  have large:64≤τ:=by clear * - ht dv zero;omega
  have ey:=yu (by omega)
  subst y
  by_cases odd:a%2=1
  ·have hh:=((pos (by omega) corner).2 odd).2
   have high:179≤a:=by
    by_cases hi:128≤τ
    ·clear * - hi hh;omega
    have eq:τ=64:=by clear * - hi dv large;omega
    subst τ
    obtain ⟨v,hv⟩:2∣ρ:=by clear * - corner;omega
    subst ρ
    have g:a=64-5*v:=by clear * - corner;omega
    have j:v%2=1:=by clear * - g odd;omega
    clear * - j g hh;omega
   clear * - high ge weak hn mn;omega
  have even:a%2=0:=by omega
  rw[even]
  by_cases hi:4≤H
  ·clear * - hi weak hn mn;omega
  by_cases tp:0<t
  ·have D:=s.extHard63 rfl (by omega) (by omega) corner tp
   have fee:=D.A jl (by omega) (Or.inr (by omega))
   omega
  have aa:a=0:=by clear * - tp tt mh ha;omega
  have parity:(a+0+ρ-2*τ)%2=0:=by clear * - aa corner;omega
  rw[parity] at pl
  clear * - mh pl hn mn;omega
 have large:4≤8*a+20*ρ-8*τ:=by clear * - corner d;omega
 clear * - large weak hn mn yl mh
 omega
theorem certmixBig063 {h:ℤ} {l:ℕ} (level:64∣h) (jl:l=0):
 Check ⟨499369,5048,0,499368,0,0,16795⟩ ⟨6877097,3373696,3573933,877620,122869,127167,454277⟩ h l:=by
 intro k a H ρ τ y t φ i m row dv
 have dw:=level.trans dv
 have cap:=row.kind
 interval_cases k
 ·have v0:=mixBig063L0K0 row dw jl
  simp[Rate.pen,Rate.node,Mix.eval];omega
 ·have v0:=mixBig063L0K1 row dw jl
  simp[Rate.pen,Rate.node,Mix.eval];omega
 ·have v0:=mixBig063L0K2 row dw jl
  simp[Rate.pen,Rate.node,Mix.eval];omega
 ·have v0:=mixBig063L0K3 row dw jl
  simp[Rate.pen,Rate.node,Mix.eval];omega
 ·have v0:=mixBig063L0K4 row dw jl
  simp[Rate.pen,Rate.node,Mix.eval];omega
theorem paymixBig063 {W A R H Y₀ S U C B n0 n1 v den E i m h:ℤ} {l:ℕ}
 (b:Bounds W A R H Y₀ S U C B)
 (invoice:∀ (p:Mix) (r:Rate),Check p r h l→
    r.total (p.eval (8*A+20*R-8*(262144+U)) H A Y₀ (262144+U) C B) n0 n1 v den E i m)
 (level:64∣h) (jl:l=0):
 Rate.paid ⟨6877097,3373696,3573933,877620,122869,127167,454277⟩ 3994698 W n0 n1 v den E i m:=by
 have data:=invoice _ _ (certmixBig063 level jl)
 obtain ⟨hm,hu,hy,he,hc,hn,hb,ha⟩:=b
 unfold Rate.paid;simp only[Rate.total,Mix.eval] at data
 rcases ha with ha|ha<;>linarith only[hm,hu,hy,he,hc,hn,hb,data,ha]
end ProximityPrize.SubmissionBinaryLower.BetaDirect6430.J60
