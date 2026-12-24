import ProximityPrize.SubmissionBinaryLower.BetaSite62
set_option Elab.async false
namespace ProximityPrize.SubmissionBinaryLower.BetaDirect6430.J60
open B6407NativePlace
set_option maxRecDepth 8000
set_option maxHeartbeats 6800000
theorem mixTwo63L5K4 {l:ℕ} {a H ρ τ y t φ i m:ℤ}
 (s:Site 4 l a H ρ τ y t φ i m) (dv:2∣τ) (jl:l=5):
 864759*(a%2)≤327008*(8*a+20*ρ-8*τ)+1458596*H-74660*a+1240*y-1383929*τ+1995029*max 0 (τ-2)+74120*i+407463*m:=by
 have ha:=s.ha;have ht:=s.ht;have tt:=s.intt;have hn:=s.nn;have mn:=s.mn
 have mh:=s.mid (by decide);obtain ⟨⟨yl,yh⟩,yu,d,do0,pol,pos,mi,tr1,tr2⟩:=s.out rfl
 have avoid:τ=2→a=8→H=0→ρ= -2→False:=by
  intro hu ea eh er
  obtain ⟨θ,γ,u,ord⟩:=(s.ext62 rfl).1
  have wt:=ord.wronskian_order
  have mid:=ord.middle_wronskian_contact
  have y0:=ord.source_unit_at_denominator_root (by omega)
  rcases ord.minimum_alternative with v|v|v<;>omega
 clear s
 have cap:a≤8*a+20*ρ-8*τ+H+3*y:=by clear * - yl pol mh d;omega
 by_cases zero:τ=0
 ·subst τ
  by_cases low:8*a+20*ρ=0
  ·have even:a%2=0:=by clear * - low do0;omega
   by_cases hi:1≤H
   ·clear * - hi low cap even hn mn yl yh;omega
   have aa:a=0:=by clear * - ha low cap hi yh;omega
   clear * - low aa mh yl hn mn;omega
  by_cases lo:8*a+20*ρ=4
  ·by_cases hi:1≤H
   ·clear * - hi lo cap hn mn yl yh;omega
   have aa:a=3:=by clear * - lo ha cap hi yh;omega
   clear * - aa lo mh hn mn yl;omega
  have hi:8≤8*a+20*ρ:=by clear * - low lo d;omega
  clear * - hi cap mh hn mn yl yh;omega
 have gt:0<τ:=by clear * - ht zero;omega
 have big:2≤τ:=by clear * - gt dv;omega
 have ey:=yu gt
 subst y
 rw[max_eq_right (show 0≤τ-2 by omega)]
 have parity:a%2=H%2:=by clear * - tt;omega
 have cheap:a%2≤H:=by clear * - parity mh;omega
 by_cases high:12≤8*a+20*ρ-8*τ
 ·clear * - cap high big cheap mh hn mn;omega
 by_cases mid8:8*a+20*ρ-8*τ=8
 ·rw[mid8]
  by_cases late:4≤τ
  ·clear * - late mid8 cap cheap mh hn mn;omega
  have et:τ=2:=by clear * - big dv late;omega
  have cut:1≤H:=by
   by_contra! hi
   have eq:H=0:=by clear * - hi mh;omega
   have aa:a=8:=by clear * - eq parity mid8 et cap ha;omega
   exact avoid et aa eq (by clear * - et aa mid8;omega)
  by_cases hi:2≤H
  ·clear * - hi mid8 cap big hn mn;omega
  have aa:a=3:=by clear * - hi cut parity mid8 et cap ha;omega
  clear * - aa cut big hn mn;omega
 by_cases mid4:8*a+20*ρ-8*τ=4
 ·rw[mid4]
  by_cases late:6≤τ
  ·clear * - late mid4 cap cheap mh hn mn;omega
  have cut:2≤H:=by
   by_contra! hi
   have aa:a≤4:=by clear * - hi pol mid4;omega
   rcases (show τ=2∨τ=4 by clear * - late dv big;omega) with et|et
   ·have lo:=mi et mid4
    clear * - lo hi mid4 aa ha parity et;omega
   have ea:a=2:=by clear * - et mid4 aa ha;omega
   have ne:=tr1 et ea (by clear * - et ea mid4;omega)
   clear * - hi ne mh parity ea;omega
  clear * - cut mid4 cap big hn mn;omega
 have base:8*a+20*ρ-8*τ=0:=by clear * - d high mid8 mid4;omega
 have ge:a≤H:=(pos gt base).1
 rw[base]
 by_cases hi:3≤H
 ·clear * - hi ge big hn mn;omega
 by_cases late:6≤τ
 ·have more:1≤H∨10≤τ:=by clear * - late hi ge mh ha base;omega
  clear * - more ge cheap late mh hn mn;omega
 have eq:τ=2∧a=2∧H=2:=by clear * - late dv big ha ge hi base;omega
 clear * - eq hn mn;omega
end ProximityPrize.SubmissionBinaryLower.BetaDirect6430.J60
