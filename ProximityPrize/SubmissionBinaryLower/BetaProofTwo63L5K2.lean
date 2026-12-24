import ProximityPrize.SubmissionBinaryLower.BetaSite62
set_option Elab.async false
namespace ProximityPrize.SubmissionBinaryLower.BetaDirect6430.J60
open B6407NativePlace
set_option maxRecDepth 8000
set_option maxHeartbeats 6800000
theorem mixTwo63L5K2 {l:ℕ} {a H ρ τ y t φ i m:ℤ}
 (s:Site 2 l a H ρ τ y t φ i m) (dv:2∣τ) (jl:l=5):
 864759*(a%2)+(if 1≤a then 114671 else 0)≤327008*(8*a+20*ρ-8*τ)+1458596*H-74660*a+1240*y-1383929*τ+1995029*max 0 (τ-2)+74120*i+407463*m:=by
 have ha:=s.ha;have ht:=s.ht;have tt:=s.intt;have hn:=s.nn;have mn:=s.mn
 have mh:=s.mid (by decide);obtain ⟨d,pol,pos,mi,tr,no4⟩:=s.d rfl;have hy:=s.node (by decide)
 have pay:=s.two rfl
 have avoid:τ=2→a=11→H=0→ρ= -3→False:=by
  intro hu ea eh er
  obtain ⟨θ,γ,u,ord⟩:=s.orders63 (by decide)
  have y0:y=1:=ord.source_order.trans (ite_eq_left (by omega))
  have wt:=ord.wronskian_order
  have mid:=ord.middle_wronskian_contact
  norm_num[betaWronskianConstant] at mid
  have ht:=ord.unique_minimum_contact (a+3+y+4*ρ-8*τ) (Or.inr (Or.inr ⟨rfl,by omega,by omega⟩))
  have hh:=ht.1
  norm_num[betaContactConstant] at hh
  omega
 clear s
 have cap:a≤8*a+20*ρ-8*τ+H:=by clear * - pol mh d;omega
 by_cases zero:τ=0
 ·have ey:y=0:=by clear * - hy zero;omega
  by_cases low:8*a+20*ρ-8*τ=0
  ·have aa:=(pos low).2 zero
   clear * - zero low aa ey mh hn mn;omega
  have high:4≤8*a+20*ρ-8*τ:=by clear * - low d;omega
  clear * - high cap zero ey mh hn mn;omega
 have gt:0<τ:=by clear * - ht zero;omega
 have big:2≤τ:=by clear * - gt dv;omega
 rw[ite_eq_left gt] at hy
 subst y
 rw[max_eq_right (show 0≤τ-2 by omega)]
 have parity:a%2=1-H%2:=by clear * - tt;omega
 by_cases high:16≤8*a+20*ρ-8*τ
 ·clear * - high big cap mh hn mn;omega
 by_cases mid12:8*a+20*ρ-8*τ=12
 ·rw[mid12]
  by_cases late:4≤τ
  ·clear * - late mid12 cap mh hn mn;omega
  have et:τ=2:=by clear * - big dv late;omega
  have cut:1≤H∨a=1:=by
   by_cases hi:1≤H
   ·exact Or.inl hi
   have eq:H=0:=by clear * - hi mh;omega
   right
   by_contra other
   have aa:a=11:=by clear * - eq parity mid12 et cap ha other;omega
   exact avoid et aa eq (by clear * - et aa mid12;omega)
  clear * - cut mid12 cap big mh hn mn;omega
 by_cases mid8:8*a+20*ρ-8*τ=8
 ·rw[mid8]
  by_cases late:6≤τ
  ·clear * - late mid8 cap mh hn mn;omega
  have cut:1≤H:=by
   by_contra! hi
   have eq:H=0:=by clear * - hi mh;omega
   have more:τ=2∨τ=4:=by clear * - late big dv;omega
   have rr:ρ=0:=by clear * - more eq parity mid8 cap ha;omega
   exact tr more rr mid8 eq
  by_cases hh:2≤H
  ·clear * - hh mid8 cap big hn mn;omega
  have even:a%2=0:=by clear * - cut hh parity;omega
  clear * - cut mid8 even cap big hn mn;omega
 by_cases mid4:8*a+20*ρ-8*τ=4
 ·rw[mid4]
  by_cases late:8≤τ
  ·clear * - late mid4 cap mh hn mn;omega
  by_cases hh:2≤H
  ·clear * - hh mid4 cap big hn mn;omega
  have aa:a≤4:=by clear * - hh pol mid4;omega
  have more:τ=2∨τ=4∨τ=6:=by clear * - late big dv;omega
  have shape:H=1∧((τ=2∧a=0)∨(τ=4∧a=2)∨(τ=6∧a=4)):=by
   clear * - more aa ha mid4 hh mh parity
   rcases more with e|e|e<;>omega
  clear * - shape hn mn;omega
 have base:8*a+20*ρ-8*τ=0:=by clear * - d high mid12 mid8 mid4;omega
 have ge:a+1≤H:=(pos base).1 gt
 rw[base]
 by_cases hi:3≤H
 ·clear * - hi ge big hn mn;omega
 have late:6≤τ:=by clear * - ge hi ha big dv base;omega
 clear * - ge ha late hn mn;omega
end ProximityPrize.SubmissionBinaryLower.BetaDirect6430.J60
