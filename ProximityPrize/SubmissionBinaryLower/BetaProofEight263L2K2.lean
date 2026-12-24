import ProximityPrize.SubmissionBinaryLower.BetaSite62
set_option Elab.async false
namespace ProximityPrize.SubmissionBinaryLower.BetaDirect6430.J60
open B6407NativePlace
set_option maxRecDepth 8000
set_option maxHeartbeats 6800000
theorem mixEight263L2K2 {l:ℕ} {a H ρ τ y t φ i m:ℤ}
 (s:Site 2 l a H ρ τ y t φ i m) (dv:8∣τ) (jl:l=2):
 864759*(a%2)+(if 1≤a then 114671 else 0)≤477371*(8*a+20*ρ-8*τ)+217406*H-36374*a+436960*y-181022*τ+226279*max 0 (τ-8)+212358*φ+148240*i+814926*m:=by
 have ha:=s.ha;have ht:=s.ht;have tt:=s.intt;have hn:=s.nn;have mn:=s.mn
 have mh:=s.mid (by decide);obtain ⟨d,pol,pos,mi,tr,no4⟩:=s.d rfl;have hy:=s.node (by decide)
 have pay:=s.two rfl
 have f:=s.fl (by omega)
 have az:=f.az (by omega)
 have sz:=f.sz (by omega)
 have pl:=f.r jl
 have fresh:=s.fresh rfl
 clear f
 have weak : -1≤φ:=by clear * - pl;omega
 by_cases corner:8*a+20*ρ-8*τ=0
 ·rw[corner]
  by_cases zero:τ=0
  ·have aa:=(pos corner).2 zero
   have rr:ρ=0:=by clear * - corner zero aa;omega
   have yy:y=0:=by clear * - hy zero;omega
   subst τ;subst a;subst ρ;subst y
   by_cases hi:1≤H
   ·clear * - hi weak hn mn;omega
   have te:t=0:=by clear * - tt hi mh;omega
   subst t;norm_num at pl
   clear * - pl mh hn mn;omega
  have gt:0<τ:=by clear * - ht zero;omega
  have big:8≤τ:=by clear * - dv gt;omega
  have bp:=s.hard (by omega) big (Or.inr ⟨rfl,corner⟩)
  have neg:=bp.par (by omega)
  have fee:=bp.second jl
  unfold Jet60.root1 at fee
  have ge:=(pos corner).1 gt
  rw[ite_eq_left gt] at hy
  subst y
  have odd:a%2=1:=by clear * - az corner;omega
  have aa:1≤a:=by clear * - ha odd;omega
  have pm:=pay aa (by clear * - ge aa;omega) big
  rw[odd,ite_eq_left aa,max_eq_right (show 0≤τ-8 by omega)]
  have line:4*a+τ=5*(τ-2*ρ):=by clear * - corner;omega
  have rmod:ρ%4=2:=by clear * - corner odd dv;omega
  have res:(τ-2*ρ)%8=4:=by clear * - rmod dv;omega
  by_cases large:60≤4*a+τ
  ·clear * - large ge ha weak pm mn;omega
  have exact20:4*a+τ=20:=by clear * - res line aa big large;omega
  have tt0:a+1≤t:=by clear * - ge tt;omega
  by_cases high:a+4≤t
  ·clear * - exact20 high tt ha weak pm mn;omega
  have cases2:(a=3∧τ=8∧ρ=2)∨(a=1∧τ=16∧ρ=6):=by clear * - exact20 big aa odd corner;omega
  clear * - cases2 tt0 high neg fee tt pm mn
  rcases cases2 with ⟨ea,et,er⟩|⟨ea,et,er⟩
  ·subst a;subst τ;subst ρ
   have pm4:=neg (by omega)
   have et:t=6:=by clear * - tt0 high pm4;omega
   subst t
   have wt:=fee (by decide) (by decide)
   norm_num at wt
   clear * - wt tt pm mn;omega
  subst a;subst τ;subst ρ
  have pm4:=neg (by omega)
  have et:t=4:=by clear * - tt0 high pm4;omega
  subst t
  have wt:=fee (by decide) (by decide)
  norm_num at wt
  clear * - wt tt pm mn;omega
 clear s
 by_cases lo:8*a+20*ρ-8*τ=4
 ·rw[lo]
  by_cases zero:τ=0
  ·have aa:a≤4:=by clear * - lo zero pol;omega
   have yy:y=0:=by clear * - zero hy;omega
   clear * - zero aa yy weak mh hn mn;omega
  have gt:0<τ:=by clear * - ht zero;omega
  have big:8≤τ:=by clear * - dv gt;omega
  rw[ite_eq_left gt] at hy;subst y
  have even:a%2=0:=by clear * - az lo;omega
  have cap:a≤H+4:=by clear * - lo pol mh;omega
  rw[even,max_eq_right (show 0≤τ-8 by omega)]
  clear * - big cap weak mh hn mn;omega
 have high:8≤8*a+20*ρ-8*τ:=by clear * - lo d corner;omega
 have cap:a≤8*a+20*ρ-8*τ+H+14:=by clear * - pol mh high;omega
 have yn:0≤y:=by clear * - hy;omega
 clear * - high cap yn weak mh hn mn
 omega
end ProximityPrize.SubmissionBinaryLower.BetaDirect6430.J60
