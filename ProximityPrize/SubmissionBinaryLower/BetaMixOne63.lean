import ProximityPrize.SubmissionBinaryLower.BetaSite62
set_option Elab.async false
namespace ProximityPrize.SubmissionBinaryLower.BetaDirect6430.J60
open B6407NativePlace
set_option maxRecDepth 8000
set_option maxHeartbeats 6800000
theorem mixOne63L5K0 {l:ℕ} {a H ρ τ y t φ i m:ℤ}
 (s:Site 0 l a H ρ τ y t φ i m) (dv:1∣τ) (jl:l=5):
 864759*(a%2)≤354151*(8*a+20*ρ-8*τ)+1166792*H+62452*y-1416598*τ+1875087*max 0 (τ-1)+6927126+74120*i+407463*m:=by
 have ha:=s.ha;have ht:=s.ht;have tt:=s.intt;have hn:=s.nn;have mn:=s.mn
 have mh:=s.low (by decide);obtain ⟨d,pol⟩:=s.z rfl;have hy:=s.node (by decide)
 clear s
 by_cases he:τ=0
 ·omega
 have htau:1≤τ:=by omega
 rw[max_eq_right (show 0≤τ-1 by omega)]
 omega
theorem mixOne63L5K1 {l:ℕ} {a H ρ τ y t φ i m:ℤ}
 (s:Site 1 l a H ρ τ y t φ i m) (dv:1∣τ) (jl:l=5):
 864759*(a%2)≤354151*(8*a+20*ρ-8*τ)+1166792*H+62452*y-1416598*τ+1875087*max 0 (τ-1)+3404929+74120*i+407463*m:=by
 have ha:=s.ha;have ht:=s.ht;have tt:=s.intt;have hn:=s.nn;have mn:=s.mn
 have mh:=s.low (by decide);obtain ⟨d,pol,pos,first,tr⟩:=s.o rfl;have hy:=s.node (by decide)
 have pay:=s.one rfl;have fresh1:=s.fresh1 rfl
 clear s
 by_cases he:τ=0
 ·have fe:8*a+20*ρ-8*τ≠ -8:=by clear * - he pos;omega
  have ge: -4≤8*a+20*ρ-8*τ:=by clear * - fe d;omega
  by_cases small:8*a+20*ρ-8*τ= -4
  ·have aa:a=2∨a=7:=by clear * - he small pol ha;omega
   omega
  have g:0≤8*a+20*ρ-8*τ:=by clear * - small ge;omega
  omega
 have gt:0<τ:=by clear * - he ht;omega
 rw[max_eq_right (show 0≤τ-1 by omega)]
 rw[ite_eq_left gt] at hy
 subst y
 by_cases lo:8*a+20*ρ-8*τ= -8
 ·have g:=(pos lo).2
  rw[lo];omega
 by_cases mid:8*a+20*ρ-8*τ= -4
 ·rw[mid]
  by_cases late:3≤τ
  ·omega
  have hi:1≤H:=by
   by_contra! low
   have aa:a≤2:=by clear * - mid pol low gt;omega
   clear * - mid aa ha gt late
   omega
  omega
 have ge:0≤8*a+20*ρ-8*τ:=by clear * - d lo mid;omega
 omega
theorem mixOne63L5K2 {l:ℕ} {a H ρ τ y t φ i m:ℤ}
 (s:Site 2 l a H ρ τ y t φ i m) (dv:1∣τ) (jl:l=5):
 864759*(a%2)+(if 1≤a then 114671 else 0)≤354151*(8*a+20*ρ-8*τ)+1166792*H+62452*y-1416598*τ+1875087*max 0 (τ-1)+74120*i+407463*m:=by
 have ha:=s.ha;have ht:=s.ht;have tt:=s.intt;have hn:=s.nn;have mn:=s.mn
 have mh:=s.mid (by decide);obtain ⟨d,pol,pos,mi,tr,no4⟩:=s.d rfl;have hy:=s.node (by decide)
 have pay:=s.two rfl
 clear s
 by_cases he:τ=0
 ·omega
 have gt:0<τ:=by clear * - he ht;omega
 rw[max_eq_right (show 0≤τ-1 by omega)]
 rw[ite_eq_left gt] at hy
 subst y
 by_cases lo:8*a+20*ρ-8*τ=0
 ·have g:=(pos lo).1 gt
  have extra:a=0→5≤τ:=by clear * - lo gt;omega
  rw[lo];omega
 by_cases mid:8*a+20*ρ-8*τ=4
 ·rw[mid]
  by_cases late:3≤τ
  ·omega
  have hi:1≤H:=by
   by_contra! low
   have aa:a≤4:=by clear * - mid pol low gt;omega
   have even:a%2=1:=by clear * - tt low mh;omega
   clear * - mid aa ha gt late even
   rcases (show a=1∨a=3 by omega) with ha1|ha3<;>omega
  omega
 have ge:8≤8*a+20*ρ-8*τ:=by clear * - d lo mid;omega
 omega
theorem mixOne63L5K3 {l:ℕ} {a H ρ τ y t φ i m:ℤ}
 (s:Site 3 l a H ρ τ y t φ i m) (dv:1∣τ) (jl:l=5):
 864759*(a%2)≤354151*(8*a+20*ρ-8*τ)+1166792*H+62452*y-1416598*τ+1875087*max 0 (τ-1)-3588514+74120*i+407463*m:=by
 have ha:=s.ha;have ht:=s.ht;have tt:=s.intt;have hn:=s.nn;have mn:=s.mn
 have mh:=s.mid (by decide);obtain ⟨d,sim,tr⟩:=s.tri rfl;have hy:=s.node (by decide)
 clear s
 grind -ring (liaSteps:=4800) (splits:=34)
theorem mixOne63L5K4 {l:ℕ} {a H ρ τ y t φ i m:ℤ}
 (s:Site 4 l a H ρ τ y t φ i m) (dv:1∣τ) (jl:l=5):
 864759*(a%2)≤354151*(8*a+20*ρ-8*τ)+1166792*H+62452*y-1416598*τ+1875087*max 0 (τ-1)+74120*i+407463*m:=by
 have ha:=s.ha;have ht:=s.ht;have tt:=s.intt;have hn:=s.nn;have mn:=s.mn
 have mh:=s.mid (by decide);obtain ⟨⟨yl,yh⟩,yu,d,do0,pol,pos,mi,tr1,tr2⟩:=s.out rfl
 clear s
 by_cases he:τ=0
 ·omega
 have gt:0<τ:=by clear * - he ht;omega
 rw[max_eq_right (show 0≤τ-1 by omega)]
 have yy:=yu gt
 subst y
 by_cases lo:8*a+20*ρ-8*τ=0
 ·obtain ⟨ag,ag2⟩:=pos gt lo
  have extra:a=0→5≤τ:=by clear * - lo gt;omega
  rw[lo];omega
 have ge:4≤8*a+20*ρ-8*τ:=by clear * - d lo;omega
 omega
theorem certmixOne63 {h:ℤ} {l:ℕ} (level:h=1) (jl:l=5):
 Check ⟨354151,1166792,0,62452,-1416598,1875087,0⟩ ⟨6927126,3404929,3588514,864759,74120,114671,407463⟩ h l:=by
 intro k a H ρ τ y t φ i m row dv
 subst h
 have cap:=row.kind
 interval_cases k
 ·have v0:=mixOne63L5K0 row dv jl
  simp[Rate.pen,Rate.node,Mix.eval];omega
 ·have v0:=mixOne63L5K1 row dv jl
  simp[Rate.pen,Rate.node,Mix.eval];omega
 ·have v0:=mixOne63L5K2 row dv jl
  simp[Rate.pen,Rate.node,Mix.eval];omega
 ·have v0:=mixOne63L5K3 row dv jl
  simp[Rate.pen,Rate.node,Mix.eval];omega
 ·have v0:=mixOne63L5K4 row dv jl
  simp[Rate.pen,Rate.node,Mix.eval];omega
theorem paymixOne63 {W A R H Y₀ S U C B n0 n1 v den E i m h:ℤ} {l:ℕ}
 (b:Bounds W A R H Y₀ S U C B)
 (invoice:∀ (p:Mix) (r:Rate),Check p r h l→
    r.total (p.eval (8*A+20*R-8*(262144+U)) H A Y₀ (262144+U) C B) n0 n1 v den E i m)
 (level:h=1) (jl:l=5):
 Rate.paid ⟨6927126,3404929,3588514,864759,74120,114671,407463⟩ 3999554 W n0 n1 v den E i m:=by
 have data:=invoice _ _ (certmixOne63 level jl)
 obtain ⟨hm,hu,hy,he,hc,hn,hb,ha⟩:=b
 unfold Rate.paid;simp only[Rate.total,Mix.eval] at data
 rcases ha with ha|ha<;>linarith only[hm,hu,hy,he,hc,hn,hb,data,ha]
end ProximityPrize.SubmissionBinaryLower.BetaDirect6430.J60
