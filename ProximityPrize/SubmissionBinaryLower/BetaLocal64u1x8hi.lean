import ProximityPrize.SubmissionBinaryLower.BetaPolar63
import ProximityPrize.SubmissionBinaryLower.BetaDeep64
set_option linter.all false
set_option Elab.async false
namespace ProximityPrize.SubmissionBinaryLower.BetaDirect6430.J60
open B6407NativePlace.Jet60
set_option maxRecDepth 7000
set_option maxHeartbeats 8500000
theorem cu1x8hi_0 {l:ℕ} {a H ρ τ y t φ i m:ℤ}
 (s:Site 0 l a H ρ τ y t φ i m) (dv:8∣τ) (jl:l=1):
 818064*(a%2)≤483754*(8*a+20*ρ-8*τ)+191205*H-61237*a+463341*y-280000*τ+248256*φ+7132035+150352*i+910372*m:=by
 have ha:=s.ha;have ht:=s.ht;have tt:=s.intt;have hn:=s.nn;have mn:=s.mn
 have mh:=s.low (by decide)
 obtain ⟨d,pol⟩:=s.z rfl
 have hy:=s.node (by decide)
 have f:=s.fl (by omega)
 have pl:=f.s jl
 have weak:-1≤φ:=by clear * - pl;omega
 by_cases zero:τ=0
 · subst τ;grind -ring (liaSteps:=30000)
 have big:8≤τ:=by clear * - dv ht zero;omega
 rw [ite_eq_left (by omega:0<τ)] at hy
 have law:=s.law64 (by omega) big
 have paid:=law.one jl
 simp only [fee64,levelBudget64,root2,root1] at paid
 by_cases low:8*a+20*ρ-8*τ= -12
 · grind -ring (liaSteps:=30000)
 grind -ring (liaSteps:=30000)
theorem cu1x8hi_1 {l:ℕ} {a H ρ τ y t φ i m:ℤ}
 (s:Site 1 l a H ρ τ y t φ i m) (dv:8∣τ) (jl:l=1):
 818064*(a%2)≤483754*(8*a+20*ρ-8*τ)+191205*H-61237*a+463341*y-280000*τ+248256*φ+3528589+150352*i+910372*m:=by
 have ha:=s.ha;have ht:=s.ht;have tt:=s.intt;have hn:=s.nn;have mn:=s.mn
 have mh:=s.low (by decide)
 obtain ⟨d,pol,pos,first,tr⟩:=s.o rfl
 have pay:=s.one rfl
 have hy:=s.node (by decide)
 have f:=s.fl (by omega)
 have pl:=f.s jl
 have weak:-1≤φ:=by clear * - pl;omega
 by_cases zero:τ=0
 · subst τ;grind -ring (liaSteps:=30000)
 have big:8≤τ:=by clear * - dv ht zero;omega
 rw [ite_eq_left (by omega:0<τ)] at hy
 have law:=s.law64 (by omega) big
 have paid:=law.one jl
 simp only [fee64,levelBudget64,root2,root1] at paid
 grind -ring (liaSteps:=30000)
theorem cu1x8hi_2 {l:ℕ} {a H ρ τ y t φ i m:ℤ}
 (s:Site 2 l a H ρ τ y t φ i m) (dv:8∣τ) (jl:l=1):
 818064*(a%2)+(if 1≤a then 72489 else 0)≤483754*(8*a+20*ρ-8*τ)+191205*H-61237*a+463341*y-280000*τ+248256*φ+150352*i+910372*m:=by
 have ha:=s.ha;have ht:=s.ht;have tt:=s.intt;have hn:=s.nn;have mn:=s.mn
 have mh:=s.mid (by decide)
 obtain ⟨d,pol,pos,tr1,tr2,tr3⟩:=s.d rfl
 have pay:=s.two rfl
 have hy:=s.node (by decide)
 have f:=s.fl (by omega)
 have pl:=f.s jl
 have weak:-1≤φ:=by clear * - pl;omega
 by_cases zero:τ=0
 · subst τ;grind -ring (liaSteps:=30000)
 have big:8≤τ:=by clear * - dv ht zero;omega
 rw [ite_eq_left (by omega:0<τ)] at hy
 have law:=s.law64 (by omega) big
 have paid:=law.one jl
 simp only [fee64,levelBudget64,root2,root1] at paid
 grind -ring (liaSteps:=30000)
theorem cu1x8hi_3 {l:ℕ} {a H ρ τ y t φ i m:ℤ}
 (s:Site 3 l a H ρ τ y t φ i m) (dv:8∣τ) (jl:l=1):
 818064*(a%2)≤483754*(8*a+20*ρ-8*τ)+191205*H-61237*a+463341*y-280000*τ+248256*φ-3865897:=by
 have ha:=s.ha;have ht:=s.ht;have tt:=s.intt;have hn:=s.nn;have mn:=s.mn
 have mh:=s.mid (by decide)
 obtain ⟨d,sim,tr⟩:=s.tri rfl
 have hy:=s.node (by decide)
 have f:=s.fl (by omega)
 have pl:=f.s jl
 have weak:-1≤φ:=by clear * - pl;omega
 by_cases zero:τ=0
 · subst τ;grind -ring (liaSteps:=30000)
 have big:8≤τ:=by clear * - dv ht zero;omega
 rw [ite_eq_left (by omega:0<τ)] at hy
 have law:=s.law64 (by omega) big
 have paid:=law.one jl
 simp only [fee64,levelBudget64,root2,root1] at paid
 grind -ring (liaSteps:=30000)
theorem cu1x8hi_4 {l:ℕ} {a H ρ τ y t φ i m:ℤ}
 (s:Site 4 l a H ρ τ y t φ i m) (dv:8∣τ) (jl:l=1):
 818064*(a%2)≤483754*(8*a+20*ρ-8*τ)+191205*H-61237*a+463341*y-280000*τ+248256*φ:=by
 have ha:=s.ha;have ht:=s.ht;have tt:=s.intt;have hn:=s.nn;have mn:=s.mn
 have mh:=s.mid (by decide)
 obtain ⟨⟨yl,yh⟩,yu,d,do0,pol,pos,mi,tr1,tr2⟩:=s.out rfl
 have f:=s.fl (by omega)
 have pl:=f.s jl
 have weak:-1≤φ:=by clear * - pl;omega
 have az:=f.az (by omega)
 by_cases zero:τ=0
 · subst τ;grind -ring (liaSteps:=30000)
 have big:8≤τ:=by clear * - dv ht zero;omega
 have sy:=yu (by omega)
 have law:=s.law64 (by omega) big
 have paid:=law.one jl
 simp only [fee64,levelBudget64,root2,root1] at paid
 by_cases low:8*a+20*ρ-8*τ= 0
 · grind -ring (liaSteps:=30000)
 grind -ring (liaSteps:=30000)
theorem certu1x8hi {h:ℤ} {l:ℕ} (level:8∣h) (jl:l=1):
 Check ⟨483754,191205,-61237,463341,-280000,0,248256⟩ tall h l:=by
 intro k a H ρ τ y t φ i m row dv
 have hi:=row.nn;have hm:=row.mn;have cap:=row.kind
 have dw:=dvd_trans level dv
 interval_cases k
 ·have c:=cu1x8hi_0 row dw jl;simp [tall,Rate.pen,Rate.node,Mix.eval];omega
 ·have c:=cu1x8hi_1 row dw jl;simp [tall,Rate.pen,Rate.node,Mix.eval];omega
 ·have c:=cu1x8hi_2 row dw jl;simp [tall,Rate.pen,Rate.node,Mix.eval];omega
 ·have c:=cu1x8hi_3 row dw jl;simp [tall,Rate.pen,Rate.node,Mix.eval];omega
 ·have c:=cu1x8hi_4 row dw jl;simp [tall,Rate.pen,Rate.node,Mix.eval];omega
theorem payu1x8hi {W A R H Y₀ S U C B n0 n1 v den E i m h:ℤ} {l:ℕ}
 (b:Bounds W A R H Y₀ S U C B)
 (invoice:∀ (p:Mix) (r:Rate),Check p r h l→
    r.total (p.eval (8*A+20*R-8*(262144+U)) H A Y₀ (262144+U) C B) n0 n1 v den E i m)
 (level:8∣h) (jl:l=1):
 Rate.paid tall 4033966 W n0 n1 v den E i m:=by
 have data:=invoice _ _ (certu1x8hi level jl)
 obtain ⟨hm,hu,hy,he,hc,hn,hb,ha⟩:=b
 unfold Rate.paid;simp only[Rate.total,Mix.eval] at data
 rcases ha with ha|ha<;>linarith only[hm,hu,hy,he,hc,hn,hb,data,ha]
end ProximityPrize.SubmissionBinaryLower.BetaDirect6430.J60
