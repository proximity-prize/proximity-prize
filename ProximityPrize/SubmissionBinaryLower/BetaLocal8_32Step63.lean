import ProximityPrize.SubmissionBinaryLower.BetaPolar63
set_option Elab.async false
namespace ProximityPrize.SubmissionBinaryLower.BetaDirect6430.J60
open B6407NativePlace.Jet60
set_option maxRecDepth 6500
set_option maxHeartbeats 3800000
theorem c8_32_0 {l:ℕ} {a H ρ τ y t φ i m:ℤ}
 (s:Site 0 l a H ρ τ y t φ i m) (dv:32∣τ) (jl:l=0):
 870266*(a%2)≤497913*(8*a+20*ρ-8*τ)+16702*H-6*a+494850*y-16304*τ+20401*max 0 (τ-32)+58451*φ+6899777+147324*i+733782*m:=by
 have ha:=s.ha;have ht:=s.ht;have tt:=s.intt;have hn:=s.nn;have mn:=s.mn
 have mh:=s.low (by decide);obtain ⟨d,pol⟩:=s.z rfl;have hy:=s.node (by decide)
 have f:=s.fl (by omega);have pl:=f.a jl
 have weak:-1≤φ:=by clear * - pl;omega
 clear * - ha ht hn mn tt mh pol dv d hy weak pl
 have ml:=le_max_left (0:ℤ) (τ-32);have mr:=le_max_right (0:ℤ) (τ-32);
 by_cases eq:8*a+20*ρ-8*τ= -12
 · by_cases zero:τ=0
   · subst τ;grind -ring
   by_cases base:τ=32
   · subst τ;norm_num at hy ⊢
     have lo:3≤a:=by clear * - ha eq;omega
     have le:a≤H+1:=by clear * - pol eq ha;omega
     clear * - le lo hy weak hn mn eq;omega
   have more:64≤τ:=by clear * - dv ht base zero;omega
   omega
 have big:-8≤8*a+20*ρ-8*τ:=by clear * - d eq;omega
 omega
theorem c8_32_1 {l:ℕ} {a H ρ τ y t φ i m:ℤ}
 (s:Site 1 l a H ρ τ y t φ i m) (dv:32∣τ) (jl:l=0):
 870266*(a%2)≤497913*(8*a+20*ρ-8*τ)+16702*H-6*a+494850*y-16304*τ+20401*max 0 (τ-32)+58451*φ+3388407+147324*i+733782*m:=by
 have ha:=s.ha;have ht:=s.ht;have tt:=s.intt;have hn:=s.nn;have mn:=s.mn
 have mh:=s.low (by decide);obtain ⟨d,pol,pos,first,tr⟩:=s.o rfl;have hy:=s.node (by decide)
 have pay:=s.one rfl;have f:=s.fl (by omega);have pl:=f.a jl
 by_cases hrd:8*a+20*ρ-8*τ= -8
 ·have hard:=hrd
  have gt:0<τ:=(pos hard).1
  rw[ite_eq_left gt] at hy
  have hi:8≤τ:=by omega
  have bound:=(pos hard).2
  have b:=s.hard (by omega) hi (Or.inl ⟨rfl,hard⟩)
  have log:=b.A jl;have lo:32≤τ:=by clear * - dv hi;omega
  subst y;have shortH:a+1≤t:=by clear * - bound tt;omega
  have pp:2≤a→1≤ i:=fun h=>pay h (by omega) (by omega)
  have weak:-1≤φ:=by clear * - pl;omega
  rw[hard]
  clear * - lo hard tt dv shortH hn mn ha pp pl log weak
  obtain ⟨v,hv⟩:2∣ρ:=by clear * - hard;omega
  subst ρ;have ea:a=τ-5*v-1:=by clear * - hard;omega
  subst a;have hs:H=2*t-(τ-5*v-1)-1:=by clear * - tt;omega
  subst H;clear hard tt;grind -ring
 have weak:-1≤φ:=by clear * - pl;omega
 have py:0≤y:=by clear * - hy;omega
 have low:-4≤8*a+20*ρ-8*τ:=by clear * - hrd d;omega
 have pol1:a≤H+(8*a+20*ρ-8*τ)+12:=by clear * - low mh pol;omega
 clear * - ht ha hn mn mh hy low pol1 weak;have ml:=le_max_left (0:ℤ) (τ-32);have mr:=le_max_right (0:ℤ) (τ-32);omega
theorem c8_32_2 {l:ℕ} {a H ρ τ y t φ i m:ℤ}
 (s:Site 2 l a H ρ τ y t φ i m) (dv:32∣τ) (jl:l=0):
 870266*(a%2)+(if 1≤a then 120378 else 0)≤497913*(8*a+20*ρ-8*τ)+16702*H-6*a+494850*y-16304*τ+20401*max 0 (τ-32)+58451*φ+147324*i+733782*m:=by
 have ha:=s.ha;have ht:=s.ht;have tt:=s.intt;have hn:=s.nn;have mn:=s.mn
 have mh:=s.mid (by decide);obtain ⟨d,pol,pos,mi,tr,no4⟩:=s.d rfl;have hy:=s.node (by decide)
 have pay:=s.two rfl;have f:=s.fl (by omega);have pl:=f.a jl
 by_cases hrd:8*a+20*ρ-8*τ= 0∧0<τ
 ·obtain ⟨hard,gt⟩:=hrd;rw[ite_eq_left gt] at hy
  have hi:8≤τ:=by omega
  have bound:=(pos hard).1 gt
  have b:=s.hard (by omega) hi (Or.inr ⟨rfl,hard⟩)
  have log:=b.A jl;have lo:32≤τ:=by clear * - dv hi;omega
  subst y;have shortH:a+1≤t:=by clear * - bound tt;omega
  have pp:1≤a→1≤ i:=fun h=>pay h (by omega) (by omega)
  have weak:-1≤φ:=by clear * - pl;omega
  rw[hard]
  clear * - lo hard tt dv shortH hn mn ha pp log weak
  obtain ⟨v,hv⟩:2∣ρ:=by clear * - hard;omega
  subst ρ;have ea:a=τ-5*v:=by clear * - hard;omega
  subst a;have hs:H=2*t-(τ-5*v)-1:=by clear * - tt;omega
  subst H;clear hard tt;grind -ring
 grind -ring
theorem c8_32_3 {l:ℕ} {a H ρ τ y t φ i m:ℤ}
 (s:Site 3 l a H ρ τ y t φ i m) (dv:32∣τ) (jl:l=0):
 870266*(a%2)≤497913*(8*a+20*ρ-8*τ)+16702*H-6*a+494850*y-16304*τ+20401*max 0 (τ-32)+58451*φ-3588946:=by
 have ha:=s.ha;have ht:=s.ht;have tt:=s.intt;have hn:=s.nn;have mn:=s.mn
 have mh:=s.mid (by decide);obtain ⟨d,sim,tr⟩:=s.tri rfl;have hy:=s.node (by decide)
 have f:=s.fl (by omega);have pl:=f.a jl;grind -ring
theorem c8_32_4 {l:ℕ} {a H ρ τ y t φ i m:ℤ}
 (s:Site 4 l a H ρ τ y t φ i m) (dv:32∣τ) (jl:l=0):
 870266*(a%2)≤497913*(8*a+20*ρ-8*τ)+16702*H-6*a+494850*y-16304*τ+20401*max 0 (τ-32)+58451*φ:=by
 have ha:=s.ha;have ht:=s.ht;have tt:=s.intt
 have mh:=s.mid (by decide);obtain ⟨⟨yl,yh⟩,yu,d,do0,pol,pos,mi,tr1,tr2⟩:=s.out rfl
 obtain ⟨e1,e2,e0,ec,es,el⟩:=s.extra rfl
 have f:=s.fl (by omega)
 have pl:=f.a jl
 have weak:-1≤φ:=by clear * - pl;omega
 by_cases zero:8*a+20*ρ-8*τ=0
 ·by_cases hτ0:τ=0
  ·have a0:=e0 zero hτ0
   have r0:ρ=0:=by omega
   clear * - a0 r0 hτ0 yl yh tt mh ha weak pl;omega
  have hτ:32≤τ:=by clear * - ht dv hτ0;omega
  have y0:=yu (by omega)
  obtain ⟨small,odd⟩:=pos (by omega) zero
  have log:=el jl zero (by omega)
  rw[max_eq_right (by omega:0≤τ-32),zero]
  obtain ⟨v,hv⟩:2∣ρ:=by clear * - zero;omega
  subst ρ;have ea:a=τ-5*v:=by clear * - zero;omega
  subst a;subst y;have hs:H=2*t-(τ-5*v):=by clear * - tt;omega
  subst H
  clear * - dv ha hτ small odd weak pl log
  by_cases pa:(τ-5*v)%2=1
  ·have r:=odd pa
   clear * - pa r small weak hτ;omega
  have pp:0≤φ:=by clear * - pa pl;omega
  by_cases pa0:0<τ-5*v
  ·have le:=log pa0
   clear * - pa pa0 le small pp hτ;grind -ring
  have big:160≤τ:=by
    have eq:τ=5*v:=by omega
    have div:160∣τ:=by clear * - eq dv;omega
    clear * - hτ div;omega
  omega
 have big:4≤8*a+20*ρ-8*τ:=by clear * - d zero;omega
 clear * - ha ht mh yl yh pol big weak
 have ml:=le_max_left (0:ℤ) (τ-32);have mr:=le_max_right (0:ℤ) (τ-32);omega
theorem cert8_32 {h:ℤ} {l:ℕ} (level:h=32) (jl:l=0):
 Check ⟨497913,16702,-6,494850,-16304,20401,58451⟩ eight62 h l:=by
 intro k a H ρ τ y t φ i m row dv
 have hi:=row.nn
 have hm:=row.mn
 have cap:=row.kind
 subst h;have dw:=dv
 interval_cases k
 ·have c:=c8_32_0 row dw jl;simp[eight62,Rate.pen,Rate.node,Mix.eval];omega
 ·have c:=c8_32_1 row dw jl;simp[eight62,Rate.pen,Rate.node,Mix.eval];omega
 ·have c:=c8_32_2 row dw jl;simp[eight62,Rate.pen,Rate.node,Mix.eval];omega
 ·have c:=c8_32_3 row dw jl;simp[eight62,Rate.pen,Rate.node,Mix.eval];omega
 ·have c:=c8_32_4 row dw jl;simp[eight62,Rate.pen,Rate.node,Mix.eval];omega
theorem pay8_32 {W A R H Y₀ S U C B n0 n1 v den E i m h:ℤ} {l:ℕ}
 (b:Bounds W A R H Y₀ S U C B)
 (invoice:∀ (p:Mix) (r:Rate),Check p r h l→
    r.total (p.eval (8*A+20*R-8*(262144+U)) H A Y₀ (262144+U) C B) n0 n1 v den E i m)
 (level:h=32) (jl:l=0):
 Rate.paid eight62 3996962 W n0 n1 v den E i m:=by
 have data:=invoice _ _ (cert8_32 level jl)
 obtain ⟨hm,hu,hy,he,hc,hn,hb,ha⟩:=b
 unfold Rate.paid;simp only[Rate.total,Mix.eval] at data
 rcases ha with ha|ha<;>linarith only[hm,hu,hy,he,hc,hn,hb,data,ha]
end ProximityPrize.SubmissionBinaryLower.BetaDirect6430.J60
