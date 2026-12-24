import ProximityPrize.SubmissionBinaryLower.BetaPolar63
set_option Elab.async false
namespace ProximityPrize.SubmissionBinaryLower.BetaDirect6430.J60
open B6407NativePlace.Jet60
set_option maxRecDepth 6500
set_option maxHeartbeats 3800000
theorem c5_0 {l:ℕ} {a H ρ τ y t φ i m:ℤ}
 (s:Site 0 l a H ρ τ y t φ i m) (dv:8∣τ) (jl:l=0):
 863960*(a%2)≤487833*(8*a+20*ρ-8*τ)+127443*H-30107*a+455375*y-142352*τ+179374*max 0 (τ-8)+190032*φ+6921404+148174*i+854876*m:=by
 have ha:=s.ha;have ht:=s.ht;have tt:=s.intt;have hn:=s.nn;have mn:=s.mn
 have mh:=s.low (by decide);obtain ⟨d,pol⟩:=s.z rfl;have hy:=s.node (by decide)
 have f:=s.fl (by omega);have pl:=f.a jl

 by_cases eq:8*a+20*ρ-8*τ= -12
 · grind -ring
 grind -ring
theorem c5_1 {l:ℕ} {a H ρ τ y t φ i m:ℤ}
 (s:Site 1 l a H ρ τ y t φ i m) (dv:8∣τ) (jl:l=0):
 863960*(a%2)≤487833*(8*a+20*ρ-8*τ)+127443*H-30107*a+455375*y-142352*τ+179374*max 0 (τ-8)+190032*φ+3402153+148174*i+854876*m:=by
 have ha:=s.ha;have ht:=s.ht;have tt:=s.intt;have hn:=s.nn;have mn:=s.mn
 have mh:=s.low (by decide);obtain ⟨d,pol,pos,first,tr⟩:=s.o rfl;have hy:=s.node (by decide)
 have pay:=s.one rfl;have f:=s.fl (by omega);have pl:=f.a jl
 by_cases hrd:8*a+20*ρ-8*τ= -8
 ·have hard:=hrd;have gt:0<τ:=(pos hard).1;rw[ite_eq_left gt] at hy
  have hi:8≤τ:=by omega
  have bound:=(pos hard).2;have b:=s.hard (by omega) hi (Or.inl ⟨rfl,hard⟩)
  have log:=b.A jl;have lo:8≤τ:=by clear * - dv hi;omega
  subst y;have shortH:a+1≤t:=by clear * - bound tt;omega
  have pp:2≤a→1≤ i:=fun h=>pay h (by omega) (by omega)
  have weak:-1≤φ:=by clear * - pl;omega
  rw[max_eq_right (by omega:0≤τ-8)];rw[hard]
  clear * - lo hard tt dv shortH hn mn ha pp log weak
  obtain ⟨v,hv⟩:2∣ρ:=by clear * - hard;omega
  subst ρ;have ea:a=τ-5*v-1:=by clear * - hard;omega
  subst a;have hs:H=2*t-(τ-5*v-1)-1:=by clear * - tt;omega
  subst H;clear hard tt;grind -ring
 grind -ring
theorem c5_2 {l:ℕ} {a H ρ τ y t φ i m:ℤ}
 (s:Site 2 l a H ρ τ y t φ i m) (dv:8∣τ) (jl:l=0):
 863960*(a%2)+(if 1≤a then 114520 else 0)≤487833*(8*a+20*ρ-8*τ)+127443*H-30107*a+455375*y-142352*τ+179374*max 0 (τ-8)+190032*φ+148174*i+854876*m:=by
 have ha:=s.ha;have ht:=s.ht;have tt:=s.intt;have hn:=s.nn;have mn:=s.mn
 have mh:=s.mid (by decide);obtain ⟨d,pol,pos,mi,tr,no4⟩:=s.d rfl;have hy:=s.node (by decide)
 have pay:=s.two rfl;have f:=s.fl (by omega);have pl:=f.a jl
 by_cases hrd:8*a+20*ρ-8*τ= 0∧0<τ
 ·obtain ⟨hard,gt⟩:=hrd;rw[ite_eq_left gt] at hy
  have hi:8≤τ:=by omega
  have bound:=(pos hard).1 gt;have b:=s.hard (by omega) hi (Or.inr ⟨rfl,hard⟩)
  have log:=b.A jl;have lo:8≤τ:=by clear * - dv hi;omega
  subst y;have shortH:a+1≤t:=by clear * - bound tt;omega
  have pp:1≤a→1≤ i:=fun h=>pay h (by omega) (by omega)
  have weak:-1≤φ:=by clear * - pl;omega
  rw[max_eq_right (by omega:0≤τ-8)];rw[hard]
  clear * - lo hard tt dv shortH hn mn ha pp log weak
  obtain ⟨v,hv⟩:2∣ρ:=by clear * - hard;omega
  subst ρ;have ea:a=τ-5*v:=by clear * - hard;omega
  subst a;have hs:H=2*t-(τ-5*v)-1:=by clear * - tt;omega
  subst H;clear hard tt;grind -ring
 grind -ring
theorem c5_3 {l:ℕ} {a H ρ τ y t φ i m:ℤ}
 (s:Site 3 l a H ρ τ y t φ i m) (dv:8∣τ) (jl:l=0):
 863960*(a%2)≤487833*(8*a+20*ρ-8*τ)+127443*H-30107*a+455375*y-142352*τ+179374*max 0 (τ-8)+190032*φ-3585225:=by
 have ha:=s.ha;have ht:=s.ht;have tt:=s.intt;have hn:=s.nn;have mn:=s.mn
 have mh:=s.mid (by decide);obtain ⟨d,sim,tr⟩:=s.tri rfl;have hy:=s.node (by decide)
 have f:=s.fl (by omega);have pl:=f.a jl;grind -ring
theorem c5_4 {l:ℕ} {a H ρ τ y t φ i m:ℤ}
 (s:Site 4 l a H ρ τ y t φ i m) (dv:8∣τ) (jl:l=0):
 863960*(a%2)≤487833*(8*a+20*ρ-8*τ)+127443*H-30107*a+455375*y-142352*τ+179374*max 0 (τ-8)+190032*φ:=by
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
   subst τ;subst a;subst ρ
   clear * - yl yh tt mh weak pl
   by_cases h0:y=0
   ·subst y;norm_num at pl;omega
   have hy:y=1:=by omega
   subst y;omega
  have hτ:8≤τ:=by clear * - ht dv hτ0;omega
  have y0:=yu (by omega)
  obtain ⟨small,odd⟩:=pos (by omega) zero
  have log:=el jl zero (by omega)
  rw[max_eq_right (by omega:0≤τ-8),zero]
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
  have big:40≤τ:=by
    have eq:τ=5*v:=by omega
    have div:40∣τ:=by clear * - eq dv;omega
    clear * - hτ div;omega
  omega
 have big:4≤8*a+20*ρ-8*τ:=by clear * - d zero;omega
 clear * - ha ht mh yl yh pol big weak tt dv yu pl
 by_cases h4:8*a+20*ρ-8*τ=4
 · by_cases hp:τ=0
   · omega
   have y0:=yu (by omega)
   by_cases odd:a%2=1
   · have pos:0≤φ:=by clear * - odd pl y0 h4;omega
     have first:1≤H:=by clear * - mh tt y0 odd;omega
     have bound:a≤H+3:=by clear * - first pol y0 h4;omega
     have high:8≤τ:=by omega
     clear * - high h4 bound odd first y0 pos pol ha
     rw[odd,h4,y0,max_eq_right (by omega:0≤τ-8)]
     by_cases e:τ=8
     · subst τ
       have r:a=1∨6≤a:=by clear * - h4 ha;omega
       clear * - r bound first pos;omega
     have h9:9≤τ:=by omega
     clear * - h9 bound first pos odd
     omega
   have even:a%2=0:=by omega
   rw[even];omega
 omega
theorem cert5 {h:ℤ} {l:ℕ} (level:h=8) (jl:l=0):
 Check ⟨487833,127443,-30107,455375,-142352,179374,190032⟩ (low false) h l:=by
 intro k a H ρ τ y t φ i m row dv
 have hi:=row.nn
 have hm:=row.mn
 have cap:=row.kind
 subst h;have dw:=dv
 interval_cases k
 ·have c:=c5_0 row dw jl;simp[low,Rate.pen,Rate.node,Mix.eval];omega
 ·have c:=c5_1 row dw jl;simp[low,Rate.pen,Rate.node,Mix.eval];omega
 ·have c:=c5_2 row dw jl;simp[low,Rate.pen,Rate.node,Mix.eval];omega
 ·have c:=c5_3 row dw jl;simp[low,Rate.pen,Rate.node,Mix.eval];omega
 ·have c:=c5_4 row dw jl;simp[low,Rate.pen,Rate.node,Mix.eval];omega
theorem pay5 {W A R H Y₀ S U C B n0 n1 v den E i m h:ℤ} {l:ℕ}
 (b:Bounds W A R H Y₀ S U C B)
 (invoice:∀ (p:Mix) (r:Rate),Check p r h l→
    r.total (p.eval (8*A+20*R-8*(262144+U)) H A Y₀ (262144+U) C B) n0 n1 v den E i m)
 (level:h=8) (jl:l=0):
 Rate.paid (low false) 3999122 W n0 n1 v den E i m:=by
 have data:=invoice _ _ (cert5 level jl)
 obtain ⟨hm,hu,hy,he,hc,hn,hb,ha⟩:=b
 unfold Rate.paid;simp only[Rate.total,Mix.eval] at data
 rcases ha with ha|ha<;>linarith only[hm,hu,hy,he,hc,hn,hb,data,ha]
end ProximityPrize.SubmissionBinaryLower.BetaDirect6430.J60
