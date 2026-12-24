import ProximityPrize.SubmissionBinaryLower.BetaRate60n9

set_option Elab.async false
namespace ProximityPrize.SubmissionBinaryLower.BetaDirect6430.J60
open B6407NativePlace.Jet60
set_option maxRecDepth 6500
set_option maxHeartbeats 2500000

def eight62:Rate:=⟨6872060,3371225,3570640,876977,123136,127074,453944⟩
section
theorem cEight62_0 {l:ℕ} {a H ρ τ y t φ i m:ℤ}
 (s:Site 0 l a H ρ τ y t φ i m) (dv:32∣τ) (jl:l=0):
 876977*(a%2)≤498683*(8*a+20*ρ-8*τ)+10707*H-171*a+498626*y+39015*φ+6872060+123136*i+453944*m:=by
 have ha:=s.ha;have ht:=s.ht;have tt:=s.intt;have hn:=s.nn;have mn:=s.mn
 have mh:=s.low (by decide);obtain ⟨d,pol⟩:=s.z rfl;have hy:=s.node (by decide)
 have f:=s.fl (by omega);have pl:=f.a jl
 by_cases eq:8*a+20*ρ-8*τ= -12
 · grind -ring
 grind -ring
theorem cEight62_1 {l:ℕ} {a H ρ τ y t φ i m:ℤ}
 (s:Site 1 l a H ρ τ y t φ i m) (dv:32∣τ) (jl:l=0):
 876977*(a%2)≤498683*(8*a+20*ρ-8*τ)+10707*H-171*a+498626*y+39015*φ+3371225+123136*i+453944*m:=by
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
 clear * - ht ha hn mn mh py low pol1 weak;omega
theorem cEight62_2 {l:ℕ} {a H ρ τ y t φ i m:ℤ}
 (s:Site 2 l a H ρ τ y t φ i m) (dv:32∣τ) (jl:l=0):
 876977*(a%2)+(if 1≤a then 127074 else 0)≤498683*(8*a+20*ρ-8*τ)+10707*H-171*a+498626*y+39015*φ+123136*i+453944*m:=by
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
theorem cEight62_3 {l:ℕ} {a H ρ τ y t φ i m:ℤ}
 (s:Site 3 l a H ρ τ y t φ i m) (dv:32∣τ) (jl:l=0):
 876977*(a%2)≤498683*(8*a+20*ρ-8*τ)+10707*H-171*a+498626*y+39015*φ-3570640+123136*i+453944*m:=by
 have ha:=s.ha;have ht:=s.ht;have tt:=s.intt;have hn:=s.nn;have mn:=s.mn
 have mh:=s.mid (by decide);obtain ⟨d,sim,tr⟩:=s.tri rfl;have hy:=s.node (by decide)
 have f:=s.fl (by omega);have pl:=f.a jl;grind -ring
theorem cEight62_4 {l:ℕ} {a H ρ τ y t φ i m:ℤ}
 (s:Site 4 l a H ρ τ y t φ i m) (dv:32∣τ) (jl:l=0):
 876977*(a%2)≤498683*(8*a+20*ρ-8*τ)+10707*H-171*a+498626*y+39015*φ:=by
 have ha:=s.ha;have ht:=s.ht;have tt:=s.intt;have hn:=s.nn;have mn:=s.mn
 have mh:=s.mid (by decide);obtain ⟨⟨yl,yh⟩,yu,d,do0,pol,pos,mi,tr1,tr2⟩:=s.out rfl
 have f:=s.fl (by omega);have pl:=f.a jl;grind -ring
end
section
theorem certEight62 {h:ℤ} {l:ℕ} (level:32∣h) (jl:l=0):
 Check ⟨498683,10707,-171,498626,0,0,39015⟩ eight62 h l:=by
 intro k a H ρ τ y t φ i m row dv
 have dw:=level.trans dv;have hi:=row.nn;have hm:=row.mn;have cap:=row.kind
 interval_cases k
 ·have c:=cEight62_0 row dw jl;simp[eight62,Rate.pen,Rate.node,Mix.eval];omega
 ·have c:=cEight62_1 row dw jl;simp[eight62,Rate.pen,Rate.node,Mix.eval];omega
 ·have c:=cEight62_2 row dw jl;simp[eight62,Rate.pen,Rate.node,Mix.eval];omega
 ·have c:=cEight62_3 row dw jl;simp[eight62,Rate.pen,Rate.node,Mix.eval];omega
 ·have c:=cEight62_4 row dw jl;simp[eight62,Rate.pen,Rate.node,Mix.eval];omega
theorem payEight62 {W A R H Y₀ S U C B n0 n1 v den E i m h:ℤ} {l:ℕ}
 (b:Bounds W A R H Y₀ S U C B)
 (invoice:∀ (p:Mix) (r:Rate),Check p r h l→
    r.total (p.eval (8*A+20*R-8*(262144+U)) H A Y₀ (262144+U) C B) n0 n1 v den E i m)
 (level:32∣h) (jl:l=0):
 Rate.paid eight62 3989450 W n0 n1 v den E i m:=by
 have data:=invoice _ _ (certEight62 level jl)
 obtain ⟨hm,hu,hy,he,hc,hn,hb,ha⟩:=b
 unfold Rate.paid;simp only[Rate.total,Mix.eval] at data
 rcases ha with ha|ha<;>linarith only[hm,hu,hy,he,hc,hn,hb,data,ha]
end
end ProximityPrize.SubmissionBinaryLower.BetaDirect6430.J60
