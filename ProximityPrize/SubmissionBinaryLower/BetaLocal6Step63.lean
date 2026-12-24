import ProximityPrize.SubmissionBinaryLower.BetaPolar63
set_option Elab.async false
namespace ProximityPrize.SubmissionBinaryLower.BetaDirect6430.J60
open B6407NativePlace.Jet60
set_option maxRecDepth 6500
set_option maxHeartbeats 3800000
theorem c6_0 {l:ℕ} {a H ρ τ y t φ i m:ℤ}
 (s:Site 0 l a H ρ τ y t φ i m) (dv:16∣τ) (jl:l=1):
 863960*(a%2)≤500000*(8*a+20*ρ-8*τ)+28309*H-28309*a+462291*y+52*τ+51440*φ+6921404+148174*i+854876*m:=by
 have ha:=s.ha;have ht:=s.ht;have tt:=s.intt;have hn:=s.nn;have mn:=s.mn
 have mh:=s.low (by decide);obtain ⟨d,pol⟩:=s.z rfl;have hy:=s.node (by decide)
 have f:=s.fl (by omega);have az:=f.az (by omega);have pl:=f.s jl
 by_cases eq:8*a+20*ρ-8*τ= -12
 · grind -ring
 grind -ring
theorem c6_1 {l:ℕ} {a H ρ τ y t φ i m:ℤ}
 (s:Site 1 l a H ρ τ y t φ i m) (dv:16∣τ) (jl:l=1):
 863960*(a%2)≤500000*(8*a+20*ρ-8*τ)+28309*H-28309*a+462291*y+52*τ+51440*φ+3402153+148174*i+854876*m:=by
 have ha:=s.ha;have ht:=s.ht;have tt:=s.intt;have hn:=s.nn;have mn:=s.mn
 have mh:=s.low (by decide);obtain ⟨d,pol,pos,first,tr⟩:=s.o rfl;have hy:=s.node (by decide)
 have pay:=s.one rfl;have f:=s.fl (by omega);have az:=f.az (by omega);have pl:=f.s jl
 by_cases hrd:8*a+20*ρ-8*τ= -8
 ·have hard:=hrd;have gt:0<τ:=(pos hard).1;rw[ite_eq_left gt] at hy
  have hi:8≤τ:=by omega
  have bound:=(pos hard).2;have b:=s.hard (by omega) hi (Or.inl ⟨rfl,hard⟩)
  have par:=b.par (by omega);have st:=b.stand (by omega);have fast:=b.fast jl;have slow:=b.slow jl
  have lo:16≤τ:=by clear * - dv hi;omega
  subst y;have shortH:a+1≤t:=by clear * - bound tt;omega
  have pp:2≤a→1≤ i:=fun h=>pay h (by omega) (by omega)
  have weak:-1≤φ:=by clear * - pl;omega
  have ao:a%2=1:=by clear * - hard az;omega
  have minA:1≤a:=by clear * - ha ao;omega
  rw[hard,ao]
  clear * - lo hard tt dv shortH hn mn minA pp st pl fast slow ao
  obtain ⟨v,hv⟩:4∣ρ:=by clear * - dv hard ao;omega
  subst ρ;have ea:a=τ-10*v-1:=by clear * - hard;omega
  subst a;have hs:H=2*t-(τ-10*v-1)-1:=by clear * - tt;omega
  subst H;clear hard tt ao;grind -ring
 have weak:-1≤φ:=by clear * - pl;omega
 have py:0≤y:=by clear * - hy;omega
 have low:-4≤8*a+20*ρ-8*τ:=by clear * - hrd d;omega
 have pol1:a≤H+(8*a+20*ρ-8*τ)+12:=by clear * - low mh pol;omega
 clear * - ht ha hn mn mh py low pol1 weak;omega
theorem c6_2 {l:ℕ} {a H ρ τ y t φ i m:ℤ}
 (s:Site 2 l a H ρ τ y t φ i m) (dv:16∣τ) (jl:l=1):
 863960*(a%2)+(if 1≤a then 114520 else 0)≤500000*(8*a+20*ρ-8*τ)+28309*H-28309*a+462291*y+52*τ+51440*φ+148174*i+854876*m:=by
 have ha:=s.ha;have ht:=s.ht;have tt:=s.intt;have hn:=s.nn;have mn:=s.mn
 have mh:=s.mid (by decide);obtain ⟨d,pol,pos,mi,tr,no4⟩:=s.d rfl;have hy:=s.node (by decide)
 have pay:=s.two rfl;have f:=s.fl (by omega);have az:=f.az (by omega);have pl:=f.s jl
 by_cases hrd:8*a+20*ρ-8*τ= 0∧0<τ
 ·obtain ⟨hard,gt⟩:=hrd;rw[ite_eq_left gt] at hy
  have hi:8≤τ:=by omega
  have bound:=(pos hard).1 gt;have b:=s.hard (by omega) hi (Or.inr ⟨rfl,hard⟩)
  have par:=b.par (by omega);have st:=b.stand (by omega);have deep:2≤ρ→a+5≤H:=by omega
  have fast:=b.fast jl;have slow:=b.slow jl
  have lo:16≤τ:=by clear * - dv hi;omega
  subst y;have shortH:a+1≤t:=by clear * - bound tt;omega
  have pp:1≤a→1≤ i:=fun h=>pay h (by omega) (by omega)
  have weak:-1≤φ:=by clear * - pl;omega
  have ao:a%2=1:=by clear * - hard az;omega
  have minA:1≤a:=by clear * - ha ao;omega
  rw[hard,ao];rw[ite_eq_left minA]
  clear * - lo hard tt dv shortH hn mn minA pp par st deep pl fast slow weak ao
  obtain ⟨v,hv⟩:4∣ρ-2:=by clear * - dv hard ao;omega
  have ec:ρ=4*v+2:=by omega
  clear hv;subst ρ;have ea:a=τ-10*v-5:=by clear * - hard;omega
  subst a;have hs:H=2*t-(τ-10*v-5)-1:=by clear * - tt;omega
  subst H;clear hard tt ao;grind -ring
 grind -ring
theorem c6_3 {l:ℕ} {a H ρ τ y t φ i m:ℤ}
 (s:Site 3 l a H ρ τ y t φ i m) (dv:16∣τ) (jl:l=1):
 863960*(a%2)≤500000*(8*a+20*ρ-8*τ)+28309*H-28309*a+462291*y+52*τ+51440*φ-3585225:=by
 have ha:=s.ha;have ht:=s.ht;have tt:=s.intt;have hn:=s.nn;have mn:=s.mn
 have mh:=s.mid (by decide);obtain ⟨d,sim,tr⟩:=s.tri rfl;have hy:=s.node (by decide)
 have f:=s.fl (by omega);have az:=f.az (by omega);have pl:=f.s jl;grind -ring
theorem c6_4 {l:ℕ} {a H ρ τ y t φ i m:ℤ}
 (s:Site 4 l a H ρ τ y t φ i m) (dv:16∣τ) (jl:l=1):
 863960*(a%2)≤500000*(8*a+20*ρ-8*τ)+28309*H-28309*a+462291*y+52*τ+51440*φ:=by
 have ha:=s.ha;have ht:=s.ht;have tt:=s.intt;have hn:=s.nn;have mn:=s.mn
 have mh:=s.mid (by decide);obtain ⟨⟨yl,yh⟩,yu,d,do0,pol,pos,mi,tr1,tr2⟩:=s.out rfl
 have f:=s.fl (by omega);have az:=f.az (by omega);have pl:=f.s jl
 have weak:-1≤φ:=by clear * - pl;omega
 by_cases zero:8*a+20*ρ-8*τ=0
 · have alt:a%2=0:=by clear * - az zero ht yu do0;omega
   have y0:y=0:=by clear * - az zero alt yl yh;omega
   have small:a≤H:=by clear * - zero mh pol y0;omega
   rw[zero,alt]
   have pay0:H=a→0≤φ:=by clear * - pl tt alt y0;omega
   have q:τ=0∨16≤τ:=by clear * - ht dv;omega
   have even:H=a∨a+2≤H:=by clear * - tt y0 small;omega
   have ex:τ=8→8≤a:=by clear * - alt ha zero;omega
   have more:τ=0∨τ=8∨τ=16∨τ=24∨32≤τ:=by clear * - ht dv;omega
   clear * - ha ht y0 alt even ex more q weak pay0 zero small
   rcases even with rfl|he
   · have := pay0 rfl
     rcases more with rfl|rfl|rfl|rfl|h32 <;> omega
   · rcases more with rfl|rfl|rfl|rfl|h32 <;> omega
 have big:4≤8*a+20*ρ-8*τ:=by clear * - d zero;omega
 clear * - ha ht mh yl yh pol big weak;omega
theorem cert6 {h:ℤ} {l:ℕ} (level:16∣h) (jl:l=1):
 Check ⟨500000,28309,-28309,462291,52,0,51440⟩ (low false) h l:=by
 intro k a H ρ τ y t φ i m row dv
 have hi:=row.nn
 have hm:=row.mn
 have cap:=row.kind
 have dw:=dvd_trans level dv
 interval_cases k
 ·have c:=c6_0 row dw jl;simp[low,Rate.pen,Rate.node,Mix.eval];omega
 ·have c:=c6_1 row dw jl;simp[low,Rate.pen,Rate.node,Mix.eval];omega
 ·have c:=c6_2 row dw jl;simp[low,Rate.pen,Rate.node,Mix.eval];omega
 ·have c:=c6_3 row dw jl;simp[low,Rate.pen,Rate.node,Mix.eval];omega
 ·have c:=c6_4 row dw jl;simp[low,Rate.pen,Rate.node,Mix.eval];omega
theorem pay6 {W A R H Y₀ S U C B n0 n1 v den E i m h:ℤ} {l:ℕ}
 (b:Bounds W A R H Y₀ S U C B)
 (invoice:∀ (p:Mix) (r:Rate),Check p r h l→
    r.total (p.eval (8*A+20*R-8*(262144+U)) H A Y₀ (262144+U) C B) n0 n1 v den E i m)
 (level:16∣h) (jl:l=1):
 Rate.paid (low false) 3999122 W n0 n1 v den E i m:=by
 have data:=invoice _ _ (cert6 level jl)
 obtain ⟨hm,hu,hy,he,hc,hn,hb,ha⟩:=b
 unfold Rate.paid;simp only[Rate.total,Mix.eval] at data
 rcases ha with ha|ha<;>linarith only[hm,hu,hy,he,hc,hn,hb,data,ha]
end ProximityPrize.SubmissionBinaryLower.BetaDirect6430.J60
