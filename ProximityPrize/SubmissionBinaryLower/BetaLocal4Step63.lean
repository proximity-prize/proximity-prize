import ProximityPrize.SubmissionBinaryLower.BetaPolar63
set_option Elab.async false
namespace ProximityPrize.SubmissionBinaryLower.BetaDirect6430.J60
open B6407NativePlace.Jet60
set_option maxRecDepth 6500
set_option maxHeartbeats 3800000
theorem c4_0 {l:ℕ} {a H ρ τ y t φ i m:ℤ}
 (s:Site 0 l a H ρ τ y t φ i m) (dv:8∣τ) (jl:1≤l∧l≤4):
 839773*(a%2)≤485412*(8*a+20*ρ-8*τ)+247443*H-130739*a+447793*y-138032*τ+219491*max 0 (τ-8)+104565*(if l=1 then φ else 0)+7052653+8796*i+1691176*m:=by
 have ha:=s.ha;have ht:=s.ht;have tt:=s.intt;have hn:=s.nn;have mn:=s.mn
 have mh:=s.low (by decide);obtain ⟨d,pol⟩:=s.z rfl;have hy:=s.node (by decide)
 have f:=s.fl (by omega);have az:=f.az (by omega)
 have pl:-(t%2)≤(if l=1 then φ else 0):=by have:=f.s;split_ifs<;>omega
 by_cases eq:8*a+20*ρ-8*τ= -12
 · by_cases hp:τ=0
   · subst τ;omega
   have ht8:8≤τ:=by omega
   have odd:a%2=0:=by clear * - az hy eq ht8;omega
   have hH:a≤H+1:=by omega
   rw[odd,eq,max_eq_right (by omega:0≤τ-8)]
   have weak:-1≤(if l=1 then φ else 0):=by omega
   clear * - hH ha weak ht8 dv hn mn eq hy odd
   by_cases e:τ=8
   · have h4:4≤a:=by omega
     omega
   have h16:16≤τ:=by omega
   omega
 grind -ring
theorem c4_1 {l:ℕ} {a H ρ τ y t φ i m:ℤ}
 (s:Site 1 l a H ρ τ y t φ i m) (dv:8∣τ) (jl:1≤l∧l≤4):
 839773*(a%2)≤485412*(8*a+20*ρ-8*τ)+247443*H-130739*a+447793*y-138032*τ+219491*max 0 (τ-8)+104565*(if l=1 then φ else 0)+3479585+8796*i+1691176*m:=by
 have ha:=s.ha;have ht:=s.ht;have tt:=s.intt;have hn:=s.nn;have mn:=s.mn
 have mh:=s.low (by decide);obtain ⟨d,pol,pos,first,tr⟩:=s.o rfl;have hy:=s.node (by decide)
 have pay:=s.one rfl;have f:=s.fl (by omega);have az:=f.az (by omega)
 have pl:-(t%2)≤(if l=1 then φ else 0):=by have:=f.s;split_ifs<;>omega
 by_cases hrd:8*a+20*ρ-8*τ= -8
 ·have hard:=hrd;have gt:0<τ:=(pos hard).1;rw[ite_eq_left gt] at hy
  have hi:8≤τ:=by omega
  have bound:=(pos hard).2;have b:=s.hard (by omega) hi (Or.inl ⟨rfl,hard⟩)
  have par:=b.par (by omega);have st:=b.stand (by omega)
  have bonus:5≤a→3*a≥2*t+3→a+y+ρ-2*τ≤ -5→-(a+y+ρ-2*τ)≤(if l=1 then φ else 0)∨1≤ m:=by
      have b1:=b.fast;have b2:=b.tip;split_ifs<;>omega
  have lo:8≤τ:=by clear * - dv hi;omega
  subst y;have shortH:a+1≤t:=by clear * - bound tt;omega
  have pp:2≤a→1≤ i:=fun h=>pay h (by omega) (by omega)
  have weak:-1≤(if l=1 then φ else 0):=by clear * - pl;omega
  have ao:a%2=1:=by clear * - hard az;omega
  have minA:1≤a:=by clear * - ha ao;omega
  rw[max_eq_right (by omega:0≤τ-8)];rw[hard,ao]
  clear * - lo hard tt dv shortH hn mn minA pp par st pl bonus ao
  obtain ⟨v,hv⟩:4∣ρ:=by clear * - dv hard ao;omega
  subst ρ;have ea:a=τ-10*v-1:=by clear * - hard;omega
  subst a;have hs:H=2*t-(τ-10*v-1)-1:=by clear * - tt;omega
  subst H;clear hard tt ao;grind -ring
 grind -ring
theorem c4_2 {l:ℕ} {a H ρ τ y t φ i m:ℤ}
 (s:Site 2 l a H ρ τ y t φ i m) (dv:8∣τ) (jl:1≤l∧l≤4):
 839773*(a%2)+(if 1≤a then 90138 else 0)≤485412*(8*a+20*ρ-8*τ)+247443*H-130739*a+447793*y-138032*τ+219491*max 0 (τ-8)+104565*(if l=1 then φ else 0)+8796*i+1691176*m:=by
 have ha:=s.ha;have ht:=s.ht;have tt:=s.intt;have hn:=s.nn;have mn:=s.mn
 have mh:=s.mid (by decide);obtain ⟨d,pol,pos,mi,tr,no4⟩:=s.d rfl;have hy:=s.node (by decide)
 have pay:=s.two rfl;have f:=s.fl (by omega);have az:=f.az (by omega)
 have pl:-(t%2)≤(if l=1 then φ else 0):=by have:=f.s;split_ifs<;>omega
 by_cases hrd:8*a+20*ρ-8*τ= 0∧0<τ
 ·obtain ⟨hard,gt⟩:=hrd;rw[ite_eq_left gt] at hy
  have hi:8≤τ:=by omega
  have bound:=(pos hard).1 gt;have b:=s.hard (by omega) hi (Or.inr ⟨rfl,hard⟩)
  have par:=b.par (by omega);have st:=b.stand (by omega);have deep:2≤ρ→a+5≤H:=by omega
  have bonus:5≤a→3*a≥2*t+3→a+y+ρ-2*τ≤ -5→-(a+y+ρ-2*τ)≤(if l=1 then φ else 0)∨1≤ m:=by
      have b1:=b.fast;have b2:=b.tip;split_ifs<;>omega
  have lo:8≤τ:=by clear * - dv hi;omega
  subst y;have shortH:a+1≤t:=by clear * - bound tt;omega
  have pp:1≤a→1≤ i:=fun h=>pay h (by omega) (by omega)
  have weak:-1≤(if l=1 then φ else 0):=by clear * - pl;omega
  have ao:a%2=1:=by clear * - hard az;omega
  have minA:1≤a:=by clear * - ha ao;omega
  rw[max_eq_right (by omega:0≤τ-8)];rw[hard,ao];rw[ite_eq_left minA]
  clear * - lo hard tt dv shortH hn mn minA pp par st deep pl bonus weak ao
  obtain ⟨v,hv⟩:4∣ρ-2:=by clear * - dv hard ao;omega
  have ec:ρ=4*v+2:=by omega
  clear hv;subst ρ;have ea:a=τ-10*v-5:=by clear * - hard;omega
  subst a;have hs:H=2*t-(τ-10*v-5)-1:=by clear * - tt;omega
  subst H;clear hard tt ao;grind -ring
 grind -ring
theorem c4_3 {l:ℕ} {a H ρ τ y t φ i m:ℤ}
 (s:Site 3 l a H ρ τ y t φ i m) (dv:8∣τ) (jl:1≤l∧l≤4):
 839773*(a%2)≤485412*(8*a+20*ρ-8*τ)+247443*H-130739*a+447793*y-138032*τ+219491*max 0 (τ-8)+104565*(if l=1 then φ else 0)-3876864:=by
 have ha:=s.ha;have ht:=s.ht;have tt:=s.intt;have hn:=s.nn;have mn:=s.mn
 have mh:=s.mid (by decide);obtain ⟨d,sim,tr⟩:=s.tri rfl;have hy:=s.node (by decide)
 have f:=s.fl (by omega);have az:=f.az (by omega)
 have pl:-(t%2)≤(if l=1 then φ else 0):=by have:=f.s;split_ifs<;>omega
 grind -ring
theorem c4_4 {l:ℕ} {a H ρ τ y t φ i m:ℤ}
 (s:Site 4 l a H ρ τ y t φ i m) (dv:8∣τ) (jl:1≤l∧l≤4):
 839773*(a%2)≤485412*(8*a+20*ρ-8*τ)+247443*H-130739*a+447793*y-138032*τ+219491*max 0 (τ-8)+104565*(if l=1 then φ else 0):=by
 have ha:=s.ha;have ht:=s.ht;have tt:=s.intt;have hn:=s.nn;have mn:=s.mn
 have mh:=s.mid (by decide);obtain ⟨⟨yl,yh⟩,yu,d,do0,pol,pos,mi,tr1,tr2⟩:=s.out rfl
 have f:=s.fl (by omega);have az:=f.az (by omega)
 have pl:-(t%2)≤(if l=1 then φ else 0):=by have:=f.s;split_ifs<;>omega
 have weak:-1≤(if l=1 then φ else 0):=by clear * - pl;omega
 by_cases zero:8*a+20*ρ-8*τ=0
 · have alt:a%2=0:=by clear * - az zero ht yu do0;omega
   have y0:y=0:=by clear * - az zero alt yl yh;omega
   have small:a≤H:=by clear * - zero mh pol y0;omega
   rw[zero,alt]
   have pay0:H=a→0≤(if l=1 then φ else 0):=by clear * - pl tt alt y0;omega
   have q:τ=0∨8≤τ:=by clear * - ht dv;omega
   have even:H=a∨a+2≤H:=by clear * - tt y0 small;omega
   have ex:τ=8→8≤a:=by clear * - alt ha zero;omega
   have more:τ=0∨τ=8∨τ=16∨τ=24∨32≤τ:=by clear * - ht dv;omega
   have fee:τ=8→a=8→H=a→8≤(if l=1 then φ else 0):=by
     intro u v w
     by_cases z:l=1
     · rw[if_pos z];exact s.boost63 rfl z u v (by omega) (by omega)
     exfalso;exact (s.extra rfl).2.2.2.1 zero w.symm (by omega) jl.2 (by omega) (by omega)
   clear * - ha ht y0 alt even ex more q weak pay0 zero small fee
   rcases even with rfl|he
   · have := pay0 rfl
     rcases more with rfl|rfl|rfl|rfl|h32 <;> omega
   · rcases more with rfl|rfl|rfl|rfl|h32 <;> omega
 have big:4≤8*a+20*ρ-8*τ:=by clear * - d zero;omega
 clear * - ha ht mh yl yh pol big weak tt dv yu
 by_cases h4:8*a+20*ρ-8*τ=4
 · by_cases h8:τ=8 <;> omega
 omega
theorem cert4 {h:ℤ} {l:ℕ} (level:h=8) (jl:1≤l∧l≤4):
 Check ⟨485412,247443,-130739,447793,-138032,219491,if l=1 then 104565 else 0⟩ tall h l:=by
 intro k a H ρ τ y t φ i m row dv
 have hi:=row.nn
 have hm:=row.mn
 have cap:=row.kind
 subst h;have dw:=dv
 interval_cases k
 ·have c:=c4_0 row dw jl;simp[tall,Rate.pen,Rate.node,Mix.eval];split_ifs at *<;>omega
 ·have c:=c4_1 row dw jl;simp[tall,Rate.pen,Rate.node,Mix.eval];split_ifs at *<;>omega
 ·have c:=c4_2 row dw jl;simp[tall,Rate.pen,Rate.node,Mix.eval];split_ifs at *<;>omega
 ·have c:=c4_3 row dw jl;simp[tall,Rate.pen,Rate.node,Mix.eval];split_ifs at *<;>omega
 ·have c:=c4_4 row dw jl;simp[tall,Rate.pen,Rate.node,Mix.eval];split_ifs at *<;>omega
theorem pay4 {W A R H Y₀ S U C B n0 n1 v den E i m h:ℤ} {l:ℕ}
 (b:Bounds W A R H Y₀ S U C B)
 (invoice:∀ (p:Mix) (r:Rate),Check p r h l→
    r.total (p.eval (8*A+20*R-8*(262144+U)) H A Y₀ (262144+U) C B) n0 n1 v den E i m)
 (level:h=8) (jl:1≤l∧l≤4) (infty:3*A+8*R+S-8*U≤3*W-8):
 Rate.paid tall 4011565 W n0 n1 v den E i m:=by
 have data:=invoice _ _ (cert4 level jl)
 obtain ⟨hm,hu,hy,he,hc,hn,hb,ha⟩:=b
 unfold Rate.paid;simp only[Rate.total,Mix.eval] at data
 split_ifs at data<;>linarith only[hm,hu,hy,he,hc,hn,hb,data,infty]
end ProximityPrize.SubmissionBinaryLower.BetaDirect6430.J60
