import ProximityPrize.SubmissionBinaryLower.BetaRate60n9
set_option Elab.async false
namespace ProximityPrize.SubmissionBinaryLower.BetaDirect6430.J60
open B6407NativePlace.Jet60
set_option maxRecDepth 6400
set_option maxHeartbeats 1800000
section
theorem c3_0 {l:ℕ} {a H ρ τ y t φ i m:ℤ}
 (s:Site 0 l a H ρ τ y t φ i m) (dv:8∣τ) (jl:1≤ l∧l≤4):
 848757*(a%2)≤489248*(8*a+20*ρ-8*τ)+165126*H-79110*a+444275*y-86016*τ+148802*max 0 (τ-8)+82563*(if l=1 then φ else 0)+6966190+150996*i+732714*m:=by
 have ha:=s.ha;have ht:=s.ht;have tt:=s.intt;have hn:=s.nn;have mn:=s.mn
 have mh:=s.low (by decide);obtain ⟨d,pol⟩:=s.z rfl;have hy:=s.node (by decide)
 have f:=s.fl (by omega);have az:=f.az (by omega)
 have pl:-(t%2)≤(if l=1 then φ else 0):=by have:=f.s;split_ifs<;>omega
 by_cases eq:8*a+20*ρ-8*τ= -12
 · grind -ring
 grind -ring
theorem c3_1 {l:ℕ} {a H ρ τ y t φ i m:ℤ}
 (s:Site 1 l a H ρ τ y t φ i m) (dv:8∣τ) (jl:1≤ l∧l≤4):
 848757*(a%2)≤489248*(8*a+20*ρ-8*τ)+165126*H-79110*a+444275*y-86016*τ+148802*max 0 (τ-8)+82563*(if l=1 then φ else 0)+3431185+150996*i+732714*m:=by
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
theorem c3_2 {l:ℕ} {a H ρ τ y t φ i m:ℤ}
 (s:Site 2 l a H ρ τ y t φ i m) (dv:8∣τ) (jl:1≤ l∧l≤4):
 848757*(a%2)+(if 1≤a then 101349 else 0)≤489248*(8*a+20*ρ-8*τ)+165126*H-79110*a+444275*y-86016*τ+148802*max 0 (τ-8)+82563*(if l=1 then φ else 0)+150996*i+732714*m:=by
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
theorem c3_3 {l:ℕ} {a H ρ τ y t φ i m:ℤ}
 (s:Site 3 l a H ρ τ y t φ i m) (dv:8∣τ) (jl:1≤ l∧l≤4):
 848757*(a%2)≤489248*(8*a+20*ρ-8*τ)+165126*H-79110*a+444275*y-86016*τ+148802*max 0 (τ-8)+82563*(if l=1 then φ else 0)-3627474+150996*i+732714*m:=by
 have ha:=s.ha;have ht:=s.ht;have tt:=s.intt;have hn:=s.nn;have mn:=s.mn
 have mh:=s.mid (by decide);obtain ⟨d,sim,tr⟩:=s.tri rfl;have hy:=s.node (by decide)
 have f:=s.fl (by omega);have az:=f.az (by omega)
 have pl:-(t%2)≤(if l=1 then φ else 0):=by have:=f.s;split_ifs<;>omega
 grind -ring
theorem c3_4 {l:ℕ} {a H ρ τ y t φ i m:ℤ}
 (s:Site 4 l a H ρ τ y t φ i m) (dv:8∣τ) (jl:1≤ l∧l≤4):
 848757*(a%2)≤489248*(8*a+20*ρ-8*τ)+165126*H-79110*a+444275*y-86016*τ+148802*max 0 (τ-8)+82563*(if l=1 then φ else 0):=by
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
   clear * - ha ht y0 alt even ex more q weak pay0 zero small
   rcases even with rfl|he
   · have := pay0 rfl
     rcases more with rfl|rfl|rfl|rfl|h32 <;> omega
   · rcases more with rfl|rfl|rfl|rfl|h32 <;> omega
 have big:4≤8*a+20*ρ-8*τ:=by clear * - d zero;omega
 clear * - ha ht mh yl yh pol big weak;omega
end
section
theorem cert3 {h:ℤ} {l:ℕ} (level:h=8) (jl:1≤ l∧l≤4):
 Check ⟨489248,165126,-79110,444275,-86016,148802,if l=1 then 82563 else 0⟩ (low false) h l:=by
 intro k a H ρ τ y t φ i m row dv
 subst h;have hi:=row.nn;have hm:=row.mn;have cap:=row.kind
 interval_cases k
 ·have c:=c3_0 row dv jl;simp[low,Rate.pen,Rate.node,Mix.eval];split_ifs at *<;>omega
 ·have c:=c3_1 row dv jl;simp[low,Rate.pen,Rate.node,Mix.eval];split_ifs at *<;>omega
 ·have c:=c3_2 row dv jl;simp[low,Rate.pen,Rate.node,Mix.eval];split_ifs at *<;>omega
 ·have c:=c3_3 row dv jl;simp[low,Rate.pen,Rate.node,Mix.eval];split_ifs at *<;>omega
 ·have c:=c3_4 row dv jl;simp[low,Rate.pen,Rate.node,Mix.eval];split_ifs at *<;>omega
theorem pay3 {W A R H Y₀ S U C B n0 n1 v den E i m h:ℤ} {l:ℕ}
 (b:Bounds W A R H Y₀ S U C B)
 (invoice:∀ (p:Mix) (r:Rate),Check p r h l→
    r.total (p.eval (8*A+20*R-8*(262144+U)) H A Y₀ (262144+U) C B) n0 n1 v den E i m)
 (level:h=8) (jl:1≤ l∧l≤4) (infty:A+4*R≤W-4):
 Rate.paid (low false) 3998898 W n0 n1 v den E i m:=by
 have data:=invoice _ _ (cert3 level jl)
 obtain ⟨hm,hu,hy,he,hc,hn,hb,ha⟩:=b
 unfold Rate.paid;simp only[Rate.total,Mix.eval] at data
 split_ifs at data<;>linarith only[hm,hu,hy,he,hc,hn,hb,data,infty]
end
section
theorem c4_0 {l:ℕ} {a H ρ τ y t φ i m:ℤ}
 (s:Site 0 l a H ρ τ y t φ i m) (dv:8∣τ) (jl:1≤ l∧l≤4):
 848757*(a%2)≤488313*(8*a+20*ρ-8*τ)+161850*H-68354*a+460667*y-93496*τ+157332*max 0 (τ-8)+80923*(if l=1 then φ else 0)+6966190+150996*i+732714*m:=by
 have ha:=s.ha;have ht:=s.ht;have tt:=s.intt;have hn:=s.nn;have mn:=s.mn
 have mh:=s.low (by decide);obtain ⟨d,pol⟩:=s.z rfl;have hy:=s.node (by decide)
 have f:=s.fl (by omega);have az:=f.az (by omega)
 have pl:-(t%2)≤(if l=1 then φ else 0):=by have:=f.s;split_ifs<;>omega
 by_cases eq:8*a+20*ρ-8*τ= -12
 · grind -ring
 grind -ring
theorem c4_1 {l:ℕ} {a H ρ τ y t φ i m:ℤ}
 (s:Site 1 l a H ρ τ y t φ i m) (dv:8∣τ) (jl:1≤ l∧l≤4):
 848757*(a%2)≤488313*(8*a+20*ρ-8*τ)+161850*H-68354*a+460667*y-93496*τ+157332*max 0 (τ-8)+80923*(if l=1 then φ else 0)+3431185+150996*i+732714*m:=by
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
 (s:Site 2 l a H ρ τ y t φ i m) (dv:8∣τ) (jl:1≤ l∧l≤4):
 848757*(a%2)+(if 1≤a then 101349 else 0)≤488313*(8*a+20*ρ-8*τ)+161850*H-68354*a+460667*y-93496*τ+157332*max 0 (τ-8)+80923*(if l=1 then φ else 0)+150996*i+732714*m:=by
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
 (s:Site 3 l a H ρ τ y t φ i m) (dv:8∣τ) (jl:1≤ l∧l≤4):
 848757*(a%2)≤488313*(8*a+20*ρ-8*τ)+161850*H-68354*a+460667*y-93496*τ+157332*max 0 (τ-8)+80923*(if l=1 then φ else 0)-3627474+150996*i+732714*m:=by
 have ha:=s.ha;have ht:=s.ht;have tt:=s.intt;have hn:=s.nn;have mn:=s.mn
 have mh:=s.mid (by decide);obtain ⟨d,sim,tr⟩:=s.tri rfl;have hy:=s.node (by decide)
 have f:=s.fl (by omega);have az:=f.az (by omega)
 have pl:-(t%2)≤(if l=1 then φ else 0):=by have:=f.s;split_ifs<;>omega
 grind -ring
theorem c4_4 {l:ℕ} {a H ρ τ y t φ i m:ℤ}
 (s:Site 4 l a H ρ τ y t φ i m) (dv:8∣τ) (jl:1≤ l∧l≤4):
 848757*(a%2)≤488313*(8*a+20*ρ-8*τ)+161850*H-68354*a+460667*y-93496*τ+157332*max 0 (τ-8)+80923*(if l=1 then φ else 0):=by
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
   clear * - ha ht y0 alt even ex more q weak pay0 zero small
   rcases even with rfl|he
   · have := pay0 rfl
     rcases more with rfl|rfl|rfl|rfl|h32 <;> omega
   · rcases more with rfl|rfl|rfl|rfl|h32 <;> omega
 have big:4≤8*a+20*ρ-8*τ:=by clear * - d zero;omega
 clear * - ha ht mh yl yh pol big weak;omega
end
section
theorem cert4 {h:ℤ} {l:ℕ} (level:h=8) (jl:1≤ l∧l≤4):
 Check ⟨488313,161850,-68354,460667,-93496,157332,if l=1 then 80923 else 0⟩ (low false) h l:=by
 intro k a H ρ τ y t φ i m row dv
 subst h;have hi:=row.nn;have hm:=row.mn;have cap:=row.kind
 interval_cases k
 ·have c:=c4_0 row dv jl;simp[low,Rate.pen,Rate.node,Mix.eval];split_ifs at *<;>omega
 ·have c:=c4_1 row dv jl;simp[low,Rate.pen,Rate.node,Mix.eval];split_ifs at *<;>omega
 ·have c:=c4_2 row dv jl;simp[low,Rate.pen,Rate.node,Mix.eval];split_ifs at *<;>omega
 ·have c:=c4_3 row dv jl;simp[low,Rate.pen,Rate.node,Mix.eval];split_ifs at *<;>omega
 ·have c:=c4_4 row dv jl;simp[low,Rate.pen,Rate.node,Mix.eval];split_ifs at *<;>omega
theorem pay4 {W A R H Y₀ S U C B n0 n1 v den E i m h:ℤ} {l:ℕ}
 (b:Bounds W A R H Y₀ S U C B)
 (invoice:∀ (p:Mix) (r:Rate),Check p r h l→
    r.total (p.eval (8*A+20*R-8*(262144+U)) H A Y₀ (262144+U) C B) n0 n1 v den E i m)
 (level:h=8) (jl:1≤ l∧l≤4) (infty:3*A+8*R+S-8*U≤3*W-8):
 Rate.paid (low false) 3998898 W n0 n1 v den E i m:=by
 have data:=invoice _ _ (cert4 level jl)
 obtain ⟨hm,hu,hy,he,hc,hn,hb,ha⟩:=b
 unfold Rate.paid;simp only[Rate.total,Mix.eval] at data
 split_ifs at data<;>linarith only[hm,hu,hy,he,hc,hn,hb,data,infty]
end
section
theorem c5_0 {l:ℕ} {a H ρ τ y t φ i m:ℤ}
 (s:Site 0 l a H ρ τ y t φ i m) (dv:8∣τ) (jl:l=0):
 848757*(a%2)≤492053*(8*a+20*ρ-8*τ)+63576*H+480132*y-63576*τ+79470*max 0 (τ-8)+103743*φ+6966190+150996*i+732714*m:=by
 have ha:=s.ha;have ht:=s.ht;have tt:=s.intt;have hn:=s.nn;have mn:=s.mn
 have mh:=s.low (by decide);obtain ⟨d,pol⟩:=s.z rfl;have hy:=s.node (by decide)
 have f:=s.fl (by omega);have pl:=f.a jl
 by_cases eq:8*a+20*ρ-8*τ= -12
 · grind -ring
 grind -ring
theorem c5_1 {l:ℕ} {a H ρ τ y t φ i m:ℤ}
 (s:Site 1 l a H ρ τ y t φ i m) (dv:8∣τ) (jl:l=0):
 848757*(a%2)≤492053*(8*a+20*ρ-8*τ)+63576*H+480132*y-63576*τ+79470*max 0 (τ-8)+103743*φ+3431185+150996*i+732714*m:=by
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
 848757*(a%2)+(if 1≤a then 101349 else 0)≤492053*(8*a+20*ρ-8*τ)+63576*H+480132*y-63576*τ+79470*max 0 (τ-8)+103743*φ+150996*i+732714*m:=by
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
 848757*(a%2)≤492053*(8*a+20*ρ-8*τ)+63576*H+480132*y-63576*τ+79470*max 0 (τ-8)+103743*φ-3627474+150996*i+732714*m:=by
 have ha:=s.ha;have ht:=s.ht;have tt:=s.intt;have hn:=s.nn;have mn:=s.mn
 have mh:=s.mid (by decide);obtain ⟨d,sim,tr⟩:=s.tri rfl;have hy:=s.node (by decide)
 have f:=s.fl (by omega);have pl:=f.a jl;grind -ring
theorem c5_4 {l:ℕ} {a H ρ τ y t φ i m:ℤ}
 (s:Site 4 l a H ρ τ y t φ i m) (dv:8∣τ) (jl:l=0):
 848757*(a%2)≤492053*(8*a+20*ρ-8*τ)+63576*H+480132*y-63576*τ+79470*max 0 (τ-8)+103743*φ:=by
 have ha:=s.ha;have ht:=s.ht;have tt:=s.intt;have hn:=s.nn;have mn:=s.mn
 have mh:=s.mid (by decide);obtain ⟨⟨yl,yh⟩,yu,d,do0,pol,pos,mi,tr1,tr2⟩:=s.out rfl
 have f:=s.fl (by omega);have pl:=f.a jl;grind -ring
end
section
theorem cert5 {h:ℤ} {l:ℕ} (level:h=8) (jl:l=0):
 Check ⟨492053,63576,0,480132,-63576,79470,103743⟩ (low false) h l:=by
 intro k a H ρ τ y t φ i m row dv
 subst h;have hi:=row.nn;have hm:=row.mn;have cap:=row.kind
 interval_cases k
 ·have c:=c5_0 row dv jl;simp[low,Rate.pen,Rate.node,Mix.eval];omega
 ·have c:=c5_1 row dv jl;simp[low,Rate.pen,Rate.node,Mix.eval];omega
 ·have c:=c5_2 row dv jl;simp[low,Rate.pen,Rate.node,Mix.eval];omega
 ·have c:=c5_3 row dv jl;simp[low,Rate.pen,Rate.node,Mix.eval];omega
 ·have c:=c5_4 row dv jl;simp[low,Rate.pen,Rate.node,Mix.eval];omega
theorem pay5 {W A R H Y₀ S U C B n0 n1 v den E i m h:ℤ} {l:ℕ}
 (b:Bounds W A R H Y₀ S U C B)
 (invoice:∀ (p:Mix) (r:Rate),Check p r h l→
    r.total (p.eval (8*A+20*R-8*(262144+U)) H A Y₀ (262144+U) C B) n0 n1 v den E i m)
 (level:h=8) (jl:l=0):
 Rate.paid (low false) 3998898 W n0 n1 v den E i m:=by
 have data:=invoice _ _ (cert5 level jl)
 obtain ⟨hm,hu,hy,he,hc,hn,hb,ha⟩:=b
 unfold Rate.paid;simp only[Rate.total,Mix.eval] at data
 rcases ha with ha|ha<;>linarith only[hm,hu,hy,he,hc,hn,hb,data,ha]
end
section
theorem c6_0 {l:ℕ} {a H ρ τ y t φ i m:ℤ}
 (s:Site 0 l a H ρ τ y t φ i m) (dv:16∣τ) (jl:l=1):
 864759*(a%2)≤499939*(8*a+20*ρ-8*τ)+26879*H-26391*a+491142*y+50033*φ+6927126+148240*i+814926*m:=by
 have ha:=s.ha;have ht:=s.ht;have tt:=s.intt;have hn:=s.nn;have mn:=s.mn
 have mh:=s.low (by decide);obtain ⟨d,pol⟩:=s.z rfl;have hy:=s.node (by decide)
 have f:=s.fl (by omega);have az:=f.az (by omega);have pl:=f.s jl
 by_cases eq:8*a+20*ρ-8*τ= -12
 · grind -ring
 grind -ring
theorem c6_1 {l:ℕ} {a H ρ τ y t φ i m:ℤ}
 (s:Site 1 l a H ρ τ y t φ i m) (dv:16∣τ) (jl:l=1):
 864759*(a%2)≤499939*(8*a+20*ρ-8*τ)+26879*H-26391*a+491142*y+50033*φ+3404929+148240*i+814926*m:=by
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
 864759*(a%2)+(if 1≤a then 114671 else 0)≤499939*(8*a+20*ρ-8*τ)+26879*H-26391*a+491142*y+50033*φ+148240*i+814926*m:=by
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
 864759*(a%2)≤499939*(8*a+20*ρ-8*τ)+26879*H-26391*a+491142*y+50033*φ-3588514+148240*i+814926*m:=by
 have ha:=s.ha;have ht:=s.ht;have tt:=s.intt;have hn:=s.nn;have mn:=s.mn
 have mh:=s.mid (by decide);obtain ⟨d,sim,tr⟩:=s.tri rfl;have hy:=s.node (by decide)
 have f:=s.fl (by omega);have az:=f.az (by omega);have pl:=f.s jl;grind -ring
theorem c6_4 {l:ℕ} {a H ρ τ y t φ i m:ℤ}
 (s:Site 4 l a H ρ τ y t φ i m) (dv:16∣τ) (jl:l=1):
 864759*(a%2)≤499939*(8*a+20*ρ-8*τ)+26879*H-26391*a+491142*y+50033*φ:=by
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
end
section
theorem cert6 {h:ℤ} {l:ℕ} (level:16∣h) (jl:l=1):
 Check ⟨499939,26879,-26391,491142,0,0,50033⟩ tall h l:=by
 intro k a H ρ τ y t φ i m row dv
 have dw:=level.trans dv;have hi:=row.nn;have hm:=row.mn;have cap:=row.kind
 interval_cases k
 ·have c:=c6_0 row dw jl;simp[tall,Rate.pen,Rate.node,Mix.eval];omega
 ·have c:=c6_1 row dw jl;simp[tall,Rate.pen,Rate.node,Mix.eval];omega
 ·have c:=c6_2 row dw jl;simp[tall,Rate.pen,Rate.node,Mix.eval];omega
 ·have c:=c6_3 row dw jl;simp[tall,Rate.pen,Rate.node,Mix.eval];omega
 ·have c:=c6_4 row dw jl;simp[tall,Rate.pen,Rate.node,Mix.eval];omega
theorem pay6 {W A R H Y₀ S U C B n0 n1 v den E i m h:ℤ} {l:ℕ}
 (b:Bounds W A R H Y₀ S U C B)
 (invoice:∀ (p:Mix) (r:Rate),Check p r h l→
    r.total (p.eval (8*A+20*R-8*(262144+U)) H A Y₀ (262144+U) C B) n0 n1 v den E i m)
 (level:16∣h) (jl:l=1):
 Rate.paid tall 3994603 W n0 n1 v den E i m:=by
 have data:=invoice _ _ (cert6 level jl)
 obtain ⟨hm,hu,hy,he,hc,hn,hb,ha⟩:=b
 unfold Rate.paid;simp only[Rate.total,Mix.eval] at data
 rcases ha with ha|ha<;>linarith only[hm,hu,hy,he,hc,hn,hb,data,ha]
end
