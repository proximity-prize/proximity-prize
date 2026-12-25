import ProximityPrize.SubmissionBinaryLower.BetaOrders66
set_option linter.all false
set_option Elab.async false
namespace ProximityPrize.SubmissionBinaryLower.BetaDirect6430.J60
open B6407NativePlace.Jet60
set_option maxRecDepth 6500
set_option maxHeartbeats 3800000
theorem c2h1_0 {l:ℕ} {a H ρ τ y t φ i m h:ℤ}
 (s:Site 0 l a H ρ τ y t φ i m) (hh:h=1) (dv:h∣τ) (jl:l=5):
 91*(a%2)≤33*(8*a+20*ρ-8*τ)+140*H-4*a-151*τ+207*max 0 (τ-h)+669:=by
 have ha:=s.ha;have ht:=s.ht;have tt:=s.intt;have hn:=s.nn;have mn:=s.mn
 have mh:=s.low (by decide);obtain ⟨d,pol⟩:=s.z rfl;have hy:=s.node (by decide)
 by_cases de0:8*a+20*ρ-8*τ= -12
 · rw[de0];obtain ⟨z,hz⟩:2∣ρ-1:=by clear * - de0;omega
   have rr:ρ=2*z+1:=by omega
   clear hz;subst ρ;have ea:a=τ-5*z-4:=by clear * - de0;omega
   subst a;grind -ring
 by_cases de1:8*a+20*ρ-8*τ= -8
 · rw[de1];obtain ⟨z,hz⟩:2∣ρ:=by clear * - de1;omega
   subst ρ;have ea:a=τ-5*z-1:=by clear * - de1;omega
   subst a;grind -ring
 have big:-4≤8*a+20*ρ-8*τ:=by clear * - d de0 de1;omega
 have hp (h:0<τ):=s.polar63 (by decide) h
 norm_num [B6407NativePlace.betaWronskianConstant,B6407NativePlace.betaContactConstant] at hp
 clear * - big ha ht mh hy pol hh hn mn tt dv hp
 subst h
 all_goals by_cases e:τ=0
 all_goals first | omega | (have := hp (by omega); first | omega | grind -ring)
theorem c2h1_1 {l:ℕ} {a H ρ τ y t φ i m h:ℤ}
 (s:Site 1 l a H ρ τ y t φ i m) (hh:h=1) (dv:h∣τ) (jl:l=5):
 91*(a%2)≤33*(8*a+20*ρ-8*τ)+140*H-4*a-151*τ+207*max 0 (τ-h)+326:=by
 have ha:=s.ha;have ht:=s.ht;have tt:=s.intt;have hn:=s.nn;have mn:=s.mn
 have mh:=s.low (by decide);obtain ⟨d,pol,pos,first,tr⟩:=s.o rfl;have hy:=s.node (by decide)
 have pay:=s.one rfl
 by_cases de1:8*a+20*ρ-8*τ= -8
 · rw[de1];obtain ⟨z,hz⟩:2∣ρ:=by clear * - de1;omega
   subst ρ;have ea:a=τ-5*z-1:=by clear * - de1;omega
   subst a;grind -ring
 by_cases de2:8*a+20*ρ-8*τ= -4
 · rw[de2];obtain ⟨z,hz⟩:2∣ρ-1:=by clear * - de2;omega
   have rr:ρ=2*z+1:=by omega
   clear hz;subst ρ;have ea:a=τ-5*z-3:=by clear * - de2;omega
   subst a;have f1:=first de2
   clear * - ha ht tt mh dv hy pol f1 de2 hh hn mn
   subst h<;>grind -ring
 by_cases de3:8*a+20*ρ-8*τ= 0
 · rw[de3];obtain ⟨z,hz⟩:2∣ρ:=by clear * - de3;omega
   subst ρ;have ea:a=τ-5*z:=by clear * - de3;omega
   subst a;subst h <;> by_cases tiny:τ≤6
   all_goals first | omega | (interval_cases τ <;> first | omega | grind -ring)
 have big:4≤8*a+20*ρ-8*τ:=by clear * - d de1 de2 de3;omega
 clear * - big ha ht mh hy pol hh hn mn tt
 have ml:=le_max_left (0:ℤ) (τ-h);have mr:=le_max_right (0:ℤ) (τ-h)
 by_cases eq:τ=0
 · subst τ;grind -ring
 have y1:y=1:=by clear * - eq ht hy;omega
 rw[y1] at tt;clear hy
 by_cases low:H= -1
 ·have ev:a%2=0:=by clear * - tt low;omega
  by_cases high:8≤8*a+20*ρ-8*τ
  · omega
  have eq4:8*a+20*ρ-8*τ=4:=by clear * - high big;omega
  by_cases tiny:τ≤2
  · have z:a=0∨τ=1:=by clear * - ha pol ht eq low tiny eq4 ev;omega
    omega
  omega
 omega
theorem c2h1_2 {l:ℕ} {a H ρ τ y t φ i m h:ℤ}
 (s:Site 2 l a H ρ τ y t φ i m) (hh:h=1) (dv:h∣τ) (jl:l=5):
 91*(a%2)+(if 1≤a then 17 else 0)≤33*(8*a+20*ρ-8*τ)+140*H-4*a-151*τ+207*max 0 (τ-h):=by
 have ha:=s.ha;have ht:=s.ht;have tt:=s.intt;have hn:=s.nn;have mn:=s.mn
 have mh:=s.mid (by decide);obtain ⟨d,pol,pos,mi,tr,no4⟩:=s.d rfl;have hy:=s.node (by decide)
 have noTwo:τ≠2 ∨ 8*a+20*ρ-8*τ≠12 ∨ a≠1 ∨ H≠0:=by
  by_contra! h
  exact s.nodeTwo66 h.1 h.2.1 h.2.2.1 h.2.2.2
 have sharp:=s.double63;have pay:=s.two rfl;subst h<;>grind -ring
theorem c2h1_3 {l:ℕ} {a H ρ τ y t φ i m h:ℤ}
 (s:Site 3 l a H ρ τ y t φ i m) (hh:h=1) (dv:h∣τ) (jl:l=5):
 91*(a%2)≤33*(8*a+20*ρ-8*τ)+140*H-4*a-151*τ+207*max 0 (τ-h)-364:=by
 have ha:=s.ha;have ht:=s.ht;have tt:=s.intt;have hn:=s.nn;have mn:=s.mn
 have mh:=s.mid (by decide);obtain ⟨d,sim,tr⟩:=s.tri rfl;have hy:=s.node (by decide)
 subst h<;>grind -ring
theorem c2h1_4 {l:ℕ} {a H ρ τ y t φ i m h:ℤ}
 (s:Site 4 l a H ρ τ y t φ i m) (hh:h=1) (dv:h∣τ) (jl:l=5):
 91*(a%2)≤33*(8*a+20*ρ-8*τ)+140*H-4*a-151*τ+207*max 0 (τ-h):=by
 have ha:=s.ha;have ht:=s.ht;have tt:=s.intt
 have mh:=s.mid (by decide);obtain ⟨⟨yl,yh⟩,yu,d,do0,pol,pos,mi,tr1,tr2⟩:=s.out rfl
 obtain ⟨e1,e2,e0,ec,es,el⟩:=s.extra rfl
 by_cases ht0:τ=0
 ·subst τ
  by_cases hd:8*a+20*ρ-8*0=0
  ·have he:=e0 hd rfl;clear * - he hd mh yl hh;omega
  have lo:4≤8*a+20*ρ-8*0:=by clear * - hd d;omega
  clear * - lo ha mh yl yh pol hh tt;grind -ring
 have ext:=s.exterior66
 have noTwo:τ≠2 ∨ 8*a+20*ρ-8*τ≠8 ∨ a≠3 ∨ H≠1:=by
  by_contra! h
  exact s.exteriorTwo66 h.1 h.2.1 h.2.2.1 h.2.2.2
 have y0:=yu (by omega)
 subst y
 by_cases eq0:8*a+20*ρ-8*τ=0
 · rw[eq0];obtain ⟨z,hz⟩:2∣ρ-0:=by clear * - eq0;omega
   have rr:ρ=2*z+0:=by omega
   clear hz;subst ρ;have ea:a=τ-5*z+ 0:=by clear * - eq0;omega
   have g:=pos (by clear * - ht ht0;omega) eq0
   clear * - ha ht tt mh g dv ea ht0 hh
   subst a;subst h<;>grind -ring (liaSteps:=2500)
 by_cases eq4:8*a+20*ρ-8*τ=4
 · rw[eq4];obtain ⟨z,hz⟩:2∣ρ-1:=by clear * - eq4;omega
   have rr:ρ=2*z+1:=by omega
   clear hz;subst ρ;have ea:a=τ-5*z+ -2:=by clear * - eq4;omega
   have g1:τ=1→H≠0:=fun e=>e1 e eq4
   have g2:τ=2→1≤H:=fun e=>mi e eq4
   clear * - ha ht tt mh g1 g2 pol dv ea ht0 hh tr1 ext eq4
   subst a;subst h <;> by_cases tiny:τ≤8
   all_goals first | omega | (interval_cases τ <;> first | omega | grind -ring)
 by_cases eq8:8*a+20*ρ-8*τ=8
 · rw[eq8];obtain ⟨z,hz⟩:2∣ρ-0:=by clear * - eq8;omega
   have rr:ρ=2*z+0:=by omega
   clear hz;subst ρ;have ea:a=τ-5*z+ 1:=by clear * - eq8;omega
   have g:τ=2→a=8→H≠0:=fun e=>e2 e eq8
   clear * - ha ht tt mh g pol dv ea ht0 hh ext noTwo eq8
   subst a;subst h <;> by_cases tiny:τ≤8
   all_goals first | omega | (interval_cases τ <;> first | omega | grind -ring)
 have big:12≤8*a+20*ρ-8*τ:=by clear * - eq0 eq4 eq8 d;omega
 clear * - big ha ht mh pol hh tt dv ext
 by_cases hb:H=0
 · have even:a%2=0:=by omega
   rw[even]
   have low:a≤8*a+20*ρ-8*τ:=by omega
   by_cases d12:8*a+20*ρ-8*τ=12
   · by_cases hi:τ=2
     · subst τ;omega
     subst h <;> omega
   have d16:16≤8*a+20*ρ-8*τ:=by omega
   omega
 have hi:1≤H:=by omega
 omega
theorem cert2h1 {h:ℤ} {l:ℕ} (level:h=1) (jl:l=5):
 Check65 ⟨330000,1400000,-40000,0,-1510000,2070000,0⟩ corrected65 h l:=by
 intro k a H ρ τ y t φ i m row dv
 have hi:=row.nn
 have hm:=row.mn
 have cap:=row.kind
 have dw:=dv
 have bonus65 : max 0 (τ-h) ≤ excess65 h τ := by
  unfold excess65;split_ifs <;> omega
 interval_cases k
 ·have c:=c2h1_0 row level dw jl;have scale:=mul_le_mul_of_nonneg_left c (by decide:(0:ℤ)≤10000);simp[corrected65,Rate.pen,Rate.node,Mix.eval];unfold excess65 at *;omega
 ·have c:=c2h1_1 row level dw jl;have scale:=mul_le_mul_of_nonneg_left c (by decide:(0:ℤ)≤10000);simp[corrected65,Rate.pen,Rate.node,Mix.eval];unfold excess65 at *;omega
 ·have c:=c2h1_2 row level dw jl;have scale:=mul_le_mul_of_nonneg_left c (by decide:(0:ℤ)≤10000);simp[corrected65,Rate.pen,Rate.node,Mix.eval];unfold excess65 at *;omega
 ·have c:=c2h1_3 row level dw jl;have scale:=mul_le_mul_of_nonneg_left c (by decide:(0:ℤ)≤10000);simp[corrected65,Rate.pen,Rate.node,Mix.eval];unfold excess65 at *;omega
 ·have c:=c2h1_4 row level dw jl;have scale:=mul_le_mul_of_nonneg_left c (by decide:(0:ℤ)≤10000);simp[corrected65,Rate.pen,Rate.node,Mix.eval];unfold excess65 at *;omega
theorem pay2h1 {W A R H Y₀ S U C B n0 n1 v den E i m h:ℤ} {l:ℕ}
 (b:Bounds W A R H Y₀ S U C B)
 (invoice:∀ (p:Mix) (r:Rate),Check65 p r h l→
    r.total (p.eval (8*A+20*R-8*(262144+U)) H A Y₀ (262144+U) C B) n0 n1 v den E i m)
 (level:h=1) (jl:l=5):
 Rate.paid corrected65 3998904 W n0 n1 v den E i m:=by
 have data:=invoice _ _ (cert2h1 level jl)
 obtain ⟨hm,hu,hy,he,hc,hn,hb,ha⟩:=b
 unfold Rate.paid;simp only[Rate.total,Mix.eval] at data
 rcases ha with ha|ha<;>linarith only[hm,hu,hy,he,hc,hn,hb,data,ha]
theorem c2h2_0 {l:ℕ} {a H ρ τ y t φ i m h:ℤ}
 (s:Site 0 l a H ρ τ y t φ i m) (hh:h=2) (dv:h∣τ) (jl:l=5):
 3618*(a%2)≤1273*(8*a+20*ρ-8*τ)+6366*H-550*a+181*y-5813*τ+7267*(if τ=2*h then τ else max 0 (τ-h))+26786:=by
 have ha:=s.ha;have ht:=s.ht;have tt:=s.intt;have hn:=s.nn;have mn:=s.mn
 have mh:=s.low (by decide);obtain ⟨d,pol⟩:=s.z rfl;have hy:=s.node (by decide)
 by_cases de0:8*a+20*ρ-8*τ= -12
 · rw[de0];obtain ⟨z,hz⟩:2∣ρ-1:=by clear * - de0;omega
   have rr:ρ=2*z+1:=by omega
   clear hz;subst ρ;have ea:a=τ-5*z-4:=by clear * - de0;omega
   subst a;grind -ring
 by_cases de1:8*a+20*ρ-8*τ= -8
 · rw[de1];obtain ⟨z,hz⟩:2∣ρ:=by clear * - de1;omega
   subst ρ;have ea:a=τ-5*z-1:=by clear * - de1;omega
   subst a;grind -ring
 have big:-4≤8*a+20*ρ-8*τ:=by clear * - d de0 de1;omega
 have hp (h:0<τ):=s.polar63 (by decide) h
 norm_num [B6407NativePlace.betaWronskianConstant,B6407NativePlace.betaContactConstant] at hp
 clear * - big ha ht mh hy pol hh hn mn tt dv hp
 subst h
 all_goals by_cases e:τ=0
 all_goals first | omega | (have := hp (by omega); first | omega | grind -ring)
theorem c2h2_1 {l:ℕ} {a H ρ τ y t φ i m h:ℤ}
 (s:Site 1 l a H ρ τ y t φ i m) (hh:h=2) (dv:h∣τ) (jl:l=5):
 3618*(a%2)≤1273*(8*a+20*ρ-8*τ)+6366*H-550*a+181*y-5813*τ+7267*(if τ=8 then τ else max 0 (τ-h))+13066:=by
 have ha:=s.ha;have ht:=s.ht;have tt:=s.intt;have hn:=s.nn;have mn:=s.mn
 have mh:=s.low (by decide);obtain ⟨d,pol,pos,first,tr⟩:=s.o rfl;have hy:=s.node (by decide)
 have pay:=s.one rfl
 by_cases de1:8*a+20*ρ-8*τ= -8
 · rw[de1];obtain ⟨z,hz⟩:2∣ρ:=by clear * - de1;omega
   subst ρ;have ea:a=τ-5*z-1:=by clear * - de1;omega
   subst a;grind -ring
 by_cases de2:8*a+20*ρ-8*τ= -4
 · rw[de2];obtain ⟨z,hz⟩:2∣ρ-1:=by clear * - de2;omega
   have rr:ρ=2*z+1:=by omega
   clear hz;subst ρ;have ea:a=τ-5*z-3:=by clear * - de2;omega
   subst a;have f1:=first de2
   clear * - ha ht tt mh dv hy pol f1 de2 hh hn mn
   subst h<;>grind -ring
 by_cases de3:8*a+20*ρ-8*τ= 0
 · rw[de3];obtain ⟨z,hz⟩:2∣ρ:=by clear * - de3;omega
   subst ρ;have ea:a=τ-5*z:=by clear * - de3;omega
   subst a;subst h <;> by_cases tiny:τ≤6
   all_goals first | omega | (interval_cases τ <;> first | omega | grind -ring)
 have big:4≤8*a+20*ρ-8*τ:=by clear * - d de1 de2 de3;omega
 clear * - big ha ht mh hy pol hh hn mn tt dv
 have ml:=le_max_left (0:ℤ) (τ-h);have mr:=le_max_right (0:ℤ) (τ-h)
 by_cases eq:τ=0
 · subst τ;grind -ring
 have y1:y=1:=by clear * - eq ht hy;omega
 rw[y1] at tt;clear hy
 by_cases low:H= -1
 ·have ev:a%2=0:=by clear * - tt low;omega
  by_cases high:8≤8*a+20*ρ-8*τ
  · omega
  have eq4:8*a+20*ρ-8*τ=4:=by clear * - high big;omega
  by_cases tiny:τ≤2
  · have z:a=0∨τ=1:=by clear * - ha pol ht eq low tiny eq4 ev;omega
    omega
  have cases:a=0∨a=2∨a=4:=by clear * - eq4 pol ha low ev eq;omega
  subst h
  rcases cases with rfl|rfl|rfl <;> omega
 omega
theorem c2h2_2 {l:ℕ} {a H ρ τ y t φ i m h:ℤ}
 (s:Site 2 l a H ρ τ y t φ i m) (hh:h=2) (dv:h∣τ) (jl:l=5):
 3618*(a%2)+(if 1≤a then 644 else 0)≤1273*(8*a+20*ρ-8*τ)+6366*H-550*a+181*y-5813*τ+7267*max 0 (τ-h):=by
 have ha:=s.ha;have ht:=s.ht;have tt:=s.intt;have hn:=s.nn;have mn:=s.mn
 have mh:=s.mid (by decide);obtain ⟨d,pol,pos,mi,tr,no4⟩:=s.d rfl;have hy:=s.node (by decide)
 have noTwo:τ≠2 ∨ 8*a+20*ρ-8*τ≠12 ∨ a≠1 ∨ H≠0:=by
  by_contra! h
  exact s.nodeTwo66 h.1 h.2.1 h.2.2.1 h.2.2.2
 have sharp:=s.double63;have pay:=s.two rfl;subst h<;>grind -ring
theorem c2h2_3 {l:ℕ} {a H ρ τ y t φ i m h:ℤ}
 (s:Site 3 l a H ρ τ y t φ i m) (hh:h=2) (dv:h∣τ) (jl:l=5):
 3618*(a%2)≤1273*(8*a+20*ρ-8*τ)+6366*H-550*a+181*y-5813*τ+7267*max 0 (τ-h)-14545:=by
 have ha:=s.ha;have ht:=s.ht;have tt:=s.intt;have hn:=s.nn;have mn:=s.mn
 have mh:=s.mid (by decide);obtain ⟨d,sim,tr⟩:=s.tri rfl;have hy:=s.node (by decide)
 subst h<;>grind -ring
theorem c2h2_4 {l:ℕ} {a H ρ τ y t φ i m h:ℤ}
 (s:Site 4 l a H ρ τ y t φ i m) (hh:h=2) (dv:h∣τ) (jl:l=5):
 3618*(a%2)≤1273*(8*a+20*ρ-8*τ)+6366*H-550*a+181*y-5813*τ+7267*max 0 (τ-h):=by
 have ha:=s.ha;have ht:=s.ht;have tt:=s.intt
 have mh:=s.mid (by decide);obtain ⟨⟨yl,yh⟩,yu,d,do0,pol,pos,mi,tr1,tr2⟩:=s.out rfl
 obtain ⟨e1,e2,e0,ec,es,el⟩:=s.extra rfl
 by_cases ht0:τ=0
 ·subst τ
  by_cases hd:8*a+20*ρ-8*0=0
  ·have he:=e0 hd rfl;clear * - he hd mh yl hh;omega
  have lo:4≤8*a+20*ρ-8*0:=by clear * - hd d;omega
  clear * - lo ha mh yl yh pol hh tt;grind -ring
 have ext:=s.exterior66
 have noTwo:τ≠2 ∨ 8*a+20*ρ-8*τ≠8 ∨ a≠3 ∨ H≠1:=by
  by_contra! h
  exact s.exteriorTwo66 h.1 h.2.1 h.2.2.1 h.2.2.2
 have y0:=yu (by omega)
 subst y
 by_cases eq0:8*a+20*ρ-8*τ=0
 · rw[eq0];obtain ⟨z,hz⟩:2∣ρ-0:=by clear * - eq0;omega
   have rr:ρ=2*z+0:=by omega
   clear hz;subst ρ;have ea:a=τ-5*z+ 0:=by clear * - eq0;omega
   have g:=pos (by clear * - ht ht0;omega) eq0
   clear * - ha ht tt mh g dv ea ht0 hh
   subst a;subst h<;>grind -ring (liaSteps:=2500)
 by_cases eq4:8*a+20*ρ-8*τ=4
 · rw[eq4];obtain ⟨z,hz⟩:2∣ρ-1:=by clear * - eq4;omega
   have rr:ρ=2*z+1:=by omega
   clear hz;subst ρ;have ea:a=τ-5*z+ -2:=by clear * - eq4;omega
   have g1:τ=1→H≠0:=fun e=>e1 e eq4
   have g2:τ=2→1≤H:=fun e=>mi e eq4
   clear * - ha ht tt mh g1 g2 pol dv ea ht0 hh tr1 ext eq4
   subst a;subst h <;> by_cases tiny:τ≤8
   all_goals first | omega | (interval_cases τ <;> first | omega | grind -ring)
 by_cases eq8:8*a+20*ρ-8*τ=8
 · rw[eq8];obtain ⟨z,hz⟩:2∣ρ-0:=by clear * - eq8;omega
   have rr:ρ=2*z+0:=by omega
   clear hz;subst ρ;have ea:a=τ-5*z+ 1:=by clear * - eq8;omega
   have g:τ=2→a=8→H≠0:=fun e=>e2 e eq8
   clear * - ha ht tt mh g pol dv ea ht0 hh ext noTwo eq8
   subst a;subst h <;> by_cases tiny:τ≤8
   all_goals first | omega | (interval_cases τ <;> first | omega | grind -ring)
 have big:12≤8*a+20*ρ-8*τ:=by clear * - eq0 eq4 eq8 d;omega
 clear * - big ha ht mh pol hh tt dv ext
 by_cases hb:H=0
 · have even:a%2=0:=by omega
   rw[even]
   have low:a≤8*a+20*ρ-8*τ:=by omega
   by_cases d12:8*a+20*ρ-8*τ=12
   · by_cases hi:τ=2
     · subst τ;omega
     subst h <;> omega
   have d16:16≤8*a+20*ρ-8*τ:=by omega
   omega
 have hi:1≤H:=by omega
 omega
theorem cert2h2 {h:ℤ} {l:ℕ} (level:h=2) (jl:l=5):
 Check65 ⟨318250,1591500,-137500,45250,-1453250,1816750,0⟩ corrected65 h l:=by
 intro k a H ρ τ y t φ i m row dv
 have hi:=row.nn
 have hm:=row.mn
 have cap:=row.kind
 have dw:=dv
 have bonus65 : max 0 (τ-h) ≤ excess65 h τ := by
  unfold excess65;split_ifs <;> omega
 interval_cases k
 ·have c:=c2h2_0 row level dw jl;have scale:=mul_le_mul_of_nonneg_left c (by decide:(0:ℤ)≤250);simp[corrected65,Rate.pen,Rate.node,Mix.eval];unfold excess65 at *;omega
 ·have c:=c2h2_1 row level dw jl;have scale:=mul_le_mul_of_nonneg_left c (by decide:(0:ℤ)≤250);simp[corrected65,Rate.pen,Rate.node,Mix.eval];unfold excess65 at *;omega
 ·have c:=c2h2_2 row level dw jl;have scale:=mul_le_mul_of_nonneg_left c (by decide:(0:ℤ)≤250);simp[corrected65,Rate.pen,Rate.node,Mix.eval];unfold excess65 at *;omega
 ·have c:=c2h2_3 row level dw jl;have scale:=mul_le_mul_of_nonneg_left c (by decide:(0:ℤ)≤250);simp[corrected65,Rate.pen,Rate.node,Mix.eval];unfold excess65 at *;omega
 ·have c:=c2h2_4 row level dw jl;have scale:=mul_le_mul_of_nonneg_left c (by decide:(0:ℤ)≤250);simp[corrected65,Rate.pen,Rate.node,Mix.eval];unfold excess65 at *;omega
theorem pay2h2 {W A R H Y₀ S U C B n0 n1 v den E i m h:ℤ} {l:ℕ}
 (b:Bounds W A R H Y₀ S U C B)
 (invoice:∀ (p:Mix) (r:Rate),Check65 p r h l→
    r.total (p.eval (8*A+20*R-8*(262144+U)) H A Y₀ (262144+U) C B) n0 n1 v den E i m)
 (level:h=2) (jl:l=5):
 Rate.paid corrected65 3998904 W n0 n1 v den E i m:=by
 have data:=invoice _ _ (cert2h2 level jl)
 obtain ⟨hm,hu,hy,he,hc,hn,hb,ha⟩:=b
 unfold Rate.paid;simp only[Rate.total,Mix.eval] at data
 rcases ha with ha|ha<;>linarith only[hm,hu,hy,he,hc,hn,hb,data,ha]
theorem pay2 {W A R H Y₀ S U C B n0 n1 v den E i m h:ℤ} {l:ℕ}
 (b:Bounds W A R H Y₀ S U C B)
 (invoice:∀ (p:Mix) (r:Rate),Check65 p r h l→
    r.total (p.eval (8*A+20*R-8*(262144+U)) H A Y₀ (262144+U) C B) n0 n1 v den E i m)
 (level:h=1∨h=2) (jl:l=5):
 Rate.paid corrected65 3998904 W n0 n1 v den E i m:=by
 rcases level with h₁|h₂
 · exact pay2h1 b invoice h₁ jl
 · exact pay2h2 b invoice h₂ jl
end ProximityPrize.SubmissionBinaryLower.BetaDirect6430.J60
