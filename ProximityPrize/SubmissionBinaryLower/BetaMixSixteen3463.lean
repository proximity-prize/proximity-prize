import ProximityPrize.SubmissionBinaryLower.BetaSite62
set_option Elab.async false
namespace ProximityPrize.SubmissionBinaryLower.BetaDirect6430.J60
open B6407NativePlace
set_option maxRecDepth 8000
set_option maxHeartbeats 6800000
theorem mixSixteen3463L3K0 {l:ℕ} {a H ρ τ y t φ i m:ℤ}
 (s:Site 0 l a H ρ τ y t φ i m) (dv:16∣τ) (jl:l=3):
 864759*(a%2)≤499999*(8*a+20*ρ-8*τ)+26608*H-26600*a+485388*y+1*τ+45941*max 0 (τ-16)+6927126+148240*i+814926*m:=by
 have ha:=s.ha;have ht:=s.ht;have tt:=s.intt;have hn:=s.nn;have mn:=s.mn
 have mh:=s.low (by decide);obtain ⟨d,pol⟩:=s.z rfl;have hy:=s.node (by decide)
 have f:=s.fl (by omega)
 have az:=f.az (by omega)
 have sz:=f.sz (by omega)
 have rz:=f.rz (by omega)
 have pl:=f.u jl
 clear s f
 grind -ring (liaSteps:=4800) (splits:=34)
theorem mixSixteen3463L3K1 {l:ℕ} {a H ρ τ y t φ i m:ℤ}
 (s:Site 1 l a H ρ τ y t φ i m) (dv:16∣τ) (jl:l=3):
 864759*(a%2)≤499999*(8*a+20*ρ-8*τ)+26608*H-26600*a+485388*y+1*τ+45941*max 0 (τ-16)+3404929+148240*i+814926*m:=by
 have ha:=s.ha;have ht:=s.ht;have tt:=s.intt;have hn:=s.nn;have mn:=s.mn
 have mh:=s.low (by decide);obtain ⟨d,pol,pos,first,tr⟩:=s.o rfl;have hy:=s.node (by decide)
 have pay:=s.one rfl;have fresh1:=s.fresh1 rfl
 have f:=s.fl (by omega)
 have az:=f.az (by omega)
 have sz:=f.sz (by omega)
 have rz:=f.rz (by omega)
 have pl:=f.u jl
 have hit:=s.hit rfl
 clear f
 by_cases hrd:8*a+20*ρ-8*τ= -8∧0<τ
 ·obtain ⟨hard,gt⟩:=hrd;rw[ite_eq_left gt] at hy
  have hi:8≤τ:=by clear * - dv gt;omega
  have b:=s.hard (by omega) hi (Or.inl ⟨rfl,hard⟩)
  have hbpar:=b.par (by omega)
  have hbstand:=b.stand (by omega)
  have hbtip:=b.tip (by omega)
  have hbodd:=b.odd (by omega)
  have hbplus:=b.plus (by omega)
  have hbthird:=b.third jl
  clear b s
  unfold Jet60.root2 Jet60.root1 at *
  have bound:a+1≤H:=(pos hard).2
  subst y
  rw[hard]
  obtain ⟨v,hv⟩:2∣ρ:=by clear * - hard;omega
  subst ρ
  have ea:a=τ-5*v-1:=by clear * - hard;omega
  have minA:1≤a:=by clear * - az ha;omega
  have oddA:a%2=1:=by clear * - az;omega
  rw[oddA]
  have bigτ:16≤τ:=by clear * - dv gt;omega
  rw[max_eq_right (show 0≤τ-16 by omega)]
  have charged:2≤a→1 ≤ i := fun hA=>pay hA (by omega) (by omega)
  have ht0:a+1≤t:=by clear * - tt bound;omega
  have hv0:H=2*t-a-1:=by clear * - tt;omega
  subst H
  clear * - ea minA oddA dv hi charged ht0 hn mn pl hbpar hbstand hbtip hbodd hbplus hbthird sz rz
  have weak : -1≤φ:=by clear * - pl;omega
  have big:16≤τ:=by clear * - dv hi;omega
  by_cases neg:v<0
  ·have hiA:τ+9≤a:=by clear * - ea neg oddA dv;omega
   have mm:=hbstand (by omega) (by omega) (by omega)
   clear * - mm hiA charged ht0 weak big
   omega
  by_cases far:48≤τ
  ·clear * - far minA ht0 hn mn charged weak;omega
  rcases (show τ=16∨τ=32 by clear * - big dv far;omega) with eqτ|eqτ
  ·subst τ
   rcases (show v=0∨v=2 by clear * - ea neg minA oddA;omega) with eqv|eqv
   ·subst v;subst a;omega
   ·subst v;subst a;omega
  ·subst τ
   rcases (show v=0∨v=2∨v=4∨v=6 by clear * - ea neg minA oddA;omega) with eqv|eqv|eqv|eqv
   ·subst v;subst a;omega
   ·subst v;subst a;omega
   ·subst v;subst a;omega
   ·subst v;subst a;omega
 clear s
 grind -ring (liaSteps:=4800) (splits:=34)
theorem mixSixteen3463L3K2 {l:ℕ} {a H ρ τ y t φ i m:ℤ}
 (s:Site 2 l a H ρ τ y t φ i m) (dv:16∣τ) (jl:l=3):
 864759*(a%2)+(if 1≤a then 114671 else 0)≤499999*(8*a+20*ρ-8*τ)+26608*H-26600*a+485388*y+1*τ+45941*max 0 (τ-16)+148240*i+814926*m:=by
 have ha:=s.ha;have ht:=s.ht;have tt:=s.intt;have hn:=s.nn;have mn:=s.mn
 have mh:=s.mid (by decide);obtain ⟨d,pol,pos,mi,tr,no4⟩:=s.d rfl;have hy:=s.node (by decide)
 have pay:=s.two rfl
 have f:=s.fl (by omega)
 have az:=f.az (by omega)
 have sz:=f.sz (by omega)
 have rz:=f.rz (by omega)
 have pl:=f.u jl
 clear f
 by_cases hrd:8*a+20*ρ-8*τ= 0∧0<τ
 ·obtain ⟨hard,gt⟩:=hrd;rw[ite_eq_left gt] at hy
  have hi:8≤τ:=by clear * - dv gt;omega
  have b:=s.hard (by omega) hi (Or.inr ⟨rfl,hard⟩)
  have hbpar:=b.par (by omega)
  have hbstand:=b.stand (by omega)
  have hbtip:=b.tip (by omega)
  have hbodd:=b.odd (by omega)
  have hbplus:=b.plus (by omega)
  have hbthird:=b.third jl
  clear b s
  unfold Jet60.root2 Jet60.root1 at *
  have bound:a+1≤H:=(pos hard).1 gt
  subst y
  rw[hard]
  obtain ⟨v,hv⟩:2∣ρ:=by clear * - hard;omega
  subst ρ
  have ea:a=τ-5*v:=by clear * - hard;omega
  have minA:1≤a:=by clear * - az ha;omega
  have oddA:a%2=1:=by clear * - az;omega
  rw[oddA]
  have bigτ:16≤τ:=by clear * - dv gt;omega
  rw[max_eq_right (show 0≤τ-16 by omega)]
  have charged:1 ≤ i := pay minA (by omega) (by omega)
  rw[ite_eq_left minA]
  have ht0:a+1≤t:=by clear * - tt bound;omega
  have hv0:H=2*t-a-1:=by clear * - tt;omega
  subst H
  clear * - ea minA oddA dv hi charged ht0 hn mn pl hbpar hbstand hbtip hbodd hbplus hbthird sz rz
  have weak : -1≤φ:=by clear * - pl;omega
  have big:16≤τ:=by clear * - dv hi;omega
  by_cases neg:v<0
  ·have mm:=hbstand (by omega) (by omega) (by omega)
   omega
  by_cases far:32≤τ
  ·clear * - far minA ht0 hn mn charged weak;omega
  rcases (show τ=16 by clear * - big dv far;omega) with eqτ
  ·subst τ
   rcases (show v=1∨v=3 by clear * - ea neg minA oddA;omega) with eqv|eqv
   ·subst v;subst a;omega
   ·subst v;subst a;omega
 clear s
 grind -ring (liaSteps:=4800) (splits:=34)
theorem mixSixteen3463L3K3 {l:ℕ} {a H ρ τ y t φ i m:ℤ}
 (s:Site 3 l a H ρ τ y t φ i m) (dv:16∣τ) (jl:l=3):
 864759*(a%2)≤499999*(8*a+20*ρ-8*τ)+26608*H-26600*a+485388*y+1*τ+45941*max 0 (τ-16)-3588514+148240*i+814926*m:=by
 have ha:=s.ha;have ht:=s.ht;have tt:=s.intt;have hn:=s.nn;have mn:=s.mn
 have mh:=s.mid (by decide);obtain ⟨d,sim,tr⟩:=s.tri rfl;have hy:=s.node (by decide)
 have f:=s.fl (by omega)
 have az:=f.az (by omega)
 have sz:=f.sz (by omega)
 have rz:=f.rz (by omega)
 have pl:=f.u jl
 clear s f
 grind -ring (liaSteps:=4800) (splits:=34)
theorem mixSixteen3463L3K4 {l:ℕ} {a H ρ τ y t φ i m:ℤ}
 (s:Site 4 l a H ρ τ y t φ i m) (dv:16∣τ) (jl:l=3):
 864759*(a%2)≤499999*(8*a+20*ρ-8*τ)+26608*H-26600*a+485388*y+1*τ+45941*max 0 (τ-16)+148240*i+814926*m:=by
 have ha:=s.ha;have ht:=s.ht;have tt:=s.intt;have hn:=s.nn;have mn:=s.mn
 have mh:=s.mid (by decide);obtain ⟨⟨yl,yh⟩,yu,d,do0,pol,pos,mi,tr1,tr2⟩:=s.out rfl
 have f:=s.fl (by omega)
 have az:=f.az (by omega)
 have sz:=f.sz (by omega)
 have rz:=f.rz (by omega)
 have pl:=f.u jl
 clear s f
 have weak : -1≤φ:=by clear * - pl;omega
 by_cases small:8*a+20*ρ-8*τ=0
 ·have ge:a≤H+3*y:=by clear * - pol mh yl small;omega
  have odd:a%2=0:=by
   by_cases hpos:0<τ
   ·have y0:=yu hpos
    clear * - y0 az small
    omega
   clear * - hpos do0 small ht
   omega
  rw[small,odd]
  have plus:τ-16≤max 0 (τ-16):=le_max_right _ _
  by_cases yes:0<y
  ·clear * - yes ge yl yh yu ht ha mh hn mn weak
   omega
  have y0:y=0:=by omega
  subst y
  obtain ⟨v,hv⟩:2∣ρ:=by clear * - small;omega
  subst ρ
  have ea:a=τ-5*v:=by clear * - small;omega
  have hH:H=2*t-a:=by clear * - tt;omega
  subst H
  clear * - ea ge ha odd ht hn mn dv pl weak sz rz
  clear * - ge ht hn mn ha
  omega
 have big:4≤8*a+20*ρ-8*τ:=by clear * - small d;omega
 have ge:a≤8*a+20*ρ-8*τ+H+3:=by clear * - pol mh yh big;omega
 clear * - big ge ht mh yl ha hn mn weak
 omega
theorem mixSixteen3463L4K0 {l:ℕ} {a H ρ τ y t φ i m:ℤ}
 (s:Site 0 l a H ρ τ y t φ i m) (dv:16∣τ) (jl:l=4):
 864759*(a%2)≤499999*(8*a+20*ρ-8*τ)+26608*H-26600*a+485388*y+1*τ+45941*max 0 (τ-16)+6927126+148240*i+814926*m:=by
 have ha:=s.ha;have ht:=s.ht;have tt:=s.intt;have hn:=s.nn;have mn:=s.mn
 have mh:=s.low (by decide);obtain ⟨d,pol⟩:=s.z rfl;have hy:=s.node (by decide)
 have f:=s.fl (by omega)
 have az:=f.az (by omega)
 have sz:=f.sz (by omega)
 have rz:=f.rz (by omega)
 have uz:=f.uz (by omega)
 have pl:=f.end0 jl
 clear s f
 grind -ring (liaSteps:=4800) (splits:=34)
theorem mixSixteen3463L4K1 {l:ℕ} {a H ρ τ y t φ i m:ℤ}
 (s:Site 1 l a H ρ τ y t φ i m) (dv:16∣τ) (jl:l=4):
 864759*(a%2)≤499999*(8*a+20*ρ-8*τ)+26608*H-26600*a+485388*y+1*τ+45941*max 0 (τ-16)+3404929+148240*i+814926*m:=by
 have ha:=s.ha;have ht:=s.ht;have tt:=s.intt;have hn:=s.nn;have mn:=s.mn
 have mh:=s.low (by decide);obtain ⟨d,pol,pos,first,tr⟩:=s.o rfl;have hy:=s.node (by decide)
 have pay:=s.one rfl;have fresh1:=s.fresh1 rfl
 have f:=s.fl (by omega)
 have az:=f.az (by omega)
 have sz:=f.sz (by omega)
 have rz:=f.rz (by omega)
 have uz:=f.uz (by omega)
 have pl:=f.end0 jl
 have hit:=s.hit rfl
 clear f
 by_cases hrd:8*a+20*ρ-8*τ= -8∧0<τ
 ·obtain ⟨hard,gt⟩:=hrd;rw[ite_eq_left gt] at hy
  have hi:8≤τ:=by clear * - dv gt;omega
  have b:=s.hard (by omega) hi (Or.inl ⟨rfl,hard⟩)
  have hbpar:=b.par (by omega)
  have hbstand:=b.stand (by omega)
  have hbtip:=b.tip (by omega)
  have hbodd:=b.odd (by omega)
  have hbplus:=b.plus (by omega)
  have hbmore:=b.more (by omega)
  clear b s
  unfold Jet60.root2 Jet60.root1 at *
  have bound:a+1≤H:=(pos hard).2
  subst y
  rw[hard]
  obtain ⟨v,hv⟩:2∣ρ:=by clear * - hard;omega
  subst ρ
  have ea:a=τ-5*v-1:=by clear * - hard;omega
  have minA:1≤a:=by clear * - az ha;omega
  have oddA:a%2=1:=by clear * - az;omega
  rw[oddA]
  have bigτ:16≤τ:=by clear * - dv gt;omega
  rw[max_eq_right (show 0≤τ-16 by omega)]
  have charged:2≤a→1 ≤ i := fun hA=>pay hA (by omega) (by omega)
  have ht0:a+1≤t:=by clear * - tt bound;omega
  have hv0:H=2*t-a-1:=by clear * - tt;omega
  subst H
  clear * - ea minA oddA dv hi charged ht0 hn mn pl hbpar hbstand hbtip hbodd hbplus hbmore sz rz uz
  have weak : -1≤φ:=by clear * - pl;omega
  have big:16≤τ:=by clear * - dv hi;omega
  by_cases neg:v<0
  ·have hiA:τ+9≤a:=by clear * - ea neg oddA dv;omega
   have mm:=hbstand (by omega) (by omega) (by omega)
   clear * - mm hiA charged ht0 weak big
   omega
  by_cases far:48≤τ
  ·clear * - far minA ht0 hn mn charged weak;omega
  rcases (show τ=16∨τ=32 by clear * - big dv far;omega) with eqτ|eqτ
  ·subst τ
   rcases (show v=0∨v=2 by clear * - ea neg minA oddA;omega) with eqv|eqv
   ·subst v;subst a;omega
   ·subst v;subst a;omega
  ·subst τ
   rcases (show v=0∨v=2∨v=4∨v=6 by clear * - ea neg minA oddA;omega) with eqv|eqv|eqv|eqv
   ·subst v;subst a;omega
   ·subst v;subst a;omega
   ·subst v;subst a;omega
   ·subst v;subst a;omega
 clear s
 grind -ring (liaSteps:=4800) (splits:=34)
theorem mixSixteen3463L4K2 {l:ℕ} {a H ρ τ y t φ i m:ℤ}
 (s:Site 2 l a H ρ τ y t φ i m) (dv:16∣τ) (jl:l=4):
 864759*(a%2)+(if 1≤a then 114671 else 0)≤499999*(8*a+20*ρ-8*τ)+26608*H-26600*a+485388*y+1*τ+45941*max 0 (τ-16)+148240*i+814926*m:=by
 have ha:=s.ha;have ht:=s.ht;have tt:=s.intt;have hn:=s.nn;have mn:=s.mn
 have mh:=s.mid (by decide);obtain ⟨d,pol,pos,mi,tr,no4⟩:=s.d rfl;have hy:=s.node (by decide)
 have pay:=s.two rfl
 have f:=s.fl (by omega)
 have az:=f.az (by omega)
 have sz:=f.sz (by omega)
 have rz:=f.rz (by omega)
 have uz:=f.uz (by omega)
 have pl:=f.end0 jl
 clear f
 by_cases hrd:8*a+20*ρ-8*τ= 0∧0<τ
 ·obtain ⟨hard,gt⟩:=hrd;rw[ite_eq_left gt] at hy
  have hi:8≤τ:=by clear * - dv gt;omega
  have b:=s.hard (by omega) hi (Or.inr ⟨rfl,hard⟩)
  have hbpar:=b.par (by omega)
  have hbstand:=b.stand (by omega)
  have hbtip:=b.tip (by omega)
  have hbodd:=b.odd (by omega)
  have hbplus:=b.plus (by omega)
  have hbmore:=b.more (by omega)
  clear b s
  unfold Jet60.root2 Jet60.root1 at *
  have bound:a+1≤H:=(pos hard).1 gt
  subst y
  rw[hard]
  obtain ⟨v,hv⟩:2∣ρ:=by clear * - hard;omega
  subst ρ
  have ea:a=τ-5*v:=by clear * - hard;omega
  have minA:1≤a:=by clear * - az ha;omega
  have oddA:a%2=1:=by clear * - az;omega
  rw[oddA]
  have bigτ:16≤τ:=by clear * - dv gt;omega
  rw[max_eq_right (show 0≤τ-16 by omega)]
  have charged:1 ≤ i := pay minA (by omega) (by omega)
  rw[ite_eq_left minA]
  have ht0:a+1≤t:=by clear * - tt bound;omega
  have hv0:H=2*t-a-1:=by clear * - tt;omega
  subst H
  clear * - ea minA oddA dv hi charged ht0 hn mn pl hbpar hbstand hbtip hbodd hbplus hbmore sz rz uz
  have weak : -1≤φ:=by clear * - pl;omega
  have big:16≤τ:=by clear * - dv hi;omega
  by_cases neg:v<0
  ·have mm:=hbstand (by omega) (by omega) (by omega)
   omega
  by_cases far:32≤τ
  ·clear * - far minA ht0 hn mn charged weak;omega
  rcases (show τ=16 by clear * - big dv far;omega) with eqτ
  ·subst τ
   rcases (show v=1∨v=3 by clear * - ea neg minA oddA;omega) with eqv|eqv
   ·subst v;subst a;omega
   ·subst v;subst a;omega
 clear s
 grind -ring (liaSteps:=4800) (splits:=34)
theorem mixSixteen3463L4K3 {l:ℕ} {a H ρ τ y t φ i m:ℤ}
 (s:Site 3 l a H ρ τ y t φ i m) (dv:16∣τ) (jl:l=4):
 864759*(a%2)≤499999*(8*a+20*ρ-8*τ)+26608*H-26600*a+485388*y+1*τ+45941*max 0 (τ-16)-3588514+148240*i+814926*m:=by
 have ha:=s.ha;have ht:=s.ht;have tt:=s.intt;have hn:=s.nn;have mn:=s.mn
 have mh:=s.mid (by decide);obtain ⟨d,sim,tr⟩:=s.tri rfl;have hy:=s.node (by decide)
 have f:=s.fl (by omega)
 have az:=f.az (by omega)
 have sz:=f.sz (by omega)
 have rz:=f.rz (by omega)
 have uz:=f.uz (by omega)
 have pl:=f.end0 jl
 clear s f
 grind -ring (liaSteps:=4800) (splits:=34)
theorem mixSixteen3463L4K4 {l:ℕ} {a H ρ τ y t φ i m:ℤ}
 (s:Site 4 l a H ρ τ y t φ i m) (dv:16∣τ) (jl:l=4):
 864759*(a%2)≤499999*(8*a+20*ρ-8*τ)+26608*H-26600*a+485388*y+1*τ+45941*max 0 (τ-16)+148240*i+814926*m:=by
 have ha:=s.ha;have ht:=s.ht;have tt:=s.intt;have hn:=s.nn;have mn:=s.mn
 have mh:=s.mid (by decide);obtain ⟨⟨yl,yh⟩,yu,d,do0,pol,pos,mi,tr1,tr2⟩:=s.out rfl
 have f:=s.fl (by omega)
 have az:=f.az (by omega)
 have sz:=f.sz (by omega)
 have rz:=f.rz (by omega)
 have uz:=f.uz (by omega)
 have pl:=f.end0 jl
 clear s f
 have weak : -1≤φ:=by clear * - pl;omega
 by_cases small:8*a+20*ρ-8*τ=0
 ·have ge:a≤H+3*y:=by clear * - pol mh yl small;omega
  have odd:a%2=0:=by
   by_cases hpos:0<τ
   ·have y0:=yu hpos
    clear * - y0 az small
    omega
   clear * - hpos do0 small ht
   omega
  rw[small,odd]
  have plus:τ-16≤max 0 (τ-16):=le_max_right _ _
  by_cases yes:0<y
  ·clear * - yes ge yl yh yu ht ha mh hn mn weak
   omega
  have y0:y=0:=by omega
  subst y
  obtain ⟨v,hv⟩:2∣ρ:=by clear * - small;omega
  subst ρ
  have ea:a=τ-5*v:=by clear * - small;omega
  have hH:H=2*t-a:=by clear * - tt;omega
  subst H
  clear * - ea ge ha odd ht hn mn dv pl weak sz rz uz
  clear * - ge ht hn mn ha
  omega
 have big:4≤8*a+20*ρ-8*τ:=by clear * - small d;omega
 have ge:a≤8*a+20*ρ-8*τ+H+3:=by clear * - pol mh yh big;omega
 clear * - big ge ht mh yl ha hn mn weak
 omega
theorem certmixSixteen3463 {h:ℤ} {l:ℕ} (level:h=16) (jl:3≤l∧l≤4):
 Check ⟨499999,26608,-26600,485388,1,45941,0⟩ tall h l:=by
 intro k a H ρ τ y t φ i m row dv
 subst h
 have cap:=row.kind
 rcases (show l=3∨l=4 by omega) with jl|jl
 ·interval_cases k
  ·have v0:=mixSixteen3463L3K0 row dv jl
   simp[Rate.pen,Rate.node,Mix.eval,tall];omega
  ·have v0:=mixSixteen3463L3K1 row dv jl
   simp[Rate.pen,Rate.node,Mix.eval,tall];omega
  ·have v0:=mixSixteen3463L3K2 row dv jl
   simp[Rate.pen,Rate.node,Mix.eval,tall];omega
  ·have v0:=mixSixteen3463L3K3 row dv jl
   simp[Rate.pen,Rate.node,Mix.eval,tall];omega
  ·have v0:=mixSixteen3463L3K4 row dv jl
   simp[Rate.pen,Rate.node,Mix.eval,tall];omega
 ·interval_cases k
  ·have v0:=mixSixteen3463L4K0 row dv jl
   simp[Rate.pen,Rate.node,Mix.eval,tall];omega
  ·have v0:=mixSixteen3463L4K1 row dv jl
   simp[Rate.pen,Rate.node,Mix.eval,tall];omega
  ·have v0:=mixSixteen3463L4K2 row dv jl
   simp[Rate.pen,Rate.node,Mix.eval,tall];omega
  ·have v0:=mixSixteen3463L4K3 row dv jl
   simp[Rate.pen,Rate.node,Mix.eval,tall];omega
  ·have v0:=mixSixteen3463L4K4 row dv jl
   simp[Rate.pen,Rate.node,Mix.eval,tall];omega
theorem paymixSixteen3463 {W A R H Y₀ S U C B n0 n1 v den E i m h:ℤ} {l:ℕ}
 (b:Bounds W A R H Y₀ S U C B)
 (invoice:∀ (p:Mix) (r:Rate),Check p r h l→
    r.total (p.eval (8*A+20*R-8*(262144+U)) H A Y₀ (262144+U) C B) n0 n1 v den E i m)
 (level:h=16) (jl:3≤l∧l≤4):
 Rate.paid tall 3999554 W n0 n1 v den E i m:=by
 have data:=invoice _ _ (certmixSixteen3463 level jl)
 obtain ⟨hm,hu,hy,he,hc,hn,hb,ha⟩:=b
 unfold Rate.paid;simp only[Rate.total,Mix.eval] at data
 rcases ha with ha|ha<;>linarith only[hm,hu,hy,he,hc,hn,hb,data,ha]
end ProximityPrize.SubmissionBinaryLower.BetaDirect6430.J60
