import ProximityPrize.SubmissionBinaryLower.BetaSite62
set_option Elab.async false
namespace ProximityPrize.SubmissionBinaryLower.BetaDirect6430.J60
open B6407NativePlace
set_option maxRecDepth 8000
set_option maxHeartbeats 6800000
theorem mixSixteen163L1K0 {l:ℕ} {a H ρ τ y t φ i m:ℤ}
 (s:Site 0 l a H ρ τ y t φ i m) (dv:16∣τ) (jl:l=1):
 864759*(a%2)≤499999*(8*a+20*ρ-8*τ)+26154*H-26146*a+491282*y+1*τ+1*max 0 (τ-16)+49636*φ+6927126+148240*i+814926*m:=by
 have ha:=s.ha;have ht:=s.ht;have tt:=s.intt;have hn:=s.nn;have mn:=s.mn
 have mh:=s.low (by decide);obtain ⟨d,pol⟩:=s.z rfl;have hy:=s.node (by decide)
 have f:=s.fl (by omega)
 have az:=f.az (by omega)
 have pl:=f.s jl
 clear s f
 grind -ring (liaSteps:=4800) (splits:=34)
theorem mixSixteen163L1K1 {l:ℕ} {a H ρ τ y t φ i m:ℤ}
 (s:Site 1 l a H ρ τ y t φ i m) (dv:16∣τ) (jl:l=1):
 864759*(a%2)≤499999*(8*a+20*ρ-8*τ)+26154*H-26146*a+491282*y+1*τ+1*max 0 (τ-16)+49636*φ+3404929+148240*i+814926*m:=by
 have ha:=s.ha;have ht:=s.ht;have tt:=s.intt;have hn:=s.nn;have mn:=s.mn
 have mh:=s.low (by decide);obtain ⟨d,pol,pos,first,tr⟩:=s.o rfl;have hy:=s.node (by decide)
 have pay:=s.one rfl;have fresh1:=s.fresh1 rfl
 have f:=s.fl (by omega)
 have az:=f.az (by omega)
 have pl:=f.s jl
 clear f
 by_cases hrd:8*a+20*ρ-8*τ= -8∧0<τ
 ·obtain ⟨hard,gt⟩:=hrd;rw[ite_eq_left gt] at hy
  have hi:8≤τ:=by clear * - dv gt;omega
  have b:=s.hard (by omega) hi (Or.inl ⟨rfl,hard⟩)
  have hbpar:=b.par (by omega)
  have hbstand:=b.stand (by omega)
  have hbfast:=b.fast jl
  have hbslow:=b.slow jl
  clear b s
  have bound:a+1≤H:=(pos hard).2
  subst y
  rw[hard]
  obtain ⟨v,hv⟩:2∣ρ:=by clear * - hard;omega
  subst ρ
  have ea:a=τ-5*v-1:=by clear * - hard;omega
  subst a
  clear d pol pos hard
  grind -ring (liaSteps:=4800) (splits:=34)
 clear s
 grind -ring (liaSteps:=4800) (splits:=34)
theorem mixSixteen163L1K2 {l:ℕ} {a H ρ τ y t φ i m:ℤ}
 (s:Site 2 l a H ρ τ y t φ i m) (dv:16∣τ) (jl:l=1):
 864759*(a%2)+(if 1≤a then 114671 else 0)≤499999*(8*a+20*ρ-8*τ)+26154*H-26146*a+491282*y+1*τ+1*max 0 (τ-16)+49636*φ+148240*i+814926*m:=by
 have ha:=s.ha;have ht:=s.ht;have tt:=s.intt;have hn:=s.nn;have mn:=s.mn
 have mh:=s.mid (by decide);obtain ⟨d,pol,pos,mi,tr,no4⟩:=s.d rfl;have hy:=s.node (by decide)
 have pay:=s.two rfl
 have f:=s.fl (by omega)
 have az:=f.az (by omega)
 have pl:=f.s jl
 have fresh:=s.fresh rfl
 clear f
 by_cases hrd:8*a+20*ρ-8*τ= 0∧0<τ
 ·obtain ⟨hard,gt⟩:=hrd;rw[ite_eq_left gt] at hy
  have hi:8≤τ:=by clear * - dv gt;omega
  have b:=s.hard (by omega) hi (Or.inr ⟨rfl,hard⟩)
  have hbpar:=b.par (by omega)
  have hbstand:=b.stand (by omega)
  have hbfast:=b.fast jl
  have hbslow:=b.slow jl
  clear b s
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
  clear * - ea minA oddA dv hi charged ht0 hn mn pl hbpar hbstand hbfast hbslow
  have large:16≤τ:=by clear * - hi dv;omega
  have jp:v%2=1:=by clear * - dv oddA ea;omega
  have good:7≤t-a+φ:=by
   have vp:1≤v:=by
    by_contra! neg
    have hm:=hbstand (by omega) (by omega) (by omega)
    omega
   by_cases below:t+(a+1+2*v-2*τ)<0
   ·have hh:=hbslow minA below
    clear * - ea vp hh;omega
   clear * - below oddA ea vp pl;omega
  have lift:t-a<7→8≤t-a+φ:=by
   intro near
   by_cases below:t+(a+1+2*v-2*τ)<0
   ·have hh:=hbslow minA below
    have cp:=hbpar below
    by_cases vs:v=1
    ·have cc:=hbfast (by omega) (by omega)
     clear * - ea large vs cc ht0;omega
    clear * - below vs jp ea hh ht0;omega
   have hm:=hbstand (by omega) (by omega) (by omega)
   omega
  clear * - good lift charged ht0 large minA mn
  omega
 clear s
 grind -ring (liaSteps:=4800) (splits:=34)
theorem mixSixteen163L1K3 {l:ℕ} {a H ρ τ y t φ i m:ℤ}
 (s:Site 3 l a H ρ τ y t φ i m) (dv:16∣τ) (jl:l=1):
 864759*(a%2)≤499999*(8*a+20*ρ-8*τ)+26154*H-26146*a+491282*y+1*τ+1*max 0 (τ-16)+49636*φ-3588514+148240*i+814926*m:=by
 have ha:=s.ha;have ht:=s.ht;have tt:=s.intt;have hn:=s.nn;have mn:=s.mn
 have mh:=s.mid (by decide);obtain ⟨d,sim,tr⟩:=s.tri rfl;have hy:=s.node (by decide)
 have f:=s.fl (by omega)
 have az:=f.az (by omega)
 have pl:=f.s jl
 clear s f
 grind -ring (liaSteps:=4800) (splits:=34)
theorem mixSixteen163L1K4 {l:ℕ} {a H ρ τ y t φ i m:ℤ}
 (s:Site 4 l a H ρ τ y t φ i m) (dv:16∣τ) (jl:l=1):
 864759*(a%2)≤499999*(8*a+20*ρ-8*τ)+26154*H-26146*a+491282*y+1*τ+1*max 0 (τ-16)+49636*φ+148240*i+814926*m:=by
 have ha:=s.ha;have ht:=s.ht;have tt:=s.intt;have hn:=s.nn;have mn:=s.mn
 have mh:=s.mid (by decide);obtain ⟨⟨yl,yh⟩,yu,d,do0,pol,pos,mi,tr1,tr2⟩:=s.out rfl
 have f:=s.fl (by omega)
 have az:=f.az (by omega)
 have pl:=f.s jl
 have boost:=s.boost rfl
 clear s f
 grind -ring (liaSteps:=4800) (splits:=34)
theorem certmixSixteen163 {h:ℤ} {l:ℕ} (level:h=16) (jl:l=1):
 Check ⟨499999,26154,-26146,491282,1,1,49636⟩ tall h l:=by
 intro k a H ρ τ y t φ i m row dv
 subst h
 have cap:=row.kind
 interval_cases k
 ·have v0:=mixSixteen163L1K0 row dv jl
  simp[Rate.pen,Rate.node,Mix.eval,tall];omega
 ·have v0:=mixSixteen163L1K1 row dv jl
  simp[Rate.pen,Rate.node,Mix.eval,tall];omega
 ·have v0:=mixSixteen163L1K2 row dv jl
  simp[Rate.pen,Rate.node,Mix.eval,tall];omega
 ·have v0:=mixSixteen163L1K3 row dv jl
  simp[Rate.pen,Rate.node,Mix.eval,tall];omega
 ·have v0:=mixSixteen163L1K4 row dv jl
  simp[Rate.pen,Rate.node,Mix.eval,tall];omega
theorem paymixSixteen163 {W A R H Y₀ S U C B n0 n1 v den E i m h:ℤ} {l:ℕ}
 (b:Bounds W A R H Y₀ S U C B)
 (invoice:∀ (p:Mix) (r:Rate),Check p r h l→
    r.total (p.eval (8*A+20*R-8*(262144+U)) H A Y₀ (262144+U) C B) n0 n1 v den E i m)
 (level:h=16) (jl:l=1):
 Rate.paid tall 3999554 W n0 n1 v den E i m:=by
 have data:=invoice _ _ (certmixSixteen163 level jl)
 obtain ⟨hm,hu,hy,he,hc,hn,hb,ha⟩:=b
 unfold Rate.paid;simp only[Rate.total,Mix.eval] at data
 rcases ha with ha|ha<;>linarith only[hm,hu,hy,he,hc,hn,hb,data,ha]
end ProximityPrize.SubmissionBinaryLower.BetaDirect6430.J60
