import ProximityPrize.SubmissionBinaryLower.BetaSite62
set_option Elab.async false
namespace ProximityPrize.SubmissionBinaryLower.BetaDirect6430.J60
open B6407NativePlace
set_option maxRecDepth 8000
set_option maxHeartbeats 6800000
theorem mixBig163L1K0 {l:ℕ} {a H ρ τ y t φ i m:ℤ}
 (s:Site 0 l a H ρ τ y t φ i m) (dv:32∣τ) (jl:l=1):
 864759*(a%2)≤499999*(8*a+20*ρ-8*τ)+24852*H-24844*a+491716*y+1*τ+49689*φ+6927126+148240*i+814926*m:=by
 have ha:=s.ha;have ht:=s.ht;have tt:=s.intt;have hn:=s.nn;have mn:=s.mn
 have mh:=s.low (by decide);obtain ⟨d,pol⟩:=s.z rfl;have hy:=s.node (by decide)
 have f:=s.fl (by omega)
 have az:=f.az (by omega)
 have pl:=f.s jl
 clear s f
 grind -ring (liaSteps:=4800) (splits:=34)
theorem mixBig163L1K1 {l:ℕ} {a H ρ τ y t φ i m:ℤ}
 (s:Site 1 l a H ρ τ y t φ i m) (dv:32∣τ) (jl:l=1):
 864759*(a%2)≤499999*(8*a+20*ρ-8*τ)+24852*H-24844*a+491716*y+1*τ+49689*φ+3404929+148240*i+814926*m:=by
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
  have minA:1≤a:=by clear * - az ha;omega
  have oddA:a%2=1:=by clear * - az;omega
  rw[oddA]
  have charged:2≤a→1 ≤ i := fun hA=>pay hA (by omega) (by omega)
  have ht0:a+1≤t:=by clear * - tt bound;omega
  have hv0:H=2*t-a-1:=by clear * - tt;omega
  subst H
  clear * - ea minA oddA dv hi charged ht0 hn mn pl hbpar hbstand hbfast hbslow
  have large:32≤τ:=by clear * - hi dv;omega
  have jp:2∣v:=by clear * - dv oddA ea;omega
  have wc:1≤t-a+φ:=by clear * - pl ht0 oddA;omega
  have capm:1≤m∨17≤t-a+φ:=by
   by_cases vs:2≤v
   ·right
    by_cases neg:t+(a+1+2*v-2*τ)<0
    ·have:=hbslow minA neg
     clear * - ea this vs;omega
    clear * - ea vs neg oddA pl;omega
   by_cases tiny:a≤1
   ·clear * - tiny vs ea large;omega
   by_cases pos:3≤t+(a+1+2*v-2*τ)
   ·have:=hbstand (by omega) (by omega) pos
    omega
   have hi0:3*a≥2*t+3:=by clear * - pos vs jp ea large;omega
   have neg:a+1+2*v-2*τ<0:=by clear * - pos tiny ht0;omega
   have:=hbfast neg hi0
   clear * - ht0 pos ea vs jp large this;omega
  have small:a=1→20≤t-a+φ:=by
   intro eq
   by_cases neg:t+(a+1+2*v-2*τ)<0
   ·have:=hbslow minA neg
    clear * - eq large ea this;omega
   clear * - eq large ea pl neg;omega
  clear * - small capm charged large wc ht0 minA hn mn
  omega
 clear s
 have weak : -1≤φ:=by clear * - pl;omega
 have hi : -4≤8*a+20*ρ-8*τ:=by clear * - hrd d pos;omega
 have g:a≤8*a+20*ρ-8*τ+H+12:=by clear * - pol mh hi;omega
 clear * - weak hi g mh hn mn ht hy
 omega
theorem mixBig163L1K2 {l:ℕ} {a H ρ τ y t φ i m:ℤ}
 (s:Site 2 l a H ρ τ y t φ i m) (dv:32∣τ) (jl:l=1):
 864759*(a%2)+(if 1≤a then 114671 else 0)≤499999*(8*a+20*ρ-8*τ)+24852*H-24844*a+491716*y+1*τ+49689*φ+148240*i+814926*m:=by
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
  subst a
  clear d pol pos hard
  grind -ring (liaSteps:=4800) (splits:=34)
 clear s
 grind -ring (liaSteps:=4800) (splits:=34)
theorem mixBig163L1K3 {l:ℕ} {a H ρ τ y t φ i m:ℤ}
 (s:Site 3 l a H ρ τ y t φ i m) (dv:32∣τ) (jl:l=1):
 864759*(a%2)≤499999*(8*a+20*ρ-8*τ)+24852*H-24844*a+491716*y+1*τ+49689*φ-3588514+148240*i+814926*m:=by
 have ha:=s.ha;have ht:=s.ht;have tt:=s.intt;have hn:=s.nn;have mn:=s.mn
 have mh:=s.mid (by decide);obtain ⟨d,sim,tr⟩:=s.tri rfl;have hy:=s.node (by decide)
 have f:=s.fl (by omega)
 have az:=f.az (by omega)
 have pl:=f.s jl
 clear s f
 grind -ring (liaSteps:=4800) (splits:=34)
theorem mixBig163L1K4 {l:ℕ} {a H ρ τ y t φ i m:ℤ}
 (s:Site 4 l a H ρ τ y t φ i m) (dv:32∣τ) (jl:l=1):
 864759*(a%2)≤499999*(8*a+20*ρ-8*τ)+24852*H-24844*a+491716*y+1*τ+49689*φ+148240*i+814926*m:=by
 have ha:=s.ha;have ht:=s.ht;have tt:=s.intt;have hn:=s.nn;have mn:=s.mn
 have mh:=s.mid (by decide);obtain ⟨⟨yl,yh⟩,yu,d,do0,pol,pos,mi,tr1,tr2⟩:=s.out rfl
 have f:=s.fl (by omega)
 have az:=f.az (by omega)
 have pl:=f.s jl
 have boost:=s.boost rfl
 clear s f
 grind -ring (liaSteps:=4800) (splits:=34)
theorem certmixBig163 {h:ℤ} {l:ℕ} (level:32∣h) (jl:l=1):
 Check ⟨499999,24852,-24844,491716,1,0,49689⟩ tall h l:=by
 intro k a H ρ τ y t φ i m row dv
 have dw:=level.trans dv
 have cap:=row.kind
 interval_cases k
 ·have v0:=mixBig163L1K0 row dw jl
  simp[Rate.pen,Rate.node,Mix.eval,tall];omega
 ·have v0:=mixBig163L1K1 row dw jl
  simp[Rate.pen,Rate.node,Mix.eval,tall];omega
 ·have v0:=mixBig163L1K2 row dw jl
  simp[Rate.pen,Rate.node,Mix.eval,tall];omega
 ·have v0:=mixBig163L1K3 row dw jl
  simp[Rate.pen,Rate.node,Mix.eval,tall];omega
 ·have v0:=mixBig163L1K4 row dw jl
  simp[Rate.pen,Rate.node,Mix.eval,tall];omega
theorem paymixBig163 {W A R H Y₀ S U C B n0 n1 v den E i m h:ℤ} {l:ℕ}
 (b:Bounds W A R H Y₀ S U C B)
 (invoice:∀ (p:Mix) (r:Rate),Check p r h l→
    r.total (p.eval (8*A+20*R-8*(262144+U)) H A Y₀ (262144+U) C B) n0 n1 v den E i m)
 (level:32∣h) (jl:l=1):
 Rate.paid tall 3999554 W n0 n1 v den E i m:=by
 have data:=invoice _ _ (certmixBig163 level jl)
 obtain ⟨hm,hu,hy,he,hc,hn,hb,ha⟩:=b
 unfold Rate.paid;simp only[Rate.total,Mix.eval] at data
 rcases ha with ha|ha<;>linarith only[hm,hu,hy,he,hc,hn,hb,data,ha]
end ProximityPrize.SubmissionBinaryLower.BetaDirect6430.J60
