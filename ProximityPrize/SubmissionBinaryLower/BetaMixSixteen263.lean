import ProximityPrize.SubmissionBinaryLower.BetaSite62
set_option Elab.async false
namespace ProximityPrize.SubmissionBinaryLower.BetaDirect6430.J60
open B6407NativePlace
set_option maxRecDepth 8000
set_option maxHeartbeats 6800000
theorem mixSixteen263L2K0 {l:ℕ} {a H ρ τ y t φ i m:ℤ}
 (s:Site 0 l a H ρ τ y t φ i m) (dv:16∣τ) (jl:l=2):
 864759*(a%2)≤490507*(8*a+20*ρ-8*τ)+75944*H+476267*y-75937*τ+94923*max 0 (τ-16)+303752*φ+6927126+148240*i+814926*m:=by
 have ha:=s.ha;have ht:=s.ht;have tt:=s.intt;have hn:=s.nn;have mn:=s.mn
 have mh:=s.low (by decide);obtain ⟨d,pol⟩:=s.z rfl;have hy:=s.node (by decide)
 have f:=s.fl (by omega)
 have az:=f.az (by omega)
 have sz:=f.sz (by omega)
 have pl:=f.r jl
 clear s f
 have weak : -1≤φ:=by clear * - pl;omega
 by_cases lo:8*a+20*ρ-8*τ= -12
 ·rw[lo]
  by_cases zero:τ=0
  ·subst τ
   have aa:a=1:=by clear * - ha pol lo;omega
   have rr:ρ= -1:=by clear * - aa lo;omega
   omega
  have gt:0<τ:=by clear * - ht zero;omega
  have big:16≤τ:=by clear * - dv gt;omega
  rw[ite_eq_left gt] at hy
  subst y
  rw[max_eq_right (show 0≤τ-16 by omega)]
  have paypar:a%2=0:=by clear * - az lo;omega
  rw[paypar]
  have cap:a≤H+ 1:=by clear * - pol mh gt lo;omega
  by_contra bad
  have high:τ≤16:=by clear * - dv bad weak cap big mh hn mn;omega
  rcases (show τ= 16 by clear * - big dv high;omega) with eqτ
  ·subst τ
   have hh:H≤0:=by clear * - bad weak cap big mh hn mn;omega
   have aa:a≤1:=by clear * - lo pol hh;omega
   clear * - ha aa lo;omega
 have high: -8≤8*a+20*ρ-8*τ:=by clear * - d lo;omega
 have gg:a≤8*a+20*ρ-8*τ+H+14:=by clear * - pol mh high;omega
 clear * - high gg ht mh weak hn mn dv hy
 omega
theorem mixSixteen263L2K1 {l:ℕ} {a H ρ τ y t φ i m:ℤ}
 (s:Site 1 l a H ρ τ y t φ i m) (dv:16∣τ) (jl:l=2):
 864759*(a%2)≤490507*(8*a+20*ρ-8*τ)+75944*H+476267*y-75937*τ+94923*max 0 (τ-16)+303752*φ+3404929+148240*i+814926*m:=by
 have ha:=s.ha;have ht:=s.ht;have tt:=s.intt;have hn:=s.nn;have mn:=s.mn
 have mh:=s.low (by decide);obtain ⟨d,pol,pos,first,tr⟩:=s.o rfl;have hy:=s.node (by decide)
 have pay:=s.one rfl;have fresh1:=s.fresh1 rfl
 have f:=s.fl (by omega)
 have az:=f.az (by omega)
 have sz:=f.sz (by omega)
 have pl:=f.r jl
 clear f
 by_cases hrd:8*a+20*ρ-8*τ= -8∧0<τ
 ·obtain ⟨hard,gt⟩:=hrd;rw[ite_eq_left gt] at hy
  have hi:8≤τ:=by clear * - dv gt;omega
  have b:=s.hard (by omega) hi (Or.inl ⟨rfl,hard⟩)
  have hbpar:=b.par (by omega)
  have hbstand:=b.stand (by omega)
  have hbtip:=b.tip (by omega)
  have hbsecond:=b.second jl
  clear b s
  unfold Jet60.root1 at *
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
  clear * - ea minA oddA dv hi charged ht0 hn mn pl hbpar hbstand hbtip hbsecond sz
  have weak : -1≤φ:=by clear * - pl;omega
  by_contra bad
  have high:τ≤128:=by clear * - dv bad weak minA ht0 hn mn;omega
  rcases (show τ= 16∨τ= 32∨τ= 48∨τ= 64∨τ= 80∨τ= 96∨τ= 112∨τ= 128 by clear * - hi dv high;omega) with eqτ|eqτ|eqτ|eqτ|eqτ|eqτ|eqτ|eqτ
  ·subst τ
   have cap:a≤30:=by clear * - bad weak minA ht0 hn mn;omega
   rcases (show v= 2∨v= 0∨v= -2 by clear * - ea cap minA oddA;omega) with eqv|eqv|eqv
   ·subst v;subst a;omega
   ·subst v;subst a;omega
   ·subst v;subst a;omega
  ·subst τ
   have cap:a≤26:=by clear * - bad weak minA ht0 hn mn;omega
   rcases (show v= 6∨v= 4∨v= 2 by clear * - ea cap minA oddA;omega) with eqv|eqv|eqv
   ·subst v;subst a;omega
   ·subst v;subst a;omega
   ·subst v;subst a;omega
  ·subst τ
   have cap:a≤22:=by clear * - bad weak minA ht0 hn mn;omega
   rcases (show v= 8∨v= 6 by clear * - ea cap minA oddA;omega) with eqv|eqv
   ·subst v;subst a;omega
   ·subst v;subst a;omega
  ·subst τ
   have cap:a≤18:=by clear * - bad weak minA ht0 hn mn;omega
   rcases (show v= 12∨v= 10 by clear * - ea cap minA oddA;omega) with eqv|eqv
   ·subst v;subst a;omega
   ·subst v;subst a;omega
  ·subst τ
   have cap:a≤14:=by clear * - bad weak minA ht0 hn mn;omega
   rcases (show v= 14 by clear * - ea cap minA oddA;omega) with eqv
   ·subst v;subst a;omega
  ·subst τ
   have cap:a≤10:=by clear * - bad weak minA ht0 hn mn;omega
   rcases (show v= 18 by clear * - ea cap minA oddA;omega) with eqv
   ·subst v;subst a;omega
  ·subst τ
   have cap:a≤6:=by clear * - bad weak minA ht0 hn mn;omega
   rcases (show v= 22 by clear * - ea cap minA oddA;omega) with eqv
   ·subst v;subst a;omega
  ·subst τ
   have cap:a≤2:=by clear * - bad weak minA ht0 hn mn;omega
   clear * - ea cap minA oddA;omega
 clear s
 have weak : -1≤φ:=by clear * - pl;omega
 by_cases lo:8*a+20*ρ-8*τ= -4
 ·rw[lo]
  by_cases zero:τ=0
  ·subst τ
   have aa:a=2∨a=7:=by clear * - ha pol lo;omega
   omega
  have gt:0<τ:=by clear * - ht zero;omega
  have big:16≤τ:=by clear * - dv gt;omega
  rw[ite_eq_left gt] at hy
  subst y
  rw[max_eq_right (show 0≤τ-16 by omega)]
  have paypar:a%2=0:=by clear * - az lo;omega
  rw[paypar]
  have cap:a≤H+ 2:=by clear * - pol mh gt lo;omega
  clear * - cap big weak mh hn mn;omega
 have high: 0≤8*a+20*ρ-8*τ:=by clear * - d lo pos hrd;omega
 have gg:a≤8*a+20*ρ-8*τ+H+14:=by clear * - pol mh high;omega
 clear * - high gg ht mh weak hn mn dv hy
 omega
theorem mixSixteen263L2K2 {l:ℕ} {a H ρ τ y t φ i m:ℤ}
 (s:Site 2 l a H ρ τ y t φ i m) (dv:16∣τ) (jl:l=2):
 864759*(a%2)+(if 1≤a then 114671 else 0)≤490507*(8*a+20*ρ-8*τ)+75944*H+476267*y-75937*τ+94923*max 0 (τ-16)+303752*φ+148240*i+814926*m:=by
 have ha:=s.ha;have ht:=s.ht;have tt:=s.intt;have hn:=s.nn;have mn:=s.mn
 have mh:=s.mid (by decide);obtain ⟨d,pol,pos,mi,tr,no4⟩:=s.d rfl;have hy:=s.node (by decide)
 have pay:=s.two rfl
 have f:=s.fl (by omega)
 have az:=f.az (by omega)
 have sz:=f.sz (by omega)
 have pl:=f.r jl
 have fresh:=s.fresh rfl
 clear f
 by_cases hrd:8*a+20*ρ-8*τ= 0∧0<τ
 ·obtain ⟨hard,gt⟩:=hrd;rw[ite_eq_left gt] at hy
  have hi:8≤τ:=by clear * - dv gt;omega
  have b:=s.hard (by omega) hi (Or.inr ⟨rfl,hard⟩)
  have hbpar:=b.par (by omega)
  have hbstand:=b.stand (by omega)
  have hbtip:=b.tip (by omega)
  have hbsecond:=b.second jl
  clear b s
  unfold Jet60.root1 at *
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
  clear * - ea minA oddA dv hi charged ht0 hn mn pl hbpar hbstand hbtip hbsecond sz
  have weak : -1≤φ:=by clear * - pl;omega
  by_contra bad
  have high:τ≤96:=by clear * - dv bad weak minA ht0 hn mn charged;omega
  rcases (show τ= 16∨τ= 32∨τ= 48∨τ= 64∨τ= 80∨τ= 96 by clear * - hi dv high;omega) with eqτ|eqτ|eqτ|eqτ|eqτ|eqτ
  ·subst τ
   have cap:a≤23:=by clear * - bad weak minA ht0 hn mn charged;omega
   rcases (show v= 3∨v= 1∨v= -1 by clear * - ea cap minA oddA;omega) with eqv|eqv|eqv
   ·subst v;subst a;omega
   ·subst v;subst a;omega
   ·subst v;subst a;omega
  ·subst τ
   have cap:a≤19:=by clear * - bad weak minA ht0 hn mn charged;omega
   rcases (show v= 5∨v= 3 by clear * - ea cap minA oddA;omega) with eqv|eqv
   ·subst v;subst a;omega
   ·subst v;subst a;omega
  ·subst τ
   have cap:a≤15:=by clear * - bad weak minA ht0 hn mn charged;omega
   rcases (show v= 9∨v= 7 by clear * - ea cap minA oddA;omega) with eqv|eqv
   ·subst v;subst a;omega
   ·subst v;subst a;omega
  ·subst τ
   have cap:a≤11:=by clear * - bad weak minA ht0 hn mn charged;omega
   rcases (show v= 11 by clear * - ea cap minA oddA;omega) with eqv
   ·subst v;subst a;omega
  ·subst τ
   have cap:a≤7:=by clear * - bad weak minA ht0 hn mn charged;omega
   rcases (show v= 15 by clear * - ea cap minA oddA;omega) with eqv
   ·subst v;subst a;omega
  ·subst τ
   have cap:a≤3:=by clear * - bad weak minA ht0 hn mn charged;omega
   rcases (show v= 19 by clear * - ea cap minA oddA;omega) with eqv
   ·subst v;subst a;omega
 clear s
 have weak : -1≤φ:=by clear * - pl;omega
 by_cases corner:8*a+20*ρ-8*τ=0
 ·have z0:τ=0:=by clear * - corner hrd ht;omega
  have aa:=(pos corner).2 z0
  have rr:ρ=0:=by clear * - corner z0 aa;omega
  rw[corner]
  omega
 by_cases lo:8*a+20*ρ-8*τ= 4
 ·rw[lo]
  by_cases zero:τ=0
  ·subst τ
   omega
  have gt:0<τ:=by clear * - ht zero;omega
  have big:16≤τ:=by clear * - dv gt;omega
  rw[ite_eq_left gt] at hy
  subst y
  rw[max_eq_right (show 0≤τ-16 by omega)]
  have paypar:a%2=0:=by clear * - az lo;omega
  rw[paypar]
  have cap:a≤H+ 4:=by clear * - pol mh gt lo;omega
  clear * - cap big weak mh hn mn;omega
 have high: 8≤8*a+20*ρ-8*τ:=by clear * - d lo corner;omega
 have gg:a≤8*a+20*ρ-8*τ+H+14:=by clear * - pol mh high;omega
 clear * - high gg ht mh weak hn mn dv hy
 omega
theorem mixSixteen263L2K3 {l:ℕ} {a H ρ τ y t φ i m:ℤ}
 (s:Site 3 l a H ρ τ y t φ i m) (dv:16∣τ) (jl:l=2):
 864759*(a%2)≤490507*(8*a+20*ρ-8*τ)+75944*H+476267*y-75937*τ+94923*max 0 (τ-16)+303752*φ-3588514+148240*i+814926*m:=by
 have ha:=s.ha;have ht:=s.ht;have tt:=s.intt;have hn:=s.nn;have mn:=s.mn
 have mh:=s.mid (by decide);obtain ⟨d,sim,tr⟩:=s.tri rfl;have hy:=s.node (by decide)
 have f:=s.fl (by omega)
 have az:=f.az (by omega)
 have sz:=f.sz (by omega)
 have pl:=f.r jl
 clear s f
 grind -ring (liaSteps:=4800) (splits:=34)
theorem mixSixteen263L2K4 {l:ℕ} {a H ρ τ y t φ i m:ℤ}
 (s:Site 4 l a H ρ τ y t φ i m) (dv:16∣τ) (jl:l=2):
 864759*(a%2)≤490507*(8*a+20*ρ-8*τ)+75944*H+476267*y-75937*τ+94923*max 0 (τ-16)+303752*φ+148240*i+814926*m:=by
 have ha:=s.ha;have ht:=s.ht;have tt:=s.intt;have hn:=s.nn;have mn:=s.mn
 have mh:=s.mid (by decide);obtain ⟨⟨yl,yh⟩,yu,d,do0,pol,pos,mi,tr1,tr2⟩:=s.out rfl
 have f:=s.fl (by omega)
 have az:=f.az (by omega)
 have sz:=f.sz (by omega)
 have pl:=f.r jl
 have boost:=s.boost rfl
 clear f
 have weak : -1≤φ:=by clear * - pl;omega
 by_cases corner:8*a+20*ρ-8*τ=0
 ·have ge:a≤H+3*y:=by clear * - pol mh yl corner;omega
  have odd:a%2=0:=by
   by_cases hpos:0<τ
   ·have y0:=yu hpos
    clear * - y0 az corner
    omega
   clear * - hpos do0 corner ht
   omega
  rw[corner,odd]
  by_cases zero:τ=0
  ·subst τ
   by_cases big:4≤a
   ·clear * - big ge weak yl yh mh hn mn;omega
   have aa:a=0:=by clear * - ha corner big;omega
   have rr:ρ=0:=by clear * - aa corner;omega
   omega
  have big:16≤τ:=by clear * - ht zero dv;omega
  rw[max_eq_right (show 0≤τ-16 by omega)]
  have hsecond:(a+y+ρ-2*τ+t)/2≤ -2→2≤t→(-((a+y+ρ-2*τ+t)/2))/2≤φ:=by
   intro low high
   exact (s.extHard63 rfl (by omega) (by omega) corner (by omega)).second jl low high
  have ey:=yu (by omega)
  subst y
  obtain ⟨v,hv⟩:2∣ρ:=by clear * - corner;omega
  subst ρ
  have ea:a=τ-5*v:=by clear * - corner;omega
  have hH:H=2*t-a:=by clear * - tt;omega
  subst H
  clear * - ea ge ha odd hn mn dv pl big weak sz hsecond
  by_contra bad
  have high:τ≤80:=by clear * - dv bad weak ge ha hn mn;omega
  rcases (show τ= 16∨τ= 32∨τ= 48∨τ= 64∨τ= 80 by clear * - big dv high;omega) with eqτ|eqτ|eqτ|eqτ|eqτ
  ·subst τ
   have cap:a≤19:=by clear * - bad weak ge ha hn mn;omega
   rcases (show v= 2∨v= 0 by clear * - ea cap ha odd;omega) with eqv|eqv
   ·subst v;subst a;omega
   ·subst v;subst a;omega
  ·subst τ
   have cap:a≤15:=by clear * - bad weak ge ha hn mn;omega
   rcases (show v= 6∨v= 4 by clear * - ea cap ha odd;omega) with eqv|eqv
   ·subst v;subst a;omega
   ·subst v;subst a;omega
  ·subst τ
   have cap:a≤11:=by clear * - bad weak ge ha hn mn;omega
   rcases (show v= 8 by clear * - ea cap ha odd;omega) with eqv
   ·subst v;subst a;omega
  ·subst τ
   have cap:a≤7:=by clear * - bad weak ge ha hn mn;omega
   rcases (show v= 12 by clear * - ea cap ha odd;omega) with eqv
   ·subst v;subst a;omega
  ·subst τ
   have cap:a≤3:=by clear * - bad weak ge ha hn mn;omega
   rcases (show v= 16 by clear * - ea cap ha odd;omega) with eqv
   ·subst v;subst a;omega
 clear s
 by_cases lo:8*a+20*ρ-8*τ= 4
 ·rw[lo]
  by_cases zero:τ=0
  ·subst τ
   omega
  have gt:0<τ:=by clear * - ht zero;omega
  have big:16≤τ:=by clear * - dv gt;omega
  have ey:=yu gt
  subst y
  rw[max_eq_right (show 0≤τ-16 by omega)]
  have paypar:a%2=1:=by clear * - az lo;omega
  rw[paypar]
  have cap:a≤H+ 4:=by clear * - pol mh gt lo;omega
  by_contra bad
  have high:τ≤32:=by clear * - dv bad weak cap big mh hn mn;omega
  rcases (show τ= 16∨τ= 32 by clear * - big dv high;omega) with eqτ|eqτ
  ·subst τ
   have hh:H≤5:=by clear * - bad weak cap big mh hn mn;omega
   have aa:a≤6:=by clear * - lo pol hh;omega
   have rr:ρ= 5:=by clear * - ha aa lo;omega
   rcases rr with eqρ<;>omega
  ·subst τ
   have hh:H≤1:=by clear * - bad weak cap big mh hn mn;omega
   have aa:a≤4:=by clear * - lo pol hh;omega
   have rr:ρ= 13:=by clear * - ha aa lo;omega
   rcases rr with eqρ<;>omega
 have high: 8≤8*a+20*ρ-8*τ:=by clear * - d lo corner;omega
 have gg:a≤8*a+20*ρ-8*τ+H+14:=by clear * - pol mh high yh;omega
 clear * - high gg ht mh weak hn mn dv yl
 omega
theorem certmixSixteen263 {h:ℤ} {l:ℕ} (level:h=16) (jl:l=2):
 Check ⟨490507,75944,0,476267,-75937,94923,303752⟩ tall h l:=by
 intro k a H ρ τ y t φ i m row dv
 subst h
 have cap:=row.kind
 interval_cases k
 ·have v0:=mixSixteen263L2K0 row dv jl
  simp[Rate.pen,Rate.node,Mix.eval,tall];omega
 ·have v0:=mixSixteen263L2K1 row dv jl
  simp[Rate.pen,Rate.node,Mix.eval,tall];omega
 ·have v0:=mixSixteen263L2K2 row dv jl
  simp[Rate.pen,Rate.node,Mix.eval,tall];omega
 ·have v0:=mixSixteen263L2K3 row dv jl
  simp[Rate.pen,Rate.node,Mix.eval,tall];omega
 ·have v0:=mixSixteen263L2K4 row dv jl
  simp[Rate.pen,Rate.node,Mix.eval,tall];omega
theorem paymixSixteen263 {W A R H Y₀ S U C B n0 n1 v den E i m h:ℤ} {l:ℕ}
 (b:Bounds W A R H Y₀ S U C B)
 (invoice:∀ (p:Mix) (r:Rate),Check p r h l→
    r.total (p.eval (8*A+20*R-8*(262144+U)) H A Y₀ (262144+U) C B) n0 n1 v den E i m)
 (level:h=16) (jl:l=2):
 Rate.paid tall 3999554 W n0 n1 v den E i m:=by
 have data:=invoice _ _ (certmixSixteen263 level jl)
 obtain ⟨hm,hu,hy,he,hc,hn,hb,ha⟩:=b
 unfold Rate.paid;simp only[Rate.total,Mix.eval] at data
 rcases ha with ha|ha<;>linarith only[hm,hu,hy,he,hc,hn,hb,data,ha]
end ProximityPrize.SubmissionBinaryLower.BetaDirect6430.J60
