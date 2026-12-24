import ProximityPrize.SubmissionBinaryLower.BetaSite62
set_option Elab.async false
namespace ProximityPrize.SubmissionBinaryLower.BetaDirect6430.J60
open B6407NativePlace
set_option maxRecDepth 7000
set_option maxHeartbeats 2400000
def mixHigh63:Mix:=⟨499999,31187,-31179,-1900000,0,0,0⟩
theorem localHigh63K0 {l:ℕ} {a H ρ τ y t φ i m:ℤ}
 (s:Site 0 l a H ρ τ y t φ i m) (dv:32∣τ) (jl:3≤l∧l≤4):
 864759*(a%2)≤499999*(8*a+20*ρ-8*τ)+31187*H-31179*a+1285500*y+6927126+148240*i+814926*m:=by
 have ha:=s.ha;have ht:=s.ht;have tt:=s.intt;have hn:=s.nn;have mn:=s.mn
 have mh:=s.low (by decide);obtain ⟨d,pol⟩:=s.z rfl;have hy:=s.node (by decide)
 have f:=s.fl (by omega)
 have az:=f.az (by omega)
 have sz:=f.sz (by omega)
 have rz:=f.rz (by omega)
 clear f
 have yn:0≤y:=by clear * - hy;omega
 have near:a≤8*a+20*ρ-8*τ+H+14:=by clear * - d pol mh;omega
 by_cases lo:8*a+20*ρ-8*τ= -12
 ·rw[lo]
  by_cases z:τ=0
  ·have cap:a≤1:=by clear * - lo pol z;omega
   clear * - cap mh hn mn yn;omega
  have ea:y=1:=by clear * - z ht hy;omega
  clear * - ea lo near mh hn mn;omega
 have high: -8≤8*a+20*ρ-8*τ:=by clear * - d lo;omega
 clear * - high near yn mh hn mn;omega
theorem localHigh63K1 {l:ℕ} {a H ρ τ y t φ i m:ℤ}
 (s:Site 1 l a H ρ τ y t φ i m) (dv:32∣τ) (jl:3≤l∧l≤4):
 864759*(a%2)≤499999*(8*a+20*ρ-8*τ)+31187*H-31179*a+1285500*y+3404929+148240*i+814926*m:=by
 have ha:=s.ha;have ht:=s.ht;have tt:=s.intt;have hn:=s.nn;have mn:=s.mn
 have mh:=s.low (by decide);obtain ⟨d,pol,pos,first,tr⟩:=s.o rfl;have hy:=s.node (by decide)
 have pay:=s.one rfl;have fresh1:=s.fresh1 rfl
 have f:=s.fl (by omega)
 have az:=f.az (by omega)
 have sz:=f.sz (by omega)
 have rz:=f.rz (by omega)
 have hit:=s.hit rfl
 clear f
 have yn:0≤y:=by clear * - hy;omega
 by_cases hard:8*a+20*ρ-8*τ= -8
 ·obtain ⟨gt,above⟩:=pos hard
  have hi:32≤τ:=by clear * - gt dv;omega
  have odd:=(s.hard (by omega) (by omega) (Or.inl ⟨rfl,hard⟩)).odd (by omega)
  unfold Jet60.root1 at odd
  rw[ite_eq_left gt] at hy
  subst y
  rw[hard]
  by_cases big:2≤a
  ·have hitI:=pay big (by omega) (by omega)
   clear * - big above hitI mn;omega
  have ea:a=1:=by clear * - big ha az hard;omega
  have lin:5*(a+1+ρ-2*τ)=6-8*τ:=by clear * - ea hard;omega
  have zmod:(a+1+ρ-2*τ)%8=6:=by clear * - lin;omega
  have late:6≤t:=by
   by_contra! low
   have ht:2≤t:=by clear * - ea above tt;omega
   have early:t+(a+1+ρ-2*τ+t)/2<0:=by clear * - hi low lin;omega
   have ev:=odd early
   clear * - ev low ht rz zmod
   omega
  clear * - ea tt late hn mn;omega
 have high: -4≤8*a+20*ρ-8*τ:=by clear * - d hard;omega
 have near:a≤8*a+20*ρ-8*τ+H+14:=by clear * - high pol mh;omega
 clear * - high near yn mh hn mn;omega
theorem localHigh63K2 {l:ℕ} {a H ρ τ y t φ i m:ℤ}
 (s:Site 2 l a H ρ τ y t φ i m) (dv:32∣τ) (jl:3≤l∧l≤4):
 864759*(a%2)+(if 1≤a then 114671 else 0)≤499999*(8*a+20*ρ-8*τ)+31187*H-31179*a+1285500*y+148240*i+814926*m:=by
 have ha:=s.ha;have ht:=s.ht;have tt:=s.intt;have hn:=s.nn;have mn:=s.mn
 have mh:=s.mid (by decide);obtain ⟨d,pol,pos,mi,tr,no4⟩:=s.d rfl;have hy:=s.node (by decide)
 have pay:=s.two rfl
 have f:=s.fl (by omega)
 have az:=f.az (by omega)
 have sz:=f.sz (by omega)
 have rz:=f.rz (by omega)
 clear f
 have yn:0≤y:=by clear * - hy;omega
 by_cases hard:8*a+20*ρ-8*τ=0
 ·rw[hard]
  by_cases z:τ=0
  ·have aa:=(pos hard).2 z
   clear * - aa mh yn hn mn;omega
  have gt:0<τ:=by omega
  have above:=(pos hard).1 gt
  rw[ite_eq_left gt] at hy
  clear * - above hy mh hn mn;omega
 have high:4≤8*a+20*ρ-8*τ:=by clear * - d hard;omega
 have near:a≤8*a+20*ρ-8*τ+H:=by clear * - high pol mh;omega
 clear * - high near yn mh hn mn;omega
theorem localHigh63K3 {l:ℕ} {a H ρ τ y t φ i m:ℤ}
 (s:Site 3 l a H ρ τ y t φ i m) (dv:32∣τ) (jl:3≤l∧l≤4):
 864759*(a%2)≤499999*(8*a+20*ρ-8*τ)+31187*H-31179*a+1285500*y-3588514+148240*i+814926*m:=by
 have ha:=s.ha;have ht:=s.ht;have tt:=s.intt;have hn:=s.nn;have mn:=s.mn
 have mh:=s.mid (by decide);obtain ⟨d,sim,tr⟩:=s.tri rfl;have hy:=s.node (by decide)
 have f:=s.fl (by omega)
 have az:=f.az (by omega)
 have sz:=f.sz (by omega)
 have rz:=f.rz (by omega)
 clear f
 have yn:0≤y:=by clear * - hy;omega
 clear * - sim d mh yn hn mn;omega
theorem localHigh63K4 {l:ℕ} {a H ρ τ y t φ i m:ℤ}
 (s:Site 4 l a H ρ τ y t φ i m) (dv:32∣τ) (jl:3≤l∧l≤4):
 864759*(a%2)≤499999*(8*a+20*ρ-8*τ)+31187*H-31179*a-1900000*y+148240*i+814926*m:=by
 have ha:=s.ha;have ht:=s.ht;have tt:=s.intt;have hn:=s.nn;have mn:=s.mn
 have mh:=s.mid (by decide);obtain ⟨⟨yl,yh⟩,yu,d,do0,pol,pos,mi,tr1,tr2⟩:=s.out rfl
 have f:=s.fl (by omega)
 have az:=f.az (by omega)
 have sz:=f.sz (by omega)
 have rz:=f.rz (by omega)
 clear f
 by_cases zero:8*a+20*ρ-8*τ=0
 ·have even:a%2=0:=by
   by_cases hp:0<τ
   ·have yy:=yu hp
    clear * - yy zero az;omega
   clear * - hp do0 ht zero;omega
  have yy:y=0:=by clear * - zero yl yh even az;omega
  have ge:a≤H:=by clear * - zero yy pol mh;omega
  rw[zero,even,yy]
  clear * - ge mh hn mn;omega
 by_cases near:8*a+20*ρ-8*τ=4
 ·rw[near]
  by_cases lo:y=0
  ·have ge:a≤H+4:=by clear * - pol lo near mh;omega
   clear * - ge lo mh hn mn;omega
  have hi:y=1:=by omega
  have z:τ=0:=by clear * - hi yu ht;omega
  have even:a%2=0:=by clear * - hi az near;omega
  have minA:8≤a:=by
   by_contra! bad
   have e:a=3:=by clear * - z ha bad near;omega
   omega
  have ge:a≤H+1:=by clear * - hi near minA pol;omega
  clear * - ge even hi mh hn mn;omega
 have high:8≤8*a+20*ρ-8*τ:=by clear * - d zero near;omega
 have ge:a≤8*a+20*ρ-8*τ+H+3:=by clear * - pol mh yh high;omega
 clear * - high ge mh yh hn mn;omega
theorem nodeHigh63 {l k:ℕ} {a H ρ τ y t φ i m:ℤ}
 (s:Site k l a H ρ τ y t φ i m) (hk:k≤3) (dv:32∣τ) (jl:3≤l∧l≤4):
 tall.den*(a%2)+tall.pen k a≤mixHigh63.eval (8*a+20*ρ-8*τ) H a y τ 0 φ+
 tall.node k+(tall.i*i+tall.m*m)+3185500*y:=by
 interval_cases k
 ·have v:=localHigh63K0 s dv jl
  simp[tall,Rate.pen,Rate.node,mixHigh63,Mix.eval];omega
 ·have v:=localHigh63K1 s dv jl
  simp[tall,Rate.pen,Rate.node,mixHigh63,Mix.eval];omega
 ·have v:=localHigh63K2 s dv jl
  simp[tall,Rate.pen,Rate.node,mixHigh63,Mix.eval];omega
 ·have v:=localHigh63K3 s dv jl
  simp[tall,Rate.pen,Rate.node,mixHigh63,Mix.eval];omega
theorem outsideHigh63 {l:ℕ} {a H ρ τ y t φ:ℤ}
 (s:Site 4 l a H ρ τ y t φ 0 0) (dv:32∣τ) (jl:3≤l∧l≤4):
 tall.den*(a%2)≤mixHigh63.eval (8*a+20*ρ-8*τ) H a y τ 0 φ:=by
 have v:=localHigh63K4 s dv jl
 simp[tall,mixHigh63,Mix.eval];omega
theorem costHigh63 {W A R H S U C B n0 n1 v den E i m Yn:ℤ}
 (b:Bounds W A R H S S U C B) (joint:4*Yn≤3*S+146)
 (pay:tall.den*den+tall.e*E≤mixHigh63.eval (8*A+20*R-8*(262144+U)) H A S (262144+U) 0 B+
   (tall.z*n0+tall.o*n1-tall.v*v)+(tall.i*i+tall.m*m)+3185500*Yn):
 Rate.paid tall 3999554 W n0 n1 v den E i m:=by
 obtain ⟨hm,hu,_,he,_,hn,_,ha⟩:=b
 simp only[Rate.paid,tall,mixHigh63,Mix.eval] at pay ⊢
 rcases ha with ha|ha<;>linarith only[hm,hu,he,hn,pay,joint,ha]
end ProximityPrize.SubmissionBinaryLower.BetaDirect6430.J60
