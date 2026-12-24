import ProximityPrize.SubmissionBinaryLower.BetaSite62
set_option Elab.async false
namespace ProximityPrize.SubmissionBinaryLower.BetaDirect6430.J60
open B6407NativePlace
set_option maxRecDepth 8000
set_option maxHeartbeats 6800000
theorem mixEight263L2K1 {l:ℕ} {a H ρ τ y t φ i m:ℤ}
 (s:Site 1 l a H ρ τ y t φ i m) (dv:8∣τ) (jl:l=2):
 864759*(a%2)≤477371*(8*a+20*ρ-8*τ)+217406*H-36374*a+436960*y-181022*τ+226279*max 0 (τ-8)+212358*φ+3404929+148240*i+814926*m:=by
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
  subst a
  clear d pol pos hard
  grind -ring (liaSteps:=4800) (splits:=34)
 clear s
 have weak : -1≤φ:=by clear * - pl;omega
 by_cases lo:8*a+20*ρ-8*τ= -4
 ·rw[lo]
  by_cases zero:τ=0
  ·subst τ
   have aa:a=2∨a=7:=by clear * - ha pol lo;omega
   omega
  have gt:0<τ:=by clear * - ht zero;omega
  have big:8≤τ:=by clear * - dv gt;omega
  rw[ite_eq_left gt] at hy
  subst y
  rw[max_eq_right (show 0≤τ-8 by omega)]
  have paypar:a%2=0:=by clear * - az lo;omega
  rw[paypar]
  have cap:a≤H+ 2:=by clear * - pol mh gt lo;omega
  clear * - cap big weak mh hn mn;omega
 have high: 0≤8*a+20*ρ-8*τ:=by clear * - d lo pos hrd;omega
 have gg:a≤8*a+20*ρ-8*τ+H+14:=by clear * - pol mh high;omega
 clear * - high gg ht mh weak hn mn dv hy
 omega
end ProximityPrize.SubmissionBinaryLower.BetaDirect6430.J60
