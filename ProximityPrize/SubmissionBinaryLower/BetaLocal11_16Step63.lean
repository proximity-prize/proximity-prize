import ProximityPrize.SubmissionBinaryLower.BetaPolar63
set_option Elab.async false
namespace ProximityPrize.SubmissionBinaryLower.BetaDirect6430.J60
open B6407NativePlace.Jet60
set_option maxRecDepth 6500
set_option maxHeartbeats 3800000
theorem c11_16_0 {l:ℕ} {a H ρ τ y t φ i m:ℤ}
 (s:Site 0 l a H ρ τ y t φ i m) (dv:16∣τ) (jl:l=2):
 839773*(a%2)≤500000*(8*a+20*ρ-8*τ)+102589*H-102589*a+460926*y-19267*τ+39016*max 0 (τ-16)+94380*φ+7052653+8796*i+1691176*m:=by
 have ha:=s.ha;have ht:=s.ht;have tt:=s.intt;have hn:=s.nn;have mn:=s.mn
 have mh:=s.low (by decide);obtain ⟨d,pol⟩:=s.z rfl;have hy:=s.node (by decide)
 have f:=s.fl (by omega);have az:=f.az (by omega);have sz:=f.sz (by omega);have pl:=f.r jl
 by_cases eq:8*a+20*ρ-8*τ= -12
 · grind -ring
 grind -ring
theorem c11_16_1 {l:ℕ} {a H ρ τ y t φ i m:ℤ}
 (s:Site 1 l a H ρ τ y t φ i m) (dv:16∣τ) (jl:l=2):
 839773*(a%2)≤500000*(8*a+20*ρ-8*τ)+102589*H-102589*a+460926*y-19267*τ+39016*max 0 (τ-16)+94380*φ+3479585+8796*i+1691176*m:=by
 have ha:=s.ha;have ht:=s.ht;have tt:=s.intt;have hn:=s.nn;have mn:=s.mn
 have mh:=s.low (by decide);obtain ⟨d,pol,pos,first,tr⟩:=s.o rfl;have hy:=s.node (by decide)
 have pay:=s.one rfl;have f:=s.fl (by omega);have az:=f.az (by omega);have sz:=f.sz (by omega);have pl:=f.r jl
 by_cases hrd:8*a+20*ρ-8*τ= -8
 ·have hard:=hrd
  have gt:0<τ:=(pos hard).1
  rw[ite_eq_left gt] at hy
  have hi:8≤τ:=by omega
  have bound:=(pos hard).2
  have b:=s.hard (by omega) hi (Or.inl ⟨rfl,hard⟩)
  have par:=b.par (by omega);have st:=b.stand (by omega);have tip:=b.tip (by omega)
  have pay2:=b.second jl;unfold root1 at pay2
  have lo:16≤τ:=by clear * - dv hi;omega
  subst y;have shortH:a+1≤t:=by clear * - bound tt;omega
  have pp:2≤a→1≤ i:=fun h=>pay h (by omega) (by omega)
  have weak:-1≤φ:=by clear * - pl;omega
  have ao:a%2=1:=by clear * - hard az;omega
  have minA:1≤a:=by clear * - ha ao;omega
  rw[max_eq_right (by omega:0≤τ-16)]
  rw[hard,ao]
  clear * - lo hard tt dv shortH hn mn minA pp par st tip pay2 weak ao pl sz
  obtain ⟨v,hv⟩:4∣ρ:=by clear * - dv hard ao;omega
  subst ρ;have ea:a=τ-10*v-1:=by clear * - hard;omega
  subst a;have hs:H=2*t-(τ-10*v-1)-1:=by clear * - tt;omega
  subst H;clear hard tt ao
  by_cases ha1:τ-10*v-1≤1
  · by_cases hneg:t+(τ-10*v-1+1+4*v-2*τ)<0
    · have hp4:=par hneg;have hp2:=pay2 (by omega) (by omega)
      clear * - lo dv shortH hn mn minA ha1 hp4 hp2 pl sz;omega
    clear * - lo dv shortH hn mn minA ha1 hneg pl sz;omega
  have hi1 : 1 ≤ i := pp (by omega)
  by_cases h3 : 3 ≤ t+(τ-10*v-1+1+4*v-2*τ)
  · have hm1 : 1 ≤ m := by have := st (by omega) (by omega) h3; omega
    clear * - lo dv shortH hn mn minA hi1 hm1 weak h3 pl sz
    by_cases hv1:1≤v
    · omega
    by_cases hv0:v=0
    · subst v;omega
    have hvm:v≤ -1:=by omega
    by_cases eq:t=τ-10*v
    ·rw[eq] at pl ⊢;have hp:0≤φ:=by clear * - pl;omega
     omega
    omega
  by_cases htip : 5≤τ-10*v-1 ∧ 3*(τ-10*v-1)≥2*t+3 ∧ τ-10*v-1+1+4*v-2*τ≤ -5
  · have hm1 : 1 ≤ m := by have := tip htip.1 htip.2.1 htip.2.2; omega
    by_cases hneg:t+(τ-10*v-1+1+4*v-2*τ)<0
    · have hp4:=par hneg
      by_cases hrt:(τ-10*v-1+1+4*v-2*τ+t)/2≤ -2
      · have hp2:=pay2 hrt (by omega)
        clear * - lo dv shortH hn mn minA hi1 hm1 hp4 hp2 pl sz;omega
      clear * - lo dv shortH hn mn minA hi1 hm1 hp4 hrt pl sz;omega
    clear * - lo dv shortH hn mn minA hi1 hm1 hneg pl sz;omega
  have hnot : τ-10*v-1≤4 ∨ 3*(τ-10*v-1)≤2*t+2 ∨ -4≤τ-10*v-1+1+4*v-2*τ := by
    by_contra h; push Not at h; exact htip ⟨by omega, by omega, by omega⟩
  by_cases hneg:t+(τ-10*v-1+1+4*v-2*τ)<0
  · have hp4:=par hneg
    by_cases hrt:(τ-10*v-1+1+4*v-2*τ+t)/2≤ -2
    · have hp2:=pay2 hrt (by omega)
      clear * - lo dv shortH hn mn minA hi1 hp4 hp2 pl sz hnot h3 hrt
      have hp:τ+6*v-t≤4*φ:=by clear * - hp2 hp4;omega
      by_cases hv:3≤v
      · have h32:32≤τ:=by clear * - hv dv lo minA;omega
        clear * - h32 hp shortH hn mn hi1 hv;omega
      have nv:1≤v:=by clear * - shortH hrt;omega
      have vu:v≤2:=by omega
      interval_cases v
      · by_cases e:τ=16
        · subst τ;omega
        have h32:32≤τ:=by omega
        rcases hnot with h1|h1|h1 <;>omega
      · have h32:32≤τ:=by omega
        rcases hnot with h1|h1|h1 <;>omega
    clear * - lo dv shortH hn mn minA hi1 hp4 hrt pl sz hnot h3
    rcases hnot with h1|h1|h1 <;> (by_cases hv:v≤0 <;> omega)
  clear * - lo dv shortH hn mn minA hi1 hneg pl sz hnot h3
  rcases hnot with h1|h1|h1 <;> (by_cases hv:v≤0 <;> omega)
 have weak:-1≤φ:=by clear * - pl;omega
 have py:0≤y:=by clear * - hy;omega
 have low:-4≤8*a+20*ρ-8*τ:=by clear * - hrd d;omega
 have pol1:a≤H+(8*a+20*ρ-8*τ)+12:=by clear * - low mh pol;omega
 clear * - ht ha hn mn mh py low weak pol hy tt first dv az
 by_cases hp:τ=0
 · subst τ;grind -ring
 have t16:16≤τ:=by omega
 grind -ring
theorem c11_16_2 {l:ℕ} {a H ρ τ y t φ i m:ℤ}
 (s:Site 2 l a H ρ τ y t φ i m) (dv:16∣τ) (jl:l=2):
 839773*(a%2)+(if 1≤a then 90138 else 0)≤500000*(8*a+20*ρ-8*τ)+102589*H-102589*a+460926*y-19267*τ+39016*max 0 (τ-16)+94380*φ+8796*i+1691176*m:=by
 have ha:=s.ha;have ht:=s.ht;have tt:=s.intt;have hn:=s.nn;have mn:=s.mn
 have mh:=s.mid (by decide);obtain ⟨d,pol,pos,mi,tr,no4⟩:=s.d rfl;have hy:=s.node (by decide)
 have pay:=s.two rfl;have f:=s.fl (by omega);have az:=f.az (by omega);have sz:=f.sz (by omega);have pl:=f.r jl
 by_cases hrd:8*a+20*ρ-8*τ= 0∧0<τ
 ·obtain ⟨hard,gt⟩:=hrd;rw[ite_eq_left gt] at hy
  have hi:8≤τ:=by omega
  have bound:=(pos hard).1 gt
  have b:=s.hard (by omega) hi (Or.inr ⟨rfl,hard⟩)
  have par:=b.par (by omega);have st:=b.stand (by omega);have deep:2≤ρ→a+5≤H:=by omega
  have tip:=b.tip (by omega);have pay2:=b.second jl;unfold root1 at pay2
  have lo:16≤τ:=by clear * - dv hi;omega
  subst y;have shortH:a+1≤t:=by clear * - bound tt;omega
  have pp:1≤a→1≤ i:=fun h=>pay h (by omega) (by omega)
  have weak:-1≤φ:=by clear * - pl;omega
  have ao:a%2=1:=by clear * - hard az;omega
  have minA:1≤a:=by clear * - ha ao;omega
  rw[max_eq_right (by omega:0≤τ-16)]
  rw[hard,ao];rw[ite_eq_left minA]
  clear * - lo hard tt dv shortH hn mn minA pp par st tip pay2 weak ao
  obtain ⟨v,hv⟩:4∣ρ-2:=by clear * - dv hard ao;omega
  have ec:ρ=4*v+2:=by omega
  clear hv;subst ρ;have ea:a=τ-10*v-5:=by clear * - hard;omega
  subst a;have hs:H=2*t-(τ-10*v-5)-1:=by clear * - tt;omega
  subst H;clear hard tt ao
  grind -ring (liaSteps:=1800)
 grind -ring
theorem c11_16_3 {l:ℕ} {a H ρ τ y t φ i m:ℤ}
 (s:Site 3 l a H ρ τ y t φ i m) (dv:16∣τ) (jl:l=2):
 839773*(a%2)≤500000*(8*a+20*ρ-8*τ)+102589*H-102589*a+460926*y-19267*τ+39016*max 0 (τ-16)+94380*φ-3876864:=by
 have ha:=s.ha;have ht:=s.ht;have tt:=s.intt;have hn:=s.nn;have mn:=s.mn
 have mh:=s.mid (by decide);obtain ⟨d,sim,tr⟩:=s.tri rfl;have hy:=s.node (by decide)
 have f:=s.fl (by omega);have az:=f.az (by omega);have sz:=f.sz (by omega);have pl:=f.r jl
 grind -ring
theorem c11_16_4 {l:ℕ} {a H ρ τ y t φ i m:ℤ}
 (s:Site 4 l a H ρ τ y t φ i m) (dv:16∣τ) (jl:l=2):
 839773*(a%2)≤500000*(8*a+20*ρ-8*τ)+102589*H-102589*a+460926*y-19267*τ+39016*max 0 (τ-16)+94380*φ:=by
 have ha:=s.ha;have ht:=s.ht;have tt:=s.intt
 have mh:=s.mid (by decide);obtain ⟨⟨yl,yh⟩,yu,d,do0,pol,pos,mi,tr1,tr2⟩:=s.out rfl
 obtain ⟨e1,e2,e0,ec,es,el⟩:=s.extra rfl
 have f:=s.fl (by omega)
 have az:=f.az (by omega);have sz:=f.sz (by omega)
 have pl:=f.r jl
 have weak:-1≤φ:=by clear * - pl;omega
 by_cases zero:8*a+20*ρ-8*τ=0
 ·by_cases hτ0:τ=0
  ·have a0:=e0 zero hτ0
   have r0:ρ=0:=by omega
   subst a;subst ρ;subst τ
   clear * - yl yh tt mh weak pl sz
   by_cases p:0<t
   ·omega
   have tj:t=0:=by omega
   have yj:y=0:=by omega
   subst t;subst y;norm_num at pl;omega
  have hτ:16≤τ:=by clear * - ht dv hτ0;omega
  have y0:=yu (by omega)
  obtain ⟨small,odd⟩:=pos (by omega) zero
  have alt:a%2=0:=by clear * - az zero y0;omega
  have diff:=fun eq:a=H=>ec zero eq (by omega) (by omega) (by omega)
  by_cases equal:a=H
  ·have a2:a≤2:=by by_contra! hi;exact diff equal hi
   by_cases e1:τ=16
   ·clear * - e1 a2 zero alt ha;omega
   by_cases e2:τ=32
   ·have aeq:a=2:=by clear * - a2 zero e2 alt ha;omega
    have pp:0≤φ:=by
     have pr:ρ=12:=by clear * - e2 aeq zero;omega
     have t2:t=2:=by clear * - tt equal y0 aeq;omega
     rw[pr,t2,e2,aeq,y0] at pl
     norm_num at pl;omega
    clear * - e2 equal zero y0 aeq pp;omega
   have hi:80≤τ:=by
    by_contra! small
    have hh:τ=48∨τ=64:=by clear * - dv hτ e1 e2 small;omega
    clear * - hh a2 zero alt ha
    rcases hh with rfl|rfl<;>omega
   clear * - hi equal zero y0 weak alt ha;omega
  clear * - equal small ha zero alt hτ dv y0 tt weak sz;omega
 have big:4≤8*a+20*ρ-8*τ:=by clear * - d zero;omega
 clear * - ha ht mh yl yh pol big weak;omega
theorem cert11_16 {h:ℤ} {l:ℕ} (level:h=16) (jl:l=2):
 Check ⟨500000,102589,-102589,460926,-19267,39016,94380⟩ tall h l:=by
 intro k a H ρ τ y t φ i m row dv
 have hi:=row.nn
 have hm:=row.mn
 have cap:=row.kind
 subst h;have dw:=dv
 interval_cases k
 ·have c:=c11_16_0 row dw jl;simp[tall,Rate.pen,Rate.node,Mix.eval];omega
 ·have c:=c11_16_1 row dw jl;simp[tall,Rate.pen,Rate.node,Mix.eval];omega
 ·have c:=c11_16_2 row dw jl;simp[tall,Rate.pen,Rate.node,Mix.eval];omega
 ·have c:=c11_16_3 row dw jl;simp[tall,Rate.pen,Rate.node,Mix.eval];omega
 ·have c:=c11_16_4 row dw jl;simp[tall,Rate.pen,Rate.node,Mix.eval];omega
theorem pay11_16 {W A R H Y₀ S U C B n0 n1 v den E i m h:ℤ} {l:ℕ}
 (b:Bounds W A R H Y₀ S U C B)
 (invoice:∀ (p:Mix) (r:Rate),Check p r h l→
    r.total (p.eval (8*A+20*R-8*(262144+U)) H A Y₀ (262144+U) C B) n0 n1 v den E i m)
 (level:h=16) (jl:l=2):
 Rate.paid tall 4011565 W n0 n1 v den E i m:=by
 have data:=invoice _ _ (cert11_16 level jl)
 obtain ⟨hm,hu,hy,he,hc,hn,hb,ha⟩:=b
 unfold Rate.paid;simp only[Rate.total,Mix.eval] at data
 rcases ha with ha|ha<;>linarith only[hm,hu,hy,he,hc,hn,hb,data,ha]
end ProximityPrize.SubmissionBinaryLower.BetaDirect6430.J60
