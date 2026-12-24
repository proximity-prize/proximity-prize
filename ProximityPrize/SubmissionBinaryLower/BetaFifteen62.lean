import ProximityPrize.SubmissionBinaryLower.BetaPolar63
set_option Elab.async false
namespace ProximityPrize.SubmissionBinaryLower.BetaDirect6430.J60
open B6407NativePlace.Jet60
set_option maxRecDepth 6400
set_option maxHeartbeats 3500000
theorem cFifteen62_0 {l:ℕ} {a H ρ τ y t φ i m:ℤ}
 (s:Site 0 l a H ρ τ y t φ i m) (dv:32∣τ) (jl:l=3):
 839773*(a%2)≤500000*(8*a+20*ρ-8*τ)+102912*H-102912*a+1248479*y-25468*τ+50686*max 0 (τ-32)+1257*φ+7052653+8796*i+1691176*m:=by
 have ha:=s.ha;have ht:=s.ht;have tt:=s.intt;have hn:=s.nn;have mn:=s.mn
 have mh:=s.low (by decide);obtain ⟨d,pol⟩:=s.z rfl;have hy:=s.node (by decide)
 have f:=s.fl (by omega);have az:=f.az (by omega);have sz:=f.sz (by omega);have rz:=f.rz (by omega);have pl:=f.u jl
 by_cases eq:8*a+20*ρ-8*τ= -12
 · grind -ring (liaSteps:=2500)
 grind -ring (liaSteps:=2500)
theorem cFifteen62_1 {l:ℕ} {a H ρ τ y t φ i m:ℤ}
 (s:Site 1 l a H ρ τ y t φ i m) (dv:32∣τ) (jl:l=3):
 839773*(a%2)≤500000*(8*a+20*ρ-8*τ)+102912*H-102912*a+1248479*y-25468*τ+50686*max 0 (τ-32)+1257*φ+3479585+8796*i+1691176*m:=by
 have ha:=s.ha;have ht:=s.ht;have tt:=s.intt;have hn:=s.nn;have mn:=s.mn
 have mh:=s.low (by decide);obtain ⟨d,pol,pos,first,tr⟩:=s.o rfl;have hy:=s.node (by decide)
 have pay:=s.one rfl;have f:=s.fl (by omega);have az:=f.az (by omega);have sz:=f.sz (by omega);have rz:=f.rz (by omega);have pl:=f.u jl
 by_cases hrd:8*a+20*ρ-8*τ= -8
 ·have hard:=hrd;have gt:0<τ:=(pos hard).1;rw[ite_eq_left gt] at hy
  have hi:8≤τ:=by omega
  have bound:=(pos hard).2;have b:=s.hard (by omega) hi (Or.inl ⟨rfl,hard⟩)
  have par:=b.par (by omega);have st:=b.stand (by omega);have tip:=b.tip (by omega)
  have odd:=b.odd (by omega);have plus:=b.plus (by omega);unfold root1 at odd plus
  have pay3:=b.third jl;unfold root2 root1 at pay3
  have lo:32≤τ:=by clear * - dv hi;omega
  subst y;have shortH:a+1≤t:=by clear * - bound tt;omega
  have pp:2≤a→1≤ i:=fun h=>pay h (by omega) (by omega)
  have weak:-1≤φ:=by clear * - pl;omega
  have ao:a%2=1:=by clear * - hard az;omega
  have minA:1≤a:=by clear * - ha ao;omega
  rw[hard,ao]
  clear * - lo hard tt dv shortH hn mn minA pp par st tip odd plus pay3 pl sz rz weak ao
  by_contra! no
  have unm:m≤0:=by clear * - no shortH tt weak lo hn;omega
  have offset:t≤a+7:=by clear * - no tt weak lo hn mn;omega
  have zlow:a+1+ρ-2*τ≤ -5:=by
   by_cases small:a≤4
   · clear * - lo hard small;omega
   have zz:=st (by omega) (by omega)
   clear * - small zz unm shortH lo hard;omega
  have ab:a≤16:=by clear * - tip zlow offset unm;omega
  have tw:2≤t:=by omega
  have hi:τ<96:=by
   by_contra! high
   have lo2:((a+1+ρ-2*τ+t)/2+t)/2≤ -18:=by clear * - high ab offset hard;omega
   have lo3:19≤(t-((a+1+ρ-2*τ+t)/2+t)/2)/2:=by clear * - high hard shortH minA;omega
   have ub:=pay3 (by omega) tw
   have ub2:18≤φ:=by clear * - lo2 lo3 ub;split_ifs at ub <;> omega
   clear * - high no ub2 hn mn tt shortH;omega
  have vals:τ=32∨τ=64:=by clear * - lo hi dv;omega
  rcases vals with tau|tau
  · have aa:a=1:=by clear * - hard tau ao ab tip zlow unm no pp weak tt mn minA;omega
    have rt:ρ=12:=by clear * - hard tau aa;omega
    have six:t=6:=by clear * - odd rz offset shortH aa tau rt;omega
    have ub:=pay3 (by clear * - six aa tau rt;omega) tw
    clear * - no ub six aa rt tau tt hn mn;split_ifs at ub <;> omega
  · have ha2:2≤a:=by clear * - hard minA tau;omega
    have u1:=pp ha2
    have of2:t≤a+4:=by clear * - no tt weak tau u1 mn;omega
    have ab2:a≤10:=by clear * - tip zlow of2 unm;omega
    have lo2:((a+1+ρ-2*τ+t)/2+t)/2≤ -13:=by clear * - tau ab2 of2 hard;omega
    have lo3:12≤(t-((a+1+ρ-2*τ+t)/2+t)/2)/2:=by clear * - tau hard shortH minA;omega
    have ub:=pay3 (by omega) tw
    have ub2:11≤φ:=by clear * - lo2 lo3 ub;split_ifs at ub <;> omega
    clear * - tau no ub2 u1 mn tt shortH;omega
 have weak:-1≤φ:=by clear * - pl;omega
 have py:0≤y:=by clear * - hy;omega
 have low:-4≤8*a+20*ρ-8*τ:=by clear * - hrd d;omega
 by_cases de2:8*a+20*ρ-8*τ= -4
 · have f1:=first de2
   by_cases hτ0:τ=0
   · subst τ; simp at hy pol ⊢; subst y
     by_cases ha7:a=7
     · have h5:=f1.1 rfl ha7; clear * - ha hn mn mh h5 ha7 de2 weak; omega
     · clear * - ha hn mn mh pol ha7 de2 weak; omega
   · rw[ite_eq_left (by omega:0<τ)] at hy; subst y
     have h32:32≤τ:=by clear * - ht dv hτ0; omega
     rcases pol with ⟨h0,_⟩|⟨_,pol|pol⟩
     · omega
     · clear * - ht ha hn mn mh pol h32 de2 weak; omega
     · clear * - ht ha hn mn mh pol h32 de2 weak; omega
 have low0:0≤8*a+20*ρ-8*τ:=by clear * - low de2; omega
 have pol1:a≤H+(8*a+20*ρ-8*τ)+12:=by clear * - low0 mh pol;omega
 clear * - ht ha hn mn mh py low0 pol1 weak;omega
theorem cFifteen62_2 {l:ℕ} {a H ρ τ y t φ i m:ℤ}
 (s:Site 2 l a H ρ τ y t φ i m) (dv:32∣τ) (jl:l=3):
 839773*(a%2)+(if 1≤a then 90138 else 0)≤500000*(8*a+20*ρ-8*τ)+102912*H-102912*a+1248479*y-25468*τ+50686*max 0 (τ-32)+1257*φ+8796*i+1691176*m:=by
 have ha:=s.ha;have ht:=s.ht;have tt:=s.intt;have hn:=s.nn;have mn:=s.mn
 have mh:=s.mid (by decide);obtain ⟨d,pol,pos,mi,tr,no4⟩:=s.d rfl;have hy:=s.node (by decide)
 have pay:=s.two rfl;have f:=s.fl (by omega);have az:=f.az (by omega);have sz:=f.sz (by omega);have rz:=f.rz (by omega);have pl:=f.u jl
 have weak:-1≤φ:=by clear * - pl;omega
 by_cases zero:8*a+20*ρ-8*τ=0
 · by_cases eq:τ=0
   · have aa:=(pos zero).2 eq
     have small:y=0:=by simp[eq] at hy;exact hy
     by_cases h0:H=0
     · clear * - aa hn mn eq zero small h0 tt pl;omega
     clear * - aa hn mn eq zero small h0 mh weak;omega
   have gt:0<τ:=by omega
   have sy:y=1:=by rw[ite_eq_left gt] at hy;exact hy
   have sm:=(pos zero).1 gt
   have h32:32≤τ:=by omega
   have hH:a+5≤H:=by clear * - zero sy sm tt dv az sz rz;omega
   have odd:a%2=1:=by clear * - az zero sy;omega
   have hi:=pay (by omega) (by omega) (by omega)
   have pos:1≤a:=by omega
   rw[ite_eq_left pos]
   clear * - odd hi hn mn hH sy h32 zero weak;omega
 have big:4≤8*a+20*ρ-8*τ:=by clear * - zero d;omega
 have py:0≤y:=by clear * - hy;omega
 by_cases hp:τ=0
 · clear * - hp hn mn big py mh pol weak ha tt;omega
 have sh:=s.double63 (by omega)
 clear * - ht hn mn big py mh sh weak ha hp dv hy tt;omega
theorem cFifteen62_3 {l:ℕ} {a H ρ τ y t φ i m:ℤ}
 (s:Site 3 l a H ρ τ y t φ i m) (_dv:32∣τ) (jl:l=3):
 839773*(a%2)≤500000*(8*a+20*ρ-8*τ)+102912*H-102912*a+1248479*y-25468*τ+50686*max 0 (τ-32)+1257*φ-3876864:=by
 have ha:=s.ha;have ht:=s.ht;have tt:=s.intt;have hn:=s.nn;have mn:=s.mn
 have mh:=s.mid (by decide);obtain ⟨d,sim,tr⟩:=s.tri rfl;have hy:=s.node (by decide)
 have f:=s.fl (by omega);have az:=f.az (by omega);have sz:=f.sz (by omega);have rz:=f.rz (by omega);have pl:=f.u jl
 grind -ring (liaSteps:=2500)

def mix15:Mix:=⟨500000,102912,-102912,64800,-25468,50686,1257⟩

theorem node15 {k l:ℕ} {a H ρ τ y t φ i m h:ℤ}
 (row:Site k l a H ρ τ y t φ i m) (cap:k≤3) (level:h=32) (dv:h∣τ) (jl:l=3):
 tall.den*(a%2)+tall.pen k a ≤
 mix15.eval (8*a+20*ρ-8*τ) H a y τ (max 0 (τ-h)) φ+tall.node k+(tall.i*i+tall.m*m)+1183679*y:=by
 subst h
 interval_cases k
 ·have c:=cFifteen62_0 row dv jl;simp[tall,mix15,Rate.pen,Rate.node,Mix.eval];omega
 ·have c:=cFifteen62_1 row dv jl;simp[tall,mix15,Rate.pen,Rate.node,Mix.eval];omega
 ·have c:=cFifteen62_2 row dv jl;simp[tall,mix15,Rate.pen,Rate.node,Mix.eval];omega
 ·have hi:=row.nn;have hm:=row.mn;have c:=cFifteen62_3 row dv jl;simp[tall,mix15,Rate.pen,Rate.node,Mix.eval];omega

theorem outside15 {l:ℕ} {a H ρ τ y t φ i m h:ℤ}
 (s:Site 4 l a H ρ τ y t φ i m) (level:h=32) (dv:h∣τ) (jl:l=3):
 tall.den*(a%2) ≤ mix15.eval (8*a+20*ρ-8*τ) H a y τ (max 0 (τ-h)) φ:=by
 have ha:=s.ha;have ht:=s.ht;have tt:=s.intt
 have mh:=s.mid (by decide);obtain ⟨⟨yl,yh⟩,yu,d,do0,pol,pos,mi,tr1,tr2⟩:=s.out rfl
 have f:=s.fl (by omega);have az:=f.az (by omega);have pl:=f.u jl
 have weak:-1≤φ:=by clear * - pl;omega
 have pole:=(s.ext62 rfl).2
 subst h
 simp only[mix15,tall,Mix.eval]
 by_cases zero:8*a+20*ρ-8*τ=0
 · have alt:a%2=0:=by clear * - az zero ht yu do0;omega
   have y0:y=0:=by clear * - az zero alt yl yh;omega
   have small:a≤H:=by clear * - zero mh pol y0;omega
   by_cases hτ0:τ=0
   · have aa:a=0:=by
      by_contra b
      have hp:=pole hτ0 (by omega)
      unfold B6407NativePlace.BetaExteriorPoleClass at hp
      clear * - zero hτ0 ha mh y0 hp b;omega
     by_cases same:H=0
     · clear * - same aa zero y0 tt pl hτ0;omega
     clear * - aa mh same weak zero alt y0 hτ0;omega
   have h32:32≤τ:=by clear * - ht dv hτ0;omega
   have sz:=f.sz (by omega);have rz:=f.rz (by omega)
   by_cases same:a=H
   · have lo:3≤a→False:=(s.extra rfl).2.2.2.1 zero same (by omega) (by omega) (by omega)
     have one:τ=32→a=2→False:=(s.extra rfl).2.2.2.2.1 zero same (by omega) (by omega)
     have big:96≤τ:=by
       clear * - h32 dv ha zero alt lo one
       have small:τ=32∨τ=64∨96≤τ:=by clear * - h32 dv;omega
       have al:a≤2:=by by_contra! e;exact lo e
       rcases small with e|e|e
       · subst τ;have na:a≠2:=one rfl;omega
       · subst τ;omega
       · exact e
     clear * - big zero alt y0 small weak;omega
   have hH:a+8≤H:=by clear * - zero dv alt small same tt y0 sz rz;omega
   clear * - h32 zero alt y0 hH weak;omega
 have big:4≤8*a+20*ρ-8*τ:=by clear * - d zero;omega
 clear * - mh ha ht yl yh pol big weak az tt dv yu
 by_cases h4:8*a+20*ρ-8*τ=4
 · by_cases small:τ=0 <;> omega
 omega

theorem cost15 {W A R H Y₀ S U C B n0 n1 v den E i m Yn:ℤ}
 (b:Bounds W A R H Y₀ S U C B) (narrow:3*Yn≤S+4550)
 (data:tall.den*den+tall.e*E ≤
 mix15.eval (8*A+20*R-8*(262144+U)) H A Y₀ (262144+U) C B+
 (tall.z*n0+tall.o*n1-tall.v*v)+(tall.i*i+tall.m*m)+1183679*Yn):
 Rate.paid tall 4011565 W n0 n1 v den E i m:=by
 obtain ⟨hm,hu,hy,he,hc,hn,hb,ha⟩:=b
 unfold Rate.paid
 simp only [mix15,Mix.eval] at data
 rcases ha with ha|ha<;>linarith only[hm,hu,hy,he,hc,hn,hb,data,ha,narrow]
end ProximityPrize.SubmissionBinaryLower.BetaDirect6430.J60
