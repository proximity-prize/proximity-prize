import ProximityPrize.SubmissionBinaryLower.BetaPolar63
import ProximityPrize.SubmissionBinaryLower.BetaDeep64
set_option linter.all false
set_option Elab.async false
namespace ProximityPrize.SubmissionBinaryLower.BetaDirect6430.J60
open B6407NativePlace.Jet60
set_option maxRecDepth 7000
set_option maxHeartbeats 3200000
private theorem shortFee2Q64 {a ρ τ y t φ r:ℤ} (big:8≤τ)
 (ha:0≤a) (ht:0≤t) (y0:0≤y) (y1:y≤1) (d:-12≤8*a+20*ρ-8*τ)
 (ff:fee64 r t (levelBudget64 a ρ τ y t)≤φ):
  -r-1≤φ∨2*φ≥t-r-2:=by
 have z:=show 0≤levelBudget64 a ρ τ y t by unfold levelBudget64;omega
 unfold fee64 at ff
 omega
private theorem highFee2Q64 {l:ℕ} {a H ρ τ y t φ:ℤ} (big:8≤τ)
 (ha:0≤a) (he:2*t=a+H+y) (hm:-1≤H) (y0:0≤y) (y1:y≤1) (d:-12≤8*a+20*ρ-8*τ)
 (law:Law64 l a H ρ τ y t φ) (jl:2≤l):
  a≥4*(2*τ-ρ-y) ∨ a-H-y≥2*(2*τ-ρ-y) ∨ 4*a≤8*a+20*ρ-8*τ+12*y ∨
  2*(3*a-2*t-2)≤8*a+20*ρ-8*τ+12*y ∨
  2*(4*a+3*y+4*ρ-2*t-2)≤8*a+20*ρ-8*τ+12*y ∨
  4*(4*τ-y-max 0 (-(a+y+ρ-2*τ))-1)≤8*a+20*ρ-8*τ+12*y:=by
 by_contra! n
 obtain ⟨na,nh,nl,nu,nv,nw⟩:=n
 have q:=law.cap jl na nh nl
 unfold levelBudget64 at q
 omega
theorem cu2x8hi_0 {l:ℕ} {a H ρ τ y t φ i m:ℤ}
 (s:Site 0 l a H ρ τ y t φ i m) (dv:8∣τ) (jl:l=2):
 818064*(a%2)≤474400*(8*a+20*ρ-8*τ)+383637*H-178837*a+414787*y-257462*τ+700000*φ+7132035+150352*i+910372*m:=by
 have ha:=s.ha;have ht:=s.ht;have tt:=s.intt;have hn:=s.nn;have mn:=s.mn
 have mh:=s.low (by decide)
 obtain ⟨d,pol⟩:=s.z rfl
 have hy:=s.node (by decide)
 have f:=s.fl (by omega)
 have pl:=f.r jl
 have weak:-1≤φ:=by clear * - pl;omega
 by_cases zero:τ=0
 · subst τ;grind -ring (liaSteps:=30000)
 have az:=f.az (by omega)
 have sz:=f.sz (by omega)
 have big:8≤τ:=by clear * - dv ht zero;omega
 rw[ite_eq_left (by omega:0<τ)] at hy
 rcases pol with ⟨z,_⟩|⟨_,pol⟩
 · omega
 have law:=s.law64 (by omega) (by omega)
 have ht0:0≤t:=by clear * - tt ha mh hy;omega
 have dd:-12≤8*a+20*ρ-8*τ:=by omega
 have py:0≤y:=by omega
 have yy:y≤1:=by omega
 have paid:=shortFee2Q64 (by omega) ha ht0 py yy dd (law.two jl)
 simp only [root1] at paid
 have hh:=highFee2Q64 (by omega) ha tt (by omega) py yy dd law (by omega)
 by_contra! no
 have ab:4*a≤8*a+20*ρ-8*τ+12*y ∨ 2*a≤2*(H-a)+8*a+20*ρ-8*τ+4+14*y:=by
  clear * - ha tt mh hn mn hy weak no hh big d pol
  omega
 clear * - ha tt mh hn mn hy weak no big d pol ab paid
 omega
theorem cu2x8hi_1 {l:ℕ} {a H ρ τ y t φ i m:ℤ}
 (s:Site 1 l a H ρ τ y t φ i m) (dv:8∣τ) (jl:l=2):
 818064*(a%2)≤474400*(8*a+20*ρ-8*τ)+383637*H-178837*a+414787*y-257462*τ+700000*φ+3528589+150352*i+910372*m:=by
 have ha:=s.ha;have ht:=s.ht;have tt:=s.intt;have hn:=s.nn;have mn:=s.mn
 have mh:=s.low (by decide)
 obtain ⟨d,pol,pos,first,tr⟩:=s.o rfl
 have pay:=s.one rfl
 have hy:=s.node (by decide)
 have f:=s.fl (by omega)
 have pl:=f.r jl
 have weak:-1≤φ:=by clear * - pl;omega
 by_cases zero:τ=0
 · subst τ;grind -ring (liaSteps:=30000)
 have az:=f.az (by omega)
 have sz:=f.sz (by omega)
 have big:8≤τ:=by clear * - dv ht zero;omega
 rw[ite_eq_left (by omega:0<τ)] at hy
 rcases pol with ⟨z,_⟩|⟨_,pol⟩
 · omega
 have law:=s.law64 (by omega) (by omega)
 have ht0:0≤t:=by clear * - tt ha mh hy;omega
 have dd:-12≤8*a+20*ρ-8*τ:=by omega
 have py:0≤y:=by omega
 have yy:y≤1:=by omega
 have paid:=shortFee2Q64 (by omega) ha ht0 py yy dd (law.two jl)
 simp only [root1] at paid
 have hh:=highFee2Q64 (by omega) ha tt (by omega) py yy dd law (by omega)
 by_contra! no
 have ab:4*a≤8*a+20*ρ-8*τ+12*y ∨ 2*a≤2*(H-a)+8*a+20*ρ-8*τ+4+14*y:=by
  clear * - ha tt mh hn mn hy weak no hh big d pol
  omega
 by_cases de:8*a+20*ρ-8*τ= -8
 · have hH:=(pos de).2
   have hard:=s.hard (by omega) (by omega) (by omega)
   have top:τ≤47:=by clear * - ha tt mh hn mn hy weak no ab paid hH de big;omega
   have vals:τ=8∨τ=16∨τ=24∨τ=32∨τ=40:=by clear * - top big dv;omega
   have he:=hard.second jl
   unfold root1 at he
   rcases vals with rfl|rfl|rfl|rfl|rfl
   · have am:a≤9:=by clear * - ha tt mh hn mn hy weak no ab paid hH de;omega
     have res:a%10=7:=by clear * - de az hy;omega
     have span:a=7:=by clear * - am ha res;omega
     clear * - span ha tt mh hn mn hy weak no ab paid hH de sz pl he pay
     rcases span with rfl;omega
   · have am:a≤2:=by clear * - ha tt mh hn mn hy weak no ab paid hH de;omega
     have res:a%10=5:=by clear * - de az hy;omega
     clear * - ha am res;omega
   · have am:a≤1:=by clear * - ha tt mh hn mn hy weak no ab paid hH de;omega
     have res:a%10=3:=by clear * - de az hy;omega
     clear * - ha am res;omega
   · have am:a≤0:=by clear * - ha tt mh hn mn hy weak no ab paid hH de;omega
     have res:a%10=1:=by clear * - de az hy;omega
     clear * - ha am res;omega
   · have am:a≤0:=by clear * - ha tt mh hn mn hy weak no ab paid hH de;omega
     have res:a%10=9:=by clear * - de az hy;omega
     clear * - ha am res;omega
 have ge8: -4≤8*a+20*ρ-8*τ:=by clear * - d de;omega
 by_cases de:8*a+20*ρ-8*τ= -4
 · have hH:=pol
   have top:τ≤15:=by clear * - ha tt mh hn mn hy weak no ab paid hH de big;omega
   have vals:τ=8:=by clear * - top big dv;omega
   rcases vals with rfl
   · have am:a≤7:=by clear * - ha tt mh hn mn hy weak no ab paid hH de;omega
     have res:a%10=0:=by clear * - de az hy;omega
     have span:a=0:=by clear * - am ha res;omega
     clear * - span ha tt mh hn mn hy weak no ab paid hH de sz pl pay
     rcases span with rfl;omega
 have ge12: 0≤8*a+20*ρ-8*τ:=by clear * - ge8 de;omega
 clear * - ha tt mh hn mn hy weak no big ge12 pol ab paid
 omega
theorem cu2x8hi_2 {l:ℕ} {a H ρ τ y t φ i m:ℤ}
 (s:Site 2 l a H ρ τ y t φ i m) (dv:8∣τ) (jl:l=2):
 818064*(a%2)+(if 1≤a then 72489 else 0)≤474400*(8*a+20*ρ-8*τ)+383637*H-178837*a+414787*y-257462*τ+700000*φ+150352*i+910372*m:=by
 have ha:=s.ha;have ht:=s.ht;have tt:=s.intt;have hn:=s.nn;have mn:=s.mn
 have mh:=s.mid (by decide)
 obtain ⟨d,pol,pos,tr1,tr2,tr3⟩:=s.d rfl
 have pay:=s.two rfl
 have hy:=s.node (by decide)
 have f:=s.fl (by omega)
 have pl:=f.r jl
 have weak:-1≤φ:=by clear * - pl;omega
 have az:=f.az (by omega)
 have sz:=f.sz (by omega)
 by_cases zero:τ=0
 · subst τ;grind -ring (liaSteps:=30000)
 have az:=f.az (by omega)
 have sz:=f.sz (by omega)

 have big:8≤τ:=by clear * - dv ht zero;omega
 rw[ite_eq_left (by omega:0<τ)] at hy
 rcases pol with ⟨z,_⟩|⟨_,pol⟩
 · omega
 have law:=s.law64 (by omega) (by omega)
 have ht0:0≤t:=by clear * - tt ha mh hy;omega
 have dd:-12≤8*a+20*ρ-8*τ:=by omega
 have py:0≤y:=by omega
 have yy:y≤1:=by omega
 have paid:=shortFee2Q64 (by omega) ha ht0 py yy dd (law.two jl)
 simp only [root1] at paid
 have hh:=highFee2Q64 (by omega) ha tt (by omega) py yy dd law (by omega)
 by_contra! no
 have ab:4*a≤8*a+20*ρ-8*τ+12*y ∨ 2*a≤2*(H-a)+8*a+20*ρ-8*τ+4+14*y:=by
  clear * - ha tt mh hn mn hy weak no hh big d pol
  omega
 by_cases de:8*a+20*ρ-8*τ= 0
 · have hH:=(pos de).1 (by omega)
   have hard:=s.hard (by omega) (by omega) (by omega)
   have top:τ≤39:=by clear * - ha tt mh hn mn hy weak no ab paid hH de big;omega
   have vals:τ=8∨τ=16∨τ=24∨τ=32:=by clear * - top big dv;omega
   have he:=hard.second jl
   unfold root1 at he
   rcases vals with rfl|rfl|rfl|rfl
   · have am:a≤11:=by clear * - ha tt mh hn mn hy weak no ab paid hH de;omega
     have res:a%10=3:=by clear * - de az hy;omega
     have span:a=3:=by clear * - am ha res;omega
     clear * - span ha tt mh hn mn hy weak no ab paid hH de sz pl he pay
     rcases span with rfl;omega
   · have am:a≤14:=by clear * - ha tt mh hn mn hy weak no ab paid hH de;omega
     have res:a%10=1:=by clear * - de az hy;omega
     have span:a=1∨a=11:=by clear * - am ha res;omega
     clear * - span ha tt mh hn mn hy weak no ab paid hH de sz pl he pay
     rcases span with rfl|rfl <;> omega
   · have am:a≤0:=by clear * - ha tt mh hn mn hy weak no ab paid hH de;omega
     have res:a%10=9:=by clear * - de az hy;omega
     clear * - ha am res;omega
   · have am:a≤0:=by clear * - ha tt mh hn mn hy weak no ab paid hH de;omega
     have res:a%10=7:=by clear * - de az hy;omega
     clear * - ha am res;omega
 have ge16: 4≤8*a+20*ρ-8*τ:=by clear * - d de;omega
 by_cases de:8*a+20*ρ-8*τ= 4
 · have hH:=pol
   have top:τ≤15:=by clear * - ha tt mh hn mn hy weak no ab paid hH de big;omega
   have vals:τ=8:=by clear * - top big dv;omega
   rcases vals with rfl
   · have am:a≤4:=by clear * - ha tt mh hn mn hy weak no ab paid hH de;omega
     have res:a%10=6:=by clear * - de az hy;omega
     clear * - ha am res;omega
 have ge20: 8≤8*a+20*ρ-8*τ:=by clear * - ge16 de;omega
 clear * - ha tt mh hn mn hy weak no big ge20 pol ab paid
 omega
theorem cu2x8hi_3 {l:ℕ} {a H ρ τ y t φ i m:ℤ}
 (s:Site 3 l a H ρ τ y t φ i m) (dv:8∣τ) (jl:l=2):
 818064*(a%2)≤474400*(8*a+20*ρ-8*τ)+383637*H-178837*a+414787*y-257462*τ+700000*φ-3865897:=by
 have ha:=s.ha;have ht:=s.ht;have tt:=s.intt;have hn:=s.nn;have mn:=s.mn
 have mh:=s.mid (by decide)
 obtain ⟨d,sim,tr⟩:=s.tri rfl
 have hy:=s.node (by decide)
 have f:=s.fl (by omega)
 have pl:=f.r jl
 have weak:-1≤φ:=by clear * - pl;omega
 by_cases zero:τ=0
 · subst τ;grind -ring (liaSteps:=30000)
 have big:8≤τ:=by clear * - dv ht zero;omega
 rw[ite_eq_left (by omega:0<τ)] at hy
 have pol:=sim
 have law:=s.law64 (by omega) (by omega)
 have ht0:0≤t:=by clear * - tt ha mh hy;omega
 have dd:-12≤8*a+20*ρ-8*τ:=by omega
 have py:0≤y:=by omega
 have yy:y≤1:=by omega
 have paid:=shortFee2Q64 (by omega) ha ht0 py yy dd (law.two jl)
 simp only [root1] at paid
 have hh:=highFee2Q64 (by omega) ha tt (by omega) py yy dd law (by omega)
 by_contra! no
 have ab:4*a≤8*a+20*ρ-8*τ+12*y ∨ 2*a≤2*(H-a)+8*a+20*ρ-8*τ+4+14*y:=by
  clear * - ha tt mh hn mn hy weak no hh big d pol
  omega
 clear * - ha tt mh hn mn hy weak no big d pol ab paid
 omega
theorem cu2x8hi_4 {l:ℕ} {a H ρ τ y t φ i m:ℤ}
 (s:Site 4 l a H ρ τ y t φ i m) (dv:8∣τ) (jl:l=2):
 818064*(a%2)≤474400*(8*a+20*ρ-8*τ)+383637*H-178837*a+414787*y-257462*τ+700000*φ:=by
 have ha:=s.ha;have ht:=s.ht;have tt:=s.intt;have hn:=s.nn;have mn:=s.mn
 have mh:=s.mid (by decide)
 obtain ⟨⟨yl,yh⟩,yu,d,do0,pol,pos,mi,tr1,tr2⟩:=s.out rfl
 have f:=s.fl (by omega)
 have pl:=f.r jl
 have weak:-1≤φ:=by clear * - pl;omega
 by_cases zero:τ=0
 · subst τ
   have az:=f.az (by omega)
   have sz:=f.sz (by omega)
   have eq0:8*a+20*ρ=0→a=0:=by intro de;apply (s.extra rfl).2.2.1 _ rfl;omega
   by_cases small:8*a+20*ρ=0
   · have:=eq0 small
     clear * - pl tt small this mh yl yh az sz
     omega
   have large:4≤8*a+20*ρ:=by clear * - d small;omega
   by_cases eq:8*a+20*ρ=4
   · have res:a%5=3:=by clear * - eq;omega
     clear * - ha mh yl yh weak eq pol az sz tt res
     by_cases sm:a=3<;>omega
   have more:8≤8*a+20*ρ:=by clear * - large eq;omega
   clear * - ha mh yl yh weak more pol tt
   omega
 have az:=f.az (by omega)
 have sz:=f.sz (by omega)
 have extra:=s.extra rfl
 have big:8≤τ:=by clear * - dv ht zero;omega
 have hy:=yu (by omega)
 have law:=s.law64 (by omega) (by omega)
 have ht0:0≤t:=by clear * - tt ha mh hy;omega
 have dd:-12≤8*a+20*ρ-8*τ:=by omega
 have py:0≤y:=by omega
 have yy:y≤1:=by omega
 have paid:=shortFee2Q64 (by omega) ha ht0 py yy dd (law.two jl)
 simp only [root1] at paid
 have hh:=highFee2Q64 (by omega) ha tt (by omega) py yy dd law (by omega)
 by_contra! no
 have ab:4*a≤8*a+20*ρ-8*τ+12*y ∨ 2*a≤2*(H-a)+8*a+20*ρ-8*τ+4+14*y:=by
  clear * - ha tt mh hn mn hy weak no hh big d pol
  omega
 by_cases de:8*a+20*ρ-8*τ= 0
 · have hH:=(pos (by omega) de).1
   have top:τ≤71:=by clear * - ha tt mh hn mn hy weak no ab paid hH de big;omega
   have vals:τ=8∨τ=16∨τ=24∨τ=32∨τ=40∨τ=48∨τ=56∨τ=64:=by clear * - top big dv;omega
   rcases vals with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
   · have am:a≤7:=by clear * - ha tt mh hn mn hy weak no ab paid hH de;omega
     have res:a%10=8:=by clear * - de az hy;omega
     clear * - ha am res;omega
   · have am:a≤2:=by clear * - ha tt mh hn mn hy weak no ab paid hH de;omega
     have res:a%10=6:=by clear * - de az hy;omega
     clear * - ha am res;omega
   · have am:a≤2:=by clear * - ha tt mh hn mn hy weak no ab paid hH de;omega
     have res:a%10=4:=by clear * - de az hy;omega
     clear * - ha am res;omega
   · have am:a≤2:=by clear * - ha tt mh hn mn hy weak no ab paid hH de;omega
     have res:a%10=2:=by clear * - de az hy;omega
     have span:a=2:=by clear * - am ha res;omega
     clear * - span ha tt mh hn mn hy weak no ab paid hH de sz pl
     rcases span with rfl;omega
   · have am:a≤2:=by clear * - ha tt mh hn mn hy weak no ab paid hH de;omega
     have res:a%10=0:=by clear * - de az hy;omega
     have span:a=0:=by clear * - am ha res;omega
     clear * - span ha tt mh hn mn hy weak no ab paid hH de sz pl
     rcases span with rfl;omega
   · have am:a≤1:=by clear * - ha tt mh hn mn hy weak no ab paid hH de;omega
     have res:a%10=8:=by clear * - de az hy;omega
     clear * - ha am res;omega
   · have am:a≤0:=by clear * - ha tt mh hn mn hy weak no ab paid hH de;omega
     have res:a%10=6:=by clear * - de az hy;omega
     clear * - ha am res;omega
   · have am:a≤0:=by clear * - ha tt mh hn mn hy weak no ab paid hH de;omega
     have res:a%10=4:=by clear * - de az hy;omega
     clear * - ha am res;omega
 have ge16: 4≤8*a+20*ρ-8*τ:=by clear * - d de;omega
 clear * - ha tt mh hn mn hy weak no big ge16 pol ab paid
 omega
theorem certu2x8hi {h:ℤ} {l:ℕ} (level:8∣h) (jl:l=2):
 Check ⟨474400,383637,-178837,414787,-257462,0,700000⟩ tall h l:=by
 intro k a H ρ τ y t φ i m row dv
 have hi:=row.nn;have hm:=row.mn;have cap:=row.kind
 have dw:=dvd_trans level dv
 interval_cases k
 ·have c:=cu2x8hi_0 row dw jl;simp [tall,Rate.pen,Rate.node,Mix.eval];omega
 ·have c:=cu2x8hi_1 row dw jl;simp [tall,Rate.pen,Rate.node,Mix.eval];omega
 ·have c:=cu2x8hi_2 row dw jl;simp [tall,Rate.pen,Rate.node,Mix.eval];omega
 ·have c:=cu2x8hi_3 row dw jl;simp [tall,Rate.pen,Rate.node,Mix.eval];omega
 ·have c:=cu2x8hi_4 row dw jl;simp [tall,Rate.pen,Rate.node,Mix.eval];omega
theorem payu2x8hi {W A R H Y₀ S U C B n0 n1 v den E i m h:ℤ} {l:ℕ}
 (b:Bounds W A R H Y₀ S U C B)
 (invoice:∀ (p:Mix) (r:Rate),Check p r h l→
    r.total (p.eval (8*A+20*R-8*(262144+U)) H A Y₀ (262144+U) C B) n0 n1 v den E i m)
 (level:8∣h) (jl:l=2):
 Rate.paid tall 4033966 W n0 n1 v den E i m:=by
 have data:=invoice _ _ (certu2x8hi level jl)
 obtain ⟨hm,hu,hy,he,hc,hn,hb,ha⟩:=b
 unfold Rate.paid;simp only[Rate.total,Mix.eval] at data
 rcases ha with ha|ha<;>linarith only[hm,hu,hy,he,hc,hn,hb,data,ha]
end ProximityPrize.SubmissionBinaryLower.BetaDirect6430.J60
