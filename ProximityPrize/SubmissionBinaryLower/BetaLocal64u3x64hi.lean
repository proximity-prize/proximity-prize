import ProximityPrize.SubmissionBinaryLower.BetaPolar63
import ProximityPrize.SubmissionBinaryLower.BetaDeep64
set_option Elab.async false
namespace ProximityPrize.SubmissionBinaryLower.BetaDirect6430.J60
open B6407NativePlace.Jet60
set_option maxRecDepth 7000
set_option maxHeartbeats 3200000
private theorem shortFee3Q64 {a ρ τ y t φ r:ℤ} (big:8≤τ)
 (ha:0≤a) (ht:0≤t) (y0:0≤y) (y1:y≤1) (d:-12≤8*a+20*ρ-8*τ)
 (ff:fee64 r t (levelBudget64 a ρ τ y t)≤φ):
  -r-1≤φ∨2*φ≥t-r-2:=by
 have z:=show 0≤levelBudget64 a ρ τ y t by unfold levelBudget64;omega
 unfold fee64 at ff
 omega
private theorem highFee3Q64 {l:ℕ} {a H ρ τ y t φ:ℤ} (big:8≤τ)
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
theorem cu3x64hi_0 {l:ℕ} {a H ρ τ y t φ i m:ℤ}
 (s:Site 0 l a H ρ τ y t φ i m) (dv:64∣τ) (jl:l=3):
 819148*(a%2)≤500000*(8*a+20*ρ-8*τ)+140222*H-140222*a+453259*y-40278*τ+265629*φ+7141486+149236*i+911578*m:=by
 have ha:=s.ha;have ht:=s.ht;have tt:=s.intt;have hn:=s.nn;have mn:=s.mn
 have mh:=s.low (by decide)
 obtain ⟨d,pol⟩:=s.z rfl
 have hy:=s.node (by decide)
 have f:=s.fl (by omega)
 have pl:=f.u jl
 have weak:-1≤φ:=by clear * - pl;omega
 by_cases zero:τ=0
 · subst τ;grind -ring (liaSteps:=30000)
 have az:=f.az (by omega)
 have sz:=f.sz (by omega)
 have rz:=f.rz (by omega)
 have big:64≤τ:=by clear * - dv ht zero;omega
 rw[ite_eq_left (by omega:0<τ)] at hy
 rcases pol with ⟨z,_⟩|⟨_,pol⟩
 · omega
 have law:=s.law64 (by omega) (by omega)
 have ht0:0≤t:=by clear * - tt ha mh hy;omega
 have dd:-12≤8*a+20*ρ-8*τ:=by omega
 have py:0≤y:=by omega
 have yy:y≤1:=by omega
 have paid:=shortFee3Q64 (by omega) ha ht0 py yy dd (law.three jl)
 simp only [root2,root1] at paid
 have hh:=highFee3Q64 (by omega) ha tt (by omega) py yy dd law (by omega)
 by_contra! no
 have ab:4*a≤8*a+20*ρ-8*τ+12*y ∨ 2*a≤2*(H-a)+8*a+20*ρ-8*τ+4+14*y:=by
  clear * - ha tt mh hn mn hy weak no hh big d pol
  omega
 clear * - ha tt mh hn mn hy weak no big d pol ab paid
 omega
theorem cu3x64hi_1 {l:ℕ} {a H ρ τ y t φ i m:ℤ}
 (s:Site 1 l a H ρ τ y t φ i m) (dv:64∣τ) (jl:l=3):
 819148*(a%2)≤500000*(8*a+20*ρ-8*τ)+140222*H-140222*a+453259*y-40278*τ+265629*φ+3533265+149236*i+911578*m:=by
 have ha:=s.ha;have ht:=s.ht;have tt:=s.intt;have hn:=s.nn;have mn:=s.mn
 have mh:=s.low (by decide)
 obtain ⟨d,pol,pos,first,tr⟩:=s.o rfl
 have pay:=s.one rfl
 have hy:=s.node (by decide)
 have f:=s.fl (by omega)
 have pl:=f.u jl
 have weak:-1≤φ:=by clear * - pl;omega
 by_cases zero:τ=0
 · subst τ;grind -ring (liaSteps:=30000)
 have az:=f.az (by omega)
 have sz:=f.sz (by omega)
 have rz:=f.rz (by omega)
 have big:64≤τ:=by clear * - dv ht zero;omega
 rw[ite_eq_left (by omega:0<τ)] at hy
 rcases pol with ⟨z,_⟩|⟨_,pol⟩
 · omega
 have law:=s.law64 (by omega) (by omega)
 have ht0:0≤t:=by clear * - tt ha mh hy;omega
 have dd:-12≤8*a+20*ρ-8*τ:=by omega
 have py:0≤y:=by omega
 have yy:y≤1:=by omega
 have paid:=shortFee3Q64 (by omega) ha ht0 py yy dd (law.three jl)
 simp only [root2,root1] at paid
 have hh:=highFee3Q64 (by omega) ha tt (by omega) py yy dd law (by omega)
 by_contra! no
 have ab:4*a≤8*a+20*ρ-8*τ+12*y ∨ 2*a≤2*(H-a)+8*a+20*ρ-8*τ+4+14*y:=by
  clear * - ha tt mh hn mn hy weak no hh big d pol
  omega
 by_cases de:8*a+20*ρ-8*τ= -8
 · have hH:=(pos de).2
   have hard:=s.hard (by omega) (by omega) (by omega)
   have st:2≤a→3≤t→3*t+(a+y+ρ-2*τ)≤4:=by
    intro aa th
    by_contra! n
    apply law.stop3 (by omega) (by clear * - de aa big hy;omega) (by clear * - de aa big hy hH;omega)
       (by clear * - de aa hy;omega) (by clear * - de hy;omega) _ th (by unfold root1;clear * - n az sz;omega)
    unfold levelBudget64
    clear * - de aa th big hy
    omega
   have top:τ≤447:=by clear * - ha tt mh hn mn hy weak no ab paid hH de st big;omega
   have vals:τ=64∨τ=128∨τ=192∨τ=256∨τ=320∨τ=384:=by clear * - top big dv;omega
   have he:=hard.third jl
   unfold root2 root1 at he
   have odd:=hard.odd (by omega)
   unfold root1 at odd
   rcases vals with rfl|rfl|rfl|rfl|rfl|rfl
   · have am:a≤21:=by clear * - ha tt mh hn mn hy weak no ab paid hH de st;omega
     have res:a%10=3:=by clear * - de az hy;omega
     have span:a=3∨a=13:=by clear * - am ha res;omega
     clear * - span ha tt mh hn mn hy weak no ab paid hH de st sz pl odd he pay rz
     rcases span with rfl|rfl <;> omega
   · have am:35≤a∧a≤42:=by clear * - ha tt mh hn mn hy weak no ab paid hH de st;omega
     have res:a%10=7:=by clear * - de az hy;omega
     have span:a=37:=by clear * - am res;omega
     clear * - span ha tt mh hn mn hy weak no ab paid hH de st sz pl odd he pay rz
     rcases span with rfl;omega
   · have am:56≤a∧a≤62:=by clear * - ha tt mh hn mn hy weak no ab paid hH de st;omega
     have res:a%10=1:=by clear * - de az hy;omega
     have span:a=61:=by clear * - am res;omega
     have stop: t≤90:=by
       by_cases yes:3≤t
       · have h:=st (by omega) yes
         clear * - h span de hy sz
         omega
       omega
     have tip:=hard.tip (by omega) (by omega)
       (by clear * - span stop;omega) (by clear * - span hy de;omega)
     clear * - tip span ha tt mh hn mn hy weak no ab paid hH de st sz pl odd he pay rz
     rcases span with rfl;omega
   · have am:77≤a∧a≤82:=by clear * - ha tt mh hn mn hy weak no ab paid hH de st;omega
     have res:a%10=5:=by clear * - de az hy;omega
     clear * - am res;omega
   · have am:99≤a∧a≤102:=by clear * - ha tt mh hn mn hy weak no ab paid hH de st;omega
     have res:a%10=9:=by clear * - de az hy;omega
     have span:a=99:=by clear * - am res;omega
     clear * - span ha tt mh hn mn hy weak no ab paid hH de st sz pl odd he pay rz
     rcases span with rfl;omega
   · have am:120≤a∧a≤122:=by clear * - ha tt mh hn mn hy weak no ab paid hH de st;omega
     have res:a%10=3:=by clear * - de az hy;omega
     clear * - am res;omega
 have ge8: -4≤8*a+20*ρ-8*τ:=by clear * - d de;omega
 clear * - ha tt mh hn mn hy weak no big ge8 pol ab paid
 omega
theorem cu3x64hi_2 {l:ℕ} {a H ρ τ y t φ i m:ℤ}
 (s:Site 2 l a H ρ τ y t φ i m) (dv:64∣τ) (jl:l=3):
 819148*(a%2)+(if 1≤a then 72584 else 0)≤500000*(8*a+20*ρ-8*τ)+140222*H-140222*a+453259*y-40278*τ+265629*φ+149236*i+911578*m:=by
 have ha:=s.ha;have ht:=s.ht;have tt:=s.intt;have hn:=s.nn;have mn:=s.mn
 have mh:=s.mid (by decide)
 obtain ⟨d,pol,pos,tr1,tr2,tr3⟩:=s.d rfl
 have pay:=s.two rfl
 have hy:=s.node (by decide)
 have f:=s.fl (by omega)
 have pl:=f.u jl
 have weak:-1≤φ:=by clear * - pl;omega
 by_cases zero:τ=0
 · subst τ;grind -ring (liaSteps:=30000)
 have az:=f.az (by omega)
 have sz:=f.sz (by omega)
 have rz:=f.rz (by omega)
 have big:64≤τ:=by clear * - dv ht zero;omega
 rw[ite_eq_left (by omega:0<τ)] at hy
 rcases pol with ⟨z,_⟩|⟨_,pol⟩
 · omega
 have law:=s.law64 (by omega) (by omega)
 have ht0:0≤t:=by clear * - tt ha mh hy;omega
 have dd:-12≤8*a+20*ρ-8*τ:=by omega
 have py:0≤y:=by omega
 have yy:y≤1:=by omega
 have paid:=shortFee3Q64 (by omega) ha ht0 py yy dd (law.three jl)
 simp only [root2,root1] at paid
 have hh:=highFee3Q64 (by omega) ha tt (by omega) py yy dd law (by omega)
 by_contra! no
 have ab:4*a≤8*a+20*ρ-8*τ+12*y ∨ 2*a≤2*(H-a)+8*a+20*ρ-8*τ+4+14*y:=by
  clear * - ha tt mh hn mn hy weak no hh big d pol
  omega
 by_cases de:8*a+20*ρ-8*τ= 0
 · have hH:=(pos de).1 (by omega)
   have hard:=s.hard (by omega) (by omega) (by omega)
   have st:2≤a→3≤t→3*t+(a+y+ρ-2*τ)≤4:=by
    intro aa th
    have q:=hard.plus (by omega) aa th
    unfold root1 at q
    clear * - q aa az sz
    omega
   have charge : a = 0 ∨ 1 ≤ i := by
     by_cases z:a=0
     · exact Or.inl z
     exact Or.inr (pay (by omega) (by omega) (by omega))
   have top:τ≤447:=by
     clear * - ha tt mh hn mn hy weak no ab paid hH de st big charge
     rcases charge with z|credit
     · subst a;omega
     omega
   have vals:τ=64∨τ=128∨τ=192∨τ=256∨τ=320∨τ=384:=by clear * - top big dv;omega
   have he:=hard.third jl
   unfold root2 root1 at he
   have odd:=hard.odd (by omega)
   unfold root1 at odd
   rcases vals with rfl|rfl|rfl|rfl|rfl|rfl
   · have am:15≤a∧a≤23:=by clear * - ha tt mh hn mn hy weak no ab paid hH de st;omega
     have res:a%10=9:=by clear * - de az hy;omega
     have span:a=19:=by clear * - am res;omega
     clear * - span ha tt mh hn mn hy weak no ab paid hH de st sz pl odd he pay rz
     rcases span with rfl;omega
   · have am:36≤a∧a≤43:=by clear * - ha tt mh hn mn hy weak no ab paid hH de st;omega
     have res:a%10=3:=by clear * - de az hy;omega
     have span:a=43:=by clear * - am res;omega
     clear * - span ha tt mh hn mn hy weak no ab paid hH de st sz pl odd he pay rz
     rcases span with rfl;omega
   · have am:57≤a∧a≤63:=by clear * - ha tt mh hn mn hy weak no ab paid hH de st;omega
     have res:a%10=7:=by clear * - de az hy;omega
     have span:a=57:=by clear * - am res;omega
     clear * - span ha tt mh hn mn hy weak no ab paid hH de st sz pl odd he pay rz
     rcases span with rfl;omega
   · have am:78≤a∧a≤83:=by clear * - ha tt mh hn mn hy weak no ab paid hH de st;omega
     have res:a%10=1:=by clear * - de az hy;omega
     have span:a=81:=by clear * - am res;omega
     clear * - span ha tt mh hn mn hy weak no ab paid hH de st sz pl odd he pay rz
     rcases span with rfl;omega
   · have am:100≤a∧a≤103:=by clear * - ha tt mh hn mn hy weak no ab paid hH de st;omega
     have res:a%10=5:=by clear * - de az hy;omega
     clear * - am res;omega
   · have am:121≤a∧a≤123:=by clear * - ha tt mh hn mn hy weak no ab paid hH de st;omega
     have res:a%10=9:=by clear * - de az hy;omega
     clear * - am res;omega
 have ge16: 4≤8*a+20*ρ-8*τ:=by clear * - d de;omega
 clear * - ha tt mh hn mn hy weak no big ge16 pol ab paid
 omega
theorem cu3x64hi_3 {l:ℕ} {a H ρ τ y t φ i m:ℤ}
 (s:Site 3 l a H ρ τ y t φ i m) (dv:64∣τ) (jl:l=3):
 819148*(a%2)≤500000*(8*a+20*ρ-8*τ)+140222*H-140222*a+453259*y-40278*τ+265629*φ-3873808:=by
 have ha:=s.ha;have ht:=s.ht;have tt:=s.intt;have hn:=s.nn;have mn:=s.mn
 have mh:=s.mid (by decide)
 obtain ⟨d,sim,tr⟩:=s.tri rfl
 have hy:=s.node (by decide)
 have f:=s.fl (by omega)
 have pl:=f.u jl
 have weak:-1≤φ:=by clear * - pl;omega
 by_cases zero:τ=0
 · subst τ;grind -ring (liaSteps:=30000)
 have big:64≤τ:=by clear * - dv ht zero;omega
 rw[ite_eq_left (by omega:0<τ)] at hy
 have pol:=sim
 have law:=s.law64 (by omega) (by omega)
 have ht0:0≤t:=by clear * - tt ha mh hy;omega
 have dd:-12≤8*a+20*ρ-8*τ:=by omega
 have py:0≤y:=by omega
 have yy:y≤1:=by omega
 have paid:=shortFee3Q64 (by omega) ha ht0 py yy dd (law.three jl)
 simp only [root2,root1] at paid
 have hh:=highFee3Q64 (by omega) ha tt (by omega) py yy dd law (by omega)
 by_contra! no
 have ab:4*a≤8*a+20*ρ-8*τ+12*y ∨ 2*a≤2*(H-a)+8*a+20*ρ-8*τ+4+14*y:=by
  clear * - ha tt mh hn mn hy weak no hh big d pol
  omega
 clear * - ha tt mh hn mn hy weak no big d pol ab paid
 omega
theorem cu3x64hi_4 {l:ℕ} {a H ρ τ y t φ i m:ℤ}
 (s:Site 4 l a H ρ τ y t φ i m) (dv:64∣τ) (jl:l=3):
 819148*(a%2)≤500000*(8*a+20*ρ-8*τ)+140222*H-140222*a+453259*y-40278*τ+265629*φ:=by
 have ha:=s.ha;have ht:=s.ht;have tt:=s.intt;have hn:=s.nn;have mn:=s.mn
 have mh:=s.mid (by decide)
 obtain ⟨⟨yl,yh⟩,yu,d,do0,pol,pos,mi,tr1,tr2⟩:=s.out rfl
 obtain ⟨_,_,ext0,ext1,ext2,_⟩:=s.extra rfl
 have f:=s.fl (by omega)
 have pl:=f.u jl
 have weak:-1≤φ:=by clear * - pl;omega
 by_cases zero:τ=0
 · subst τ;grind -ring (liaSteps:=30000)
 have az:=f.az (by omega)
 have sz:=f.sz (by omega)
 have rz:=f.rz (by omega)
 have extra:=s.extra rfl
 have big:64≤τ:=by clear * - dv ht zero;omega
 have hy:=yu (by omega)
 have law:=s.law64 (by omega) (by omega)
 have ht0:0≤t:=by clear * - tt ha mh hy;omega
 have dd:-12≤8*a+20*ρ-8*τ:=by omega
 have py:0≤y:=by omega
 have yy:y≤1:=by omega
 have paid:=shortFee3Q64 (by omega) ha ht0 py yy dd (law.three jl)
 simp only [root2,root1] at paid
 have hh:=highFee3Q64 (by omega) ha tt (by omega) py yy dd law (by omega)
 by_contra! no
 have ab:4*a≤8*a+20*ρ-8*τ+12*y ∨ 2*a≤2*(H-a)+8*a+20*ρ-8*τ+4+14*y:=by
  clear * - ha tt mh hn mn hy weak no hh big d pol
  omega
 by_cases de:8*a+20*ρ-8*τ= 0
 · have hH:=(pos (by omega) de).1
   have st:2≤a→3≤t→3*t+(a+y+ρ-2*τ)≤4:=by
    intro aa th
    by_contra! n
    apply law.stop3 (by omega) (by clear * - de aa big hy;omega) (by clear * - de aa big hy hH;omega)
       (by clear * - de aa hy;omega) (by clear * - de hy;omega) _ th (by unfold root1;clear * - n az sz;omega)
    unfold levelBudget64
    clear * - de aa th big hy
    omega
   have top:τ≤383:=by clear * - ha tt mh hn mn hy weak no ab paid hH de st big;omega
   have vals:τ=64∨τ=128∨τ=192∨τ=256∨τ=320:=by clear * - top big dv;omega
   rcases vals with rfl|rfl|rfl|rfl|rfl
   · have am:a≤21:=by clear * - ha tt mh hn mn hy weak no ab paid hH de st;omega
     have res:a%10=4:=by clear * - de az hy;omega
     have span:a=4∨a=14:=by clear * - am ha res;omega
     clear * - span ha tt mh hn mn hy weak no ab paid hH de st sz pl rz
     rcases span with rfl|rfl <;> omega
   · have am:36≤a∧a≤41:=by clear * - ha tt mh hn mn hy weak no ab paid hH de st;omega
     have res:a%10=8:=by clear * - de az hy;omega
     have span:a=38:=by clear * - am res;omega
     clear * - span ha tt mh hn mn hy weak no ab paid hH de st sz pl rz
     rcases span with rfl;omega
   · have am:57≤a∧a≤61:=by clear * - ha tt mh hn mn hy weak no ab paid hH de st;omega
     have res:a%10=2:=by clear * - de az hy;omega
     clear * - am res;omega
   · have am:79≤a∧a≤81:=by clear * - ha tt mh hn mn hy weak no ab paid hH de st;omega
     have res:a%10=6:=by clear * - de az hy;omega
     clear * - am res;omega
   · have am:100≤a∧a≤101:=by clear * - ha tt mh hn mn hy weak no ab paid hH de st;omega
     have res:a%10=0:=by clear * - de az hy;omega
     have span:a=100:=by clear * - am res;omega
     clear * - span ha tt mh hn mn hy weak no ab paid hH de st sz pl rz
     rcases span with rfl;omega
 have ge16: 4≤8*a+20*ρ-8*τ:=by clear * - d de;omega
 clear * - ha tt mh hn mn hy weak no big ge16 pol ab paid
 omega
theorem certu3x64hi {h:ℤ} {l:ℕ} (level:64∣h) (jl:l=3):
 Check ⟨500000,140222,-140222,453259,-40278,0,265629⟩ tall h l:=by
 intro k a H ρ τ y t φ i m row dv
 have hi:=row.nn;have hm:=row.mn;have cap:=row.kind
 have dw:=dvd_trans level dv
 interval_cases k
 ·have c:=cu3x64hi_0 row dw jl;simp [tall,Rate.pen,Rate.node,Mix.eval];omega
 ·have c:=cu3x64hi_1 row dw jl;simp [tall,Rate.pen,Rate.node,Mix.eval];omega
 ·have c:=cu3x64hi_2 row dw jl;simp [tall,Rate.pen,Rate.node,Mix.eval];omega
 ·have c:=cu3x64hi_3 row dw jl;simp [tall,Rate.pen,Rate.node,Mix.eval];omega
 ·have c:=cu3x64hi_4 row dw jl;simp [tall,Rate.pen,Rate.node,Mix.eval];omega
theorem payu3x64hi {W A R H Y₀ S U C B n0 n1 v den E i m h:ℤ} {l:ℕ}
 (b:Bounds W A R H Y₀ S U C B)
 (invoice:∀ (p:Mix) (r:Rate),Check p r h l→
    r.total (p.eval (8*A+20*R-8*(262144+U)) H A Y₀ (262144+U) C B) n0 n1 v den E i m)
 (level:64∣h) (jl:l=3):
 Rate.paid tall 4039761 W n0 n1 v den E i m:=by
 have data:=invoice _ _ (certu3x64hi level jl)
 obtain ⟨hm,hu,hy,he,hc,hn,hb,ha⟩:=b
 unfold Rate.paid;simp only[Rate.total,Mix.eval] at data
 rcases ha with ha|ha<;>linarith only[hm,hu,hy,he,hc,hn,hb,data,ha]
end ProximityPrize.SubmissionBinaryLower.BetaDirect6430.J60
