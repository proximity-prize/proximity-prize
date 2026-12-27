import ProximityPrize.SubmissionBinaryLower.BetaUniformCore69

set_option linter.all false

namespace ProximityPrize.SubmissionBinaryLower.BetaDirect6430.J60
open B6407NativePlace.Jet60
set_option maxRecDepth 7000
set_option maxHeartbeats 4300000
theorem cb12_32_0 {l:ℕ} {a H ρ τ y t φ i m:ℤ}
 (s:Site 0 l a H ρ τ y t φ i m) (dv:32∣τ) (jl:l=3) (pole:Pole65 a H ρ τ):
 771437*(a%2)≤507073*(8*a+20*ρ-8*τ)+172376*H-228960*a-35101*τ+73813*max 0 (τ-32)+38016*φ+7322287+155528*i+942184*m+1264578*y:=by
 have ha:=s.ha;have ht:=s.ht;have tt:=s.intt;have hn:=s.nn;have mn:=s.mn
 have mh:=s.low (by decide)
 obtain ⟨d,pol⟩:=s.z rfl
 have hy:=s.node (by decide)
 have f:=s.fl (by omega)
 have pl:=f.u jl
 have weak:-1≤φ:=by clear * - pl;omega
 have az:=f.az (by omega)
 by_cases zero:τ=0
 · subst τ
   simp at hy pol
   subst y
   by_cases low:8*a+20*ρ= -12
   ·have aa:a=1:=by clear * - low pol ha;omega
    have rr:ρ= -1:=by clear * - low aa;omega
    subst a;subst ρ
    clear * - tt pl mh hn mn
    by_cases hm:H= -1
    ·have et:t=0:=by omega
     subst t;omega
    ·omega
   clear * - d ha low pol mh weak hn mn
   omega
 have big:32≤τ:=by clear * - dv ht zero;omega
 rw [ite_eq_left (by omega:0<τ)] at hy
 have pol68:a≤8*a+20*ρ-8*τ∨4*a≤8*a+20*ρ-8*τ+4*H+16:=by clear * - pol hy big;omega
 have cc68:=clip68 s (by omega) (by clear * - dv big;omega) rfl (by omega) (by omega) pol68 pole
 rw [max_eq_right (by omega:0≤τ-32)]
 by_cases lo:8*a+20*ρ-8*τ= -12
 · have par:a%2=0:=by clear * - az hy dv lo;omega
   clear * - par lo mh pol hy big weak hn mn cc68
   omega
 have more:-8≤8*a+20*ρ-8*τ:=by clear * - d lo;omega
 clear * - more mh pol hy big weak hn mn cc68
 omega
theorem cb12_32_1 {l:ℕ} {a H ρ τ y t φ i m:ℤ}
 (s:Site 1 l a H ρ τ y t φ i m) (dv:32∣τ) (jl:l=3) (pole:Pole65 a H ρ τ):
 771437*(a%2)≤507073*(8*a+20*ρ-8*τ)+172376*H-228960*a-35101*τ+73813*max 0 (τ-32)+38016*φ+3640205+155528*i+942184*m+1264578*y:=by
 have ha:=s.ha;have ht:=s.ht;have tt:=s.intt;have hn:=s.nn;have mn:=s.mn
 have mh:=s.low (by decide)
 obtain ⟨d,pol,pos,first,tr⟩:=s.o rfl
 have pay:=s.one rfl
 have hy:=s.node (by decide)
 have f:=s.fl (by omega)
 have pl:=f.u jl
 have weak:-1≤φ:=by clear * - pl;omega
 by_cases zero:τ=0
 · subst τ;grind -ring (liaSteps:=2500)
 have big:8≤τ:=by clear * - dv ht zero;omega
 rw [ite_eq_left (by omega:0<τ)] at hy
 have pol68:a≤8*a+20*ρ-8*τ∨4*a≤8*a+20*ρ-8*τ+4*H+16:=by clear * - pol hy big;omega
 have cc68:=clip68 s (by omega) (by clear * - dv big;omega) rfl (by omega) (by omega) pol68 pole
 by_cases low:8*a+20*ρ-8*τ= -8
 · have hard:=s.hard (by omega) big (by omega)
   have hh:=(pos low).2
   have up:32≤τ:=by clear * - big dv;omega
   have az:=f.az (by omega)
   have rz:=f.rz (by omega)
   have sz:=f.sz (by omega)
   have hrz:(a+y+ρ-2*τ+t)%4=0:=by clear * - az sz rz;omega
   have third:=hard.third jl
   unfold root2 root1 at third
   rw[max_eq_right (by omega:0≤τ-32)]
   by_contra! no
   have hi:H-a≤11:=by
    have pattern70:64≤τ ∨ a≤11 ∨ 21≤a:=by
     have phase:τ=32∨64≤τ:=by clear * - dv up;omega
     rcases phase with rfl|h
     ·clear * - az hy low;omega
     ·exact Or.inl h
    have parity70:H-a≤11∨13≤H-a:=by clear * - tt hy;omega
    clear * - no low weak hy hn mn up cc68 pattern70 parity70
    rcases cc68 with c|c|c|c|c <;> omega
   have ab:a≤H-a+5:=by
    clear * - low hh hi ha hy up cc68
    rcases cc68 with c|c|c|c|c <;> omega
   have ts:τ=32∨τ=64∨τ=96:=by clear * - no low weak hy hn mn hh up dv ab;omega
   have odd:=hard.odd (by omega)
   unfold root1 at odd
   rcases ts with rfl|rfl|rfl
   · have span:a=1∨a=11:=by clear * - az hy low ha ab hi;omega
     clear * - span odd third low tt hy no hn mn weak ab hh hrz pay
     rcases span with rfl|rfl <;> omega
   · have span:a=3:=by clear * - az hy low ha ab no hn mn weak;omega
     clear * - span third low tt hy no hn mn weak hh hrz pay
     omega
   · have span:a=5:=by clear * - az hy low ha ab no hn mn weak;omega
     have charge:=hard.tip (by omega) (by omega)
       (by clear * - span tt hy low no hn mn weak;omega) (by clear * - span hy low;omega)
     clear * - span charge low hy no mn hn weak hh
     omega
 have up:32≤τ:=by clear * - big dv;omega
 have more: -4≤8*a+20*ρ-8*τ:=by clear * - d low;omega
 clear * - up more ha mh pol weak hn mn hy cc68
 rcases cc68 with c|c|c|c|c <;> omega
theorem cb12_32_2 {l:ℕ} {a H ρ τ y t φ i m:ℤ}
 (s:Site 2 l a H ρ τ y t φ i m) (dv:32∣τ) (jl:l=3) (pole:Pole65 a H ρ τ):
 771437*(a%2)+(if 1≤a then 39380 else 0)≤507073*(8*a+20*ρ-8*τ)+172376*H-228960*a-35101*τ+73813*max 0 (τ-32)+38016*φ+155528*i+942184*m+1264578*y:=by
 have ha:=s.ha;have ht:=s.ht;have tt:=s.intt;have hn:=s.nn;have mn:=s.mn
 have mh:=s.mid (by decide)
 obtain ⟨d,pol,pos,tr1,tr2,tr3⟩:=s.d rfl
 have pay:=s.two rfl
 have hy:=s.node (by decide)
 have f:=s.fl (by omega)
 have pl:=f.u jl
 have weak:-1≤φ:=by clear * - pl;omega
 by_cases zero:τ=0
 · subst τ;grind -ring (liaSteps:=2500)
 have big:8≤τ:=by clear * - dv ht zero;omega
 rw [ite_eq_left (by omega:0<τ)] at hy
 have pol68:a≤8*a+20*ρ-8*τ∨4*a≤8*a+20*ρ-8*τ+4*H+16:=by clear * - pol hy big;omega
 have cc68:=clip68 s (by omega) (by clear * - dv big;omega) rfl (by omega) (by omega) pol68 pole
 by_cases low:8*a+20*ρ-8*τ= 0
 · have hard:=s.hard (by omega) big (by omega)
   have hh:=(pos low).1 (by omega)
   have up:32≤τ:=by clear * - big dv;omega
   have az:=f.az (by omega)
   have rz:=f.rz (by omega)
   have sz:=f.sz (by omega)
   have hrz:(a+y+ρ-2*τ+t)%4=0:=by clear * - az sz rz;omega
   have third:=hard.third jl
   unfold root2 root1 at third
   rw[max_eq_right (by omega:0≤τ-32)]
   by_contra! no
   have hi:H-a≤9:=by
    clear * - no low weak hy hn mn up cc68 tt
    rcases cc68 with c|c|c|c|c <;> omega
   have ab:a≤H-a+9:=by
    clear * - low hh hi ha hy up cc68
    rcases cc68 with c|c|c|c|c <;> omega
   have ts:τ=32∨τ=64:=by clear * - no low weak hy hn mn hh up dv ab;omega
   rcases ts with rfl|rfl
   · have span:a=7∨a=17:=by clear * - az hy low ha ab hi;omega
     clear * - span third low tt hy no hn mn weak ab hh hrz pay
     rcases span with rfl|rfl <;> omega
   · have span:a=9:=by clear * - az hy low ha ab no hn mn weak;omega
     clear * - span third low tt hy no hn mn weak ab hh hrz pay
     omega
 have up:32≤τ:=by clear * - big dv;omega
 have more: 4≤8*a+20*ρ-8*τ:=by clear * - d low;omega
 clear * - up more ha mh pol weak hn mn hy cc68
 rcases cc68 with c|c|c|c|c <;> omega
theorem cb12_32_3 {l:ℕ} {a H ρ τ y t φ i m:ℤ}
 (s:Site 3 l a H ρ τ y t φ i m) (dv:32∣τ) (jl:l=3) (pole:Pole65 a H ρ τ):
 771437*(a%2)≤507073*(8*a+20*ρ-8*τ)+172376*H-228960*a-35101*τ+73813*max 0 (τ-32)+38016*φ-3965149+1264578*y:=by
 have ha:=s.ha;have ht:=s.ht;have tt:=s.intt;have hn:=s.nn;have mn:=s.mn
 have mh:=s.mid (by decide)
 obtain ⟨d,sim,tr⟩:=s.tri rfl
 have hy:=s.node (by decide)
 have f:=s.fl (by omega)
 have pl:=f.u jl
 have weak:-1≤φ:=by clear * - pl;omega
 grind -ring (liaSteps:=2500)
theorem cb12_32_4 {l:ℕ} {a H ρ τ y t φ i m:ℤ}
 (s:Site 4 l a H ρ τ y t φ i m) (dv:32∣τ) (jl:l=3) (pole:Pole65 a H ρ τ):
 771437*(a%2)≤507073*(8*a+20*ρ-8*τ)+172376*H-228960*a-35101*τ+73813*max 0 (τ-32)+38016*φ:=by
 have ha:=s.ha;have ht:=s.ht;have tt:=s.intt;have hn:=s.nn;have mn:=s.mn
 have mh:=s.mid (by decide)
 obtain ⟨⟨yl,yh⟩,yu,d,do0,pol,pos,mi,tr1,tr2⟩:=s.out rfl
 obtain ⟨_,_,ext0,ext1,ext2,_⟩:=s.extra rfl
 have f:=s.fl (by omega)
 have pl:=f.u jl
 have weak:-1≤φ:=by clear * - pl;omega
 have az:=f.az (by omega)
 have sz:=f.sz (by omega)
 have rz:=f.rz (by omega)
 by_cases zero:τ=0
 · subst τ
   unfold Pole65 at pole
   by_cases dd:8*a+20*ρ=0
   ·have azero:a=0:=ext0 (by omega) rfl
    subst a
    have rz0:ρ=0:=by omega
    subst ρ
    clear * - pl tt mh yl yh
    by_cases z:H=0
    ·have tq:t=0:=by omega
     subst t;omega
    ·omega
   clear * - dd d ha pole mh pol weak yl yh
   by_cases enough:8≤8*a+20*ρ
   ·omega
   have d4:8*a+20*ρ=4:=by clear * - d dd enough;omega
   rcases pol with sm|sm
   ·have a3:a=3:=by clear * - d4 sm yh ha;omega
    omega
   ·omega
 have big:32≤τ:=by clear * - dv ht zero;omega
 have sy:=yu (by omega)
 have pol68:a≤8*a+20*ρ-8*τ∨4*a≤8*a+20*ρ-8*τ+4*H+16:=by clear * - pol sy big;omega
 have cc68:=clip68 s (by omega) (by clear * - dv big;omega) rfl (by omega) (by omega) pol68 pole
 have law:=s.law64 (by omega) (by omega)
 rw[max_eq_right (by omega:0≤τ-32)]
 have hrz:(a+y+ρ-2*τ+t)%4=0:=by clear * - az sz rz;omega
 by_contra! no
 have dd:8*a+20*ρ-8*τ=0∨8*a+20*ρ-8*τ=4:=by
  clear * - no d weak big pol sy mh cc68
  omega
 have hi:H-a≤19:=by
  have phase70:8*a+20*ρ-8*τ=0→a%2=0:=by
   intro de
   clear * - az sy de dv;omega
  clear * - dd big no weak cc68 sy phase70 ha
  rcases cc68 with c|c|c|c|c <;> omega
 have lo: -4≤H-a:=by clear * - dd pol sy mh;omega
 have ab:4*a≤8*a+20*ρ-8*τ ∨ 2*a≤2*(H-a)+(8*a+20*ρ-8*τ)+4:=by
  by_cases cut:4*a≤8*a+20*ρ-8*τ
  · exact Or.inl cut
  right
  have q:=law.cap (by omega) (by clear * - dd ha sy big;omega)
    (by clear * - dd ha sy big lo;omega) (by clear * - cut sy;omega)
  unfold levelBudget64 at q
  clear * - dd tt ha big hi sy q
  omega
 rcases dd with de|de
 · have hH:=(pos (by omega) de).1
   have pat:(τ-a)%10=0:=by clear * - az sy de dv;omega
   have low:τ≤96:=by clear * - dv big pat no weak de hH ab;omega
   have ts:τ=32∨τ=64∨τ=96:=by clear * - low dv big;omega
   rcases ts with rfl|rfl|rfl
   · have rest:a=2∧ρ=12∧(t=2∨t=6):=by
      have small:a≤12:=by clear * - pat ha no weak de ab;omega
      have vals:a=2∨a=12:=by clear * - pat ha small;omega
      clear * - vals hH no weak de ab sy hrz tt sz
      rcases vals with rfl|rfl <;>omega
     obtain ⟨rfl,rfl,small|large⟩:=rest
     · exact ext2 de (by omega) (by omega) (by omega) rfl rfl
     · subst t;subst y
       have paid:=law.three jl
       norm_num[fee64,levelBudget64,root2,root1] at paid
       clear * - paid no tt
       omega
   · have sm:a=4:=by clear * - ha pat no weak de ab;omega
     clear * - hH no weak de ab hrz sy tt sz sm
     subst a
     omega
   · clear * - ha hH pat no weak de ab hrz sy tt sz
     omega
 · have pat:(τ-a-7)%10=0:=by clear * - az sy de dv;omega
   have ts:τ=32∨τ=64:=by clear * - de big dv lo no weak ab pol sy mh;omega
   clear * - de ts pat ha tt sy pol hrz no weak ab
   rcases ts with rfl|rfl <;> omega
def mix15:Mix:=⟨507073,172376,-228960,0,-35101,73813,38016⟩
theorem node15 {k l:ℕ} {a H ρ τ y t φ i m h:ℤ}
 (row:Site k l a H ρ τ y t φ i m) (cap:k≤3) (level:h=32) (dv:h∣τ) (jl:l=3) (pole:Pole65 a H ρ τ):
 steep69.den*(a%2)+steep69.pen k a ≤
 mix15.eval (8*a+20*ρ-8*τ) H a y τ (max 0 (τ-h)) φ+steep69.node k+(steep69.i*i+steep69.m*m)+1264578*y:=by
 subst h
 interval_cases k
 ·have c:=cb12_32_0 row dv jl pole;simp[steep69,mix15,Rate.pen,Rate.node,Mix.eval];omega
 ·have c:=cb12_32_1 row dv jl pole;simp[steep69,mix15,Rate.pen,Rate.node,Mix.eval];omega
 ·have c:=cb12_32_2 row dv jl pole;simp[steep69,mix15,Rate.pen,Rate.node,Mix.eval];omega
 ·have hi:=row.nn;have hm:=row.mn;have c:=cb12_32_3 row dv jl pole;simp[steep69,mix15,Rate.pen,Rate.node,Mix.eval];omega

theorem outside15 {l:ℕ} {a H ρ τ y t φ i m h:ℤ}
 (s:Site 4 l a H ρ τ y t φ i m) (level:h=32) (dv:h∣τ) (jl:l=3) (pole:Pole65 a H ρ τ):
 steep69.den*(a%2) ≤ mix15.eval (8*a+20*ρ-8*τ) H a y τ (max 0 (τ-h)) φ:=by
 subst h
 have c:=cb12_32_4 s dv jl pole
 simp only[steep69,mix15,Mix.eval]
 omega
theorem cost15 {W A R H Y₀ S U C B n0 n1 v den E i m Yn:ℤ}
 (b:Bounds W A R H Y₀ S U C B) (narrow:3*Yn≤S+4550)
 (data:steep69.den*den+steep69.e*E ≤
 mix15.eval (8*A+20*R-8*(262144+U)) H A Y₀ (262144+U) C B+
 (steep69.z*n0+steep69.o*n1-steep69.v*v)+(steep69.i*i+steep69.m*m)+1264578*Yn):
 Rate.paid steep69 4084368 W n0 n1 v den E i m:=by
 obtain ⟨hm,hu,hy,he,hc,hn,hb,ha⟩:=b
 unfold Rate.paid
 simp only [mix15,Mix.eval] at data
 rcases ha with ha|ha<;>linarith only[hm,hu,hy,he,hc,hn,hb,data,ha,narrow]
end ProximityPrize.SubmissionBinaryLower.BetaDirect6430.J60
