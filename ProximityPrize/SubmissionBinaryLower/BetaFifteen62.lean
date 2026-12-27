import ProximityPrize.SubmissionBinaryLower.BetaMarkedRate70
set_option linter.all false
set_option Elab.async false
section ProofsBetaFifteen62
set_option linter.all false
set_option Elab.async false
namespace ProximityPrize.SubmissionBinaryLower.BetaDirect6430.J60
open B6407NativePlace.Jet60
set_option maxRecDepth 7000
set_option maxHeartbeats 4300000
theorem cb12_32_0 {l:ℕ} {a H ρ τ y t φ i m:ℤ}
 (s:Site 0 l a H ρ τ y t φ i m) (dv:32∣τ) (jl:l=3) (pole:Pole72 a H ρ τ):
 771437*(a%2)≤506900*(8*a+20*ρ-8*τ)+198200*H-253400*a-41800*τ+64000*max 0 (τ-32)+49900*φ+7322287+155528*i+942184*m+1243300*y:=by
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
 have cc68:=clip72 s (by omega) (by clear * - dv big;omega) rfl (by omega) (by omega) pol68 pole (by omega)
 rw [max_eq_right (by omega:0≤τ-32)]
 by_cases lo:8*a+20*ρ-8*τ= -12
 · have par:a%2=0:=by clear * - az hy dv lo;omega
   clear * - par lo mh pol hy big weak hn mn cc68
   omega
 have more:-8≤8*a+20*ρ-8*τ:=by clear * - d lo;omega
 clear * - more mh pol hy big weak hn mn cc68
 omega
theorem cb12_32_1 {l:ℕ} {a H ρ τ y t φ i m:ℤ}
 (s:Site 1 l a H ρ τ y t φ i m) (dv:32∣τ) (jl:l=3) (pole:Pole72 a H ρ τ):
 771437*(a%2)≤506900*(8*a+20*ρ-8*τ)+198200*H-253400*a-41800*τ+64000*max 0 (τ-32)+49900*φ+3640205+155528*i+942184*m+1243300*y:=by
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
 have cc68:=clip72 s (by omega) (by clear * - dv big;omega) rfl (by omega) (by omega) pol68 pole (by omega)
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
 have tied72:8*a+20*ρ-8*τ= -4→a≤H+1:=by clear * - tt hy pol up ha;omega
 clear * - up more ha mh pol weak hn mn hy cc68 tied72
 by_cases near72:8*a+20*ρ-8*τ= -4
 · have h72:=tied72 near72
   have cut:a≤5∨6≤a:=by omega
   clear * - cut h72 near72 up weak hn mn hy cc68
   rcases cut with h|h <;> rcases cc68 with c|c|c|c|c <;> omega
 have ge72:0≤8*a+20*ρ-8*τ:=by omega
 clear * - up ge72 ha mh pol weak hn mn hy cc68
 rcases cc68 with c|c|c|c|c <;> omega
theorem cb12_32_2 {l:ℕ} {a H ρ τ y t φ i m:ℤ}
 (s:Site 2 l a H ρ τ y t φ i m) (dv:32∣τ) (jl:l=3) (pole:Pole72 a H ρ τ):
 771437*(a%2)+(if 1≤a then 39380 else 0)≤506900*(8*a+20*ρ-8*τ)+198200*H-253400*a-41800*τ+64000*max 0 (τ-32)+49900*φ+155528*i+942184*m+1243300*y:=by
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
 have cc68:=clip72 s (by omega) (by clear * - dv big;omega) rfl (by omega) (by omega) pol68 pole (by omega)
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
 by_cases near72:8*a+20*ρ-8*τ=4
 · have cut:a≤3 ∨ a=4 ∨ 5≤a:=by omega
   rcases cut with h|h|h <;> rcases cc68 with c|c|c|c|c <;> omega
 have ge72:8≤8*a+20*ρ-8*τ:=by omega
 clear * - up ge72 ha mh pol weak hn mn hy cc68
 rcases cc68 with c|c|c|c|c <;> omega
theorem cb12_32_3 {l:ℕ} {a H ρ τ y t φ i m:ℤ}
 (s:Site 3 l a H ρ τ y t φ i m) (dv:32∣τ) (jl:l=3) (pole:Pole72 a H ρ τ):
 771437*(a%2)≤506900*(8*a+20*ρ-8*τ)+198200*H-253400*a-41800*τ+64000*max 0 (τ-32)+49900*φ-3965149+1243300*y:=by
 have ha:=s.ha;have ht:=s.ht;have tt:=s.intt;have hn:=s.nn;have mn:=s.mn
 have mh:=s.mid (by decide)
 obtain ⟨d,sim,tr⟩:=s.tri rfl
 have hy:=s.node (by decide)
 have f:=s.fl (by omega)
 have pl:=f.u jl
 have weak:-1≤φ:=by clear * - pl;omega
 grind -ring (liaSteps:=2500)
theorem cb12_32_4 {l:ℕ} {a H ρ τ y t φ i m:ℤ}
 (s:Site 4 l a H ρ τ y t φ i m) (dv:32∣τ) (jl:l=3) (pole:Pole72 a H ρ τ):
 771437*(a%2)≤506900*(8*a+20*ρ-8*τ)+198200*H-253400*a-41800*τ+64000*max 0 (τ-32)+49900*φ:=by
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
   have pole73:=pole.2
   have pole:=pole.1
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
   clear * - dd d ha pole mh pol weak yl yh pole73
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
 have cc68:=clip72 s (by omega) (by clear * - dv big;omega) rfl (by omega) (by omega) pol68 pole (by omega)
 have law:=s.law64 (by omega) (by omega)
 rw[max_eq_right (by omega:0≤τ-32)]
 have hrz:(a+y+ρ-2*τ+t)%4=0:=by clear * - az sz rz;omega
 by_contra! no
 have dd:8*a+20*ρ-8*τ=0∨8*a+20*ρ-8*τ=4:=by
  have even72:a%2=1→1≤H:=by clear * - tt sy mh;omega
  clear * - no d weak big pol sy mh cc68 even72
  by_cases e:8*a+20*ρ-8*τ=8
  · have cut:a≤7 ∨ a=8 ∨ 9≤a:=by omega
    rcases cut with h|h|h <;> rcases cc68 with c|c|c|c|c <;> omega
  rcases cc68 with c|c|c|c|c <;> omega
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
def mix15:Mix:=⟨506900,198200,-253400,0,-41800,64000,49900⟩
theorem node15 {k l:ℕ} {a H ρ τ y t φ i m h:ℤ}
 (row:Site k l a H ρ τ y t φ i m) (cap:k≤3) (level:h=32) (dv:h∣τ) (jl:l=3) (pole:Pole72 a H ρ τ):
 steep69.den*(a%2)+steep69.pen k a ≤
 mix15.eval (8*a+20*ρ-8*τ) H a y τ (max 0 (τ-h)) φ+steep69.node k+(steep69.i*i+steep69.m*m)+1243300*y:=by
 subst h
 interval_cases k
 ·have c:=cb12_32_0 row dv jl pole;simp[steep69,mix15,Rate.pen,Rate.node,Mix.eval];omega
 ·have c:=cb12_32_1 row dv jl pole;simp[steep69,mix15,Rate.pen,Rate.node,Mix.eval];omega
 ·have c:=cb12_32_2 row dv jl pole;simp[steep69,mix15,Rate.pen,Rate.node,Mix.eval];omega
 ·have hi:=row.nn;have hm:=row.mn;have c:=cb12_32_3 row dv jl pole;simp[steep69,mix15,Rate.pen,Rate.node,Mix.eval];omega

theorem outside15 {l:ℕ} {a H ρ τ y t φ i m h:ℤ}
 (s:Site 4 l a H ρ τ y t φ i m) (level:h=32) (dv:h∣τ) (jl:l=3) (pole:Pole72 a H ρ τ):
 steep69.den*(a%2) ≤ mix15.eval (8*a+20*ρ-8*τ) H a y τ (max 0 (τ-h)) φ:=by
 subst h
 have c:=cb12_32_4 s dv jl pole
 simp only[steep69,mix15,Mix.eval]
 omega
theorem cost15 {W A R H Y₀ S U C B n0 n1 v den E i m Yn:ℤ}
 (b:Bounds W A R H Y₀ S U C B) (narrow:3*Yn≤S+4550)
 (data:steep69.den*den+steep69.e*E ≤
 mix15.eval (8*A+20*R-8*(262144+U)) H A Y₀ (262144+U) C B+
 (steep69.z*n0+steep69.o*n1-steep69.v*v)+(steep69.i*i+steep69.m*m)+1243300*Yn):
 Rate.paid steep69 4089580 W n0 n1 v den E i m:=by
 obtain ⟨hm,hu,hy,he,hc,hn,hb,ha⟩:=b
 unfold Rate.paid
 simp only [mix15,Mix.eval] at data
 rcases ha with ha|ha<;>linarith only[hm,hu,hy,he,hc,hn,hb,data,ha,narrow]
end ProximityPrize.SubmissionBinaryLower.BetaDirect6430.J60
end ProofsBetaFifteen62

section ProofsBetaLocal64high32L4
set_option linter.all false
set_option Elab.async false
namespace ProximityPrize.SubmissionBinaryLower.BetaDirect6430.J60
open B6407NativePlace.Jet60
set_option maxRecDepth 7000
set_option maxHeartbeats 6000000
theorem chigh32L4_0 {l:ℕ} {a H ρ τ y t φ i m:ℤ}
 (s:Site 0 l a H ρ τ y t φ i m) (dv:32∣τ) (jl:l=4) (pole:Pole72 a H ρ τ):
 820235*(a%2)≤506000*(8*a+20*ρ-8*τ)+105300*H-153300*a-23300*τ+45600*max 0 (τ-32)+7150963+148118*i+912788*m:=by
 have ha:=s.ha;have ht:=s.ht;have tt:=s.intt;have hn:=s.nn;have mn:=s.mn
 have mh:=s.low (by decide)
 have f:=s.fl (by omega)
 have az:=f.az (by omega)
 have sz:=f.sz (by omega)
 have rz:=f.rz (by omega)
 have hrz:(a+y+ρ-2*τ+t)%4=0:=by clear * - az sz rz;omega
 have uz:=f.uz (by omega)
 have hru:(a+y+ρ-2*τ+3*t)%8=0:=by clear * - az sz rz uz;omega
 obtain ⟨d,pol⟩:=s.z rfl
 have hy:=s.node (by decide)
 by_cases zero:τ=0
 · subst τ
   simp at hy pol ⊢;subst y
   clear * - ha tt hn mn mh d pol hrz az sz hru
   omega
 have big:32≤τ:=by clear * - dv ht zero;omega
 rw[max_eq_right (by omega:0≤τ-32)]
 rw[ite_eq_left (by omega:0<τ)] at hy
 have pol68:a≤8*a+20*ρ-8*τ∨4*a≤8*a+20*ρ-8*τ+4*H+16:=by clear * - pol hy big;omega
 have cc68:=clip72 s (by omega) (by clear * - dv big;omega) rfl (by omega) (by omega) pol68 pole (by omega)
 rcases pol with ⟨z,_⟩|⟨_,pol⟩
 · omega
 by_cases de:8*a+20*ρ-8*τ= -12
 · have steps:=s.law64 (by omega) (by omega)
   have stop:2≤a→3≤t→t+(a+y+ρ-2*τ+t)/2≤2:=by
    intro aa th
    by_contra! n
    apply steps.stop3 (by omega) (by clear * - de aa big hy;omega) (by clear * - de aa big hy mh pol;omega)
      (by clear * - de aa hy;omega) (by clear * - de hy;omega) _ th n
    unfold levelBudget64
    clear * - de aa th big hy
    omega
   have stopB:2≤a→3≤t→t+((a+y+ρ-2*τ+t)/2+t)/2≤2:=by
    intro aa th
    by_contra! n
    apply steps.stop (by omega) (by clear * - de aa big hy;omega) (by clear * - de aa big hy mh pol;omega)
      (by clear * - de aa hy;omega) (by clear * - de hy;omega) _ th n
    unfold levelBudget64
    clear * - de aa th big hy
    omega
   have compact64:4*a≤τ+4:=by clear * - ha pol mh big de hy tt stopB;omega
   have pattern64:(τ-a-4)%10=0:=by clear * - az hy de dv;omega
   clear * - ha hn mn tt mh de dv big hy pol hru stopB compact64 pattern64
   by_contra! no
   have top:τ≤95:=by clear * - ha hn mn mh de big hy pol dv pattern64 no compact64 pattern64;omega
   have branches:τ=32∨τ=64:=by clear * - big dv top;omega
   rcases branches with rfl|rfl
   · have pick64:a=8:=by clear * - ha compact64 pattern64;omega
     rcases pick64 with rfl;omega
   · have pick64:a=0∨a=10:=by clear * - ha compact64 pattern64;omega
     rcases pick64 with rfl|rfl <;> omega

 have ge8:-8≤8*a+20*ρ-8*τ:=by clear * - de d;omega
 clear * - ha hn mn mh ge8 big hy pol cc68
 omega
theorem chigh32L4_1 {l:ℕ} {a H ρ τ y t φ i m:ℤ}
 (s:Site 1 l a H ρ τ y t φ i m) (dv:32∣τ) (jl:l=4) (pole:Pole72 a H ρ τ):
 820235*(a%2)≤506000*(8*a+20*ρ-8*τ)+105300*H-153300*a-23300*τ+45600*max 0 (τ-32)+3537954+148118*i+912788*m:=by
 have ha:=s.ha;have ht:=s.ht;have tt:=s.intt;have hn:=s.nn;have mn:=s.mn
 have mh:=s.low (by decide)
 have f:=s.fl (by omega)
 have az:=f.az (by omega)
 have sz:=f.sz (by omega)
 have rz:=f.rz (by omega)
 have hrz:(a+y+ρ-2*τ+t)%4=0:=by clear * - az sz rz;omega
 have uz:=f.uz (by omega)
 have hru:(a+y+ρ-2*τ+3*t)%8=0:=by clear * - az sz rz uz;omega
 obtain ⟨d,pol,pos,first,tr⟩:=s.o rfl
 have hy:=s.node (by decide)
 by_cases zero:τ=0
 · subst τ
   simp at hy pol ⊢;subst y
   have ex:8*a+20*ρ-8*0≠ -8:=by intro hh;have:=(pos hh).1;omega
   have first0:8*a+20*ρ-8*0= -4→a=7→5≤H:=fun eq=> (first eq).1 rfl
   clear * - ha tt hn mn mh d pol hrz az sz hru ex first0
   by_cases neg:8*a+20*ρ= -4
   ·have aa:a=7:=by clear * - ha neg az pol;omega
    subst a
    omega
   ·have ge0:0≤8*a+20*ρ:=by clear * - d ex neg;omega
    clear * - ha hn mn mh ge0 pol
    omega
 have big:32≤τ:=by clear * - dv ht zero;omega
 rw[max_eq_right (by omega:0≤τ-32)]
 rw[ite_eq_left (by omega:0<τ)] at hy
 have pol68:a≤8*a+20*ρ-8*τ∨4*a≤8*a+20*ρ-8*τ+4*H+16:=by clear * - pol hy big;omega
 have cc68:=clip72 s (by omega) (by clear * - dv big;omega) rfl (by omega) (by omega) pol68 pole (by omega)
 rcases pol with ⟨z,_⟩|⟨_,pol⟩
 · omega
 by_cases de:8*a+20*ρ-8*τ= -8
 · have hH:=(pos de).2
   have pay:2≤a→1≤ i:=fun aa=>s.one rfl aa (by omega) (by omega)
   have steps:=s.law64 (by omega) (by omega)
   have stop:2≤a→3≤t→t+(a+y+ρ-2*τ+t)/2≤2:=by
    intro aa th
    by_contra! n
    apply steps.stop3 (by omega) (by clear * - de aa big hy;omega) (by clear * - de aa big hy mh pol;omega)
      (by clear * - de aa hy;omega) (by clear * - de hy;omega) _ th n
    unfold levelBudget64
    clear * - de aa th big hy
    omega
   have stopB:2≤a→3≤t→t+((a+y+ρ-2*τ+t)/2+t)/2≤2:=by
    intro aa th
    by_contra! n
    apply steps.stop (by omega) (by clear * - de aa big hy;omega) (by clear * - de aa big hy mh pol;omega)
      (by clear * - de aa hy;omega) (by clear * - de hy;omega) _ th n
    unfold levelBudget64
    clear * - de aa th big hy
    omega
   have cp:2≤a→4*(levelBudget64 a ρ τ y t-1-t)≤4:=by
    intro aa
    have b:=steps.cap (by omega) (by clear * - de aa big hy;omega) (by clear * - de aa big hy mh pol;omega) (by clear * - de aa hy;omega)
    rw[de,hy] at b
    rw[hy];clear * - b;omega
   have tip:2≤a→3*a≤2*t+4:=by
    intro aa
    have b:=cp aa
    unfold levelBudget64 at b
    have st:=stop aa (by clear * - aa hH tt hy;omega)
    clear * - de aa b big hy st tt hH
    omega
   have hard:=s.hard (by omega) (by omega) (Or.inl ⟨rfl,de⟩)
   have odd:=hard.odd (by omega)
   simp only [root1] at odd
   have more:=hard.more (by omega)
   simp only [root2,root1] at more
   have small:2*a≤τ:=by clear * - de ha hH big tt hy stop;omega
   have residue:(τ-a-1)%10=0:=by clear * - de az hy dv;omega
   have compact64:4*a≤τ+4:=by clear * - ha hH mh big de hy tt stopB;omega
   have pattern64:(τ-a-1)%10=0:=by clear * - az hy de dv;omega
   clear * - ha hn mn tt mh de dv big hy hH hru stopB tip more pay compact64 pattern64
   by_contra! no
   have top:τ≤191:=by clear * - ha hn mn mh de big hy hH no compact64 pattern64 tip tt;omega
   have branches:τ=32∨τ=64∨τ=96∨τ=128∨τ=160:=by clear * - big dv top;omega
   rcases branches with rfl|rfl|rfl|rfl|rfl
   · have pick64:a=1:=by clear * - ha compact64 pattern64;omega
     rcases pick64 with rfl;omega
   · have pick64:a=3∨a=13:=by clear * - ha compact64 pattern64;omega
     rcases pick64 with rfl|rfl <;> omega
   · have pick64:a=5∨a=15∨a=25:=by clear * - ha compact64 pattern64;omega
     rcases pick64 with rfl|rfl|rfl <;> omega
   · have pick64:a=7∨a=17∨a=27:=by clear * - ha compact64 pattern64;omega
     rcases pick64 with rfl|rfl|rfl <;> omega
   · have pick64:a=9∨a=19∨a=29∨a=39:=by clear * - ha compact64 pattern64;omega
     rcases pick64 with rfl|rfl|rfl|rfl <;> omega

 have ge12:-4≤8*a+20*ρ-8*τ:=by clear * - de d;omega
 by_cases de:8*a+20*ρ-8*τ= -4
 · have bad:=s.fresh1 rfl
   clear * - ha hn mn tt mh de hrz az sz dv big hy pol hru bad cc68
   by_contra! no
   have top:τ≤95:=by clear * - ha hn mn mh de big hy pol no cc68;rcases cc68 with c|c|c|c|c <;>omega
   have branches:τ=32∨τ=64:=by clear * - big dv top;omega
   have even68:a%2=0:=by clear * - az de hy;omega
   clear * - branches even68 hn mn mh de hy pol tt no cc68 ha
   rcases cc68 with c|c|c|c|c <;> omega
 have ge16:0≤8*a+20*ρ-8*τ:=by clear * - de ge12;omega
 clear * - ha hn mn mh ge16 big hy pol cc68
 omega
theorem chigh32L4_2 {l:ℕ} {a H ρ τ y t φ i m:ℤ}
 (s:Site 2 l a H ρ τ y t φ i m) (dv:32∣τ) (jl:l=4) (pole:Pole72 a H ρ τ):
 820235*(a%2)+(if 1≤a then 72680 else 0)≤506000*(8*a+20*ρ-8*τ)+105300*H-153300*a-23300*τ+45600*max 0 (τ-32)+148118*i+912788*m:=by
 have ha:=s.ha;have ht:=s.ht;have tt:=s.intt;have hn:=s.nn;have mn:=s.mn
 have mh:=s.mid (by decide)
 have f:=s.fl (by omega)
 have az:=f.az (by omega)
 have sz:=f.sz (by omega)
 have rz:=f.rz (by omega)
 have hrz:(a+y+ρ-2*τ+t)%4=0:=by clear * - az sz rz;omega
 have uz:=f.uz (by omega)
 have hru:(a+y+ρ-2*τ+3*t)%8=0:=by clear * - az sz rz uz;omega
 obtain ⟨d,pol,pos,mi,tr,n4⟩:=s.d rfl
 have hy:=s.node (by decide)
 by_cases zero:τ=0
 · subst τ
   simp at hy pol ⊢;subst y
   have z0:8*a+20*ρ-8*0=0→a=0:=fun e=>(pos e).2 rfl
   clear * - ha tt hn mn mh d pol hrz az sz hru z0
   omega
 have big:32≤τ:=by clear * - dv ht zero;omega
 rw[max_eq_right (by omega:0≤τ-32)]
 rw[ite_eq_left (by omega:0<τ)] at hy
 have pol68:a≤8*a+20*ρ-8*τ∨4*a≤8*a+20*ρ-8*τ+4*H+16:=by clear * - pol hy big;omega
 have cc68:=clip72 s (by omega) (by clear * - dv big;omega) rfl (by omega) (by omega) pol68 pole (by omega)
 rcases pol with ⟨z,_⟩|⟨_,pol⟩
 · omega
 by_cases de:8*a+20*ρ-8*τ= 0
 · have hH:=(pos de).1 (by omega)
   have pay:1≤a→1≤ i:=fun aa=>s.two rfl aa (by omega) (by omega)
   have hard:=s.hard (by omega) (by omega) (Or.inr ⟨rfl,de⟩)
   have plus:=hard.plus (by omega)
   have invalid:5≤a→3*a≥2*t+3→a+y+ρ-2*τ≤ -5→False:=by
    intro aa double neg
    have impossible:=hard.tip (by omega) aa double neg
    omega
   have odd:=hard.odd (by omega)
   simp only [root1] at plus odd
   have more:=hard.more (by omega)
   have higher:=hard.higher (by omega)
   simp only [root2,root1] at more higher
   have small:2*a≤τ:=by clear * - de ha hH big tt hy plus;omega
   have residue:(τ-a-5)%10=0:=by clear * - de az hy dv;omega
   have compact64:4*a≤τ+4:=by clear * - ha hH mh big de hy tt higher;omega
   have pattern64:(τ-a-5)%10=0:=by clear * - az hy de dv;omega
   clear * - ha hn mn tt mh de dv big hy hH hru more higher pay invalid compact64 pattern64
   by_contra! no
   have top:τ≤159:=by
    by_contra! large
    have rise73 : a≤4 ∨ 2*a≤H+3 := by
     clear * - invalid de compact64 hy tt large
     by_contra! outside
     exact invalid (by omega) (by omega) (by omega)
    clear * - ha hn mn mh de big hy hH no compact64 pay large rise73
    omega
   have branches:τ=32∨τ=64∨τ=96∨τ=128:=by clear * - big dv top;omega
   rcases branches with rfl|rfl|rfl|rfl
   · have pick64:a=7:=by clear * - ha compact64 pattern64;omega
     rcases pick64 with rfl;omega
   · have pick64:a=9:=by clear * - ha compact64 pattern64;omega
     rcases pick64 with rfl;omega
   · have pick64:a=1∨a=11∨a=21:=by clear * - ha compact64 pattern64;omega
     rcases pick64 with rfl|rfl|rfl
     · omega
     · have fix:t=14:=by clear * - hn mn hH pay no hru de tt hy;omega
       exact invalid (by decide) (by omega) (by clear * - de hy;omega)
     · omega
   · have pick64:a=3∨a=13∨a=23∨a=33:=by clear * - ha compact64 pattern64;omega
     rcases pick64 with rfl|rfl|rfl|rfl <;> omega

 have ge20:4≤8*a+20*ρ-8*τ:=by clear * - de d;omega
 by_cases de:8*a+20*ρ-8*τ= 4
 · clear * - ha hn mn tt mh de hrz az sz dv big hy pol hru cc68
   by_contra! no
   have top:τ≤95:=by clear * - ha hn mn mh de big hy pol no cc68;rcases cc68 with c|c|c|c|c <;>omega
   have branches:τ=32∨τ=64:=by clear * - big dv top;omega
   have even68:a%2=0:=by clear * - az de hy;omega
   clear * - branches even68 hn mn mh de hy pol tt no cc68 ha
   rcases cc68 with c|c|c|c|c <;> omega
 have ge24:8≤8*a+20*ρ-8*τ:=by clear * - de ge20;omega
 clear * - ha hn mn mh ge24 big hy pol cc68
 omega
theorem chigh32L4_3 {l:ℕ} {a H ρ τ y t φ i m:ℤ}
 (s:Site 3 l a H ρ τ y t φ i m) (dv:32∣τ) (jl:l=4) (pole:Pole72 a H ρ τ):
 820235*(a%2)≤506000*(8*a+20*ρ-8*τ)+105300*H-153300*a-23300*τ+45600*max 0 (τ-32)-3881740:=by
 have ha:=s.ha;have ht:=s.ht;have tt:=s.intt;have hn:=s.nn;have mn:=s.mn
 have mh:=s.mid (by decide)
 have f:=s.fl (by omega)
 have az:=f.az (by omega)
 have sz:=f.sz (by omega)
 have rz:=f.rz (by omega)
 have hrz:(a+y+ρ-2*τ+t)%4=0:=by clear * - az sz rz;omega
 have uz:=f.uz (by omega)
 have hru:(a+y+ρ-2*τ+3*t)%8=0:=by clear * - az sz rz uz;omega
 obtain ⟨d,sim,tr⟩:=s.tri rfl
 have hy:=s.node (by decide)
 clear * - ha ht tt mh d sim hy
 omega
theorem chigh32L4_4 {l:ℕ} {a H ρ τ y t φ i m:ℤ}
 (s:Site 4 l a H ρ τ y t φ i m) (dv:32∣τ) (jl:l=4) (pole:Pole72 a H ρ τ):
 820235*(a%2)≤506000*(8*a+20*ρ-8*τ)+105300*H-153300*a-23300*τ+45600*max 0 (τ-32):=by
 have ha:=s.ha;have ht:=s.ht;have tt:=s.intt;have hn:=s.nn;have mn:=s.mn
 have mh:=s.mid (by decide)
 have f:=s.fl (by omega)
 have az:=f.az (by omega)
 have sz:=f.sz (by omega)
 have rz:=f.rz (by omega)
 have hrz:(a+y+ρ-2*τ+t)%4=0:=by clear * - az sz rz;omega
 have uz:=f.uz (by omega)
 have hru:(a+y+ρ-2*τ+3*t)%8=0:=by clear * - az sz rz uz;omega
 obtain ⟨⟨yl,yh⟩,yu,d,do0,pol,pos,mi,tr1,tr2⟩:=s.out rfl
 obtain ⟨_,_,ext0,ext1,ext2,_⟩:=s.extra rfl
 by_cases zero:τ=0
 · subst τ
   have z0:8*a+20*ρ-8*0=0→a=0:=fun e=>ext0 e rfl
   have pole73:=pole.2
   have pole:=pole.1
   unfold Pole65 at pole
   clear * - pole ha tt mh yl yh d pol z0 do0 az sz hrz hru pole73
   by_cases near73:8*a+20*ρ=4 <;> omega
 have big:32≤τ:=by clear * - dv ht zero;omega
 rw[max_eq_right (by omega:0≤τ-32)]
 have hy:=yu (by omega)
 have pol68:a≤8*a+20*ρ-8*τ∨4*a≤8*a+20*ρ-8*τ+4*H+16:=by clear * - pol hy big;omega
 have cc68:=clip72 s (by omega) (by clear * - dv big;omega) rfl (by omega) (by omega) pol68 pole (by omega)
 by_cases de:8*a+20*ρ-8*τ= 0
 · obtain ⟨hH,ho⟩:=pos (by omega) de
   have ex:3≤a→a≠H:=fun aa eq=>ext1 de eq (by omega) (by omega) (by omega) aa
   have ex2:τ=32→a=2→a≠H:=fun et aa eq=>ext2 de eq (by omega) (by omega) et aa
   have steps:=s.law64 (by omega) (by omega)
   have stop:2≤a→3≤t→t+(a+y+ρ-2*τ+t)/2≤2:=by
    intro aa th
    by_contra! n
    apply steps.stop3 (by omega) (by clear * - de aa big hy;omega) (by clear * - de aa big hy mh pol;omega)
      (by clear * - de aa hy;omega) (by clear * - de hy;omega) _ th n
    unfold levelBudget64
    clear * - de aa th big hy
    omega
   have stopB:2≤a→3≤t→t+((a+y+ρ-2*τ+t)/2+t)/2≤2:=by
    intro aa th
    by_contra! n
    apply steps.stop (by omega) (by clear * - de aa big hy;omega) (by clear * - de aa big hy mh pol;omega)
      (by clear * - de aa hy;omega) (by clear * - de hy;omega) _ th n
    unfold levelBudget64
    clear * - de aa th big hy
    omega
   have compact64:4*a≤τ+4:=by clear * - ha hH mh big de hy tt stopB;omega
   have pattern64:(τ-a-0)%10=0:=by clear * - az hy de dv;omega
   clear * - ha hn mn tt mh de dv big hy hH hru stopB ex ex2 compact64 pattern64
   by_contra! no
   have top:τ≤159:=by clear * - ha hn mn mh de big hy hH dv pattern64 no compact64 pattern64;omega
   have branches:τ=32∨τ=64∨τ=96∨τ=128:=by clear * - big dv top;omega
   rcases branches with rfl|rfl|rfl|rfl
   · have pick64:a=2:=by clear * - ha compact64 pattern64;omega
     rcases pick64 with rfl;omega
   · have pick64:a=4∨a=14:=by clear * - ha compact64 pattern64;omega
     rcases pick64 with rfl|rfl <;> omega
   · have pick64:a=6∨a=16:=by clear * - ha compact64 pattern64;omega
     rcases pick64 with rfl|rfl <;> omega
   · have pick64:a=8∨a=18∨a=28:=by clear * - ha compact64 pattern64;omega
     rcases pick64 with rfl|rfl|rfl <;> omega

 have ge20:4≤8*a+20*ρ-8*τ:=by clear * - de d;omega
 by_cases de:8*a+20*ρ-8*τ= 4
 · have steps:=s.law64 (by omega) (by omega)
   have stop:2≤a→3≤t→t+(a+y+ρ-2*τ+t)/2≤2:=by
    intro aa th
    by_contra! n
    apply steps.stop3 (by omega) (by clear * - de aa big hy;omega) (by clear * - de aa big hy mh pol;omega)
      (by clear * - de aa hy;omega) (by clear * - de hy;omega) _ th n
    unfold levelBudget64
    clear * - de aa th big hy
    omega
   have stopB:2≤a→3≤t→t+((a+y+ρ-2*τ+t)/2+t)/2≤2:=by
    intro aa th
    by_contra! n
    apply steps.stop (by omega) (by clear * - de aa big hy;omega) (by clear * - de aa big hy mh pol;omega)
      (by clear * - de aa hy;omega) (by clear * - de hy;omega) _ th n
    unfold levelBudget64
    clear * - de aa th big hy
    omega
   have compact64:4*a≤τ+4:=by clear * - ha pol mh big de hy tt stopB;omega
   have pattern64:(τ-a-7)%10=0:=by clear * - az hy de dv;omega
   clear * - ha hn mn tt mh de dv big hy pol hru stopB compact64 pattern64
   by_contra! no
   have top:τ≤95:=by clear * - ha hn mn mh de big hy pol no compact64 pattern64;omega
   have branches:τ=32∨τ=64:=by clear * - big dv top;omega
   rcases branches with rfl|rfl
   · have pick64:a=5:=by clear * - ha compact64 pattern64;omega
     rcases pick64 with rfl;omega
   · have pick64:a=7∨a=17:=by clear * - ha compact64 pattern64;omega
     rcases pick64 with rfl|rfl <;> omega

 have ge24:8≤8*a+20*ρ-8*τ:=by clear * - de ge20;omega
 clear * - ha hn mn mh ge24 big hy pol cc68
 omega
theorem certhigh32L4 {h:ℤ} {l:ℕ} (level:h=32) (jl:l=4):
 CheckCut72 ⟨506000,105300,-153300,0,-23300,45600,0⟩ tall h l:=by
 intro k a H ρ τ y t φ i m row dv pole
 have hi:=row.nn;have hm:=row.mn;have cap:=row.kind
 subst h;have dw:=dv
 have bonus68:max 0 (τ-32)≤excess65 32 τ:=by unfold excess65;split_ifs <;>omega
 interval_cases k
 ·have c:=chigh32L4_0 row dw jl pole;simp [tall,Rate.pen,Rate.node,Mix.eval];omega
 ·have c:=chigh32L4_1 row dw jl pole;simp [tall,Rate.pen,Rate.node,Mix.eval];omega
 ·have c:=chigh32L4_2 row dw jl pole;simp [tall,Rate.pen,Rate.node,Mix.eval];omega
 ·have c:=chigh32L4_3 row dw jl pole;simp [tall,Rate.pen,Rate.node,Mix.eval];omega
 ·have c:=chigh32L4_4 row dw jl pole;simp [tall,Rate.pen,Rate.node,Mix.eval];omega
theorem payhigh32L4 {W A R H Y₀ S U C B n0 n1 v den E i m h:ℤ} {l:ℕ}
 (b:Bounds W A R H Y₀ S U C B)
 (invoice:∀ (p:Mix) (r:Rate),CheckCut72 p r h l→
    r.total (p.eval (8*A+20*R-8*(262144+U)) H A Y₀ (262144+U) C B) n0 n1 v den E i m)
 (level:h=32) (jl:l=4):
 Rate.paid tall 4071230 W n0 n1 v den E i m:=by
 have data:=invoice _ _ (certhigh32L4 level jl)
 obtain ⟨hm,hu,hy,he,hc,hn,hb,ha⟩:=b
 unfold Rate.paid;simp only[Rate.total,Mix.eval] at data
 rcases ha with ha|ha<;>linarith only[hm,hu,hy,he,hc,hn,hb,data,ha]
end ProximityPrize.SubmissionBinaryLower.BetaDirect6430.J60
end ProofsBetaLocal64high32L4

section ProofsBetaLocal64u3x64hi
set_option linter.all false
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
 (s:Site 0 l a H ρ τ y t φ i m) (dv:64∣τ) (jl:l=3) (pole:Pole72 a H ρ τ):
 771437*(a%2)≤511200*(8*a+20*ρ-8*τ)+152800*H-242400*a+395600*y+0*τ+65900*φ+7322287+155528*i+942184*m:=by
 have ha:=s.ha;have ht:=s.ht;have tt:=s.intt;have hn:=s.nn;have mn:=s.mn
 have mh:=s.low (by decide)
 obtain ⟨d,pol⟩:=s.z rfl
 have hy:=s.node (by decide)
 have f:=s.fl (by clear * - jl;omega)
 have pl:=f.u jl
 have weak:-1≤φ:=by clear * - pl;omega
 by_cases zero:τ=0
 · subst τ;grind -ring (liaSteps:=30000)
 have az:=f.az (by clear * - jl;omega)
 have sz:=f.sz (by clear * - jl;omega)
 have rz:=f.rz (by clear * - jl;omega)
 have big:64≤τ:=by clear * - dv ht zero;omega
 rw[ite_eq_left (by clear * - big;omega:0<τ)] at hy
 rcases pol with ⟨z,_⟩|⟨_,pol⟩
 · exact False.elim (zero z)
 have law:=s.law64 (by clear * - jl;omega) (by clear * - big;omega)
 have ht0:0≤t:=by clear * - tt ha mh hy;omega
 have dd:-12≤8*a+20*ρ-8*τ:=by clear * - d;omega
 have py:0≤y:=by clear * - hy;omega
 have yy:y≤1:=by clear * - hy;omega
 have paid:=shortFee3Q64 (by clear * - big;omega) ha ht0 py yy dd (law.three jl)
 simp only [root2,root1] at paid
 have paid : -(a+y+ρ-2*τ)-3*t-4≤4*φ ∨ t-(a+y+ρ-2*τ)-8≤8*φ:=by
  clear * - paid;omega
 have hh:=clip72 s (by omega) (by omega) rfl py yy (by clear * - pol hy big d;omega) pole (by omega)
 by_contra! no
 have ab:4*a≤8*a+20*ρ-8*τ+12*y ∨ 2*a≤2*(H-a)+8*a+20*ρ-8*τ+4+14*y:=by
  clear * - ha tt mh hn mn hy weak no hh big d pol paid
  rcases hh with h|h|h|h|h <;> omega
 clear * - ha tt mh hn mn hy weak no big d pol ab paid
 omega
theorem cu3x64hi_1 {l:ℕ} {a H ρ τ y t φ i m:ℤ}
 (s:Site 1 l a H ρ τ y t φ i m) (dv:64∣τ) (jl:l=3) (pole:Pole72 a H ρ τ):
 771437*(a%2)≤511200*(8*a+20*ρ-8*τ)+152800*H-242400*a+395600*y+0*τ+65900*φ+3640205+155528*i+942184*m:=by
 have ha:=s.ha;have ht:=s.ht;have tt:=s.intt;have hn:=s.nn;have mn:=s.mn
 have mh:=s.low (by decide)
 obtain ⟨d,pol,pos,first,tr⟩:=s.o rfl
 have pay:=s.one rfl
 have hy:=s.node (by decide)
 have f:=s.fl (by clear * - jl;omega)
 have pl:=f.u jl
 have weak:-1≤φ:=by clear * - pl;omega
 have az:=f.az (by clear * - jl;omega)
 have sz:=f.sz (by clear * - jl;omega)
 have rz:=f.rz (by clear * - jl;omega)
 have hrz:(a+y+ρ-2*τ+t)%4=0:=by clear * - az sz rz;omega
 by_cases zero:τ=0
 · subst τ
   simp at hy pol ⊢;subst y
   have start72:-4≤8*a+20*ρ:=by clear * - pos d;omega
   by_cases tight:8*a+20*ρ= -4
   ·have choices:a=2∨a=7:=by clear * - pol tight ha;omega
    rcases choices with rfl|rfl
    ·clear * - tight hn mn mh weak;omega
    ·have at7:5≤H:=(first (by omega)).1 rfl rfl
     have tall7:9≤H:=by clear * - at7 tight hrz tt;omega
     clear * - tight tall7 weak hn mn;omega
   have good:0≤8*a+20*ρ:=by clear * - start72 tight;omega
   have bound73:8*a+20*ρ=0→a≤10:=by clear * - pol;omega
   clear * - good pol hn mn mh weak bound73
   by_cases near73:8*a+20*ρ=0 <;> omega
 have big:64≤τ:=by clear * - dv ht zero;omega
 rw[ite_eq_left (by clear * - big;omega:0<τ)] at hy
 rcases pol with ⟨z,_⟩|⟨_,pol⟩
 · exact False.elim (zero z)
 have law:=s.law64 (by clear * - jl;omega) (by clear * - big;omega)
 have ht0:0≤t:=by clear * - tt ha mh hy;omega
 have dd:-12≤8*a+20*ρ-8*τ:=by clear * - d;omega
 have py:0≤y:=by clear * - hy;omega
 have yy:y≤1:=by clear * - hy;omega
 have paid:=shortFee3Q64 (by clear * - big;omega) ha ht0 py yy dd (law.three jl)
 simp only [root2,root1] at paid
 have paid : -(a+y+ρ-2*τ)-3*t-4≤4*φ ∨ t-(a+y+ρ-2*τ)-8≤8*φ:=by
  clear * - paid;omega
 have hh:=clip72 s (by omega) (by omega) rfl py yy (by clear * - pol hy big d;omega) pole (by omega)
 by_contra! no
 have ab:4*a≤8*a+20*ρ-8*τ+12*y ∨ 2*a≤2*(H-a)+8*a+20*ρ-8*τ+4+14*y:=by
  clear * - ha tt mh hn mn hy weak no hh big d pol paid
  rcases hh with h|h|h|h|h <;> omega
 by_cases de:8*a+20*ρ-8*τ= -8
 · have hH:=(pos de).2
   have hard:=s.hard (by clear * - jl;omega) (by clear * - big;omega) (by clear * - de;omega)
   have st:2≤a→3≤t→3*t+(a+y+ρ-2*τ)≤4:=by
    intro aa th
    by_contra! n
    apply law.stop3 (by clear * - jl;omega) (by clear * - de aa big hy;omega) (by clear * - de aa big hy hH;omega)
       (by clear * - de aa hy;omega) (by clear * - de hy;omega) _ th (by unfold root1;clear * - n az sz;omega)
    unfold levelBudget64
    clear * - de aa th big hy
    omega
   have claim:=hard.tip (by omega)
   have he:=hard.third jl
   unfold root2 root1 at he
   have odd:=hard.odd (by clear * - jl;omega)
   unfold root1 at odd
   have lowt:3*a≤2*t+4:=by clear * - tt hH de hy ab;omega
   have left:τ=64∨70500*τ≤217050*a+1532880:=by
    by_cases sm:τ=64
    ·exact Or.inl sm
    right
    have up:128≤τ:=by clear * - sm big dv;omega
    have pat71:(τ-a-1)%10=0:=by clear * - de az hy dv;omega
    clear * - ha tt hn mn hy no lowt paid de up hH weak dv pat71
    by_contra! fail
    have lim71:τ≤384:=by rcases paid with h|h <;> omega
    have small71:τ=128∨τ=192∨τ=256∨τ=320∨τ=384:=by clear * - lim71 dv up;omega
    rcases small71 with rfl|rfl|rfl|rfl|rfl <;> rcases paid with h|h <;> omega
   have right:51*a≤16*τ+94:=by clear * - st de big lowt hy;omega
   have pat:(τ-a-1)%10=0:=by clear * - de az hy dv;omega
   have lim:τ<896:=by clear * - left right;omega
   have vals:τ=64∨τ=128∨τ=192∨τ=256∨τ=320∨τ=384∨τ=448∨τ=512∨τ=576∨τ=640∨τ=704∨τ=768∨τ=832:=by clear * - dv big lim;omega
   rcases vals with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
   · have span:a=3∨a=13:=by clear * - ha right pat;omega
     clear * - span tt hn mn hy weak no lowt paid hH de st sz pl odd he pay rz claim
     rcases span with rfl|rfl <;> omega
   · have span:a=37:=by clear * - left right pat;omega
     clear * - span tt hn mn hy weak no lowt paid hH de st sz pl odd he pay rz claim
     subst a;omega
   · have span:a=61:=by clear * - left right pat;omega
     clear * - span tt hn mn hy weak no lowt paid hH de st sz pl odd he pay rz claim
     subst a;omega
   · clear * - left right pat;omega
   · have span:a=99:=by clear * - left right pat;omega
     clear * - span tt hn mn hy weak no lowt paid hH de st sz pl odd he pay rz claim
     subst a;omega
   · clear * - left right pat;omega
   · clear * - left right pat;omega
   · have span:a=161:=by clear * - left right pat;omega
     clear * - span tt hn mn hy weak no lowt paid hH de st sz pl odd he pay rz claim
     subst a;omega
   · clear * - left right pat;omega
   · clear * - left right pat;omega
   · clear * - left right pat;omega
   · clear * - left right pat;omega
   · clear * - left right pat;omega
 have ge8: -4≤8*a+20*ρ-8*τ:=by clear * - d de;omega
 clear * - ha tt mh hn mn hy weak no big ge8 pol ab paid
 omega
theorem cu3x64hi_2 {l:ℕ} {a H ρ τ y t φ i m:ℤ}
 (s:Site 2 l a H ρ τ y t φ i m) (dv:64∣τ) (jl:l=3) (pole:Pole72 a H ρ τ):
 771437*(a%2)+(if 1≤a then 39380 else 0)≤511200*(8*a+20*ρ-8*τ)+152800*H-242400*a+395600*y+0*τ+65900*φ+155528*i+942184*m:=by
 have ha:=s.ha;have ht:=s.ht;have tt:=s.intt;have hn:=s.nn;have mn:=s.mn
 have mh:=s.mid (by decide)
 obtain ⟨d,pol,pos,tr1,tr2,tr3⟩:=s.d rfl
 have pay:=s.two rfl
 have hy:=s.node (by decide)
 have f:=s.fl (by clear * - jl;omega)
 have pl:=f.u jl
 have weak:-1≤φ:=by clear * - pl;omega
 by_cases zero:τ=0
 · subst τ;grind -ring (liaSteps:=30000)
 have az:=f.az (by clear * - jl;omega)
 have sz:=f.sz (by clear * - jl;omega)
 have rz:=f.rz (by clear * - jl;omega)
 have big:64≤τ:=by clear * - dv ht zero;omega
 rw[ite_eq_left (by clear * - big;omega:0<τ)] at hy
 rcases pol with ⟨z,_⟩|⟨_,pol⟩
 · exact False.elim (zero z)
 have law:=s.law64 (by clear * - jl;omega) (by clear * - big;omega)
 have ht0:0≤t:=by clear * - tt ha mh hy;omega
 have dd:-12≤8*a+20*ρ-8*τ:=by clear * - d;omega
 have py:0≤y:=by clear * - hy;omega
 have yy:y≤1:=by clear * - hy;omega
 have paid:=shortFee3Q64 (by clear * - big;omega) ha ht0 py yy dd (law.three jl)
 simp only [root2,root1] at paid
 have paid : -(a+y+ρ-2*τ)-3*t-4≤4*φ ∨ t-(a+y+ρ-2*τ)-8≤8*φ:=by
  clear * - paid;omega
 have hh:=clip72 s (by omega) (by omega) rfl py yy (by clear * - pol hy big d;omega) pole (by omega)
 by_contra! no
 have ab:4*a≤8*a+20*ρ-8*τ+12*y ∨ 2*a≤2*(H-a)+8*a+20*ρ-8*τ+4+14*y:=by
  clear * - ha tt mh hn mn hy weak no hh big d pol paid
  rcases hh with h|h|h|h|h <;> omega
 by_cases de:8*a+20*ρ-8*τ= 0
 · have hH:=(pos de).1 (by clear * - big;omega)
   have hard:=s.hard (by clear * - jl;omega) (by clear * - big;omega) (by clear * - de;omega)
   have st:2≤a→3≤t→3*t+(a+y+ρ-2*τ)≤4:=by
    intro aa th
    have q:=hard.plus (by clear * - jl;omega) aa th
    unfold root1 at q
    clear * - q aa az sz
    omega
   have charge : a = 0 ∨ 1 ≤ i := by
     by_cases z:a=0
     · exact Or.inl z
     exact Or.inr (pay (by omega) (by omega) (by omega))
   have claim:=hard.tip (by omega)
   have he:=hard.third jl
   unfold root2 root1 at he
   have odd:=hard.odd (by clear * - jl;omega)
   unfold root1 at odd
   have lowt:3*a≤2*t+8:=by clear * - tt hH de hy ab;omega
   have left:70500*τ≤217050*a+1365114:=by
    have pat71:(τ-a-5)%10=0:=by clear * - de az hy dv;omega
    clear * - ha tt hn mn hy no lowt paid de big hH weak dv pat71 charge az sz rz
    by_contra! fail
    have lim71:τ≤128:=by rcases paid with h|h <;> omega
    have small71:τ=64∨τ=128:=by clear * - lim71 dv big;omega
    rcases small71 with rfl|rfl <;> rcases paid with h|h <;> omega
   have right:51*a≤16*τ+150:=by clear * - st de big lowt hy;omega
   have pat:(τ-a-5)%10=0:=by clear * - de az hy dv;omega
   have lim:τ<896:=by clear * - left right;omega
   have vals:τ=64∨τ=128∨τ=192∨τ=256∨τ=320∨τ=384∨τ=448∨τ=512∨τ=576∨τ=640∨τ=704∨τ=768∨τ=832:=by clear * - dv big lim;omega
   rcases vals with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
   · have span:a=19:=by clear * - left right pat;omega
     clear * - span tt hn mn hy weak no lowt paid hH de st sz pl odd he pay rz claim
     subst a;omega
   · have span:a=43:=by clear * - left right pat;omega
     clear * - span tt hn mn hy weak no lowt paid hH de st sz pl odd he pay rz claim
     subst a;omega
   · have span:a=57:=by clear * - left right pat;omega
     clear * - span tt hn mn hy weak no lowt paid hH de st sz pl odd he pay rz claim
     subst a;omega
   · have span:a=81:=by clear * - left right pat;omega
     clear * - span tt hn mn hy weak no lowt paid hH de st sz pl odd he pay rz claim
     subst a;omega
   · clear * - left right pat;omega
   · have span:a=119:=by clear * - left right pat;omega
     clear * - span tt hn mn hy weak no lowt paid hH de st sz pl odd he pay rz claim
     subst a;omega
   · have span:a=143:=by clear * - left right pat;omega
     clear * - span tt hn mn hy weak no lowt paid hH de st sz pl odd he pay rz claim
     subst a;omega
   · clear * - left right pat;omega
   · have span:a=181:=by clear * - left right pat;omega
     clear * - span tt hn mn hy weak no lowt paid hH de st sz pl odd he pay rz claim
     subst a;omega
   · clear * - left right pat;omega
   · clear * - left right pat;omega
   · clear * - left right pat;omega
   · clear * - left right pat;omega
 have ge16: 4≤8*a+20*ρ-8*τ:=by clear * - d de;omega
 clear * - ha tt mh hn mn hy weak no big ge16 pol ab paid
 omega
theorem cu3x64hi_3 {l:ℕ} {a H ρ τ y t φ i m:ℤ}
 (s:Site 3 l a H ρ τ y t φ i m) (dv:64∣τ) (jl:l=3) (pole:Pole72 a H ρ τ):
 771437*(a%2)≤511200*(8*a+20*ρ-8*τ)+152800*H-242400*a+395600*y+0*τ+65900*φ-3965149:=by
 have ha:=s.ha;have ht:=s.ht;have tt:=s.intt;have hn:=s.nn;have mn:=s.mn
 have mh:=s.mid (by decide)
 obtain ⟨d,sim,tr⟩:=s.tri rfl
 have hy:=s.node (by decide)
 have f:=s.fl (by clear * - jl;omega)
 have pl:=f.u jl
 have weak:-1≤φ:=by clear * - pl;omega
 by_cases zero:τ=0
 · subst τ;grind -ring (liaSteps:=30000)
 have big:64≤τ:=by clear * - dv ht zero;omega
 rw[ite_eq_left (by clear * - big;omega:0<τ)] at hy
 have pol:=sim
 have law:=s.law64 (by clear * - jl;omega) (by clear * - big;omega)
 have ht0:0≤t:=by clear * - tt ha mh hy;omega
 have dd:-12≤8*a+20*ρ-8*τ:=by clear * - d;omega
 have py:0≤y:=by clear * - hy;omega
 have yy:y≤1:=by clear * - hy;omega
 have paid:=shortFee3Q64 (by clear * - big;omega) ha ht0 py yy dd (law.three jl)
 simp only [root2,root1] at paid
 have paid : -(a+y+ρ-2*τ)-3*t-4≤4*φ ∨ t-(a+y+ρ-2*τ)-8≤8*φ:=by
  clear * - paid;omega
 have hh:=clip72 s (by omega) (by omega) rfl py yy (by clear * - pol hy big d;omega) pole (by omega)
 by_contra! no
 have ab:4*a≤8*a+20*ρ-8*τ+12*y ∨ 2*a≤2*(H-a)+8*a+20*ρ-8*τ+4+14*y:=by
  clear * - ha tt mh hn mn hy weak no hh big d pol paid
  rcases hh with h|h|h|h|h <;> omega
 clear * - ha tt mh hn mn hy weak no big d pol ab paid
 omega
theorem cu3x64hi_4 {l:ℕ} {a H ρ τ y t φ i m:ℤ}
 (s:Site 4 l a H ρ τ y t φ i m) (dv:64∣τ) (jl:l=3) (pole:Pole72 a H ρ τ):
 771437*(a%2)≤511200*(8*a+20*ρ-8*τ)+152800*H-242400*a+395600*y+0*τ+65900*φ:=by
 have ha:=s.ha;have ht:=s.ht;have tt:=s.intt;have hn:=s.nn;have mn:=s.mn
 have mh:=s.mid (by decide)
 obtain ⟨⟨yl,yh⟩,yu,d,do0,pol,pos,mi,tr1,tr2⟩:=s.out rfl
 obtain ⟨_,_,ext0,ext1,ext2,_⟩:=s.extra rfl
 have f:=s.fl (by clear * - jl;omega)
 have pl:=f.u jl
 have weak:-1≤φ:=by clear * - pl;omega
 by_cases zero:τ=0
 · subst τ
   have alt72:=pole.2
   have pole:=pole.1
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
   clear * - dd d ha pole mh pol weak yl yh tt alt72
   by_cases enough:8≤8*a+20*ρ
   ·clear * - enough pol mh weak yl yh pole;omega
   have d4:8*a+20*ρ=4:=by clear * - d dd enough;omega
   rcases pol with sm|sm
   ·have a3:a=3:=by clear * - d4 sm yh ha;omega
    omega
   ·have aa:a≤14:=by clear * - alt72 d4 sm;omega
    clear * - aa sm d4 weak tt yl yh mh
    omega
 have az:=f.az (by clear * - jl;omega)
 have sz:=f.sz (by clear * - jl;omega)
 have rz:=f.rz (by clear * - jl;omega)
 have extra:=s.extra rfl
 have big:64≤τ:=by clear * - dv ht zero;omega
 have hy:=yu (by clear * - big;omega)
 have law:=s.law64 (by clear * - jl;omega) (by clear * - big;omega)
 have ht0:0≤t:=by clear * - tt ha mh hy;omega
 have dd:-12≤8*a+20*ρ-8*τ:=by clear * - d;omega
 have py:0≤y:=by clear * - hy;omega
 have yy:y≤1:=by clear * - hy;omega
 have paid:=shortFee3Q64 (by clear * - big;omega) ha ht0 py yy dd (law.three jl)
 simp only [root2,root1] at paid
 have paid : -(a+y+ρ-2*τ)-3*t-4≤4*φ ∨ t-(a+y+ρ-2*τ)-8≤8*φ:=by
  clear * - paid;omega
 have hh:=clip72 s (by omega) (by omega) rfl py yy (by clear * - pol hy big d;omega) pole (by omega)
 by_contra! no
 have ab:4*a≤8*a+20*ρ-8*τ+12*y ∨ 2*a≤2*(H-a)+8*a+20*ρ-8*τ+4+14*y:=by
  clear * - ha tt mh hn mn hy weak no hh big d pol paid
  rcases hh with h|h|h|h|h <;> omega
 by_cases de:8*a+20*ρ-8*τ= 0
 · have hH:=(pos (by clear * - big;omega) de).1
   have st:2≤a→3≤t→3*t+(a+y+ρ-2*τ)≤4:=by
    intro aa th
    by_contra! n
    apply law.stop3 (by clear * - jl;omega) (by clear * - de aa big hy;omega) (by clear * - de aa big hy hH;omega)
       (by clear * - de aa hy;omega) (by clear * - de hy;omega) _ th (by unfold root1;clear * - n az sz;omega)
    unfold levelBudget64
    clear * - de aa th big hy
    omega
   have par:a%2=0:=by clear * - de az hy dv;omega
   have lowt:3*a≤2*t+2:=by clear * - tt hH de hy ab;omega
   have left:70500*τ≤217050*a+389099:=by
    clear * - ha tt hn mn hy no lowt paid de big hH weak dv par
    rcases paid with h|h <;> omega
   have right:51*a≤16*τ+70:=by clear * - st de big lowt hy;omega
   have pat:(τ-a-0)%10=0:=by clear * - de az hy dv;omega
   have lim:τ<320:=by clear * - left right;omega
   have vals:τ=64∨τ=128∨τ=192∨τ=256:=by clear * - dv big lim;omega
   rcases vals with rfl|rfl|rfl|rfl
   · clear * - left right pat;omega
   · clear * - left right pat;omega
   · clear * - left right pat;omega
   · clear * - left right pat;omega
 have ge16: 4≤8*a+20*ρ-8*τ:=by clear * - d de;omega
 clear * - ha tt mh hn mn hy weak no big ge16 pol ab paid
 omega
theorem certu3x64hi {h:ℤ} {l:ℕ} (level:64∣h) (jl:l=3):
 CheckCut72 ⟨511200,152800,-242400,395600,0,0,65900⟩ steep69 h l:=by
 intro k a H ρ τ y t φ i m row dv pole
 have hi:=row.nn;have hm:=row.mn;have cap:=row.kind
 have dw:=dvd_trans level dv
 interval_cases k
 ·have c:=cu3x64hi_0 row dw jl pole;simp [steep69,Rate.pen,Rate.node,Mix.eval];omega
 ·have c:=cu3x64hi_1 row dw jl pole;simp [steep69,Rate.pen,Rate.node,Mix.eval];omega
 ·have c:=cu3x64hi_2 row dw jl pole;simp [steep69,Rate.pen,Rate.node,Mix.eval];omega
 ·have c:=cu3x64hi_3 row dw jl pole;simp [steep69,Rate.pen,Rate.node,Mix.eval];omega
 ·have c:=cu3x64hi_4 row dw jl pole;simp [steep69,Rate.pen,Rate.node,Mix.eval];omega
theorem payu3x64hi {W A R H Y₀ S U C B n0 n1 v den E i m h:ℤ} {l:ℕ}
 (b:Bounds W A R H Y₀ S U C B)
 (invoice:∀ (p:Mix) (r:Rate),CheckCut72 p r h l→
    r.total (p.eval (8*A+20*R-8*(262144+U)) H A Y₀ (262144+U) C B) n0 n1 v den E i m)
 (level:64∣h) (jl:l=3):
 Rate.paid steep69 4089580 W n0 n1 v den E i m:=by
 have data:=invoice _ _ (certu3x64hi level jl)
 obtain ⟨hm,hu,hy,he,hc,hn,hb,ha⟩:=b
 unfold Rate.paid;simp only[Rate.total,Mix.eval] at data
 rcases ha with ha|ha<;>linarith only[hm,hu,hy,he,hc,hn,hb,data,ha]
end ProximityPrize.SubmissionBinaryLower.BetaDirect6430.J60
end ProofsBetaLocal64u3x64hi
