import ProximityPrize.SubmissionBinaryLower.BetaMarkedRate70
local macro "om955" xs:ident* : tactic => `(tactic| (clear * - $xs*; omega))
set_option Elab.async false
set_option linter.all false
section ProofsBetaFifteen62
namespace ProximityPrize.SubmissionBinaryLower.ufn.J60
open ubQ.Jet60
set_option maxRecDepth 7000
set_option maxHeartbeats 4300000
theorem uBYC {l:ℕ} {a H ρ τ y t φ i m:ℤ}
 (s:Site 0 l a H ρ τ y t φ i m) (dv:32∣τ) (jl:l=3) (pole:Pole72 a H ρ τ):
 771437*(a%2)≤508713*(8*a+20*ρ-8*τ)+183202*H-252906*a-32189*τ+49000*max 0 (τ-32)+34917*φ+7322290+155522*i+942187*m+1228302*y:=by
 have ha:=s.ha;have ht:=s.ht;have tt:=s.intt;have hn:=s.nn;have mn:=s.mn
 have mh:=s.low (by decide)
 obtain ⟨d,pol⟩:=s.z rfl
 have hy:=s.node (by decide)
 have f:=s.fl (by omega)
 have pl:=f.u jl
 have weak:-1≤φ:=by (om955 pl)
 have az:=f.az (by omega)
 by_cases zero:τ=0
 · subst τ
   simp at hy pol
   subst y
   by_cases low:8*a+20*ρ= -12
   ·have aa:a=1:=by (om955 low pol ha)
    have rr:ρ= -1:=by (om955 low aa)
    subst a;subst ρ
    clear * - tt pl mh hn mn
    by_cases hm:H= -1
    ·have et:t=0:=by omega
     subst t;omega
    ·omega
   clear * - d ha low pol mh weak hn mn
   omega
 have big:32≤τ:=by (om955 dv ht zero)
 rw [ite_eq_left (by omega:0<τ)] at hy
 have pol68:a≤8*a+20*ρ-8*τ∨4*a≤8*a+20*ρ-8*τ+4*H+16:=by (om955 pol hy big)
 have cc68:=clip72 s (by omega) (by om955 dv big) rfl (by omega) (by omega) pol68 pole (by omega)
 rw [max_eq_right (by omega:0≤τ-32)]
 by_cases lo:8*a+20*ρ-8*τ= -12
 · have par:a%2=0:=by (om955 az hy dv lo)
   clear * - par lo mh pol hy big weak hn mn cc68
   omega
 have more:-8≤8*a+20*ρ-8*τ:=by (om955 d lo)
 clear * - more mh pol hy big weak hn mn cc68
 omega
theorem uBYD {l:ℕ} {a H ρ τ y t φ i m:ℤ}
 (s:Site 1 l a H ρ τ y t φ i m) (dv:32∣τ) (jl:l=3) (pole:Pole72 a H ρ τ):
 771437*(a%2)≤508713*(8*a+20*ρ-8*τ)+183202*H-252906*a-32189*τ+49000*max 0 (τ-32)+34917*φ+3640208+155522*i+942187*m+1228302*y:=by
 have ha:=s.ha;have ht:=s.ht;have tt:=s.intt;have hn:=s.nn;have mn:=s.mn
 have mh:=s.low (by decide)
 obtain ⟨d,pol,pos,first,tr⟩:=s.o rfl
 have pay:=s.one rfl
 have hy:=s.node (by decide)
 have f:=s.fl (by omega)
 have pl:=f.u jl
 have weak:-1≤φ:=by (om955 pl)
 by_cases zero:τ=0
 · subst τ
   have az:=f.az (by omega)
   have sz:=f.sz (by omega)
   have rz:=f.rz (by omega)
   simp at hy pol ⊢;subst y
   have z0:8*a+20*ρ-8*0≠ -8:=fun e=>by have h:=(pos e).1;omega
   have z1:8*a+20*ρ-8*0= -4→a=7→5≤H:=fun e=>(first e).1 rfl
   clear * - ha hn mn d pol weak tt mh az sz rz z0 z1
   by_cases z:8*a+20*ρ= -4 <;> omega
 have big:8≤τ:=by (om955 dv ht zero)
 rw [ite_eq_left (by omega:0<τ)] at hy
 have pol68:a≤8*a+20*ρ-8*τ∨4*a≤8*a+20*ρ-8*τ+4*H+16:=by (om955 pol hy big)
 have cc68:=clip72 s (by omega) (by om955 dv big) rfl (by omega) (by omega) pol68 pole (by omega)
 by_cases low:8*a+20*ρ-8*τ= -8
 · have hard:=s.hard (by omega) big (by omega)
   have hh:=(pos low).2
   have up:32≤τ:=by (om955 big dv)
   have az:=f.az (by omega)
   have rz:=f.rz (by omega)
   have sz:=f.sz (by omega)
   have hrz:(a+y+ρ-2*τ+t)%4=0:=by (om955 az sz rz)
   have third:=hard.third jl
   unfold root2 root1 at third
   rw[max_eq_right (by omega:0≤τ-32)]
   by_contra! no
   have hi:H-a≤11:=by
    have pattern70:64≤τ ∨ a≤11 ∨ 21≤a:=by
     have phase:τ=32∨64≤τ:=by (om955 dv up)
     rcases phase with rfl|h
     ·(om955 az hy low)
     ·exact Or.inl h
    have uAjZ:H-a≤11∨13≤H-a:=by (om955 tt hy)
    clear * - no low weak hy hn mn up cc68 pattern70 uAjZ
    rcases cc68 with c|c|c|c|c <;> omega
   have ab:a≤H-a+5:=by
    clear * - low hh hi ha hy up cc68
    rcases cc68 with c|c|c|c|c <;> omega
   have ts:τ=32∨τ=64∨τ=96:=by (om955 no low weak hy hn mn hh up dv ab)
   have odd:=hard.odd (by omega)
   unfold root1 at odd
   rcases ts with rfl|rfl|rfl
   · have span:a=1∨a=11:=by (om955 az hy low ha ab hi)
     clear * - span odd third low tt hy no hn mn weak ab hh hrz pay
     rcases span with rfl|rfl <;> omega
   · have span:a=3:=by (om955 az hy low ha ab no hn mn weak)
     clear * - span third low tt hy no hn mn weak hh hrz pay
     omega
   · have span:a=5:=by (om955 az hy low ha ab no hn mn weak)
     have charge:=hard.tip (by omega) (by omega)
       (by om955 span tt hy low no hn mn weak) (by om955 span hy low)
     clear * - span charge low hy no mn hn weak hh
     omega
 have up:32≤τ:=by (om955 big dv)
 have more: -4≤8*a+20*ρ-8*τ:=by (om955 d low)
 have tied72:8*a+20*ρ-8*τ= -4→a≤H+1:=by (om955 tt hy pol up ha)
 clear * - up more ha mh pol weak hn mn hy cc68 tied72
 by_cases near72:8*a+20*ρ-8*τ= -4
 · have h72:=tied72 near72
   have cut:a≤5∨6≤a:=by omega
   clear * - cut h72 near72 up weak hn mn hy cc68
   rcases cut with h|h <;> rcases cc68 with c|c|c|c|c <;> omega
 have ge72:0≤8*a+20*ρ-8*τ:=by omega
 clear * - up ge72 ha mh pol weak hn mn hy cc68
 rcases cc68 with c|c|c|c|c <;> omega
theorem uBYE {l:ℕ} {a H ρ τ y t φ i m:ℤ}
 (s:Site 2 l a H ρ τ y t φ i m) (dv:32∣τ) (jl:l=3) (pole:Pole72 a H ρ τ):
 771437*(a%2)+(if 1≤a then 39378 else 0)≤508713*(8*a+20*ρ-8*τ)+183202*H-252906*a-32189*τ+49000*max 0 (τ-32)+34917*φ+155522*i+942187*m+1228302*y:=by
 have ha:=s.ha;have ht:=s.ht;have tt:=s.intt;have hn:=s.nn;have mn:=s.mn
 have mh:=s.mid (by decide)
 obtain ⟨d,pol,pos,tr1,tr2,tr3⟩:=s.d rfl
 have pay:=s.two rfl
 have hy:=s.node (by decide)
 have f:=s.fl (by omega)
 have pl:=f.u jl
 have weak:-1≤φ:=by (om955 pl)
 by_cases zero:τ=0
 · subst τ;grind -ring (liaSteps:=2500)
 have big:8≤τ:=by (om955 dv ht zero)
 rw [ite_eq_left (by omega:0<τ)] at hy
 have pol68:a≤8*a+20*ρ-8*τ∨4*a≤8*a+20*ρ-8*τ+4*H+16:=by (om955 pol hy big)
 have cc68:=clip72 s (by omega) (by om955 dv big) rfl (by omega) (by omega) pol68 pole (by omega)
 by_cases low:8*a+20*ρ-8*τ= 0
 · have hard:=s.hard (by omega) big (by omega)
   have hh:=(pos low).1 (by omega)
   have up:32≤τ:=by (om955 big dv)
   have az:=f.az (by omega)
   have rz:=f.rz (by omega)
   have sz:=f.sz (by omega)
   have hrz:(a+y+ρ-2*τ+t)%4=0:=by (om955 az sz rz)
   have third:=hard.third jl
   unfold root2 root1 at third
   rw[max_eq_right (by omega:0≤τ-32)]
   by_contra! no
   have ao:a%2=1:=by (om955 az hy low dv)
   have ip:1 ≤ i :=pay (by om955 ha ao) (by om955 ha hh) (by om955 big)
   have hi:H-a≤9:=by
    clear * - no low weak hy ip mn up cc68 tt hh ha
    rcases cc68 with c|c|c|c|c <;> omega
   have ab:a≤H-a+9:=by
    clear * - low hh hi ha hy up cc68
    rcases cc68 with c|c|c|c|c <;> omega
   have ts:τ=32∨τ=64:=by (om955 no low weak hy ip mn hh up dv ab)
   rcases ts with rfl|rfl
   · have span:a=7∨a=17:=by (om955 az hy low ha ab hi)
     clear * - span third low tt hy no hn mn weak ab hh hrz pay
     rcases span with rfl|rfl <;> omega
   · have span:a=9:=by (om955 az hy low ha ab no ip mn weak)
     clear * - span third low tt hy no hn mn weak ab hh hrz pay
     omega
 have up:32≤τ:=by (om955 big dv)
 have more: 4≤8*a+20*ρ-8*τ:=by (om955 d low)
 clear * - up more ha mh pol weak hn mn hy cc68
 by_cases near72:8*a+20*ρ-8*τ=4
 · have cut:a≤3 ∨ a=4 ∨ 5≤a:=by omega
   rcases cut with h|h|h <;> rcases cc68 with c|c|c|c|c <;> omega
 have ge72:8≤8*a+20*ρ-8*τ:=by omega
 clear * - up ge72 ha mh pol weak hn mn hy cc68
 rcases cc68 with c|c|c|c|c <;> omega
theorem uBYF {l:ℕ} {a H ρ τ y t φ i m:ℤ}
 (s:Site 3 l a H ρ τ y t φ i m) (dv:32∣τ) (jl:l=3) (pole:Pole72 a H ρ τ):
 771437*(a%2)≤508713*(8*a+20*ρ-8*τ)+183202*H-252906*a-32189*τ+49000*max 0 (τ-32)+34917*φ-3965147+1228302*y:=by
 have ha:=s.ha;have ht:=s.ht;have tt:=s.intt;have hn:=s.nn;have mn:=s.mn
 have mh:=s.mid (by decide)
 obtain ⟨d,sim,tr⟩:=s.tri rfl
 have hy:=s.node (by decide)
 have f:=s.fl (by omega)
 have pl:=f.u jl
 have weak:-1≤φ:=by (om955 pl)
 grind -ring (liaSteps:=2500)
theorem uBYG {l:ℕ} {a H ρ τ y t φ i m:ℤ}
 (s:Site 4 l a H ρ τ y t φ i m) (dv:32∣τ) (jl:l=3) (pole:Pole72 a H ρ τ):
 771437*(a%2)≤508713*(8*a+20*ρ-8*τ)+183202*H-252906*a-32189*τ+49000*max 0 (τ-32)+34917*φ:=by
 have ha:=s.ha;have ht:=s.ht;have tt:=s.intt;have hn:=s.nn;have mn:=s.mn
 have mh:=s.mid (by decide)
 obtain ⟨⟨yl,yh⟩,yu,d,do0,pol,pos,mi,tr1,tr2⟩:=s.out rfl
 obtain ⟨_,_,ext0,ext1,ext2,_⟩:=s.extra rfl
 have f:=s.fl (by omega)
 have pl:=f.u jl
 have weak:-1≤φ:=by (om955 pl)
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
   have d4:8*a+20*ρ=4:=by (om955 d dd enough)
   rcases pol with sm|sm
   ·have a3:a=3:=by (om955 d4 sm yh ha)
    omega
   ·omega
 have big:32≤τ:=by (om955 dv ht zero)
 have sy:=yu (by omega)
 have pol68:a≤8*a+20*ρ-8*τ∨4*a≤8*a+20*ρ-8*τ+4*H+16:=by (om955 pol sy big)
 have cc68:=clip72 s (by omega) (by om955 dv big) rfl (by omega) (by omega) pol68 pole (by omega)
 have law:=s.law64 (by om955 jl) (by om955 big)
 rw[max_eq_right (by omega:0≤τ-32)]
 have hrz:(a+y+ρ-2*τ+t)%4=0:=by (om955 az sz rz)
 by_contra! no
 have dd:8*a+20*ρ-8*τ=0∨8*a+20*ρ-8*τ=4:=by
  have even72:a%2=1→1≤H:=by (om955 tt sy mh)
  clear * - no d weak big pol sy mh cc68 even72
  by_cases e:8*a+20*ρ-8*τ=8
  · have cut:a≤7 ∨ a=8 ∨ 9≤a:=by omega
    rcases cut with h|h|h <;> rcases cc68 with c|c|c|c|c <;> omega
  rcases cc68 with c|c|c|c|c <;> omega
 have hi:H-a≤19:=by
  have phase70:8*a+20*ρ-8*τ=0→a%2=0:=by
   intro de
   (om955 az sy de dv)
  clear * - dd big no weak cc68 sy phase70 ha
  rcases cc68 with c|c|c|c|c <;> omega
 have lo: -4≤H-a:=by (om955 dd pol sy mh)
 have ab:4*a≤8*a+20*ρ-8*τ ∨ 2*a≤2*(H-a)+(8*a+20*ρ-8*τ)+4:=by
  by_cases cut:4*a≤8*a+20*ρ-8*τ
  · exact Or.inl cut
  right
  have q:=law.cap (by omega) (by om955 dd ha sy big)
    (by om955 dd ha sy big lo) (by om955 cut sy)
  unfold ufA at q
  clear * - dd tt ha big hi sy q
  omega
 rcases dd with de|de
 · have hH:=(pos (by omega) de).1
   have pat:(τ-a)%10=0:=by (om955 az sy de dv)
   have low:τ≤96:=by (om955 dv big pat no weak de hH ab)
   have ts:τ=32∨τ=64∨τ=96:=by (om955 low dv big)
   rcases ts with rfl|rfl|rfl
   · have rest:a=2∧ρ=12∧(t=2∨t=6):=by
      have small:a≤12:=by (om955 pat ha no weak de ab)
      have vals:a=2∨a=12:=by (om955 pat ha small)
      clear * - vals hH no weak de ab sy hrz tt sz
      rcases vals with rfl|rfl <;>omega
     obtain ⟨rfl,rfl,small|large⟩:=rest
     · exact ext2 de (by omega) (by omega) (by omega) rfl rfl
     · subst t;subst y
       have paid:=law.three jl
       norm_num[fee64,ufA,root2,root1] at paid
       clear * - paid no tt
       omega
   · have sm:a=4:=by (om955 ha pat no weak de ab)
     clear * - hH no weak de ab hrz sy tt sz sm
     subst a
     omega
   · clear * - ha hH pat no weak de ab hrz sy tt sz
     omega
 · have pat:(τ-a-7)%10=0:=by (om955 az sy de dv)
   have ts:τ=32∨τ=64:=by (om955 de big dv lo no weak ab pol sy mh)
   clear * - de ts pat ha tt sy pol hrz no weak ab
   rcases ts with rfl|rfl <;> omega
def mix15:Mix:=⟨508713,183202,-252906,0,-32189,49000,34917⟩
theorem node15 {k l:ℕ} {a H ρ τ y t φ i m h:ℤ}
 (row:Site k l a H ρ τ y t φ i m) (cap:k≤3) (level:h=32) (dv:h∣τ) (jl:l=3) (pole:Pole72 a H ρ τ):
 uka.den*(a%2)+uka.pen k a ≤
 mix15.eval (8*a+20*ρ-8*τ) H a y τ (max 0 (τ-h)) φ+uka.node k+(uka.i*i+uka.m*m)+1228302*y:=by
 subst h
 interval_cases k
 ·have c:=uBYC row dv jl pole;simp[uka,mix15,Rate.pen,Rate.node,Mix.eval];omega
 ·have c:=uBYD row dv jl pole;simp[uka,mix15,Rate.pen,Rate.node,Mix.eval];omega
 ·have c:=uBYE row dv jl pole;simp[uka,mix15,Rate.pen,Rate.node,Mix.eval];omega
 ·have hi:=row.nn;have hm:=row.mn;have c:=uBYF row dv jl pole;simp[uka,mix15,Rate.pen,Rate.node,Mix.eval];omega

theorem uCdT {l:ℕ} {a H ρ τ y t φ i m h:ℤ}
 (s:Site 4 l a H ρ τ y t φ i m) (level:h=32) (dv:h∣τ) (jl:l=3) (pole:Pole72 a H ρ τ):
 uka.den*(a%2) ≤ mix15.eval (8*a+20*ρ-8*τ) H a y τ (max 0 (τ-h)) φ:=by
 subst h
 have c:=uBYG s dv jl pole
 simp only[uka,mix15,Mix.eval]
 omega
theorem cost15 {W A R H Y₀ S U C B n0 n1 v den E i m Yn:ℤ}
 (b:Bounds W A R H Y₀ S U C B) (narrow:3*Yn≤S+4550)
 (data:uka.den*den+uka.e*E ≤
 mix15.eval (8*A+20*R-8*(262144+U)) H A Y₀ (262144+U) C B+
 (uka.z*n0+uka.o*n1-uka.v*v)+(uka.i*i+uka.m*m)+1228302*Yn):
 Rate.paid uka 4094787 W n0 n1 v den E i m:=by
 obtain ⟨hm,hu,hy,he,hc,hn,hb,ha⟩:=b
 unfold Rate.paid
 simp only [mix15,Mix.eval] at data
 rcases ha with ha|ha<;>linarith only[hm,hu,hy,he,hc,hn,hb,data,ha,narrow]
end ProximityPrize.SubmissionBinaryLower.ufn.J60
end ProofsBetaFifteen62

section ProofsBetaLocal64high32L4
namespace ProximityPrize.SubmissionBinaryLower.ufn.J60
open ubQ.Jet60
set_option maxRecDepth 7000
set_option maxHeartbeats 6000000
theorem uBdJ {l:ℕ} {a H ρ τ y t φ i m:ℤ}
 (s:Site 0 l a H ρ τ y t φ i m) (dv:32∣τ) (jl:l=4) (pole:Pole72 a H ρ τ):
 820237*(a%2)≤506993*(8*a+20*ρ-8*τ)+95434*H-151378*a-20362*τ+40091*max 0 (τ-32)+7150967+148104*i+912789*m:=by
 have ha:=s.ha;have ht:=s.ht;have tt:=s.intt;have hn:=s.nn;have mn:=s.mn
 have mh:=s.low (by decide)
 have f:=s.fl (by omega)
 have az:=f.az (by omega)
 have sz:=f.sz (by omega)
 have rz:=f.rz (by omega)
 have hrz:(a+y+ρ-2*τ+t)%4=0:=by (om955 az sz rz)
 have uz:=f.uz (by omega)
 have hru:(a+y+ρ-2*τ+3*t)%8=0:=by (om955 az sz rz uz)
 obtain ⟨d,pol⟩:=s.z rfl
 have hy:=s.node (by decide)
 by_cases zero:τ=0
 · subst τ
   simp at hy pol ⊢;subst y
   clear * - ha tt hn mn mh d pol hrz az sz hru
   omega
 have big:32≤τ:=by (om955 dv ht zero)
 rw[max_eq_right (by omega:0≤τ-32)]
 rw[ite_eq_left (by omega:0<τ)] at hy
 have pol68:a≤8*a+20*ρ-8*τ∨4*a≤8*a+20*ρ-8*τ+4*H+16:=by (om955 pol hy big)
 have cc68:=clip72 s (by omega) (by om955 dv big) rfl (by omega) (by omega) pol68 pole (by omega)
 rcases pol with ⟨z,_⟩|⟨_,pol⟩
 · omega
 by_cases de:8*a+20*ρ-8*τ= -12
 · have steps:=s.law64 (by om955 jl) (by om955 big)
   have stop:2≤a→3≤t→t+(a+y+ρ-2*τ+t)/2≤2:=by
    intro aa th
    by_contra! n
    apply steps.stop3 (by omega) (by om955 de aa big hy) (by om955 de aa big hy mh pol)
      (by om955 de aa hy) (by om955 de hy) _ th n
    unfold ufA
    clear * - de aa th big hy
    omega
   have stopB:2≤a→3≤t→t+((a+y+ρ-2*τ+t)/2+t)/2≤2:=by
    intro aa th
    by_contra! n
    apply steps.stop (by omega) (by om955 de aa big hy) (by om955 de aa big hy mh pol)
      (by om955 de aa hy) (by om955 de hy) _ th n
    unfold ufA
    clear * - de aa th big hy
    omega
   have compact64:4*a≤τ+4:=by (om955 ha pol mh big de hy tt stopB)
   have pattern64:(τ-a-4)%10=0:=by (om955 az hy de dv)
   clear * - ha hn mn tt mh de dv big hy pol hru stopB compact64 pattern64
   by_contra! no
   have top:τ≤95:=by (om955 ha hn mn mh de big hy pol dv pattern64 no compact64 pattern64)
   have branches:τ=32∨τ=64:=by (om955 big dv top)
   rcases branches with rfl|rfl
   · have pick64:a=8:=by (om955 ha compact64 pattern64)
     rcases pick64 with rfl;omega
   · have pick64:a=0∨a=10:=by (om955 ha compact64 pattern64)
     rcases pick64 with rfl|rfl <;> omega

 have ge8:-8≤8*a+20*ρ-8*τ:=by (om955 de d)
 clear * - ha hn mn mh ge8 big hy pol cc68
 omega
theorem uBdK {l:ℕ} {a H ρ τ y t φ i m:ℤ}
 (s:Site 1 l a H ρ τ y t φ i m) (dv:32∣τ) (jl:l=4) (pole:Pole72 a H ρ τ):
 820237*(a%2)≤506993*(8*a+20*ρ-8*τ)+95434*H-151378*a-20362*τ+40091*max 0 (τ-32)+3537957+148104*i+912789*m:=by
 have ha:=s.ha;have ht:=s.ht;have tt:=s.intt;have hn:=s.nn;have mn:=s.mn
 have mh:=s.low (by decide)
 have f:=s.fl (by omega)
 have az:=f.az (by omega)
 have sz:=f.sz (by omega)
 have rz:=f.rz (by omega)
 have hrz:(a+y+ρ-2*τ+t)%4=0:=by (om955 az sz rz)
 have uz:=f.uz (by omega)
 have hru:(a+y+ρ-2*τ+3*t)%8=0:=by (om955 az sz rz uz)
 obtain ⟨d,pol,pos,first,tr⟩:=s.o rfl
 have hy:=s.node (by decide)
 by_cases zero:τ=0
 · subst τ
   simp at hy pol ⊢;subst y
   have ex:8*a+20*ρ-8*0≠ -8:=by intro hh;have:=(pos hh).1;omega
   have first0:8*a+20*ρ-8*0= -4→a=7→5≤H:=fun eq=> (first eq).1 rfl
   clear * - ha tt hn mn mh d pol hrz az sz hru ex first0
   by_cases neg:8*a+20*ρ= -4
   ·have aa:a=7:=by (om955 ha neg az pol)
    subst a
    omega
   ·have ge0:0≤8*a+20*ρ:=by (om955 d ex neg)
    clear * - ha hn mn mh ge0 pol
    omega
 have big:32≤τ:=by (om955 dv ht zero)
 rw[max_eq_right (by omega:0≤τ-32)]
 rw[ite_eq_left (by omega:0<τ)] at hy
 have pol68:a≤8*a+20*ρ-8*τ∨4*a≤8*a+20*ρ-8*τ+4*H+16:=by (om955 pol hy big)
 have cc68:=clip72 s (by omega) (by om955 dv big) rfl (by omega) (by omega) pol68 pole (by omega)
 rcases pol with ⟨z,_⟩|⟨_,pol⟩
 · omega
 by_cases de:8*a+20*ρ-8*τ= -8
 · have hH:=(pos de).2
   have pay:2≤a→1≤ i:=fun aa=>s.one rfl aa (by om955 aa hH) (by om955 big)
   have steps:=s.law64 (by om955 jl) (by om955 big)
   have stop:2≤a→3≤t→t+(a+y+ρ-2*τ+t)/2≤2:=by
    intro aa th
    by_contra! n
    apply steps.stop3 (by omega) (by om955 de aa big hy) (by om955 de aa big hy mh pol)
      (by om955 de aa hy) (by om955 de hy) _ th n
    unfold ufA
    clear * - de aa th big hy
    omega
   have stopB:2≤a→3≤t→t+((a+y+ρ-2*τ+t)/2+t)/2≤2:=by
    intro aa th
    by_contra! n
    apply steps.stop (by omega) (by om955 de aa big hy) (by om955 de aa big hy mh pol)
      (by om955 de aa hy) (by om955 de hy) _ th n
    unfold ufA
    clear * - de aa th big hy
    omega
   have cp:2≤a→4*(ufA a ρ τ y t-1-t)≤4:=by
    intro aa
    have b:=steps.cap (by omega) (by om955 de aa big hy) (by om955 de aa big hy mh pol) (by om955 de aa hy)
    rw[de,hy] at b
    rw[hy];(om955 b)
   have tip:2≤a→3*a≤2*t+4:=by
    intro aa
    have b:=cp aa
    unfold ufA at b
    have st:=stop aa (by om955 aa hH tt hy)
    clear * - de aa b big hy st tt hH
    omega
   have hard:=s.hard (by omega) (by omega) (Or.inl ⟨rfl,de⟩)
   have odd:=hard.odd (by omega)
   simp only [root1] at odd
   have more:=hard.more (by omega)
   simp only [root2,root1] at more
   have small:2*a≤τ:=by (om955 de ha hH big tt hy stop)
   have residue:(τ-a-1)%10=0:=by (om955 de az hy dv)
   have compact64:4*a≤τ+4:=by (om955 ha hH mh big de hy tt stopB)
   have pattern64:(τ-a-1)%10=0:=by (om955 az hy de dv)
   clear * - ha hn mn tt mh de dv big hy hH hru stopB tip more pay compact64 pattern64
   by_contra! no
   have top:τ≤191:=by (om955 ha hn mn mh de big hy hH no compact64 pattern64 tip tt)
   have branches:τ=32∨τ=64∨τ=96∨τ=128∨τ=160:=by (om955 big dv top)
   rcases branches with rfl|rfl|rfl|rfl|rfl
   · have pick64:a=1:=by (om955 ha compact64 pattern64)
     rcases pick64 with rfl;omega
   · have pick64:a=3∨a=13:=by (om955 ha compact64 pattern64)
     rcases pick64 with rfl|rfl <;> omega
   · have pick64:a=5∨a=15∨a=25:=by (om955 ha compact64 pattern64)
     rcases pick64 with rfl|rfl|rfl <;> (om955 hn mn hy tt hH tip hru de no pay)
   · have pick64:a=7∨a=17∨a=27:=by (om955 ha compact64 pattern64)
     rcases pick64 with rfl|rfl|rfl <;> (om955 hn mn hy tt hH tip hru de no pay)
   · have pick64:a=9∨a=19∨a=29∨a=39:=by (om955 ha compact64 pattern64)
     rcases pick64 with rfl|rfl|rfl|rfl <;> (om955 hn mn hy tt hH tip hru de no pay)

 have ge12:-4≤8*a+20*ρ-8*τ:=by (om955 de d)
 by_cases de:8*a+20*ρ-8*τ= -4
 · have bad:=s.fresh1 rfl
   clear * - ha hn mn tt mh de hrz az sz dv big hy pol hru bad cc68
   by_contra! no
   have top:τ≤95:=by clear * - ha hn mn mh de big hy pol no cc68;rcases cc68 with c|c|c|c|c <;>omega
   have branches:τ=32∨τ=64:=by (om955 big dv top)
   have even68:a%2=0:=by (om955 az de hy)
   clear * - branches even68 hn mn mh de hy pol tt no cc68 ha
   rcases cc68 with c|c|c|c|c <;> omega
 have ge16:0≤8*a+20*ρ-8*τ:=by (om955 de ge12)
 clear * - ha hn mn mh ge16 big hy pol cc68
 omega
theorem uBdL {l:ℕ} {a H ρ τ y t φ i m:ℤ}
 (s:Site 2 l a H ρ τ y t φ i m) (dv:32∣τ) (jl:l=4) (pole:Pole72 a H ρ τ):
 820237*(a%2)+(if 1≤a then 72677 else 0)≤506993*(8*a+20*ρ-8*τ)+95434*H-151378*a-20362*τ+40091*max 0 (τ-32)+148104*i+912789*m:=by
 have ha:=s.ha;have ht:=s.ht;have tt:=s.intt;have hn:=s.nn;have mn:=s.mn
 have mh:=s.mid (by decide)
 have f:=s.fl (by omega)
 have az:=f.az (by omega)
 have sz:=f.sz (by omega)
 have rz:=f.rz (by omega)
 have hrz:(a+y+ρ-2*τ+t)%4=0:=by (om955 az sz rz)
 have uz:=f.uz (by omega)
 have hru:(a+y+ρ-2*τ+3*t)%8=0:=by (om955 az sz rz uz)
 obtain ⟨d,pol,pos,mi,tr,n4⟩:=s.d rfl
 have hy:=s.node (by decide)
 by_cases zero:τ=0
 · subst τ
   simp at hy pol ⊢;subst y
   have z0:8*a+20*ρ-8*0=0→a=0:=fun e=>(pos e).2 rfl
   clear * - ha tt hn mn mh d pol hrz az sz hru z0
   omega
 have big:32≤τ:=by (om955 dv ht zero)
 rw[max_eq_right (by omega:0≤τ-32)]
 rw[ite_eq_left (by omega:0<τ)] at hy
 have pol68:a≤8*a+20*ρ-8*τ∨4*a≤8*a+20*ρ-8*τ+4*H+16:=by (om955 pol hy big)
 have cc68:=clip72 s (by omega) (by om955 dv big) rfl (by omega) (by omega) pol68 pole (by omega)
 rcases pol with ⟨z,_⟩|⟨_,pol⟩
 · omega
 by_cases de:8*a+20*ρ-8*τ= 0
 · have hH:=(pos de).1 (by omega)
   have pay:1≤a→1≤ i:=fun aa=>s.two rfl aa (by om955 aa hH) (by om955 big)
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
   have small:2*a≤τ:=by (om955 de ha hH big tt hy plus)
   have residue:(τ-a-5)%10=0:=by (om955 de az hy dv)
   have compact64:4*a≤τ+4:=by (om955 ha hH mh big de hy tt higher)
   have pattern64:(τ-a-5)%10=0:=by (om955 az hy de dv)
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
   have branches:τ=32∨τ=64∨τ=96∨τ=128:=by (om955 big dv top)
   rcases branches with rfl|rfl|rfl|rfl
   · have pick64:a=7:=by (om955 ha compact64 pattern64)
     rcases pick64 with rfl;omega
   · have pick64:a=9:=by (om955 ha compact64 pattern64)
     rcases pick64 with rfl;omega
   · have pick64:a=1∨a=11∨a=21:=by (om955 ha compact64 pattern64)
     obtain rfl|rfl|rfl:=pick64
     · omega
     · have fix:t=14:=by (om955 hn mn hH pay no hru de tt hy)
       exact invalid (by decide) (by omega) (by om955 de hy)
     · omega
   · have pick64:a=3∨a=13∨a=23∨a=33:=by (om955 ha compact64 pattern64)
     rcases pick64 with rfl|rfl|rfl|rfl <;> omega

 have ge20:4≤8*a+20*ρ-8*τ:=by (om955 de d)
 by_cases de:8*a+20*ρ-8*τ= 4
 · clear * - ha hn mn tt mh de hrz az sz dv big hy pol hru cc68
   by_contra! no
   have top:τ≤95:=by clear * - ha hn mn mh de big hy pol no cc68;rcases cc68 with c|c|c|c|c <;>omega
   have branches:τ=32∨τ=64:=by (om955 big dv top)
   have even68:a%2=0:=by (om955 az de hy)
   clear * - branches even68 hn mn mh de hy pol tt no cc68 ha
   rcases cc68 with c|c|c|c|c <;> omega
 have ge24:8≤8*a+20*ρ-8*τ:=by (om955 de ge20)
 clear * - ha hn mn mh ge24 big hy pol cc68
 omega
theorem uBdM {l:ℕ} {a H ρ τ y t φ i m:ℤ}
 (s:Site 3 l a H ρ τ y t φ i m) (dv:32∣τ) (jl:l=4) (pole:Pole72 a H ρ τ):
 820237*(a%2)≤506993*(8*a+20*ρ-8*τ)+95434*H-151378*a-20362*τ+40091*max 0 (τ-32)-3881737:=by
 have ha:=s.ha;have ht:=s.ht;have tt:=s.intt;have hn:=s.nn;have mn:=s.mn
 have mh:=s.mid (by decide)
 have f:=s.fl (by omega)
 have az:=f.az (by omega)
 have sz:=f.sz (by omega)
 have rz:=f.rz (by omega)
 have hrz:(a+y+ρ-2*τ+t)%4=0:=by (om955 az sz rz)
 have uz:=f.uz (by omega)
 have hru:(a+y+ρ-2*τ+3*t)%8=0:=by (om955 az sz rz uz)
 obtain ⟨d,sim,tr⟩:=s.tri rfl
 have hy:=s.node (by decide)
 clear * - ha ht tt mh d sim hy
 omega
theorem uBdN {l:ℕ} {a H ρ τ y t φ i m:ℤ}
 (s:Site 4 l a H ρ τ y t φ i m) (dv:32∣τ) (jl:l=4) (pole:Pole72 a H ρ τ):
 820237*(a%2)≤506993*(8*a+20*ρ-8*τ)+95434*H-151378*a-20362*τ+40091*max 0 (τ-32):=by
 have ha:=s.ha;have ht:=s.ht;have tt:=s.intt;have hn:=s.nn;have mn:=s.mn
 have mh:=s.mid (by decide)
 have f:=s.fl (by omega)
 have az:=f.az (by omega)
 have sz:=f.sz (by omega)
 have rz:=f.rz (by omega)
 have hrz:(a+y+ρ-2*τ+t)%4=0:=by (om955 az sz rz)
 have uz:=f.uz (by omega)
 have hru:(a+y+ρ-2*τ+3*t)%8=0:=by (om955 az sz rz uz)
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
 have big:32≤τ:=by (om955 dv ht zero)
 rw[max_eq_right (by omega:0≤τ-32)]
 have hy:=yu (by omega)
 have pol68:a≤8*a+20*ρ-8*τ∨4*a≤8*a+20*ρ-8*τ+4*H+16:=by (om955 pol hy big)
 have cc68:=clip72 s (by omega) (by om955 dv big) rfl (by omega) (by omega) pol68 pole (by omega)
 by_cases de:8*a+20*ρ-8*τ= 0
 · obtain ⟨hH,ho⟩:=pos (by omega) de
   have ex:3≤a→a≠H:=fun aa eq=>ext1 de eq (by om955 jl) (by om955 jl) (by om955 big) aa
   have ex2:τ=32→a=2→a≠H:=fun et aa eq=>ext2 de eq (by omega) (by omega) et aa
   have steps:=s.law64 (by om955 jl) (by om955 big)
   have stop:2≤a→3≤t→t+(a+y+ρ-2*τ+t)/2≤2:=by
    intro aa th
    by_contra! n
    apply steps.stop3 (by omega) (by om955 de aa big hy) (by om955 de aa big hy mh pol)
      (by om955 de aa hy) (by om955 de hy) _ th n
    unfold ufA
    clear * - de aa th big hy
    omega
   have stopB:2≤a→3≤t→t+((a+y+ρ-2*τ+t)/2+t)/2≤2:=by
    intro aa th
    by_contra! n
    apply steps.stop (by omega) (by om955 de aa big hy) (by om955 de aa big hy mh pol)
      (by om955 de aa hy) (by om955 de hy) _ th n
    unfold ufA
    clear * - de aa th big hy
    omega
   have compact64:4*a≤τ+4:=by (om955 ha hH mh big de hy tt stopB)
   have pattern64:(τ-a-0)%10=0:=by (om955 az hy de dv)
   clear * - ha hn mn tt mh de dv big hy hH hru stopB ex ex2 compact64 pattern64
   by_contra! no
   have top:τ≤255:=by (om955 ha hn mn mh de big hy hH dv pattern64 no compact64 pattern64)
   have branches:τ=32∨τ=64∨τ=96∨τ=128∨τ=160∨τ=192∨τ=224:=by (om955 big dv top)
   rcases branches with rfl|rfl|rfl|rfl|rfl|rfl|rfl
   · have pick64:a=2:=by (om955 ha compact64 pattern64)
     rcases pick64 with rfl;omega
   · have pick64:a=4∨a=14:=by (om955 ha compact64 pattern64)
     rcases pick64 with rfl|rfl <;> omega
   · have pick64:a=6∨a=16:=by (om955 ha compact64 pattern64)
     rcases pick64 with rfl|rfl <;> omega
   · have pick64:a=8∨a=18∨a=28:=by (om955 ha compact64 pattern64)
     rcases pick64 with rfl|rfl|rfl <;> omega

   · have pick64:a=0∨a=10∨a=20∨a=30∨a=40:=by (om955 ha compact64 pattern64)
     rcases pick64 with rfl|rfl|rfl|rfl|rfl <;> omega
   · have pick64:a=2∨a=12∨a=22∨a=32∨a=42:=by (om955 ha compact64 pattern64)
     rcases pick64 with rfl|rfl|rfl|rfl|rfl <;> omega
   · have pick64:a=4∨a=14∨a=24∨a=34∨a=44∨a=54:=by (om955 ha compact64 pattern64)
     rcases pick64 with rfl|rfl|rfl|rfl|rfl|rfl <;> omega
 have ge20:4≤8*a+20*ρ-8*τ:=by (om955 de d)
 by_cases de:8*a+20*ρ-8*τ= 4
 · have steps:=s.law64 (by om955 jl) (by om955 big)
   have stop:2≤a→3≤t→t+(a+y+ρ-2*τ+t)/2≤2:=by
    intro aa th
    by_contra! n
    apply steps.stop3 (by omega) (by om955 de aa big hy) (by om955 de aa big hy mh pol)
      (by om955 de aa hy) (by om955 de hy) _ th n
    unfold ufA
    clear * - de aa th big hy
    omega
   have stopB:2≤a→3≤t→t+((a+y+ρ-2*τ+t)/2+t)/2≤2:=by
    intro aa th
    by_contra! n
    apply steps.stop (by omega) (by om955 de aa big hy) (by om955 de aa big hy mh pol)
      (by om955 de aa hy) (by om955 de hy) _ th n
    unfold ufA
    clear * - de aa th big hy
    omega
   have compact64:4*a≤τ+4:=by (om955 ha pol mh big de hy tt stopB)
   have pattern64:(τ-a-7)%10=0:=by (om955 az hy de dv)
   clear * - ha hn mn tt mh de dv big hy pol hru stopB compact64 pattern64
   by_contra! no
   have top:τ≤95:=by (om955 ha hn mn mh de big hy pol no compact64 pattern64)
   have branches:τ=32∨τ=64:=by (om955 big dv top)
   rcases branches with rfl|rfl
   · have pick64:a=5:=by (om955 ha compact64 pattern64)
     rcases pick64 with rfl;omega
   · have pick64:a=7∨a=17:=by (om955 ha compact64 pattern64)
     rcases pick64 with rfl|rfl <;> omega

 have ge24:8≤8*a+20*ρ-8*τ:=by (om955 de ge20)
 clear * - ha hn mn mh ge24 big hy pol cc68
 omega
theorem uBZ9 {h:ℤ} {l:ℕ} (level:h=32) (jl:l=4):
 u9R ⟨506993,95434,-151378,0,-20362,40091,0⟩ tall h l:=by
 intro k a H ρ τ y t φ i m row dv pole
 have hi:=row.nn;have hm:=row.mn;have cap:=row.kind
 subst h;have dw:=dv
 have bonus68:max 0 (τ-32)≤ucQ 32 τ:=by unfold ucQ;split_ifs <;>omega
 interval_cases k
 ·have c:=uBdJ row dw jl pole;simp [tall,Rate.pen,Rate.node,Mix.eval];omega
 ·have c:=uBdK row dw jl pole;simp [tall,Rate.pen,Rate.node,Mix.eval];omega
 ·have c:=uBdL row dw jl pole;simp [tall,Rate.pen,Rate.node,Mix.eval];omega
 ·have c:=uBdM row dw jl pole;simp [tall,Rate.pen,Rate.node,Mix.eval];omega
 ·have c:=uBdN row dw jl pole;simp [tall,Rate.pen,Rate.node,Mix.eval];omega
theorem uChq {W A R H Y₀ S U C B n0 n1 v den E i m h:ℤ} {l:ℕ}
 (b:Bounds W A R H Y₀ S U C B)
 (invoice:∀ (p:Mix) (r:Rate),u9R p r h l→
    r.total (p.eval (8*A+20*R-8*(262144+U)) H A Y₀ (262144+U) C B) n0 n1 v den E i m)
 (level:h=32) (jl:l=4):
 Rate.paid tall 4076307 W n0 n1 v den E i m:=by
 have data:=invoice _ _ (uBZ9 level jl)
 obtain ⟨hm,hu,hy,he,hc,hn,hb,ha⟩:=b
 unfold Rate.paid;simp only[Rate.total,Mix.eval] at data
 rcases ha with ha|ha<;>linarith only[hm,hu,hy,he,hc,hn,hb,data,ha]
end ProximityPrize.SubmissionBinaryLower.ufn.J60
end ProofsBetaLocal64high32L4

section ProofsBetaLocal64u3x64hi
namespace ProximityPrize.SubmissionBinaryLower.ufn.J60
open ubQ.Jet60
set_option maxRecDepth 7000
set_option maxHeartbeats 3200000
private theorem uAH2 {a ρ τ y t φ r:ℤ} (big:8≤τ)
 (ha:0≤a) (ht:0≤t) (y0:0≤y) (y1:y≤1) (d:-12≤8*a+20*ρ-8*τ)
 (ff:fee64 r t (ufA a ρ τ y t)≤φ):
  -r-1≤φ∨2*φ≥t-r-2:=by
 have z:=show 0≤ufA a ρ τ y t by unfold ufA;omega
 unfold fee64 at ff
 omega
theorem uBjn {l:ℕ} {a H ρ τ y t φ i m:ℤ}
 (s:Site 0 l a H ρ τ y t φ i m) (dv:64∣τ) (jl:l=3) (pole:Pole72 a H ρ τ):
 771437*(a%2)≤511849*(8*a+20*ρ-8*τ)+152608*H-247400*a+390600*y+67639*φ+7322290+155522*i+942187*m:=by
 have ha:=s.ha;have ht:=s.ht;have tt:=s.intt;have hn:=s.nn;have mn:=s.mn
 have mh:=s.low (by decide)
 obtain ⟨d,pol⟩:=s.z rfl
 have hy:=s.node (by decide)
 have f:=s.fl (by om955 jl)
 have pl:=f.u jl
 have weak:-1≤φ:=by (om955 pl)
 by_cases zero:τ=0
 · subst τ;grind -ring (liaSteps:=30000)
 have az:=f.az (by om955 jl)
 have sz:=f.sz (by om955 jl)
 have rz:=f.rz (by om955 jl)
 have big:64≤τ:=by (om955 dv ht zero)
 rw[ite_eq_left (by clear * - big;omega:0<τ)] at hy
 rcases pol with ⟨z,_⟩|⟨_,pol⟩
 · exact False.elim (zero z)
 have law:=s.law64 (by om955 jl) (by om955 big)
 have ht0:0≤t:=by (om955 tt ha mh hy)
 have dd:-12≤8*a+20*ρ-8*τ:=by (om955 d)
 have py:0≤y:=by (om955 hy)
 have yy:y≤1:=by (om955 hy)
 have paid:=uAH2 (by om955 big) ha ht0 py yy dd (law.three jl)
 simp only [root2,root1] at paid
 have paid : -(a+y+ρ-2*τ)-3*t-4≤4*φ ∨ t-(a+y+ρ-2*τ)-8≤8*φ:=by
  (om955 paid)
 have hh:=clip72 s (by omega) (by omega) rfl py yy (by om955 pol hy big d) pole (by omega)
 by_contra! no
 have ab:4*a≤8*a+20*ρ-8*τ+12*y ∨ 2*a≤2*(H-a)+8*a+20*ρ-8*τ+4+14*y:=by
  clear * - ha tt mh hn mn hy weak no hh big d pol paid
  rcases hh with h|h|h|h|h <;> omega
 clear * - ha tt mh hn mn hy weak no big d pol ab paid
 omega
theorem uBjo {l:ℕ} {a H ρ τ y t φ i m:ℤ}
 (s:Site 1 l a H ρ τ y t φ i m) (dv:64∣τ) (jl:l=3) (pole:Pole72 a H ρ τ):
 771437*(a%2)≤511849*(8*a+20*ρ-8*τ)+152608*H-247400*a+390600*y+67639*φ+3640208+155522*i+942187*m:=by
 have ha:=s.ha;have ht:=s.ht;have tt:=s.intt;have hn:=s.nn;have mn:=s.mn
 have mh:=s.low (by decide)
 obtain ⟨d,pol,pos,first,tr⟩:=s.o rfl
 have pay:=s.one rfl
 have hy:=s.node (by decide)
 have f:=s.fl (by om955 jl)
 have pl:=f.u jl
 have weak:-1≤φ:=by (om955 pl)
 have az:=f.az (by om955 jl)
 have sz:=f.sz (by om955 jl)
 have rz:=f.rz (by om955 jl)
 have hrz:(a+y+ρ-2*τ+t)%4=0:=by (om955 az sz rz)
 by_cases zero:τ=0
 · subst τ
   simp at hy pol ⊢;subst y
   have start72:-4≤8*a+20*ρ:=by (om955 pos d)
   by_cases tight:8*a+20*ρ= -4
   ·have choices:a=2∨a=7:=by (om955 pol tight ha)
    rcases choices with rfl|rfl
    ·(om955 tight hn mn mh weak)
    ·have at7:5≤H:=(first (by omega)).1 rfl rfl
     have tall7:9≤H:=by (om955 at7 tight hrz tt)
     (om955 tight tall7 weak hn mn)
   have good:0≤8*a+20*ρ:=by (om955 start72 tight)
   have bound73:8*a+20*ρ=0→a≤10:=by (om955 pol)
   clear * - good pol hn mn mh weak bound73
   by_cases near73:8*a+20*ρ=0 <;> omega
 have big:64≤τ:=by (om955 dv ht zero)
 rw[ite_eq_left (by clear * - big;omega:0<τ)] at hy
 rcases pol with ⟨z,_⟩|⟨_,pol⟩
 · exact False.elim (zero z)
 have law:=s.law64 (by om955 jl) (by om955 big)
 have ht0:0≤t:=by (om955 tt ha mh hy)
 have dd:-12≤8*a+20*ρ-8*τ:=by (om955 d)
 have py:0≤y:=by (om955 hy)
 have yy:y≤1:=by (om955 hy)
 have paid:=uAH2 (by om955 big) ha ht0 py yy dd (law.three jl)
 simp only [root2,root1] at paid
 have paid : -(a+y+ρ-2*τ)-3*t-4≤4*φ ∨ t-(a+y+ρ-2*τ)-8≤8*φ:=by
  (om955 paid)
 have hh:=clip72 s (by omega) (by omega) rfl py yy (by om955 pol hy big d) pole (by omega)
 by_contra! no
 have ab:4*a≤8*a+20*ρ-8*τ+12*y ∨ 2*a≤2*(H-a)+8*a+20*ρ-8*τ+4+14*y:=by
  clear * - ha tt mh hn mn hy weak no hh big d pol paid
  rcases hh with h|h|h|h|h <;> omega
 by_cases de:8*a+20*ρ-8*τ= -8
 · have hH:=(pos de).2
   have hard:=s.hard (by om955 jl) (by om955 big) (by om955 de)
   have st:2≤a→3≤t→3*t+(a+y+ρ-2*τ)≤4:=by
    intro aa th
    by_contra! n
    apply law.stop3 (by om955 jl) (by om955 de aa big hy) (by om955 de aa big hy hH)
       (by om955 de aa hy) (by om955 de hy) _ th (by unfold root1;om955 n az sz)
    unfold ufA
    clear * - de aa th big hy
    omega
   have claim:=hard.tip (by omega)
   have he:=hard.third jl
   unfold root2 root1 at he
   have odd:=hard.odd (by om955 jl)
   unfold root1 at odd
   have lowt:3*a≤2*t+4:=by (om955 tt hH de hy ab)
   have left:τ=64∨70500*τ≤217050*a+1532880:=by
    by_cases sm:τ=64
    ·exact Or.inl sm
    right
    have up:128≤τ:=by (om955 sm big dv)
    have pat71:(τ-a-1)%10=0:=by (om955 de az hy dv)
    clear * - ha tt hn mn hy no lowt paid de up hH weak dv pat71
    by_contra! fail
    have lim71:τ≤384:=by rcases paid with h|h <;> omega
    have small71:τ=128∨τ=192∨τ=256∨τ=320∨τ=384:=by (om955 lim71 dv up)
    rcases small71 with rfl|rfl|rfl|rfl|rfl <;> rcases paid with h|h <;> omega
   have right:51*a≤16*τ+94:=by (om955 st de big lowt hy)
   have pat:(τ-a-1)%10=0:=by (om955 de az hy dv)
   have lim:τ<896:=by (om955 left right)
   have vals:τ=64∨τ=128∨τ=192∨τ=256∨τ=320∨τ=384∨τ=448∨τ=512∨τ=576∨τ=640∨τ=704∨τ=768∨τ=832:=by (om955 dv big lim)
   rcases vals with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
   · have span:a=3∨a=13:=by (om955 ha right pat)
     clear * - span tt hn mn hy weak no lowt paid hH de st sz pl odd he pay rz claim
     rcases span with rfl|rfl <;> omega
   · have span:a=37:=by (om955 left right pat)
     clear * - span tt hn mn hy weak no lowt paid hH de st sz pl odd he pay rz claim
     subst a;omega
   · have span:a=61:=by (om955 left right pat)
     clear * - span tt hn mn hy weak no lowt paid hH de st sz pl odd he pay rz claim
     subst a;omega
   · (om955 left right pat)
   · have span:a=99:=by (om955 left right pat)
     clear * - span tt hn mn hy weak no lowt paid hH de st sz pl odd he pay rz claim
     subst a;omega
   · (om955 left right pat)
   · (om955 left right pat)
   · have span:a=161:=by (om955 left right pat)
     clear * - span tt hn mn hy weak no lowt paid hH de st sz pl odd he pay rz claim
     subst a;omega
   · (om955 left right pat)
   · (om955 left right pat)
   · (om955 left right pat)
   · (om955 left right pat)
   · (om955 left right pat)
 have ge8: -4≤8*a+20*ρ-8*τ:=by (om955 d de)
 clear * - ha tt mh hn mn hy weak no big ge8 pol ab paid
 omega
theorem uBjp {l:ℕ} {a H ρ τ y t φ i m:ℤ}
 (s:Site 2 l a H ρ τ y t φ i m) (dv:64∣τ) (jl:l=3) (pole:Pole72 a H ρ τ):
 771437*(a%2)+(if 1≤a then 39378 else 0)≤511849*(8*a+20*ρ-8*τ)+152608*H-247400*a+390600*y+67639*φ+155522*i+942187*m:=by
 have ha:=s.ha;have ht:=s.ht;have tt:=s.intt;have hn:=s.nn;have mn:=s.mn
 have mh:=s.mid (by decide)
 obtain ⟨d,pol,pos,tr1,tr2,tr3⟩:=s.d rfl
 have pay:=s.two rfl
 have hy:=s.node (by decide)
 have f:=s.fl (by om955 jl)
 have pl:=f.u jl
 have weak:-1≤φ:=by (om955 pl)
 by_cases zero:τ=0
 · subst τ;grind -ring (liaSteps:=30000)
 have az:=f.az (by om955 jl)
 have sz:=f.sz (by om955 jl)
 have rz:=f.rz (by om955 jl)
 have big:64≤τ:=by (om955 dv ht zero)
 rw[ite_eq_left (by clear * - big;omega:0<τ)] at hy
 rcases pol with ⟨z,_⟩|⟨_,pol⟩
 · exact False.elim (zero z)
 have law:=s.law64 (by om955 jl) (by om955 big)
 have ht0:0≤t:=by (om955 tt ha mh hy)
 have dd:-12≤8*a+20*ρ-8*τ:=by (om955 d)
 have py:0≤y:=by (om955 hy)
 have yy:y≤1:=by (om955 hy)
 have paid:=uAH2 (by om955 big) ha ht0 py yy dd (law.three jl)
 simp only [root2,root1] at paid
 have paid : -(a+y+ρ-2*τ)-3*t-4≤4*φ ∨ t-(a+y+ρ-2*τ)-8≤8*φ:=by
  (om955 paid)
 have hh:=clip72 s (by omega) (by omega) rfl py yy (by om955 pol hy big d) pole (by omega)
 by_contra! no
 have ab:4*a≤8*a+20*ρ-8*τ+12*y ∨ 2*a≤2*(H-a)+8*a+20*ρ-8*τ+4+14*y:=by
  clear * - ha tt mh hn mn hy weak no hh big d pol paid
  rcases hh with h|h|h|h|h <;> omega
 by_cases de:8*a+20*ρ-8*τ= 0
 · have hH:=(pos de).1 (by om955 big)
   have hard:=s.hard (by om955 jl) (by om955 big) (by om955 de)
   have st:2≤a→3≤t→3*t+(a+y+ρ-2*τ)≤4:=by
    intro aa th
    have q:=hard.plus (by om955 jl) aa th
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
   have odd:=hard.odd (by om955 jl)
   unfold root1 at odd
   have lowt:3*a≤2*t+8:=by (om955 tt hH de hy ab)
   have left:70500*τ≤217050*a+1365114:=by
    have pat71:(τ-a-5)%10=0:=by (om955 de az hy dv)
    clear * - ha tt hn mn hy no lowt paid de big hH weak dv pat71 charge az sz rz
    by_contra! fail
    have lim71:τ≤128:=by rcases paid with h|h <;> omega
    have small71:τ=64∨τ=128:=by (om955 lim71 dv big)
    rcases small71 with rfl|rfl <;> rcases paid with h|h <;> omega
   have right:51*a≤16*τ+150:=by (om955 st de big lowt hy)
   have pat:(τ-a-5)%10=0:=by (om955 de az hy dv)
   have lim:τ<896:=by (om955 left right)
   have vals:τ=64∨τ=128∨τ=192∨τ=256∨τ=320∨τ=384∨τ=448∨τ=512∨τ=576∨τ=640∨τ=704∨τ=768∨τ=832:=by (om955 dv big lim)
   rcases vals with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
   · have span:a=19:=by (om955 left right pat)
     clear * - span tt hn mn hy weak no lowt paid hH de st sz pl odd he pay rz claim
     subst a;omega
   · have span:a=43:=by (om955 left right pat)
     clear * - span tt hn mn hy weak no lowt paid hH de st sz pl odd he pay rz claim
     subst a;omega
   · have span:a=57:=by (om955 left right pat)
     clear * - span tt hn mn hy weak no lowt paid hH de st sz pl odd he pay rz claim
     subst a;omega
   · have span:a=81:=by (om955 left right pat)
     clear * - span tt hn mn hy weak no lowt paid hH de st sz pl odd he pay rz claim
     subst a;omega
   · (om955 left right pat)
   · have span:a=119:=by (om955 left right pat)
     clear * - span tt hn mn hy weak no lowt paid hH de st sz pl odd he pay rz claim
     subst a;omega
   · have span:a=143:=by (om955 left right pat)
     clear * - span tt hn mn hy weak no lowt paid hH de st sz pl odd he pay rz claim
     subst a;omega
   · (om955 left right pat)
   · have span:a=181:=by (om955 left right pat)
     clear * - span tt hn mn hy weak no lowt paid hH de st sz pl odd he pay rz claim
     subst a;omega
   · (om955 left right pat)
   · (om955 left right pat)
   · (om955 left right pat)
   · (om955 left right pat)
 have ge16: 4≤8*a+20*ρ-8*τ:=by (om955 d de)
 clear * - ha tt mh hn mn hy weak no big ge16 pol ab paid
 omega
theorem uBjq {l:ℕ} {a H ρ τ y t φ i m:ℤ}
 (s:Site 3 l a H ρ τ y t φ i m) (dv:64∣τ) (jl:l=3) (pole:Pole72 a H ρ τ):
 771437*(a%2)≤511849*(8*a+20*ρ-8*τ)+152608*H-247400*a+390600*y+67639*φ-3965147:=by
 have ha:=s.ha;have ht:=s.ht;have tt:=s.intt;have hn:=s.nn;have mn:=s.mn
 have mh:=s.mid (by decide)
 obtain ⟨d,sim,tr⟩:=s.tri rfl
 have hy:=s.node (by decide)
 have f:=s.fl (by om955 jl)
 have pl:=f.u jl
 have weak:-1≤φ:=by (om955 pl)
 by_cases zero:τ=0
 · subst τ;grind -ring (liaSteps:=30000)
 have big:64≤τ:=by (om955 dv ht zero)
 rw[ite_eq_left (by clear * - big;omega:0<τ)] at hy
 have pol:=sim
 have law:=s.law64 (by om955 jl) (by om955 big)
 have ht0:0≤t:=by (om955 tt ha mh hy)
 have dd:-12≤8*a+20*ρ-8*τ:=by (om955 d)
 have py:0≤y:=by (om955 hy)
 have yy:y≤1:=by (om955 hy)
 have paid:=uAH2 (by om955 big) ha ht0 py yy dd (law.three jl)
 simp only [root2,root1] at paid
 have paid : -(a+y+ρ-2*τ)-3*t-4≤4*φ ∨ t-(a+y+ρ-2*τ)-8≤8*φ:=by
  (om955 paid)
 have hh:=clip72 s (by omega) (by omega) rfl py yy (by om955 pol hy big d) pole (by omega)
 by_contra! no
 have ab:4*a≤8*a+20*ρ-8*τ+12*y ∨ 2*a≤2*(H-a)+8*a+20*ρ-8*τ+4+14*y:=by
  clear * - ha tt mh hn mn hy weak no hh big d pol paid
  rcases hh with h|h|h|h|h <;> omega
 clear * - ha tt mh hn mn hy weak no big d pol ab paid
 omega
theorem uBjr {l:ℕ} {a H ρ τ y t φ i m:ℤ}
 (s:Site 4 l a H ρ τ y t φ i m) (dv:64∣τ) (jl:l=3) (pole:Pole72 a H ρ τ):
 771437*(a%2)≤511849*(8*a+20*ρ-8*τ)+152608*H-247400*a+390600*y+67639*φ:=by
 have ha:=s.ha;have ht:=s.ht;have tt:=s.intt;have hn:=s.nn;have mn:=s.mn
 have mh:=s.mid (by decide)
 obtain ⟨⟨yl,yh⟩,yu,d,do0,pol,pos,mi,tr1,tr2⟩:=s.out rfl
 obtain ⟨_,_,ext0,ext1,ext2,_⟩:=s.extra rfl
 have f:=s.fl (by om955 jl)
 have pl:=f.u jl
 have weak:-1≤φ:=by (om955 pl)
 by_cases zero:τ=0
 · subst τ
   have az:=f.az (by omega)
   have sz:=f.sz (by omega)
   have rz:=f.rz (by omega)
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
   clear * - dd d ha pole mh pol weak yl yh tt alt72 az sz rz
   by_cases enough:8≤8*a+20*ρ
   ·(om955 enough pol mh weak yl yh pole)
   have d4:8*a+20*ρ=4:=by (om955 d dd enough)
   rcases pol with sm|sm
   ·have a3:a=3:=by (om955 d4 sm yh ha)
    omega
   ·have aa:a≤14:=by (om955 alt72 d4 sm)
    have pick:a=3∨a=8∨a=13:=by (om955 aa d4 ha)
    clear * - pick sm d4 weak tt yl yh mh az sz rz
    rcases pick with rfl|rfl|rfl <;> omega
 have az:=f.az (by om955 jl)
 have sz:=f.sz (by om955 jl)
 have rz:=f.rz (by om955 jl)
 have extra:=s.extra rfl
 have big:64≤τ:=by (om955 dv ht zero)
 have hy:=yu (by om955 big)
 have law:=s.law64 (by om955 jl) (by om955 big)
 have ht0:0≤t:=by (om955 tt ha mh hy)
 have dd:-12≤8*a+20*ρ-8*τ:=by (om955 d)
 have py:0≤y:=by (om955 hy)
 have yy:y≤1:=by (om955 hy)
 have paid:=uAH2 (by om955 big) ha ht0 py yy dd (law.three jl)
 simp only [root2,root1] at paid
 have paid : -(a+y+ρ-2*τ)-3*t-4≤4*φ ∨ t-(a+y+ρ-2*τ)-8≤8*φ:=by
  (om955 paid)
 have hh:=clip72 s (by omega) (by omega) rfl py yy (by om955 pol hy big d) pole (by omega)
 by_contra! no
 have ab:4*a≤8*a+20*ρ-8*τ+12*y ∨ 2*a≤2*(H-a)+8*a+20*ρ-8*τ+4+14*y:=by
  clear * - ha tt mh hn mn hy weak no hh big d pol paid
  rcases hh with h|h|h|h|h <;> omega
 by_cases de:8*a+20*ρ-8*τ= 0
 · have hH:=(pos (by om955 big) de).1
   have st:2≤a→3≤t→3*t+(a+y+ρ-2*τ)≤4:=by
    intro aa th
    by_contra! n
    apply law.stop3 (by om955 jl) (by om955 de aa big hy) (by om955 de aa big hy hH)
       (by om955 de aa hy) (by om955 de hy) _ th (by unfold root1;om955 n az sz)
    unfold ufA
    clear * - de aa th big hy
    omega
   have par:a%2=0:=by (om955 de az hy dv)
   have lowt:3*a≤2*t+2:=by (om955 tt hH de hy ab)
   have left:70500*τ≤217050*a+389099:=by
    clear * - ha tt hn mn hy no lowt paid de big hH weak dv par
    rcases paid with h|h <;> omega
   have right:51*a≤16*τ+70:=by (om955 st de big lowt hy)
   have pat:(τ-a-0)%10=0:=by (om955 de az hy dv)
   have lim:τ<320:=by (om955 left right)
   have vals:τ=64∨τ=128∨τ=192∨τ=256:=by (om955 dv big lim)
   rcases vals with rfl|rfl|rfl|rfl
   · (om955 left right pat)
   · (om955 left right pat)
   · (om955 left right pat)
   · (om955 left right pat)
 have ge16: 4≤8*a+20*ρ-8*τ:=by (om955 d de)
 clear * - ha tt mh hn mn hy weak no big ge16 pol ab paid
 omega
theorem uBbo {h:ℤ} {l:ℕ} (level:64∣h) (jl:l=3):
 u9R ⟨511849,152608,-247400,390600,0,0,67639⟩ uka h l:=by
 intro k a H ρ τ y t φ i m row dv pole
 have hi:=row.nn;have hm:=row.mn;have cap:=row.kind
 have dw:=dvd_trans level dv
 interval_cases k
 ·have c:=uBjn row dw jl pole;simp [uka,Rate.pen,Rate.node,Mix.eval];omega
 ·have c:=uBjo row dw jl pole;simp [uka,Rate.pen,Rate.node,Mix.eval];omega
 ·have c:=uBjp row dw jl pole;simp [uka,Rate.pen,Rate.node,Mix.eval];omega
 ·have c:=uBjq row dw jl pole;simp [uka,Rate.pen,Rate.node,Mix.eval];omega
 ·have c:=uBjr row dw jl pole;simp [uka,Rate.pen,Rate.node,Mix.eval];omega
theorem uCiI {W A R H Y₀ S U C B n0 n1 v den E i m h:ℤ} {l:ℕ}
 (b:Bounds W A R H Y₀ S U C B)
 (invoice:∀ (p:Mix) (r:Rate),u9R p r h l→
    r.total (p.eval (8*A+20*R-8*(262144+U)) H A Y₀ (262144+U) C B) n0 n1 v den E i m)
 (level:64∣h) (jl:l=3):
 Rate.paid uka 4094787 W n0 n1 v den E i m:=by
 have data:=invoice _ _ (uBbo level jl)
 obtain ⟨hm,hu,hy,he,hc,hn,hb,ha⟩:=b
 unfold Rate.paid;simp only[Rate.total,Mix.eval] at data
 rcases ha with ha|ha<;>linarith only[hm,hu,hy,he,hc,hn,hb,data,ha]
end ProximityPrize.SubmissionBinaryLower.ufn.J60
end ProofsBetaLocal64u3x64hi
