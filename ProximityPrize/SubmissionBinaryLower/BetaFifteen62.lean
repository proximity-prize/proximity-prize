import ProximityPrize.SubmissionBinaryLower.BetaLocal9aStep63
import ProximityPrize.SubmissionBinaryLower.BetaDirectBase6436
import ProximityPrize.SubmissionBinaryLower.FarkasCheck
namespace ProximityPrize.SubmissionBinaryLower
private noncomputable def fz0:FQC.R:=.le (.sub (.add (.add (.sub (.sub (.add (.add (.add (.neg (.k 1042748789325)) (.mul 4000000 (.v 0))) (.mul 6336015 (.v 1))) (.mul 3048054 (.v 2))) (.mul 3496826 (.v 3))) (.mul 957969 (.v 4))) (.mul 150292 (.v 5))) (.mul 830507 (.v 6))) (.mul 237386 (.v 7))) (.k 0)
private noncomputable def fz1:FQC.R:=.le (.add (.k 1042748789326) (.mul 957969 (.v 4))) (.sub (.add (.add (.sub (.add (.add (.mul 4000000 (.v 0)) (.mul 6336015 (.v 1))) (.mul 3048054 (.v 2))) (.mul 3496826 (.v 3))) (.mul 150292 (.v 5))) (.mul 830507 (.v 6))) (.mul 237386 (.v 7)))
private noncomputable def fz2:FQC.R:=.le (.k 0) (.v 4)
private noncomputable def fz3:FQC.R:=.le (.k 0) (.v 5)
private noncomputable def fz4:FQC.R:=.le (.k 0) (.v 3)
@[reducible] private noncomputable def fzc0:List FQC.C:=[⟨[fz0,fz1,fz2,fz3,fz4],[1,1,0,0,0]⟩]
private theorem fzk0:FQC.allOk 8 fzc0=true:=by decide +kernel
end ProximityPrize.SubmissionBinaryLower

section Batch68BetaFifteen62
set_option linter.all false

namespace ProximityPrize.SubmissionBinaryLower.BetaDirect6430.J60
open B6407NativePlace.Jet60
set_option maxRecDepth 7000
set_option maxHeartbeats 4300000
theorem cb12_32_0 {l:ℕ} {a H ρ τ y t φ i m:ℤ}
 (s:Site 0 l a H ρ τ y t φ i m) (dv:32∣τ) (jl:l=3) (pole:Pole65 a ρ τ):
 820235*(a%2)≤501279*(8*a+20*ρ-8*τ)+152574*H-162806*a-43097*τ+70000*max 0 (τ-32)+50105*φ+7150963+148118*i+912788*m+1313000*y:=by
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
 (s:Site 1 l a H ρ τ y t φ i m) (dv:32∣τ) (jl:l=3) (pole:Pole65 a ρ τ):
 820235*(a%2)≤501279*(8*a+20*ρ-8*τ)+152574*H-162806*a-43097*τ+70000*max 0 (τ-32)+50105*φ+3537954+148118*i+912788*m+1313000*y:=by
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
   have hi:H-a≤9:=by
    clear * - no low weak hy hn mn up cc68 tt
    rcases cc68 with c|c|c|c|c <;> omega
   have ab:a≤H-a+5:=by
    by_cases cut:4*a≤8*a+20*ρ-8*τ+12*y
    · clear * - low cut hy hh;omega
    have law:=s.law64 (by omega) big
    have q:=law.cap (by omega) (by clear * - low ha hy up;omega)
      (by clear * - low ha hy hh up;omega) (by omega)
    unfold levelBudget64 at q
    clear * - low tt ha up hi hy q
    omega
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
 omega
theorem cb12_32_2 {l:ℕ} {a H ρ τ y t φ i m:ℤ}
 (s:Site 2 l a H ρ τ y t φ i m) (dv:32∣τ) (jl:l=3) (pole:Pole65 a ρ τ):
 820235*(a%2)+(if 1≤a then 72680 else 0)≤501279*(8*a+20*ρ-8*τ)+152574*H-162806*a-43097*τ+70000*max 0 (τ-32)+50105*φ+148118*i+912788*m+1313000*y:=by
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
    by_cases cut:4*a≤8*a+20*ρ-8*τ+12*y
    · clear * - low cut hy hh;omega
    have law:=s.law64 (by omega) big
    have q:=law.cap (by omega) (by clear * - low ha hy up;omega)
      (by clear * - low ha hy hh up;omega) (by omega)
    unfold levelBudget64 at q
    clear * - low tt ha up hi hy q
    omega
   have ts:τ=32∨τ=64:=by clear * - no low weak hy hn mn hh up dv ab;omega
   rcases ts with rfl|rfl
   · have span:a=7:=by clear * - az hy low ha ab no hn mn weak;omega
     clear * - span third low tt hy no hn mn weak ab hh hrz pay
     omega
   · have span:a=9:=by clear * - az hy low ha ab no hn mn weak;omega
     clear * - span third low tt hy no hn mn weak ab hh hrz pay
     omega
 have up:32≤τ:=by clear * - big dv;omega
 have more: 4≤8*a+20*ρ-8*τ:=by clear * - d low;omega
 clear * - up more ha mh pol weak hn mn hy cc68
 omega
theorem cb12_32_3 {l:ℕ} {a H ρ τ y t φ i m:ℤ}
 (s:Site 3 l a H ρ τ y t φ i m) (dv:32∣τ) (jl:l=3) (pole:Pole65 a ρ τ):
 820235*(a%2)≤501279*(8*a+20*ρ-8*τ)+152574*H-162806*a-43097*τ+70000*max 0 (τ-32)+50105*φ-3881740+1313000*y:=by
 have ha:=s.ha;have ht:=s.ht;have tt:=s.intt;have hn:=s.nn;have mn:=s.mn
 have mh:=s.mid (by decide)
 obtain ⟨d,sim,tr⟩:=s.tri rfl
 have hy:=s.node (by decide)
 have f:=s.fl (by omega)
 have pl:=f.u jl
 have weak:-1≤φ:=by clear * - pl;omega
 grind -ring (liaSteps:=2500)
theorem cb12_32_4 {l:ℕ} {a H ρ τ y t φ i m:ℤ}
 (s:Site 4 l a H ρ τ y t φ i m) (dv:32∣τ) (jl:l=3) (pole:Pole65 a ρ τ):
 820235*(a%2)≤501279*(8*a+20*ρ-8*τ)+152574*H-162806*a-43097*τ+70000*max 0 (τ-32)+50105*φ:=by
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
 have hi:H-a≤15:=by
  clear * - dd big no weak cc68 sy
  rcases cc68 with c|c|c|c|c <;> omega
 have lo: -4≤H-a:=by clear * - dd pol sy mh;omega
 have ab:4*a≤8*a+20*ρ-8*τ ∨ 2*a≤2*(H-a)+(8*a+20*ρ-8*τ)+4:=by
  by_cases cut:4*a≤8*a+20*ρ-8*τ
  · exact Or.inl cut
  right
  have q:=law.cap (by omega) (by clear * - dd ha sy big;omega)
    (by clear * - dd ha sy big lo;omega) (by omega)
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
def mix15:Mix:=⟨501279,152574,-162806,0,-43097,70000,50105⟩
theorem node15 {k l:ℕ} {a H ρ τ y t φ i m h:ℤ}
 (row:Site k l a H ρ τ y t φ i m) (cap:k≤3) (level:h=32) (dv:h∣τ) (jl:l=3) (pole:Pole65 a ρ τ):
 tall.den*(a%2)+tall.pen k a ≤
 mix15.eval (8*a+20*ρ-8*τ) H a y τ (max 0 (τ-h)) φ+tall.node k+(tall.i*i+tall.m*m)+1313000*y:=by
 subst h
 interval_cases k
 ·have c:=cb12_32_0 row dv jl pole;simp[tall,mix15,Rate.pen,Rate.node,Mix.eval];omega
 ·have c:=cb12_32_1 row dv jl pole;simp[tall,mix15,Rate.pen,Rate.node,Mix.eval];omega
 ·have c:=cb12_32_2 row dv jl pole;simp[tall,mix15,Rate.pen,Rate.node,Mix.eval];omega
 ·have hi:=row.nn;have hm:=row.mn;have c:=cb12_32_3 row dv jl pole;simp[tall,mix15,Rate.pen,Rate.node,Mix.eval];omega

theorem outside15 {l:ℕ} {a H ρ τ y t φ i m h:ℤ}
 (s:Site 4 l a H ρ τ y t φ i m) (level:h=32) (dv:h∣τ) (jl:l=3) (pole:Pole65 a ρ τ):
 tall.den*(a%2) ≤ mix15.eval (8*a+20*ρ-8*τ) H a y τ (max 0 (τ-h)) φ:=by
 subst h
 have c:=cb12_32_4 s dv jl pole
 simp only[tall,mix15,Mix.eval]
 omega
theorem cost15 {W A R H Y₀ S U C B n0 n1 v den E i m Yn:ℤ}
 (b:Bounds W A R H Y₀ S U C B) (narrow:3*Yn≤S+4550)
 (data:tall.den*den+tall.e*E ≤
 mix15.eval (8*A+20*R-8*(262144+U)) H A Y₀ (262144+U) C B+
 (tall.z*n0+tall.o*n1-tall.v*v)+(tall.i*i+tall.m*m)+1313000*Yn):
 Rate.paid tall 4045636 W n0 n1 v den E i m:=by
 obtain ⟨hm,hu,hy,he,hc,hn,hb,ha⟩:=b
 unfold Rate.paid
 simp only [mix15,Mix.eval] at data
 rcases ha with ha|ha<;>linarith only[hm,hu,hy,he,hc,hn,hb,data,ha,narrow]
end ProximityPrize.SubmissionBinaryLower.BetaDirect6430.J60
end Batch68BetaFifteen62

section Batch68SquarePayer60
set_option linter.all false

namespace ProximityPrize.SubmissionBinaryLower.B6407NativeLabelAssembly
open Polynomial ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open B6402HardFactor
open scoped Classical
local notation "K" => BinaryIRSProfile.Field
local notation "I" => BinaryIRSProfile.Index
variable {u₀ u₁:I→ K} {q:ℕ} {f:Model u₀ u₁ q}
theorem choose60 (f:Model u₀ u₁ q):
  ∃ S ⊆ eligible46 f,S.card=min 241132 (eligible46 f).card ∧
   min 241132 (tightOnes54 f).card≤(S ∩ tightOnes54 f).card:=by
 have h:tightOnes54 f⊆eligible46 f:=by
  intro i hi
  exact Finset.mem_union_right _ (Finset.mem_filter.mp hi).1
 obtain ⟨T,sub,eq⟩:=Finset.le_card_iff_exists_subset_card.mp (min_le_right 241132 (tightOnes54 f).card)
 obtain ⟨S,ss,su,size⟩:=Finset.exists_subsuperset_card_eq (sub.trans h)
   (show T.card≤min 241132 (eligible46 f).card by rw[eq];exact min_le_min le_rfl (Finset.card_le_card h))
   (min_le_right _ _)
 exact ⟨S,su,size,eq.ge.trans (Finset.card_le_card (Finset.subset_inter ss sub))⟩
noncomputable def selected60 {u₀ u₁:I→ K} {q:ℕ} (f:Model u₀ u₁ q):Finset I:=
 (choose60 f).choose
theorem selected60_sub:selected60 f ⊆ eligible46 f:=(choose60 f).choose_spec.1
theorem selected60_card:(selected60 f).card=min 241132 (eligible46 f).card:=
 (choose60 f).choose_spec.2.1
noncomputable def tightMarked60 {u₀ u₁:I→ K} {q:ℕ} (f:Model u₀ u₁ q):Finset I:=
 selected60 f ∩ tightOnes54 f
noncomputable def markedOnes60 {u₀ u₁:I→ K} {q:ℕ} (f:Model u₀ u₁ q):Finset I:=
 selected60 f ∩ shallowOnes f
noncomputable def markedTwos60 {u₀ u₁:I→ K} {q:ℕ} (f:Model u₀ u₁ q):Finset I:=
 selected60 f ∩ thinTwos46 f
noncomputable def wideMarked60 {u₀ u₁:I→ K} {q:ℕ} (f:Model u₀ u₁ q):Finset I:=
 markedOnes60 f \ tightMarked60 f
theorem tightSub60:tightMarked60 f ⊆ markedOnes60 f:=by
 intro i hi
 obtain ⟨x,y⟩:=Finset.mem_inter.mp hi
 exact Finset.mem_inter.mpr ⟨x,(Finset.mem_filter.mp y).1⟩
theorem wideCard60:(markedOnes60 f).card=(wideMarked60 f).card+(tightMarked60 f).card:=
 (Finset.card_sdiff_add_card_eq_card tightSub60).symm
theorem credit_union60:
  selected60 f=markedTwos60 f ∪ markedOnes60 f:=by
 rw[markedTwos60,markedOnes60,←Finset.inter_union_distrib_left]
 exact (Finset.inter_eq_left.mpr selected60_sub).symm
theorem credit_card60:
  (selected60 f).card=(markedTwos60 f).card+(markedOnes60 f).card:=by
 rw[credit_union60]
 apply Finset.card_union_of_disjoint
 refine Finset.disjoint_left.mpr ?_
 intro i hi hj
 have two:=(mem_thinTwos46.mp (Finset.mem_inter.mp hi).2).1
 have one:=(mem_shallowOnes.mp (Finset.mem_inter.mp hj).2).1
 omega
end ProximityPrize.SubmissionBinaryLower.B6407NativeLabelAssembly
namespace ProximityPrize.SubmissionBinaryLower.B6407NativeLabelAssembly
open Polynomial ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open B6402HardFactor
open scoped Classical
local notation "K" => BinaryIRSProfile.Field
local notation "I" => BinaryIRSProfile.Index
variable {u₀ u₁:I→ K} {q:ℕ} {f:Model u₀ u₁ q}
theorem chooseSmall67 (f:Model u₀ u₁ q):
  ∃ S ⊆ eligible46 f,S.card=min 78000 (eligible46 f).card ∧
   min 78000 (tightOnes54 f).card≤(S ∩ tightOnes54 f).card:=by
 have h:tightOnes54 f⊆eligible46 f:=by
  intro i hi
  exact Finset.mem_union_right _ (Finset.mem_filter.mp hi).1
 obtain ⟨T,sub,eq⟩:=Finset.le_card_iff_exists_subset_card.mp (min_le_right 78000 (tightOnes54 f).card)
 obtain ⟨S,ss,su,size⟩:=Finset.exists_subsuperset_card_eq (sub.trans h)
   (show T.card≤min 78000 (eligible46 f).card by rw[eq];exact min_le_min le_rfl (Finset.card_le_card h))
   (min_le_right _ _)
 exact ⟨S,su,size,eq.ge.trans (Finset.card_le_card (Finset.subset_inter ss sub))⟩
noncomputable def selectedSmall67 {u₀ u₁:I→ K} {q:ℕ} (f:Model u₀ u₁ q):Finset I:=
 (chooseSmall67 f).choose
theorem selectedSmall67_sub:selectedSmall67 f ⊆ eligible46 f:=(chooseSmall67 f).choose_spec.1
theorem selectedSmall67_card:(selectedSmall67 f).card=min 78000 (eligible46 f).card:=
 (chooseSmall67 f).choose_spec.2.1
noncomputable def tightMarkedSmall67 {u₀ u₁:I→ K} {q:ℕ} (f:Model u₀ u₁ q):Finset I:=
 selectedSmall67 f ∩ tightOnes54 f
noncomputable def markedOnesSmall67 {u₀ u₁:I→ K} {q:ℕ} (f:Model u₀ u₁ q):Finset I:=
 selectedSmall67 f ∩ shallowOnes f
noncomputable def markedTwosSmall67 {u₀ u₁:I→ K} {q:ℕ} (f:Model u₀ u₁ q):Finset I:=
 selectedSmall67 f ∩ thinTwos46 f
noncomputable def wideMarkedSmall67 {u₀ u₁:I→ K} {q:ℕ} (f:Model u₀ u₁ q):Finset I:=
 markedOnesSmall67 f \ tightMarkedSmall67 f
theorem tightSubSmall67:tightMarkedSmall67 f ⊆ markedOnesSmall67 f:=by
 intro i hi
 obtain ⟨x,y⟩:=Finset.mem_inter.mp hi
 exact Finset.mem_inter.mpr ⟨x,(Finset.mem_filter.mp y).1⟩
theorem wideCardSmall67:(markedOnesSmall67 f).card=(wideMarkedSmall67 f).card+(tightMarkedSmall67 f).card:=
 (Finset.card_sdiff_add_card_eq_card tightSubSmall67).symm
theorem credit_unionSmall67:
  selectedSmall67 f=markedTwosSmall67 f ∪ markedOnesSmall67 f:=by
 rw[markedTwosSmall67,markedOnesSmall67,←Finset.inter_union_distrib_left]
 exact (Finset.inter_eq_left.mpr selectedSmall67_sub).symm
theorem credit_cardSmall67:
  (selectedSmall67 f).card=(markedTwosSmall67 f).card+(markedOnesSmall67 f).card:=by
 rw[credit_unionSmall67]
 apply Finset.card_union_of_disjoint
 refine Finset.disjoint_left.mpr ?_
 intro i hi hj
 have two:=(mem_thinTwos46.mp (Finset.mem_inter.mp hi).2).1
 have one:=(mem_shallowOnes.mp (Finset.mem_inter.mp hj).2).1
 omega
end ProximityPrize.SubmissionBinaryLower.B6407NativeLabelAssembly
namespace ProximityPrize.SubmissionBinaryLower.BetaDirect6430.SquarePayer60
open B6401Params (wY N)
open B6407IntFarkas (CapWitness)
open Polynomial ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open B6407NativeLabelAssembly B6407HybridP64 P64LineOrder P64Caps.Weighted
open B6407GradedShear
open B6407HomogeneousShear (cut)
open B6407TotalDegree (diagonalTop)
open scoped BigOperators
set_option maxRecDepth 6500
set_option maxHeartbeats 1950000
private theorem sourcePrefix2071:
  affineMoments 1048575 2504 5232 2505 =
   ![3138765,5239645040,0,5494158177995480,10319402597820010310,0,0,0]:=
 earlyVectorReceipt _ _ _ _ (by decide) (by decide) (by decide) _ (by decide +kernel)
private theorem sourcePrefix4913:
  affineMoments 1048575 2504 5232 5233 =
   ![9971041,31670305428,0,33208679342040756,121975989723971258238,0,0,0]:=by
 apply extendPairReceipt 1048575 2504 5232 2505 1364 0 2504 0 2505 0 0 (by decide) _ _ sourcePrefix2071
 ·intro j hj
  constructor<;>simp only[diagonalWidth,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·intro j hj
  constructor<;>simp only[diagonalWidth,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·decide +kernel
private theorem sourcePrefix6983:
  affineMoments 1048575 2504 5232 7737 =
   ![13106049,50690922300,2618255016,53153217445224384,244127907664710135160,17802094584882135226,16977421263752,3278711020040]:=by
 apply extendPairReceipt 1048575 2504 5232 5233 1252 1 2503 2 2503 2 (-2) (by decide) _ _ sourcePrefix4913
 ·intro j hj
  constructor<;>simp only[diagonalWidth,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·intro j hj
  constructor<;>simp only[diagonalWidth,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·decide +kernel
theorem source_moments:
  affineMoments 1048575 2504 5232 7737 =
   ![13106049,50690922300,2618255016,53153217445224384,244127907664710135160,17802094584882135226,16977421263752,3278711020040]:=
 sourcePrefix6983
private theorem cofactorPrefix2070:
  affineMoments 1048575 2503 5228 2504 =
   ![3136260,5233372520,0,5487580973472740,10302933277695069350,0,0,0]:=
 earlyVectorReceipt _ _ _ _ (by decide) (by decide) (by decide) _ (by decide +kernel)
private theorem cofactorPrefix4908:
  affineMoments 1048575 2503 5228 5228 =
   ![9955794,31594281878,0,33128962970595332,121572376017845525408,0,0,0]:=by
 apply extendPairReceipt 1048575 2503 5228 2504 1362 0 2503 0 2504 0 0 (by decide) _ _ cofactorPrefix2070
 ·intro j hj
  constructor<;>simp only[diagonalWidth,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·intro j hj
  constructor<;>simp only[diagonalWidth,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·decide +kernel
private theorem cofactorPrefix4909:
  affineMoments 1048575 2503 5228 5229 =
   ![9958297,31607367562,0,33142684288564379,121644111068187703124,0,0,0]:=by
 rw[show 5229=5228+1 by decide,momentsNext,cofactorPrefix4908]
 decide +kernel
private theorem cofactorPrefix6977:
  affineMoments 1048575 2503 5228 7731 =
   ![13090801,50599215979,2615117505,53057056515315146,243524868081076194140,17768419011435481140,16945305696147,3273471380007]:=by
 apply extendPairReceipt 1048575 2503 5228 5229 1251 1 2503 2 2501 2 (-2) (by decide) _ _ cofactorPrefix4909
 ·intro j hj
  constructor<;>simp only[diagonalWidth,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·intro j hj
  constructor<;>simp only[diagonalWidth,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·decide +kernel
private theorem cofactorPrefix6978:
  affineMoments 1048575 2503 5228 7732 =
   ![13090802,50599223710,2615120008,53057064621845968,243524930752665979022,17768439302082128606,16945325046840,3273477645016]:=by
 rw[show 7732=7731+1 by decide,momentsNext,cofactorPrefix6977]
 decide +kernel
theorem cofactor_moments:
  affineMoments 1048575 2503 5228 7732 =
   ![13090802,50599223710,2615120008,53057064621845968,243524930752665979022,17768439302082128606,16945325046840,3273477645016]:=
 cofactorPrefix6978
open P64Caps.Weighted B6407IntFarkas
abbrev base:ℕ:=1623
abbrev slopeCap:ℕ:=2504
abbrev regularDepth:ℕ:=884
abbrev threeDepth:ℕ:=591
abbrev finiteDepth:ℕ:=247
abbrev ordinateCap:ℕ:=5232
abbrev priceDegree:ℕ:=15248
abbrev priceWeight:ℕ:=16460800263
abbrev priceGap:ℕ:=227583999
abbrev auxSeed (q:ℕ):=664190815*q
abbrev priceSeed (q:ℕ):=664295983*q
abbrev priceBudget (q:ℕ):=5929000000000000000*q
def priceWitness6430 (q:ℕ):CapWitness:=
 ⟨true,867,10534917243,100,139,428746,8924508855,(if q=1 then 19457328946 else 34453483437),0,0⟩
theorem priced_check_6430 (q:ℕ) (hq:q=1∨q=2):
  Binary6407NativeCaps.allowance base priceDegree priceWeight priceGap q (priceSeed q)
   (priceBudget q) (priceWitness6430 q)=true:=by
 rcases hq with rfl | rfl<;>decide +kernel
theorem height_budget (q H:ℕ) (height:H≤42*q):
  auxSeed q+slopeCap*H≤ priceSeed q:=by
 simp only[auxSeed,slopeCap,priceSeed]
 omega
def sourceWeight (nReg nThree nFinite:ℕ):ℕ:=
 2*(base*A6430+(regularDepth*nReg+threeDepth*nThree)+finiteDepth*nFinite)-1
theorem cleaned_weight {W WF nReg nThree nFinite:ℕ}
  (wf:WF≤5651500) (three:nFinite≤78000) (hv:nThree≤85200)
  (raw:W+2*regularDepth*nReg≤ sourceWeight nReg nThree nFinite+slopeCap*(WF-1048574)):
  W≤ priceWeight:=by
 have raw':=raw.trans (Nat.add_le_add_left
  (Nat.mul_le_mul_left slopeCap (Nat.sub_le_sub_right wf 1048574))
  (sourceWeight nReg nThree nFinite))
 have pos:1≤2*(base*A6430+(regularDepth*nReg+threeDepth*nThree)+finiteDepth*nFinite):=
  (by decide:1≤2*(base*A6430)).trans
   (Nat.mul_le_mul_left _ ((Nat.le_add_right ..).trans (Nat.le_add_right ..)))
 unfold sourceWeight at raw'
 zify [pos] at raw' three hv ⊢
 norm_num[base,A6430,regularDepth,threeDepth,finiteDepth,slopeCap,priceWeight] at raw' ⊢
 omega
theorem cleaned_deficit (W WF nReg nThree nFinite fits fitFinite:ℕ)
  (G lineSum charge:ℤ)
  (raw:W+2*regularDepth*nReg≤ sourceWeight nReg nThree nFinite+slopeCap*(WF-1048574))
  (full:nFinite≤ fitFinite+78000) (wf:1048574≤ WF)
  (gap:G<75501) (rootGap:G=(WF:ℤ)-1048574-charge)
  (order:(2*base:ℤ)*fits+2*threeDepth*nThree+2*finiteDepth*fitFinite+slopeCap*charge≤ lineSum):
  (W:ℤ)-lineSum+2*base*(fits-(A6430:ℤ))≤ priceGap:=by
 have sp:1≤2*(base*A6430+(regularDepth*nReg+threeDepth*nThree)+finiteDepth*nFinite):=by
  simp only[base,A6430,regularDepth,threeDepth,finiteDepth]
  omega
 unfold sourceWeight at raw
 zify [sp,wf] at raw
 simp only[base,A6430,threeDepth,finiteDepth,slopeCap,priceGap] at raw order ⊢
 omega
open B6407BetaMarked (finiteOnes finiteOnes_spec)
open Polynomial ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open B6401Params (wY)
open B6401ContactKerD B6401QuotInterp B6401ResLineOrd B6402HardFactor
open B6402PrimarySystem B6402SeedCoordinates B6402QuotientSpace B6402MixedDegree
open B6402ExceptionalSystem B6402ExceptionalSupport
open B6407NativeLabelAssembly B6407HomogeneousShear B6407ScaledShearPullback
open B6407MixedGradedShear
open B6407MixedTotal (regular three)
open B6407LabelFibre (exceptional)
open B6407HybridP64 (linePow)
open B6401FactorBound (G_val)
open B6407GateOrdinary (count)
open B6407H16Total (exceptionalCount)
open B6407TotalDegree (seeds_exact)
open B6402LocalMoments P64LineOrder
open B6402HardFactor
open scoped Classical
local notation "K" => BinaryIRSProfile.Field
local notation "I" => BinaryIRSProfile.Index
local notation (priority := high) "X" => Polynomial.X
noncomputable def primary {u₀ u₁:I→K} {q:ℕ} (f:Model u₀ u₁ q) (i:I) (marks:Bool:=true):=
 base+(if i∈regular f then regularDepth else 0)+(if i∈three f then threeDepth else 0) +
  (if i∈selectedSmall67 f then finiteDepth else 0)
noncomputable def missed {u₀ u₁:I→K} {q:ℕ} (f:Model u₀ u₁ q) (i:I) (marks:Bool:=true):=
 (if i∈regular f then regularDepth else 0)+(if i∈selectedSmall67 f then finiteDepth else 0)
noncomputable def W {u₀ u₁:I→K} {q:ℕ} (f:Model u₀ u₁ q) (marks:Bool:=true):ℕ:=
 sourceWeight (regular f).card (three f).card (selectedSmall67 f).card
private theorem abstract_load {J:Type} [Fintype J] [DecidableEq J]
  (R F B A M:Finset J) (all:B ⊆ A) (full: ∀ i,i ∉ A→(i∈F↔i∈M)) (many:A6430≤ A.card):
  sourceWeight R.card B.card F.card <
   ∑ i,if i∈A then 2*(base+(if i∈R then regularDepth else 0) +
     (if i∈B then threeDepth else 0)+(if i∈F then finiteDepth else 0))
    else 2*((if i∈R then regularDepth else 0)+(if i∈M then finiteDepth else 0)):=by
 have h (i:J):
   (if i∈A then 2*(base+(if i∈R then regularDepth else 0) +
     (if i∈B then threeDepth else 0)+(if i∈F then finiteDepth else 0))
    else 2*((if i∈R then regularDepth else 0)+(if i∈M then finiteDepth else 0))) =
   ((if i∈A then 2*base else 0)+(if i∈R then 2*regularDepth else 0) +
    (if i∈B then 2*threeDepth else 0)+(if i∈F then 2*finiteDepth else 0)):=by
  by_cases hi:i∈A
  ·simp only[ite_eq_left hi];split_ifs<;>rfl
  ·have nb:i ∉ B:=fun h=> hi (all h)
   have nf:=full i hi
   simp only[ite_eq_right hi,ite_eq_right nb,nf,zero_add,add_zero]
   split_ifs<;>rfl
 simp only[h,Finset.sum_add_distrib,← Finset.sum_filter,Finset.filter_mem_eq_inter,Finset.univ_inter,
  Finset.sum_const,smul_eq_mul,sourceWeight,base,A6430,regularDepth,threeDepth,finiteDepth]
 dsimp only[A6430] at many
 omega
theorem all_three_fits {u₀ u₁:I→K} {q:ℕ} {f:Model u₀ u₁ q}
  {z:K} {P:K[X]} {Az:Finset I} (d:NativeAt f z P Az):
  three f ⊆ Az:=by
 intro i hi
 rw[← d.fitSet]
 exact d.forcedFits i (d.orders ▸ (Finset.mem_filter.mp hi).2)
theorem fit_load {u₀ u₁:I→K} {q:ℕ} {marks:Bool} {f:Model u₀ u₁ q}
  {z:K} {P:K[X]} {Az:Finset I} (d:NativeAt f z P Az) (many:A6430≤ Az.card):
  W f marks < ∑ i,if i∈Az then 2*primary f i marks else 2*missed f i marks:=
 abstract_load (regular f) (selectedSmall67 f) (three f) Az (selectedSmall67 f) (all_three_fits d)
  (fun _ _=> Iff.rfl) many
theorem order_at (k r t b l:ℕ) (hk:k≤3)
  (eq:resultantOrder (1623+r+t+b) k slopeCap≤ l+2*r):
  (2*1623:ℤ)+2*t+2*b+slopeCap*(2*(k:ℤ)-1)≤ l:=by
 interval_cases k<;>simp[resultantOrder,slopeCap] at eq ⊢<;>omega
theorem order_sum {u₀ u₁:I→K} {q:ℕ} {marks:Bool} {f:Model u₀ u₁ q}
  {Az:Finset I} (forced:three f ⊆ Az) (cap: ∀ i,f.k i≤3)
  (L:I→ℕ) (low: ∀ i,resultantOrder (primary f i marks) (f.k i) slopeCap ≤
   L i+(if i∈regular f then 2*regularDepth else 0)):
  (2*base:ℤ)*Az.card+2*threeDepth*(three f).card +
   2*finiteDepth*(Az ∩ selectedSmall67 f).card+slopeCap*(∑ i∈Az,(2*(f.k i:ℤ)-1)) ≤
   ∑ i∈Az,(L i:ℤ):=by
 have site (i:I):
   (2*base:ℤ)+(if i∈three f then (2*threeDepth:ℤ) else 0) +
    (if i∈selectedSmall67 f then (2*finiteDepth:ℤ) else 0)+slopeCap*(2*(f.k i:ℤ)-1)≤ L i:=by
  have h:=order_at (f.k i) (if i∈regular f then regularDepth else 0)
   (if i∈three f then threeDepth else 0) (if i∈selectedSmall67 f then finiteDepth else 0)
   (L i) (cap i) (by simpa only [primary,base,slopeCap,mul_ite,mul_zero] using low i)
  push_cast at h
  norm_num[base,slopeCap,regularDepth,threeDepth,finiteDepth,mul_ite,mul_zero] at h ⊢
  exact h
 have h:=Finset.sum_le_sum (s:=Az) (fun i _=> site i)
 rw[Finset.sum_add_distrib,Finset.sum_add_distrib,Finset.sum_add_distrib] at h
 rw[← Finset.sum_filter,← Finset.sum_filter] at h
 rw[Finset.filter_mem_eq_inter,Finset.filter_mem_eq_inter,
  Finset.inter_eq_right.mpr forced,Finset.sum_const,Finset.sum_const,Finset.sum_const,
  ← Finset.mul_sum] at h
 simpa only [nsmul_eq_mul,mul_comm] using h
abbrev Site46 (n₁ n₂ n₄:ℕ):=Fin n₁ ⊕ Fin n₂ ⊕ Fin n₄
def auxDegree46 {n₁ n₂ n₄:ℕ}:Site46 n₁ n₂ n₄→ℕ:=Sum.elim (fun _=> 3) (fun _=> 1)
def SurplusAt {u₀ u₁:I→K} {q:ℕ} (f:Model u₀ u₁ q) (d:K[X][X])
  (s J T H:ℕ) (marks:Bool:=true):Prop:=
 (∑ i,Fintype.card (Seeds (primary f i marks) s q T)) +
  (regular f).card*Fintype.card (B6402RegularSystem.Tests 2507 s 884 J (T+s*H)) +
  Fintype.card (ExceptionalRows49 (Site46 (wideMarkedSmall67 f).card (markedTwosSmall67 f).card (tightMarkedSmall67 f).card) s (J+s) T H (fun _=> 247)) +
  Fintype.card (GradedSlots wY (W f marks-f.WF) (s-1) q (T-mixed q f.F) (J-4) d.natDegree (seedDegree d)) <
 Fintype.card (GradedSlots wY (W f marks) s q T J d.natDegree (seedDegree d)) +
  (∑ i,Fintype.card (Seeds (primary f i marks-f.k i) (s-1) q (T-H))) +
  Fintype.card (ExceptionalColumns49 (Site46 (wideMarkedSmall67 f).card (markedTwosSmall67 f).card (tightMarkedSmall67 f).card) s (J+s) T H (fun _=> 247) auxDegree46)
def NativeSurplus {u₀ u₁:I→K} {q:ℕ} (f:Model u₀ u₁ q) (d:K[X][X]) (marks:Bool:=true):Prop:=
 SurplusAt f d slopeCap ordinateCap (auxSeed q) (mixed q f.F) marks
private theorem enum {J:Type} [DecidableEq J] (S:Finset J):
  ∃ reg:Fin S.card→J,(∀ r,reg r∈S)∧∀ i∈S,∃ r,reg r=i:=by
 let e:Fin S.card ≃ ↥S:=(Fintype.equivFinOfCardEq (Fintype.card_coe S)).symm
 refine ⟨fun r=> (e r).val,fun r=> (e r).property, ?_⟩
 intro i hi
 exact ⟨e.symm ⟨i,hi⟩,congrArg Subtype.val (e.apply_symm_apply ⟨i,hi⟩)⟩
private theorem regular_site {u₀ u₁:I→K} {q:ℕ} {marks:Bool} (f:Model u₀ u₁ q)
  (i:I) (hit:i∈regular f):f.k i=2 ∧
   evalXAt (f.F.coeff 1) (BinaryIRSProfile.domain i)≠0∧primary f i marks=2507∧missed f i marks=884:=by
 have h:=(Finset.mem_filter.mp hit).2
 have hn:i ∉ three f:=fun m=> (by decide:(2:ℕ)≠3)
  (h.1.symm.trans (Finset.mem_filter.mp m).2)
 have hs:i ∉ selectedSmall67 f:=by
  intro hi
  rcases Finset.mem_union.mp (selectedSmall67_sub hi) with ht | h₁
  ·exact h.2 (mem_thinTwos46.mp ht).2.1
  ·exact (by decide:(2:ℕ)≠1) (h.1.symm.trans (mem_shallowOnes.mp h₁).1)
 exact ⟨h.1,h.2,by simp[primary,base,regularDepth,hit,hn,hs],
  by simp[missed,regularDepth,hit,hs]⟩
private theorem finite_site {u₀ u₁:I→K} {q:ℕ} {marks:Bool} (f:Model u₀ u₁ q)
  (i:I) (hit:i∈selectedSmall67 f):missed f i marks=247:=by
 have ex:exceptional f i:=by
  rcases Finset.mem_union.mp (selectedSmall67_sub hit) with ht | h₁
  ·exact (mem_thinTwos46.mp ht).2.1
  ·exact (mem_shallowOnes.mp h₁).2.1
 have hr:i ∉ regular f:=fun m=> (Finset.mem_filter.mp m).2.2 ex
 simp[missed,hr,hit,finiteDepth]
private theorem tests_const {R:Type} [Fintype R] (m:R→ℕ) (s J T:ℕ)
  (h: ∀ i,m i=2507):
  (∑ i,Fintype.card (B6402RegularSystem.Tests (m i) s 884 J T)) =
   Fintype.card R*Fintype.card (B6402RegularSystem.Tests 2507 s 884 J T):=by
 simp only[h,Finset.sum_const,smul_eq_mul,Finset.card_univ]
private theorem finite_tail {u₀ u₁:I→K} {q H:ℕ} (f:Model u₀ u₁ q)
  (height:mixed q f.F≤ H) (i:I) (hi:i∈shallowOnes f):
  ∃ L:Fibre K,L≠0∧Bounds L 0 3 H ∧
   (localized (BinaryIRSProfile.domain i) (linePow u₀ u₁ q i) f.fc).coeff 0 =
    (X:Fibre K)^1*L:=by
 have k:=(mem_shallowOnes.mp hi).1
 obtain ⟨L,n,b,e⟩:=shallow_fibre45 f height i hi
 rw[k] at e
 exact ⟨L,n,b,e⟩
theorem model_capture {u₀ u₁:I→K} {q:ℕ} {marks:Bool} (f:Model u₀ u₁ q)
  (d:K[X][X]) (red:IsReduced ((f.F.coeff 1).coeff 4) d)
  (s J T H:ℕ) (hs:1≤ s) (hH:H≤ T) (room:4≤ J+s)
  (height:mixed q f.F≤ H) (wf:wY-1≤ f.WF) (surplus:SurplusAt f d s J T H marks):
  ∃ (Q:BiPoly (Polynomial K)) (E:Finset K),Q≠0∧Q.natDegree≤ J+4*s ∧
   E.card≤(regular f).card*H∧(∀ j a,((Q.coeff j).coeff a).natDegree≤ T+s*H) ∧
   weightedSupportDegree Q wY+2*regularDepth*(regular f).card≤ W f marks+s*(f.WF-(wY-1)) ∧
   (∀ i,resultantOrder (primary f i marks) (f.k i) s≤ lineOrd Q (BinaryIRSProfile.domain i) (linePow u₀ u₁ q i) +
    (if i∈regular f then 2*regularDepth else 0)) ∧
   ∀ z ∉ E,∀ (P:K[X]) (fits:Finset I),P.natDegree≤ wY→evalContact (evalZContact f.F z) P=0 →
    (∀ i,i∈fits↔P.eval (BinaryIRSProfile.domain i)=(linePow u₀ u₁ q i).eval z) →
    W f marks<(∑ i,if i∈fits then 2*primary f i marks else 2*missed f i marks) →
    BCHKSSubstitutionVanish.triEval Q z P=0:=by
 obtain ⟨r,rmem,ronto⟩:=enum (regular f)
 obtain ⟨e₁,mem₁,onto₁⟩:=enum (wideMarkedSmall67 f)
 obtain ⟨e₄,mem₄,onto₄⟩:=enum (tightMarkedSmall67 f)
 obtain ⟨e₂,mem₂,onto₂⟩:=enum (markedTwosSmall67 f)
 let e:Site46 (wideMarkedSmall67 f).card (markedTwosSmall67 f).card (tightMarkedSmall67 f).card→I:=Sum.elim e₁ (Sum.elim e₂ e₄)
 have tails (i:Site46 (wideMarkedSmall67 f).card (markedTwosSmall67 f).card (tightMarkedSmall67 f).card):
   ∃ r:ℕ,r≤5∧∃ L:Fibre K,L≠0∧Bounds L 0 (auxDegree46 i) H ∧
    (localized (BinaryIRSProfile.domain (e i)) (linePow u₀ u₁ q (e i)) f.fc).coeff 0 =
     (X:Fibre K)^r*L:=by
  cases i with
  | inl a=> exact ⟨1,by decide,finite_tail f height (e₁ a) (Finset.mem_inter.mp (Finset.mem_sdiff.mp (mem₁ a)).1).2⟩
  | inr t=> cases t with
   | inr c=>
    have hi:=(Finset.mem_inter.mp (mem₄ c)).2
    obtain ⟨L,n,b,h⟩:=tight_fibre54 f height (e₄ c) hi
    rw[(mem_shallowOnes.mp (Finset.mem_filter.mp hi).1).1] at h
    exact ⟨1,by decide,L,n,b,h⟩
   | inl b=> exact thin_fibre46 f height (e₂ b) (Finset.mem_inter.mp (mem₂ b)).2
 choose er erle L Ln Lb Lf using tails
 have budget:
   (∑ i,Fintype.card (Seeds (primary f i marks) s q T)) +
    (∑ j,Fintype.card (B6402RegularSystem.Tests (primary f (r j) marks) s 884 J (T+s*H))) +
    Fintype.card (ExceptionalRows49 (Site46 (wideMarkedSmall67 f).card (markedTwosSmall67 f).card (tightMarkedSmall67 f).card) s (J+s) T H (fun _=> 247)) +
    Fintype.card (GradedSlots wY (W f marks-wdeg wY f.F) (s-1) q (T-mixed q f.F) (J-4) d.natDegree (seedDegree d)) <
   Fintype.card (GradedSlots wY (W f marks) s q T J d.natDegree (seedDegree d)) +
    (∑ i,Fintype.card (Seeds (primary f i marks-f.k i) (s-1) q (T-H))) +
    Fintype.card (ExceptionalColumns49 (Site46 (wideMarkedSmall67 f).card (markedTwosSmall67 f).card (tightMarkedSmall67 f).card) s (J+s) T H (fun _=> 247) auxDegree46):=by
  rw[tests_const _ s J _ (fun i=> (regular_site (marks:=marks) f _ (rmem i)).2.2.1),Fintype.card_fin,f.fw]
  exact surplus
 have cover (i:I) (hi:i∈regular f): ∃ j,r j=i∧(884:ℕ)=regularDepth:=by
  obtain ⟨j,hj⟩:=ronto i hi
  exact ⟨j,hj,rfl⟩
 have mark (i:I) (non:missed f i marks≠0):
   (∃ j,r j=i∧884=missed f i marks)∨(∃ j,e j=i∧247=missed f i marks):=by
  by_cases hr:i∈regular f
  ·obtain ⟨j,hj⟩:=ronto i hr
   exact Or.inl ⟨j,hj,(regular_site (marks:=marks) f i hr).2.2.2.symm⟩
  by_cases hf:i∈selectedSmall67 f
  ·have hmiss:=(finite_site (marks:=marks) f i hf).symm
   rw[credit_unionSmall67] at hf
   rcases Finset.mem_union.mp hf with h₂ | h₁
   ·obtain ⟨j,hj⟩:=onto₂ i h₂
    exact Or.inr ⟨Sum.inr (Sum.inl j),hj,hmiss⟩
   ·by_cases t:i∈tightMarkedSmall67 f
    ·obtain ⟨j,hj⟩:=onto₄ i t
     exact Or.inr ⟨Sum.inr (Sum.inr j),hj,hmiss⟩
    obtain ⟨j,hj⟩:=onto₁ i (Finset.mem_sdiff.mpr ⟨h₁,t⟩)
    exact Or.inr ⟨Sum.inl j,hj,hmiss⟩
  ·simp[missed,hr,hf] at non
 have cd:=(factor_shear_of_reduction f.F q wY f.slope f.invariant (f.degree 0) f.quartic d red).1
 obtain ⟨Q,E,qn,qd,loss,seed,wt,ord,van⟩:=interpolate_cleared49
  (J:=J) (JB:=J+s) (by decide:1<wY) hs hH (Or.inr le_rfl)
  BinaryIRSProfile.domain (linePow u₀ u₁ q) r e (regular f) regularDepth f.k
  (fun i=> primary f i marks) (fun i=> missed f i marks)
  (fun _=> 884) (fun _=> 247) er cover mark f.fc f.F f.eq height f.irreducible f.slope f.invariant
  f.fw.le wf f.quartic f.ord f.degree f.lifted f.exactOrd (B6407HybridP64.linePow_natDegree_le u₀ u₁ q)
  d red.1 red.2.1 cd (fun i=> (regular_site (marks:=marks) f _ (rmem i)).1)
  (fun i=> (regular_site (marks:=marks) f _ (rmem i)).2.1)
  L auxDegree46 (fun i=> by cases i<;>simp[auxDegree46]<;>omega) Ln erle Lb Lf (by
   intro i
   cases i with
   | inl a=> exact (mem_shallowOnes.mp (Finset.mem_inter.mp (Finset.mem_sdiff.mp (mem₁ a)).1).2).2.1
   | inr t=> cases t with
    | inr c=> exact (mem_shallowOnes.mp (Finset.mem_filter.mp (Finset.mem_inter.mp (mem₄ c)).2).1).2.1
    | inl b=> exact (mem_thinTwos46.mp (Finset.mem_inter.mp (mem₂ b)).2).2.1) budget
 rw[Fintype.card_fin] at loss
 exact ⟨Q,E,qn,qd,loss,seed,wt,ord,van⟩
noncomputable def marginAtWith {u₀ u₁:I→K} {q:ℕ} (f:Model u₀ u₁ q) (tau h J T:ℕ) (marks:Bool:=true):ℤ:=
 let s:=slopeCap
 let H:=mixed q f.F
 let lhs:=
  (∑ i,Fintype.card (Seeds (primary f i marks) s q T)) +
  (regular f).card*Fintype.card (B6402RegularSystem.Tests 2507 s 884 J (T+s*H)) +
  Fintype.card (ExceptionalRows49 (Site46 (wideMarkedSmall67 f).card (markedTwosSmall67 f).card (tightMarkedSmall67 f).card) s (J+s) T H (fun _=> 247)) +
  gradedCount wY (W f marks-f.WF) (s-1) q (T-H) (J-4) tau h
 let rhs:=gradedCount wY (W f marks) s q T J tau h +
  (∑ i,Fintype.card (Seeds (primary f i marks-f.k i) (s-1) q (T-H))) +
  Fintype.card (ExceptionalColumns49 (Site46 (wideMarkedSmall67 f).card (markedTwosSmall67 f).card (tightMarkedSmall67 f).card) s (J+s) T H (fun _=> 247) auxDegree46)
 (rhs:ℤ)-lhs
theorem surplus_iff_positive {u₀ u₁:I→K} {q:ℕ} {marks:Bool}
  (f:Model u₀ u₁ q) (d:K[X][X]):
  NativeSurplus f d marks ↔
   0 < marginAtWith f d.natDegree (seedDegree d) ordinateCap (auxSeed q) marks:=by
 unfold NativeSurplus SurplusAt marginAtWith
 simp only[sub_pos,Int.ofNat_lt,gradedCount_card _ _ _ _ _ _ _ _ (by decide:1<wY)]
def primaryCost (q T H m k:ℕ):ℤ:=
 (rankKerD m 2504:ℤ)*(T+1)-q*localMoment m 2504 -
  ((rankKerD (m-k) 2503:ℤ)*((T:ℤ)-H+1)-q*localMoment (m-k) 2503)
def groupedPrimary (q T H n₀ n₁ n₃ nReg nFin nSh:ℕ):ℤ:=
 let c:=primaryCost q T H 1623 2
 let a:=primaryCost q T H 1623 1
 2097152*c+(n₀:ℤ)*(primaryCost q T H 1623 0-c)+n₁*(a-c) +
  n₃*(primaryCost q T H 2214 3-c)+nReg*(primaryCost q T H 2507 2-c) +
  nFin*(primaryCost q T H 1870 2-c)+nSh*(primaryCost q T H 1870 1-a)
theorem primary_grouped {u₀ u₁:I→K} {q:ℕ} {marks:Bool} (f:Model u₀ u₁ q) (T H:ℕ)
  (cap: ∀ i,f.k i≤3):
  (∑ i,primaryCost q T H (primary f i marks) (f.k i)) =
   groupedPrimary q T H (count f.k 0) (count f.k 1) (count f.k 3)
    (regular f).card (markedTwosSmall67 f).card (markedOnesSmall67 f).card:=by
 let c:=primaryCost q T H 1623 2
 let a:=primaryCost q T H 1623 1
 have term (i:I):
   primaryCost q T H (primary f i marks) (f.k i) =
   c+(if f.k i=0 then primaryCost q T H 1623 0-c else 0) +
    (if f.k i=1 then a-c else 0)+(if f.k i=3 then primaryCost q T H 2214 3-c else 0) +
    (if i∈regular f then primaryCost q T H 2507 2-c else 0) +
    (if i∈markedTwosSmall67 f then primaryCost q T H 1870 2-c else 0) +
    (if i∈markedOnesSmall67 f then primaryCost q T H 1870 1-a else 0):=by
  have hi:=cap i
  by_cases deep:i∈markedTwosSmall67 f
  ·obtain ⟨kd,ex,_⟩:=mem_thinTwos46.mp (Finset.mem_inter.mp deep).2
   have nr:i∉regular f:=fun h=> (Finset.mem_filter.mp h).2.2 ex
   have ns:i ∉ markedOnesSmall67 f:=fun h=> (by decide:(2:ℕ)≠1)
    (kd.symm.trans (mem_shallowOnes.mp (Finset.mem_inter.mp h).2).1)
   simp[primary,credit_unionSmall67,three,kd,nr,deep,ns,c,base,finiteDepth]
  by_cases sh:i∈markedOnesSmall67 f
  ·obtain ⟨kd,ex,_⟩:=mem_shallowOnes.mp (Finset.mem_inter.mp sh).2
   simp[primary,credit_unionSmall67,three,regular,kd,deep,sh,c,a,base,finiteDepth]<;>ring
  interval_cases k:f.k i <;>
   simp[primary,credit_unionSmall67,regular,three,deep,sh,k,c,a,base,regularDepth,threeDepth] <;>
   split_ifs<;>simp_all [Finset.mem_filter]
 simp only[term,Finset.sum_add_distrib,← Finset.sum_filter,Finset.filter_mem_eq_inter,
  Finset.univ_inter,Finset.sum_const,nsmul_eq_mul,Finset.card_univ,
  BinaryLargeGap.index_card,count,groupedPrimary]
 rfl
private theorem seed_delta (q T H m k:ℕ) (height:H≤ T)
  (p:q*(2504+2*m)≤ T+1) (c:q*(2503+2*(m-k))≤ T-H+1):
  (Fintype.card (Seeds m 2504 q T):ℤ)-Fintype.card (Seeds (m-k) 2503 q (T-H)) =
   primaryCost q T H m k:=by
 have a:=seeds_exact m 2504 q T p
 have b:=seeds_exact (m-k) 2503 q (T-H) c
 unfold primaryCost
 zify [height] at a b
 omega
theorem primary_rows_exact {u₀ u₁:I→K} {q:ℕ} {marks:Bool} (hq:q=1∨q=2)
  (f:Model u₀ u₁ q) (H:ℕ) (height:H≤42*q) (cap: ∀ i,f.k i≤3):
  let T:=auxSeed q
  ((∑ i,Fintype.card (Seeds (primary f i marks) 2504 q T):ℕ):ℤ) -
   ((∑ i,Fintype.card (Seeds (primary f i marks-f.k i) 2503 q (T-H)):ℕ):ℤ) =
   groupedPrimary q T H (count f.k 0) (count f.k 1) (count f.k 3)
    (regular f).card (markedTwosSmall67 f).card (markedOnesSmall67 f).card:=by
 intro T
 have wide:30000*q≤ T:=Nat.mul_le_mul_right q (by decide)
 have room (m k:ℕ) (hm:m≤12000):
   H≤ T∧q*(2504+2*m)≤ T+1∧q*(2503+2*(m-k))≤ T-H+1:=by
  have sub:=Nat.sub_le m k
  rcases hq with rfl | rfl<;>omega
 have eq (i:I):(Fintype.card (Seeds (primary f i marks) 2504 q T):ℤ) -
   Fintype.card (Seeds (primary f i marks-f.k i) 2503 q (T-H)) =
   primaryCost q T H (primary f i marks) (f.k i):=by
  have upper:primary f i marks≤12000:=by unfold primary;split_ifs<;>decide
  obtain ⟨h,p,c⟩:=room (primary f i marks) (f.k i) upper
  exact seed_delta q T H _ _ h p c
 rw[← primary_grouped (marks:=marks) f T H cap]
 simp only[Nat.cast_sum,← Finset.sum_sub_distrib,eq]
private theorem tail_col_sum:(∑ i∈Finset.range 247,((2504:ℤ)+2*i+1))=679497:=by
 decide +kernel
private theorem tail_spec_sum:
  (∑ i∈Finset.range 247,((2504:ℤ)+2*i+1)*(3*(i:ℤ)+7736+5*i+1))=5945985305:=by
 decide +kernel
private theorem tail_debt3 (n T H:ℕ) (ht:H≤ T):
  (Fintype.card (ExceptionalRows49 (Fin n) 2504 7736 T H (fun _=> 247)):ℤ) -
   Fintype.card (ExceptionalColumns49 (Fin n) 2504 7736 T H (fun _=> 247) (fun _=> 3)) ≤
   n*(2038491*((T:ℤ)+1)+5945985305*H):=by
 have single:
   (∑ i:Fin 247,(((testBox49 2504 7736 T H i.val).card:ℤ)-(auxBox49 2504 7736 T H 3 i.val).card)) ≤
    2038491*((T:ℤ)+1)+5945985305*H:=by
  have hsum:(∑ i∈Finset.range 247,((2504:ℤ)+2*i+1)*(3*((T:ℤ)+i*H+1)+(7736+5*(i:ℤ)+1)*H)) =
    2038491*((T:ℤ)+1)+5945985305*H:=by
   have hsplit:(∑ i∈Finset.range 247,((2504:ℤ)+2*i+1)*(3*((T:ℤ)+i*H+1)+(7736+5*(i:ℤ)+1)*H)) =
     (3*((T:ℤ)+1))*(∑ i∈Finset.range 247,((2504:ℤ)+2*i+1)) +
     (H:ℤ)*(∑ i∈Finset.range 247,((2504:ℤ)+2*i+1)*(3*(i:ℤ)+7736+5*i+1)):=by
    rw[Finset.mul_sum,Finset.mul_sum,← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl;intro i _;ring
   rw[hsplit,tail_col_sum,tail_spec_sum];ring
  rw[← hsum,← Fin.sum_univ_eq_sum_range]
  apply Finset.sum_le_sum;intro i _
  unfold testBox49 auxBox49;rw[card_box,card_box]
  have h1:H≤ T+i.val*H:=ht.trans (Nat.le_add_right ..)
  have h2:3≤7736+5*i.val:=by omega
  push_cast [Nat.cast_sub h1,Nat.cast_sub h2]
  have nn:0≤((2504:ℤ)+3*(i:ℕ)+1)*(3*(H:ℤ)):=by positivity
  nlinarith only[nn]
 have hr:(Fintype.card (ExceptionalRows49 (Fin n) 2504 7736 T H (fun _=> 247)):ℤ) =
   (n:ℤ)*(∑ i:Fin 247,((testBox49 2504 7736 T H i.val).card:ℤ)):=by
  simp only[ExceptionalRows49,Fintype.card_sigma,Fintype.card_coe,Finset.sum_const,
   Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,Nat.cast_mul,Nat.cast_sum,Nat.cast_id]
 have hc:(Fintype.card (ExceptionalColumns49 (Fin n) 2504 7736 T H (fun _=> 247) (fun _=> 3)):ℤ) =
   (n:ℤ)*(∑ i:Fin 247,((auxBox49 2504 7736 T H 3 i.val).card:ℤ)):=by
  simp only[ExceptionalColumns49,Fintype.card_sigma,Fintype.card_coe,Finset.sum_const,
   Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,Nat.cast_mul,Nat.cast_sum,Nat.cast_id]
 rw[hr,hc,← mul_sub,← Finset.sum_sub_distrib]
 exact mul_le_mul_of_nonneg_left single (Nat.cast_nonneg n)
private theorem tail_spec_sum1:
  (∑ i∈Finset.range 247,((2504:ℤ)+2*i+1)*(1*(i:ℤ)+7736+5*i+1))=5773806051:=by
 decide +kernel
private theorem tail_debt1 (n T H:ℕ) (ht:H≤ T):
  (Fintype.card (ExceptionalRows49 (Fin n) 2504 7736 T H (fun _=> 247)):ℤ) -
   Fintype.card (ExceptionalColumns49 (Fin n) 2504 7736 T H (fun _=> 247) (fun _=> 1)) ≤
   n*(679497*((T:ℤ)+1)+5773806051*H):=by
 have single:
   (∑ i:Fin 247,(((testBox49 2504 7736 T H i.val).card:ℤ)-(auxBox49 2504 7736 T H 1 i.val).card)) ≤
    679497*((T:ℤ)+1)+5773806051*H:=by
  have hsum:(∑ i∈Finset.range 247,((2504:ℤ)+2*i+1)*(1*((T:ℤ)+i*H+1)+(7736+5*(i:ℤ)+1)*H)) =
    679497*((T:ℤ)+1)+5773806051*H:=by
   have hsplit:(∑ i∈Finset.range 247,((2504:ℤ)+2*i+1)*(1*((T:ℤ)+i*H+1)+(7736+5*(i:ℤ)+1)*H)) =
     (1*((T:ℤ)+1))*(∑ i∈Finset.range 247,((2504:ℤ)+2*i+1)) +
     (H:ℤ)*(∑ i∈Finset.range 247,((2504:ℤ)+2*i+1)*(1*(i:ℤ)+7736+5*i+1)):=by
    rw[Finset.mul_sum,Finset.mul_sum,← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl;intro i _;ring
   rw[hsplit,tail_col_sum,tail_spec_sum1];ring
  rw[← hsum,← Fin.sum_univ_eq_sum_range]
  apply Finset.sum_le_sum;intro i _
  unfold testBox49 auxBox49;rw[card_box,card_box]
  have h1:H≤ T+i.val*H:=ht.trans (Nat.le_add_right ..)
  have h2:1≤7736+5*i.val:=by omega
  push_cast [Nat.cast_sub h1,Nat.cast_sub h2]
  have nn:0≤((2504:ℤ)+3*(i:ℕ)+1)*(1*(H:ℤ)):=by positivity
  nlinarith only[nn]
 have hr:(Fintype.card (ExceptionalRows49 (Fin n) 2504 7736 T H (fun _=> 247)):ℤ) =
   (n:ℤ)*(∑ i:Fin 247,((testBox49 2504 7736 T H i.val).card:ℤ)):=by
  simp only[ExceptionalRows49,Fintype.card_sigma,Fintype.card_coe,Finset.sum_const,
   Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,Nat.cast_mul,Nat.cast_sum,Nat.cast_id]
 have hc:(Fintype.card (ExceptionalColumns49 (Fin n) 2504 7736 T H (fun _=> 247) (fun _=> 1)):ℤ) =
   (n:ℤ)*(∑ i:Fin 247,((auxBox49 2504 7736 T H 1 i.val).card:ℤ)):=by
  simp only[ExceptionalColumns49,Fintype.card_sigma,Fintype.card_coe,Finset.sum_const,
   Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,Nat.cast_mul,Nat.cast_sum,Nat.cast_id]
 rw[hr,hc,← mul_sub,← Finset.sum_sub_distrib]
 exact mul_le_mul_of_nonneg_left single (Nat.cast_nonneg n)
private theorem tail_debt (n₁ n₂ n₄ T H:ℕ) (ht:H≤ T):
  (Fintype.card (ExceptionalRows49 (Site46 n₁ n₂ n₄) 2504 7736 T H (fun _=> 247)):ℤ) -
   Fintype.card (ExceptionalColumns49 (Site46 n₁ n₂ n₄) 2504 7736 T H (fun _=> 247) auxDegree46) ≤
   n₁*(2038491*((T:ℤ)+1)+5945985305*H) +
   n₂*(679497*((T:ℤ)+1)+5773806051*H) +
   n₄*(679497*((T:ℤ)+1)+5773806051*H):=by
 have a:=tail_debt3 n₁ T H ht
 have b:=tail_debt1 n₂ T H ht
 have c:=tail_debt1 n₄ T H ht
 conv_lhs=> rhs;rw[Fintype.card_sigma]
 conv_lhs=> lhs;rw[Fintype.card_sigma]
 rw[Fintype.card_sigma,Fintype.card_sigma] at a b c
 simp only[Site46,Fintype.sum_sum_type,auxDegree46,Sum.elim_inl,Sum.elim_inr,Nat.cast_add] at a b c ⊢
 rw[add_sub_add_comm,add_sub_add_comm]
 rw[←add_assoc];exact add_le_add (add_le_add a b) c
def affineWeight (n₀ n₁ n₃ E f:ℤ):ℤ:=
 8503599895-1768*(n₀+n₁+E)-586*n₃+494*f
def sourcePart (q h:ℕ) (W tau:ℤ):ℤ:=
 let T:ℤ:=664190815*q
 (W+1)*((T+1)*13106049-q*50690922300-h*2618255016) -
  (T+1)*53153217445224384+q*244127907664710135160+h*17802094584882135226 -
  tau*((T+1)*2618255016-q*16977421263752-h*3278711020040)
def cofactorPart (q H h:ℕ) (W WF tau:ℤ):ℤ:=
 let T:ℤ:=664190815*q
 (W-WF+2)*((T-H+1)*13090802-q*50599223710-h*2615120008) -
  (T-H+1)*53057064621845968+q*243524930752665979022+h*17768439302082128606 -
  tau*((T-H+1)*2615120008-q*16945325046840-h*3273477645016)
def affineDebt (q H:ℕ) (n₀ n₁ n₃ nReg f r₄:ℤ):ℤ:=
 let T:ℕ:=664190815*q
 let c:=primaryCost q T H 1623 2
 let a:=primaryCost q T H 1623 1
 2097152*c+n₀*(primaryCost q T H 1623 0-c)+n₁*(a-c) +
  n₃*(primaryCost q T H 2214 3-c)+nReg*(primaryCost q T H 2507 2-c) +
  f*(primaryCost q T H 1870 1-a) +
  nReg*3187704*((T:ℤ)+2504*H+1)+f*(2038491*((T:ℤ)+1)+5945985305*H)-r₄*(1358994*((T:ℤ)+1))
def rawMargin (q H h:ℕ) (t n₀ n₁ n₃ E f r₄ tau:ℤ):ℤ:=
 let W:=affineWeight n₀ n₁ n₃ E f
 sourcePart q h W tau-cofactorPart q H h W (t+5242874) tau -
  2*affineDebt q H n₀ n₁ n₃ (2097152-n₀-n₁-n₃-E) f r₄
def AffinePass (q:ℕ) (t n₀ n₁ n₃ E f r₄ tau:ℤ):Prop:=
 (1048575*(5232+2504)+2504*tau≤ affineWeight n₀ n₁ n₃ E f) ∧
 (1048575*(5232+2504-5)+2503*tau≤ affineWeight n₀ n₁ n₃ E f-(t+5242874)) ∧
 0 < rawMargin q (5*q) 0 t n₀ n₁ n₃ E f r₄ tau ∧
 0 < rawMargin q (42*q) 0 t n₀ n₁ n₃ E f r₄ tau ∧
 0 < rawMargin q (42*q) (37*q) t n₀ n₁ n₃ E f r₄ tau
theorem raw_margin_positive (q H h:ℕ) (hq:q=1∨q=2)
  (_lo:5*q≤ H) (hi:H≤42*q) (seed:h+5*q≤ H)
  (t n₀ n₁ n₃ E f r₄ tau:ℤ) (positive:AffinePass q t n₀ n₁ n₃ E f r₄ tau):
  0 < rawMargin q H h t n₀ n₁ n₃ E f r₄ tau:=by
 obtain ⟨_,_,p₀,p₁,p₂⟩:=positive
 have eq:37*(q:ℤ)*rawMargin q H h t n₀ n₁ n₃ E f r₄ tau =
   (42*(q:ℤ)-H)*rawMargin q (5*q) 0 t n₀ n₁ n₃ E f r₄ tau +
   ((H:ℤ)-5*q-h)*rawMargin q (42*q) 0 t n₀ n₁ n₃ E f r₄ tau +
   h*rawMargin q (42*q) (37*q) t n₀ n₁ n₃ E f r₄ tau:=by
  unfold rawMargin sourcePart cofactorPart affineDebt primaryCost
  push_cast
  ring
 have qp:0<q:=by omega
 have a:0≤42*(q:ℤ)-H:=by omega
 have b:0≤(H:ℤ)-5*q-h:=by omega
 have c:0≤(h:ℤ):=by omega
 by_contra! bad
 have left:=mul_nonpos_of_nonneg_of_nonpos (by positivity:0≤37*(q:ℤ)) bad
 rcases (show 0<42*(q:ℤ)-H∨0<(H:ℤ)-5*q-h∨0<(h:ℤ) by omega) with e | e | e
 ·have ap:=mul_pos e p₀;have bp:=mul_nonneg b p₁.le;have cp:=mul_nonneg c p₂.le;omega
 ·have ap:=mul_nonneg a p₀.le;have bp:=mul_pos e p₁;have cp:=mul_nonneg c p₂.le;omega
 ·have ap:=mul_nonneg a p₀.le;have bp:=mul_nonneg b p₁.le;have cp:=mul_pos e p₂;omega
def AffinePassFor {u₀ u₁:I→K} {q:ℕ} (f:Model u₀ u₁ q) (tau:ℕ) (marks:Bool:=true):Prop:=
 AffinePass q ((f.WF:ℤ)-5242874) (count f.k 0) (count f.k 1) (count f.k 3)
  (exceptionalCount f) (selectedSmall67 f).card (tightMarkedSmall67 f).card tau
private theorem weight_affine (r n₀ n₁ n₃ E f:ℕ) (part:n₀+n₁+n₃+r+E=2097152):
  (sourceWeight r n₃ f:ℤ)=affineWeight n₀ n₁ n₃ E f:=by
 have nz:1≤2*(base*A6430+(regularDepth*r+threeDepth*n₃)+finiteDepth*f):=
  (by decide:1≤2*(base*A6430)).trans
   (Nat.mul_le_mul_left _ ((Nat.le_add_right ..).trans (Nat.le_add_right ..)))
 unfold sourceWeight affineWeight
 push_cast [Nat.cast_sub nz]
 norm_num[base,A6430,regularDepth,threeDepth,finiteDepth]
 omega
private theorem widths_from_affine (q W WF tau:ℕ) (n₀ n₁ n₃ E f r₄:ℤ)
  (w:(W:ℤ)=affineWeight n₀ n₁ n₃ E f)
  (pass:AffinePass q ((WF:ℤ)-5242874) n₀ n₁ n₃ E f r₄ tau):
  1048575*(5232+2504)+2504*tau≤ W∧1048575*(5228+2503)+2503*tau≤ W-WF∧WF≤ W:=by
 obtain ⟨sr,cr,_,_,_⟩:=pass
 rw[← w] at sr cr
 exact ⟨by omega,by omega,by omega⟩
private theorem seed_room (q H h:ℕ) (hq:q=1∨q=2) (height:H≤42*q) (bound:h+5*q≤ H):
  q*(5232+2504)+h*2504≤ auxSeed q+1∧q*(5232+2504-5)+h*2503≤ auxSeed q-H+1∧H≤ auxSeed q:=by
 rcases hq with rfl | rfl<;>simp only[auxSeed]<;>omega
private theorem source_linear (q h W tau:ℕ):
  rectangleDimension 1048575 W 2504 q (auxSeed q) 5232 tau h 1=sourcePart q h W tau:=by
 rw[rectangle_moment_formula _ _ _ _ _ _ _ _ _ (by decide) (by decide)]
 rw[source_moments]
 norm_num[sourcePart,auxSeed]
private theorem cofactor_linear (q H h W WF tau:ℕ) (hWF:WF≤ W) (hH:H≤ auxSeed q):
  rectangleDimension 1048575 (W-WF) 2503 q (auxSeed q-H) 5228 tau h 2 =
   cofactorPart q H h W WF tau:=by
 rw[rectangle_moment_formula _ _ _ _ _ _ _ _ _ (by decide) (by decide)]
 rw[cofactor_moments]
 norm_num[cofactorPart,auxSeed,Nat.cast_sub hWF,Nat.cast_sub hH]
private theorem profile_partition {u₀ u₁:I→K} {q:ℕ} {f:Model u₀ u₁ q}
  (cap: ∀ i,f.k i≤3):
  count f.k 0+count f.k 1+count f.k 3+(regular f).card+exceptionalCount f=2097152:=by
 have regs:(regular f).card≤ count f.k 2:=by
  unfold regular count
  apply Finset.card_le_card
  intro i hi
  obtain ⟨hu,hok⟩:=Finset.mem_filter.mp hi
  exact Finset.mem_filter.mpr ⟨hu,hok.1⟩
 have part:=B6407GateOrdinary.sum_by_k (Finset.univ:Finset I) f.k cap (fun _=> 1)
 simp only[Finset.sum_const,smul_eq_mul,Finset.card_univ,BinaryLargeGap.index_card,mul_one] at part
 change 2097152=count f.k 0+count f.k 1+count f.k 2+count f.k 3 at part
 unfold exceptionalCount
 omega
private theorem total_linear (W WF:ℤ) (q H h:ℕ)
  (t n₀ n₁ n₃ nReg E f r₄ tau:ℤ) (part:n₀+n₁+n₃+nReg+E=2097152)
  (ww:W=affineWeight n₀ n₁ n₃ E f) (tw:WF=t+5242874):
  sourcePart q h W tau-cofactorPart q H h W WF tau-2*affineDebt q H n₀ n₁ n₃ nReg f r₄ =
   rawMargin q H h t n₀ n₁ n₃ E f r₄ tau:=by
 unfold rawMargin
 have rr:nReg=2097152-n₀-n₁-n₃-E:=by omega
 rw[ww,tw,rr]
private theorem localBaseM2:
  rankKerD 1621 2503=4001736764∧localMoment 1621 2503=8537622564241:=
 B6402DimensionBudget.fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem localBaseM1:
  rankKerD 1622 2503=4007112883∧localMoment 1622 2503=8551420205372:=
 B6402DimensionBudget.fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem localBaseC:
  rankKerD 1623 2503=4012493128∧localMoment 1623 2503=8565233048750:=
 B6402DimensionBudget.fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem localBaseS:
  rankKerD 1623 2504=4013811004∧localMoment 1623 2504=8569958073502:=
 B6402DimensionBudget.fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem localRegM2:
  rankKerD 2505 2503=10479290079∧localMoment 2505 2503=27876876477186:=
 B6402DimensionBudget.fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem localRegS:
  rankKerD 2507 2504=10501266442∧localMoment 2507 2504=27952895265458:=
 B6402DimensionBudget.fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem localThirdS:
  rankKerD 2214 2504=7951034880∧localMoment 2214 2504=19754570109150:=
 B6402DimensionBudget.fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem localThirdC:
  rankKerD 2211 2503=7924616084∧localMoment 2211 2503=19670993206711:=
 B6402DimensionBudget.fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem localForcedS:
  rankKerD 1870 2504=5472076280∧localMoment 1870 2504=12474752474360:=
 B6402DimensionBudget.fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem localForcedC:
  rankKerD 1868 2503=5457471278∧localMoment 1868 2503=12432454444375:=
 B6402DimensionBudget.fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem localShallowC:
  rankKerD 1869 2503=5463896900∧localMoment 1869 2503=12450314496235:=
 B6402DimensionBudget.fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)
attribute [local irreducible] rankKerD localMoment in
private theorem worst_extra45 (q H:ℕ) (hq:q=1∨q=2) (height:H≤42*q):
  let T:=auxSeed q
  primaryCost q T H 1870 2-primaryCost q T H 1623 2 +
   (679497*((T:ℤ)+1)+5773806051*H) ≤
  primaryCost q T H 1870 1-primaryCost q T H 1623 1 +
   (2038491*((T:ℤ)+1)+5945985305*H):=by
 rcases hq with rfl | rfl <;>
  norm_num[auxSeed,primaryCost,localForcedS.1,localForcedS.2,localForcedC.1,localForcedC.2,
   localBaseM2.1,localBaseM2.2,localBaseM1.1,localBaseM1.2,localBaseS.1,localBaseS.2,
   localShallowC.1,localShallowC.2]<;>omega
theorem surplus_of_affine {u₀ u₁:I→K} {q:ℕ} {marks:Bool} (hq:q=1∨q=2) (f:Model u₀ u₁ q)
  (wfLo:5242874≤ f.WF) (height:mixed q f.F≤42*q)
  (cap: ∀ i,f.k i≤3)
  (d:K[X][X]) (red:IsReduced ((f.F.coeff 1).coeff 4) d)
  (pass:AffinePassFor f d.natDegree marks):NativeSurplus f d marks:=by
 let H:=mixed q f.F
 let h:=seedDegree d
 let T:=auxSeed q
 let tau:=d.natDegree
 let t:ℤ:=(f.WF:ℤ)-5242874
 let n₀:=count f.k 0
 let n₁:=count f.k 1
 let n₃:=count f.k 3
 let nR:=(regular f).card
 let n₄:=(tightMarkedSmall67 f).card
 let nF:=(selectedSmall67 f).card
 let nE:=exceptionalCount f
 let wt:=W f marks
 have part:n₀+n₁+n₃+nR+nE=2097152:=profile_partition cap
 have intPart:(n₀:ℤ)+n₁+n₃+nR+nE=2097152:=by exact_mod_cast part
 have weight:(wt:ℤ)=affineWeight n₀ n₁ n₃ nE nF:=
  weight_affine nR n₀ n₁ n₃ nE nF part
 obtain ⟨sr,cr,hW⟩:=widths_from_affine q wt f.WF tau n₀ n₁ n₃ nE nF n₄ weight pass
 have seed:=(factor_shear_of_reduction f.F q wY f.slope f.invariant (f.degree 0) f.quartic d red).2.2
 have Hhi:H≤42*q:=height
 obtain ⟨sT,cT,hT⟩:=seed_room q H h hq Hhi seed
 have src:=(rectangle_bounds 1048575 wt 2504 q T 5232 tau h (by decide) (by simpa only [Nat.mul_comm tau] using sr) sT).1
 have cof:=(rectangle_bounds 1048575 (wt-f.WF) 2503 q (T-H) 5228 tau h (by decide) (by simpa only [Nat.mul_comm tau] using cr) cT).2
 rw[source_linear] at src
 rw[cofactor_linear _ _ _ _ _ _ hW hT] at cof
 have p:=primary_rows_exact (marks:=marks) hq f H Hhi cap
 have ex:=tail_debt (wideMarkedSmall67 f).card (markedTwosSmall67 f).card (tightMarkedSmall67 f).card T H hT
 have rr:(Fintype.card (B6402RegularSystem.Tests 2507 2504 884 5232 (T+2504*H)):ℤ)
   = 3187704*((T:ℤ)+2504*H+1):=by
  rw[B6402RegularSystem.card_tests 2507 2504 884 5232 _ (by decide) (by decide)]
  norm_num[B6402InterpolationPrice.regularCost,Nat.cast_mul,Nat.cast_add]
 have zt:0≤ t:=by dsimp[t];omega
 have positive:=raw_margin_positive q H h hq (by omega) Hhi seed t n₀ n₁ n₃ nE nF n₄ tau pass
 rw[← total_linear (wt:ℤ) f.WF q H h t n₀ n₁ n₃ nR nE nF n₄ tau intPart weight (by dsimp[t];ring)] at positive
 apply (surplus_iff_positive f d).mpr
 unfold marginAtWith
 simp only[slopeCap,ordinateCap,show wY=1048575 from rfl,
  show 2504-1=2503 by decide,show 5232-4=5228 by decide,
  show 5232+2504=7736 by decide,Nat.cast_add,Nat.cast_mul]
 unfold affineDebt at positive
 unfold groupedPrimary at p
 dsimp only[T,H,h,tau,n₀,n₁,n₃,nR,nF,n₄,nE,wt,auxSeed] at src cof p ex rr positive ⊢
 have deepBound:=mul_le_mul_of_nonneg_left (worst_extra45 q H hq Hhi)
  (Int.natCast_nonneg (markedTwosSmall67 f).card)
 dsimp only[H,auxSeed] at deepBound
 rw[credit_cardSmall67,Nat.cast_add] at positive
 rw[rr]
 rw[wideCardSmall67,Nat.cast_add] at p positive
 have hn:=mul_nonneg (Int.natCast_nonneg (tightMarkedSmall67 f).card) (Int.natCast_nonneg (mixed q f.F))
 linarith only[src,cof,p,ex,positive,deepBound,hn]
def encodedCorner42 (q:ℕ) (corner:Fin 3) (t n₀ n₁ n₃ E f r₄ tau:ℤ):ℤ:=
 rawMargin q (![5*q,42*q,42*q] corner) (![0,0,37*q] corner) t n₀ n₁ n₃ E f r₄ tau
attribute [local irreducible] rankKerD localMoment in
theorem conservative_of_encodedCorner42 (q:ℕ) (hq:q=1∨q=2) (corner:Fin 3)
  {t n₀ n₁ n₃ E f r₄ tau:ℤ}
  (hn0:0≤ n₀) (hn1:0≤ n₁) (hn3:0≤ n₃) (hE:0≤ E) (htau:0≤ tau)
  (hf:0≤ f) (hr:0≤ r₄) (hfail:encodedCorner42 q corner t n₀ n₁ n₃ E f r₄ tau≤0):
  -1042748789325+4000000*t+6336015*n₀+3048054*n₁-3496826*n₃-957969*tau+150292*f+830507*r₄-237386*E≤0:=by
 rcases hq with rfl | rfl<;>fin_cases corner <;>
  norm_num[rawMargin,sourcePart,cofactorPart,affineWeight,affineDebt,primaryCost,encodedCorner42,
   localForcedS.1,localForcedS.2,localShallowC.1,localShallowC.2,
   localBaseM2.1,localBaseM2.2,localBaseM1.1,localBaseM1.2,localBaseC.1,localBaseC.2,
   localBaseS.1,localBaseS.2,localRegM2.1,localRegM2.2,localRegS.1,localRegS.2,
   localThirdS.1,localThirdS.2,localThirdC.1,localThirdC.2] at hfail <;>
  linarith only[hfail,hn0,hn1,hn3,hE,htau,hf,hr]
private theorem paid42 (q:ℕ) (hq:q=1∨q=2) (corner:Fin 3)
  {t n₀ n₁ n₃ E f r₄ tau:ℤ} (hn0:0≤ n₀) (hn1:0≤ n₁) (hn3:0≤ n₃) (hE:0≤ E)
  (htau:0≤ tau) (hf:0≤ f) (hr:0≤ r₄)
  (hh:1042748789326+957969*tau≤4000000*t+6336015*n₀+3048054*n₁-3496826*n₃+150292*f+830507*r₄-237386*E):0<encodedCorner42 q corner t n₀ n₁ n₃ E f r₄ tau:=by
 by_contra! bad
 have hc:=conservative_of_encodedCorner42 q hq corner hn0 hn1 hn3 hE htau hf hr bad
 exact FQC.f8 fzk0 0 ⟨hc,hh,htau,hf,hn3,trivial⟩
theorem affinePass_of_common (q:ℕ) (hq:q=1∨q=2)
  {t n₀ n₁ n₃ E f r₄ tau:ℤ}
  (ht0:0≤ t) (hthi:t≤408626)
  (hn0:0≤ n₀) (hn1:0≤ n₁) (hn3:0≤ n₃) (hE:0≤ E) (htau0:0≤ tau)
  (h01:t+2*(n₀+n₁)≤510260) (hEn3:E+n₃≤255600) (htau_le:tau≤ t)
  (hf:0≤ f) (hr:0≤ r₄) (short39:1000*t+1308*(2*n₀+n₁)≤313142000+1197*n₃) (ev47:E+3*n₃ ≤255600)
  (wide:2504*tau+1768*(n₀+n₁+E)+586*n₃≤391415070+494*f)
  (hineq:1042748789326+957969*tau≤4000000*t+6336015*n₀+3048054*n₁-3496826*n₃+150292*f+830507*r₄-237386*E):
  AffinePass q t n₀ n₁ n₃ E f r₄ tau:=by
 unfold AffinePass
 refine ⟨?_,?_,?_⟩
 ·unfold affineWeight; omega
 ·unfold affineWeight; omega
 ·exact ⟨paid42 q hq 0 hn0 hn1 hn3 hE htau0 hf hr hineq,
   paid42 q hq 1 hn0 hn1 hn3 hE htau0 hf hr hineq,
   paid42 q hq 2 hn0 hn1 hn3 hE htau0 hf hr hineq⟩
private theorem reserved_room {u₀ u₁:I→K} {q:ℕ} (_f:Model u₀ u₁ q):
  2097152*(42*q)+priceBudget q ≤
   5940000000000000000*q-500000000*q-escapeReserve q-denominatorReserve q:=by
 unfold escapeReserve denominatorReserve
 simp only[priceBudget]
 omega
private theorem card_regular {u₀ u₁:I→K} {q:ℕ} (f:Model u₀ u₁ q):
  (regular f).card≤2097152:=
 (Finset.card_le_univ _).trans (le_of_eq BinaryLargeGap.index_card)
theorem payment_6430_of_surplus {u₀ u₁:I→K} {q:ℕ} {marks:Bool} (hq:q=1∨q=2)
  (f:Model u₀ u₁ q) (wfLo:5242874≤ f.WF) (wfHi:f.WF≤5651500)
  (height:mixed q f.F≤42*q)
  (den:K[X][X]) (red:IsReduced ((f.F.coeff 1).coeff 4) den)
  (cap: ∀ i,f.k i≤3) (ev:exceptionalCount f+3*(three f).card≤255600)
  (smallOnes:count f.k 1≤255130)
  (S:Finset K) (P:K→K[X]) (Az:K→Finset I)
  (native: ∀ z∈S,Nonempty (NativeAt f z (P z) (Az z)))
  (gap: ∀ z∈S,G_val f.WF f.k (Az z)<75501)
  (surplus:NativeSurplus f den marks):
  FamilyPayment u₀ u₁ q S P Az
   (5940000000000000000*q-500000000*q-escapeReserve q-denominatorReserve q):=by
 have many: ∀ z∈S,A6430≤(Az z).card:=by
  intro z hz
  obtain ⟨d⟩:=native z hz
  exact (by decide:A6430≤ B6407HybridP64.A).trans (d.fitSet ▸ d.D.hAz_card)
 let H:=mixed q f.F
 have hT:H≤ auxSeed q:=height.trans (Nat.mul_le_mul_right q (by decide))
 have wf:wY-1≤ f.WF:=(by decide:wY-1≤5242874).trans wfLo
 obtain ⟨Q',E',qn',qd',loss',zcap',weight',order',root'⟩:=model_capture f den red
  slopeCap ordinateCap (auxSeed q) H (by decide) hT (by decide) le_rfl wf surplus
 have comb:(selectedSmall67 f).card≤78000:=by
  rw[selectedSmall67_card]
  exact min_le_left _ _
 have qw':weightedSupportDegree Q' wY≤ priceWeight:=cleaned_weight wfHi comb (by omega) weight'
 have zc' (j a:ℕ):((Q'.coeff j).coeff a).natDegree≤ priceSeed q:=
  (zcap' j a).trans (height_budget q H height)
 have van' (z:K) (hz:z∈S) (he:z ∉ E'):BCHKSSubstitutionVanish.triEval Q' z (P z)=0:=by
  obtain ⟨d⟩:=native z hz
  have pd:(P z).natDegree≤ wY:=d.message ▸ d.D.hPdeg
  have onF:evalContact (evalZContact f.F z) (P z)=0:=by
   rw[← d.message,← d.contact]
   unfold B6407Table4Common.KerD45Data.F
   exact d.D.hFvan
  have fit (i:I):i∈Az z↔(P z).eval (BinaryIRSProfile.domain i)=(linePow u₀ u₁ q i).eval z:=by
   rw[B6407HybridP64.eval_linePow,← d.fitSet,d.fullFits,d.message,d.received]
  exact root' z he (P z) (Az z) pd onF fit (fit_load (marks:=marks) d (many z hz))
 have deficit' (z:K) (hz:z∈S):
   (weightedSupportDegree Q' wY:ℤ) -
    (∑ i∈Az z,(lineOrd Q' (BinaryIRSProfile.domain i) (linePow u₀ u₁ q i):ℤ)) +
    2*(base:ℤ)*((Az z).card-(B6407HybridP64.A:ℤ))≤ priceGap:=by
  obtain ⟨d⟩:=native z hz
  have ch:G_val f.WF f.k (Az z)=(f.WF:ℤ)-1048574 - ∑ i∈Az z,(2*(f.k i:ℤ)-1):=
   B6407BetaMarked.charge_identity d cap
  have forced:three f ⊆ Az z:=all_three_fits d
  have eq:(selectedSmall67 f).card≤(Az z ∩ selectedSmall67 f).card+78000:=by omega
  have hdef:=cleaned_deficit _ f.WF _ _ _ _ _ _ _ _ weight' eq wf (gap z hz) ch
   (order_sum (marks:=marks) forced cap
    (fun i=> lineOrd Q' (BinaryIRSProfile.domain i) (linePow u₀ u₁ q i)) order')
  have hA:(A6430:ℤ)≤(B6407HybridP64.A:ℤ):=by decide
  have hbase:(0:ℤ)≤2*(base:ℤ):=by decide
  nlinarith only[hdef,hA,hbase]
 have ticket:SliceTicket u₀ u₁ q (S \ E') P Az (priceBudget q):=
  SliceTicket.lineOrder Q' base priceDegree (priceSeed q) priceWeight priceGap (priceWitness6430 q)
   (priced_check_6430 q hq) qn' qd' zc' qw'
   (fun z hz=> van' z (Finset.mem_sdiff.mp hz).1 (Finset.mem_sdiff.mp hz).2)
   (fun z hz=> deficit' z (Finset.mem_sdiff.mp hz).1)
 refine ⟨E',1,fun _=> S \ E',fun _=> priceBudget q,fun _=> Finset.sdiff_subset, ?_,fun _=> ticket, ?_⟩
 ·intro z hz
  by_cases zz:z∈E'
  ·exact Finset.mem_union_left _ zz
  ·exact Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨0,Finset.mem_univ _,Finset.mem_sdiff.mpr ⟨hz,zz⟩⟩)
 ·rw[Fin.sum_univ_one]
  exact (Nat.add_le_add_right (loss'.trans (Nat.mul_le_mul (card_regular f) height)) _).trans (reserved_room f)
end ProximityPrize.SubmissionBinaryLower.BetaDirect6430.SquarePayer60
end Batch68SquarePayer60
