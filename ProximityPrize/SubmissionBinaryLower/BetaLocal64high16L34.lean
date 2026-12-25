import ProximityPrize.SubmissionBinaryLower.BetaPolar63
import ProximityPrize.SubmissionBinaryLower.BetaDeep64
set_option linter.all false
set_option Elab.async false
namespace ProximityPrize.SubmissionBinaryLower.BetaDirect6430.J60
open B6407NativePlace.Jet60
set_option maxRecDepth 7000
set_option maxHeartbeats 6000000
theorem chigh16L34_0 {l:ℕ} {a H ρ τ y t φ i m:ℤ}
 (s:Site 0 l a H ρ τ y t φ i m) (dv:16∣τ) (jl:3≤l∧l≤4):
 818064*(a%2)≤490820*(8*a+20*ρ-8*τ)+202138*H-128698*a+419620*y-143140*τ+226404*max 0 (τ-16)+7132035+150352*i+910372*m:=by
 have ha:=s.ha;have ht:=s.ht;have tt:=s.intt;have hn:=s.nn;have mn:=s.mn
 have mh:=s.low (by decide)
 have f:=s.fl (by omega)
 have az:=f.az (by omega)
 have sz:=f.sz (by omega)
 have rz:=f.rz (by omega)
 have hrz:(a+y+ρ-2*τ+t)%4=0:=by clear * - az sz rz;omega
 obtain ⟨d,pol⟩:=s.z rfl
 have hy:=s.node (by decide)
 by_cases zero:τ=0
 · subst τ
   simp at hy pol ⊢;subst y
   clear * - ha tt hn mn mh d pol hrz az sz
   omega
 have big:16≤τ:=by clear * - dv ht zero;omega
 rw[max_eq_right (by omega:0≤τ-16)]
 rw[ite_eq_left (by omega:0<τ)] at hy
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
   clear * - ha hn mn tt mh de hrz az sz dv big hy pol stop
   by_contra! no
   have top:τ≤47:=by clear * - ha hn mn mh de big hy pol no;omega
   have branches:τ=16∨τ=32:=by clear * - big dv top;omega
   rcases branches with rfl|rfl <;> omega
 have ge8:-8≤8*a+20*ρ-8*τ:=by clear * - de d;omega
 clear * - ha hn mn mh ge8 big hy pol
 omega
theorem chigh16L34_1 {l:ℕ} {a H ρ τ y t φ i m:ℤ}
 (s:Site 1 l a H ρ τ y t φ i m) (dv:16∣τ) (jl:3≤l∧l≤4):
 818064*(a%2)≤490820*(8*a+20*ρ-8*τ)+202138*H-128698*a+419620*y-143140*τ+226404*max 0 (τ-16)+3528589+150352*i+910372*m:=by
 have ha:=s.ha;have ht:=s.ht;have tt:=s.intt;have hn:=s.nn;have mn:=s.mn
 have mh:=s.low (by decide)
 have f:=s.fl (by omega)
 have az:=f.az (by omega)
 have sz:=f.sz (by omega)
 have rz:=f.rz (by omega)
 have hrz:(a+y+ρ-2*τ+t)%4=0:=by clear * - az sz rz;omega
 obtain ⟨d,pol,pos,first,tr⟩:=s.o rfl
 have hy:=s.node (by decide)
 by_cases zero:τ=0
 · subst τ
   simp at hy pol ⊢;subst y
   have ex:8*a+20*ρ-8*0≠ -8:=by intro hh;have:=(pos hh).1;omega
   have first0:8*a+20*ρ-8*0= -4→a=7→5≤H:=fun eq=> (first eq).1 rfl
   clear * - ha tt hn mn mh d pol hrz az sz ex first0
   omega
 have big:16≤τ:=by clear * - dv ht zero;omega
 rw[max_eq_right (by omega:0≤τ-16)]
 rw[ite_eq_left (by omega:0<τ)] at hy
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
   have small:2*a≤τ:=by clear * - de ha hH big tt hy stop;omega
   have residue:(τ-a-1)%10=0:=by clear * - de az hy dv;omega
   clear * - ha hn mn tt mh de hrz az sz dv big hy hH stop tip odd pay small residue
   by_contra! no
   have top:τ≤63:=by clear * - ha hn mn mh de big hy hH no;omega
   have branches:τ=16∨τ=32∨τ=48:=by clear * - big dv top;omega
   rcases branches with rfl|rfl|rfl
   · omega
   · have av:a=1∨a=11:=by clear * - ha small residue;omega
     rcases av with rfl|rfl <;> omega
   · omega
 have ge12:-4≤8*a+20*ρ-8*τ:=by clear * - de d;omega
 by_cases de:8*a+20*ρ-8*τ= -4
 · have bad:=s.fresh1 rfl
   clear * - ha hn mn tt mh de hrz az sz dv big hy pol bad
   by_contra! no
   have top:τ≤47:=by clear * - ha hn mn mh de big hy pol no;omega
   have branches:τ=16∨τ=32:=by clear * - big dv top;omega
   rcases branches with rfl|rfl <;> omega
 have ge16:0≤8*a+20*ρ-8*τ:=by clear * - de ge12;omega
 clear * - ha hn mn mh ge16 big hy pol
 omega
theorem chigh16L34_2 {l:ℕ} {a H ρ τ y t φ i m:ℤ}
 (s:Site 2 l a H ρ τ y t φ i m) (dv:16∣τ) (jl:3≤l∧l≤4):
 818064*(a%2)+(if 1≤a then 72489 else 0)≤490820*(8*a+20*ρ-8*τ)+202138*H-128698*a+419620*y-143140*τ+226404*max 0 (τ-16)+150352*i+910372*m:=by
 have ha:=s.ha;have ht:=s.ht;have tt:=s.intt;have hn:=s.nn;have mn:=s.mn
 have mh:=s.mid (by decide)
 have f:=s.fl (by omega)
 have az:=f.az (by omega)
 have sz:=f.sz (by omega)
 have rz:=f.rz (by omega)
 have hrz:(a+y+ρ-2*τ+t)%4=0:=by clear * - az sz rz;omega
 obtain ⟨d,pol,pos,mi,tr,n4⟩:=s.d rfl
 have hy:=s.node (by decide)
 by_cases zero:τ=0
 · subst τ
   simp at hy pol ⊢;subst y
   have z0:8*a+20*ρ-8*0=0→a=0:=fun e=>(pos e).2 rfl
   clear * - ha tt hn mn mh d pol hrz az sz z0
   omega
 have big:16≤τ:=by clear * - dv ht zero;omega
 rw[max_eq_right (by omega:0≤τ-16)]
 rw[ite_eq_left (by omega:0<τ)] at hy
 rcases pol with ⟨z,_⟩|⟨_,pol⟩
 · omega
 by_cases de:8*a+20*ρ-8*τ= 0
 · have hH:=(pos de).1 (by omega)
   have pay:1≤a→1≤ i:=fun aa=>s.two rfl aa (by omega) (by omega)
   have hard:=s.hard (by omega) (by omega) (Or.inr ⟨rfl,de⟩)
   have plus:=hard.plus (by omega)
   have odd:=hard.odd (by omega)
   simp only [root1] at plus odd
   have small:2*a≤τ:=by clear * - de ha hH big tt hy plus;omega
   have residue:(τ-a-5)%10=0:=by clear * - de az hy dv;omega
   clear * - ha hn mn tt mh de hrz az sz dv big hy hH odd plus pay small residue
   by_contra! no
   have top:τ≤63:=by clear * - ha hn mn mh de big hy hH no;omega
   have branches:τ=16∨τ=32∨τ=48:=by clear * - big dv top;omega
   rcases branches with rfl|rfl|rfl <;> omega
 have ge20:4≤8*a+20*ρ-8*τ:=by clear * - de d;omega
 by_cases de:8*a+20*ρ-8*τ= 4
 · clear * - ha hn mn tt mh de hrz az sz dv big hy pol
   by_contra! no
   have top:τ≤31:=by clear * - ha hn mn mh de big hy pol no;omega
   have branches:τ=16:=by clear * - big dv top;omega
   rcases branches with rfl;omega
 have ge24:8≤8*a+20*ρ-8*τ:=by clear * - de ge20;omega
 clear * - ha hn mn mh ge24 big hy pol
 omega
theorem chigh16L34_3 {l:ℕ} {a H ρ τ y t φ i m:ℤ}
 (s:Site 3 l a H ρ τ y t φ i m) (dv:16∣τ) (jl:3≤l∧l≤4):
 818064*(a%2)≤490820*(8*a+20*ρ-8*τ)+202138*H-128698*a+419620*y-143140*τ+226404*max 0 (τ-16)-3865897:=by
 have ha:=s.ha;have ht:=s.ht;have tt:=s.intt;have hn:=s.nn;have mn:=s.mn
 have mh:=s.mid (by decide)
 have f:=s.fl (by omega)
 have az:=f.az (by omega)
 have sz:=f.sz (by omega)
 have rz:=f.rz (by omega)
 have hrz:(a+y+ρ-2*τ+t)%4=0:=by clear * - az sz rz;omega
 obtain ⟨d,sim,tr⟩:=s.tri rfl
 have hy:=s.node (by decide)
 clear * - ha ht tt mh d sim hy
 omega
theorem chigh16L34_4 {l:ℕ} {a H ρ τ y t φ i m:ℤ}
 (s:Site 4 l a H ρ τ y t φ i m) (dv:16∣τ) (jl:3≤l∧l≤4):
 818064*(a%2)≤490820*(8*a+20*ρ-8*τ)+202138*H-128698*a+419620*y-143140*τ+226404*max 0 (τ-16):=by
 have ha:=s.ha;have ht:=s.ht;have tt:=s.intt;have hn:=s.nn;have mn:=s.mn
 have mh:=s.mid (by decide)
 have f:=s.fl (by omega)
 have az:=f.az (by omega)
 have sz:=f.sz (by omega)
 have rz:=f.rz (by omega)
 have hrz:(a+y+ρ-2*τ+t)%4=0:=by clear * - az sz rz;omega
 obtain ⟨⟨yl,yh⟩,yu,d,do0,pol,pos,mi,tr1,tr2⟩:=s.out rfl
 obtain ⟨_,_,ext0,ext1,ext2,_⟩:=s.extra rfl
 by_cases zero:τ=0
 · subst τ
   have z0:8*a+20*ρ-8*0=0→a=0:=fun e=>ext0 e rfl
   clear * - ha tt mh yl yh d pol z0 do0 az sz hrz
   omega
 have big:16≤τ:=by clear * - dv ht zero;omega
 rw[max_eq_right (by omega:0≤τ-16)]
 have hy:=yu (by omega)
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
   clear * - ha hn mn tt mh de hrz az sz dv big hy hH stop ex ex2
   by_contra! no
   have top:τ≤63:=by clear * - ha hn mn mh de big hy hH no;omega
   have branches:τ=16∨τ=32∨τ=48:=by clear * - big dv top;omega
   rcases branches with rfl|rfl|rfl <;> omega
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
   clear * - ha hn mn tt mh de hrz az sz dv big hy pol stop
   by_contra! no
   have top:τ≤47:=by clear * - ha hn mn mh de big hy pol no;omega
   have branches:τ=16∨τ=32:=by clear * - big dv top;omega
   rcases branches with rfl|rfl <;> omega
 have ge24:8≤8*a+20*ρ-8*τ:=by clear * - de ge20;omega
 by_cases de:8*a+20*ρ-8*τ= 8
 · clear * - ha hn mn tt mh de hrz az sz dv big hy pol
   by_contra! no
   have top:τ≤31:=by clear * - ha hn mn mh de big hy pol no;omega
   have branches:τ=16:=by clear * - big dv top;omega
   rcases branches with rfl;omega
 have ge28:12≤8*a+20*ρ-8*τ:=by clear * - de ge24;omega
 clear * - ha hn mn mh ge28 big hy pol
 omega
theorem certhigh16L34 {h:ℤ} {l:ℕ} (level:h=16) (jl:3≤l∧l≤4):
 Check ⟨490820,202138,-128698,419620,-143140,226404,0⟩ tall h l:=by
 intro k a H ρ τ y t φ i m row dv
 have hi:=row.nn;have hm:=row.mn;have cap:=row.kind
 subst h;have dw:=dv
 interval_cases k
 ·have c:=chigh16L34_0 row dw jl;simp [tall,Rate.pen,Rate.node,Mix.eval];omega
 ·have c:=chigh16L34_1 row dw jl;simp [tall,Rate.pen,Rate.node,Mix.eval];omega
 ·have c:=chigh16L34_2 row dw jl;simp [tall,Rate.pen,Rate.node,Mix.eval];omega
 ·have c:=chigh16L34_3 row dw jl;simp [tall,Rate.pen,Rate.node,Mix.eval];omega
 ·have c:=chigh16L34_4 row dw jl;simp [tall,Rate.pen,Rate.node,Mix.eval];omega
theorem payhigh16L34 {W A R H Y₀ S U C B n0 n1 v den E i m h:ℤ} {l:ℕ}
 (b:Bounds W A R H Y₀ S U C B)
 (invoice:∀ (p:Mix) (r:Rate),Check p r h l→
    r.total (p.eval (8*A+20*R-8*(262144+U)) H A Y₀ (262144+U) C B) n0 n1 v den E i m)
 (level:h=16) (jl:3≤l∧l≤4):
 Rate.paid tall 4033966 W n0 n1 v den E i m:=by
 have data:=invoice _ _ (certhigh16L34 level jl)
 obtain ⟨hm,hu,hy,he,hc,hn,hb,ha⟩:=b
 unfold Rate.paid;simp only[Rate.total,Mix.eval] at data
 rcases ha with ha|ha<;>linarith only[hm,hu,hy,he,hc,hn,hb,data,ha]
end ProximityPrize.SubmissionBinaryLower.BetaDirect6430.J60
