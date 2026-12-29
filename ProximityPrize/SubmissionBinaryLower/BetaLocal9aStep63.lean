import ProximityPrize.SubmissionBinaryLower.BetaLocal64u2x8hi
import ProximityPrize.SubmissionBinaryLower.BetaInfinity48
set_option Elab.async false
set_option linter.all false
noncomputable section
section UnitBetaLocal64high8L34
namespace ProximityPrize.SubmissionBinaryLower.ufn.J60
open ubQ.Jet60
set_option maxRecDepth 7000
set_option maxHeartbeats 6000000
theorem uBdO {l:ℕ} {a H ρ τ y t φ i m:ℤ}
 (s:Site 0 l a H ρ τ y t φ i m) (dv:8∣τ) (jl:3<=l/\l<=4):
 820237*(a%2)<=490891*(8*a+20*ρ-8*τ)+133002*H-60130*a+426902*y-209941*τ+351558*max 0 (τ-8)+7150967+148104*i+912789*m:=by
 have ha:=s.ha;have ht:=s.ht;have tt:=s.intt;have hn:=s.nn;have mn:=s.mn
 have mh:=s.low (by decide)
 have f:=s.fl (by clear*-jl;omega)
 have az:=f.az (by clear*-jl;omega)
 have sz:=f.sz (by clear*-jl;omega)
 have rz:=f.rz (by clear*-jl;omega)
 have hrz:(a+y+ρ-2*τ+t)%4=0:=by clear*-az sz rz;omega
 obtain ⟨d,pol⟩:=s.z rfl
 have hy:=s.node (by decide)
 by_cases zero:τ=0
 · subst τ
   simp at hy pol ⊢;subst y
   clear*-ha tt hn mn mh d pol hrz az sz
   first | lia | omega
 have big:8<=τ:=by clear*-dv ht zero;omega
 rw[max_eq_right (by clear*-big;omega:0<=τ-8)]
 rw[ite_eq_left (by clear*-big;omega:0<τ)] at hy
 rcases pol with ⟨z,_⟩|⟨_,pol⟩
 · exact (zero z).elim
 by_cases de:8*a+20*ρ-8*τ= -12
 · have steps:=s.wj0 (by clear*-jl;omega) (by clear*-big;omega)
   have stop:2<=a->3<=t->t+(a+y+ρ-2*τ+t)/2<=2:=by
    intro aa th
    by_contra! n
    apply steps.stop3 (by clear*-jl;omega) (by clear*-de aa big hy;omega) (by clear*-de aa big hy mh pol;omega)
      (by clear*-de aa hy;omega) (by clear*-de hy;omega) _ th n
    unfold ufA
    clear*-de aa th big hy
    omega
   clear*-ha hn mn tt mh de hrz az sz dv big hy pol stop
   by_contra! no
   have top:τ<=15:=by clear*-ha hn mn mh de big hy pol no;first | lia | omega
   have branches:τ=8:=by clear*-big dv top;omega
   rcases branches with rfl;first | lia | omega
 have ge8:-8<=8*a+20*ρ-8*τ:=by clear*-de d;omega
 clear*-ha hn mn mh ge8 big hy pol
 first | lia | omega
theorem uBdP {l:ℕ} {a H ρ τ y t φ i m:ℤ}
 (s:Site 1 l a H ρ τ y t φ i m) (dv:8∣τ) (jl:3<=l/\l<=4):
 820237*(a%2)<=490891*(8*a+20*ρ-8*τ)+133002*H-60130*a+426902*y-209941*τ+351558*max 0 (τ-8)+3537957+148104*i+912789*m:=by
 have ha:=s.ha;have ht:=s.ht;have tt:=s.intt;have hn:=s.nn;have mn:=s.mn
 have mh:=s.low (by decide)
 have f:=s.fl (by clear*-jl;omega)
 have az:=f.az (by clear*-jl;omega)
 have sz:=f.sz (by clear*-jl;omega)
 have rz:=f.rz (by clear*-jl;omega)
 have hrz:(a+y+ρ-2*τ+t)%4=0:=by clear*-az sz rz;omega
 obtain ⟨d,pol,pos,first,tr⟩:=s.o rfl
 have hy:=s.node (by decide)
 by_cases zero:τ=0
 · subst τ
   simp at hy pol ⊢;subst y
   have ex:8*a+20*ρ-8*0≠ -8:=by intro hh;have:=(pos hh).1;omega
   have first0:8*a+20*ρ-8*0= -4->a=7->5<=H:=fun eq=>(first eq).1 rfl
   clear*-ha tt hn mn mh d pol hrz az sz ex first0
   first | lia | omega
 have big:8<=τ:=by clear*-dv ht zero;omega
 rw[max_eq_right (by clear*-big;omega:0<=τ-8)]
 rw[ite_eq_left (by clear*-big;omega:0<τ)] at hy
 rcases pol with ⟨z,_⟩|⟨_,pol⟩
 · exact (zero z).elim
 by_cases de:8*a+20*ρ-8*τ= -8
 · have hH:=(pos de).2
   have pay:2<=a->1<= i:=fun aa=>s.one rfl aa (by clear*-hH aa;omega) (by clear*-big;omega)
   have steps:=s.wj0 (by clear*-jl;omega) (by clear*-big;omega)
   have stop:2<=a->3<=t->t+(a+y+ρ-2*τ+t)/2<=2:=by
    intro aa th
    by_contra! n
    apply steps.stop3 (by clear*-jl;omega) (by clear*-de aa big hy;omega) (by clear*-de aa big hy mh pol;omega)
      (by clear*-de aa hy;omega) (by clear*-de hy;omega) _ th n
    unfold ufA
    clear*-de aa th big hy
    omega
   have cp:2<=a->4*(ufA a ρ τ y t-1-t)<=4:=by
    intro aa
    have b:=steps.cap (by clear*-jl;omega) (by clear*-de aa big hy;omega) (by clear*-de aa big hy mh pol;omega) (by clear*-de aa hy;omega)
    rw[de,hy] at b
    rw[hy];clear*-b;omega
   have tip:2<=a->3*a<=2*t+4:=by
    intro aa
    have b:=cp aa
    unfold ufA at b
    have st:=stop aa (by clear*-aa hH tt hy;omega)
    clear*-de aa b big hy st tt hH
    first | lia | omega
   have hard:=s.hard (by clear*-jl;omega) (by clear*-big;omega) (Or.inl ⟨rfl,de⟩)
   have odd:=hard.odd (by clear*-jl;omega)
   simp only [wd1] at odd
   clear*-ha hn mn tt mh de hrz az sz dv big hy hH stop tip odd pay
   by_contra! no
   have top:τ<=31:=by clear*-ha hn mn mh de big hy hH no;first | lia | omega
   have branches:τ=8\/τ=16\/τ=24:=by clear*-big dv top;omega
   rcases branches with rfl|rfl|rfl<;>first | lia | omega
 have ge12:-4<=8*a+20*ρ-8*τ:=by clear*-de d;omega
 by_cases de:8*a+20*ρ-8*τ= -4
 · have bad:=s.fresh1 rfl
   clear*-ha hn mn tt mh de hrz az sz dv big hy pol bad
   by_contra! no
   have top:τ<=15:=by clear*-ha hn mn mh de big hy pol no;first | lia | omega
   have branches:τ=8:=by clear*-big dv top;omega
   rcases branches with rfl;first | lia | omega
 have ge16:0<=8*a+20*ρ-8*τ:=by clear*-de ge12;omega
 clear*-ha hn mn mh ge16 big hy pol
 first | lia | omega
theorem uBdQ {l:ℕ} {a H ρ τ y t φ i m:ℤ}
 (s:Site 2 l a H ρ τ y t φ i m) (dv:8∣τ) (jl:3<=l/\l<=4):
 820237*(a%2)+(if 1<=a then 72677 else 0)<=490891*(8*a+20*ρ-8*τ)+133002*H-60130*a+426902*y-209941*τ+351558*max 0 (τ-8)+148104*i+912789*m:=by
 have ha:=s.ha;have ht:=s.ht;have tt:=s.intt;have hn:=s.nn;have mn:=s.mn
 have mh:=s.mid (by decide)
 have f:=s.fl (by clear*-jl;omega)
 have az:=f.az (by clear*-jl;omega)
 have sz:=f.sz (by clear*-jl;omega)
 have rz:=f.rz (by clear*-jl;omega)
 have hrz:(a+y+ρ-2*τ+t)%4=0:=by clear*-az sz rz;omega
 obtain ⟨d,pol,pos,mi,tr,n4⟩:=s.d rfl
 have hy:=s.node (by decide)
 by_cases zero:τ=0
 · subst τ
   simp at hy pol ⊢;subst y
   have z0:8*a+20*ρ-8*0=0->a=0:=fun e=>(pos e).2 rfl
   clear*-ha tt hn mn mh d pol hrz az sz z0
   first | lia | omega
 have big:8<=τ:=by clear*-dv ht zero;omega
 rw[max_eq_right (by clear*-big;omega:0<=τ-8)]
 rw[ite_eq_left (by clear*-big;omega:0<τ)] at hy
 rcases pol with ⟨z,_⟩|⟨_,pol⟩
 · exact (zero z).elim
 by_cases de:8*a+20*ρ-8*τ= 0
 · have hH:=(pos de).1 (by clear*-big;omega)
   have pay:1<=a->1<= i:=fun aa=>s.two rfl aa (by clear*-hH aa;omega) (by clear*-big;omega)
   have hard:=s.hard (by clear*-jl;omega) (by clear*-big;omega) (Or.inr ⟨rfl,de⟩)
   have plus:=hard.plus (by clear*-jl;omega)
   have odd:=hard.odd (by clear*-jl;omega)
   simp only [wd1] at plus odd
   clear*-ha hn mn tt mh de hrz az sz dv big hy hH odd plus pay
   by_contra! no
   have top:τ<=23:=by clear*-ha hn mn mh de big hy hH no;first | lia | omega
   have branches:τ=8\/τ=16:=by clear*-big dv top;omega
   rcases branches with rfl|rfl<;>first | lia | omega
 have ge20:4<=8*a+20*ρ-8*τ:=by clear*-de d;omega
 by_cases de:8*a+20*ρ-8*τ= 4
 · clear*-ha hn mn tt mh de hrz az sz dv big hy pol
   by_contra! no
   have top:τ<=15:=by clear*-ha hn mn mh de big hy pol no;first | lia | omega
   have branches:τ=8:=by clear*-big dv top;omega
   rcases branches with rfl;first | lia | omega
 have ge24:8<=8*a+20*ρ-8*τ:=by clear*-de ge20;omega
 clear*-ha hn mn mh ge24 big hy pol
 first | lia | omega
theorem uBdR {l:ℕ} {a H ρ τ y t φ i m:ℤ}
 (s:Site 3 l a H ρ τ y t φ i m) (dv:8∣τ) (jl:3<=l/\l<=4):
 820237*(a%2)<=490891*(8*a+20*ρ-8*τ)+133002*H-60130*a+426902*y-209941*τ+351558*max 0 (τ-8)-3881737:=by
 have ha:=s.ha;have ht:=s.ht;have tt:=s.intt;have hn:=s.nn;have mn:=s.mn
 have mh:=s.mid (by decide)
 have f:=s.fl (by clear*-jl;omega)
 have az:=f.az (by clear*-jl;omega)
 have sz:=f.sz (by clear*-jl;omega)
 have rz:=f.rz (by clear*-jl;omega)
 have hrz:(a+y+ρ-2*τ+t)%4=0:=by clear*-az sz rz;omega
 obtain ⟨d,sim,tr⟩:=s.tri rfl
 have hy:=s.node (by decide)
 clear*-ha ht tt mh d sim hy
 omega
theorem uBdS {l:ℕ} {a H ρ τ y t φ i m:ℤ}
 (s:Site 4 l a H ρ τ y t φ i m) (dv:8∣τ) (jl:3<=l/\l<=4):
 820237*(a%2)<=490891*(8*a+20*ρ-8*τ)+133002*H-60130*a+426902*y-209941*τ+351558*max 0 (τ-8):=by
 have ha:=s.ha;have ht:=s.ht;have tt:=s.intt;have hn:=s.nn;have mn:=s.mn
 have mh:=s.mid (by decide)
 have f:=s.fl (by clear*-jl;omega)
 have az:=f.az (by clear*-jl;omega)
 have sz:=f.sz (by clear*-jl;omega)
 have rz:=f.rz (by clear*-jl;omega)
 have hrz:(a+y+ρ-2*τ+t)%4=0:=by clear*-az sz rz;omega
 obtain ⟨⟨yl,yh⟩,yu,d,do0,pol,pos,mi,tr1,tr2⟩:=s.out rfl
 obtain ⟨_,_,ext0,ext1,ext2,_⟩:=s.extra rfl
 by_cases zero:τ=0
 · subst τ
   have z0:8*a+20*ρ-8*0=0->a=0:=fun e=>ext0 e rfl
   clear*-ha tt mh yl yh d pol z0 do0 az sz hrz
   first | lia | omega
 have big:8<=τ:=by clear*-dv ht zero;omega
 rw[max_eq_right (by clear*-big;omega:0<=τ-8)]
 have hy:=yu (by clear*-big;omega)
 by_cases de:8*a+20*ρ-8*τ= 0
 · obtain ⟨hH,ho⟩:=pos (by clear*-big;omega) de
   have ex:3<=a->a≠H:=fun aa eq=>ext1 de eq (by clear*-jl;omega) (by clear*-jl;omega) (by clear*-big;omega) aa
   have ex2:τ=32->a=2->a≠H:=fun et aa eq=>ext2 de eq (by clear*-jl;omega) (by clear*-jl;omega) et aa
   have steps:=s.wj0 (by clear*-jl;omega) (by clear*-big;omega)
   have stop:2<=a->3<=t->t+(a+y+ρ-2*τ+t)/2<=2:=by
    intro aa th
    by_contra! n
    apply steps.stop3 (by clear*-jl;omega) (by clear*-de aa big hy;omega) (by clear*-de aa big hy mh pol;omega)
      (by clear*-de aa hy;omega) (by clear*-de hy;omega) _ th n
    unfold ufA
    clear*-de aa th big hy
    omega
   clear*-ha hn mn tt mh de hrz az sz dv big hy hH stop ex ex2
   by_contra! no
   have top:τ<=31:=by clear*-ha hn mn mh de big hy hH no;first | lia | omega
   have branches:τ=8\/τ=16\/τ=24:=by clear*-big dv top;omega
   rcases branches with rfl|rfl|rfl<;>first | lia | omega
 have ge20:4<=8*a+20*ρ-8*τ:=by clear*-de d;omega
 by_cases de:8*a+20*ρ-8*τ= 4
 · have steps:=s.wj0 (by clear*-jl;omega) (by clear*-big;omega)
   have stop:2<=a->3<=t->t+(a+y+ρ-2*τ+t)/2<=2:=by
    intro aa th
    by_contra! n
    apply steps.stop3 (by clear*-jl;omega) (by clear*-de aa big hy;omega) (by clear*-de aa big hy mh pol;omega)
      (by clear*-de aa hy;omega) (by clear*-de hy;omega) _ th n
    unfold ufA
    clear*-de aa th big hy
    omega
   clear*-ha hn mn tt mh de hrz az sz dv big hy pol stop
   by_contra! no
   have top:τ<=15:=by clear*-ha hn mn mh de big hy pol no;first | lia | omega
   have branches:τ=8:=by clear*-big dv top;omega
   rcases branches with rfl;first | lia | omega
 have ge24:8<=8*a+20*ρ-8*τ:=by clear*-de ge20;omega
 clear*-ha hn mn mh ge24 big hy pol
 first | lia | omega
theorem uBaA {h:ℤ} {l:ℕ} (level:h=8) (jl:3<=l/\l<=4):
 Check ⟨490891,133002,-60130,426902,-209941,351558,0⟩ tall h l:=by
 intro k a H ρ τ y t φ i m row dv
 have hi:=row.nn;have hm:=row.mn;have cap:=row.kind
 subst h;have dw:=dv
 interval_cases k
 ·have c:=uBdO row dw jl;clear*-c hi hm;simp [tall,Rate.pen,Rate.node,Mix.eval];omega
 ·have c:=uBdP row dw jl;clear*-c hi hm;simp [tall,Rate.pen,Rate.node,Mix.eval];omega
 ·have c:=uBdQ row dw jl;clear*-c hi hm;simp [tall,Rate.pen,Rate.node,Mix.eval];omega
 ·have c:=uBdR row dw jl;clear*-c hi hm;simp [tall,Rate.pen,Rate.node,Mix.eval];omega
 ·have c:=uBdS row dw jl;clear*-c hi hm;simp [tall,Rate.pen,Rate.node,Mix.eval];omega
theorem uChr {W A R H Y₀ S U C B n0 n1 v den E i m h:ℤ} {l:ℕ}
 (b:Bounds W A R H Y₀ S U C B)
 (invoice:∀ (p:Mix) (r:Rate),Check p r h l->
    r.total (p.eval (8*A+20*R-8*(262144+U)) H A Y₀ (262144+U) C B) n0 n1 v den E i m)
 (level:h=8) (jl:3<=l/\l<=4):
 Rate.paid tall 4086600 W n0 n1 v den E i m:=by
 have data:=invoice _ _ (uBaA level jl)
 obtain ⟨hm,hu,hy,he,hc,hn,hb,ha⟩:=b
 unfold Rate.paid;simp only[Rate.total,Mix.eval] at data
 rcases ha with ha|ha<;>linarith only[hm,hu,hy,he,hc,hn,hb,data,ha]
end ProximityPrize.SubmissionBinaryLower.ufn.J60
end UnitBetaLocal64high8L34
section UnitBetaLocal64high16L34
namespace ProximityPrize.SubmissionBinaryLower.ufn.J60
open ubQ.Jet60
set_option maxRecDepth 7000
set_option maxHeartbeats 6000000
theorem uBdE {l:ℕ} {a H ρ τ y t φ i m:ℤ}
 (s:Site 0 l a H ρ τ y t φ i m) (dv:16∣τ) (jl:3<=l/\l<=4):
 820237*(a%2)<=492748*(8*a+20*ρ-8*τ)+199408*H-141392*a+416538*y-144750*τ+224990*max 0 (τ-16)+7150967+148104*i+912789*m:=by
 have ha:=s.ha;have ht:=s.ht;have tt:=s.intt;have hn:=s.nn;have mn:=s.mn
 have mh:=s.low (by decide)
 have f:=s.fl (by clear*-jl;omega)
 have az:=f.az (by clear*-jl;omega)
 have sz:=f.sz (by clear*-jl;omega)
 have rz:=f.rz (by clear*-jl;omega)
 have hrz:(a+y+ρ-2*τ+t)%4=0:=by clear*-az sz rz;omega
 obtain ⟨d,pol⟩:=s.z rfl
 have hy:=s.node (by decide)
 by_cases zero:τ=0
 · subst τ
   simp at hy pol ⊢;subst y
   clear*-ha tt hn mn mh d pol hrz az sz
   first | lia | omega
 have big:16<=τ:=by clear*-dv ht zero;omega
 rw[max_eq_right (by clear*-big;omega:0<=τ-16)]
 rw[ite_eq_left (by clear*-big;omega:0<τ)] at hy
 rcases pol with ⟨z,_⟩|⟨_,pol⟩
 · exact (zero z).elim
 by_cases de:8*a+20*ρ-8*τ= -12
 · have steps:=s.wj0 (by clear*-jl;omega) (by clear*-big;omega)
   have stop:2<=a->3<=t->t+(a+y+ρ-2*τ+t)/2<=2:=by
    intro aa th
    by_contra! n
    apply steps.stop3 (by clear*-jl;omega) (by clear*-de aa big hy;omega) (by clear*-de aa big hy mh pol;omega)
      (by clear*-de aa hy;omega) (by clear*-de hy;omega) _ th n
    unfold ufA
    clear*-de aa th big hy
    omega
   clear*-ha hn mn tt mh de hrz az sz dv big hy pol stop
   by_contra! no
   have top:τ<=47:=by clear*-ha hn mn mh de big hy pol no;first | lia | omega
   have branches:τ=16\/τ=32:=by clear*-big dv top;omega
   rcases branches with rfl|rfl<;>first | lia | omega
 have ge8:-8<=8*a+20*ρ-8*τ:=by clear*-de d;omega
 clear*-ha hn mn mh ge8 big hy pol
 first | lia | omega
theorem uBdF {l:ℕ} {a H ρ τ y t φ i m:ℤ}
 (s:Site 1 l a H ρ τ y t φ i m) (dv:16∣τ) (jl:3<=l/\l<=4):
 820237*(a%2)<=492748*(8*a+20*ρ-8*τ)+199408*H-141392*a+416538*y-144750*τ+224990*max 0 (τ-16)+3537957+148104*i+912789*m:=by
 have ha:=s.ha;have ht:=s.ht;have tt:=s.intt;have hn:=s.nn;have mn:=s.mn
 have mh:=s.low (by decide)
 have f:=s.fl (by clear*-jl;omega)
 have az:=f.az (by clear*-jl;omega)
 have sz:=f.sz (by clear*-jl;omega)
 have rz:=f.rz (by clear*-jl;omega)
 have hrz:(a+y+ρ-2*τ+t)%4=0:=by clear*-az sz rz;omega
 obtain ⟨d,pol,pos,first,tr⟩:=s.o rfl
 have hy:=s.node (by decide)
 by_cases zero:τ=0
 · subst τ
   simp at hy pol ⊢;subst y
   have ex:8*a+20*ρ-8*0≠ -8:=by intro hh;have:=(pos hh).1;omega
   have first0:8*a+20*ρ-8*0= -4->a=7->5<=H:=fun eq=>(first eq).1 rfl
   clear*-ha tt hn mn mh d pol hrz az sz ex first0
   first | lia | omega
 have big:16<=τ:=by clear*-dv ht zero;omega
 rw[max_eq_right (by clear*-big;omega:0<=τ-16)]
 rw[ite_eq_left (by clear*-big;omega:0<τ)] at hy
 rcases pol with ⟨z,_⟩|⟨_,pol⟩
 · exact (zero z).elim
 by_cases de:8*a+20*ρ-8*τ= -8
 · have hH:=(pos de).2
   have pay:2<=a->1<= i:=fun aa=>s.one rfl aa (by clear*-hH aa;omega) (by clear*-big;omega)
   have steps:=s.wj0 (by clear*-jl;omega) (by clear*-big;omega)
   have stop:2<=a->3<=t->t+(a+y+ρ-2*τ+t)/2<=2:=by
    intro aa th
    by_contra! n
    apply steps.stop3 (by clear*-jl;omega) (by clear*-de aa big hy;omega) (by clear*-de aa big hy mh pol;omega)
      (by clear*-de aa hy;omega) (by clear*-de hy;omega) _ th n
    unfold ufA
    clear*-de aa th big hy
    omega
   have cp:2<=a->4*(ufA a ρ τ y t-1-t)<=4:=by
    intro aa
    have b:=steps.cap (by clear*-jl;omega) (by clear*-de aa big hy;omega) (by clear*-de aa big hy mh pol;omega) (by clear*-de aa hy;omega)
    rw[de,hy] at b
    rw[hy];clear*-b;omega
   have tip:2<=a->3*a<=2*t+4:=by
    intro aa
    have b:=cp aa
    unfold ufA at b
    have st:=stop aa (by clear*-aa hH tt hy;omega)
    clear*-de aa b big hy st tt hH
    first | lia | omega
   have hard:=s.hard (by clear*-jl;omega) (by clear*-big;omega) (Or.inl ⟨rfl,de⟩)
   have odd:=hard.odd (by clear*-jl;omega)
   simp only [wd1] at odd
   have small:2*a<=τ:=by clear*-de ha hH big tt hy stop;first | lia | omega
   have residue:(τ-a-1)%10=0:=by clear*-de az hy dv;omega
   clear*-ha hn mn tt mh de hrz az sz dv big hy hH stop tip odd pay small residue
   by_contra! no
   have top:τ<=63:=by clear*-ha hn mn mh de big hy hH no;first | lia | omega
   have branches:τ=16\/τ=32\/τ=48:=by clear*-big dv top;omega
   rcases branches with rfl|rfl|rfl
   · first | lia | omega
   · have av:a=1\/a=11:=by clear*-ha small residue;omega
     rcases av with rfl|rfl<;>first | lia | omega
   · first | lia | omega
 have ge12:-4<=8*a+20*ρ-8*τ:=by clear*-de d;omega
 by_cases de:8*a+20*ρ-8*τ= -4
 · have bad:=s.fresh1 rfl
   have pay:=s.one rfl
   clear*-ha hn mn tt mh de hrz az sz dv big hy pol bad pay
   by_contra! no
   have top:τ<=47:=by clear*-ha hn mn mh de big hy pol no;first | lia | omega
   have branches:τ=16\/τ=32:=by clear*-big dv top;omega
   rcases branches with rfl|rfl<;>first | lia | omega
 have ge16:0<=8*a+20*ρ-8*τ:=by clear*-de ge12;omega
 clear*-ha hn mn mh ge16 big hy pol
 first | lia | omega
theorem uBdG {l:ℕ} {a H ρ τ y t φ i m:ℤ}
 (s:Site 2 l a H ρ τ y t φ i m) (dv:16∣τ) (jl:3<=l/\l<=4):
 820237*(a%2)+(if 1<=a then 72677 else 0)<=492748*(8*a+20*ρ-8*τ)+199408*H-141392*a+416538*y-144750*τ+224990*max 0 (τ-16)+148104*i+912789*m:=by
 have ha:=s.ha;have ht:=s.ht;have tt:=s.intt;have hn:=s.nn;have mn:=s.mn
 have mh:=s.mid (by decide)
 have f:=s.fl (by clear*-jl;omega)
 have az:=f.az (by clear*-jl;omega)
 have sz:=f.sz (by clear*-jl;omega)
 have rz:=f.rz (by clear*-jl;omega)
 have hrz:(a+y+ρ-2*τ+t)%4=0:=by clear*-az sz rz;omega
 obtain ⟨d,pol,pos,mi,tr,n4⟩:=s.d rfl
 have hy:=s.node (by decide)
 by_cases zero:τ=0
 · subst τ
   simp at hy pol ⊢;subst y
   have z0:8*a+20*ρ-8*0=0->a=0:=fun e=>(pos e).2 rfl
   clear*-ha tt hn mn mh d pol hrz az sz z0
   first | lia | omega
 have big:16<=τ:=by clear*-dv ht zero;omega
 rw[max_eq_right (by clear*-big;omega:0<=τ-16)]
 rw[ite_eq_left (by clear*-big;omega:0<τ)] at hy
 rcases pol with ⟨z,_⟩|⟨_,pol⟩
 · exact (zero z).elim
 by_cases de:8*a+20*ρ-8*τ= 0
 · have hH:=(pos de).1 (by clear*-big;omega)
   have pay:1<=a->1<= i:=fun aa=>s.two rfl aa (by clear*-hH aa;omega) (by clear*-big;omega)
   have hard:=s.hard (by clear*-jl;omega) (by clear*-big;omega) (Or.inr ⟨rfl,de⟩)
   have plus:=hard.plus (by clear*-jl;omega)
   have odd:=hard.odd (by clear*-jl;omega)
   simp only [wd1] at plus odd
   have small:2*a<=τ:=by clear*-de ha hH big tt hy plus;first | lia | omega
   have residue:(τ-a-5)%10=0:=by clear*-de az hy dv;omega
   clear*-ha hn mn tt mh de hrz az sz dv big hy hH odd plus pay small residue
   by_contra! no
   have top:τ<=63:=by clear*-ha hn mn mh de big hy hH no;first | lia | omega
   have branches:τ=16\/τ=32\/τ=48:=by clear*-big dv top;omega
   rcases branches with rfl|rfl|rfl<;>first | lia | omega
 have ge20:4<=8*a+20*ρ-8*τ:=by clear*-de d;omega
 by_cases de:8*a+20*ρ-8*τ= 4
 · clear*-ha hn mn tt mh de hrz az sz dv big hy pol
   by_contra! no
   have top:τ<=31:=by clear*-ha hn mn mh de big hy pol no;first | lia | omega
   have branches:τ=16:=by clear*-big dv top;omega
   rcases branches with rfl;first | lia | omega
 have ge24:8<=8*a+20*ρ-8*τ:=by clear*-de ge20;omega
 clear*-ha hn mn mh ge24 big hy pol
 first | lia | omega
theorem uBdH {l:ℕ} {a H ρ τ y t φ i m:ℤ}
 (s:Site 3 l a H ρ τ y t φ i m) (dv:16∣τ) (jl:3<=l/\l<=4):
 820237*(a%2)<=492748*(8*a+20*ρ-8*τ)+199408*H-141392*a+416538*y-144750*τ+224990*max 0 (τ-16)-3881737:=by
 have ha:=s.ha;have ht:=s.ht;have tt:=s.intt;have hn:=s.nn;have mn:=s.mn
 have mh:=s.mid (by decide)
 have f:=s.fl (by clear*-jl;omega)
 have az:=f.az (by clear*-jl;omega)
 have sz:=f.sz (by clear*-jl;omega)
 have rz:=f.rz (by clear*-jl;omega)
 have hrz:(a+y+ρ-2*τ+t)%4=0:=by clear*-az sz rz;omega
 obtain ⟨d,sim,tr⟩:=s.tri rfl
 have hy:=s.node (by decide)
 clear*-ha ht tt mh d sim hy
 omega
theorem uBdI {l:ℕ} {a H ρ τ y t φ i m:ℤ}
 (s:Site 4 l a H ρ τ y t φ i m) (dv:16∣τ) (jl:3<=l/\l<=4):
 820237*(a%2)<=492748*(8*a+20*ρ-8*τ)+199408*H-141392*a+416538*y-144750*τ+224990*max 0 (τ-16):=by
 have ha:=s.ha;have ht:=s.ht;have tt:=s.intt;have hn:=s.nn;have mn:=s.mn
 have mh:=s.mid (by decide)
 have f:=s.fl (by clear*-jl;omega)
 have az:=f.az (by clear*-jl;omega)
 have sz:=f.sz (by clear*-jl;omega)
 have rz:=f.rz (by clear*-jl;omega)
 have hrz:(a+y+ρ-2*τ+t)%4=0:=by clear*-az sz rz;omega
 obtain ⟨⟨yl,yh⟩,yu,d,do0,pol,pos,mi,tr1,tr2⟩:=s.out rfl
 obtain ⟨_,_,ext0,ext1,ext2,_⟩:=s.extra rfl
 by_cases zero:τ=0
 · subst τ
   have z0:8*a+20*ρ-8*0=0->a=0:=fun e=>ext0 e rfl
   clear*-ha tt mh yl yh d pol z0 do0 az sz hrz
   first | lia | omega
 have big:16<=τ:=by clear*-dv ht zero;omega
 rw[max_eq_right (by clear*-big;omega:0<=τ-16)]
 have hy:=yu (by clear*-big;omega)
 by_cases de:8*a+20*ρ-8*τ= 0
 · obtain ⟨hH,ho⟩:=pos (by clear*-big;omega) de
   have ex:3<=a->a≠H:=fun aa eq=>ext1 de eq (by clear*-jl;omega) (by clear*-jl;omega) (by clear*-big;omega) aa
   have ex2:τ=32->a=2->a≠H:=fun et aa eq=>ext2 de eq (by clear*-jl;omega) (by clear*-jl;omega) et aa
   have steps:=s.wj0 (by clear*-jl;omega) (by clear*-big;omega)
   have stop:2<=a->3<=t->t+(a+y+ρ-2*τ+t)/2<=2:=by
    intro aa th
    by_contra! n
    apply steps.stop3 (by clear*-jl;omega) (by clear*-de aa big hy;omega) (by clear*-de aa big hy mh pol;omega)
      (by clear*-de aa hy;omega) (by clear*-de hy;omega) _ th n
    unfold ufA
    clear*-de aa th big hy
    omega
   clear*-ha hn mn tt mh de hrz az sz dv big hy hH stop ex ex2
   by_contra! no
   have top:τ<=63:=by clear*-ha hn mn mh de big hy hH no;first | lia | omega
   have branches:τ=16\/τ=32\/τ=48:=by clear*-big dv top;omega
   rcases branches with rfl|rfl|rfl<;>first | lia | omega
 have ge20:4<=8*a+20*ρ-8*τ:=by clear*-de d;omega
 by_cases de:8*a+20*ρ-8*τ= 4
 · have steps:=s.wj0 (by clear*-jl;omega) (by clear*-big;omega)
   have stop:2<=a->3<=t->t+(a+y+ρ-2*τ+t)/2<=2:=by
    intro aa th
    by_contra! n
    apply steps.stop3 (by clear*-jl;omega) (by clear*-de aa big hy;omega) (by clear*-de aa big hy mh pol;omega)
      (by clear*-de aa hy;omega) (by clear*-de hy;omega) _ th n
    unfold ufA
    clear*-de aa th big hy
    omega
   clear*-ha hn mn tt mh de hrz az sz dv big hy pol stop
   by_contra! no
   have top:τ<=47:=by clear*-ha hn mn mh de big hy pol no;first | lia | omega
   have branches:τ=16\/τ=32:=by clear*-big dv top;omega
   rcases branches with rfl|rfl<;>first | lia | omega
 have ge24:8<=8*a+20*ρ-8*τ:=by clear*-de ge20;omega
 by_cases de:8*a+20*ρ-8*τ= 8
 · clear*-ha hn mn tt mh de hrz az sz dv big hy pol
   by_contra! no
   have top:τ<=31:=by clear*-ha hn mn mh de big hy pol no;first | lia | omega
   have branches:τ=16:=by clear*-big dv top;omega
   rcases branches with rfl;first | lia | omega
 have ge28:12<=8*a+20*ρ-8*τ:=by clear*-de ge24;omega
 clear*-ha hn mn mh ge28 big hy pol
 first | lia | omega
theorem uBZ8 {h:ℤ} {l:ℕ} (level:h=16) (jl:3<=l/\l<=4):
 Check ⟨492748,199408,-141392,416538,-144750,224990,0⟩ tall h l:=by
 intro k a H ρ τ y t φ i m row dv
 have hi:=row.nn;have hm:=row.mn;have cap:=row.kind
 subst h;have dw:=dv
 interval_cases k
 ·have c:=uBdE row dw jl;clear*-c hi hm;simp [tall,Rate.pen,Rate.node,Mix.eval];omega
 ·have c:=uBdF row dw jl;clear*-c hi hm;simp [tall,Rate.pen,Rate.node,Mix.eval];omega
 ·have c:=uBdG row dw jl;clear*-c hi hm;simp [tall,Rate.pen,Rate.node,Mix.eval];omega
 ·have c:=uBdH row dw jl;clear*-c hi hm;simp [tall,Rate.pen,Rate.node,Mix.eval];omega
 ·have c:=uBdI row dw jl;clear*-c hi hm;simp [tall,Rate.pen,Rate.node,Mix.eval];omega
theorem uChp {W A R H Y₀ S U C B n0 n1 v den E i m h:ℤ} {l:ℕ}
 (b:Bounds W A R H Y₀ S U C B)
 (invoice:∀ (p:Mix) (r:Rate),Check p r h l->
    r.total (p.eval (8*A+20*R-8*(262144+U)) H A Y₀ (262144+U) C B) n0 n1 v den E i m)
 (level:h=16) (jl:3<=l/\l<=4):
 Rate.paid tall 4086600 W n0 n1 v den E i m:=by
 have data:=invoice _ _ (uBZ8 level jl)
 obtain ⟨hm,hu,hy,he,hc,hn,hb,ha⟩:=b
 unfold Rate.paid;simp only[Rate.total,Mix.eval] at data
 rcases ha with ha|ha<;>linarith only[hm,hu,hy,he,hc,hn,hb,data,ha]
end ProximityPrize.SubmissionBinaryLower.ufn.J60
end UnitBetaLocal64high16L34
section UnitBetaEven65
namespace ProximityPrize.SubmissionBinaryLower.ufn.J60
open Polynomial ubY ubQ BetaKernel.NativeTypes
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open scoped Classical BigOperators
set_option maxRecDepth 6500
set_option maxHeartbeats 1800000
local notation "Fld" =>BinaryIRSProfile.Field
local notation "L" =>AlgebraicClosure Fld
local notation "jK" =>algebraMap Fld L
def ucQ (h u:ℤ):=if u = 2*h then u else if h = 2/\u = 8 then u else max 0 (u-h)
theorem uBlE {D:ubN} {S:ubh D} {p q r:Fld[X]}
  {data:NativeFlatBetaData S p q r} (F:wdt data) (s:Finset L):
  8*(∑ x∈s,ucQ F.order (wdK data x)) <=
   8*(data.e.natDegree:ℤ)+(data.source.natDegree:ℤ):=by
 have nz (p:Fld[X]) (pn:p≠0):p.map jK≠0:=
  (Polynomial.map_ne_zero_iff (jK).injective).mpr pn
 have md:((F.d0.map jK)*(F.e0.map jK)).derivative=((F.d0*F.e0).derivative).map jK:=by
  rw[<-Polynomial.map_mul,derivative_map]
 have b:=uAd5 (F.d0.map jK) (F.e0.map jK)
   (nz _ F.d_nonzero) (nz _ F.e_nonzero) (by rw[md];exact nz _ F.derivative_nonzero) s
 rw[md,natDegree_map_eq_of_injective (jK).injective] at b
 have pos:(0:ℤ)<F.order:=by exact_mod_cast F.wxR
 have bound (x:L) (_:x∈s):
   ucQ F.order (wdK data x) <=
    (F.order:ℤ)*(((F.d0.map jK).rootMultiplicity x:ℤ)-((F.d0.map jK).rootMultiplicity x:ℤ)%2):=by
  rw[F.zAt]
  generalize (F.d0.map jK).rootMultiplicity x = n
  unfold ucQ
  split_ifs with e v
  · have en:(n:ℤ)=2:=mul_left_cancel₀ pos.ne' (e.trans (mul_comm _ _))
    rw[en];norm_num
  · have en:(n:ℤ)=4:=by
      obtain ⟨h₂,h₈⟩:=v
      rw[h₂] at h₈
      omega
    rw[en,v.1];norm_num
  refine max_le (mul_nonneg pos.le (by omega)) ?_
  rw[<- mul_sub_one]
  exact mul_le_mul_of_nonneg_left (by omega) pos.le
 have a:=Finset.sum_le_sum bound
 rw[<-Finset.mul_sum] at a
 have u:=a.trans (mul_le_mul_of_nonneg_left b pos.le)
 have c:=Nat.mul_le_mul_left (8*F.order) F.derivative_cap
 have ha:8*F.order=2^(F.j+3):=by unfold wdt.order;rw[pow_add];ring
 have w:8*F.order*(data.source.natDegree/2^(F.j+3))<=data.source.natDegree:=by
  rw[ha];exact Nat.mul_div_le _ _
 have e:data.e.natDegree=F.order*F.e0.natDegree:=by rw[F.denominator,natDegree_pow];rfl
 have g:8*F.order*(F.d0*F.e0).derivative.natDegree<=8*data.e.natDegree+data.source.natDegree:=by
  rw[Nat.mul_add] at c
  rw[e,<- Nat.mul_assoc]
  exact c.trans (Nat.add_le_add_left w _)
 have g':8*(F.order:ℤ)*(F.d0*F.e0).derivative.natDegree<=8*(data.e.natDegree:ℤ)+(data.source.natDegree:ℤ):=by
  exact_mod_cast g
 linarith only [u,g']
def uik (p:Mix) (r:Rate) (h:ℤ) (l:ℕ):Prop:=
 ∀ {k:ℕ} {a H ρ τ y t φ i m:ℤ},Site k l a H ρ τ y t φ i m-> h∣τ->
 r.den*(a%2)+r.pen k a<=
 p.eval (8*a+20*ρ-8*τ) H a y τ (ucQ h τ) φ+r.node k+(r.i*i+r.m*m)
def ulU:Rate:=⟨6291243,3002490,3936928,1003588,56791,283376,224671⟩
end ProximityPrize.SubmissionBinaryLower.ufn.J60
end UnitBetaEven65
section UnitBetaOrders66
namespace ProximityPrize.SubmissionBinaryLower.ufn.J60
open ubQ
set_option maxHeartbeats 1200000
theorem Site.uuO {l:ℕ} {a H ρ τ y t φ i m:ℤ}
    (s:Site 4 l a H ρ τ y t φ i m):
    4*a<=8*a+20*ρ-8*τ+4*H-4*y\/
    a+16*τ+3*H<=8*a+20*ρ-8*τ+3*y\/
    3*a+32*τ<=8*a+20*ρ-8*τ+5*y:=by
  obtain ⟨θ,γ,u,B⟩:=(s.ext62 rfl).1
  have wr:=B.middle_wronskian_contact
  have eq:=B.wronskian_order
  rcases B.minimum_alternative with c|c|c
  · left;omega
  · right;left;omega
  · right;right;omega
theorem Site.jRJ {l:ℕ} {a H ρ τ y t φ i m:ℤ}
    (s:Site 4 l a H ρ τ y t φ i m):
    τ=4-> 8*a+20*ρ-8*τ=4-> a=2-> H=2-> False:=by
  intro ht hd ha hh
  obtain ⟨θ,γ,u,B⟩:=(s.ext62 rfl).1
  have hy:=B.source_unit_at_denominator_root (by omega)
  have wr:=B.middle_wronskian_contact
  have eq:=B.wronskian_order
  have al:=B.minimum_alternative
  have hp:=B.leading_parity (by omega)
  omega
end ProximityPrize.SubmissionBinaryLower.ufn.J60
end UnitBetaOrders66
section UnitBetaHigh65
namespace ProximityPrize.SubmissionBinaryLower.ufn.J60
open ubQ.Jet60
set_option maxRecDepth 7000
set_option maxHeartbeats 6000000
def zx1 (a ρ τ:ℤ):Prop:=20*(-ρ)<=7*a+16*τ+20
theorem Vl0 {k l:ℕ} {a H ρ τ y t φ i m D:ℤ}
 (s:Site k l a H ρ τ y t φ i m) (jl:3<=l/\l<=4) (big:32<=τ)
 (de:D=8*a+20*ρ-8*τ) (y0:0<=y) (y1:y<=1)
 (pol:a<=D\/4*a<=D+4*H+16)
 (pole:zx1 a ρ τ):
 (a<=D\/4*a<=D+12*y\/4*a<=2*H+D+14*y+4\/
   (14*a<=10*H+3*D+40*y+20-16*τ/\a<=D+24*τ+20)\/(492<=D/\2*a<=5*D+100)):=by
 by_cases sm:a<=D
 ·exact Or.inl sm
 by_cases h:4*a<=D+12*y
 ·exact Or.inr (Or.inl h)
 have hu:=s.ha
 have tt:=s.intt
 have c:=(s.wj0 (by omega) (by omega)).cap (by omega)
   (by clear*-hu sm h big de y1;omega)
   (by clear*-pol sm hu h big de y1;omega) (by omega)
 unfold ufA at c
 unfold zx1 at pole
 clear*-pole c de tt y0 y1 big hu
 omega
theorem jRl {l:ℕ} {a H ρ τ y t φ i m:ℤ}
 (s:Site 2 l a H ρ τ y t φ i m) (dv:4∣τ)
 (eq:8*a+20*ρ-8*τ=12):
 (τ=0/\y=0/\a<=12)\/(4<=τ/\y=1/\a<=H+2):=by
 have hy:=s.node (by decide)
 have ht:=s.ht
 by_cases hz:τ=0
 ·left
  have h:=(s.d rfl).2.1
  exact ⟨hz,hy.trans (if_neg (by omega)),by clear*-eq h hz;omega⟩
 right
 have lo:4<=τ:=by clear*-ht dv hz;omega
 have h:=s.umi (by omega)
 have ha:=s.ha
 have mh:=s.mid (by decide)
 refine ⟨lo,hy.trans (if_pos (by omega)),?_⟩
 clear*-ha mh h lo eq
 omega
end ProximityPrize.SubmissionBinaryLower.ufn.J60
end UnitBetaHigh65
