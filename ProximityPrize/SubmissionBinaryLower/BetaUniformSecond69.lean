import ProximityPrize.SubmissionBinaryLower.BetaMarkedRate70
set_option Elab.async false
set_option linter.all false
section ProofsBetaUniformSecond69
section UnitBetaHigh65
namespace ProximityPrize.SubmissionBinaryLower.ufn.J60
open ubQ.Jet60
set_option maxRecDepth 7000
set_option maxHeartbeats 6000000
theorem Kaz {l:ℕ} {a H ρ τ y t φ i m:ℤ}
 (s:Site 2 l a H ρ τ y t φ i m) (dv:64∣τ) (jl:l=4) (pole:kGp a H ρ τ):
 773844*(a%2)+(if 1<=a then 39797 else 0)<=512823*(8*a+20*ρ-8*τ)+153476*H-256060*a+427260*y+1603*τ+155142*i+912338*m:=by
 have ha:=s.ha;have ht:=s.ht;have tt:=s.intt;have hn:=s.nn;have mn:=s.mn
 have mh:=s.mid (by decide)
 have f:=s.fl (by first|grind -ring(liaSteps:=4000)|omega)
 have az:=f.az (by first|grind -ring(liaSteps:=4000)|omega)
 have sz:=f.sz (by first|grind -ring(liaSteps:=4000)|omega)
 have rz:=f.rz (by first|grind -ring(liaSteps:=4000)|omega)
 have ap:(a+y+ρ-2*τ+t)%4=0:=by clear*-az sz rz;first|grind -ring(liaSteps:=4000)|omega
 have uz:=f.uz (by first|grind -ring(liaSteps:=4000)|omega)
 have am:(a+y+ρ-2*τ+3*t)%8=0:=by clear*-az sz rz uz;first|grind -ring(liaSteps:=4000)|omega
 obtain ⟨d,pol,pos,mi,tr,n4⟩:=s.d rfl
 have hy:=s.node (by decide)
 by_cases zero:τ=0
 · subst τ
   simp at hy pol ⊢;subst y
   have z0:8*a+20*ρ-8*0=0->a=0:=fun e=>(pos e).2 rfl
   clear*-ha tt hn mn mh d pol ap az sz am z0;first|grind -ring(liaSteps:=4000)|omega
 have big:64<=τ:=by clear*-dv ht zero;first|grind -ring(liaSteps:=4000)|omega
 rw[ite_eq_left (by first|grind -ring(liaSteps:=4000)|omega:0<τ)] at hy
 rcases pol with ⟨z,_⟩|⟨_,pol⟩
 · first|grind -ring(liaSteps:=4000)|omega
 have pol':a<=8*a+20*ρ-8*τ\/4*a<=8*a+20*ρ-8*τ+4*H+16:=by clear*-pol hy;first|grind -ring(liaSteps:=4000)|omega
 have cc:=kGr s (by first|grind -ring(liaSteps:=4000)|omega) (by first|grind -ring(liaSteps:=4000)|omega) rfl (by first|grind -ring(liaSteps:=4000)|omega) (by first|grind -ring(liaSteps:=4000)|omega) pol' pole (by first|grind -ring(liaSteps:=4000)|omega)
 by_cases de:8*a+20*ρ-8*τ=0
 · have hH:=(pos de).1 (by first|grind -ring(liaSteps:=4000)|omega)
   have pay:1<=a->1<=i:=fun aa=>s.two rfl aa (by first|grind -ring(liaSteps:=4000)|omega) (by first|grind -ring(liaSteps:=4000)|omega)
   have ai:=s.hard (by first|grind -ring(liaSteps:=4000)|omega) (by first|grind -ring(liaSteps:=4000)|omega) (Or.inr ⟨rfl,de⟩)
   have al:2*a<=τ:=by
    by_contra! large
    have biga:2<=a:=by clear*-big large;first|grind -ring(liaSteps:=4000)|omega
    have high:3<=t:=by clear*-hH tt hy biga;first|grind -ring(liaSteps:=4000)|omega
    have q:3<=t+kls (a+y+ρ-2*τ) t:=by
     unfold kls
     clear*-large big de hy hH tt;first|grind -ring(liaSteps:=4000)|omega
    rcases ai.plus (by first|grind -ring(liaSteps:=4000)|omega) biga high q with lo|⟨k,_⟩ <;> first|grind -ring(liaSteps:=4000)|omega
   have ak:2*a<=H+9:=by
    clear*- cc hH de hy al big
    rcases cc with c|c|c|c|c <;> first|grind -ring(liaSteps:=4000)|omega
   have a8:a%2=1:=by clear*-az de hy dv;first|grind -ring(liaSteps:=4000)|omega
   have ab:=pay (by clear*-a8 ha;first|grind -ring(liaSteps:=4000)|omega)
   have aj:=ai.more (by first|grind -ring(liaSteps:=4000)|omega)
   unfold klA kls at aj
   have ao:=ai.tip (by first|grind -ring(liaSteps:=4000)|omega)
   have a7:5<=a->3*a>=2*t+3->a+y+ρ-2*τ<= -5->False:=by
    intro hh1 hh2 hh3
    rcases ao hh1 hh2 hh3 with q|⟨q,_⟩ <;> clear*- q hh1 <;> first|grind -ring(liaSteps:=4000)|omega
   have a9:(τ-a-5)%10=0:=by clear*-az de hy dv;first|grind -ring(liaSteps:=4000)|omega
   clear*- ha hn mn tt de dv big hy hH am az sz ak a8 ab a9 aj a7
   by_contra! no
   have u5Z:a<=37:=by
    clear*-no mn big ak ab a8 de hy;first|grind -ring(liaSteps:=4000)|omega
   have d8:(8:ℤ) ∣ 3*a+5-t:=by
    obtain ⟨u,hu⟩:=Int.dvd_of_emod_eq_zero am
    refine ⟨5*u+τ-2*t,?_⟩
    clear*-hu de hy;first|grind -ring(liaSteps:=4000)|omega
   obtain ⟨r,dr⟩:=d8
   rw [ite_eq_left (show 1<=a by clear*-ha a8;first|grind -ring(liaSteps:=4000)|omega)] at no
   have listR:r=1\/r=2\/r=3\/r=4\/r=5\/r=6:=by
    clear*-ha a8 ab ak no mn tt de big hy hH dr u5Z;first|grind -ring(liaSteps:=4000)|omega
   have pair:(a=7/\t=10)\/(a=11/\t=14)\/(a=17/\t=24)\/(a=21/\t=28)\/(a=3/\t=6):=by
    clear*- ha a8 ab ak no mn tt de big hy hH dr u5Z listR
    rcases listR with rfl|rfl|rfl|rfl|rfl|rfl <;> first|grind -ring(liaSteps:=4000)|omega
   rcases pair with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩
   · clear*-aj de dv big hy;first|grind -ring(liaSteps:=4000)|omega
   · exact a7 (by decide) (by decide) (by clear*-de big hy;first|grind -ring(liaSteps:=4000)|omega)
   · exact a7 (by decide) (by decide) (by clear*-de big hy;first|grind -ring(liaSteps:=4000)|omega)
   · exact a7 (by decide) (by decide) (by clear*-de big hy;first|grind -ring(liaSteps:=4000)|omega)
   · have bound:τ<=127:=by clear*-no mn ab tt de hy;first|grind -ring(liaSteps:=4000)|omega
     have choice:τ=64:=by clear*-bound dv big;first|grind -ring(liaSteps:=4000)|omega
     clear*- choice a9
     rcases choice with rfl <;> first|grind -ring(liaSteps:=4000)|omega
 have good:4<=8*a+20*ρ-8*τ:=by clear*-de d;first|grind -ring(liaSteps:=4000)|omega
 have h:=kGA big (by first|grind -ring(liaSteps:=4000)|omega) (by first|grind -ring(liaSteps:=4000)|omega) good pol' (by first|grind -ring(liaSteps:=4000)|omega) cc
 clear*-h hn mn;first|grind -ring(liaSteps:=4000)|omega
end ProximityPrize.SubmissionBinaryLower.ufn.J60
end UnitBetaHigh65
end ProofsBetaUniformSecond69
section ProofsBetaUniformFirst69
section UnitBetaHigh65
namespace ProximityPrize.SubmissionBinaryLower.ufn.J60
open ubQ.Jet60
set_option maxRecDepth 7000
set_option maxHeartbeats 6000000
theorem KaA {l:ℕ} {a H ρ τ y t φ i m:ℤ}
 (s:Site 1 l a H ρ τ y t φ i m) (dv:64∣τ) (jl:l=4) (pole:kGp a H ρ τ):
 773844*(a%2)<=512823*(8*a+20*ρ-8*τ)+153476*H-256060*a+427260*y+1603*τ+3647869+155142*i+912338*m:=by
 have ha:=s.ha;have ht:=s.ht;have tt:=s.intt;have hn:=s.nn;have mn:=s.mn
 have mh:=s.low (by decide)
 have f:=s.fl (by first|grind -ring(liaSteps:=4000)|omega)
 have az:=f.az (by first|grind -ring(liaSteps:=4000)|omega)
 have sz:=f.sz (by first|grind -ring(liaSteps:=4000)|omega)
 have rz:=f.rz (by first|grind -ring(liaSteps:=4000)|omega)
 have ak:(a+y+ρ-2*τ+t)%4=0:=by clear*-az sz rz;first|grind -ring(liaSteps:=4000)|omega
 have uz:=f.uz (by first|grind -ring(liaSteps:=4000)|omega)
 have ai:(a+y+ρ-2*τ+3*t)%8=0:=by clear*-az sz rz uz;first|grind -ring(liaSteps:=4000)|omega
 obtain ⟨d,pol,pos,first,tr⟩:=s.o rfl
 have hy:=s.node (by decide)
 by_cases zero:τ=0
 · subst τ
   simp at hy pol ⊢;subst y
   have ex:8*a+20*ρ-8*0≠ -8:=by intro hh;have:=(pos hh).1;first|grind -ring(liaSteps:=4000)|omega
   have ab:8*a+20*ρ-8*0= -4->a=7->5<=H:=fun eq=> (first eq).1 rfl
   have dk:8*a+20*ρ-8*0= -4\/0<=8*a+20*ρ-8*0:=by clear*-ex d;first|grind -ring(liaSteps:=4000)|omega
   clear*- ha hn mn mh pol dk ab tt ai sz az
   rcases dk with dk|dk
   · have alt:a<=2\/a=7:=by clear*-ha pol dk;first|grind -ring(liaSteps:=4000)|omega
     rcases alt with alt|rfl <;> first|grind -ring(liaSteps:=4000)|omega
   ·first|grind -ring(liaSteps:=4000)|omega
 have big:64<=τ:=by clear*-dv ht zero;first|grind -ring(liaSteps:=4000)|omega
 rw[ite_eq_left (by first|grind -ring(liaSteps:=4000)|omega:0<τ)] at hy
 rcases pol with ⟨z,_⟩|⟨_,pol⟩
 · first|grind -ring(liaSteps:=4000)|omega
 have pol':a<=8*a+20*ρ-8*τ\/4*a<=8*a+20*ρ-8*τ+4*H+16:=by clear*-pol hy;first|grind -ring(liaSteps:=4000)|omega
 have cc:=kGr s (by first|grind -ring(liaSteps:=4000)|omega) (by first|grind -ring(liaSteps:=4000)|omega) rfl (by first|grind -ring(liaSteps:=4000)|omega) (by first|grind -ring(liaSteps:=4000)|omega) pol' pole (by first|grind -ring(liaSteps:=4000)|omega)
 by_cases de:8*a+20*ρ-8*τ= -8
 · have hH:=(pos de).2
   have pay:2<=a->1<=i:=fun aa=>s.one rfl aa (by first|grind -ring(liaSteps:=4000)|omega) (by first|grind -ring(liaSteps:=4000)|omega)
   have steps:=s.law64 (by first|grind -ring(liaSteps:=4000)|omega) (by first|grind -ring(liaSteps:=4000)|omega)
   have stop:2<=a->3<=t->t+(a+y+ρ-2*τ+t)/2<=2:=by
    intro aa th
    by_contra! n
    apply steps.stop3 (by first|grind -ring(liaSteps:=4000)|omega) (by clear*-de aa big hy;first|grind -ring(liaSteps:=4000)|omega) (by clear*-de aa big hy mh pol;first|grind -ring(liaSteps:=4000)|omega)
      (by clear*-de aa hy;first|grind -ring(liaSteps:=4000)|omega) (by clear*-de hy;first|grind -ring(liaSteps:=4000)|omega) _ th n
    unfold ufA
    clear*-de aa th big hy;first|grind -ring(liaSteps:=4000)|omega
   have stopB:2<=a->3<=t->t+((a+y+ρ-2*τ+t)/2+t)/2<=2:=by
    intro aa th
    by_contra! n
    apply steps.stop (by first|grind -ring(liaSteps:=4000)|omega) (by clear*-de aa big hy;first|grind -ring(liaSteps:=4000)|omega) (by clear*-de aa big hy mh pol;first|grind -ring(liaSteps:=4000)|omega)
      (by clear*-de aa hy;first|grind -ring(liaSteps:=4000)|omega) (by clear*-de hy;first|grind -ring(liaSteps:=4000)|omega) _ th n
    unfold ufA
    clear*-de aa th big hy;first|grind -ring(liaSteps:=4000)|omega
   have cp:2<=a->4*(ufA a ρ τ y t-1-t)<=4:=by
    intro aa
    have b:=steps.cap (by first|grind -ring(liaSteps:=4000)|omega) (by clear*-de aa big hy;first|grind -ring(liaSteps:=4000)|omega) (by clear*-de aa big hy mh pol;first|grind -ring(liaSteps:=4000)|omega) (by clear*-de aa hy;first|grind -ring(liaSteps:=4000)|omega)
    rw[de,hy] at b
    rw[hy];clear*-b;first|grind -ring(liaSteps:=4000)|omega
   have tip:2<=a->3*a<=2*t+4:=by
    intro aa
    have b:=cp aa
    unfold ufA at b
    have st:=stop aa (by clear*-aa hH tt hy;first|grind -ring(liaSteps:=4000)|omega)
    clear*-de aa b big hy st tt hH;first|grind -ring(liaSteps:=4000)|omega
   have hard:=s.hard (by first|grind -ring(liaSteps:=4000)|omega) (by first|grind -ring(liaSteps:=4000)|omega) (Or.inl ⟨rfl,de⟩)
   have grade:5<=a->3*a>=2*t+3->a+y+ρ-2*τ<= -5->1<=m:=by
    intro hi he ht'
    rcases hard.tip (by first|grind -ring(liaSteps:=4000)|omega) hi he ht' with le|⟨_,b⟩
    ·clear*-le hi;first|grind -ring(liaSteps:=4000)|omega
    exact b
   have odd:=hard.odd (by first|grind -ring(liaSteps:=4000)|omega)
   simp only [kls] at odd
   have more:=hard.more (by first|grind -ring(liaSteps:=4000)|omega)
   simp only [klA,kls] at more
   have small:2*a<=τ:=by clear*-de ha hH big tt hy stop;first|grind -ring(liaSteps:=4000)|omega
   have residue:(τ-a-1)%10=0:=by clear*-de az hy dv;first|grind -ring(liaSteps:=4000)|omega
   have a8:4*a<=τ+4:=by clear*-ha hH mh big de hy tt stopB;first|grind -ring(liaSteps:=4000)|omega
   have a7:(τ-a-1)%10=0:=by clear*-az hy de dv;first|grind -ring(liaSteps:=4000)|omega
   clear*- ha hn mn tt mh de dv big hy hH ai stopB tip more pay a8 a7 odd az sz ak grade
   by_contra! no
   have u5Z:a<=33:=by
    clear*- ha hn mn mh de big hy hH no tip tt pay a8 dv
    by_contra! high
    have h128:128<=τ:=by clear*-high dv a8;first|grind -ring(liaSteps:=4000)|omega
    have px:=pay (by first|grind -ring(liaSteps:=4000)|omega)
    have tx:=tip (by first|grind -ring(liaSteps:=4000)|omega)
    clear*-high px tx tt hy de no mn h128;first|grind -ring(liaSteps:=4000)|omega
   have d8:(8:ℤ) ∣ 3*a+3-t:=by
    obtain ⟨u,hu⟩:=Int.dvd_of_emod_eq_zero ai
    refine ⟨5*u+τ-2*t,?_⟩
    clear*-hu de hy;first|grind -ring(liaSteps:=4000)|omega
   obtain ⟨r,dr⟩:=d8
   have a9:a%2=1:=by clear*-dv a7;first|grind -ring(liaSteps:=4000)|omega
   have large:2<=a:=by clear*-no ha a9 hn mn tt de big hy hH dr;first|grind -ring(liaSteps:=4000)|omega
   have px:=pay large
   have tx:=tip large
   have listR:r=1\/r=2\/r=3\/r=4:=by
    clear*- ha a9 px tx no mn tt de big hy hH dr u5Z
    rw[de,a9] at no
    have upper:r<=6:=by clear*-tx dr u5Z;first|grind -ring(liaSteps:=4000)|omega
    by_cases r6:r=6
    ·have lt:29<=a:=by clear*-tx dr r6;first|grind -ring(liaSteps:=4000)|omega
     first|grind -ring(liaSteps:=4000)|omega
    by_cases r5:r=5
    ·have lt:25<=a:=by clear*-tx dr r5 a9;first|grind -ring(liaSteps:=4000)|omega
     first|grind -ring(liaSteps:=4000)|omega
    first|grind -ring(liaSteps:=4000)|omega
   have pair:(a=3/\t=4)\/(a=9/\t=14)\/(a=13/\t=18)\/(a=5/\t=10)\/(a=19/\t=28):=by
    clear*- ha a9 px tx no mn tt de big hy hH dr u5Z listR
    rcases listR with rfl|rfl|rfl|rfl <;> first|grind -ring(liaSteps:=4000)|omega
   rcases pair with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩
   · clear*-more de dv big hy;first|grind -ring(liaSteps:=4000)|omega
   · have bound:τ<=319:=by clear*-no mn px tt de hy;first|grind -ring(liaSteps:=4000)|omega
     have choice:τ=64\/τ=128\/τ=192\/τ=256:=by clear*-bound dv big;first|grind -ring(liaSteps:=4000)|omega
     clear*- choice a7
     rcases choice with rfl|rfl|rfl|rfl <;> first|grind -ring(liaSteps:=4000)|omega
   · have pm:=grade (by decide) (by decide) (by clear*-de big hy;first|grind -ring(liaSteps:=4000)|omega)
     clear*-no pm px tt de big hy;first|grind -ring(liaSteps:=4000)|omega
   · have bound:τ<=127:=by clear*-no mn px tt de hy;first|grind -ring(liaSteps:=4000)|omega
     have choice:τ=64:=by clear*-bound dv big;first|grind -ring(liaSteps:=4000)|omega
     clear*- choice a7
     rcases choice with rfl <;> first|grind -ring(liaSteps:=4000)|omega
   · have bound:τ<=191:=by clear*-no mn px tt de hy;first|grind -ring(liaSteps:=4000)|omega
     have choice:τ=64\/τ=128:=by clear*-bound dv big;first|grind -ring(liaSteps:=4000)|omega
     clear*- choice a7
     rcases choice with rfl|rfl <;> first|grind -ring(liaSteps:=4000)|omega
 have aj:-4<=8*a+20*ρ-8*τ:=by clear*-d de;first|grind -ring(liaSteps:=4000)|omega
 by_cases good:4<=8*a+20*ρ-8*τ
 · have h:=kGA big (by first|grind -ring(liaSteps:=4000)|omega) (by first|grind -ring(liaSteps:=4000)|omega) good pol' (by first|grind -ring(liaSteps:=4000)|omega) cc
   clear*-h hn mn;first|grind -ring(liaSteps:=4000)|omega
 clear*-big mh aj cc hy pol ha hn mn good;first|grind -ring(liaSteps:=4000)|omega
end ProximityPrize.SubmissionBinaryLower.ufn.J60
end UnitBetaHigh65
end ProofsBetaUniformFirst69
