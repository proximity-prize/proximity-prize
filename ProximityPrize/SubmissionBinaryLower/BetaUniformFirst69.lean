import ProximityPrize.SubmissionBinaryLower.BetaUniformCore69
set_option linter.all false
set_option Elab.async false

section UnitBetaHigh65
namespace ProximityPrize.SubmissionBinaryLower.BetaDirect6430.J60
open B6407NativePlace.Jet60
set_option maxRecDepth 7000
set_option maxHeartbeats 6000000

theorem uniform65_1 {l:ℕ} {a H ρ τ y t φ i m:ℤ}
 (s:Site 1 l a H ρ τ y t φ i m) (dv:64∣τ) (jl:l=4) (pole:Pole65 a H ρ τ):
 771437*(a%2)≤510640*(8*a+20*ρ-8*τ)+168370*H-253490*a+750*τ+3640205+155528*i+942184*m:=by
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
   have dk:8*a+20*ρ-8*0= -4 ∨ 0≤8*a+20*ρ-8*0:=by clear * - ex d;omega
   clear * - ha hn mn mh pol dk first0 tt hru sz az
   rcases dk with dk|dk
   · have alt:a≤2 ∨ a=7:=by clear * - ha pol dk;omega
     rcases alt with alt|rfl <;> omega
   ·omega
 have big:64≤τ:=by clear * - dv ht zero;omega
 rw[ite_eq_left (by omega:0<τ)] at hy
 rcases pol with ⟨z,_⟩|⟨_,pol⟩
 · omega
 have pol':a≤8*a+20*ρ-8*τ∨4*a≤8*a+20*ρ-8*τ+4*H+16:=by clear * - pol hy;omega
 have cc:=clip65 s jl big rfl (by omega) (by omega) pol' pole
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
   have grade:5≤a→3*a≥2*t+3→a+y+ρ-2*τ≤ -5→1≤m:=by
    intro hi he ht'
    rcases hard.tip (by omega) hi he ht' with le|⟨_,b⟩
    ·clear * - le hi;omega
    exact b
   have odd:=hard.odd (by omega)
   simp only [root1] at odd
   have more:=hard.more (by omega)
   simp only [root2,root1] at more
   have small:2*a≤τ:=by clear * - de ha hH big tt hy stop;omega
   have residue:(τ-a-1)%10=0:=by clear * - de az hy dv;omega
   have compact64:4*a≤τ+4:=by clear * - ha hH mh big de hy tt stopB;omega
   have pattern64:(τ-a-1)%10=0:=by clear * - az hy de dv;omega
   clear * - ha hn mn tt mh de dv big hy hH hru stopB tip more pay compact64 pattern64 odd az sz hrz grade
   by_contra! no
   have small67:a≤26:=by
    clear * - ha hn mn mh de big hy hH no tip tt pay compact64 dv
    by_contra! high
    have h128:128≤τ:=by clear * - high dv compact64;omega
    have px:=pay (by omega)
    have tx:=tip (by omega)
    clear * - high px tx tt hy de no mn h128
    omega
   -- The budget equation and the jet residue determine t modulo eight.
   have d8 : (8:ℤ) ∣ 3*a+3-t := by
    obtain ⟨u,hu⟩:=Int.dvd_of_emod_eq_zero hru
    refine ⟨5*u+τ-2*t, ?_⟩
    clear * - hu de hy
    omega
   obtain ⟨r,dr⟩:=d8
   have odd69:a%2=1:=by clear * - dv pattern64;omega
   have large:2≤a:=by clear * - no ha odd69 hn mn tt de big hy hH dr;omega
   have px:=pay large
   have tx:=tip large
   have listR:r=1∨r=2∨r=3∨r=4:=by
    clear * - ha odd69 px tx no mn tt de big hy hH dr small67
    omega
   have pair:(a=3∧t=4)∨(a=9∧t=14)∨(a=13∧t=18):=by
    clear * - ha odd69 px tx no mn tt de big hy hH dr small67 listR
    rcases listR with rfl|rfl|rfl|rfl <;> omega
   rcases pair with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩
   · clear * - more de dv big hy
     omega
   · have bound:τ≤447:=by clear * - no mn px tt de hy;omega
     have choice:τ=64∨τ=128∨τ=192∨τ=256∨τ=320∨τ=384:=by clear * - bound dv big;omega
     clear * - choice pattern64 more de hy
     rcases choice with rfl|rfl|rfl|rfl|rfl|rfl <;> omega
   · have pm:=grade (by decide) (by decide) (by clear * - de big hy;omega)
     clear * - no pm px tt de big hy
     omega
 have ge12:-4≤8*a+20*ρ-8*τ:=by clear * - d de;omega
 by_cases good:4≤8*a+20*ρ-8*τ
 · have h:=ample65 big (by omega) good pol' (by omega) cc
   clear * - h hn mn;omega
 clear * - big mh ge12 cc hy pol ha hn mn good
 omega
end ProximityPrize.SubmissionBinaryLower.BetaDirect6430.J60
end UnitBetaHigh65
