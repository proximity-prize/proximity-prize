import ProximityPrize.SubmissionBinaryLower.BetaMarkedRate70
set_option linter.all false
set_option Elab.async false
section ProofsBetaUniformSecond69
section UnitBetaHigh65
namespace ProximityPrize.SubmissionBinaryLower.BetaDirect6430.J60
open B6407NativePlace.Jet60
set_option maxRecDepth 7000
set_option maxHeartbeats 6000000
theorem uniform65_2 {l:ℕ} {a H ρ τ y t φ i m:ℤ}
 (s:Site 2 l a H ρ τ y t φ i m) (dv:64∣τ) (jl:l=4) (pole:Pole72 a H ρ τ):
 771437*(a%2)+(if 1≤a then 39380 else 0)≤512100*(8*a+20*ρ-8*τ)+145600*H-242400*a+7200*τ+155528*i+942184*m:=by
 have ha:=s.ha;have ht:=s.ht;have tt:=s.intt;have hn:=s.nn;have mn:=s.mn
 have mh:=s.mid (by decide)
 have f:=s.fl (by omega)
 have az:=f.az (by omega)
 have sz:=f.sz (by omega)
 have rz:=f.rz (by omega)
 have hrz:(a+y+ρ-2*τ+t)%4=0:=by clear * - az sz rz;grind -ring
 have uz:=f.uz (by omega)
 have hru:(a+y+ρ-2*τ+3*t)%8=0:=by clear * - az sz rz uz;grind -ring
 obtain ⟨d,pol,pos,mi,tr,n4⟩:=s.d rfl
 have hy:=s.node (by decide)
 by_cases zero:τ=0
 · subst τ
   simp at hy pol ⊢;subst y
   have z0:8*a+20*ρ-8*0=0→a=0:=fun e=>(pos e).2 rfl
   clear * - ha tt hn mn mh d pol hrz az sz hru z0
   grind -ring
 have big:64≤τ:=by clear * - dv ht zero;grind -ring
 rw[ite_eq_left (by omega:0<τ)] at hy
 rcases pol with ⟨z,_⟩|⟨_,pol⟩
 · grind -ring
 have pol':a≤8*a+20*ρ-8*τ∨4*a≤8*a+20*ρ-8*τ+4*H+16:=by clear * - pol hy;grind -ring
 have cc:=clip72 s (by omega) (by omega) rfl (by omega) (by omega) pol' pole (by omega)
 by_cases de:8*a+20*ρ-8*τ=0
 · have hH:=(pos de).1 (by omega)
   have pay:1≤a→1≤ i:=fun aa=>s.two rfl aa (by omega) (by omega)
   have hard68:=s.hard (by omega) (by omega) (Or.inr ⟨rfl,de⟩)
   have tiny68:2*a≤τ:=by
    by_contra! large
    have biga:2≤a:=by clear * - big large;grind -ring
    have high:3≤t:=by clear * - hH tt hy biga;grind -ring
    have q:3≤t+root1 (a+y+ρ-2*τ) t:=by
     unfold root1
     clear * - large big de hy hH tt
     grind -ring
    rcases hard68.plus (by omega) biga high q with lo|⟨k,_⟩ <;> omega
   have hill:2*a≤H+9:=by
    clear * - cc hH de hy tiny68 big
    rcases cc with c|c|c|c|c <;> grind -ring
   have odd68:a%2=1:=by clear * - az de hy dv;grind -ring
   have pos68:=pay (by clear * - odd68 ha;omega)
   have more68:=hard68.more (by omega)
   unfold root2 root1 at more68
   have tip68:=hard68.tip (by omega)
   have avoid68:5≤a → 3*a≥2*t+3 → a+y+ρ-2*τ≤ -5 → False:=by
    intro hh1 hh2 hh3
    rcases tip68 hh1 hh2 hh3 with q|⟨q,_⟩ <;> clear * - q hh1 <;> grind -ring
   have pattern64:(τ-a-5)%10=0:=by clear * - az de hy dv;grind -ring
   clear * - ha hn mn tt de dv big hy hH hru az sz hill odd68 pos68 pattern64 more68 avoid68
   by_contra! no
   have small67:a≤29:=by
    clear * - no mn big hill pos68 odd68 de
    grind -ring
   have d8 : (8:ℤ) ∣ 3*a+5-t:=by
    obtain ⟨u,hu⟩:=Int.dvd_of_emod_eq_zero hru
    refine ⟨5*u+τ-2*t,?_⟩
    clear * - hu de hy
    grind -ring
   obtain ⟨r,dr⟩:=d8
   rw [ite_eq_left (show 1≤a by clear * - ha odd68;omega)] at no
   have listR:r=1∨r=2∨r=3∨r=4∨r=5∨r=6:=by
    clear * - ha odd68 pos68 hill no mn tt de big hy hH dr small67
    grind -ring
   have pair:(a=7∧t=10)∨(a=11∧t=14)∨(a=17∧t=24)∨(a=21∧t=28):=by
    clear * - ha odd68 pos68 hill no mn tt de big hy hH dr small67 listR
    rcases listR with rfl|rfl|rfl|rfl|rfl|rfl <;> grind -ring
   rcases pair with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩
   · clear * - more68 de dv big hy
     grind -ring
   · exact avoid68 (by decide) (by decide) (by clear * - de big hy;omega)
   · exact avoid68 (by decide) (by decide) (by clear * - de big hy;omega)
   · exact avoid68 (by decide) (by decide) (by clear * - de big hy;omega)
 have good:4≤8*a+20*ρ-8*τ:=by clear * - de d;grind -ring
 have h:=ample65 big (by omega) good pol' (by omega) cc
 clear * - h hn mn;grind -ring
end ProximityPrize.SubmissionBinaryLower.BetaDirect6430.J60
end UnitBetaHigh65
end ProofsBetaUniformSecond69
section ProofsBetaUniformFirst69
section UnitBetaHigh65
namespace ProximityPrize.SubmissionBinaryLower.BetaDirect6430.J60
open B6407NativePlace.Jet60
set_option maxRecDepth 7000
set_option maxHeartbeats 6000000
theorem uniform65_1 {l:ℕ} {a H ρ τ y t φ i m:ℤ}
 (s:Site 1 l a H ρ τ y t φ i m) (dv:64∣τ) (jl:l=4) (pole:Pole72 a H ρ τ):
 771437*(a%2)≤512100*(8*a+20*ρ-8*τ)+145600*H-242400*a+7200*τ+3640205+155528*i+942184*m:=by
 have ha:=s.ha;have ht:=s.ht;have tt:=s.intt;have hn:=s.nn;have mn:=s.mn
 have mh:=s.low (by decide)
 have f:=s.fl (by omega)
 have az:=f.az (by omega)
 have sz:=f.sz (by omega)
 have rz:=f.rz (by omega)
 have hrz:(a+y+ρ-2*τ+t)%4=0:=by clear * - az sz rz;grind -ring
 have uz:=f.uz (by omega)
 have hru:(a+y+ρ-2*τ+3*t)%8=0:=by clear * - az sz rz uz;grind -ring
 obtain ⟨d,pol,pos,first,tr⟩:=s.o rfl
 have hy:=s.node (by decide)
 by_cases zero:τ=0
 · subst τ
   simp at hy pol ⊢;subst y
   have ex:8*a+20*ρ-8*0≠ -8:=by intro hh;have:=(pos hh).1;grind -ring
   have first0:8*a+20*ρ-8*0= -4→a=7→5≤H:=fun eq=> (first eq).1 rfl
   have dk:8*a+20*ρ-8*0= -4∨0≤8*a+20*ρ-8*0:=by clear * - ex d;grind -ring
   clear * - ha hn mn mh pol dk first0 tt hru sz az
   rcases dk with dk|dk
   · have alt:a≤2∨a=7:=by clear * - ha pol dk;grind -ring
     rcases alt with alt|rfl <;> grind -ring
   ·grind -ring
 have big:64≤τ:=by clear * - dv ht zero;grind -ring
 rw[ite_eq_left (by omega:0<τ)] at hy
 rcases pol with ⟨z,_⟩|⟨_,pol⟩
 · grind -ring
 have pol':a≤8*a+20*ρ-8*τ∨4*a≤8*a+20*ρ-8*τ+4*H+16:=by clear * - pol hy;grind -ring
 have cc:=clip72 s (by omega) (by omega) rfl (by omega) (by omega) pol' pole (by omega)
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
    grind -ring
   have stopB:2≤a→3≤t→t+((a+y+ρ-2*τ+t)/2+t)/2≤2:=by
    intro aa th
    by_contra! n
    apply steps.stop (by omega) (by clear * - de aa big hy;omega) (by clear * - de aa big hy mh pol;omega)
      (by clear * - de aa hy;omega) (by clear * - de hy;omega) _ th n
    unfold levelBudget64
    clear * - de aa th big hy
    grind -ring
   have cp:2≤a→4*(levelBudget64 a ρ τ y t-1-t)≤4:=by
    intro aa
    have b:=steps.cap (by omega) (by clear * - de aa big hy;omega) (by clear * - de aa big hy mh pol;omega) (by clear * - de aa hy;omega)
    rw[de,hy] at b
    rw[hy];clear * - b;grind -ring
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
    ·clear * - le hi;grind -ring
    exact b
   have odd:=hard.odd (by omega)
   simp only [root1] at odd
   have more:=hard.more (by omega)
   simp only [root2,root1] at more
   have small:2*a≤τ:=by clear * - de ha hH big tt hy stop;grind -ring
   have residue:(τ-a-1)%10=0:=by clear * - de az hy dv;grind -ring
   have compact64:4*a≤τ+4:=by clear * - ha hH mh big de hy tt stopB;grind -ring
   have pattern64:(τ-a-1)%10=0:=by clear * - az hy de dv;grind -ring
   clear * - ha hn mn tt mh de dv big hy hH hru stopB tip more pay compact64 pattern64 odd az sz hrz grade
   by_contra! no
   have small67:a≤26:=by
    clear * - ha hn mn mh de big hy hH no tip tt pay compact64 dv
    by_contra! high
    have h128:128≤τ:=by clear * - high dv compact64;grind -ring
    have px:=pay (by omega)
    have tx:=tip (by omega)
    clear * - high px tx tt hy de no mn h128
    grind -ring
   have d8 : (8:ℤ) ∣ 3*a+3-t:=by
    obtain ⟨u,hu⟩:=Int.dvd_of_emod_eq_zero hru
    refine ⟨5*u+τ-2*t,?_⟩
    clear * - hu de hy
    grind -ring
   obtain ⟨r,dr⟩:=d8
   have odd69:a%2=1:=by clear * - dv pattern64;grind -ring
   have large:2≤a:=by clear * - no ha odd69 hn mn tt de big hy hH dr;grind -ring
   have px:=pay large
   have tx:=tip large
   have listR:r=1∨r=2∨r=3∨r=4:=by
    clear * - ha odd69 px tx no mn tt de big hy hH dr small67
    grind -ring
   have pair:(a=3∧t=4)∨(a=9∧t=14)∨(a=13∧t=18):=by
    clear * - ha odd69 px tx no mn tt de big hy hH dr small67 listR
    rcases listR with rfl|rfl|rfl|rfl <;> grind -ring
   rcases pair with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩
   · clear * - more de dv big hy
     grind -ring
   · have bound:τ≤319:=by clear * - no mn px tt de hy;grind -ring
     have choice:τ=64∨τ=128∨τ=192∨τ=256:=by clear * - bound dv big;grind -ring
     clear * - choice pattern64
     rcases choice with rfl|rfl|rfl|rfl <;> grind -ring
   · have pm:=grade (by decide) (by decide) (by clear * - de big hy;omega)
     clear * - no pm px tt de big hy
     grind -ring
 have ge12:-4≤8*a+20*ρ-8*τ:=by clear * - d de;grind -ring
 by_cases good:4≤8*a+20*ρ-8*τ
 · have h:=ample65 big (by omega) good pol' (by omega) cc
   clear * - h hn mn;grind -ring
 clear * - big mh ge12 cc hy pol ha hn mn good
 grind -ring
end ProximityPrize.SubmissionBinaryLower.BetaDirect6430.J60
end UnitBetaHigh65
end ProofsBetaUniformFirst69
