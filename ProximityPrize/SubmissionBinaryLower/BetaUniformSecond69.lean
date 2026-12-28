import ProximityPrize.SubmissionBinaryLower.BetaMarkedRate70
set_option Elab.async false
set_option linter.all false
section ProofsBetaUniformSecond69
section UnitBetaHigh65
namespace ProximityPrize.SubmissionBinaryLower.ufn.J60
open ubQ.Jet60
set_option maxRecDepth 7000
set_option maxHeartbeats 6000000

theorem uDzP {l:ℕ} {a H ρ τ y t φ i m:ℤ}
 (s:Site 2 l a H ρ τ y t φ i m) (dv:64∣τ) (jl:l=4) (pole:Pole72 a H ρ τ):
 771437*(a%2)+(if 1≤a then 39378 else 0)≤512518*(8*a+20*ρ-8*τ)+150246*H-250390*a+424479*y+155522*i+942187*m:=by
 have ha:=s.ha;have ht:=s.ht;have tt:=s.intt;have hn:=s.nn;have mn:=s.mn
 have mh:=s.mid (by decide)
 have f:=s.fl (by clear * - jl;omega)
 have az:=f.az (by clear * - jl;omega)
 have sz:=f.sz (by clear * - jl;omega)
 have rz:=f.rz (by clear * - jl;omega)
 have hrz:(a+y+ρ-2*τ+t)%4=0:=by clear * - az sz rz;omega
 have uz:=f.uz (by clear * - jl;omega)
 have hru:(a+y+ρ-2*τ+3*t)%8=0:=by clear * - az sz rz uz;omega
 obtain ⟨d,pol,pos,mi,tr,n4⟩:=s.d rfl
 have hy:=s.node (by decide)
 by_cases zero:τ=0
 · subst τ
   simp at hy pol ⊢;subst y
   have z0:8*a+20*ρ-8*0=0→a=0:=fun e=>(pos e).2 rfl
   clear * - ha tt hn mn mh d pol hrz az sz hru z0
   first | lia | omega
 have big:64≤τ:=by clear * - dv ht zero;omega
 rw[ite_eq_left (by clear * - big;omega:0<τ)] at hy
 rcases pol with ⟨z,_⟩|⟨_,pol⟩
 · exact (zero z).elim
 have pol':a≤8*a+20*ρ-8*τ∨4*a≤8*a+20*ρ-8*τ+4*H+16:=by clear * - pol hy;omega
 have cc:=clip72 s (by clear * - jl;omega) (by clear * - big;omega) rfl (by clear * - hy;omega) (by clear * - hy;omega) pol' pole (by clear * - d;omega)
 by_cases de:8*a+20*ρ-8*τ=0
 · have hH:=(pos de).1 (by clear * - big;omega)
   have pay:1≤a→1≤ i:=fun aa=>s.two rfl aa (by clear * - hH aa;omega) (by clear * - big;omega)
   have hard68:=s.hard (by clear * - jl;omega) (by clear * - big;omega) (Or.inr ⟨rfl,de⟩)
   have tiny68:2*a≤τ:=by
    by_contra! large
    have biga:2≤a:=by clear * - big large;omega
    have high:3≤t:=by clear * - hH tt hy biga;omega
    have q:3≤t+root1 (a+y+ρ-2*τ) t:=by
     unfold root1
     clear * - large big de hy hH tt
     first | lia | omega
    rcases hard68.plus (by clear * - jl;omega) biga high q with lo|⟨k,_⟩
    · clear * - lo biga; lia
    · clear * - k; lia
   have hill:2*a≤H+9:=by
    clear * - cc hH de hy tiny68 big
    rcases cc with c|c|c|c|c <;> first | lia | omega
   have odd68:a%2=1:=by clear * - az de hy dv;omega
   have pos68:=pay (by clear * - odd68 ha;omega)
   have more68:=hard68.more (by clear * - jl;omega)
   unfold root2 root1 at more68
   have tip68:=hard68.tip (by clear * - jl;omega)
   have avoid68:5≤a → 3*a≥2*t+3 → a+y+ρ-2*τ≤ -5 → False:=by
    intro hh1 hh2 hh3
    rcases tip68 hh1 hh2 hh3 with q|⟨q,_⟩ <;> clear * - q hh1 <;> first | lia | omega
   have pattern64:(τ-a-5)%10=0:=by clear * - az de hy dv;omega
   clear * - ha hn mn tt de dv big hy hH hru az sz hill odd68 pos68 pattern64 more68 avoid68
   by_contra! no
   have u5Z:a≤37:=by
    clear * - no mn big hill pos68 odd68 de hy
    first | lia | omega
   -- The budget equation and the jet residue determine t modulo eight.
   have d8 : (8:ℤ) ∣ 3*a+5-t := by
    obtain ⟨u,hu⟩:=Int.dvd_of_emod_eq_zero hru
    refine ⟨5*u+τ-2*t, ?_⟩
    clear * - hu de hy
    omega
   obtain ⟨r,dr⟩:=d8
   rw [ite_eq_left (show 1≤a by clear * - ha odd68;omega)] at no
   have listR:r=1∨r=2∨r=3∨r=4∨r=5∨r=6:=by
    clear * - ha odd68 pos68 hill no mn tt de big hy hH dr u5Z
    first | lia | omega
   have pair:(a=7∧t=10)∨(a=11∧t=14)∨(a=17∧t=24)∨(a=21∧t=28)∨(a=3∧t=6):=by
    clear * - ha odd68 pos68 hill no mn tt de big hy hH dr u5Z listR
    rcases listR with rfl|rfl|rfl|rfl|rfl|rfl <;> first | lia | omega
   rcases pair with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩
   · clear * - more68 de dv big hy
     first | lia | omega
   · exact avoid68 (by decide) (by decide) (by clear * - de big hy;omega)
   · exact avoid68 (by decide) (by decide) (by clear * - de big hy;omega)
   · exact avoid68 (by decide) (by decide) (by clear * - de big hy;omega)
   · have bound:τ≤127:=by clear * - no mn pos68 tt de hy;omega
     have choice:τ=64:=by clear * - bound dv big;omega
     clear * - choice pattern64
     rcases choice with rfl <;> first | lia | omega
 have good:4≤8*a+20*ρ-8*τ:=by clear * - de d;omega
 have h:=uARj big (by clear * - hy;omega) good pol' (by clear * - mh;omega) cc
 clear * - h hn mn;omega
end ProximityPrize.SubmissionBinaryLower.ufn.J60
end UnitBetaHigh65
end ProofsBetaUniformSecond69

section ProofsBetaUniformFirst69
section UnitBetaHigh65
namespace ProximityPrize.SubmissionBinaryLower.ufn.J60
open ubQ.Jet60
set_option maxRecDepth 7000
set_option maxHeartbeats 6000000

theorem uDzO {l:ℕ} {h a H ρ τ y t φ i m:ℤ}
 (s:Site 1 l a H ρ τ y t φ i m) (level:64∣h) (hpos:0<h) (h5:¬(5:ℤ)∣h) (dvh:h∣τ) (jl:l=4) (pole:Pole72 a H ρ τ):
 771437*(a%2)≤512518*(8*a+20*ρ-8*τ)+150246*H-250390*a+424479*y+10000*ucQ h τ+3640208+155522*i+942187*m:=by
 have dv:64∣τ:=level.trans dvh
 have hq0:0≤ucQ h τ:=by have ht:=s.ht;unfold ucQ;split_ifs <;> omega
 have ha:=s.ha;have ht:=s.ht;have tt:=s.intt;have hn:=s.nn;have mn:=s.mn
 have mh:=s.low (by decide)
 have f:=s.fl (by clear * - jl;omega)
 have az:=f.az (by clear * - jl;omega)
 have sz:=f.sz (by clear * - jl;omega)
 have rz:=f.rz (by clear * - jl;omega)
 have hrz:(a+y+ρ-2*τ+t)%4=0:=by clear * - az sz rz;omega
 have uz:=f.uz (by clear * - jl;omega)
 have hru:(a+y+ρ-2*τ+3*t)%8=0:=by clear * - az sz rz uz;omega
 obtain ⟨d,pol,pos,first,tr⟩:=s.o rfl
 have hy:=s.node (by decide)
 by_cases zero:τ=0
 · subst τ
   simp at hy pol ⊢;subst y
   have ex:8*a+20*ρ-8*0≠ -8:=by intro hh;have:=(pos hh).1;omega
   have first0:8*a+20*ρ-8*0= -4→a=7→5≤H:=fun eq=> (first eq).1 rfl
   have dk:8*a+20*ρ-8*0= -4 ∨ 0≤8*a+20*ρ-8*0:=by clear * - ex d;omega
   clear * - ha hn mn mh pol dk first0 tt hru sz az hq0
   rcases dk with dk|dk
   · have alt:a≤2 ∨ a=7:=by clear * - ha pol dk;omega
     rcases alt with alt|rfl <;> first | lia | omega
   · first | lia | omega
 have big:64≤τ:=by clear * - dv ht zero;omega
 rw[ite_eq_left (by clear * - big;omega:0<τ)] at hy
 rcases pol with ⟨z,_⟩|⟨_,pol⟩
 · exact (zero z).elim
 have pol':a≤8*a+20*ρ-8*τ∨4*a≤8*a+20*ρ-8*τ+4*H+16:=by clear * - pol hy;omega
 have cc:=clip72 s (by clear * - jl;omega) (by clear * - big;omega) rfl (by clear * - hy;omega) (by clear * - hy;omega) pol' pole (by clear * - d;omega)
 by_cases de:8*a+20*ρ-8*τ= -8
 · have hH:=(pos de).2
   have pay:2≤a→1≤ i:=fun aa=>s.one rfl aa (by clear * - hH aa;omega) (by clear * - big;omega)
   have steps:=s.law64 (by clear * - jl;omega) (by clear * - big;omega)
   have stop:2≤a→3≤t→t+(a+y+ρ-2*τ+t)/2≤2:=by
    intro aa th
    by_contra! n
    apply steps.stop3 (by clear * - jl;omega) (by clear * - de aa big hy;omega) (by clear * - de aa big hy mh pol;omega)
      (by clear * - de aa hy;omega) (by clear * - de hy;omega) _ th n
    unfold ufA
    clear * - de aa th big hy
    omega
   have stopB:2≤a→3≤t→t+((a+y+ρ-2*τ+t)/2+t)/2≤2:=by
    intro aa th
    by_contra! n
    apply steps.stop (by clear * - jl;omega) (by clear * - de aa big hy;omega) (by clear * - de aa big hy mh pol;omega)
      (by clear * - de aa hy;omega) (by clear * - de hy;omega) _ th n
    unfold ufA
    clear * - de aa th big hy
    omega
   have cp:2≤a→4*(ufA a ρ τ y t-1-t)≤4:=by
    intro aa
    have b:=steps.cap (by clear * - jl;omega) (by clear * - de aa big hy;omega) (by clear * - de aa big hy mh pol;omega) (by clear * - de aa hy;omega)
    rw[de,hy] at b
    rw[hy];clear * - b;omega
   have tip:2≤a→3*a≤2*t+4:=by
    intro aa
    have b:=cp aa
    unfold ufA at b
    have st:=stop aa (by clear * - aa hH tt hy;omega)
    clear * - de aa b big hy st tt hH
    first | lia | omega
   have hard:=s.hard (by clear * - jl;omega) (by clear * - big;omega) (Or.inl ⟨rfl,de⟩)
   have grade:5≤a→3*a≥2*t+3→a+y+ρ-2*τ≤ -5→1≤m:=by
    intro hi he ht'
    rcases hard.tip (by clear * - jl;omega) hi he ht' with le|⟨_,b⟩
    ·clear * - le hi;omega
    exact b
   have odd:=hard.odd (by clear * - jl;omega)
   simp only [root1] at odd
   have more:=hard.more (by clear * - jl;omega)
   simp only [root2,root1] at more
   have small:2*a≤τ:=by clear * - de ha hH big tt hy stop;omega
   have residue:(τ-a-1)%10=0:=by clear * - de az hy dv;omega
   have compact64:4*a≤τ+4:=by clear * - ha hH mh big de hy tt stopB;omega
   have pattern64:(τ-a-1)%10=0:=by clear * - az hy de dv;omega
   clear * - ha hn mn tt mh de dv dvh hpos h5 level hq0 big hy hH hru stopB tip more pay compact64 pattern64 odd az sz hrz grade
   by_contra! no
   have u5Z:a≤33:=by
    clear * - ha hn mn mh de big hy hH no tip tt pay compact64 dv hq0
    by_contra! high
    have h128:128≤τ:=by clear * - high dv compact64;omega
    have px:=pay (by clear * - high;omega)
    have tx:=tip (by clear * - high;omega)
    clear * - high px tx tt hy de no mn h128 hq0
    first | lia | omega
   -- The budget equation and the jet residue determine t modulo eight.
   have d8 : (8:ℤ) ∣ 3*a+3-t := by
    obtain ⟨u,hu⟩:=Int.dvd_of_emod_eq_zero hru
    refine ⟨5*u+τ-2*t, ?_⟩
    clear * - hu de hy
    omega
   obtain ⟨r,dr⟩:=d8
   have odd69:a%2=1:=by clear * - dv pattern64;omega
   have large:2≤a:=by clear * - no ha odd69 hn mn tt de big hy hH dr hq0;omega
   have px:=pay large
   have tx:=tip large
   have listR:r=1∨r=2∨r=3∨r=4:=by
    clear * - ha odd69 px tx no mn tt de big hy hH dr u5Z hq0
    rw[de,odd69] at no
    have upper:r≤6:=by clear * - tx dr u5Z;omega
    by_cases r6:r=6
    ·have lt:29≤a:=by clear * - tx dr r6;omega
     first | lia | omega
    by_cases r5:r=5
    ·have lt:25≤a:=by clear * - tx dr r5 odd69;omega
     first | lia | omega
    omega
   have pair:(a=3∧t=4)∨(a=9∧t=14)∨(a=13∧t=18)∨(a=5∧t=10)∨(a=19∧t=28):=by
    clear * - ha odd69 px tx no mn tt de big hy hH dr u5Z hq0 listR
    rcases listR with rfl|rfl|rfl|rfl <;> first | lia | omega
   rcases pair with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩
   · clear * - more de dv big hy
     omega
   · have h5t:(5:ℤ)∣τ:=by clear * - pattern64;omega
     have hne:τ≠h:=by intro heq;exact h5 (heq ▸ h5t)
     have hqbig:64≤ucQ h τ:=by
      rcases dvh with ⟨q,hq⟩
      rcases level with ⟨q0,hq0x⟩
      have h64:64≤h:=by clear * - hpos hq0x;omega
      have hge2:2≤q:=by
       by_contra hlt
       have hle:q≤1:=by omega
       rcases (show q≤0 ∨ q=1 by omega) with hq00|rfl
       · nlinarith
       · exact hne (by linarith)
      have hge:64≤τ-h:=by nlinarith
      unfold ucQ;split_ifs
      · exact big
      · omega
      · exact le_trans hge (le_max_right _ _)
     clear * - no mn px tt de hy hqbig;omega
   · have pm:=grade (by decide) (by decide) (by clear * - de big hy;omega)
     clear * - no pm px tt de big hy hq0
     first | lia | omega
   · have bound:τ≤127:=by clear * - no mn px tt de hy hq0;omega
     have choice:τ=64:=by clear * - bound dv big;omega
     clear * - choice pattern64
     rcases choice with rfl <;> first | lia | omega
   · have bound:τ≤191:=by clear * - no mn px tt de hy hq0;omega
     have choice:τ=64∨τ=128:=by clear * - bound dv big;omega
     clear * - choice pattern64
     rcases choice with rfl|rfl <;> first | lia | omega
 have ge12:-4≤8*a+20*ρ-8*τ:=by clear * - d de;omega
 by_cases good:4≤8*a+20*ρ-8*τ
 · have h:=uARj big (by clear * - hy;omega) good pol' (by clear * - mh;omega) cc
   clear * - h hn mn hq0;omega
 clear * - big mh ge12 cc hy pol ha hn mn good hq0
 first | lia | omega
end ProximityPrize.SubmissionBinaryLower.ufn.J60
end UnitBetaHigh65
end ProofsBetaUniformFirst69
