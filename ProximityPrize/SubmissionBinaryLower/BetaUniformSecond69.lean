import ProximityPrize.SubmissionBinaryLower.BetaUniformCore69
set_option linter.all false
set_option Elab.async false

section UnitBetaHigh65
namespace ProximityPrize.SubmissionBinaryLower.BetaDirect6430.J60
open B6407NativePlace.Jet60
set_option maxRecDepth 7000
set_option maxHeartbeats 6000000

theorem uniform65_2 {l:ℕ} {a H ρ τ y t φ i m:ℤ}
 (s:Site 2 l a H ρ τ y t φ i m) (dv:64∣τ) (jl:l=4) (pole:Pole65 a H ρ τ):
 771437*(a%2)+(if 1≤a then 39380 else 0)≤510640*(8*a+20*ρ-8*τ)+168370*H-253490*a+750*τ+155528*i+942184*m:=by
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
 have big:64≤τ:=by clear * - dv ht zero;omega
 rw[ite_eq_left (by omega:0<τ)] at hy
 rcases pol with ⟨z,_⟩|⟨_,pol⟩
 · omega
 have pol':a≤8*a+20*ρ-8*τ∨4*a≤8*a+20*ρ-8*τ+4*H+16:=by clear * - pol hy;omega
 have cc:=clip65 s jl big rfl (by omega) (by omega) pol' pole
 by_cases de:8*a+20*ρ-8*τ=0
 · have hH:=(pos de).1 (by omega)
   have pay:1≤a→1≤ i:=fun aa=>s.two rfl aa (by omega) (by omega)
   have hard68:=s.hard (by omega) (by omega) (Or.inr ⟨rfl,de⟩)
   have tiny68:2*a≤τ:=by
    by_contra! large
    have biga:2≤a:=by clear * - big large;omega
    have high:3≤t:=by clear * - hH tt hy biga;omega
    have q:3≤t+root1 (a+y+ρ-2*τ) t:=by
     unfold root1
     clear * - large big de hy hH tt
     omega
    rcases hard68.plus (by omega) biga high q with lo|⟨k,_⟩ <;> omega
   have hill:2*a≤H+9:=by
    clear * - cc hH de hy tiny68 big
    rcases cc with c|c|c|c|c <;> omega
   have odd68:a%2=1:=by clear * - az de hy dv;omega
   have pos68:=pay (by clear * - odd68 ha;omega)
   have more68:=hard68.more (by omega)
   unfold root2 root1 at more68
   have tip68:=hard68.tip (by omega)
   have avoid68:5≤a → 3*a≥2*t+3 → a+y+ρ-2*τ≤ -5 → False:=by
    intro hh1 hh2 hh3
    rcases tip68 hh1 hh2 hh3 with q|⟨q,_⟩ <;> clear * - q hh1 <;> omega
   have pattern64:(τ-a-5)%10=0:=by clear * - az de hy dv;omega
   clear * - ha hn mn tt de dv big hy hH hru az sz hill odd68 pos68 pattern64 more68 avoid68
   by_contra! no
   have small67:a≤25:=by
    clear * - no mn big hill pos68 odd68 de
    omega
   -- The budget equation and the jet residue determine t modulo eight.
   have d8 : (8:ℤ) ∣ 3*a+5-t := by
    obtain ⟨u,hu⟩:=Int.dvd_of_emod_eq_zero hru
    refine ⟨5*u+τ-2*t, ?_⟩
    clear * - hu de hy
    omega
   obtain ⟨r,dr⟩:=d8
   rw [ite_eq_left (show 1≤a by clear * - ha odd68;omega)] at no
   have listR:r=1∨r=2∨r=3∨r=4∨r=5:=by
    clear * - ha odd68 pos68 hill no mn tt de big hy hH dr small67
    omega
   have pair:(a=3∧t=6)∨(a=7∧t=10)∨(a=11∧t=14)∨(a=21∧t=28):=by
    clear * - ha odd68 pos68 hill no mn tt de big hy hH dr small67 listR
    rcases listR with rfl|rfl|rfl|rfl|rfl <;> omega
   rcases pair with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩
   · have bound:τ≤106:=by clear * - no mn pos68 tt de hy;omega
     have eq:τ=64:=by clear * - bound dv big;omega
     clear * - eq pattern64
     omega
   · clear * - more68 de dv big hy
     omega
   · exact avoid68 (by decide) (by decide) (by clear * - de big hy;omega)
   · exact avoid68 (by decide) (by decide) (by clear * - de big hy;omega)
 have good:4≤8*a+20*ρ-8*τ:=by clear * - de d;omega
 have h:=ample65 big (by omega) good pol' (by omega) cc
 clear * - h hn mn;omega
end ProximityPrize.SubmissionBinaryLower.BetaDirect6430.J60
end UnitBetaHigh65
