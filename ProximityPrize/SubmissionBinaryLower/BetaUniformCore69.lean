import ProximityPrize.SubmissionBinaryLower.BetaLocal9aStep63
set_option linter.all false
set_option Elab.async false

section UnitBetaHigh65
namespace ProximityPrize.SubmissionBinaryLower.BetaDirect6430.J60
open B6407NativePlace.Jet60
set_option maxRecDepth 7000
set_option maxHeartbeats 6000000

/- The extended pole estimate keeps a controlled even when the third
   entry of the jet budget is minimal and the numerator vanishes. -/
theorem clip65 {k l:ℕ} {a H ρ τ y t φ i m D:ℤ}
 (s:Site k l a H ρ τ y t φ i m) (jl:l=4) (big:64≤τ)
 (de:D=8*a+20*ρ-8*τ) (y0:0≤y) (y1:y≤1)
 (pol:a≤D∨4*a≤D+4*H+16)
 (pole:Pole65 a H ρ τ) :
 (a≤D ∨ 4*a≤D+12*y ∨ 4*a≤2*H+D+14*y+4 ∨
   (14*a≤10*H+3*D+40*y+20-16*τ ∧ a≤D+6*τ+20) ∨ (1004≤D∧2*a≤5*D+100)):=by
 by_cases sm:a≤D
 ·exact Or.inl sm
 by_cases h:4*a≤D+12*y
 ·exact Or.inr (Or.inl h)
 have hu:=s.ha
 have tt:=s.intt
 have c:=(s.law64 (by omega) (by omega)).cap (by omega)
   (by clear * - hu sm h big de y1;omega)
   (by clear * - pol sm hu h big de y1;omega) (by omega)
 unfold levelBudget64 at c
 have hpole:=sitePole72 s de pol pole
 clear * - hpole c de tt y0 y1 big hu pol
 omega

def steep69:Rate:=⟨7322287,3640205,3965149,771437,155528,39380,942184⟩
theorem ample65 {a H τ y D:ℤ}
 (big:64≤τ) (y1:y≤1) (lo:4≤D) (pol:a≤D∨4*a≤D+4*H+16) (mh:-1≤H)
 (cc:a≤D ∨ 4*a≤D+12*y ∨ 4*a≤2*H+D+14*y+4 ∨
   (14*a≤10*H+3*D+40*y+20-16*τ ∧ a≤D+6*τ+20) ∨ (1004≤D∧2*a≤5*D+100)):
 771437*(a%2)+39380≤510640*D+168370*H-253490*a+750*τ:=by
 omega
theorem uniform65_0 {l:ℕ} {a H ρ τ y t φ i m:ℤ}
 (s:Site 0 l a H ρ τ y t φ i m) (dv:64∣τ) (jl:l=4) (pole:Pole65 a H ρ τ):
 771437*(a%2)≤510640*(8*a+20*ρ-8*τ)+168370*H-253490*a+750*τ+7322287+155528*i+942184*m:=by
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
 have big:64≤τ:=by clear * - dv ht zero;omega
 rw[ite_eq_left (by omega:0<τ)] at hy
 rcases pol with ⟨z,_⟩|⟨_,pol⟩
 · omega
 have pol':a≤8*a+20*ρ-8*τ∨4*a≤8*a+20*ρ-8*τ+4*H+16:=by clear * - pol hy;omega
 have cc:=clip65 s jl big rfl (by omega) (by omega) pol' pole
 by_cases good:4≤8*a+20*ρ-8*τ
 · have h:=ample65 big (by omega) good pol' (by omega) cc
   clear * - h hn mn;omega
 clear * - big mh d cc hy pol' ha hn mn good
 omega
end ProximityPrize.SubmissionBinaryLower.BetaDirect6430.J60
end UnitBetaHigh65
