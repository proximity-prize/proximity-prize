import ProximityPrize.SubmissionBinaryLower.BetaLocal9aStep63
set_option linter.all false
set_option Elab.async false

section UnitBetaHigh65
namespace ProximityPrize.SubmissionBinaryLower.BetaDirect6430.J60
open B6407NativePlace.Jet60
set_option maxRecDepth 7000
set_option maxHeartbeats 6000000

def Pole72 (a H ρ τ:ℤ):Prop:=
 Pole65 a ρ τ ∧ (12*(-ρ)≤4*a+9 ∨ 20*(-ρ)+3*H≤7*a+16*τ+10)
def CheckCut72 (p:Mix) (r:Rate) (h:ℤ) (l:ℕ):Prop:=
 ∀ {k:ℕ} {a H ρ τ y t φ i m:ℤ},Site k l a H ρ τ y t φ i m → h∣τ →
 Pole72 a H ρ τ →
 r.den*(a%2)+r.pen k a≤
 p.eval (8*a+20*ρ-8*τ) H a y τ (excess65 h τ) φ+r.node k+(r.i*i+r.m*m)

/- Keep the middle order in the second alternative of the pole lemma.
   On the fourth branch the jet cap then converts that order into a
   uniform bound on the leading order. -/
theorem clip72 {k l:ℕ} {a H ρ τ y t φ i m D:ℤ}
 (s:Site k l a H ρ τ y t φ i m) (jl:3≤l∧l≤4) (big:32≤τ)
 (de:D=8*a+20*ρ-8*τ) (y0:0≤y) (y1:y≤1)
 (pol:a≤D∨4*a≤D+4*H+16)
 (pole:Pole72 a H ρ τ) (lo:-12≤D) :
 (a≤D ∨ 4*a≤D+12*y ∨ 4*a≤2*H+D+14*y+4 ∨
   (14*a≤10*H+3*D+40*y+20-16*τ ∧ 4*a≤3*D+24*τ+45) ∨ (492≤D∧2*a≤5*D+100)):=by
 have hh:=clip68 s jl big de y0 y1 pol pole.1
 have strong:=pole.2
 clear * - hh strong lo y1 de big
 rcases hh with h|h|h|h|h
 · exact Or.inl h
 · exact Or.inr (Or.inl h)
 · exact Or.inr (Or.inr (Or.inl h))
 · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨h.1,by omega⟩)))
 · exact Or.inr (Or.inr (Or.inr (Or.inr h)))

def steep69:Rate:=⟨7322287,3640205,3965149,771437,155528,39380,942184⟩
theorem ample65 {a H τ y D:ℤ}
 (big:64≤τ) (y1:y≤1) (lo:4≤D) (pol:a≤D∨4*a≤D+4*H+16) (mh:-1≤H)
 (cc:a≤D ∨ 4*a≤D+12*y ∨ 4*a≤2*H+D+14*y+4 ∨
   (14*a≤10*H+3*D+40*y+20-16*τ ∧ 4*a≤3*D+24*τ+45) ∨ (492≤D∧2*a≤5*D+100)):
 771437*(a%2)+39380≤511000*D+150000*H-238000*a+3000*τ:=by
 omega
theorem uniform65_0 {l:ℕ} {a H ρ τ y t φ i m:ℤ}
 (s:Site 0 l a H ρ τ y t φ i m) (dv:64∣τ) (jl:l=4) (pole:Pole72 a H ρ τ):
 771437*(a%2)≤511000*(8*a+20*ρ-8*τ)+150000*H-238000*a+3000*τ+7322287+155528*i+942184*m:=by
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
 have cc:=clip72 s (by omega) (by omega) rfl (by omega) (by omega) pol' pole (by omega)
 by_cases good:4≤8*a+20*ρ-8*τ
 · have h:=ample65 big (by omega) good pol' (by omega) cc
   clear * - h hn mn;omega
 clear * - big mh d cc hy pol' ha hn mn good
 omega
end ProximityPrize.SubmissionBinaryLower.BetaDirect6430.J60
end UnitBetaHigh65
