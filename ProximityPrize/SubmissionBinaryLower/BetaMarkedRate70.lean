import ProximityPrize.SubmissionBinaryLower.BetaLocal0Step63
set_option Elab.async false
set_option linter.all false
section ProofsBetaMarkedRate70
namespace ProximityPrize.SubmissionBinaryLower.ufn.J60
def uik9 (p:Mix) (r:Rate) (h:ℤ) (l:ℕ):Prop:=
 ∀ {k:ℕ} {a H ρ τ y t φ i m:ℤ},Site k l a H ρ τ y t φ i m → h∣τ → EarlyInfo68 l a ρ τ y t φ →
 r.den*(a%2)+r.pen k a≤
 p.eval (8*a+20*ρ-8*τ) H a y τ (ucQ h τ) φ+r.node k+(r.i*i+r.m*m)
def unn:Rate:=⟨8990289,4494195,4447079,441041,121443,0,359824⟩
def un9:Rate:=⟨8990289,4494195,4447079,441041,242886,0,359824⟩
def upR:Rate:=⟨8990289,4494195,4447079,441041,0,0,359824⟩
def paid74 (W n0 n1 v den E i m:ℤ):Prop:=
 ∀ z:ℤ, i≤2*z → (i≤z ∨ 45000≤z) →
 Rate.paid un9 4316500 W n0 n1 v den E z m
theorem paid74.single {W n0 n1 v den E i m:ℤ}
 (p:Rate.paid unn 4316500 W n0 n1 v den E i m):paid74 W n0 n1 v den E i m:=by
 intro z h _
 simp only[Rate.paid,unn,un9] at p ⊢
 omega
theorem paid74.pair {W n0 n1 v den E i m:ℤ}
 (p:Rate.paid un9 4316500 W n0 n1 v den E i m)
 (q:Rate.paid upR 4274806 W n0 n1 v den E i m):paid74 W n0 n1 v den E i m:=by
 intro z _ hz
 simp only[Rate.paid,upR,un9] at p q ⊢
 rcases hz with h|h <;> omega
end ProximityPrize.SubmissionBinaryLower.ufn.J60
end ProofsBetaMarkedRate70

section ProofsBeta9bCosts69
namespace ProximityPrize.SubmissionBinaryLower.ufn.J60
open ubQ.Jet60
set_option maxRecDepth 6500
set_option maxHeartbeats 3800000
theorem u2z {l k:ℕ} {a H ρ τ y t φ i m:ℤ}
 (s:Site k l a H ρ τ y t φ i m) (j:1≤l∧l≤2)
 (dy:8*a+20*ρ-8*τ≥0) (h:0≤H) (lo:0≤y) (hi:y≤1)
 (pl:-1≤φ) (big:8≤τ) :
 2*τ-a-y-ρ-t-4≤4*φ:=by
 have ha:=s.ha
 have tt:=s.intt
 have nt:0≤t:=by omega
 have law:=s.law64 (by omega) big
 have bp:0≤ufA a ρ τ y t:=by
  unfold ufA
  clear * - ha dy tt big h lo hi
  omega
 by_cases neg:a+y+ρ-2*τ<0
 ·rcases (show l=1∨l=2 by omega) with ll|ll
  ·have fee:=law.one ll neg
   clear * - fee nt bp pl
   omega
  ·have fee:=law.two ll
   unfold fee64 root1 at fee
   clear * - fee nt bp pl
   omega
 clear * - pl neg nt
 omega

theorem uAW1 {k l:ℕ} {a H ρ τ y t φ i m:ℤ}
 (s:Site k l a H ρ τ y t φ i m) (lev:l=1)
 (lo:-12≤8*a+20*ρ-8*τ) (mh:-1≤H) (yl:0≤y) (yh:y≤1) (pl:-1≤φ)
 (high:8≤τ) : 2*τ-a-y-ρ-t-1≤φ:=by
 have ha:=s.ha
 have tt:=s.intt
 have bp:0≤ufA a ρ τ y t:=by
  unfold ufA
  clear * - ha lo high tt mh yl yh
  omega
 by_cases hn:a+y+ρ-2*τ<0
 ·have fee:=(s.law64 (by omega) high).one lev hn
  clear * - fee bp tt mh ha yl
  omega
 clear * - pl tt mh ha yl hn
 omega

end ProximityPrize.SubmissionBinaryLower.ufn.J60
end ProofsBeta9bCosts69

section ProofsBetaUniformCore69
section UnitBetaHigh65
namespace ProximityPrize.SubmissionBinaryLower.ufn.J60
open ubQ.Jet60
set_option maxRecDepth 7000
set_option maxHeartbeats 6000000

def Pole72 (a H ρ τ:ℤ):Prop:=
 Pole65 a ρ τ ∧ (12*(-ρ)≤4*a+9 ∨ 20*(-ρ)+3*H≤7*a+16*τ+10)
def u9R (p:Mix) (r:Rate) (h:ℤ) (l:ℕ):Prop:=
 ∀ {k:ℕ} {a H ρ τ y t φ i m:ℤ},Site k l a H ρ τ y t φ i m → h∣τ →
 Pole72 a H ρ τ →
 r.den*(a%2)+r.pen k a≤
 p.eval (8*a+20*ρ-8*τ) H a y τ (ucQ h τ) φ+r.node k+(r.i*i+r.m*m)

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

def uka:Rate:=⟨7322290,3640208,3965147,771437,155522,39378,942187⟩
theorem uARj {a H τ y D:ℤ}
 (big:64≤τ) (y1:0≤y∧y≤1) (lo:4≤D) (pol:a≤D∨4*a≤D+4*H+16) (mh:-1≤H)
 (cc:a≤D ∨ 4*a≤D+12*y ∨ 4*a≤2*H+D+14*y+4 ∨
   (14*a≤10*H+3*D+40*y+20-16*τ ∧ 4*a≤3*D+24*τ+45) ∨ (492≤D∧2*a≤5*D+100)):
 771437*(a%2)+39378≤512518*D+150246*H-250390*a+424479*y:=by
 omega
theorem uDzN {l:ℕ} {a H ρ τ y t φ i m:ℤ}
 (s:Site 0 l a H ρ τ y t φ i m) (dv:64∣τ) (jl:l=4) (pole:Pole72 a H ρ τ):
 771437*(a%2)≤512518*(8*a+20*ρ-8*τ)+150246*H-250390*a+424479*y+7322290+155522*i+942187*m:=by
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
 · have h:=uARj big (by omega) good pol' (by omega) cc
   clear * - h hn mn;omega
 clear * - big mh d cc hy pol' ha hn mn good
 omega
end ProximityPrize.SubmissionBinaryLower.ufn.J60
end UnitBetaHigh65
end ProofsBetaUniformCore69
