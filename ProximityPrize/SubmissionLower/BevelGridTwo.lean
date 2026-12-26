import ProximityPrize.SubmissionLower.BevelGrid

set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option maxRecDepth 20000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Swell
open Finset DoubleCut
open scoped Classical
variable {a b c d e h i j k l m n p q r s t u v w x y z : ℕ}

def clearRow (a w z p v q t : ℕ) : ℤ := 6*(DoubleCut.volume a w z p v q t : ℤ)

def twoInterval (w z p q i j : ℕ) :=
  decide (j≤q ∨ q+2*p < i ∨ (q ≤ i ∧ j≤q+2*p+1 ∧
    (j≤q+2*z+1 ∨ (q+2*z ≤ i ∧ j+z≤q+w+1) ∨ q+w ≤ i+z)))

theorem two_formula (ha : w≤a) (hq : q≤t) (hw : t≤q+w) (hp : t≤q+2*p)
    (he : (t-q)%2=0) :
    clearRow a w z p 2 q t = integrated (w-(t-q):ℕ) (a-(t-q)/2:ℕ) (choices w z (t-q)) := by
  have h : t-q≤w := by omega
  rw [clearRow,DoubleCut.volume,ite_eq_left hq,ite_eq_left rfl,←two_closed ha,
    two_sum h he (by omega),families ha h he (by unfold choices;omega)]

theorem two_series (ha : WindowFit a w z p) (hc : twoInterval w z p q i j=true) :
    Series (clearRow a w z p 2 q) 2 i j := by
  have hw := ha.cap.tall
  have hz := ha.cap.deep
  have hp := ha.small
  intro r hr
  let n := many (j-i) 2 r
  have reach (k : ℕ) (hk : k<n) : i+r+2*k<j := by
    have := (within (by decide : 0<2) hr).mp hk
    omega
  rw [twoInterval,decide_eq_true_eq] at hc
  rcases hc with h|h|⟨h₁,h₂,hs⟩
  · refine Cubic.zero fun k hk => ?_
    have := reach k hk
    simp only [clearRow,DoubleCut.volume,ite_eq_right (by omega : ¬q ≤ i+r+2*k),Nat.cast_zero,mul_zero]
  · refine Cubic.zero fun k hk => ?_
    simp only [clearRow,DoubleCut.volume,ite_eq_left (by omega : q ≤ i+r+2*k),ite_true,vol2,
      show ¬ (i+r+2*k-q≤w ∧ (i+r+2*k-q)%2=0 ∧ i+r+2*k-q≤2*p) by omega,ite_false,Nat.cast_zero,mul_zero]
  by_cases he : (i+r-q)%2=0
  · let f := fun k => i+r+2*k-q
    have A : LinearOn n (fun k => w-f k) := by
      refine ⟨(w:ℤ)-↑(i+r-q),-2,fun k hk => ?_⟩
      have := reach k hk
      dsimp only [f]
      omega
    have B : LinearOn n (fun k => a-f k/2) := by
      refine ⟨(a:ℤ)-↑((i+r-q)/2),-1,fun k hk => ?_⟩
      have := reach k hk
      dsimp only [f]
      omega
    have C : LinearOn n (fun k => choices w z (f k)) := by
      rcases hs with h|⟨h,g⟩|h
      · refine ⟨↑((i+r-q)/2+1),1,fun k hk => ?_⟩
        have := reach k hk
        dsimp only [f,choices]
        omega
      · refine ⟨↑(z+1),0,fun k hk => ?_⟩
        have := reach k hk
        dsimp only [f,choices]
        omega
      · refine ⟨(w:ℤ)-↑(i+r-q)+1,-2,fun k hk => ?_⟩
        have := reach k hk
        dsimp only [f,choices]
        omega
    refine (A.integrate B C).congr fun k hk => ?_
    have := reach k hk
    exact two_formula hw (by omega) (by omega) (by omega) (by omega)
  refine Cubic.zero fun k hk => ?_
  simp only [clearRow,DoubleCut.volume,ite_eq_left (by omega : q ≤ i+r+2*k),ite_true,vol2,
    show ¬ (i+r+2*k-q≤w ∧ (i+r+2*k-q)%2=0 ∧ i+r+2*k-q≤2*p) by omega,ite_false,Nat.cast_zero,mul_zero]

end Aster71.Swell
end
