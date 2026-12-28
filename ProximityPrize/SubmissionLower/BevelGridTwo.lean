import ProximityPrize.SubmissionLower.BevelQuartic
set_option linter.all false
set_option Elab.async false
set_option autoImplicit false

section BevelGridTwo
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

def twoInterval (w z p q i j : ℕ) : Bool :=
  Nat.ble j q || Nat.blt (q+2*p) i || (Nat.ble q i && Nat.ble j (q+2*p+1) &&
    (Nat.ble j (q+2*z+1) || (Nat.ble (q+2*z) i && Nat.ble (j+z) (q+w+1)) || Nat.ble (q+w) (i+z)))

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
  simp only [twoInterval,Bool.or_eq_true,Bool.and_eq_true,Nat.ble_eq,Nat.blt_eq] at hc
  rcases hc with (h|h)|⟨⟨h₁,h₂⟩,hs⟩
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
      rcases hs with (h|⟨h,g⟩)|h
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
end BevelGridTwo

section BevelGridThree
set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option maxRecDepth 20000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Swell
open Finset DoubleCut
open scoped Classical
variable {a b c d e h i j k l m n p q r s t u v w x y z : ℕ}

theorem triple_vol (ha : w≤a) (z p t : ℕ) :
    2*vol3 a w z p t = (w+1-t)*DoubleCut.length z p t*(2*a+1+DoubleCut.start p t+DoubleCut.length z p t-w) := by
  rw [←three_closed ha,three_sum]
  have hs : ∀ i<length z p t,
      2*(∑ j ∈ range (w+1-t),(a+1-(j+prev3 p t i+last3 p t i))) =
        (w+1-t)*(2*a+1+DoubleCut.start p t-w+1+2*i) := by
    intro i hi
    refine DoubleCut.descending fun j hj => ?_
    have h := three_data hi
    have he : last3 p t i=DoubleCut.start p t+2*i := rfl
    omega
  have he :
      2*(∑ i ∈ range (length z p t),∑ j ∈ range (w+1-t),(a+1-(j+prev3 p t i+last3 p t i))) =
        (w+1-t)*length z p t*(2*a+1+DoubleCut.start p t+length z p t-w) := by
    rw [mul_sum,sum_congr rfl (fun i hi => hs i (mem_range.mp hi)),←mul_sum,DoubleCut.ascending,
      mul_assoc,show 2*a+1+DoubleCut.start p t-w+length z p t=2*a+1+DoubleCut.start p t+length z p t-w by omega]
  exact he

def threeInterval (w z p q i j : ℕ) : Bool :=
  Nat.ble j q || Nat.blt (q+w) i || (Nat.ble q i && Nat.ble j (q+w+1) &&
    (Nat.ble j (q+3*z+1) || (Nat.ble (q+3*z) i && Nat.ble j (q+2*p+1)) || Nat.ble (q+2*p) i))

theorem three_series (ha : WindowFit a w z p) (hc : threeInterval w z p q i j=true) :
    Series (clearRow a w z p 3 q) 6 i j := by
  have hw := ha.cap.tall
  have hz := ha.large
  have hp := ha.short
  intro r hr
  let n := many (j-i) 6 r
  have reach (k : ℕ) (hk : k<n) : i+r+6*k<j := by
    have := (within (by decide : 0<6) hr).mp hk
    omega
  simp only [threeInterval,Bool.or_eq_true,Bool.and_eq_true,Nat.ble_eq,Nat.blt_eq] at hc
  rcases hc with (h|h)|⟨⟨h₁,h₂⟩,hs⟩
  · refine Cubic.zero fun k hk => ?_
    have := reach k hk
    simp only [clearRow,DoubleCut.volume,ite_eq_right (by omega : ¬q ≤ i+r+6*k),Nat.cast_zero,mul_zero]
  · refine Cubic.zero fun k hk => ?_
    simp only [clearRow,DoubleCut.volume,ite_eq_left (by omega : q ≤ i+r+6*k),show ¬(3:ℕ)=2 by decide,
      ite_false,vol3,show w+1-(i+r+6*k-q)=0 by omega,zero_mul,Nat.zero_div,Nat.cast_zero,mul_zero]
  let f := fun k => i+r+6*k-q
  have A : LinearOn n (fun k => w+1-f k) := by
    refine ⟨(w:ℤ)+1-↑(i+r-q),-6,fun k hk => ?_⟩
    have := reach k hk
    dsimp only [f]
    omega
  have L : LinearOn n (fun k => DoubleCut.length z p (f k)) := by
    rcases hs with (h|⟨h,g⟩)|h
    · refine ⟨↑(DoubleCut.length z p (i+r-q)),1,fun k hk => ?_⟩
      have := reach k hk
      dsimp only [f,DoubleCut.length,DoubleCut.start]
      omega
    · refine ⟨↑(DoubleCut.length z p (i+r-q)),0,fun k hk => ?_⟩
      have := reach k hk
      dsimp only [f,DoubleCut.length,DoubleCut.start]
      omega
    · refine ⟨↑(DoubleCut.length z p (i+r-q)),-3,fun k hk => ?_⟩
      have := reach k hk
      dsimp only [f,DoubleCut.length,DoubleCut.start]
      omega
  have S : LinearOn n (fun k => DoubleCut.start p (f k)) := by
    by_cases h : j≤q+2*p+1
    · refine ⟨↑((i+r-q)%2),0,fun k hk => ?_⟩
      have := reach k hk
      dsimp only [f,DoubleCut.start]
      omega
    refine ⟨↑(i+r-q-2*p),6,fun k hk => ?_⟩
    dsimp only [f,DoubleCut.start]
    omega
  have F : LinearOn n (fun k => 2*a+1+DoubleCut.start p (f k)+DoubleCut.length z p (f k)-w) := by
    obtain ⟨s,t,hs⟩ := S
    obtain ⟨l,m,hl⟩ := L
    refine ⟨2*a+1+s+l-w,t+m,fun k hk => ?_⟩
    dsimp only
    rw [Nat.cast_sub (by omega),Nat.cast_add,Nat.cast_add,hs k hk,hl k hk]
    push_cast
    ring
  refine (A.triple L F).congr fun k hk => ?_
  dsimp only [clearRow,f]
  rw [DoubleCut.volume,ite_eq_left (by omega : q ≤ i+r+6*k),ite_eq_right (by decide : ¬(3:ℕ)=2)]
  have he := congrArg (fun m : ℕ => (m:ℤ)) (triple_vol hw z p (i+r+6*k-q))
  simp only [Nat.cast_mul,Nat.cast_ofNat] at he
  linear_combination 3*he

end Aster71.Swell
end
end BevelGridThree
