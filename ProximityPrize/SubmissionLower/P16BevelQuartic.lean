import ProximityPrize.SubmissionLower.DegreeBands
import ProximityPrize.SubmissionLower.P16Arc037

set_option linter.all false
set_option Elab.async false


namespace Pine71.Swell
open Finset
theorem oneBand {w l c : ℕ} {g : ℕ → ℕ} {good : ℕ → ℕ → ℕ → Prop}
    (r : ℕ → ℕ) (hr : (∑ t ∈ range (w+1),g t*r t) ≤ c)
    (hs : ∀ t≤w, good t l (r t)) :
    ∃ f : ℕ → ℕ, (∑ t ∈ range (w+1), g t * f t) ≤ (l+1)*c ∧
      ∀ t≤w, Bands (good t) 0 (l+1) (f t) := by
  refine ⟨fun t => (l+1)*r t,?_,fun t ht => Bands.single (hs t ht)⟩
  simpa only [mul_sum,mul_left_comm (g _) (l+1)] using Nat.mul_le_mul_left (l+1) hr
end Pine71.Swell

section DegreeScaled
set_option autoImplicit false
set_option maxHeartbeats 2000000
noncomputable section
namespace Pine71.Swell
open Finset
variable {a b c e i j l q u w x : ℕ} {g : ℕ → ℕ}
  {good : ℕ → ℕ → ℕ → Prop}

/-- A separate envelope for the rows in the band ending at label degree j. -/
structure LabelChain where
  j : ℕ
  i : ℕ
  x : ℕ
  xs : List Node

def LabelChain.rate (p : LabelChain) (u q t : ℕ) := bdr u q p.i p.x p.xs t

end Pine71.Swell
end
end DegreeScaled
section UnitBevelQuartic
set_option autoImplicit false

section BevelQuartic
/-! A quadrature rule on finite progressions, with no polynomial extrapolation
assumptions outside the interval being summed. -/
set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option maxRecDepth 20000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Pine71.Swell
open Finset
open scoped Classical
variable {a b c d e h i j k l m n p q r s t u v w x y z : ℕ}

def Cubic (n : ℕ) (f : ℕ → ℤ) : Prop :=
  ∃ A B C D : ℤ, ∀ k<n, f k = A+B*(k:ℤ)+C*(k:ℤ)^2+D*(k:ℤ)^3

theorem Cubic.zero {f : ℕ → ℤ} (h : ∀ k<n, f k=0) : Cubic n f := by
  exact ⟨0,0,0,0,fun k hk => by rw [h k hk];ring⟩

theorem Cubic.sub {f g : ℕ → ℤ} (hf : Cubic n f) (hg : Cubic n g) :
    Cubic n (fun k => f k-g k) := by
  obtain ⟨a,b,c,d,hf⟩ := hf
  obtain ⟨e,h,i,j,hg⟩ := hg
  exact ⟨a-e,b-h,c-i,d-j,fun k hk => by dsimp only;rw [hf k hk,hg k hk];ring⟩

def newtonSum (n a b c d e : ℤ) :=
  120*n*a + 60*n*(n-1)*(b-a) + 20*n*(n-1)*(n-2)*(c-2*b+a) +
    5*n*(n-1)*(n-2)*(n-3)*(d-3*c+3*b-a) +
    n*(n-1)*(n-2)*(n-3)*(n-4)*(e-4*d+6*c-4*b+a)

theorem newton_eval (a b c d e : ℤ) (n : ℕ) :
    let f := fun k : ℕ => a+b*(k:ℤ)+c*(k:ℤ)^2+d*(k:ℤ)^3+e*(k:ℤ)^4
    120*(∑ k ∈ range n,f k) = newtonSum n (f 0) (f 1) (f 2) (f 3) (f 4) := by
  dsimp only
  induction n with
  | zero => simp [newtonSum]
  | succ n ih =>
    rw [sum_range_succ,mul_add,ih]
    unfold newtonSum
    push_cast
    ring

def quadrature (f : ℕ → ℤ) (n : ℕ) :=
  newtonSum n (f 0) (f 1) (f 2) (f 3) (f 4)

theorem quadrature_eq {f : ℕ → ℤ} (hf : Cubic n f) (x y : ℤ) :
    120*(∑ k ∈ range n,f k*(x+y*(k:ℤ))) =
      quadrature (fun k => f k*(x+y*(k:ℤ))) n := by
  by_cases h : n≤4
  · interval_cases n <;> simp only [sum_range_succ,sum_range_zero,quadrature,newtonSum] <;> push_cast <;> ring
  obtain ⟨a,b,c,d,hf⟩ := hf
  let g := fun k : ℕ => a*x+(a*y+b*x)*(k:ℤ)+(b*y+c*x)*(k:ℤ)^2+(c*y+d*x)*(k:ℤ)^3+(d*y)*(k:ℤ)^4
  have he (k : ℕ) (hk : k<n) : f k*(x+y*(k:ℤ))=g k := by
    rw [hf k hk]
    unfold g
    ring
  rw [sum_congr rfl (fun k hk => he k (mem_range.mp hk))]
  unfold quadrature
  dsimp only
  rw [he 0 (by omega),he 1 (by omega),he 2 (by omega),he 3 (by omega),he 4 (by omega)]
  exact newton_eval _ _ _ _ _ n

def many (n h r : ℕ) := (n+h-1-r)/h

theorem within (hh : 0<h) (hr : r<h) :
    k<many n h r ↔ r+h*k<n := by
  unfold many
  rw [←Nat.succ_le_iff,Nat.le_div_iff_mul_le hh,Nat.succ_mul,Nat.mul_comm k]
  omega

theorem residue_sum (f : ℕ → ℤ) (hh : 0<h) (n : ℕ) :
    (∑ k ∈ range n,f k) =
      ∑ r ∈ range h,∑ k ∈ range (many n h r),f (r+h*k) := by
  rw [sum_sigma']
  symm
  refine sum_bij (fun z _ => z.1+h*z.2) ?_ ?_ ?_ (fun _ _ => rfl)
  · rintro ⟨r,k⟩ hk
    rw [mem_sigma,mem_range,mem_range] at hk
    exact mem_range.mpr ((within hh hk.1).mp hk.2)
  · rintro ⟨r,k⟩ hk ⟨s,j⟩ hj he
    simp only [mem_sigma,mem_range] at hk hj
    change r+h*k=s+h*j at he
    have hs := congrArg (·%h) he
    rw [Nat.add_mul_mod_self_left,Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt hk.1,
      Nat.mod_eq_of_lt hj.1] at hs
    subst s
    exact congrArg (Sigma.mk r) (Nat.eq_of_mul_eq_mul_left hh (Nat.add_left_cancel he))
  · intro k hk
    have hr : k%h<h := Nat.mod_lt _ hh
    have he := Nat.mod_add_div k h
    refine ⟨⟨k%h,k/h⟩,mem_sigma.mpr ⟨mem_range.mpr hr,mem_range.mpr ((within hh hr).mpr ?_)⟩,he⟩
    rw [he]
    exact mem_range.mp hk

end Pine71.Swell
end
end BevelQuartic

section BevelGrid
set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option maxRecDepth 20000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Pine71.Swell
open Finset
open scoped Classical
variable {a b c d e h i j k l m n p q r s t u v w x y z : ℕ}

def Series (f : ℕ → ℤ) (h i j : ℕ) :=
  ∀ r<h, Cubic (many (j-i) h r) (fun k => f (i+r+h*k))

theorem Series.sub {f g : ℕ → ℤ} (hf : Series f h i j) (hg : Series g h i j) :
    Series (fun k => f k-g k) h i j := fun r hr => (hf r hr).sub (hg r hr)

def iSum (f : ℕ → ℤ) : ℕ → ℤ
  | 0 => 0
  | k+1 => iSum f k + f k

theorem iSum_eq (f : ℕ → ℤ) (n : ℕ) : iSum f n = ∑ k ∈ range n,f k := by
  induction n with
  | zero => simp [iSum]
  | succ n ih => rw [iSum,ih,sum_range_succ]

def gridSum (f : ℕ → ℤ) (h i j : ℕ) (A B : ℤ) :=
  iSum (fun r =>
    quadrature (fun k => let t := i+r+h*k; f t*(A+B*t)) (many (j-i) h r)) h

theorem grid_eq {f : ℕ → ℤ} (hh : 0<h) (hf : Series f h i j) (A B : ℤ) :
    120*(∑ t ∈ Ico i j,f t*(A+B*t)) = gridSum f h i j A B := by
  rw [sum_Ico_eq_sum_range,residue_sum _ hh,mul_sum,gridSum,iSum_eq]
  refine sum_congr rfl fun r hr => ?_
  have he (k : ℕ) : A+B*(↑(i+(r+h*k)):ℤ) = A+B*(↑(i+r):ℤ)+B*h*k := by push_cast;ring
  have hv := quadrature_eq (hf r (mem_range.mp hr)) (A+B*(↑(i+r):ℤ)) (B*h)
  dsimp only at hv ⊢
  simp_rw [←add_assoc i r]
  simp_rw [←add_assoc i r] at he
  simp_rw [he]
  exact hv

def LinearOn (n : ℕ) (f : ℕ → ℕ) : Prop :=
  ∃ a b : ℤ, ∀ k<n, (f k:ℤ) = a+b*k

theorem LinearOn.integrate {f g t : ℕ → ℕ} (hf : LinearOn n f) (hg : LinearOn n g) (ht : LinearOn n t) :
    Cubic n (fun k => DoubleCut.integrated (f k) (g k) (t k)) := by
  obtain ⟨a,b,hf⟩ := hf
  obtain ⟨c,d,hg⟩ := hg
  obtain ⟨e,x,ht⟩ := ht
  let A := 6*c*a+9*c+7+3*e*a-e^2-3*e*c-3*a^2
  let B := 6*(c*b+d*a)+9*d+3*(e*b+x*a)-2*e*x-3*(e*d+x*c)-6*a*b
  let C := 6*d*b+3*x*b-x^2-3*x*d-3*b^2
  refine ⟨e*A,x*A+e*B,x*B+e*C,x*C,fun k hk => ?_⟩
  dsimp only [DoubleCut.integrated,A,B,C]
  rw [hf k hk,hg k hk,ht k hk]
  ring

theorem LinearOn.triple {f g t : ℕ → ℕ} (hf : LinearOn n f) (hg : LinearOn n g) (ht : LinearOn n t) :
    Cubic n (fun k => 3*(f k:ℤ)*g k*t k) := by
  obtain ⟨a,b,hf⟩ := hf
  obtain ⟨c,d,hg⟩ := hg
  obtain ⟨e,x,ht⟩ := ht
  refine ⟨3*a*c*e,3*(b*c*e+a*d*e+a*c*x),3*(b*d*e+a*d*x+b*c*x),3*b*d*x,fun k hk => ?_⟩
  dsimp only
  rw [hf k hk,hg k hk,ht k hk]
  ring

theorem Cubic.congr {f g : ℕ → ℤ} (hf : Cubic n f) (h : ∀ k<n, g k=f k) : Cubic n g := by
  obtain ⟨a,b,c,d,hf⟩ := hf
  exact ⟨a,b,c,d,fun k hk => (h k hk).trans (hf k hk)⟩

end Pine71.Swell
end
end BevelGrid
end UnitBevelQuartic

section UnitBevelGridTwo
set_option autoImplicit false

section BevelGridTwo
set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option maxRecDepth 20000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Pine71.Swell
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

end Pine71.Swell
end
end BevelGridTwo

section BevelGridThree
set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option maxRecDepth 20000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Pine71.Swell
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

def threeInterval (w z p q i j : ℕ) :=
  decide (j≤q ∨ q+w < i ∨ q+2*p+z < i ∨ (q ≤ i ∧ j≤q+w+1 ∧ j≤q+2*p+z+1 ∧
    (j≤q+3*z+1 ∨ (q+3*z ≤ i ∧ j≤q+2*p+1) ∨ q+2*p ≤ i)))

theorem three_series (ha : WindowFit a w z p) (hc : threeInterval w z p q i j=true) :
    Series (clearRow a w z p 3 q) 6 i j := by
  have hw := ha.cap.tall
  have hz := ha.large
  intro r hr
  let n := many (j-i) 6 r
  have reach (k : ℕ) (hk : k<n) : i+r+6*k<j := by
    have := (within (by decide : 0<6) hr).mp hk
    omega
  rw [threeInterval,decide_eq_true_eq] at hc
  rcases hc with h|h|h|⟨h₁,h₂,hp,hs⟩
  · refine Cubic.zero fun k hk => ?_
    have := reach k hk
    simp only [clearRow,DoubleCut.volume,ite_eq_right (by omega : ¬q ≤ i+r+6*k),Nat.cast_zero,mul_zero]
  · refine Cubic.zero fun k hk => ?_
    simp only [clearRow,DoubleCut.volume,ite_eq_left (by omega : q ≤ i+r+6*k),show ¬(3:ℕ)=2 by decide,
      ite_false,vol3,show w+1-(i+r+6*k-q)=0 by omega,zero_mul,Nat.zero_div,Nat.cast_zero,mul_zero]
  · refine Cubic.zero fun k hk => ?_
    have ht : DoubleCut.length z p (i+r+6*k-q)=0 := by unfold DoubleCut.length DoubleCut.start;omega
    simp only [clearRow,DoubleCut.volume,ite_eq_left (by omega : q ≤ i+r+6*k),show ¬(3:ℕ)=2 by decide,
      ite_false,vol3,ht,mul_zero,zero_mul,Nat.zero_div,Nat.cast_zero]
  let f := fun k => i+r+6*k-q
  have A : LinearOn n (fun k => w+1-f k) := by
    refine ⟨(w:ℤ)+1-↑(i+r-q),-6,fun k hk => ?_⟩
    have := reach k hk
    dsimp only [f]
    omega
  have L : LinearOn n (fun k => DoubleCut.length z p (f k)) := by
    rcases hs with h|⟨h,g⟩|h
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

end Pine71.Swell
end
end BevelGridThree
end UnitBevelGridTwo

section UnitBevelRate
set_option autoImplicit false

section BevelRate
/-! Charge each interval at the rational chord before taking the integer
part. The resulting overestimate is strictly less than one unit per
multiplicity. A branch boundary may cut a chord in several pieces. -/
set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option maxRecDepth 20000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Pine71.Swell
open Finset
open scoped Classical
variable {a b c d e h i j k l m n p q r s t u v w x y z : ℕ}

-- For short progressions evaluate just the available terms. On longer ones
-- split the fourth finite difference into two natural-number sums.
def simpleQuad (f : ℕ → ℕ) (n : ℕ) :=
  match n with
  | 0 => 0
  | 1 => 120*f 0
  | 2 => 120*(f 0+f 1)
  | 3 => 120*(f 0+f 1+f 2)
  | 4 => 120*(f 0+f 1+f 2+f 3)
  | _ =>
    let a := f 0
    let b := f 1
    let c := f 2
    let d := f 3
    let e := f 4
    let h := n-1
    let i := h*(n-2)
    let j := i*(n-3)
    let k := j*(n-4)
    let pos := 120*a + 60*h*b + 20*i*(c+a) + 5*j*(d+3*b) + k*(e+6*c+a)
    let neg := 60*h*a + 40*i*b + 5*j*(3*c+a) + 4*k*(d+b)
    n*(pos-neg)

def fastI (f : ℕ → ℕ) : ℕ → ℕ
  | 0 => 0
  | k+1 => fastI f k + f k

def gridNat (f : ℕ → ℤ) (h i j : ℕ) (A B : ℤ) :=
  fastI (fun r =>
    simpleQuad (fun k => let t := i+r+h*k; (f t).toNat*(A+B*t).toNat) (many (j-i) h r)) h

theorem simpleQuad_ge {f : ℕ → ℤ} {g : ℕ → ℕ} {n : ℕ}
    (h : ∀ k<n, f k = (g k:ℤ)) :
    quadrature f n ≤ (simpleQuad g n:ℤ) := by
  by_cases hn : n≤4
  · interval_cases n <;> simp [quadrature,newtonSum,simpleQuad] <;>
      try simp [h 0 (by decide)]
    all_goals try rw [h 1 (by decide)]
    all_goals try rw [h 2 (by decide)]
    all_goals try rw [h 3 (by decide)]
    all_goals push_cast; apply le_of_eq; ring
  obtain ⟨m,rfl⟩ : ∃ m, n=m+5 := ⟨n-5,by omega⟩
  simp only [quadrature,newtonSum,h 0 (by omega),h 1 (by omega),h 2 (by omega),
    h 3 (by omega),h 4 (by omega),simpleQuad]
  have hm (a b : ℕ) : (↑(m+5):ℤ)*(a-(b:ℤ)) ≤ ((↑((m+5)*(a-b)):ℤ)) := by
    rw [Nat.cast_mul]
    exact mul_le_mul_of_nonneg_left (by omega) (by positivity)
  refine le_trans ?_ (hm _ _)
  simp only [show m+5-1=m+4 by omega,show m+5-2=m+3 by omega,show m+5-3=m+2 by omega,
    show m+5-4=m+1 by omega]
  push_cast
  apply le_of_eq
  ring

theorem fastI_ge {f : ℕ → ℤ} {g : ℕ → ℕ} {n : ℕ}
    (h : ∀ k<n, f k ≤ (g k:ℤ)) : iSum f n ≤ (fastI g n:ℤ) := by
  induction n with
  | zero => simp [iSum,fastI]
  | succ n ih =>
    rw [iSum,fastI,Nat.cast_add]
    exact add_le_add (ih fun i hi => h i (by omega)) (h n (by omega))

theorem gridNat_ge {f : ℕ → ℤ} {h i j : ℕ} {A B : ℤ}
    (hh : 0<h) (hf : ∀ t, 0≤f t) (ht : ∀ t ∈ Ico i j, 0≤A+B*t) :
    gridSum f h i j A B ≤ (gridNat f h i j A B:ℤ) := by
  unfold gridSum gridNat
  refine fastI_ge fun r hr => simpleQuad_ge fun k hk => ?_
  dsimp only
  have hk' := (within hh hr).mp hk
  rw [Nat.cast_mul,Int.toNat_of_nonneg (hf _),Int.toNat_of_nonneg (ht _ (mem_Ico.mpr (by omega)))]

structure RowPlan where
  eval : ℕ → ℤ
  stride : ℕ
  valid : ℕ → ℕ → Bool
  breaks : List ℕ
  natRow : ℕ → ℕ := fun t => (eval t).toNat
  natRow_eq : ∀ t, natRow t = (eval t).toNat := by intro t; rfl

namespace RowPlan
variable {P : RowPlan} {g R : ℕ → ℕ} {A B : ℤ} {ks : List ℕ}

structure Sound (P : RowPlan) (g : ℕ → ℕ) : Prop where
  pos : 0<P.stride
  clear : ∀ t, P.eval t=6*(g t:ℤ)
  series : ∀ i j, P.valid i j=true → Series P.eval P.stride i j

def forceN {α : Type} (x : ℕ) (f : ℕ → α) : α := Nat.casesOn x (f 0) (fun y => f y.succ)
def affineN (f : ℕ → ℕ) (ap am bp bm i r h k : ℕ) :=
  forceN (Nat.add (Nat.add i r) (Nat.mul h k)) fun t =>
  Nat.mul (f t) (Nat.sub (Nat.add ap (Nat.mul bp t)) (Nat.add am (Nat.mul bm t)))
def gridF (f : ℕ → ℕ) (h i j : ℕ) (A B : ℤ) :=
  forceN A.toNat fun ap => forceN (-A).toNat fun am =>
  forceN B.toNat fun bp => forceN (-B).toNat fun bm =>
  fastI (fun r =>
    simpleQuad (affineN f ap am bp bm i r h) (many (j-i) h r)) h

theorem forceN_eq {α : Type} (x : ℕ) (f : ℕ → α) : forceN x f = f x := by
  cases x <;> rfl

theorem split_affine (A B : ℤ) (t : ℕ) :
    Nat.sub (Nat.add A.toNat (Nat.mul B.toNat t)) (Nat.add (-A).toNat (Nat.mul (-B).toNat t)) =
      (A+B*t).toNat := by
  change A.toNat + B.toNat*t - ((-A).toNat + (-B).toNat*t) = _
  have h : A+B*t = ((A.toNat + B.toNat*t:ℕ):ℤ) - (( (-A).toNat + (-B).toNat*t:ℕ):ℤ) := by
    push_cast
    have hB : B = (B.toNat:ℤ) - ((-B).toNat:ℤ) := by omega
    have hA : A = (A.toNat:ℤ) - ((-A).toNat:ℤ) := by omega
    linear_combination hA + (t:ℤ)*hB
  rw [h]
  omega

theorem affineN_eq (P : RowPlan) (i r h : ℕ) (A B : ℤ) :
    affineN P.natRow A.toNat (-A).toNat B.toNat (-B).toNat i r h =
      (fun k => (P.eval (i+r+h*k)).toNat*(A+B*(i+r+h*k:ℕ)).toNat) := by
  funext k
  simp only [affineN,forceN_eq,split_affine,P.natRow_eq]
  rfl

theorem gridF_eq (P : RowPlan) (i j : ℕ) (A B : ℤ) :
    gridF P.natRow P.stride i j A B = gridNat P.eval P.stride i j A B := by
  simp only [gridF,forceN_eq,gridNat,affineN_eq]

def leaf (P : RowPlan) (i j : ℕ) (A B : ℤ) (d : ℕ) :=
  gridF P.natRow P.stride i j A B / (720*d)

theorem leaf_sound (h : P.Sound g) (hc : P.valid i j=true) (hd : 0<d)
    (ht : ∀ t ∈ Ico i j, (R t:ℤ)*d ≤ A+B*t) :
    (∑ t ∈ Ico i j,g t*R t) ≤ P.leaf i j A B d := by
  rw [leaf,gridF_eq]
  apply (Nat.le_div_iff_mul_le (by omega : 0<720*d)).mpr
  apply Int.ofNat_le.mp
  have hf (t : ℕ) : 0 ≤ P.eval t := by rw [h.clear]; positivity
  have hv (t : ℕ) (hm : t ∈ Ico i j) : 0 ≤ A+B*t :=
    le_trans (by positivity) (ht t hm)
  refine le_trans ?_ (gridNat_ge h.pos hf hv)
  rw [←grid_eq h.pos (h.series i j hc),Nat.cast_mul,Nat.cast_sum,sum_mul,mul_sum]
  refine sum_le_sum fun t ht' => ?_
  rw [h.clear,Nat.cast_mul,Nat.cast_mul,Nat.cast_ofNat]
  have hx := mul_le_mul_of_nonneg_left (ht t ht') (Nat.cast_nonneg (α:=ℤ) (g t))
  linear_combination 720*hx

def add : Option ℕ → Option ℕ → Option ℕ
  | some x, some y => some (x+y)
  | _, _ => none

theorem add_some {p q : Option ℕ} (h : add p q=some c) :
    ∃ a b,p=some a ∧ q=some b ∧ c=a+b := by
  cases p <;> cases q <;> simp [add] at *
  exact h.symm

def splitSum (P : RowPlan) (j : ℕ) (A B : ℤ) (d : ℕ) : ℕ → List ℕ → Option ℕ
  | i, [] => if i=j then some 0 else if P.valid i j then some (P.leaf i j A B d) else none
  | i, k::ks =>
    if i=j then some 0 else
    if P.valid i j then some (P.leaf i j A B d) else
    if i<k ∧ k<j then
      if P.valid i k then (P.splitSum j A B d k ks).map (P.leaf i k A B d + ·) else none
    else P.splitSum j A B d i ks

theorem split_sound (h : P.Sound g) (hd : 0<d) (hh : P.splitSum j A B d i ks=some c)
    (ht : ∀ t ∈ Ico i j, (R t:ℤ)*d ≤ A+B*t) :
    (∑ t ∈ Ico i j,g t*R t) ≤ c := by
  induction ks generalizing i c with
  | nil =>
    rw [splitSum] at hh
    split at hh
    · subst i;simp
    split at hh
    · cases hh;exact leaf_sound h ‹_› hd ht
    contradiction
  | cons k ks ih =>
    rw [splitSum] at hh
    split at hh
    · subst i;simp
    split at hh
    · cases hh;exact leaf_sound h ‹_› hd ht
    split at hh
    · rename_i hv
      split at hh
      · rename_i hk
        obtain ⟨b,hb,rfl⟩ := Option.map_eq_some_iff.mp hh
        rw [←sum_Ico_consecutive _ hv.1.le hv.2.le]
        refine add_le_add (leaf_sound h hk hd ?_) (ih hb ?_) <;>
          intro t h₁ <;> apply ht <;> rw [mem_Ico] at * <;> omega
      contradiction
    exact ih hh ht

end RowPlan
end Pine71.Swell
end
end BevelRate

section BevelMarch
set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option maxRecDepth 20000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Pine71.Swell
open Finset
open scoped Classical
variable {a b c d e h i j k l m n p q r s t u v w x y z : ℕ}

namespace RowPlan
variable {P : RowPlan} {g R : ℕ → ℕ} {xs : List Node}

def constantSum (P : RowPlan) (s t x : ℕ) := P.splitSum t x 0 1 s P.breaks

theorem constant_sound (h : P.Sound g) (hh : P.constantSum s t x=some c) :
    (∑ k ∈ Ico s t,g k*x) ≤ c := by
  refine split_sound h (by decide : 0<1) hh (R:=fun _ => x) ?_
  intro k hk
  simp

def chordSum (P : RowPlan) (s t i x j y : ℕ) :=
  let a := min t (max s i)
  let d := j-i
  let b := y-x
  add (P.constantSum s a x) (P.splitSum t ((x:ℤ)*d-(i:ℤ)*b) b d a P.breaks)

theorem chord_sound (h : P.Sound g) (hs : s≤t) (hi : i<j)
    (hh : P.chordSum s t i x j y=some c) :
    (∑ k ∈ Ico s t,g k*(x+(k-i)*(y-x)/(j-i))) ≤ c := by
  let a := min t (max s i)
  obtain ⟨m,n,hm,hn,rfl⟩ := add_some hh
  have ha : s≤a := le_min hs (le_max_left ..)
  have ht : a≤t := min_le_left ..
  rw [←sum_Ico_consecutive _ ha ht]
  refine add_le_add ?_ (split_sound h (by omega : 0<j-i) hn ?_)
  · refine le_trans (le_of_eq ?_) (constant_sound h hm)
    refine sum_congr rfl fun k hk => ?_
    rw [mem_Ico] at hk
    try dsimp only [a] at hk
    simp [show k-i=0 by omega]
  intro k hk
  rw [mem_Ico] at hk
  have hi' : i≤k := by dsimp only [a] at hk;omega
  have hb : (↑((k-i)*(y-x)/(j-i)):ℤ)*↑(j-i) ≤ (↑(k-i):ℤ)*↑(y-x) := by
    exact_mod_cast Nat.div_mul_le_self ((k-i)*(y-x)) (j-i)
  rw [Nat.cast_sub hi'] at hb
  rw [Nat.cast_add]
  linear_combination hb

def full (P : RowPlan) (w s i x : ℕ) : List Node → Option ℕ
  | [] => P.constantSum s (w+1) x
  | ⟨j,y⟩::xs =>
    let r := max s (min (w+1) (j+1))
    if i<j then add (P.chordSum s r i x j y) (P.full w r j y xs) else none

theorem full_sound (h : P.Sound g) (hs : s≤w+1) (hh : P.full w s i x xs=some c) :
    (∑ k ∈ Ico s (w+1),g k*march k i x xs) ≤ c := by
  induction xs generalizing c s i x with
  | nil =>
    simp only [march]
    exact constant_sound h hh
  | cons p xs ih =>
    rcases p with ⟨j,y⟩
    rw [full] at hh
    split at hh
    · rename_i hi
      let r := max s (min (w+1) (j+1))
      obtain ⟨m,n,hm,hn,rfl⟩ := add_some hh
      have ha : s≤r := le_max_left ..
      have ht : r≤w+1 := max_le hs (min_le_left ..)
      rw [←sum_Ico_consecutive _ ha ht]
      refine add_le_add (le_trans (le_of_eq ?_) (chord_sound h ha hi hm)) (le_trans (le_of_eq ?_) (ih ht hn))
      · refine sum_congr rfl fun k hk => ?_
        rw [mem_Ico] at hk
        try dsimp only [r] at hk
        rw [march,ite_eq_left (by omega : k≤j)]
      refine sum_congr rfl fun k hk => ?_
      rw [mem_Ico] at hk
      try dsimp only [r] at hk
      rw [march,ite_eq_right (by omega : ¬k≤j)]
    contradiction

end RowPlan
end Pine71.Swell
end
end BevelMarch
end UnitBevelRate

section UnitMixedTotal
set_option autoImplicit false

section MixedTotal
set_option autoImplicit false
set_option maxHeartbeats 850000
noncomputable section
namespace Pine71.LinearRows
variable {a b u w t : ℕ}

/-- Evaluate the integral by two natural products and one final subtraction. -/
def plain (a w t : ℕ) :=
  let z := w+t/2-2*t
  let n := min (t/2+1) (w+t/2+1-2*t)
  let h := 2*(a-(t-t/2))+2
  n*(6*(z+1)*(h-z)+(n-1)*(2*n-1)-3*(h+1)*(n-1))/12

theorem plain_eq (ha : w ≤ a) (t : ℕ) : plain a w t = vol a w t := by
  let z := rem w t
  let n := length w t
  let h := 2*(a-cut t)+2
  have hz : z ≤ h := by unfold h z rem cut;omega
  let L := 6*(z+1)*(h-z)+(n-1)*(2*n-1)
  let R := 3*(h+1)*(n-1)
  have hh : (2:ℤ)*(a-cut t:ℕ)+2-(z:ℤ) = ↑(h-z) := by unfold h at *;omega
  have he : integrated z (↑(h-z:ℕ)) n = (↑(n*L):ℤ)-↑(n*R) := by
    unfold integrated L R
    by_cases hn : n = 0
    · simp [hn]
    simp only [Nat.cast_mul,Nat.cast_add,Nat.cast_ofNat,Nat.cast_one,
      Nat.cast_sub hz,Nat.cast_sub (show 1 ≤ n by omega),
      Nat.cast_sub (show 1 ≤ 2*n by omega)]
    ring
  change n*(L-R)/12=(integrated z (2*(a-cut t:ℕ)+2-(z:ℤ)) n/12).toNat
  rw [hh,he,Nat.mul_sub]
  omega

def simple (a w b u q t : ℕ) :=
  plain a w t - (if q ≤ t then plain (a-b) (w-u) (t-q) else 0)

theorem simple_eq (ha : w≤a) (ht : w-u ≤ a-b) (q : ℕ) :
    simple a w b u q = count a w b u q := by
  funext t
  simp only [simple,count,plain_eq ha,plain_eq ht]
end Pine71.LinearRows

namespace Pine71.Swell
variable {a b c d e i j l q r u w x z : ℕ} {xs : List Node}
open Finset
theorem cropRow (i x : ℕ) (xs : List Node) (a w b u : ℕ) :
    rowSeries (LinearRows.simple a w b u 3) w 5 9 0 i x xs =
    rowSeries (LinearRows.simple a w b u 3) (2*w/3) 5 9 0 i x xs := by
  rw [rowSeries_eq _ (by decide) (Nat.zero_le _),rowSeries_eq _ (by decide) (Nat.zero_le _)]
  symm
  refine sum_subset (fun t ht => ?_) ?_
  · simp only [mem_Ico] at ht ⊢
    omega
  intro t ht hn
  simp only [mem_Ico] at ht hn
  have h₀ : w+t/2+1-2*t = 0 := by omega
  have hz : LinearRows.plain a w t = 0 := by
    simp only [LinearRows.plain,h₀,Nat.min_zero,Nat.zero_mul,Nat.zero_div]
  rw [LinearRows.simple,hz,Nat.zero_sub,zero_mul]

end Pine71.Swell
end
end MixedTotal

section BevelBank
set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option maxRecDepth 26000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Pine71.Swell
open Finset DoubleCut
open scoped Classical
variable {a b c d e h i j k l m n p q r s t u v w x y z : ℕ} {cuts : List ℕ} {xs : List Node}

def planD (b a w z p r : ℕ) (cuts : List ℕ) : RowPlan where
  eval := fun t => clearRow a w z p r 0 t-clearRow (a-b) (w-6) (z-2) (p-r) r (2*r) t
  stride := if r=2 then 2 else 6
  valid := fun i j => if r=2 then
    twoInterval w z p 0 i j && twoInterval (w-6) (z-2) (p-r) (2*r) i j
    else threeInterval w z p 0 i j && threeInterval (w-6) (z-2) (p-r) (2*r) i j
  breaks := cuts

def OrderedD (b a w z p r : ℕ) := ∀ t : ℕ,
    (rowC (a-b) (w-6) (z-2) (p-r) r (2*r) t).card ≤ (rowC a w z p r 0 t).card

theorem planD_sound (ha : WindowFit a w z p) (hr : r=2 ∨ r=3)
    (ht : WindowFit (a-b) (w-6) (z-2) (p-r)) (ho : OrderedD b a w z p r) :
    (planD b a w z p r cuts).Sound (incrementC a w z p r b 6 (2*r)) := by
  constructor
  · simp only [planD]
    split <;> decide
  · intro t
    simp only [planD,incrementC,Nat.cast_sub (ho t),mul_sub,clearRow]
    simp only [
      DoubleCut.volume_eq ha.cap.tall hr,DoubleCut.volume_eq ht.cap.tall hr]
  · intro i j hh
    rcases hr with rfl|rfl
    · simp only [planD,ite_true,Bool.and_eq_true] at hh ⊢
      exact (two_series ha hh.1).sub (two_series ht hh.2)
    simp only [planD,show ¬(3:ℕ)=2 by decide,ite_false,Bool.and_eq_true] at hh ⊢
    exact (three_series ha hh.1).sub (three_series ht hh.2)

theorem bankD (ha : WindowFit a w z p) (hr : r=2 ∨ r=3)
    (ht : WindowFit (a-b) (w-6) (z-2) (p-r))
    (hs : (planD b a w z p r cuts).full w 0 i x xs=some c)
    (ho : OrderedD b a w z p r) :
    (∑ t ∈ range (w+1),incrementC a w z p r b 6 (2*r) t*bdr 6 6 i x xs t) ≤ c := by
  have he := RowPlan.full_sound (planD_sound ha hr ht ho) (Nat.zero_le _) hs
  rw [←range_eq_Ico] at he
  simp only [bdr,show 6*radius 6=6 by decide,show ∀ t:ℕ,6*t/6=t by intro t;omega]
  exact he

end Pine71.Swell
end
end BevelBank

section BevelCards
set_option autoImplicit false
set_option maxHeartbeats 1600000
set_option maxRecDepth 26000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Pine71.Swell
open Finset Banner
open scoped Classical
variable {a b c d e h i j k l m n p q r s t u v w x y z : ℕ} {cuts : List ℕ} {xs : List Node}

structure Basics (b u a w l e : ℕ) : Prop where
  floor : floorCash u≤cash b u
  small : b*a<2130706433
  labels : a≤l
  bound : l<4000000
  positive : 0<e
  large : w≤a
  residual : w-u≤a-b

theorem page_basic (h : pageMix b u a w l e i x xs=true) :
    Basics b u a w l e ∧ chainMix b u a w l e i x xs=true := by
  rw [pageMix,Bool.and_eq_true,decide_eq_true_eq] at h
  obtain ⟨⟨hf,hb,hl,hh,he,ha,ht⟩,hn⟩ := h
  exact ⟨⟨hf,hb,hl,hh,he,ha,ht⟩,hn⟩


def pageMixBands (b u a w l e : ℕ) (bands : List LabelChain) :=
  decide (floorCash u≤cash b u ∧ b*a<2130706433 ∧ a≤l ∧ l<4000000 ∧
    0<e ∧ w≤a ∧ w-u≤a-b) &&
    bands.all (fun p => chainMix b u a w p.j e p.i p.x p.xs)

theorem pageBands_basic {bands : List LabelChain} (h : pageMixBands b u a w l e bands=true) :
    Basics b u a w l e ∧
    ∀ p ∈ bands, ∀ q ≤ u, ∀ t≤w, Mixed b u a w p.j e q t (p.rate u q t) := by
  rw [pageMixBands,Bool.and_eq_true,decide_eq_true_eq,List.all_eq_true] at h
  obtain ⟨⟨hf,hb,hl,hh,he,ha,ht⟩,hn⟩ := h
  exact ⟨⟨hf,hb,hl,hh,he,ha,ht⟩,fun p hp q hq t htw => bdr_mix he hq htw (hn p hp)⟩

structure Card (b u a w l e c : ℕ) : Prop extends Basics b u a w l e where
  supply : ∀ q,start u≤q → q≤u → ∃ r : ℕ → ℕ,
    (∑ t ∈ range (w+1),increment a w b u q t*r t)≤(l+1)*c ∧
      ∀ t≤w,Bands (fun j k => Mixed b u a w j e q t k) 0 (l+1) (r t)

theorem card (h : pageMix b u a w l e i x xs=true)
    (hs : ∀ q,start u≤q → q≤u → rowSeries (count a w b u q) w u q 0 i x xs ≤ c) :
    Card b u a w l e c := by
  obtain ⟨ha,hc⟩ := page_basic h
  refine ⟨ha,fun q hq hk => oneBand (g:= increment a w b u q) (good:= fun t j r => Mixed b u a w j e q t r) (bdr u q i x xs) ?_ (fun t ht => bdr_mix ha.positive hk ht hc)⟩
  have hp : 0<q := by unfold start at hq;split at hq <;> omega
  have hv := hs q hq hk
  rw [rowSeries_eq _ hp (Nat.zero_le _),←range_eq_Ico] at hv
  rw [total_eq ha.large ha.residual,total,Contact.loop_eq]
  exact hv

structure CardC (b u a w z l e c : ℕ) : Prop extends Basics b u a w l e where
  supply : ∃ r : ℕ → ℕ,
    (∑ t ∈ range (w+1),Clipped.incrementC a w z b u u t*r t)≤c ∧
      ∀ t≤w,Mixed b u a w l e u t (r t)

theorem cardC (h : pageMix b u a w l e i x xs=true) (hu : 0<u)
    (hf₁ : fitsTest a w z=true) (hf₂ : fitsTest (a-b) (w-u) (z-2)=true)
    (hs : rowSeries (countC a w z b u u) w u u 0 i x xs≤c) :
    CardC b u a w z l e c := by
  obtain ⟨ha,hc⟩ := page_basic h
  refine ⟨ha,bdr u u i x xs,?_,fun t ht => bdr_mix ha.positive le_rfl ht hc⟩
  rw [rowSeries_eq _ hu (Nat.zero_le _),←range_eq_Ico] at hs
  rw [totalC_eq (fits_sound hf₁) (fits_sound hf₂),totalC,Contact.loop_eq]
  exact hs

structure CardD (b u a w z p r l e c : ℕ) : Prop extends Basics b u a w l e where
  rule : r=2 ∨ r=3
  supply : OrderedD b a w z p r → ∃ f : ℕ → ℕ,
    (∑ t ∈ range (w+1),DoubleCut.incrementC a w z p r b u (2*r) t*f t)≤c ∧
      ∀ t≤w,Mixed b u a w l e u t (f t)

theorem cardD (h : pageMix b 6 a w l e i x xs=true)
    (hf₁ : fitD a w z p=true) (hf₂ : fitD (a-b) (w-6) (z-2) (p-r)=true)
    (hr : r=2 ∨ r=3) (hs : (planD b a w z p r cuts).full w 0 i x xs=some c) :
    CardD b 6 a w z p r l e c := by
  obtain ⟨ha,hc⟩ := page_basic h
  exact ⟨ha,hr,fun ho => ⟨bdr 6 6 i x xs,bankD (fitD_sound hf₁) hr (fitD_sound hf₂) hs ho,
    fun t ht => bdr_mix ha.positive le_rfl ht hc⟩⟩

def MixedLin (b u a w l e t r : ℕ) :=
  ∃ (k:ℕ) (y:ℚ), 3*t<4*(k+1) ∧ y<r+1 ∧ (Offer b u a w l e k y ∨ OfferF b u a w l e k y)

structure CardM (b u a w l e c : ℕ) : Prop extends Basics b u a w l e where
  supply : ∃ r : ℕ → ℕ,
    (∑ t ∈ range (w+1),incrementLin a w b u 3 t*r t)≤c ∧
      ∀ t≤w,MixedLin b u a w l e t (r t)

theorem cardM (h : pageMix b 6 a w l e i x xs=true)
    (hs : rowSeries (LinearRows.simple a w b 6 3) (2*w/3) 5 9 0 i x xs≤c) :
    CardM b 6 a w l e c := by
  obtain ⟨ha,hc⟩ := page_basic h
  refine ⟨ha,bdr 5 9 i x xs,?_,?_⟩
  · rw [←cropRow,LinearRows.simple_eq ha.large ha.residual,
      rowSeries_eq _ (by decide) (Nat.zero_le _),←range_eq_Ico] at hs
    simp_rw [LinearRows.count_eq ha.large ha.residual]
    exact hs
  intro t ht
  have hk : 3*t/4≤6*w/(6*radius 6) := by rw [show 6*radius 6=6 by decide];omega
  obtain ⟨s,y,hs,hy,hO⟩ := march_mix ha.positive hk hc
  rw [bdr,show 6*radius 5=12 by decide,show 9*t/12=3*t/4 by omega]
  exact ⟨s,y,by omega,hy,hO⟩

end Pine71.Swell
end
end BevelCards
end UnitMixedTotal

section UnitBevelSelectB
set_option autoImplicit false
set_option linter.unusedSectionVars false

section
/-! Every interpolated polynomial must exhaust the regular sample budget. -/
set_option maxHeartbeats 950000
set_option maxRecDepth 14000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Pine71.Swell
open Deck
open Gauge
open Pool
open Finset Module
open scoped Classical Pointwise

variable {E Φ : Type} [Field E] [Field Φ] [Algebra E Φ]
  {S T U V W A B : Submodule E Φ} {f g h : Polynomial Φ}
  {a b c d e i j k l m n p q r s t : ℕ}
  {x y z : Φ}

variable {v : Scale Φ} {q₀ q₁ μ η α β γ ω τ κ r₀ : ℚ} {δ : Derivation ℤ Φ Φ}

open MvPolynomial Koala73.Geometry
local notation "Coord" => Fin 4
variable {φ : MvPolynomial Coord E →ₐ[E] Φ} {u : Coord → E}
  {P Q H : MvPolynomial Coord E}
  {D : Derivation ℤ (MvPolynomial Coord E) (MvPolynomial Coord E)}

variable {w₁ w₂ : Coord → ℕ} {w w' : ℕ} {B₀ : Box Coord}

open Koala73.Protocol
open Layers Census

variable {ι : Coord} {ν : Coord →₀ ℕ}

variable {d₀ : Derivation ℤ E E} {D₀ δ₀ η₀ : Derivation ℤ Φ Φ}

variable {family : Family} {J : K → Coord → E} {I₀ : Finset K} {ξ : K →+* E}
    {B₁ : Box Coord} {u₀ : E} {b₀ u₁ : ℕ} {r₁ : Rate} {basis : family.Basis}

open Tests
variable {k₀ : Type} [Field k₀] [Algebra (Polynomial k₀) E]
  [IsFractionRing (Polynomial k₀) E] [Infinite E] [CharP E 2130706433]
local notation "toE" => MvPolynomial.map (σ:=Coord) (algebraMap (Polynomial k₀) E)

theorem selectBF (hh : Full family J H b u₁ I₀) (g : Concrete k₀ family J)
    (hn : income b u₁<I₀.card) (hx : floorCash u₁≤cash b u₁)
    (hp : core b u₁) (hr : ShortEq k₀ H)
    (hm : u₁=5→ pderiv 2 (pderiv 3 H)≠0)
    (hφ : Banner.principal φ H) (hf : Fractions φ.toRingHom)
    (ρ : K→+*k₀) (h₀ : h≠0) (hroof : h∈Banner.roof φ l a w (n+1))
    (hsmall : b*a<2130706433) (hl : l<4000000)
    (hμ : 0<μ) (hk₀ : 0<k) (hk : (k:ℚ)<τ) (hτ : τ≤l)
    (hu : Banner.width H*n<6*radius u₁*(k+1))
    (hslant : ∀z∈clearSet H J I₀,slanted φ (J z) μ τ (algebraMap E Φ (lifted E (ρ z))) h) :
    1000000*((cash b u₁:ℚ)+4) < sharpened l k μ τ (price b u₁ a w)
      (price b u₁ (b-1) (u₁-2)) := by
  let _ : CharP Φ 2130706433 := charP_of_injective_ringHom (algebraMap E Φ).injective _
  have hsep : φ (pderiv 3 H)≠0 := fun he =>
    partial_out hh.derivative (Ideal.mem_span_singleton.mpr ((hφ _).mp he))
  obtain ⟨δ,hd⟩ := has_shift hφ hf g.d
  obtain ⟨B,v,hB,hSet⟩ := regular hh g hn hx hp hr hφ hf
  have hv : Plane.Multiplicity φ δ (radius u₁) := by
    unfold radius
    split
    · subst u₁
      exact Plane.mixed_multiplicity hφ hf hsep hd hSet.model.law (hm rfl)
    · exact Plane.single φ δ
  have hb : H.totalDegree<2130706433 := hh.degree.le.trans_lt (hh.small.trans_lt (by decide))
  rw [←hh.degree] at hsmall
  have hguard := Plane.guarded hφ hf hsep hd hb hsmall hv hu h₀ hroof
  obtain ⟨_,_,hu₀,_,_,_,hs,ht,_⟩ := bounds hp
  let ζ : K →+* E := (lifted E).comp ρ
  have hz : ∀ z,g.d (ζ z)=0 := fun _ => g.properties.deriv.constant _
  have hsum := hSet.facet hf hd ζ.injective hz
    (fun z he => g.jets.aligned z (hh.inside (mem_filter.mp he).1))
    le_rfl (show u₁-3+1 ≤ u₁-2 by omega) h₀ hroof (hl.trans (by decide)) hμ hk₀ hk hτ hguard
    hslant
  rw [hB.price_eq,hB.price_eq] at hsum
  exact lt_of_lt_of_le (clear_price hh g hn hx).1 hsum

theorem rejectB (hh : Full family J H b u₁ I₀) (g : Concrete k₀ family J)
    (hn : income b u₁<I₀.card) (hp : core b u₁) (hr : ShortEq k₀ H)
    (hm : u₁=5→ pderiv 2 (pderiv 3 H)≠0)
    (hφ : Banner.principal φ H) (hf : Fractions φ.toRingHom)
    (ρ : K→+*k₀) (h₀ : h≠0) (hroof : h∈Banner.roof φ l a w (n+1))
    (page : Basics b u₁ a w l e)
    (hs : Mixed b u₁ a w l e (Banner.width H) n r)
    (hd : d≤1031) (he : e≤m)
    (ht : ∀z∈clearSet H J I₀,∀ i j : ℕ,47234*j+d*i≤r → hazard u₁*j≤m →
      h∈Sprig.touch φ (J z) (algebraMap E Φ (lifted E (ρ z))) i (j+1)) :
    False := by
  rcases hs with hs | hs
  · obtain ⟨k,y,hu,hy,ho⟩ := hs
    obtain ⟨κ,μ,τ,hκ,hμ,hk,hτ,ha,hb,hc,hcost⟩ := ho.slope page.positive
    refine (hcost.toll hp page.bound hμ hk).not_gt
      (select hh g hn page.floor hp hr hm hφ hf ρ h₀ hroof page.small page.bound
        hμ hk hτ hu ?_)
    intro z hz i j hij
    have h₁ : 0<κ := lt_of_lt_of_le (by norm_num) hκ
    have h₂ : (d:ℚ)≤κ*μ := by rw [←ha];exact_mod_cast hd
    have h₃ : κ*(μ*τ)<r+1 := hb.trans_lt hy
    have h₄ : hazard u₁*(μ*τ)≤m := hc.trans (Nat.cast_le.mpr he)
    obtain ⟨h₅,h₆⟩ := Gauge.slant_index h₁ (by exact_mod_cast hκ : (47234:ℕ)≤κ)
      h₂ hμ.le h₃ h₄ hij
    exact ht z hz i j h₅ h₆
  · obtain ⟨k,y,hu,hy,ho⟩ := hs
    obtain ⟨κ,μ,τ,hκ,hμ,hk,hτ,ha,hb,hc,hcost⟩ := ho.slope page.positive
    have hk₀ : 0<k := by exact_mod_cast ho.step
    refine (hcost.toll hp page.bound hμ hk₀ hk).not_gt
      (selectBF hh g hn page.floor hp hr hm hφ hf ρ h₀ hroof page.small page.bound
        hμ hk₀ hk hτ hu ?_)
    intro z hz i j hij
    have h₁ : 0<κ := lt_of_lt_of_le (by norm_num) hκ
    have h₂ : (d:ℚ)≤κ*μ := by rw [←ha];exact_mod_cast hd
    have h₃ : κ*(μ*τ)<r+1 := hb.trans_lt hy
    have h₄ : hazard u₁*(μ*τ)≤m := hc.trans (Nat.cast_le.mpr he)
    obtain ⟨h₅,h₆⟩ := Gauge.slant_index h₁ (by exact_mod_cast hκ : (47234:ℕ)≤κ)
      h₂ hμ.le h₃ h₄ hij
    exact ht z hz i j h₅ h₆


end Pine71.Swell
end
end
end UnitBevelSelectB

section UnitBevelSelectD
set_option autoImplicit false
set_option linter.unusedSectionVars false

section
/-! Every interpolated polynomial must exhaust the regular sample budget. -/
set_option maxHeartbeats 950000
set_option maxRecDepth 14000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Pine71.Swell
open Deck
open Gauge
open Pool
open Finset Module
open scoped Classical Pointwise

variable {E Φ : Type} [Field E] [Field Φ] [Algebra E Φ]
  {S T U V W A B : Submodule E Φ} {f g h : Polynomial Φ}
  {a b c d e i j k l m n p q r s t : ℕ}
  {x y z : Φ}

variable {v : Scale Φ} {q₀ q₁ μ η α β γ ω τ κ r₀ : ℚ} {δ : Derivation ℤ Φ Φ}

open MvPolynomial Koala73.Geometry
local notation "Coord" => Fin 4
variable {φ : MvPolynomial Coord E →ₐ[E] Φ} {u : Coord → E}
  {P Q H : MvPolynomial Coord E}
  {D : Derivation ℤ (MvPolynomial Coord E) (MvPolynomial Coord E)}

variable {w₁ w₂ : Coord → ℕ} {w w' : ℕ} {B₀ : Box Coord}

open Koala73.Protocol
open Layers Census

variable {ι : Coord} {ν : Coord →₀ ℕ}

variable {d₀ : Derivation ℤ E E} {D₀ δ₀ η₀ : Derivation ℤ Φ Φ}

variable {family : Family} {J : K → Coord → E} {I₀ : Finset K} {ξ : K →+* E}
    {B₁ : Box Coord} {u₀ : E} {b₀ u₁ : ℕ} {r₁ : Rate} {basis : family.Basis}

open Tests
variable {k₀ : Type} [Field k₀] [Algebra (Polynomial k₀) E]
  [IsFractionRing (Polynomial k₀) E] [Infinite E] [CharP E 2130706433]
local notation "toE" => MvPolynomial.map (σ:=Coord) (algebraMap (Polynomial k₀) E)

theorem selectD {z₀ p₀ r₂ : ℕ} (hh : Full family J H b u₁ I₀) (g : Concrete k₀ family J)
    (hn : income b u₁<I₀.card) (hx : floorCash u₁≤cash b u₁)
    (hp : core b u₁) (hr : ShortEq k₀ H)
    (hφ : Banner.principal φ H) (hf : Fractions φ.toRingHom)
    (ρ : K→+*k₀) (h₀ : h≠0) (hroof : h∈DoubleCut.roofC φ l a w z₀ p₀ r₂ (n+1))
    (hM : r₂=2 ∨ r₂=3) (hW : DoubleCut.spanIndex r₂ H = 2*r₂) (h₆ : u₁=6)
    (hsmall : b*a<2130706433) (hl : l<4000000)
    (hμ : 0<μ) (hk : (k:ℚ)<τ) (hτ : τ≤l)
    (hu : u₁*n<6*radius u₁*(k+1))
    (hslant : ∀z∈clearSet H J I₀,slanted φ (J z) μ τ (algebraMap E Φ (lifted E (ρ z))) h) :
    1000000*((cash b u₁:ℚ)+4) < shared l k μ τ (price b u₁ a w)
      (price b u₁ (b-1) (u₁-2)) := by
  let _ : CharP Φ 2130706433 := charP_of_injective_ringHom (algebraMap E Φ).injective _
  have hsep : φ (pderiv 3 H)≠0 := fun he =>
    partial_out hh.derivative (Ideal.mem_span_singleton.mpr ((hφ _).mp he))
  obtain ⟨δ,hd⟩ := has_shift hφ hf g.d
  obtain ⟨B,v,hB,hSet⟩ := regular hh g hn hx hp hr hφ hf
  have hv : Plane.Multiplicity φ δ (radius u₁) := by
    rw [h₆]
    exact Plane.single φ δ
  have hb : H.totalDegree<2130706433 := hh.degree.le.trans_lt (hh.small.trans_lt (by decide))
  rw [←hh.degree] at hsmall
  have hu' : 6*n < 6*radius u₁*(k+1) := by simpa only [h₆] using hu
  have hguard := Plane.pair_guarded hφ hf hsep hd hb hsmall hv hu' h₀ hroof hM hW
  have hfull : h∈Banner.roof φ l a w (w+1) := by
    refine (Banner.palette_mono le_rfl (Submodule.map_mono ?_)) hroof
    intro F hF
    refine Banner.tail_mem.mpr fun x hx => ?_
    obtain ⟨h1,h2,_,_,_⟩ := DoubleCut.strip_memC.mp (DoubleCut.tail_memC.mp hF x hx)
    refine Banner.strip_mem.mpr ⟨h1,h2,?_⟩
    rw [Banner.tail_eq]
    rw [Contact.ord_eq] at h2
    omega
  obtain ⟨_,_,hu₀,_,_,_,hs,ht,_⟩ := bounds hp
  let ζ : K →+* E := (lifted E).comp ρ
  have hz : ∀ z,g.d (ζ z)=0 := fun _ => g.properties.deriv.constant _
  have hsum := hSet.combined hf hd ζ.injective hz
    (fun z he => g.jets.aligned z (hh.inside (mem_filter.mp he).1))
    le_rfl (show u₁-3+1 ≤ u₁-2 by omega) h₀ hfull (hl.trans (by decide)) hμ hk hτ hguard
    hslant
  rw [hB.price_eq,hB.price_eq] at hsum
  exact lt_of_lt_of_le (clear_price hh g hn hx).1 hsum

theorem selectDF {z₀ p₀ r₂ : ℕ} (hh : Full family J H b u₁ I₀) (g : Concrete k₀ family J)
    (hn : income b u₁<I₀.card) (hx : floorCash u₁≤cash b u₁)
    (hp : core b u₁) (hr : ShortEq k₀ H)
    (hφ : Banner.principal φ H) (hf : Fractions φ.toRingHom)
    (ρ : K→+*k₀) (h₀ : h≠0) (hroof : h∈DoubleCut.roofC φ l a w z₀ p₀ r₂ (n+1))
    (hM : r₂=2 ∨ r₂=3) (hW : DoubleCut.spanIndex r₂ H = 2*r₂) (h₆ : u₁=6)
    (hsmall : b*a<2130706433) (hl : l<4000000)
    (hμ : 0<μ) (hk₀ : 0<k) (hk : (k:ℚ)<τ) (hτ : τ≤l)
    (hu : u₁*n<6*radius u₁*(k+1))
    (hslant : ∀z∈clearSet H J I₀,slanted φ (J z) μ τ (algebraMap E Φ (lifted E (ρ z))) h) :
    1000000*((cash b u₁:ℚ)+4) < sharpened l k μ τ (price b u₁ a w)
      (price b u₁ (b-1) (u₁-2)) := by
  let _ : CharP Φ 2130706433 := charP_of_injective_ringHom (algebraMap E Φ).injective _
  have hsep : φ (pderiv 3 H)≠0 := fun he =>
    partial_out hh.derivative (Ideal.mem_span_singleton.mpr ((hφ _).mp he))
  obtain ⟨δ,hd⟩ := has_shift hφ hf g.d
  obtain ⟨B,v,hB,hSet⟩ := regular hh g hn hx hp hr hφ hf
  have hv : Plane.Multiplicity φ δ (radius u₁) := by
    rw [h₆]
    exact Plane.single φ δ
  have hb : H.totalDegree<2130706433 := hh.degree.le.trans_lt (hh.small.trans_lt (by decide))
  rw [←hh.degree] at hsmall
  have hu' : 6*n < 6*radius u₁*(k+1) := by simpa only [h₆] using hu
  have hguard := Plane.pair_guarded hφ hf hsep hd hb hsmall hv hu' h₀ hroof hM hW
  have hfull : h∈Banner.roof φ l a w (w+1) := by
    refine (Banner.palette_mono le_rfl (Submodule.map_mono ?_)) hroof
    intro F hF
    refine Banner.tail_mem.mpr fun x hx => ?_
    obtain ⟨h1,h2,_,_,_⟩ := DoubleCut.strip_memC.mp (DoubleCut.tail_memC.mp hF x hx)
    refine Banner.strip_mem.mpr ⟨h1,h2,?_⟩
    rw [Banner.tail_eq]
    rw [Contact.ord_eq] at h2
    omega
  obtain ⟨_,_,hu₀,_,_,_,hs,ht,_⟩ := bounds hp
  let ζ : K →+* E := (lifted E).comp ρ
  have hz : ∀ z,g.d (ζ z)=0 := fun _ => g.properties.deriv.constant _
  have hsum := hSet.facet hf hd ζ.injective hz
    (fun z he => g.jets.aligned z (hh.inside (mem_filter.mp he).1))
    le_rfl (show u₁-3+1 ≤ u₁-2 by omega) h₀ hfull (hl.trans (by decide)) hμ hk₀ hk hτ hguard
    hslant
  rw [hB.price_eq,hB.price_eq] at hsum
  exact lt_of_lt_of_le (clear_price hh g hn hx).1 hsum

theorem rejectD {z₀ p₀ r₂ : ℕ} (hh : Full family J H b u₁ I₀) (g : Concrete k₀ family J)
    (hn : income b u₁<I₀.card) (hp : core b u₁) (hr : ShortEq k₀ H)
    (hφ : Banner.principal φ H) (hf : Fractions φ.toRingHom)
    (ρ : K→+*k₀) (h₀ : h≠0) (hroof : h∈DoubleCut.roofC φ l a w z₀ p₀ r₂ (n+1))
    (hW : DoubleCut.spanIndex r₂ H = 2*r₂) (h₆ : u₁=6)
    (page : CardD b u₁ a w z₀ p₀ r₂ l e c)
    (hs : Mixed b u₁ a w l e u₁ n r)
    (hd : d≤1031) (he : e≤m)
    (ht : ∀z∈clearSet H J I₀,∀ i j : ℕ,47234*j+d*i≤r → hazard u₁*j≤m →
      h∈Sprig.touch φ (J z) (algebraMap E Φ (lifted E (ρ z))) i (j+1)) :
    False := by
  rcases hs with hs | hs
  · obtain ⟨k,y,hu,hy,ho⟩ := hs
    obtain ⟨κ,μ,τ,hκ,hμ,hk,hτ,ha,hb,hc,hcost⟩ := ho.slope page.positive
    refine (hcost.toll hp page.bound hμ hk).not_gt
      (selectD hh g hn page.floor hp hr hφ hf ρ h₀ hroof page.rule hW h₆ page.small page.bound
        hμ hk hτ hu ?_)
    intro z hz i j hij
    have h₁ : 0<κ := lt_of_lt_of_le (by norm_num) hκ
    have h₂ : (d:ℚ)≤κ*μ := by rw [←ha];exact_mod_cast hd
    have h₃ : κ*(μ*τ)<r+1 := hb.trans_lt hy
    have h₄ : hazard u₁*(μ*τ)≤m := hc.trans (Nat.cast_le.mpr he)
    obtain ⟨h₅,h₆⟩ := Gauge.slant_index h₁ (by exact_mod_cast hκ : (47234:ℕ)≤κ)
      h₂ hμ.le h₃ h₄ hij
    exact ht z hz i j h₅ h₆
  · obtain ⟨k,y,hu,hy,ho⟩ := hs
    obtain ⟨κ,μ,τ,hκ,hμ,hk,hτ,ha,hb,hc,hcost⟩ := ho.slope page.positive
    have hk₀ : 0<k := by exact_mod_cast ho.step
    refine (hcost.toll hp page.bound hμ hk₀ hk).not_gt
      (selectDF hh g hn page.floor hp hr hφ hf ρ h₀ hroof page.rule hW h₆ page.small page.bound
        hμ hk₀ hk hτ hu ?_)
    intro z hz i j hij
    have h₁ : 0<κ := lt_of_lt_of_le (by norm_num) hκ
    have h₂ : (d:ℚ)≤κ*μ := by rw [←ha];exact_mod_cast hd
    have h₃ : κ*(μ*τ)<r+1 := hb.trans_lt hy
    have h₄ : hazard u₁*(μ*τ)≤m := hc.trans (Nat.cast_le.mpr he)
    obtain ⟨h₅,h₆⟩ := Gauge.slant_index h₁ (by exact_mod_cast hκ : (47234:ℕ)≤κ)
      h₂ hμ.le h₃ h₄ hij
    exact ht z hz i j h₅ h₆


end Pine71.Swell
end
end
end UnitBevelSelectD

section UnitNewton107
set_option autoImplicit false
set_option maxHeartbeats 12000000
set_option maxRecDepth 24000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Pine71.Swell
open Finset Polynomial
variable {a b c d e h i j k l m n p q r s t u v w x y z : ℕ}
variable {f g : ℕ → ℤ}

/-- A polynomial description is required only on the indicated finite progression. -/
def SeriesFit (n d : ℕ) (f : ℕ → ℤ) : Prop :=
  ∃ P : Polynomial ℤ, P.natDegree ≤ d ∧ ∀ k<n, f k = P.eval (k:ℤ)

theorem fixed (x : ℤ) : SeriesFit n 0 (fun _ => x) :=
  ⟨C x, by simp, fun k _ => by simp⟩

theorem LinearOn.fits {v : ℕ → ℕ} (hv : LinearOn n v) :
    SeriesFit n 1 (fun i => (v i : ℤ)) := by
  obtain ⟨a,b,hv⟩ := hv
  refine ⟨C a+C b*Polynomial.X,(natDegree_add_le _ _).trans (max_le (by simp)
    (natDegree_mul_le.trans (by simp))),fun i hi => ?_⟩
  dsimp only; simp only [hv i hi,eval_add,eval_mul,eval_C,eval_X]

theorem SeriesFit.add (h : SeriesFit n a f) (j : SeriesFit n b g) : SeriesFit n (max a b) (fun i => f i+g i) := by
  obtain ⟨p,hp,ep⟩ := h
  obtain ⟨q,hq,eq⟩ := j
  exact ⟨p+q,(natDegree_add_le _ _).trans (max_le_max hp hq),
    fun i hi => by dsimp only;rw [ep i hi,eq i hi,eval_add]⟩
theorem SeriesFit.sub (h : SeriesFit n a f) (j : SeriesFit n b g) : SeriesFit n (max a b) (fun i => f i-g i) := by
  obtain ⟨p,hp,ep⟩ := h
  obtain ⟨q,hq,eq⟩ := j
  exact ⟨p-q,(natDegree_sub_le _ _).trans (max_le_max hp hq),
    fun i hi => by dsimp only;rw [ep i hi,eq i hi,eval_sub]⟩
theorem SeriesFit.mul (h : SeriesFit n a f) (j : SeriesFit n b g) : SeriesFit n (a+b) (fun i => f i*g i) := by
  obtain ⟨p,hp,ep⟩ := h
  obtain ⟨q,hq,eq⟩ := j
  exact ⟨p*q,natDegree_mul_le.trans (Nat.add_le_add hp hq),
    fun i hi => by dsimp only;rw [ep i hi,eq i hi,eval_mul]⟩
theorem SeriesFit.sq (h : SeriesFit n a f) : SeriesFit n (a+a) (fun i => f i^2) := by
  simpa only [pow_two] using h.mul h
theorem SeriesFit.congr (h : SeriesFit n a f) (he : ∀ k<n, g k=f k) : SeriesFit n a g := by
  obtain ⟨p,hp,ep⟩ := h
  exact ⟨p,hp,fun k hk => (he k hk).trans (ep k hk)⟩

theorem SeriesFit.cubic (h : SeriesFit n 3 f) : Cubic n f := by
  obtain ⟨p,hp,ep⟩ := h
  refine ⟨p.coeff 0,p.coeff 1,p.coeff 2,p.coeff 3,fun k hk => ?_⟩
  rw [ep k hk,eval_eq_sum_range' (show p.natDegree<4 from Nat.lt_succ_of_le hp)]
  simp [sum_range_succ]

def newton6 (n a b c d e f : ℤ) :=
  6*newtonSum n a b c d e +
    n*(n-1)*(n-2)*(n-3)*(n-4)*(n-5)*(f-5*e+10*d-10*c+5*b-a)
def sample6 (f : ℕ → ℤ) (n : ℕ) :=
  newton6 n (f 0) (f 1) (f 2) (f 3) (f 4) (f 5)

theorem sum6 (a b c d e x : ℤ) (n : ℕ) :
    let g := fun k : ℕ => a+b*(k:ℤ)+c*(k:ℤ)^2+d*(k:ℤ)^3+e*(k:ℤ)^4+x*(k:ℤ)^5
    720*(∑ k ∈ range n,g k) = sample6 g n := by
  dsimp only
  induction n with
  | zero => simp [sample6,newton6,newtonSum]
  | succ n ih =>
    rw [sum_range_succ,mul_add,ih]
    unfold sample6 newton6 newtonSum
    push_cast
    ring

theorem sample6_eq (hf : SeriesFit n 5 f) :
    720*(∑ k ∈ range n,f k) = sample6 f n := by
  by_cases h : n≤5
  · interval_cases n <;> simp only [sum_range_succ,sum_range_zero,sample6,newton6,newtonSum] <;> push_cast <;> ring
  obtain ⟨p,hp,ep⟩ := hf
  let g := fun k : ℕ => p.coeff 0+p.coeff 1*(k:ℤ)+p.coeff 2*(k:ℤ)^2+
    p.coeff 3*(k:ℤ)^3+p.coeff 4*(k:ℤ)^4+p.coeff 5*(k:ℤ)^5
  have he (k : ℕ) (hk : k<n) : f k=g k := by
    rw [ep k hk,eval_eq_sum_range' (show p.natDegree<6 from Nat.lt_succ_of_le hp)]
    simp [sum_range_succ,g]
  rw [sum_congr rfl (fun k hk => he k (mem_range.mp hk))]
  unfold sample6
  rw [he 0 (by omega),he 1 (by omega),he 2 (by omega),he 3 (by omega),he 4 (by omega),he 5 (by omega)]
  exact sum6 _ _ _ _ _ _ n

def fifthPanel (f : ℕ → ℤ) (i j : ℕ) :=
  iSum (fun r => sample6 (fun k => f (i+r+2*k)) (many (j-i) 2 r)) 2

theorem fifthPanel_eq (h : ∀ r<2, SeriesFit (many (j-i) 2 r) 5 (fun k => f (i+r+2*k))) :
    fifthPanel f i j = 720*(∑ t ∈ Ico i j,f t) := by
  rw [sum_Ico_eq_sum_range,residue_sum _ (by decide : 0<2),mul_sum,fifthPanel,iSum_eq]
  refine sum_congr rfl fun r hr => ?_
  simp_rw [←add_assoc i r]
  exact (sample6_eq (h r (mem_range.mp hr))).symm
end Pine71.Swell
end
end UnitNewton107

section UnitOrdinaryGrid
set_option autoImplicit false

section OrdinaryGrid
set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option maxRecDepth 20000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Pine71.Swell
open Finset Contact Biv Koala73.Geometry.HalyardP16
open scoped Classical
variable {a b c d e h i j k l m n p q r s t u v w x y z : ℕ}

/-- Clear the denominator in the ordinary volume before summing its row progression. -/
def plainEval (a w q t : ℕ) : ℤ :=
  if q ≤ t then
    let z := t-q
    ↑(3*((w+1-z)*num z*(2*a+1+z%2+num z-w)))
  else 0

theorem plainEval_eq (ha : w≤a) (q t : ℕ) :
    plainEval a w q t = 6*((Banner.row a w q t).card:ℤ) := by
  rw [slices,plainEval]
  split
  · rw [tail_sum]
    have he (t : ℕ) :
        2*(∑ i ∈ range (num t),∑ j ∈ range (w+1-t),(a+1-(j+second t i+third t i))) =
          (w+1-t)*(num t)*(2*a+1+t%2+num t-w) := by
      rw [mul_sum,sum_congr rfl (fun i hi => cross ha (mem_range.mp hi)),←mul_sum,ascending,
        mul_assoc,show 2*a+1+t%2-w+num t=2*a+1+t%2+num t-w by omega]
    dsimp only
    rw [←he]
    push_cast
    ring
  simp

def ordinarySlice (w q i j : ℕ) := decide (j ≤ q ∨ q + w < i ∨ (q ≤ i ∧ j ≤ q+w+1))

theorem ordinary_eval_series (ha : w≤a) (hc : ordinarySlice w q i j=true) :
    Series (plainEval a w q) 6 i j := by
  intro r hr
  have reach (k : ℕ) (hk : k < many (j-i) 6 r) : i+r+6*k<j := by
    have := (within (by decide : 0<6) hr).mp hk
    omega
  rw [ordinarySlice,decide_eq_true_eq] at hc
  rcases hc with h|h|⟨hi,hj⟩
  · refine Cubic.zero fun k hk => ?_
    have := reach k hk
    simp [plainEval,show ¬ q ≤ i+r+6*k by omega]
  · refine Cubic.zero fun k hk => ?_
    simp [plainEval,show q ≤ i+r+6*k by omega,show w+1-(i+r+6*k-q)=0 by omega]
  let z := i+r-q
  let A : ℤ := ↑(w+1-z)
  let B : ℤ := ↑(num z)
  let C : ℤ := ↑(2*a+1+z%2+num z-w)
  refine ⟨3*A*B*C,3*(A*(B+C)-6*B*C),3*(A-6*(B+C)),-18,?_⟩
  intro k hk
  have ht := reach k hk
  have hz : i+r+6*k-q=z+6*k := by unfold z;omega
  have hm : num (z+6*k)=num z+k := by unfold num;omega
  have hw : (↑(w+1-(z+6*k)):ℤ)=A-6*k := by unfold A z;omega
  have ht' : (↑(2*a+1+(z+6*k)%2+num (z+6*k)-w):ℤ)=C+k := by
    rw [hm]
    unfold C
    omega
  simp only [plainEval,ite_eq_left (by omega : q ≤ i+r+6*k),hz,Nat.cast_mul,hw,ht']
  rw [hm,Nat.cast_add]
  unfold B
  ring

theorem shift_order (hb : b ≤ a) (hu : u ≤ w) (hq : q ≤ u)
    (h : ∃ c d : ℕ, 2*c+3*d=q ∧ c+d ≤ b) (t : ℕ) :
    (Banner.row (a-b) (w-u) q t).card ≤ (Banner.row a w 0 t).card := by
  obtain ⟨c,d,he,hd⟩ := h
  let y : Shape := Finsupp.single 2 c + Finsupp.single 3 d
  refine card_le_card_of_injOn (fun x => x+y) ?_ (fun x _ x' _ he => add_right_cancel he)
  intro x hx
  change x ∈ Banner.row (a-b) (w-u) q t at hx
  rw [Banner.row,mem_filter,entry,ord_eq,deg_eq,Banner.tail_eq] at hx
  change x+y ∈ Banner.row a w 0 t
  rw [Banner.row,mem_filter,entry,ord_eq,deg_eq,Banner.tail_eq]
  simp only [y,Finsupp.add_apply,Finsupp.single_apply]
  norm_num at *
  omega

def plainN (a w q t : ℕ) : ℕ :=
  if Nat.ble q t then
    let z := Nat.sub t q
    let k := Nat.mod z 2
    let n := Nat.div (Nat.sub (Nat.add z 6) (Nat.mul 3 k)) 6
    Nat.mul 3 (Nat.mul (Nat.mul (Nat.sub (Nat.add w 1) z) n)
      (Nat.sub (Nat.add (Nat.add (Nat.add (Nat.mul 2 a) 1) k) n) w))
  else 0

private theorem subN_eq (a b : ℕ) : Nat.sub a b = a-b := rfl
private theorem addN_eq (a b : ℕ) : Nat.add a b = a+b := rfl

theorem plainN_eq (a w q t : ℕ) : plainEval a w q t = (plainN a w q t : ℤ) := by
  unfold plainN plainEval
  simp only [Nat.ble_eq]
  split <;> rfl

def ordinaryPlan (a w b u q : ℕ) : RowPlan where
  eval := fun t => plainEval a w 0 t - plainEval (a-b) (w-u) q t
  natRow := fun t => Nat.sub (plainN a w 0 t) (plainN (a-b) (w-u) q t)
  natRow_eq := by intro t; rw [subN_eq,plainN_eq,plainN_eq]; omega
  stride := 6
  valid := fun i j => ordinarySlice w 0 i j && ordinarySlice (w-u) q i j
  breaks := [q,w-u+q+1]

theorem ordinaryPlan_sound (ha : w ≤ a) (ht : w-u ≤ a-b) (hb : b ≤ a) (hu : u ≤ w)
    (hq : q ≤ u) (h : ∃ c d : ℕ,2*c+3*d=q ∧ c+d ≤ b) :
    (ordinaryPlan a w b u q).Sound (Banner.increment a w b u q) := by
  refine ⟨by exact Nat.succ_pos 5,?_,?_⟩
  · intro t
    simp only [ordinaryPlan,plainEval_eq ha,plainEval_eq ht,Banner.increment,
      Nat.cast_sub (shift_order hb hu hq h t),mul_sub]
  intro i j hh
  simp only [ordinaryPlan,Bool.and_eq_true] at hh ⊢
  exact (ordinary_eval_series ha hh.1).sub (ordinary_eval_series ht hh.2)

end Pine71.Swell
end
end OrdinaryGrid

section ScaledMarch
set_option autoImplicit false
set_option maxHeartbeats 1600000
set_option maxRecDepth 24000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Pine71.Swell
open Finset
open scoped Classical
variable {a b c d e h i j k l m n p q r s t u v w x y z : ℕ}
namespace RowPlan
variable {P : RowPlan} {g : ℕ → ℕ} {xs : List Node}

def ramp (P : RowPlan) (s t q d i x j y : ℕ) :=
  let a := min t (max s ((i*d+q-1)/q))
  let den := (j-i)*d
  let b := y-x
  add (P.constantSum s a x) (P.splitSum t ((x:ℤ)*den-(i:ℤ)*d*b) (q*b) den a P.breaks)

theorem threshold (hq : 0<q) (hd : 0<d) :
    (i*d+q-1)/q ≤ k ↔ i ≤ q*k/d := by
  rw [Nat.le_div_iff_mul_le hd,←Nat.lt_succ_iff,Nat.div_lt_iff_lt_mul hq,
    Nat.succ_mul,Nat.mul_comm k q]
  omega

theorem ramp_sound (h : P.Sound g) (hs : s≤t) (hi : i<j) (hq : 0<q) (hd : 0<d)
    (hh : P.ramp s t q d i x j y=some c) :
    (∑ k ∈ Ico s t,g k*(x+(q*k/d-i)*(y-x)/(j-i))) ≤ c := by
  let a := min t (max s ((i*d+q-1)/q))
  obtain ⟨m,n,hm,hn,rfl⟩ := add_some hh
  have ha : s≤a := le_min hs (le_max_left ..)
  have ht : a≤t := min_le_left ..
  rw [←sum_Ico_consecutive _ ha ht]
  refine add_le_add ?_ (split_sound h (Nat.mul_pos (Nat.sub_pos_of_lt hi) hd) hn ?_)
  · refine le_trans (le_of_eq ?_) (constant_sound h hm)
    refine sum_congr rfl fun k hk => ?_
    rw [mem_Ico] at hk
    have hh : ¬i≤q*k/d := by
      rw [←threshold hq hd]
      try dsimp only [a] at hk
      omega
    simp [show q*k/d-i=0 by omega]
  intro k hk
  rw [mem_Ico] at hk
  have hi' : i≤q*k/d := by rw [←threshold hq hd];dsimp only [a] at hk;omega
  have hb : (↑((q*k/d-i)*(y-x)/(j-i)):ℤ)*↑(j-i) ≤ (↑(q*k/d-i):ℤ)*↑(y-x) := by
    exact_mod_cast Nat.div_mul_le_self ((q*k/d-i)*(y-x)) (j-i)
  have hc : (↑(q*k/d):ℤ)*d ≤ ↑q*k := by exact_mod_cast Nat.div_mul_le_self (q*k) d
  rw [Nat.cast_sub hi'] at hb
  rw [Nat.cast_add,Nat.cast_mul]
  have h₁ := mul_le_mul_of_nonneg_right hb (Nat.cast_nonneg (α:=ℤ) d)
  have h₂ := mul_le_mul_of_nonneg_right hc (Nat.cast_nonneg (α:=ℤ) (y-x))
  linear_combination h₁ + h₂

def scaled (P : RowPlan) (w u q s i x : ℕ) : List Node → Option ℕ
  | [] => P.constantSum s (w+1) x
  | ⟨j,y⟩::xs =>
    let r := max s (stop w u q j)
    if i<j then add (P.ramp s r q (6*radius u) i x j y) (P.scaled w u q r j y xs) else none

theorem scaled_sound (h : P.Sound g) (hs : s≤w+1) (hq : 0<q)
    (hh : P.scaled w u q s i x xs=some c) :
    (∑ k ∈ Ico s (w+1),g k*bdr u q i x xs k) ≤ c := by
  induction xs generalizing c s i x with
  | nil =>
    simp only [bdr,march]
    exact constant_sound h hh
  | cons p xs ih =>
    rcases p with ⟨j,y⟩
    rw [scaled] at hh
    split at hh
    · rename_i hi
      let r := max s (stop w u q j)
      obtain ⟨m,n,hm,hn,rfl⟩ := add_some hh
      have ha : s≤r := le_max_left ..
      have ht : r≤w+1 := max_le hs (min_le_left ..)
      have hd : 0<6*radius u := by unfold radius;split <;> decide
      rw [←sum_Ico_consecutive _ ha ht]
      refine add_le_add (le_trans (le_of_eq ?_) (ramp_sound h ha hi hq hd hm)) (le_trans (le_of_eq ?_) (ih ht hn))
      · refine sum_congr rfl fun k hk => ?_
        rw [mem_Ico] at hk
        have ht' := (stop_iff (j:=j) (u:=u) hq (hk.2.trans_le ht)).mp (by dsimp only [r] at hk; omega)
        rw [bdr,march,ite_eq_left ht']
      refine sum_congr rfl fun k hk => ?_
      rw [mem_Ico] at hk
      have ht' := mt (stop_iff (j:=j) (u:=u) hq hk.2).mpr (by dsimp only [r] at hk; omega)
      rw [bdr,march,ite_eq_right ht',bdr]
    contradiction

end RowPlan
end Pine71.Swell
end
end ScaledMarch
section DegreeScaled
set_option autoImplicit false
set_option maxHeartbeats 2000000
noncomputable section
namespace Pine71.Swell
open Finset
variable {a b c e i j l q u w x : ℕ} {P : RowPlan} {g : ℕ → ℕ}
  {good : ℕ → ℕ → ℕ → Prop}

def bandSum (P : RowPlan) (w u q stop : ℕ) : ℕ → List LabelChain → Option ℕ
  | lo, [] => if lo=stop then some 0 else none
  | lo, p::ps =>
    if lo≤p.j ∧ p.j<stop then
      match P.scaled w u q 0 p.i p.x p.xs with
      | none => none
      | some v => RowPlan.add (some ((p.j+1-lo)*v)) (bandSum P w u q stop (p.j+1) ps)
    else none

def bandsCheck (P : RowPlan) (w u q l c : ℕ) (bands : List LabelChain) :=
  match bandSum P w u q (l+1) 0 bands with
  | none => false
  | some v => decide (v ≤ (l+1)*c)

variable {bands : List LabelChain}

theorem bandSum_sound {lo stop : ℕ}
    (h : P.Sound g) (hq : 0<q)
    (valid : ∀ p ∈ bands, ∀ t≤w, good t p.j (p.rate u q t))
    (hc : bandSum P w u q stop lo bands=some c) :
    ∃ r : ℕ → ℕ, (∑ t ∈ range (w+1), g t * r t) ≤ c ∧
      ∀ t≤w, Bands (good t) lo stop (r t) := by
  induction bands generalizing lo c with
  | nil =>
    simp only [bandSum] at hc
    split at hc
    · rename_i he
      subst lo
      exact ⟨fun _ => 0, by simp, fun _ _ => Bands.nil _⟩
    contradiction
  | cons p ps ih =>
    rw [bandSum] at hc
    split at hc
    · rename_i bounds
      split at hc
      · contradiction
      rename_i v hv
      obtain ⟨k,m,hk,hm,rfl⟩ := RowPlan.add_some hc
      cases hk
      obtain ⟨r,hr,hs⟩ := ih (fun z hz => valid z (List.mem_cons_of_mem p hz)) hm
      have hh := RowPlan.scaled_sound h (Nat.zero_le _) hq hv
      rw [← range_eq_Ico] at hh
      refine ⟨fun t => (p.j+1-lo)*p.rate u q t + r t, ?_,
        fun t ht => Bands.cons bounds.1 bounds.2 (valid p (by simp) t ht) (hs t ht)⟩
      simpa only [mul_add, sum_add_distrib, mul_sum, LabelChain.rate,
        mul_left_comm (g _) (p.j+1-lo)] using
        add_le_add (Nat.mul_le_mul_left (p.j+1-lo) hh) hr
    contradiction

theorem bands_sound (h : P.Sound g) (hq : 0<q)
    (valid : ∀ p ∈ bands, ∀ t≤w, good t p.j (p.rate u q t))
    (hc : bandsCheck P w u q l c bands=true) :
    ∃ r : ℕ → ℕ, (∑ t ∈ range (w+1), g t * r t) ≤ (l+1)*c ∧
      ∀ t≤w, Bands (good t) 0 (l+1) (r t) := by
  unfold bandsCheck at hc
  split at hc
  · contradiction
  rename_i v hv
  obtain ⟨r,hr,hs⟩ := bandSum_sound h hq valid hv
  exact ⟨r,hr.trans (of_decide_eq_true hc),hs⟩

end Pine71.Swell
end
end DegreeScaled




section OrdinaryBank
set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option maxRecDepth 24000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Pine71.Swell
open Finset Banner
open scoped Classical
variable {a b c d e h i j k l m n p q r s t u v w x y z : ℕ} {xs : List Node}

def plainCheck (a w b u q i x c : ℕ) (xs : List Node) :=
  match (ordinaryPlan a w b u q).scaled w u q 0 i x xs with
  | none => false
  | some v => decide (v ≤ c)

theorem plain_bound (ha : w ≤ a) (ht : w-u ≤ a-b) (hb : b ≤ a) (hu : u ≤ w)
    (hq : 0<q) (hq' : q ≤ u) (he : ∃ c d : ℕ, 2*c+3*d=q ∧ c+d ≤ b)
    (hok : plainCheck a w b u q i x c xs=true) :
    rowSeries (count a w b u q) w u q 0 i x xs ≤ c := by
  unfold plainCheck at hok
  split at hok
  · contradiction
  rename_i z hz
  rw [decide_eq_true_eq] at hok
  rw [rowSeries_eq _ hq (Nat.zero_le _)]
  have hs := RowPlan.scaled_sound (ordinaryPlan_sound ha ht hb hu hq' he) (Nat.zero_le _) hq hz
  simp_rw [count_eq ha ht] at hs
  exact hs.trans hok

theorem plainCard (hp : pageMix b u a w l e i x xs=true) (hb : b ≤ a) (hu : u ≤ w)
    (hs : 2 ≤ start u) (hd : u ≤ 3*b)
    (hc : ∀ q, start u ≤ q → q ≤ u → plainCheck a w b u q i x c xs=true) :
    Card b u a w l e c := by
  have hp' := hp
  simp only [pageMix,Bool.and_eq_true,decide_eq_true_eq] at hp'
  obtain ⟨⟨_,_,_,_,_,ha,ht⟩,_⟩ := hp'
  refine card hp ?_
  intro q hq hk
  refine plain_bound ha ht hb hu (by omega) hk ?_ (hc q hq hk)
  rcases (show q%3=0 ∨ q%3=1 ∨ q%3=2 by omega) with h|h|h
  · exact ⟨0,q/3,by omega⟩
  · exact ⟨2,q/3-1,by omega⟩
  exact ⟨1,q/3,by omega⟩


theorem plainCardBands {bands : List LabelChain}
    (hp : pageMixBands b u a w l e bands=true) (hb : b ≤ a) (hu : u ≤ w)
    (hs : 2 ≤ start u) (hd : u ≤ 3*b)
    (hc : ∀ q, start u ≤ q → q ≤ u → bandsCheck (ordinaryPlan a w b u q) w u q l c bands=true) :
    Card b u a w l e c := by
  obtain ⟨ha,hv⟩ := pageBands_basic hp
  refine ⟨ha,fun q hq hk => ?_⟩
  have he : ∃ i j : ℕ, 2*i+3*j=q ∧ i+j ≤ b := by
    rcases (show q%3=0 ∨ q%3=1 ∨ q%3=2 by omega) with h|h|h
    · exact ⟨0,q/3,by omega⟩
    · exact ⟨2,q/3-1,by omega⟩
    exact ⟨1,q/3,by omega⟩
  exact bands_sound (good:= fun t j r => Mixed b u a w j e q t r)
    (ordinaryPlan_sound ha.large ha.residual hb hu hk he) (by omega)
    (fun p h => hv p h q hk) (hc q hq hk)

end Pine71.Swell
end
end OrdinaryBank
end UnitOrdinaryGrid

section UnitRillCards
set_option autoImplicit false

/- Split the rill count at degree the shift in width and the last-coordinate cutoff.
Each remaining residue class modulo 6 is cubic, so the exact sum
against the affine upper bound uses only finitely many samples. -/
set_option maxHeartbeats 2400000
set_option maxRecDepth 22000
set_option backward.isDefEq.respectTransparency false

noncomputable section
namespace Pine71.Swell
open Finset Contact Biv Clipped Koala73.Geometry.HalyardP16
open scoped Classical
variable {a b u w z r l e c t q i j x : ℕ} {xs : List Node}

def rillEval (a w z q t : ℕ) : ℤ :=
  plainEval a w q t - plainEval (a-(z+1)) (w-3*(z+1)) (q+3*(z+1)) t

def rillSlice (w z q i j : ℕ) :=
  ordinarySlice w q i j && ordinarySlice (w-3*(z+1)) (q+3*(z+1)) i j

theorem rillEval_eq (h : Clipped.Fits a w z) (q t : ℕ) :
    rillEval a w z q t = 6*((rowC a w z q t).card : ℤ) := by
  rw [rillEval,plainEval_eq h.tall,plainEval_eq h.small,row_size h]
  push_cast
  ring

theorem rill_series (h : Clipped.Fits a w z) (hc : rillSlice w z q i j=true) :
    Series (rillEval a w z q) 6 i j := by
  rw [rillSlice,Bool.and_eq_true] at hc
  exact (ordinary_eval_series h.tall hc.1).sub (ordinary_eval_series h.small hc.2)

theorem shift_rill (hu : q ≤ u) (hr : 1 ≤ r) (hz : r ≤ z)
    (hd : u ≤ 2*b) (hu' : u ≤ w) (hb : b ≤ a) (hq : 3 ≤ q) (t : ℕ) :
    (rowC (a-b) (w-u) (z-r) q t).card ≤ (rowC a w z 0 t).card := by
  let y : Shape := Finsupp.single 2 (q/2-q%2) + Finsupp.single 3 (q%2)
  refine card_le_card_of_injOn (fun x => x+y) ?_ (fun _ _ _ _ he => add_right_cancel he)
  intro x hx
  change x ∈ rowC (a-b) (w-u) (z-r) q t at hx
  rw [rowC,mem_filter,Contact.entry,ord_eq,deg_eq,Banner.tail_eq] at hx
  change x+y ∈ rowC a w z 0 t
  rw [rowC,mem_filter,Contact.entry,ord_eq,deg_eq,Banner.tail_eq]
  simp only [y,Finsupp.add_apply,Finsupp.single_apply]
  norm_num at *
  omega

def rN (a w z b u r q t : ℕ) :=
  Nat.sub (Nat.add (plainN a w 0 t)
    (plainN (a-b-(z-r+1)) (w-u-3*(z-r+1)) (q+3*(z-r+1)) t))
    (Nat.add (plainN (a-(z+1)) (w-3*(z+1)) (3*(z+1)) t) (plainN (a-b) (w-u) q t))

def rillPlan (a w z b u r q : ℕ) : RowPlan where
  eval := fun t => rillEval a w z 0 t - rillEval (a-b) (w-u) (z-r) q t
  natRow := rN a w z b u r q
  natRow_eq := by
    intro t
    simp only [rN,rillEval,plainN_eq,zero_add,subN_eq,addN_eq]
    omega
  stride := 6
  valid := fun i j => rillSlice w z 0 i j && rillSlice (w-u) (z-r) q i j
  breaks := [q,min (3*(z+1)) (q+3*((z-r)+1)),max (3*(z+1)) (q+3*((z-r)+1)),w-u+q+1]

theorem rillPlan_sound (ha : Clipped.Fits a w z) (ht : Clipped.Fits (a-b) (w-u) (z-r))
    (hu : q ≤ u) (hr : 1 ≤ r) (hz : r ≤ z)
    (hd : u ≤ 2*b) (hu' : u ≤ w) (hb : b ≤ a) (hq : 3 ≤ q) :
    (rillPlan a w z b u r q).Sound (incrementR r a w z b u q) := by
  refine ⟨by exact Nat.succ_pos 5,?_,?_⟩
  · intro t
    have hc := shift_rill hu hr hz hd hu' hb hq t
    simp only [rillPlan,rillEval_eq ha,rillEval_eq ht,incrementR,Nat.cast_sub hc,mul_sub]
  intro i j hh
  simp only [rillPlan,Bool.and_eq_true] at hh ⊢
  exact (rill_series ha hh.1).sub (rill_series ht hh.2)

def rillCheck (a w z b u r q i x c : ℕ) (xs : List Node) :=
  match (rillPlan a w z b u r q).scaled w u q 0 i x xs with
  | none => false
  | some v => decide (v ≤ c)

structure Rill (b u r a w z l e c : ℕ) : Prop extends Basics b u a w l e where
  supply : ∀ q,3≤q → q≤u → ∃ f : ℕ → ℕ,
    (∑ t ∈ range (w+1),incrementR r a w z b u q t*f t)≤(l+1)*c ∧
      ∀ t≤w,Bands (fun j k => Mixed b u a w j e q t k) 0 (l+1) (f t)

theorem rillCard (h : pageMix b u a w l e i x xs=true)
    (ha : fitsTest a w z=true) (ht : fitsTest (a-b) (w-u) (z-r)=true)
    (ok : 1 ≤ r ∧ r ≤ z ∧ u ≤ 2*b ∧ u ≤ w ∧ b ≤ a)
    (hc : ∀ q,3≤q → q≤u → rillCheck a w z b u r q i x c xs=true) :
    Rill b u r a w z l e c := by
  obtain ⟨hr,hz,hd,hu',hb⟩ := ok
  obtain ⟨ha',hc'⟩ := page_basic h
  refine ⟨ha',fun q hq hu => oneBand (g:= incrementR r a w z b u q) (good:= fun t j r => Mixed b u a w j e q t r) (bdr u q i x xs) ?_ (fun t ht => bdr_mix ha'.positive hu ht hc')⟩
  have hk := hc q hq hu
  unfold rillCheck at hk
  split at hk
  · contradiction
  rename_i v hv
  rw [range_eq_Ico]
  exact (RowPlan.scaled_sound (rillPlan_sound (fits_sound ha) (fits_sound ht) hu hr hz hd hu' hb hq)
    (Nat.zero_le _) (by omega) hv).trans (of_decide_eq_true hk)


theorem rillCardBands {bands : List LabelChain} (h : pageMixBands b u a w l e bands=true)
    (ha : fitsTest a w z=true) (ht : fitsTest (a-b) (w-u) (z-r)=true)
    (ok : 1 ≤ r ∧ r ≤ z ∧ u ≤ 2*b ∧ u ≤ w ∧ b ≤ a)
    (hc : ∀ q,3≤q → q≤u → bandsCheck (rillPlan a w z b u r q) w u q l c bands=true) :
    Rill b u r a w z l e c := by
  obtain ⟨hr,hz,hd,hu',hb⟩ := ok
  obtain ⟨ha',hval⟩ := pageBands_basic h
  refine ⟨ha',fun q hq hu => ?_⟩
  exact bands_sound (good:= fun t j r => Mixed b u a w j e q t r)
    (rillPlan_sound (fits_sound ha) (fits_sound ht) hu hr hz hd hu' hb hq) (by omega)
    (fun p ht => hval p ht q hu) (hc q hq hu)

end Pine71.Swell
end
end UnitRillCards

section UnitBrookSeries
set_option autoImplicit false
set_option maxHeartbeats 3200000
set_option maxRecDepth 22000
set_option backward.isDefEq.respectTransparency false
noncomputable section

namespace Pine71.DoubleCut
open Finset Contact Biv Koala73.Geometry.HalyardP16
open scoped Classical
variable {a b u w z r l e c t q i j x p : ℕ}

def brookEval (a w z p q t : ℕ) : ℤ :=
  if q ≤ t then
    let n := t-q
    ↑(3*((w+1-n)*length z p n*(2*a+1+start p n+length z p n-w)))
  else 0

theorem brookEval_eq (ha : w≤a) (hr : r≠2) (z p q t : ℕ) :
    brookEval a w z p q t = 6*((rowC a w z p r q t).card:ℤ) := by
  have hw (t : ℕ) : weight a w z p r t = weight a w z p 3 t := by
    simp [weight,plate,markAt,hr]
  have h (t : ℕ) : 2*weight a w z p 3 t =
      (w+1-t)*length z p t*(2*a+1+start p t+length z p t-w) := by
    rw [three_sum]
    have hs : ∀ i<length z p t,
        2*(∑ j ∈ range (w+1-t),(a+1-(j+prev3 p t i+last3 p t i))) =
          (w+1-t)*(2*a+1+start p t-w+1+2*i) := by
      intro i hi
      refine descending fun j hj => ?_
      have h := three_data hi
      have he : last3 p t i=start p t+2*i := rfl
      omega
    have he :
        2*(∑ i ∈ range (length z p t),∑ j ∈ range (w+1-t),(a+1-(j+prev3 p t i+last3 p t i))) =
          (w+1-t)*length z p t*(2*a+1+start p t+length z p t-w) := by
      rw [mul_sum,sum_congr rfl (fun i hi => hs i (mem_range.mp hi)),←mul_sum,ascending,
        mul_assoc,show 2*a+1+start p t-w+length z p t=2*a+1+start p t+length z p t-w by omega]
    exact he
  rw [row_eq,brookEval]
  split
  · dsimp only
    rw [hw,←h]
    push_cast
    ring
  simp

end Pine71.DoubleCut

namespace Pine71.Swell
open Finset Contact Biv DoubleCut Koala73.Geometry.HalyardP16
open scoped Classical
variable {a b u w z r l e c t q i j x p : ℕ}

def brookSlice (w z p q i j : ℕ) :=
  decide (j ≤ q ∨ q+w < i ∨ (q ≤ i ∧ j ≤ q+w+1 ∧
    (j ≤ q+3*z ∨ q+3*z ≤ i) ∧ (j ≤ q+2*p ∨ q+2*p ≤ i)))

theorem brook_series (ha : w≤a) (he : w≤2*p+z) (hf : w≤3*p)
    (hc : brookSlice w z p q i j=true) :
    Series (brookEval a w z p q) 6 i j := by
  intro r hr
  have reach (k : ℕ) (hk : k < many (j-i) 6 r) : i+r+6*k<j := by
    have := (within (by decide : 0<6) hr).mp hk
    omega
  rw [brookSlice,decide_eq_true_eq] at hc
  rcases hc with h|h|⟨hi,hj,hz,hp⟩
  · refine Cubic.zero fun k hk => ?_
    have := reach k hk
    simp [brookEval,show ¬ q ≤ i+r+6*k by omega]
  · refine Cubic.zero fun k hk => ?_
    simp [brookEval,show q ≤ i+r+6*k by omega,show w+1-(i+r+6*k-q)=0 by omega]
  let n := i+r-q
  let A : ℤ := ↑(w+1-n)
  let B : ℤ := ↑(DoubleCut.length z p n)
  let C : ℤ := ↑(2*a+1+DoubleCut.start p n+DoubleCut.length z p n-w)
  let U : ℤ := if j≤q+3*z then 1 else 0
  let V : ℤ := if j≤q+2*p then 0 else 3
  let d := U-V
  let g := U+V
  refine ⟨3*A*B*C,3*(A*(B*g+C*d)-6*B*C),3*(A*d*g-6*(B*g+C*d)),-18*d*g,?_⟩
  intro k hk
  have ht := reach k hk
  have hn : i+r+6*k-q=n+6*k := by unfold n;omega
  have hw : (↑(w+1-(n+6*k)):ℤ)=A-6*k := by unfold A n;omega
  have hm : (↑(min z ((n+6*k)/3)):ℤ) = ↑(min z (n/3))+2*U*k := by
    unfold U n
    split <;> omega
  have hs : (↑(DoubleCut.start p (n+6*k)):ℤ) = ↑(DoubleCut.start p n)+2*V*k := by
    unfold DoubleCut.start V n
    split <;> omega
  have hn' (t : ℕ) (h : t≤w) : DoubleCut.start p t ≤ min z (t/3)+2 := by
    unfold DoubleCut.start
    omega
  have hj₁ := hn' n (by omega)
  have hj₂ := hn' (n+6*k) (by omega)
  clear hz hp hn'
  have hl : (↑(DoubleCut.length z p (n+6*k)):ℤ)=B+d*k := by
    unfold B DoubleCut.length d
    rw [sub_mul]
    rw [mul_assoc] at hm hs
    omega
  have hh : (↑(2*a+1+DoubleCut.start p (n+6*k)+DoubleCut.length z p (n+6*k)-w):ℤ)=C+g*k := by
    unfold C g
    rw [add_mul]
    unfold d at hl
    rw [sub_mul] at hl
    rw [mul_assoc] at hs
    omega
  simp only [brookEval,ite_eq_left (by omega : q ≤ i+r+6*k),hn,Nat.cast_mul,hw,hl,hh]
  ring

end Pine71.Swell
end
end UnitBrookSeries

section UnitBrookCards
set_option autoImplicit false
set_option maxHeartbeats 2400000
set_option maxRecDepth 22000
set_option backward.isDefEq.respectTransparency false

noncomputable section
namespace Pine71.Swell
open Finset Contact Biv DoubleCut Koala73.Geometry.HalyardP16
open scoped Classical
variable {a b u w z r p f l e c t q i j x : ℕ} {xs : List Node}


structure BrookFits (a w z p : ℕ) : Prop where
  tall : w≤a
  ends : w≤2*p+z
  cap : w≤3*p

theorem shift_brook (hu : q≤u) (hr : q≤2*f+r) (hz : r≤z)
    (hi : 2*f≤q) (hf : f≤p) (hne : f≠2) (hd : f≤b) (hq : q≤3*f)
    (hu' : u≤w) (hb : b≤a) (t : ℕ) :
    (rowC (a-b) (w-u) (z-r) (p-f) f q t).card ≤ (rowC a w z p f 0 t).card := by
  let y : Shape := Finsupp.single 2 (3*f-q) + Finsupp.single 3 (q-2*f)
  refine card_le_card_of_injOn (fun x => x+y) ?_ (fun _ _ _ _ he => add_right_cancel he)
  intro x hx
  change x ∈ rowC (a-b) (w-u) (z-r) (p-f) f q t at hx
  rw [rowC,mem_filter,Hinge.inside,ord_eq,deg_eq,mark_eq,if_neg hne] at hx
  change x+y ∈ rowC a w z p f 0 t
  rw [rowC,mem_filter,Hinge.inside,ord_eq,deg_eq,mark_eq,if_neg hne]
  simp only [y,Finsupp.add_apply,Finsupp.single_apply]
  norm_num at *
  omega

def brookN (a w z p q t : ℕ) : ℕ :=
  if Nat.ble q t then
    let n := Nat.sub t q
    let b := DoubleCut.length z p n
    Nat.mul 3 (Nat.mul (Nat.mul (Nat.sub (Nat.add w 1) n) b)
      (Nat.sub (Nat.add (Nat.add (Nat.add (Nat.mul 2 a) 1) (DoubleCut.start p n)) b) w))
  else 0
theorem brookN_eq (a w z p q t : ℕ) : brookEval a w z p q t = (brookN a w z p q t : ℤ) := by
  unfold brookN brookEval
  simp only [Nat.ble_eq]
  split <;> rfl

def brookPlan (a w z p b u r f q : ℕ) : RowPlan where
  eval := fun t => brookEval a w z p 0 t - brookEval (a-b) (w-u) (z-r) (p-f) q t
  natRow := fun t => Nat.sub (brookN a w z p 0 t) (brookN (a-b) (w-u) (z-r) (p-f) q t)
  natRow_eq := by intro t; rw [subN_eq,brookN_eq,brookN_eq]; omega
  stride := 6
  valid := fun i j => brookSlice w z p 0 i j && brookSlice (w-u) (z-r) (p-f) q i j
  breaks := [q,min (3*z) (q+3*(z-r)),max (3*z) (q+3*(z-r)),2*p,q+2*(p-f),w-u+q+1]

theorem brookPlan_sound (ha : BrookFits a w z p) (ht : BrookFits (a-b) (w-u) (z-r) (p-f))
    (hu : q≤u) (hr : q≤2*f+r) (hz : r≤z)
    (hi : 2*f≤q) (hf : f≤p) (hne : f≠2) (hd : f≤b) (hq : q≤3*f) (hu' : u≤w) (hb : b≤a) :
    (brookPlan a w z p b u r f q).Sound (incrementBrook r a w z p f b u q) := by
  refine ⟨by exact Nat.succ_pos 5,?_,?_⟩
  · intro t
    have hc := shift_brook hu hr hz hi hf hne hd hq hu' hb t
    simp only [brookPlan,brookEval_eq ha.tall hne,brookEval_eq ht.tall hne,
      incrementBrook,Nat.cast_sub hc,mul_sub]
  intro i j hh
  simp only [brookPlan,Bool.and_eq_true] at hh ⊢
  exact (brook_series ha.tall ha.ends ha.cap hh.1).sub (brook_series ht.tall ht.ends ht.cap hh.2)

def brookCheck (a w z p b u r f q i x c : ℕ) (xs : List Node) :=
  match (brookPlan a w z p b u r f q).scaled w u q 0 i x xs with
  | none => false
  | some v => decide (v ≤ c)

structure Brook (b u r f q a w z p l e c : ℕ) : Prop extends Basics b u a w l e where
  main : f≠2
  supply : ∃ v : ℕ → ℕ,
    (∑ t ∈ range (w+1),incrementBrook r a w z p f b u q t*v t)≤(l+1)*c ∧
      ∀ t≤w,Bands (fun j k => Mixed b u a w j e q t k) 0 (l+1) (v t)

theorem brookCard (h : pageMix b u a w l e i x xs=true)
    (ok : w≤a ∧ w≤2*p+z ∧ w≤3*p ∧ w-u≤a-b ∧ w-u≤2*(p-f)+(z-r) ∧ w-u≤3*(p-f) ∧
      q≤u ∧ q≤2*f+r ∧ r≤z ∧ 2*f≤q ∧ f≤p ∧ f≠2 ∧ f≤b ∧ q≤3*f ∧ u≤w ∧ b≤a ∧ 3≤q)
    (hc : brookCheck a w z p b u r f q i x c xs=true) :
    Brook b u r f q a w z p l e c := by
  obtain ⟨h₀,h₁,h₂,h₃,h₄,h₅,hu,hr,hz,hi,hf,hne,hd,hq,hu',hb,hq'⟩ := ok
  obtain ⟨ha',hc'⟩ := page_basic h
  refine ⟨ha',hne,oneBand (g:= incrementBrook r a w z p f b u q) (good:= fun t j r => Mixed b u a w j e q t r) (bdr u q i x xs) ?_ (fun t ht => bdr_mix ha'.positive hu ht hc')⟩
  unfold brookCheck at hc
  split at hc
  · contradiction
  rename_i v hv
  rw [range_eq_Ico]
  exact (RowPlan.scaled_sound
    (brookPlan_sound ⟨h₀,h₁,h₂⟩ ⟨h₃,h₄,h₅⟩ hu hr hz hi hf hne hd hq hu' hb)
    (Nat.zero_le _) (by omega) hv).trans (of_decide_eq_true hc)


theorem brookCardBands {bands : List LabelChain} (h : pageMixBands b u a w l e bands=true)
    (ok : w≤a ∧ w≤2*p+z ∧ w≤3*p ∧ w-u≤a-b ∧ w-u≤2*(p-f)+(z-r) ∧ w-u≤3*(p-f) ∧
      q≤u ∧ q≤2*f+r ∧ r≤z ∧ 2*f≤q ∧ f≤p ∧ f≠2 ∧ f≤b ∧ q≤3*f ∧ u≤w ∧ b≤a ∧ 3≤q)
    (hc : bandsCheck (brookPlan a w z p b u r f q) w u q l c bands=true) :
    Brook b u r f q a w z p l e c := by
  obtain ⟨h₀,h₁,h₂,h₃,h₄,h₅,hu,hr,hz,hi,hf,hne,hd,hq,hu',hb,hq'⟩ := ok
  obtain ⟨ha',hval⟩ := pageBands_basic h
  refine ⟨ha',hne,?_⟩
  exact bands_sound (good:= fun t j r => Mixed b u a w j e q t r)
    (brookPlan_sound ⟨h₀,h₁,h₂⟩ ⟨h₃,h₄,h₅⟩ hu hr hz hi hf hne hd hq hu' hb) (by omega)
    (fun p ht => hval p ht q hu) hc

end Pine71.Swell
end
end UnitBrookCards

section UnitCedarOffer
-- CedarOffer

set_option autoImplicit false

section CedarOffer
section
/-! The two rational limits used at each pole node admit linear interpolation. -/
set_option maxHeartbeats 1000000
set_option maxRecDepth 14000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Pine71.Swell.Cedar
open Finset
open scoped Classical
variable {a b c d e f g h i j k l m n p q r s t u v w : ℕ}

variable {θ x y z x' y' z' R R' : ℚ}


def budget (b u : ℕ) := if b=9 then 212000000000000000 else 198000000000000000
def fuel (b u : ℕ) := budget b u/1000000 - (Tests.fee b u b u+719999999)/720000000 - 4

def cutTest (c m n t x y z r : ℕ) :=
  decide (1031*(m+n*x)*(y*z)+t*(x*r)<c*(x*r)*(y*z))

theorem cut_sound (hi : 0 < i) (hj : 0<j) (hk : 0<k) (hr : 0<r)
    (h : cutTest c m n t i j k r=true) : Cut c m n t i j k ((r:ℚ)/1031) := by
  simp only [cutTest,decide_eq_true_eq] at h
  have he : 1031*((m:ℚ)+n*i)*(j*k)+(t:ℚ)*(i*r)<(c:ℚ)*(i*r)*(j*k) := by exact_mod_cast h
  have h₁ : (0:ℚ) < i := by exact_mod_cast hi
  have h₂ : (0:ℚ)<j := by exact_mod_cast hj
  have h₃ : (0:ℚ)<k := by exact_mod_cast hk
  have h₄ : (0:ℚ)<r := by exact_mod_cast hr
  unfold Cut
  field_simp
  linarith only [he]

structure Offer (b u a w l e : ℕ) (k y : ℚ) : Prop where
  step : 0≤k
  above : 1031*k<y
  cap : y≤1031*l
  gain : Cut (fuel b u) (both b u a w l) (drift b u l)
    (1031*both b u a w l*47234) (k+1) (y-1031*k) y (y/1031)
  bend : Cut (fuel b u) (both b u a w l) (drift b u l)
    (1031*both b u a w l*hazard u) (k+1) (y-1031*k) e (y/1031)

theorem Offer.interpolate (h : 0≤θ) (h' : θ≤1) (he : 0<e)
    (h₀ : Offer b u a w l e x y) (h₁ : Offer b u a w l e x' y') :
    Offer b u a w l e (blend θ x x') (blend θ y y') := by
  have hx := h₀.step
  have hx' := h₁.step
  have hy := h₀.above
  have hy' := h₁.above
  have hp : 0<y := by linarith only [hx,hy]
  have hp' : 0<y' := by linarith only [hx',hy']
  have ht : 0<x+1 := by linarith only [hx]
  have ht' : 0<x'+1 := by linarith only [hx']
  have hz : (0:ℚ)<e := by exact_mod_cast he
  have hY : blend θ (y/1031) (y'/1031)=blend θ y y'/1031 := by unfold blend;ring
  have hS : blend θ (x+1) (x'+1)=blend θ x x'+1 := by unfold blend;ring
  have hD : blend θ (y-1031*x) (y'-1031*x') = blend θ y y'-1031*blend θ x x' := by unfold blend;ring
  constructor
  · exact (blend.self θ 0).symm.le.trans (blend.mono h h' hx hx')
  · have hd := blend.pos h h' (sub_pos.mpr hy) (sub_pos.mpr hy')
    rw [hD] at hd
    exact sub_pos.mp hd
  · exact (blend.mono h h' h₀.cap h₁.cap).trans_eq (blend.self ..)
  · have hr := Cut.interpolate h h' ht ht' (sub_pos.mpr hy) (sub_pos.mpr hy') hp hp' (by positivity) (by positivity) h₀.gain h₁.gain
    rwa [hY,hS,hD] at hr
  · have hr := Cut.interpolate h h' ht ht' (sub_pos.mpr hy) (sub_pos.mpr hy') hz hz (by positivity) (by positivity) h₀.bend h₁.bend
    rwa [hY,hS,hD,blend.self] at hr

end Pine71.Swell.Cedar
end
end

/- AsterCoastSlope71 -/
section
/-! Choose a slant with the required derivative and multiplicity costs. -/
set_option maxHeartbeats 1000000
set_option maxRecDepth 14000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Pine71.Swell.Cedar
open Finset
open scoped Classical
variable {a b c d e f g h i j k l m n p q r s t u v w : ℕ}

variable {μ τ κ y : ℚ}

def nodeTest (b u a w l e k y : ℕ) :=
  let m := both b u a w l
  let n := drift b u l
  decide (1031*k<y ∧ y≤1031*l) &&
    cutTest (fuel b u) m n (1031*m*47234) (k+1) (y-1031*k) y y &&
    cutTest (fuel b u) m n (1031*m*hazard u) (k+1) (y-1031*k) e y

theorem node_sound (he : 0<e) (h : nodeTest b u a w l e k j=true) :
    Offer b u a w l e k j := by
  simp only [nodeTest,Bool.and_eq_true,decide_eq_true_eq] at h
  obtain ⟨⟨⟨ha,hb⟩,h₀⟩,h₁⟩ := h
  have hp := Nat.sub_pos_of_lt ha
  have hx := cut_sound (Nat.succ_pos k) hp ((Nat.zero_le _).trans_lt ha) ((Nat.zero_le _).trans_lt ha) h₀
  have hy := cut_sound (Nat.succ_pos k) hp he ((Nat.zero_le _).trans_lt ha) h₁
  rw [Nat.cast_succ,Nat.cast_sub ha.le,Nat.cast_mul,Nat.cast_ofNat] at hx hy
  exact ⟨Nat.cast_nonneg _,by exact_mod_cast ha,by exact_mod_cast hb,hx,hy⟩

def Slash (c m n k : ℕ) (μ τ : ℚ) :=
  (m:ℚ)/((k+1:ℚ)*τ)+n/τ+m/(μ*τ*(τ-k))<c

theorem slash (hp : 0<y) (he : 0<e)
    (hc : Cut c m n (1031*m*47234) (k+1:ℚ) (y-1031*k) y (y/1031))
    (hd : Cut c m n (1031*m*t) (k+1:ℚ) (y-1031*k) e (y/1031)) :
    Slash c m n k (1031/max 47234 ((t:ℚ)*y/e)) (y/1031) := by
  unfold Cut at hc hd
  unfold Slash
  have he' : (0:ℚ)<e := by exact_mod_cast he
  have hR : y/1031-k=(y-1031*k)/1031 := by ring
  rw [hR,max_def]
  split
  · rename_i h
    have hq : 0<(t:ℚ)*y/e := lt_of_lt_of_le (by norm_num) h
    have hq' : (t:ℚ)≠0 := by
      intro h'
      rw [h',zero_mul,zero_div] at hq
      exact hq.false
    refine lt_of_eq_of_lt (congrArg₂ (·+·) rfl ?_) hd
    by_cases hz : y-1031*k=0
    · simp [hz]
    · push_cast
      field_simp
  · refine lt_of_eq_of_lt (congrArg₂ (·+·) rfl ?_) hc
    by_cases hz : y-1031*k=0
    · simp [hz]
    · push_cast
      field_simp

theorem Offer.slope (he : 0<e) (h : Offer b u a w l e k y) :
    ∃ κ μ τ : ℚ,47234≤κ ∧ 0<μ ∧ k<τ ∧ τ≤l ∧ 1031=κ*μ ∧
      κ*(μ*τ)=y ∧ hazard u*(μ*τ)≤e ∧
      Slash (fuel b u) (both b u a w l) (drift b u l) k μ τ := by
  have h₀ := h.above
  have h₁ := h.cap
  have hy : 0<y := lt_of_le_of_lt (by positivity) h₀
  let κ : ℚ := max 47234 ((hazard u:ℚ)*y/e)
  have hk : 47234≤κ := le_max_left ..
  have hk' : 0<κ := lt_of_lt_of_le (by norm_num) hk
  refine ⟨κ,1031/κ,y/1031,hk,by positivity,by linarith only [h₀],by linarith only [h₁],
    ?_,?_,?_,slash hy he h.gain h.bend⟩
  · field_simp
  · field_simp
  · have he' : (0:ℚ)<e := by exact_mod_cast he
    have hz : (hazard u:ℚ)*y≤κ*e := (div_le_iff₀ he').mp (le_max_right ..)
    field_simp
    linarith only [hz]

end Pine71.Swell.Cedar
end
end

/- AsterCoastToll71 -/
section
/-! A passing node leaves insufficient room for the regular sample count. -/
set_option maxHeartbeats 1000000
set_option maxRecDepth 14000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Pine71.Swell.Cedar
open Finset
open scoped Classical
variable {a b c d e f g h i j k l m n p q r s t u v w : ℕ}

open Tests
variable {μ τ : ℚ}

theorem Slash.toll (hp : core b u) (hl : l<4000000) (hμ : 0<μ) (hk : k<τ)
    (hh : Slash (fuel b u) (both b u a w l) (drift b u l) k μ τ) :
    Deck.shared l k μ τ (price b u a w) (price b u (b-1) (u-2)) ≤
      1000000*((fuel b u:ℚ)+4) := by
  let x := (k:ℚ)+1
  let D := μ*τ*(τ-k)
  have hx : 0<x := by unfold x;positivity
  have hτ := (Nat.cast_nonneg _).trans_lt hk
  have hD : 0<D := mul_pos (mul_pos hμ ((Nat.cast_nonneg _).trans_lt hk)) (sub_pos.mpr hk)
  have h₀ : 2*(l:ℚ)*price b u a w ≤ 1000000*(both b u a w l:ℚ) := by
    unfold both
    push_cast
    linarith only [mul_le_mul_of_nonneg_left (price_le hp a w)
      (show (0:ℚ)≤2*l by positivity)]
  have h₁ : x*l*price b u (b-1) (u-2) ≤ 1000000*x*(drift b u l:ℚ) := by
    unfold drift billRate
    push_cast
    linarith only [mul_le_mul_of_nonneg_left (price_le hp (b-1) (u-2))
      (show (0:ℚ)≤x*l by positivity)]
  have h₂ : (l:ℚ)≤4000000 := by exact_mod_cast hl.le
  have h₃ := add_le_add (add_le_add h₂ (div_le_div_of_nonneg_right h₀ hD.le))
    (div_le_div_of_nonneg_right (add_le_add h₀ h₁) (mul_nonneg hx.le hτ.le))
  refine h₃.trans ?_
  have he : (1000000*(both b u a w l:ℚ)+1000000*x*(drift b u l:ℚ))/(x*τ) =
      1000000*((both b u a w l:ℚ)/(x*τ)+(drift b u l:ℚ)/τ) := by
    field_simp
  rw [he,mul_div_assoc]
  change (both b u a w l:ℚ)/(x*τ)+(drift b u l:ℚ)/τ+(both b u a w l:ℚ)/D<_ at hh
  linarith only [hh]

def Suitable (b u a w l e q t r : ℕ) := ∃ (k:ℕ) (y:ℚ),
  q*t<6*radius u*(k+1) ∧ y<r+1 ∧ Offer b u a w l e k y

end Pine71.Swell.Cedar
end
end

noncomputable section
namespace Pine71.Swell.Cedar
open Finset
open scoped Classical
variable {a b c d e f g h i j k l m n p q r s t u v w : ℕ}

variable {x y : ℕ} {xs : List Node}

theorem Offer.segment (he : 0<e) (hi : i<j) (hx : x≤y) (hk : k≤j)
    (h₀ : Offer b u a w l e i x) (h₁ : Offer b u a w l e j y) :
    ∃ (s:ℕ) (z:ℚ),k≤s ∧ z<((x+(k-i)*(y-x)/(j-i):ℕ):ℚ)+1 ∧
      Offer b u a w l e s z := by
  by_cases h : k≤ i
  · refine ⟨i,x,h,?_,h₀⟩
    rw [Nat.sub_eq_zero_of_le h,zero_mul,Nat.zero_div,Nat.add_zero]
    linarith
  have hp : 0<j-i := Nat.sub_pos_of_lt hi
  let θ : ℚ := (k-i:ℕ)/(j-i:ℕ)
  have hD : (0:ℚ)<(j-i:ℕ) := by exact_mod_cast hp
  have ht : 0≤θ := by unfold θ;positivity
  have ht' : θ≤1 := by
    rw [show θ=((k-i:ℕ):ℚ)/(j-i:ℕ) from rfl,div_le_iff₀ hD,one_mul]
    exact_mod_cast (Nat.sub_le_sub_right hk i)
  have hI : blend θ i j = k := by
    have hd : (0:ℚ)<(j:ℚ)-i := sub_pos.mpr (by exact_mod_cast hi)
    unfold blend θ
    rw [Nat.cast_sub (by omega : i≤k),Nat.cast_sub hi.le]
    field_simp
    ring
  have hY : blend θ x y = (x:ℚ)+((k-i)*(y-x):ℕ)/(j-i:ℕ) := by
    unfold blend θ
    rw [Nat.cast_mul,Nat.cast_sub hx]
    ring
  refine ⟨k,blend θ x y,le_rfl,?_,hI ▸ Offer.interpolate ht ht' he h₀ h₁⟩
  rw [hY,Nat.cast_add,add_assoc]
  exact add_lt_add_right (rounded _ _ hp) _

end Pine71.Swell.Cedar
end
end CedarOffer

section CedarTurn
set_option autoImplicit false
set_option maxHeartbeats 480000
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 22000
noncomputable section
namespace Pine71.Swell.Cedar
open Finset
open scoped Classical
variable {a b c d e f g h i j k l m n p q r s t u v w : ℕ}
variable {θ x y z x' y' z' R R' : ℚ}

-- In the second regime, split y / (2*k*(y-1031*k)) into two convex terms.
def Turn (c m n t : ℕ) (x y z r : ℚ) :=
  (m:ℚ)/((x+1)*r)+n/r+(t/(2*x*z)+(1031/2:ℚ)*t/(y*z))<c

theorem Turn.interpolate (h : 0≤θ) (h' : θ≤1)
    (hx : 0<x) (hx' : 0<x') (hy : 0<y) (hy' : 0<y') (hz : 0<z) (hz' : 0<z')
    (hR : 0<R) (hR' : 0<R')
    (h₀ : Turn c m n t x y z R) (h₁ : Turn c m n t x' y' z' R') :
    Turn c m n t (blend θ x x') (blend θ y y') (blend θ z z') (blend θ R R') := by
  have hP : blend θ (x+1) (x'+1)=blend θ x x'+1 := by unfold blend;ring
  have hT : blend θ (2*x) (2*x')=2*blend θ x x' := by unfold blend;ring
  have hm := fraction h h' (show 0<x+1 by positivity) (show 0<x'+1 by positivity)
    hR hR' (Nat.cast_nonneg m)
  have hn := fraction h h' hR hR' zero_lt_one zero_lt_one (Nat.cast_nonneg n)
  rw [blend.self,mul_one,mul_one,mul_one] at hn
  have ht := fraction h h' (show 0<2*x by positivity) (show 0<2*x' by positivity)
    hz hz' (Nat.cast_nonneg t)
  have hu := fraction h h' hy hy' hz hz' (show (0:ℚ)≤(1031/2:ℚ)*t by positivity)
  have hs := add_le_add (add_le_add hm hn) (add_le_add ht hu)
  rw [hP,hT,blend.add,blend.add,blend.add] at hs
  exact hs.trans_lt (blend.lt h h' h₀ h₁)

theorem turn_sound (hi : 0 < i) (he : 0<e) (hj : 1031*i<j)
    (h : cutTest c m n (t*j) (i+1) (j-1031*i) (2*i*e) j=true) :
    Turn c m n t i (j-1031*i) e (j/1031) := by
  have hs := cut_sound (Nat.succ_pos i) (Nat.sub_pos_of_lt hj)
    (Nat.mul_pos (Nat.mul_pos (by decide : 0<2) hi) he) ((Nat.zero_le _).trans_lt hj) h
  have ha : (0:ℚ) < i := by exact_mod_cast hi
  have hb : (0:ℚ)<e := by exact_mod_cast he
  have hc : (1031:ℚ)*i<j := by exact_mod_cast hj
  have hd := sub_pos.mpr hc
  unfold Cut at hs
  rw [Nat.cast_sub hj.le] at hs
  push_cast at hs
  unfold Turn
  refine lt_of_eq_of_lt (congrArg₂ (·+·) rfl ?_) hs
  generalize hD : (j:ℚ)-1031*i=D at hd ⊢
  field_simp
  rw [←hD]
  ring

structure OfferF (b u a w l e : ℕ) (k y : ℚ) : Prop where
  step : 0<k
  above : 1031*k<y
  cap : y≤1031*l
  gain : Cut (fuel b u) (both b u a w l) (drift b u l)
    (1031*both b u a w l*47234) (k+1) (y-1031*k) (2062*k) (y/1031)
  bend : Turn (fuel b u) (both b u a w l) (drift b u l)
    (both b u a w l*hazard u) k (y-1031*k) e (y/1031)

theorem OfferF.interpolate (h : 0≤θ) (h' : θ≤1) (he : 0<e)
    (h₀ : OfferF b u a w l e x y) (h₁ : OfferF b u a w l e x' y') :
    OfferF b u a w l e (blend θ x x') (blend θ y y') := by
  have hx := h₀.step
  have hx' := h₁.step
  have hy := h₀.above
  have hy' := h₁.above
  have hp : 0<y := by linarith only [hx,hy]
  have hp' : 0<y' := by linarith only [hx',hy']
  have ht : 0<x+1 := by linarith only [hx]
  have ht' : 0<x'+1 := by linarith only [hx']
  have hz : (0:ℚ)<e := by exact_mod_cast he
  have hY : blend θ (y/1031) (y'/1031)=blend θ y y'/1031 := by unfold blend;ring
  have hS : blend θ (x+1) (x'+1)=blend θ x x'+1 := by unfold blend;ring
  have hD : blend θ (y-1031*x) (y'-1031*x') = blend θ y y'-1031*blend θ x x' := by unfold blend;ring
  constructor
  · exact blend.pos h h' hx hx'
  · have hd := blend.pos h h' (sub_pos.mpr hy) (sub_pos.mpr hy')
    rw [hD] at hd
    exact sub_pos.mp hd
  · exact (blend.mono h h' h₀.cap h₁.cap).trans_eq (blend.self ..)
  · have hZ : blend θ (2062*x) (2062*x')=2062*blend θ x x' := by unfold blend;ring
    have hr := Cut.interpolate h h' ht ht' (sub_pos.mpr hy) (sub_pos.mpr hy')
      (show 0<2062*x by positivity) (show 0<2062*x' by positivity) (by positivity) (by positivity) h₀.gain h₁.gain
    rwa [hZ,hY,hS,hD] at hr
  · have hr := Turn.interpolate h h' hx hx' (sub_pos.mpr hy) (sub_pos.mpr hy') hz hz (by positivity) (by positivity) h₀.bend h₁.bend
    rwa [hY,hD,blend.self] at hr


def nodeTestF (b u a w l e k y : ℕ) :=
  let m := both b u a w l
  let n := drift b u l
  decide (0<k ∧ 1031*k<y ∧ y≤1031*l) &&
    cutTest (fuel b u) m n (1031*m*47234) (k+1) (y-1031*k) (2062*k) y &&
    cutTest (fuel b u) m n (m*hazard u*y) (k+1) (y-1031*k) (2*k*e) y

theorem node_soundF (he : 0<e) (h : nodeTestF b u a w l e k j=true) :
    OfferF b u a w l e k j := by
  simp only [nodeTestF,Bool.and_eq_true,decide_eq_true_eq] at h
  obtain ⟨⟨⟨hk,ha,hb⟩,h₀⟩,h₁⟩ := h
  have hx := cut_sound (Nat.succ_pos k) (Nat.sub_pos_of_lt ha)
    (Nat.mul_pos (by decide : 0<2062) hk) ((Nat.zero_le _).trans_lt ha) h₀
  rw [Nat.cast_succ,Nat.cast_sub ha.le] at hx
  push_cast at hx
  exact ⟨by exact_mod_cast hk,by exact_mod_cast ha,by exact_mod_cast hb,hx,turn_sound hk he ha h₁⟩

def SlashF (c m n k : ℕ) (μ τ : ℚ) :=
  (m:ℚ)/((k+1:ℚ)*τ)+n/τ+m/(μ*(2*k)*(τ-k))<c

theorem slashF (hk : (0:ℚ)<k) (hp : 1031*k<y) (he : 0<e)
    (hc : Cut c m n (1031*m*47234) (k+1:ℚ) (y-1031*k) (2062*k) (y/1031))
    (hd : Turn c m n (m*t) (k:ℚ) (y-1031*k) e (y/1031)) :
    SlashF c m n k (1031/max 47234 ((t:ℚ)*y/e)) (y/1031) := by
  unfold Cut at hc
  unfold Turn at hd
  unfold SlashF
  have hh : 0<y := by linarith
  have hf := sub_pos.mpr hp
  have he' : (0:ℚ)<e := by exact_mod_cast he
  have hR : y/1031-k=(y-1031*k)/1031 := by ring
  rw [hR,max_def]
  split
  · rename_i h
    have hq : 0<(t:ℚ)*y/e := lt_of_lt_of_le (by norm_num) h
    have hq' : (t:ℚ)≠0 := by
      intro h'
      rw [h',zero_mul,zero_div] at hq
      exact hq.false
    refine lt_of_eq_of_lt (congrArg₂ (·+·) rfl ?_) hd
    push_cast
    field_simp
    <;> ring
  · refine lt_of_eq_of_lt (congrArg₂ (·+·) rfl ?_) hc
    push_cast
    field_simp
    <;> ring

theorem OfferF.slope (he : 0<e) (h : OfferF b u a w l e k y) :
    ∃ κ μ τ : ℚ,47234≤κ ∧ 0<μ ∧ k<τ ∧ τ≤l ∧ 1031=κ*μ ∧
      κ*(μ*τ)=y ∧ hazard u*(μ*τ)≤e ∧
      SlashF (fuel b u) (both b u a w l) (drift b u l) k μ τ := by
  have h₀ := h.above
  have h₁ := h.cap
  have hy : 0<y := lt_of_le_of_lt (by positivity) h₀
  let κ : ℚ := max 47234 ((hazard u:ℚ)*y/e)
  have hk : 47234≤κ := le_max_left ..
  have hk' : 0<κ := lt_of_lt_of_le (by norm_num) hk
  refine ⟨κ,1031/κ,y/1031,hk,by positivity,by linarith only [h₀],by linarith only [h₁],
    ?_,?_,?_,slashF h.step h.above he h.gain h.bend⟩
  · field_simp
  · field_simp
  · have he' : (0:ℚ)<e := by exact_mod_cast he
    have hz : (hazard u:ℚ)*y≤κ*e := (div_le_iff₀ he').mp (le_max_right ..)
    field_simp
    linarith only [hz]


open Tests
variable {μ τ : ℚ}
theorem SlashF.toll (hp : core b u) (hl : l<4000000) (hμ : 0<μ) (hk₀ : 0<k) (hk : k<τ)
    (hh : SlashF (fuel b u) (both b u a w l) (drift b u l) k μ τ) :
    Deck.sharpened l k μ τ (price b u a w) (price b u (b-1) (u-2)) ≤
      1000000*((fuel b u:ℚ)+4) := by
  let x := (k:ℚ)+1
  let D := μ*(2*k)*(τ-k)
  have hx : 0<x := by unfold x;positivity
  have hτ := (Nat.cast_nonneg _).trans_lt hk
  have hD : 0<D := mul_pos (mul_pos hμ (by positivity)) (sub_pos.mpr hk)
  have h₀ : 2*(l:ℚ)*price b u a w ≤ 1000000*(both b u a w l:ℚ) := by
    unfold both
    push_cast
    linarith only [mul_le_mul_of_nonneg_left (price_le hp a w)
      (show (0:ℚ)≤2*l by positivity)]
  have h₁ : x*l*price b u (b-1) (u-2) ≤ 1000000*x*(drift b u l:ℚ) := by
    unfold drift billRate
    push_cast
    linarith only [mul_le_mul_of_nonneg_left (price_le hp (b-1) (u-2))
      (show (0:ℚ)≤x*l by positivity)]
  have h₂ : (l:ℚ)≤4000000 := by exact_mod_cast hl.le
  have h₃ := add_le_add (add_le_add h₂ (div_le_div_of_nonneg_right h₀ hD.le))
    (div_le_div_of_nonneg_right (add_le_add h₀ h₁) (mul_nonneg hx.le hτ.le))
  refine h₃.trans ?_
  have he : (1000000*(both b u a w l:ℚ)+1000000*x*(drift b u l:ℚ))/(x*τ) =
      1000000*((both b u a w l:ℚ)/(x*τ)+(drift b u l:ℚ)/τ) := by
    field_simp
  rw [he,mul_div_assoc]
  change (both b u a w l:ℚ)/(x*τ)+(drift b u l:ℚ)/τ+(both b u a w l:ℚ)/D<_ at hh
  linarith only [hh]

def SuitableF (b u a w l e q t r : ℕ) := ∃ (k:ℕ) (y:ℚ),
  q*t<6*radius u*(k+1) ∧ y<r+1 ∧ OfferF b u a w l e k y


end Pine71.Swell.Cedar
end

set_option autoImplicit false
set_option maxHeartbeats 480000
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 22000
noncomputable section
namespace Pine71.Swell.Cedar
open Finset
open scoped Classical
variable {a b c d e f g h i j k l m n p q r s t u v w : ℕ}
variable {x y : ℕ} {xs : List Node}

theorem OfferF.segment (he : 0<e) (hi : i<j) (hx : x≤y) (hk : k≤j)
    (h₀ : OfferF b u a w l e i x) (h₁ : OfferF b u a w l e j y) :
    ∃ (s:ℕ) (z:ℚ),k≤s ∧ z<((x+(k-i)*(y-x)/(j-i):ℕ):ℚ)+1 ∧
      OfferF b u a w l e s z := by
  by_cases h : k≤ i
  · refine ⟨i,x,h,?_,h₀⟩
    rw [Nat.sub_eq_zero_of_le h,zero_mul,Nat.zero_div,Nat.add_zero]
    linarith
  have hp : 0<j-i := Nat.sub_pos_of_lt hi
  let θ : ℚ := (k-i:ℕ)/(j-i:ℕ)
  have hD : (0:ℚ)<(j-i:ℕ) := by exact_mod_cast hp
  have ht : 0≤θ := by unfold θ;positivity
  have ht' : θ≤1 := by
    rw [show θ=((k-i:ℕ):ℚ)/(j-i:ℕ) from rfl,div_le_iff₀ hD,one_mul]
    exact_mod_cast (Nat.sub_le_sub_right hk i)
  have hI : blend θ i j = k := by
    have hd : (0:ℚ)<(j:ℚ)-i := sub_pos.mpr (by exact_mod_cast hi)
    unfold blend θ
    rw [Nat.cast_sub (by omega : i≤k),Nat.cast_sub hi.le]
    field_simp
    ring
  have hY : blend θ x y = (x:ℚ)+((k-i)*(y-x):ℕ)/(j-i:ℕ) := by
    unfold blend θ
    rw [Nat.cast_mul,Nat.cast_sub hx]
    ring
  refine ⟨k,blend θ x y,le_rfl,?_,hI ▸ OfferF.interpolate ht ht' he h₀ h₁⟩
  rw [hY,Nat.cast_add,add_assoc]
  exact add_lt_add_right (rounded _ _ hp) _

end Pine71.Swell.Cedar
end
end CedarTurn

section CedarCard
set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 22000
noncomputable section
namespace Pine71.Swell.Cedar
open Finset
open scoped Classical
variable {a b c d e f g h i j k l m n p q r s t u v w : ℕ}
variable {x y : ℕ} {xs : List Node}


def pairTest (b u a w l e i x j y : ℕ) :=
  (nodeTest b u a w l e i x && nodeTest b u a w l e j y) ||
  (nodeTestF b u a w l e i x && nodeTestF b u a w l e j y)

def chainMix (b u a w l e i x : ℕ) : List Node → Bool
  | [] => decide (u*w/(6*radius u)≤ i) &&
      (nodeTest b u a w l e i x || nodeTestF b u a w l e i x)
  | ⟨j,y⟩ :: xs => decide (i<j ∧ x≤y) && pairTest b u a w l e i x j y &&
      chainMix b u a w l e j y xs

theorem march_mix (he : 0<e) (hk : k≤u*w/(6*radius u))
    (h : chainMix b u a w l e i x xs=true) :
    ∃ (s:ℕ) (z:ℚ), k≤s ∧ z<(march k i x xs:ℚ)+1 ∧
      (Offer b u a w l e s z ∨ OfferF b u a w l e s z) := by
  induction xs generalizing i x with
  | nil =>
    rw [chainMix,Bool.and_eq_true,decide_eq_true_eq,Bool.or_eq_true] at h
    refine ⟨i,x,hk.trans h.1,by rw [march];linarith,?_⟩
    exact h.2.imp (node_sound he) (node_soundF he)
  | cons p xs ih =>
    rcases p with ⟨j,y⟩
    rw [chainMix,Bool.and_eq_true,Bool.and_eq_true,decide_eq_true_eq] at h
    obtain ⟨⟨⟨hi,hx⟩,hj⟩,hh⟩ := h
    rw [march]
    split
    next hkj =>
      rw [pairTest,Bool.or_eq_true,Bool.and_eq_true,Bool.and_eq_true] at hj
      rcases hj with h₀|h₁
      · obtain ⟨s,z,hk,hz,ho⟩ := Offer.segment he hi hx hkj (node_sound he h₀.1) (node_sound he h₀.2)
        exact ⟨s,z,hk,hz,Or.inl ho⟩
      obtain ⟨s,z,hk,hz,ho⟩ := OfferF.segment he hi hx hkj (node_soundF he h₁.1) (node_soundF he h₁.2)
      exact ⟨s,z,hk,hz,Or.inr ho⟩
    exact ih hh

def Mixed (b u a w l e q t r : ℕ) :=
  Suitable b u a w l e q t r ∨ SuitableF b u a w l e q t r

theorem bdr_mix (he : 0<e) (hq : q≤u) (ht : t≤w)
    (h : chainMix b u a w l e i x xs=true) :
    Mixed b u a w l e q t (bdr u q i x xs t) := by
  obtain ⟨s,z,hs,hz,hh⟩ := march_mix he
    (Nat.div_le_div_right (Nat.mul_le_mul hq ht)) h
  have hr : 0<6*radius u := by unfold radius;split <;> decide
  have hx : q*t < 6*radius u*(s+1) := by
    rw [Nat.mul_comm (6*radius u)]
    exact (Nat.div_lt_iff_lt_mul hr).mp (Nat.lt_succ_of_le hs)
  exact hh.imp (fun h => ⟨s,z,hx,hz,h⟩) (fun h => ⟨s,z,hx,hz,h⟩)

def pageMix (b u a w l e i x : ℕ) (xs : List Node) :=
  decide (floorCash u≤fuel b u ∧ b*a<2130706433 ∧ a≤l ∧ l<4000000 ∧
    0<e ∧ w≤a ∧ w-u≤a-b) && chainMix b u a w l e i x xs

end Pine71.Swell.Cedar
end


set_option autoImplicit false
set_option maxHeartbeats 1600000
set_option maxRecDepth 26000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Pine71.Swell.Cedar
open Finset Banner
open scoped Classical
variable {a b c d e h i j k l m n p q r s t u v w x y z : ℕ} {cuts : List ℕ} {xs : List Node}

structure Basics (b u a w l e : ℕ) : Prop where
  floor : floorCash u≤fuel b u
  small : b*a<2130706433
  labels : a≤l
  bound : l<4000000
  positive : 0<e
  large : w≤a
  residual : w-u≤a-b

theorem page_basic (h : pageMix b u a w l e i x xs=true) :
    Basics b u a w l e ∧ chainMix b u a w l e i x xs=true := by
  rw [pageMix,Bool.and_eq_true,decide_eq_true_eq] at h
  obtain ⟨⟨hf,hb,hl,hh,he,ha,ht⟩,hn⟩ := h
  exact ⟨⟨hf,hb,hl,hh,he,ha,ht⟩,hn⟩


def pageMixBands (b u a w l e : ℕ) (bands : List LabelChain) :=
  decide (floorCash u≤fuel b u ∧ b*a<2130706433 ∧ a≤l ∧ l<4000000 ∧
    0<e ∧ w≤a ∧ w-u≤a-b) &&
    bands.all (fun p => chainMix b u a w p.j e p.i p.x p.xs)

theorem pageBands_basic {bands : List LabelChain} (h : pageMixBands b u a w l e bands=true) :
    Basics b u a w l e ∧
    ∀ p ∈ bands, ∀ q ≤ u, ∀ t≤w, Mixed b u a w p.j e q t (p.rate u q t) := by
  rw [pageMixBands,Bool.and_eq_true,decide_eq_true_eq,List.all_eq_true] at h
  obtain ⟨⟨hf,hb,hl,hh,he,ha,ht⟩,hn⟩ := h
  exact ⟨⟨hf,hb,hl,hh,he,ha,ht⟩,fun p hp q hq t htw => bdr_mix he hq htw (hn p hp)⟩

end Pine71.Swell.Cedar
end
end CedarCard

noncomputable section
namespace Pine71.Swell.Cedar
open Finset Contact Biv DoubleCut Koala73.Geometry.HalyardP16
open scoped Classical
variable {a b u w z r p f l e c t q i j x : ℕ} {xs : List Node}


structure Brook (b u r f q a w z p l e c : ℕ) : Prop extends Basics b u a w l e where
  main : f≠2
  supply : ∃ v : ℕ → ℕ,
    (∑ t ∈ range (w+1),incrementBrook r a w z p f b u q t*v t)≤(l+1)*c ∧
      ∀ t≤w,Bands (fun j k => Mixed b u a w j e q t k) 0 (l+1) (v t)

theorem brookCard (h : pageMix b u a w l e i x xs=true)
    (ok : w≤a ∧ w≤2*p+z ∧ w≤3*p ∧ w-u≤a-b ∧ w-u≤2*(p-f)+(z-r) ∧ w-u≤3*(p-f) ∧
      q≤u ∧ q≤2*f+r ∧ r≤z ∧ 2*f≤q ∧ f≤p ∧ f≠2 ∧ f≤b ∧ q≤3*f ∧ u≤w ∧ b≤a ∧ 3≤q)
    (hc : brookCheck a w z p b u r f q i x c xs=true) :
    Brook b u r f q a w z p l e c := by
  obtain ⟨h₀,h₁,h₂,h₃,h₄,h₅,hu,hr,hz,hi,hf,hne,hd,hq,hu',hb,hq'⟩ := ok
  obtain ⟨ha',hc'⟩ := page_basic h
  refine ⟨ha',hne,oneBand (g:= incrementBrook r a w z p f b u q) (good:= fun t j r => Mixed b u a w j e q t r) (bdr u q i x xs) ?_ (fun t ht => bdr_mix ha'.positive hu ht hc')⟩
  unfold brookCheck at hc
  split at hc
  · contradiction
  rename_i v hv
  rw [range_eq_Ico]
  exact (RowPlan.scaled_sound
    (brookPlan_sound ⟨h₀,h₁,h₂⟩ ⟨h₃,h₄,h₅⟩ hu hr hz hi hf hne hd hq hu' hb)
    (Nat.zero_le _) (by omega) hv).trans (of_decide_eq_true hc)


theorem brookCardBands {bands : List LabelChain} (h : pageMixBands b u a w l e bands=true)
    (ok : w≤a ∧ w≤2*p+z ∧ w≤3*p ∧ w-u≤a-b ∧ w-u≤2*(p-f)+(z-r) ∧ w-u≤3*(p-f) ∧
      q≤u ∧ q≤2*f+r ∧ r≤z ∧ 2*f≤q ∧ f≤p ∧ f≠2 ∧ f≤b ∧ q≤3*f ∧ u≤w ∧ b≤a ∧ 3≤q)
    (hc : bandsCheck (brookPlan a w z p b u r f q) w u q l c bands=true) :
    Brook b u r f q a w z p l e c := by
  obtain ⟨h₀,h₁,h₂,h₃,h₄,h₅,hu,hr,hz,hi,hf,hne,hd,hq,hu',hb,hq'⟩ := ok
  obtain ⟨ha',hval⟩ := pageBands_basic h
  refine ⟨ha',hne,?_⟩
  exact bands_sound (good:= fun t j r => Mixed b u a w j e q t r)
    (brookPlan_sound ⟨h₀,h₁,h₂⟩ ⟨h₃,h₄,h₅⟩ hu hr hz hi hf hne hd hq hu' hb) (by omega)
    (fun p ht => hval p ht q hu) hc

end Pine71.Swell.Cedar
end
end UnitCedarOffer

section UnitWillowCard
set_option autoImplicit false
set_option maxHeartbeats 1500000
noncomputable section
namespace Pine71.Swell
open Finset Banner
open scoped Classical
variable {a b c d e h i j k l m n p q r s t u v w x y z : ℕ} {xs : List Node}

def willowCheck (a w b u q i x c : ℕ) (xs : List Node) :=
  match (ordinaryPlan a w b u q).scaled w u ((q+1)/2) 0 i x xs with
  | none => false
  | some v => decide (v ≤ c)

theorem willowBound (ha : w ≤ a) (ht : w-u ≤ a-b) (hb : b ≤ a) (hu : u ≤ w)
    (hq : 0<q) (hq' : q ≤ u) (he : ∃ c d : ℕ, 2*c+3*d=q ∧ c+d ≤ b)
    (hok : willowCheck a w b u q i x c xs=true) :
    rowSeries (count a w b u q) w u ((q+1)/2) 0 i x xs ≤ c := by
  unfold willowCheck at hok
  split at hok
  · contradiction
  rename_i z hz
  rw [decide_eq_true_eq] at hok
  rw [rowSeries_eq _ (show 0<(q+1)/2 by omega) (Nat.zero_le _)]
  have hs := RowPlan.scaled_sound (ordinaryPlan_sound ha ht hb hu hq' he) (Nat.zero_le _) (by omega) hz
  simp_rw [count_eq ha ht] at hs
  exact hs.trans hok


structure Willow (b u q a w l e c : ℕ) : Prop extends Basics b u a w l e where
  supply : ∃ r : ℕ → ℕ,
    (∑ t ∈ range (w+1),increment a w b u q t*r t)≤(l+1)*c ∧
      ∀ t≤w,Bands (fun j k => Mixed b u a w j e ((q+1)/2) t k) 0 (l+1) (r t)

theorem willowCard (h : pageMix b u a w l e i x xs=true)
    (hok : b≤a ∧ u≤w ∧ 2≤q ∧ q≤u ∧ u≤3*b)
    (hs : willowCheck a w b u q i x c xs=true) :
    Willow b u q a w l e c := by
  obtain ⟨hb,hu,hq,hk,hd⟩ := hok
  obtain ⟨ha,hc⟩ := page_basic h
  have he : ∃ j k : ℕ, 2*j+3*k=q ∧ j+k ≤ b := by
    rcases (show q%3=0 ∨ q%3=1 ∨ q%3=2 by omega) with hv|hv|hv
    · exact ⟨0,q/3,by omega⟩
    · exact ⟨2,q/3-1,by omega⟩
    exact ⟨1,q/3,by omega⟩
  refine ⟨ha,oneBand (g:= increment a w b u q) (good:= fun t j r => Mixed b u a w j e ((q+1)/2) t r) (bdr u ((q+1)/2) i x xs) ?_ (fun t ht => bdr_mix ha.positive (by omega) ht hc)⟩
  have hv := willowBound ha.large ha.residual hb hu (by omega) hk he hs
  rw [rowSeries_eq _ (by omega) (Nat.zero_le _),←range_eq_Ico] at hv
  simp_rw [count_eq ha.large ha.residual]
  exact hv


theorem willowCardBands {bands : List LabelChain} (h : pageMixBands b u a w l e bands=true)
    (hok : b≤a ∧ u≤w ∧ 2≤q ∧ q≤u ∧ u≤3*b)
    (hs : bandsCheck (ordinaryPlan a w b u q) w u ((q+1)/2) l c bands=true) :
    Willow b u q a w l e c := by
  obtain ⟨hb,hu,hq,hk,hd⟩ := hok
  obtain ⟨ha,hval⟩ := pageBands_basic h
  have he : ∃ j k : ℕ, 2*j+3*k=q ∧ j+k ≤ b := by
    rcases (show q%3=0 ∨ q%3=1 ∨ q%3=2 by omega) with hv|hv|hv
    · exact ⟨0,q/3,by omega⟩
    · exact ⟨2,q/3-1,by omega⟩
    exact ⟨1,q/3,by omega⟩
  refine ⟨ha,?_⟩
  exact bands_sound (good:= fun t j r => Mixed b u a w j e ((q+1)/2) t r)
    (ordinaryPlan_sound ha.large ha.residual hb hu hk he) (by omega)
    (fun p ht => hval p ht ((q+1)/2) (by omega)) hs

end Pine71.Swell
end
end UnitWillowCard

section UnitCedarSelect
set_option autoImplicit false
set_option linter.unusedSectionVars false

section
/-! Every interpolated polynomial must exhaust the regular sample budget. -/
set_option maxHeartbeats 2300000
set_option maxRecDepth 14000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Pine71.Swell.Cedar
open Deck
open Gauge
open Pool
open Finset Module
open scoped Classical Pointwise

variable {E Φ : Type} [Field E] [Field Φ] [Algebra E Φ]
  {S T U V W A B : Submodule E Φ} {f g h : Polynomial Φ}
  {a b c d e i j k l m n p q r s t : ℕ}
  {x y z : Φ}

variable {v : Scale Φ} {q₀ q₁ μ η α β γ ω τ κ r₀ : ℚ} {δ : Derivation ℤ Φ Φ}

open MvPolynomial Koala73.Geometry
local notation "Coord" => Fin 4
variable {φ : MvPolynomial Coord E →ₐ[E] Φ} {u : Coord → E}
  {P Q H : MvPolynomial Coord E}
  {D : Derivation ℤ (MvPolynomial Coord E) (MvPolynomial Coord E)}

variable {w₁ w₂ : Coord → ℕ} {w w' : ℕ} {B₀ : Box Coord}

open Koala73.Protocol
open Layers Census

variable {ι : Coord} {ν : Coord →₀ ℕ}

variable {d₀ : Derivation ℤ E E} {D₀ δ₀ η₀ : Derivation ℤ Φ Φ}

variable {family : Family} {J : K → Coord → E} {I₀ : Finset K} {ξ : K →+* E}
    {B₁ : Box Coord} {u₀ : E} {b₀ u₁ : ℕ} {r₁ : Rate} {basis : family.Basis}

open Tests
variable {k₀ : Type} [Field k₀] [Algebra (Polynomial k₀) E]
  [IsFractionRing (Polynomial k₀) E] [Infinite E] [CharP E 2130706433]
local notation "toE" => MvPolynomial.map (σ:=Coord) (algebraMap (Polynomial k₀) E)

theorem fuel_le (hx : floorCash u₁≤fuel b u₁) :
    1000000*((fuel b u₁:ℚ)+4)+Layers.discard b u₁ ≤ budget b u₁ := by
  have h : 720*(1000000*(fuel b u₁+4))+Tests.fee b u₁ b u₁≤720*budget b u₁ := by
    unfold fuel at *
    unfold floorCash at hx
    split_ifs at hx <;> omega
  have h' : 720*(1000000*((fuel b u₁:ℚ)+4))+(Tests.fee b u₁ b u₁:ℚ)≤720*(budget b u₁:ℚ) := by
    exact_mod_cast h
  rw [fee_eq] at h'
  unfold Layers.discard
  linarith only [h']

theorem clear_price (h : Full family J H b u₁ I₀) (g : Concrete k₀ family J)
    (hn : budget b u₁<I₀.card) (hx : floorCash u₁≤fuel b u₁) :
    1000000*((fuel b u₁:ℚ)+4) < (clearSet H J I₀).card ∧
    60000000000000000 ≤ (clearSet H J I₀).card ∧
      (vertical u₁ ≤ 7 ∨ vertical u₁ ≤ 13 ∧ 90000000000000000 ≤ (clearSet H J I₀).card ∨ vertical u₁ ≤ 19 ∧ 155000000000000000 ≤ (clearSet H J I₀).card ∨ 185000000000000000 ≤ (clearSet H J I₀).card) := by
  have hs := h.singular g.toSetup
  have hc : ((I₀.filter (fun z => eval (J z) (pderiv 3 H)=0)).card:ℚ) +
      (clearSet H J I₀).card = I₀.card := by
    exact_mod_cast card_filter_add_card_filter_not (s:=I₀)
      (fun z => eval (J z) (pderiv 3 H)=0)
  have ht : 1000000*((fuel b u₁:ℚ)+4) < (clearSet H J I₀).card := by
    linarith only [hs,hc,fuel_le hx,(Nat.cast_lt.mpr hn : (budget b u₁:ℚ)<I₀.card)]
  refine ⟨ht,?_⟩
  have h₁ : 1000000*(fuel b u₁+4) < (clearSet H J I₀).card := by exact_mod_cast ht
  unfold floorCash at hx
  split at hx
  next he => exact ⟨by omega,Or.inl (by rw [he];decide)⟩
  split at hx
  · exact ⟨by omega,Or.inr (Or.inl ⟨by unfold vertical;split <;> omega,by omega⟩)⟩
  split at hx
  · exact ⟨by omega,Or.inr (Or.inr (Or.inl ⟨by unfold vertical;split <;> omega,by omega⟩))⟩
  exact ⟨by omega,Or.inr (Or.inr (Or.inr (by omega)))⟩

theorem regular (h : Full family J H b u₁ I₀) (g : Concrete k₀ family J)
    (hn : budget b u₁<I₀.card) (hx : floorCash u₁≤fuel b u₁)
    (hp : core b u₁) (hr : ShortEq k₀ H)
    (hφ : Banner.principal φ H) (hf : Fractions φ.toRingHom) :
    ∃ (B₁ : Box Coord) (v₀ : K → Scale Φ),Tile B₁ (horizontal b u₁) (vertical u₁) ∧
      Setting B₁ H φ b u₁ 6 (clearSet H J I₀) J v₀ ((rate b u₁:ℚ)^2) (117790/6) := by
  have hs : clearSet H J I₀⊆I₀ := filter_subset _ _
  have ht := (clear_price h g hn hx).2
  have hh := h.restrict hs (card_pos.mp (by have := ht.1;omega))
  have he : ∀ z∈clearSet H J I₀,eval (J z) (pderiv 3 H)≠0 := fun z hz => (mem_filter.mp hz).2
  obtain ⟨_,_,_,_,hv,hs',_⟩ := bounds hp
  obtain ⟨B,hB⟩ := tile hv hs'
  have hT := tile_rates hh g hp hB ht hr he
  obtain ⟨v,hv⟩ := has_setting (A₀:=((rate b u₁:ℚ)^2)) (l₀:=6) hφ hf
    (h.model hB.toRoom) (by decide) (by simpa only [Nat.cast_ofNat] using hT) he
  exact ⟨B,v,hB,hv⟩

theorem select (hh : Full family J H b u₁ I₀) (g : Concrete k₀ family J)
    (hn : budget b u₁<I₀.card) (hx : floorCash u₁≤fuel b u₁)
    (hp : core b u₁) (hr : ShortEq k₀ H)
    (hm : u₁=5→ pderiv 2 (pderiv 3 H)≠0)
    (hφ : Banner.principal φ H) (hf : Fractions φ.toRingHom)
    (ρ : K→+*k₀) (h₀ : h≠0) (hroof : h∈Banner.roof φ l a w (n+1))
    (hsmall : b*a<2130706433) (hl : l<4000000)
    (hμ : 0<μ) (hk : (k:ℚ)<τ) (hτ : τ≤l)
    (hu : Banner.width H*n<6*radius u₁*(k+1))
    (hslant : ∀z∈clearSet H J I₀,slanted φ (J z) μ τ (algebraMap E Φ (lifted E (ρ z))) h) :
    1000000*((fuel b u₁:ℚ)+4) < shared l k μ τ (price b u₁ a w)
      (price b u₁ (b-1) (u₁-2)) := by
  let _ : CharP Φ 2130706433 := charP_of_injective_ringHom (algebraMap E Φ).injective _
  have hsep : φ (pderiv 3 H)≠0 := fun he =>
    partial_out hh.derivative (Ideal.mem_span_singleton.mpr ((hφ _).mp he))
  obtain ⟨δ,hd⟩ := has_shift hφ hf g.d
  obtain ⟨B,v,hB,hSet⟩ := regular hh g hn hx hp hr hφ hf
  have hv : Plane.Multiplicity φ δ (radius u₁) := by
    unfold radius
    split
    · subst u₁
      exact Plane.mixed_multiplicity hφ hf hsep hd hSet.model.law (hm rfl)
    · exact Plane.single φ δ
  have hb : H.totalDegree<2130706433 := hh.degree.le.trans_lt (hh.small.trans_lt (by decide))
  rw [←hh.degree] at hsmall
  have hguard := Plane.guarded hφ hf hsep hd hb hsmall hv hu h₀ hroof
  obtain ⟨_,_,hu₀,_,_,_,hs,ht,_⟩ := bounds hp
  let ζ : K →+* E := (lifted E).comp ρ
  have hz : ∀ z,g.d (ζ z)=0 := fun _ => g.properties.deriv.constant _
  have hsum := hSet.combined hf hd ζ.injective hz
    (fun z he => g.jets.aligned z (hh.inside (mem_filter.mp he).1))
    le_rfl (show u₁-3+1 ≤ u₁-2 by omega) h₀ hroof (hl.trans (by decide)) hμ hk hτ hguard
    hslant
  rw [hB.price_eq,hB.price_eq] at hsum
  exact lt_of_lt_of_le (clear_price hh g hn hx).1 hsum

theorem selectBF (hh : Full family J H b u₁ I₀) (g : Concrete k₀ family J)
    (hn : budget b u₁<I₀.card) (hx : floorCash u₁≤fuel b u₁)
    (hp : core b u₁) (hr : ShortEq k₀ H)
    (hm : u₁=5→ pderiv 2 (pderiv 3 H)≠0)
    (hφ : Banner.principal φ H) (hf : Fractions φ.toRingHom)
    (ρ : K→+*k₀) (h₀ : h≠0) (hroof : h∈Banner.roof φ l a w (n+1))
    (hsmall : b*a<2130706433) (hl : l<4000000)
    (hμ : 0<μ) (hk₀ : 0<k) (hk : (k:ℚ)<τ) (hτ : τ≤l)
    (hu : Banner.width H*n<6*radius u₁*(k+1))
    (hslant : ∀z∈clearSet H J I₀,slanted φ (J z) μ τ (algebraMap E Φ (lifted E (ρ z))) h) :
    1000000*((fuel b u₁:ℚ)+4) < sharpened l k μ τ (price b u₁ a w)
      (price b u₁ (b-1) (u₁-2)) := by
  let _ : CharP Φ 2130706433 := charP_of_injective_ringHom (algebraMap E Φ).injective _
  have hsep : φ (pderiv 3 H)≠0 := fun he =>
    partial_out hh.derivative (Ideal.mem_span_singleton.mpr ((hφ _).mp he))
  obtain ⟨δ,hd⟩ := has_shift hφ hf g.d
  obtain ⟨B,v,hB,hSet⟩ := regular hh g hn hx hp hr hφ hf
  have hv : Plane.Multiplicity φ δ (radius u₁) := by
    unfold radius
    split
    · subst u₁
      exact Plane.mixed_multiplicity hφ hf hsep hd hSet.model.law (hm rfl)
    · exact Plane.single φ δ
  have hb : H.totalDegree<2130706433 := hh.degree.le.trans_lt (hh.small.trans_lt (by decide))
  rw [←hh.degree] at hsmall
  have hguard := Plane.guarded hφ hf hsep hd hb hsmall hv hu h₀ hroof
  obtain ⟨_,_,hu₀,_,_,_,hs,ht,_⟩ := bounds hp
  let ζ : K →+* E := (lifted E).comp ρ
  have hz : ∀ z,g.d (ζ z)=0 := fun _ => g.properties.deriv.constant _
  have hsum := hSet.facet hf hd ζ.injective hz
    (fun z he => g.jets.aligned z (hh.inside (mem_filter.mp he).1))
    le_rfl (show u₁-3+1 ≤ u₁-2 by omega) h₀ hroof (hl.trans (by decide)) hμ hk₀ hk hτ hguard
    hslant
  rw [hB.price_eq,hB.price_eq] at hsum
  exact lt_of_lt_of_le (clear_price hh g hn hx).1 hsum

theorem rejectB (hh : Full family J H b u₁ I₀) (g : Concrete k₀ family J)
    (hn : budget b u₁<I₀.card) (hp : core b u₁) (hr : ShortEq k₀ H)
    (hm : u₁=5→ pderiv 2 (pderiv 3 H)≠0)
    (hφ : Banner.principal φ H) (hf : Fractions φ.toRingHom)
    (ρ : K→+*k₀) (h₀ : h≠0) (hroof : h∈Banner.roof φ l a w (n+1))
    (page : Basics b u₁ a w l e)
    (hs : Mixed b u₁ a w l e (Banner.width H) n r)
    (hd : d≤1031) (he : e≤m)
    (ht : ∀z∈clearSet H J I₀,∀ i j : ℕ,47234*j+d*i≤r → hazard u₁*j≤m →
      h∈Sprig.touch φ (J z) (algebraMap E Φ (lifted E (ρ z))) i (j+1)) :
    False := by
  rcases hs with hs | hs
  · obtain ⟨k,y,hu,hy,ho⟩ := hs
    obtain ⟨κ,μ,τ,hκ,hμ,hk,hτ,ha,hb,hc,hcost⟩ := ho.slope page.positive
    refine (hcost.toll hp page.bound hμ hk).not_gt
      (select hh g hn page.floor hp hr hm hφ hf ρ h₀ hroof page.small page.bound
        hμ hk hτ hu ?_)
    intro z hz i j hij
    have h₁ : 0<κ := lt_of_lt_of_le (by norm_num) hκ
    have h₂ : (d:ℚ)≤κ*μ := by rw [←ha];exact_mod_cast hd
    have h₃ : κ*(μ*τ)<r+1 := hb.trans_lt hy
    have h₄ : hazard u₁*(μ*τ)≤m := hc.trans (Nat.cast_le.mpr he)
    obtain ⟨h₅,h₆⟩ := Gauge.slant_index h₁ (by exact_mod_cast hκ : (47234:ℕ)≤κ)
      h₂ hμ.le h₃ h₄ hij
    exact ht z hz i j h₅ h₆
  · obtain ⟨k,y,hu,hy,ho⟩ := hs
    obtain ⟨κ,μ,τ,hκ,hμ,hk,hτ,ha,hb,hc,hcost⟩ := ho.slope page.positive
    have hk₀ : 0<k := by exact_mod_cast ho.step
    refine (hcost.toll hp page.bound hμ hk₀ hk).not_gt
      (selectBF hh g hn page.floor hp hr hm hφ hf ρ h₀ hroof page.small page.bound
        hμ hk₀ hk hτ hu ?_)
    intro z hz i j hij
    have h₁ : 0<κ := lt_of_lt_of_le (by norm_num) hκ
    have h₂ : (d:ℚ)≤κ*μ := by rw [←ha];exact_mod_cast hd
    have h₃ : κ*(μ*τ)<r+1 := hb.trans_lt hy
    have h₄ : hazard u₁*(μ*τ)≤m := hc.trans (Nat.cast_le.mpr he)
    obtain ⟨h₅,h₆⟩ := Gauge.slant_index h₁ (by exact_mod_cast hκ : (47234:ℕ)≤κ)
      h₂ hμ.le h₃ h₄ hij
    exact ht z hz i j h₅ h₆


end Pine71.Swell.Cedar
end
end
end UnitCedarSelect

section UnitHarvestOffer
-- HarvestOffer

set_option autoImplicit false

section HarvestOffer
section
/-! The two rational limits used at each pole node admit linear interpolation. -/
set_option maxHeartbeats 1000000
set_option maxRecDepth 14000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Pine71.Swell.Harvest
open Finset
open scoped Classical
variable {a b c d e f g h i j k l m n p q r s t u v w : ℕ}

variable {θ x y z x' y' z' R R' : ℚ}


def budget (b u : ℕ) :=
  if u=8 then
    if b=13 then 142000000000000000 else if b=14 then 160000000000000000 else
    if b=16 then 185000000000000000 else if b=17 then 182000000000000000 else Tests.income b u
  else Tests.income b u
def fuel (b u : ℕ) := budget b u/1000000 - (Tests.fee b u b u+719999999)/720000000 - 4

def cutTest (c m n t x y z r : ℕ) :=
  decide (1031*(m+n*x)*(y*z)+t*(x*r)<c*(x*r)*(y*z))

theorem cut_sound (hi : 0 < i) (hj : 0<j) (hk : 0<k) (hr : 0<r)
    (h : cutTest c m n t i j k r=true) : Cut c m n t i j k ((r:ℚ)/1031) := by
  simp only [cutTest,decide_eq_true_eq] at h
  have he : 1031*((m:ℚ)+n*i)*(j*k)+(t:ℚ)*(i*r)<(c:ℚ)*(i*r)*(j*k) := by exact_mod_cast h
  have h₁ : (0:ℚ) < i := by exact_mod_cast hi
  have h₂ : (0:ℚ)<j := by exact_mod_cast hj
  have h₃ : (0:ℚ)<k := by exact_mod_cast hk
  have h₄ : (0:ℚ)<r := by exact_mod_cast hr
  unfold Cut
  field_simp
  linarith only [he]

structure Offer (b u a w l e : ℕ) (k y : ℚ) : Prop where
  step : 0≤k
  above : 1031*k<y
  cap : y≤1031*l
  gain : Cut (fuel b u) (both b u a w l) (drift b u l)
    (1031*both b u a w l*47234) (k+1) (y-1031*k) y (y/1031)
  bend : Cut (fuel b u) (both b u a w l) (drift b u l)
    (1031*both b u a w l*hazard u) (k+1) (y-1031*k) e (y/1031)

theorem Offer.interpolate (h : 0≤θ) (h' : θ≤1) (he : 0<e)
    (h₀ : Offer b u a w l e x y) (h₁ : Offer b u a w l e x' y') :
    Offer b u a w l e (blend θ x x') (blend θ y y') := by
  have hx := h₀.step
  have hx' := h₁.step
  have hy := h₀.above
  have hy' := h₁.above
  have hp : 0<y := by linarith only [hx,hy]
  have hp' : 0<y' := by linarith only [hx',hy']
  have ht : 0<x+1 := by linarith only [hx]
  have ht' : 0<x'+1 := by linarith only [hx']
  have hz : (0:ℚ)<e := by exact_mod_cast he
  have hY : blend θ (y/1031) (y'/1031)=blend θ y y'/1031 := by unfold blend;ring
  have hS : blend θ (x+1) (x'+1)=blend θ x x'+1 := by unfold blend;ring
  have hD : blend θ (y-1031*x) (y'-1031*x') = blend θ y y'-1031*blend θ x x' := by unfold blend;ring
  constructor
  · exact (blend.self θ 0).symm.le.trans (blend.mono h h' hx hx')
  · have hd := blend.pos h h' (sub_pos.mpr hy) (sub_pos.mpr hy')
    rw [hD] at hd
    exact sub_pos.mp hd
  · exact (blend.mono h h' h₀.cap h₁.cap).trans_eq (blend.self ..)
  · have hr := Cut.interpolate h h' ht ht' (sub_pos.mpr hy) (sub_pos.mpr hy') hp hp' (by positivity) (by positivity) h₀.gain h₁.gain
    rwa [hY,hS,hD] at hr
  · have hr := Cut.interpolate h h' ht ht' (sub_pos.mpr hy) (sub_pos.mpr hy') hz hz (by positivity) (by positivity) h₀.bend h₁.bend
    rwa [hY,hS,hD,blend.self] at hr

end Pine71.Swell.Harvest
end
end

/- AsterCoastSlope71 -/
section
/-! Choose a slant with the required derivative and multiplicity costs. -/
set_option maxHeartbeats 1000000
set_option maxRecDepth 14000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Pine71.Swell.Harvest
open Finset
open scoped Classical
variable {a b c d e f g h i j k l m n p q r s t u v w : ℕ}

variable {μ τ κ y : ℚ}

def nodeTest (b u a w l e k y : ℕ) :=
  let m := both b u a w l
  let n := drift b u l
  decide (1031*k<y ∧ y≤1031*l) &&
    cutTest (fuel b u) m n (1031*m*47234) (k+1) (y-1031*k) y y &&
    cutTest (fuel b u) m n (1031*m*hazard u) (k+1) (y-1031*k) e y

theorem node_sound (he : 0<e) (h : nodeTest b u a w l e k j=true) :
    Offer b u a w l e k j := by
  simp only [nodeTest,Bool.and_eq_true,decide_eq_true_eq] at h
  obtain ⟨⟨⟨ha,hb⟩,h₀⟩,h₁⟩ := h
  have hp := Nat.sub_pos_of_lt ha
  have hx := cut_sound (Nat.succ_pos k) hp ((Nat.zero_le _).trans_lt ha) ((Nat.zero_le _).trans_lt ha) h₀
  have hy := cut_sound (Nat.succ_pos k) hp he ((Nat.zero_le _).trans_lt ha) h₁
  rw [Nat.cast_succ,Nat.cast_sub ha.le,Nat.cast_mul,Nat.cast_ofNat] at hx hy
  exact ⟨Nat.cast_nonneg _,by exact_mod_cast ha,by exact_mod_cast hb,hx,hy⟩

def Slash (c m n k : ℕ) (μ τ : ℚ) :=
  (m:ℚ)/((k+1:ℚ)*τ)+n/τ+m/(μ*τ*(τ-k))<c

theorem slash (hp : 0<y) (he : 0<e)
    (hc : Cut c m n (1031*m*47234) (k+1:ℚ) (y-1031*k) y (y/1031))
    (hd : Cut c m n (1031*m*t) (k+1:ℚ) (y-1031*k) e (y/1031)) :
    Slash c m n k (1031/max 47234 ((t:ℚ)*y/e)) (y/1031) := by
  unfold Cut at hc hd
  unfold Slash
  have he' : (0:ℚ)<e := by exact_mod_cast he
  have hR : y/1031-k=(y-1031*k)/1031 := by ring
  rw [hR,max_def]
  split
  · rename_i h
    have hq : 0<(t:ℚ)*y/e := lt_of_lt_of_le (by norm_num) h
    have hq' : (t:ℚ)≠0 := by
      intro h'
      rw [h',zero_mul,zero_div] at hq
      exact hq.false
    refine lt_of_eq_of_lt (congrArg₂ (·+·) rfl ?_) hd
    by_cases hz : y-1031*k=0
    · simp [hz]
    · push_cast
      field_simp
  · refine lt_of_eq_of_lt (congrArg₂ (·+·) rfl ?_) hc
    by_cases hz : y-1031*k=0
    · simp [hz]
    · push_cast
      field_simp

theorem Offer.slope (he : 0<e) (h : Offer b u a w l e k y) :
    ∃ κ μ τ : ℚ,47234≤κ ∧ 0<μ ∧ k<τ ∧ τ≤l ∧ 1031=κ*μ ∧
      κ*(μ*τ)=y ∧ hazard u*(μ*τ)≤e ∧
      Slash (fuel b u) (both b u a w l) (drift b u l) k μ τ := by
  have h₀ := h.above
  have h₁ := h.cap
  have hy : 0<y := lt_of_le_of_lt (by positivity) h₀
  let κ : ℚ := max 47234 ((hazard u:ℚ)*y/e)
  have hk : 47234≤κ := le_max_left ..
  have hk' : 0<κ := lt_of_lt_of_le (by norm_num) hk
  refine ⟨κ,1031/κ,y/1031,hk,by positivity,by linarith only [h₀],by linarith only [h₁],
    ?_,?_,?_,slash hy he h.gain h.bend⟩
  · field_simp
  · field_simp
  · have he' : (0:ℚ)<e := by exact_mod_cast he
    have hz : (hazard u:ℚ)*y≤κ*e := (div_le_iff₀ he').mp (le_max_right ..)
    field_simp
    linarith only [hz]

end Pine71.Swell.Harvest
end
end

/- AsterCoastToll71 -/
section
/-! A passing node leaves insufficient room for the regular sample count. -/
set_option maxHeartbeats 1000000
set_option maxRecDepth 14000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Pine71.Swell.Harvest
open Finset
open scoped Classical
variable {a b c d e f g h i j k l m n p q r s t u v w : ℕ}

open Tests
variable {μ τ : ℚ}

theorem Slash.toll (hp : core b u) (hl : l<4000000) (hμ : 0<μ) (hk : k<τ)
    (hh : Slash (fuel b u) (both b u a w l) (drift b u l) k μ τ) :
    Deck.shared l k μ τ (price b u a w) (price b u (b-1) (u-2)) ≤
      1000000*((fuel b u:ℚ)+4) := by
  let x := (k:ℚ)+1
  let D := μ*τ*(τ-k)
  have hx : 0<x := by unfold x;positivity
  have hτ := (Nat.cast_nonneg _).trans_lt hk
  have hD : 0<D := mul_pos (mul_pos hμ ((Nat.cast_nonneg _).trans_lt hk)) (sub_pos.mpr hk)
  have h₀ : 2*(l:ℚ)*price b u a w ≤ 1000000*(both b u a w l:ℚ) := by
    unfold both
    push_cast
    linarith only [mul_le_mul_of_nonneg_left (price_le hp a w)
      (show (0:ℚ)≤2*l by positivity)]
  have h₁ : x*l*price b u (b-1) (u-2) ≤ 1000000*x*(drift b u l:ℚ) := by
    unfold drift billRate
    push_cast
    linarith only [mul_le_mul_of_nonneg_left (price_le hp (b-1) (u-2))
      (show (0:ℚ)≤x*l by positivity)]
  have h₂ : (l:ℚ)≤4000000 := by exact_mod_cast hl.le
  have h₃ := add_le_add (add_le_add h₂ (div_le_div_of_nonneg_right h₀ hD.le))
    (div_le_div_of_nonneg_right (add_le_add h₀ h₁) (mul_nonneg hx.le hτ.le))
  refine h₃.trans ?_
  have he : (1000000*(both b u a w l:ℚ)+1000000*x*(drift b u l:ℚ))/(x*τ) =
      1000000*((both b u a w l:ℚ)/(x*τ)+(drift b u l:ℚ)/τ) := by
    field_simp
  rw [he,mul_div_assoc]
  change (both b u a w l:ℚ)/(x*τ)+(drift b u l:ℚ)/τ+(both b u a w l:ℚ)/D<_ at hh
  linarith only [hh]

def Suitable (b u a w l e q t r : ℕ) := ∃ (k:ℕ) (y:ℚ),
  q*t<6*radius u*(k+1) ∧ y<r+1 ∧ Offer b u a w l e k y

end Pine71.Swell.Harvest
end
end

noncomputable section
namespace Pine71.Swell.Harvest
open Finset
open scoped Classical
variable {a b c d e f g h i j k l m n p q r s t u v w : ℕ}

variable {x y : ℕ} {xs : List Node}

theorem Offer.segment (he : 0<e) (hi : i<j) (hx : x≤y) (hk : k≤j)
    (h₀ : Offer b u a w l e i x) (h₁ : Offer b u a w l e j y) :
    ∃ (s:ℕ) (z:ℚ),k≤s ∧ z<((x+(k-i)*(y-x)/(j-i):ℕ):ℚ)+1 ∧
      Offer b u a w l e s z := by
  by_cases h : k≤ i
  · refine ⟨i,x,h,?_,h₀⟩
    rw [Nat.sub_eq_zero_of_le h,zero_mul,Nat.zero_div,Nat.add_zero]
    linarith
  have hp : 0<j-i := Nat.sub_pos_of_lt hi
  let θ : ℚ := (k-i:ℕ)/(j-i:ℕ)
  have hD : (0:ℚ)<(j-i:ℕ) := by exact_mod_cast hp
  have ht : 0≤θ := by unfold θ;positivity
  have ht' : θ≤1 := by
    rw [show θ=((k-i:ℕ):ℚ)/(j-i:ℕ) from rfl,div_le_iff₀ hD,one_mul]
    exact_mod_cast (Nat.sub_le_sub_right hk i)
  have hI : blend θ i j = k := by
    have hd : (0:ℚ)<(j:ℚ)-i := sub_pos.mpr (by exact_mod_cast hi)
    unfold blend θ
    rw [Nat.cast_sub (by omega : i≤k),Nat.cast_sub hi.le]
    field_simp
    ring
  have hY : blend θ x y = (x:ℚ)+((k-i)*(y-x):ℕ)/(j-i:ℕ) := by
    unfold blend θ
    rw [Nat.cast_mul,Nat.cast_sub hx]
    ring
  refine ⟨k,blend θ x y,le_rfl,?_,hI ▸ Offer.interpolate ht ht' he h₀ h₁⟩
  rw [hY,Nat.cast_add,add_assoc]
  exact add_lt_add_right (rounded _ _ hp) _

end Pine71.Swell.Harvest
end
end HarvestOffer

section HarvestTurn
set_option autoImplicit false
set_option maxHeartbeats 480000
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 22000
noncomputable section
namespace Pine71.Swell.Harvest
open Finset
open scoped Classical
variable {a b c d e f g h i j k l m n p q r s t u v w : ℕ}
variable {θ x y z x' y' z' R R' : ℚ}

-- In the second regime, split y / (2*k*(y-1031*k)) into two convex terms.
def Turn (c m n t : ℕ) (x y z r : ℚ) :=
  (m:ℚ)/((x+1)*r)+n/r+(t/(2*x*z)+(1031/2:ℚ)*t/(y*z))<c

theorem Turn.interpolate (h : 0≤θ) (h' : θ≤1)
    (hx : 0<x) (hx' : 0<x') (hy : 0<y) (hy' : 0<y') (hz : 0<z) (hz' : 0<z')
    (hR : 0<R) (hR' : 0<R')
    (h₀ : Turn c m n t x y z R) (h₁ : Turn c m n t x' y' z' R') :
    Turn c m n t (blend θ x x') (blend θ y y') (blend θ z z') (blend θ R R') := by
  have hP : blend θ (x+1) (x'+1)=blend θ x x'+1 := by unfold blend;ring
  have hT : blend θ (2*x) (2*x')=2*blend θ x x' := by unfold blend;ring
  have hm := fraction h h' (show 0<x+1 by positivity) (show 0<x'+1 by positivity)
    hR hR' (Nat.cast_nonneg m)
  have hn := fraction h h' hR hR' zero_lt_one zero_lt_one (Nat.cast_nonneg n)
  rw [blend.self,mul_one,mul_one,mul_one] at hn
  have ht := fraction h h' (show 0<2*x by positivity) (show 0<2*x' by positivity)
    hz hz' (Nat.cast_nonneg t)
  have hu := fraction h h' hy hy' hz hz' (show (0:ℚ)≤(1031/2:ℚ)*t by positivity)
  have hs := add_le_add (add_le_add hm hn) (add_le_add ht hu)
  rw [hP,hT,blend.add,blend.add,blend.add] at hs
  exact hs.trans_lt (blend.lt h h' h₀ h₁)

theorem turn_sound (hi : 0 < i) (he : 0<e) (hj : 1031*i<j)
    (h : cutTest c m n (t*j) (i+1) (j-1031*i) (2*i*e) j=true) :
    Turn c m n t i (j-1031*i) e (j/1031) := by
  have hs := cut_sound (Nat.succ_pos i) (Nat.sub_pos_of_lt hj)
    (Nat.mul_pos (Nat.mul_pos (by decide : 0<2) hi) he) ((Nat.zero_le _).trans_lt hj) h
  have ha : (0:ℚ) < i := by exact_mod_cast hi
  have hb : (0:ℚ)<e := by exact_mod_cast he
  have hc : (1031:ℚ)*i<j := by exact_mod_cast hj
  have hd := sub_pos.mpr hc
  unfold Cut at hs
  rw [Nat.cast_sub hj.le] at hs
  push_cast at hs
  unfold Turn
  refine lt_of_eq_of_lt (congrArg₂ (·+·) rfl ?_) hs
  generalize hD : (j:ℚ)-1031*i=D at hd ⊢
  field_simp
  rw [←hD]
  ring

structure OfferF (b u a w l e : ℕ) (k y : ℚ) : Prop where
  step : 0<k
  above : 1031*k<y
  cap : y≤1031*l
  gain : Cut (fuel b u) (both b u a w l) (drift b u l)
    (1031*both b u a w l*47234) (k+1) (y-1031*k) (2062*k) (y/1031)
  bend : Turn (fuel b u) (both b u a w l) (drift b u l)
    (both b u a w l*hazard u) k (y-1031*k) e (y/1031)

theorem OfferF.interpolate (h : 0≤θ) (h' : θ≤1) (he : 0<e)
    (h₀ : OfferF b u a w l e x y) (h₁ : OfferF b u a w l e x' y') :
    OfferF b u a w l e (blend θ x x') (blend θ y y') := by
  have hx := h₀.step
  have hx' := h₁.step
  have hy := h₀.above
  have hy' := h₁.above
  have hp : 0<y := by linarith only [hx,hy]
  have hp' : 0<y' := by linarith only [hx',hy']
  have ht : 0<x+1 := by linarith only [hx]
  have ht' : 0<x'+1 := by linarith only [hx']
  have hz : (0:ℚ)<e := by exact_mod_cast he
  have hY : blend θ (y/1031) (y'/1031)=blend θ y y'/1031 := by unfold blend;ring
  have hS : blend θ (x+1) (x'+1)=blend θ x x'+1 := by unfold blend;ring
  have hD : blend θ (y-1031*x) (y'-1031*x') = blend θ y y'-1031*blend θ x x' := by unfold blend;ring
  constructor
  · exact blend.pos h h' hx hx'
  · have hd := blend.pos h h' (sub_pos.mpr hy) (sub_pos.mpr hy')
    rw [hD] at hd
    exact sub_pos.mp hd
  · exact (blend.mono h h' h₀.cap h₁.cap).trans_eq (blend.self ..)
  · have hZ : blend θ (2062*x) (2062*x')=2062*blend θ x x' := by unfold blend;ring
    have hr := Cut.interpolate h h' ht ht' (sub_pos.mpr hy) (sub_pos.mpr hy')
      (show 0<2062*x by positivity) (show 0<2062*x' by positivity) (by positivity) (by positivity) h₀.gain h₁.gain
    rwa [hZ,hY,hS,hD] at hr
  · have hr := Turn.interpolate h h' hx hx' (sub_pos.mpr hy) (sub_pos.mpr hy') hz hz (by positivity) (by positivity) h₀.bend h₁.bend
    rwa [hY,hD,blend.self] at hr


def nodeTestF (b u a w l e k y : ℕ) :=
  let m := both b u a w l
  let n := drift b u l
  decide (0<k ∧ 1031*k<y ∧ y≤1031*l) &&
    cutTest (fuel b u) m n (1031*m*47234) (k+1) (y-1031*k) (2062*k) y &&
    cutTest (fuel b u) m n (m*hazard u*y) (k+1) (y-1031*k) (2*k*e) y

theorem node_soundF (he : 0<e) (h : nodeTestF b u a w l e k j=true) :
    OfferF b u a w l e k j := by
  simp only [nodeTestF,Bool.and_eq_true,decide_eq_true_eq] at h
  obtain ⟨⟨⟨hk,ha,hb⟩,h₀⟩,h₁⟩ := h
  have hx := cut_sound (Nat.succ_pos k) (Nat.sub_pos_of_lt ha)
    (Nat.mul_pos (by decide : 0<2062) hk) ((Nat.zero_le _).trans_lt ha) h₀
  rw [Nat.cast_succ,Nat.cast_sub ha.le] at hx
  push_cast at hx
  exact ⟨by exact_mod_cast hk,by exact_mod_cast ha,by exact_mod_cast hb,hx,turn_sound hk he ha h₁⟩

def SlashF (c m n k : ℕ) (μ τ : ℚ) :=
  (m:ℚ)/((k+1:ℚ)*τ)+n/τ+m/(μ*(2*k)*(τ-k))<c

theorem slashF (hk : (0:ℚ)<k) (hp : 1031*k<y) (he : 0<e)
    (hc : Cut c m n (1031*m*47234) (k+1:ℚ) (y-1031*k) (2062*k) (y/1031))
    (hd : Turn c m n (m*t) (k:ℚ) (y-1031*k) e (y/1031)) :
    SlashF c m n k (1031/max 47234 ((t:ℚ)*y/e)) (y/1031) := by
  unfold Cut at hc
  unfold Turn at hd
  unfold SlashF
  have hh : 0<y := by linarith
  have hf := sub_pos.mpr hp
  have he' : (0:ℚ)<e := by exact_mod_cast he
  have hR : y/1031-k=(y-1031*k)/1031 := by ring
  rw [hR,max_def]
  split
  · rename_i h
    have hq : 0<(t:ℚ)*y/e := lt_of_lt_of_le (by norm_num) h
    have hq' : (t:ℚ)≠0 := by
      intro h'
      rw [h',zero_mul,zero_div] at hq
      exact hq.false
    refine lt_of_eq_of_lt (congrArg₂ (·+·) rfl ?_) hd
    push_cast
    field_simp
    <;> ring
  · refine lt_of_eq_of_lt (congrArg₂ (·+·) rfl ?_) hc
    push_cast
    field_simp
    <;> ring

theorem OfferF.slope (he : 0<e) (h : OfferF b u a w l e k y) :
    ∃ κ μ τ : ℚ,47234≤κ ∧ 0<μ ∧ k<τ ∧ τ≤l ∧ 1031=κ*μ ∧
      κ*(μ*τ)=y ∧ hazard u*(μ*τ)≤e ∧
      SlashF (fuel b u) (both b u a w l) (drift b u l) k μ τ := by
  have h₀ := h.above
  have h₁ := h.cap
  have hy : 0<y := lt_of_le_of_lt (by positivity) h₀
  let κ : ℚ := max 47234 ((hazard u:ℚ)*y/e)
  have hk : 47234≤κ := le_max_left ..
  have hk' : 0<κ := lt_of_lt_of_le (by norm_num) hk
  refine ⟨κ,1031/κ,y/1031,hk,by positivity,by linarith only [h₀],by linarith only [h₁],
    ?_,?_,?_,slashF h.step h.above he h.gain h.bend⟩
  · field_simp
  · field_simp
  · have he' : (0:ℚ)<e := by exact_mod_cast he
    have hz : (hazard u:ℚ)*y≤κ*e := (div_le_iff₀ he').mp (le_max_right ..)
    field_simp
    linarith only [hz]


open Tests
variable {μ τ : ℚ}
theorem SlashF.toll (hp : core b u) (hl : l<4000000) (hμ : 0<μ) (hk₀ : 0<k) (hk : k<τ)
    (hh : SlashF (fuel b u) (both b u a w l) (drift b u l) k μ τ) :
    Deck.sharpened l k μ τ (price b u a w) (price b u (b-1) (u-2)) ≤
      1000000*((fuel b u:ℚ)+4) := by
  let x := (k:ℚ)+1
  let D := μ*(2*k)*(τ-k)
  have hx : 0<x := by unfold x;positivity
  have hτ := (Nat.cast_nonneg _).trans_lt hk
  have hD : 0<D := mul_pos (mul_pos hμ (by positivity)) (sub_pos.mpr hk)
  have h₀ : 2*(l:ℚ)*price b u a w ≤ 1000000*(both b u a w l:ℚ) := by
    unfold both
    push_cast
    linarith only [mul_le_mul_of_nonneg_left (price_le hp a w)
      (show (0:ℚ)≤2*l by positivity)]
  have h₁ : x*l*price b u (b-1) (u-2) ≤ 1000000*x*(drift b u l:ℚ) := by
    unfold drift billRate
    push_cast
    linarith only [mul_le_mul_of_nonneg_left (price_le hp (b-1) (u-2))
      (show (0:ℚ)≤x*l by positivity)]
  have h₂ : (l:ℚ)≤4000000 := by exact_mod_cast hl.le
  have h₃ := add_le_add (add_le_add h₂ (div_le_div_of_nonneg_right h₀ hD.le))
    (div_le_div_of_nonneg_right (add_le_add h₀ h₁) (mul_nonneg hx.le hτ.le))
  refine h₃.trans ?_
  have he : (1000000*(both b u a w l:ℚ)+1000000*x*(drift b u l:ℚ))/(x*τ) =
      1000000*((both b u a w l:ℚ)/(x*τ)+(drift b u l:ℚ)/τ) := by
    field_simp
  rw [he,mul_div_assoc]
  change (both b u a w l:ℚ)/(x*τ)+(drift b u l:ℚ)/τ+(both b u a w l:ℚ)/D<_ at hh
  linarith only [hh]

def SuitableF (b u a w l e q t r : ℕ) := ∃ (k:ℕ) (y:ℚ),
  q*t<6*radius u*(k+1) ∧ y<r+1 ∧ OfferF b u a w l e k y


end Pine71.Swell.Harvest
end

set_option autoImplicit false
set_option maxHeartbeats 480000
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 22000
noncomputable section
namespace Pine71.Swell.Harvest
open Finset
open scoped Classical
variable {a b c d e f g h i j k l m n p q r s t u v w : ℕ}
variable {x y : ℕ} {xs : List Node}

theorem OfferF.segment (he : 0<e) (hi : i<j) (hx : x≤y) (hk : k≤j)
    (h₀ : OfferF b u a w l e i x) (h₁ : OfferF b u a w l e j y) :
    ∃ (s:ℕ) (z:ℚ),k≤s ∧ z<((x+(k-i)*(y-x)/(j-i):ℕ):ℚ)+1 ∧
      OfferF b u a w l e s z := by
  by_cases h : k≤ i
  · refine ⟨i,x,h,?_,h₀⟩
    rw [Nat.sub_eq_zero_of_le h,zero_mul,Nat.zero_div,Nat.add_zero]
    linarith
  have hp : 0<j-i := Nat.sub_pos_of_lt hi
  let θ : ℚ := (k-i:ℕ)/(j-i:ℕ)
  have hD : (0:ℚ)<(j-i:ℕ) := by exact_mod_cast hp
  have ht : 0≤θ := by unfold θ;positivity
  have ht' : θ≤1 := by
    rw [show θ=((k-i:ℕ):ℚ)/(j-i:ℕ) from rfl,div_le_iff₀ hD,one_mul]
    exact_mod_cast (Nat.sub_le_sub_right hk i)
  have hI : blend θ i j = k := by
    have hd : (0:ℚ)<(j:ℚ)-i := sub_pos.mpr (by exact_mod_cast hi)
    unfold blend θ
    rw [Nat.cast_sub (by omega : i≤k),Nat.cast_sub hi.le]
    field_simp
    ring
  have hY : blend θ x y = (x:ℚ)+((k-i)*(y-x):ℕ)/(j-i:ℕ) := by
    unfold blend θ
    rw [Nat.cast_mul,Nat.cast_sub hx]
    ring
  refine ⟨k,blend θ x y,le_rfl,?_,hI ▸ OfferF.interpolate ht ht' he h₀ h₁⟩
  rw [hY,Nat.cast_add,add_assoc]
  exact add_lt_add_right (rounded _ _ hp) _

end Pine71.Swell.Harvest
end
end HarvestTurn

section HarvestCard
set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 22000
noncomputable section
namespace Pine71.Swell.Harvest
open Finset
open scoped Classical
variable {a b c d e f g h i j k l m n p q r s t u v w : ℕ}
variable {x y : ℕ} {xs : List Node}


def pairTest (b u a w l e i x j y : ℕ) :=
  (nodeTest b u a w l e i x && nodeTest b u a w l e j y) ||
  (nodeTestF b u a w l e i x && nodeTestF b u a w l e j y)

def chainMix (b u a w l e i x : ℕ) : List Node → Bool
  | [] => decide (u*w/(6*radius u)≤ i) &&
      (nodeTest b u a w l e i x || nodeTestF b u a w l e i x)
  | ⟨j,y⟩ :: xs => decide (i<j ∧ x≤y) && pairTest b u a w l e i x j y &&
      chainMix b u a w l e j y xs

theorem march_mix (he : 0<e) (hk : k≤u*w/(6*radius u))
    (h : chainMix b u a w l e i x xs=true) :
    ∃ (s:ℕ) (z:ℚ), k≤s ∧ z<(march k i x xs:ℚ)+1 ∧
      (Offer b u a w l e s z ∨ OfferF b u a w l e s z) := by
  induction xs generalizing i x with
  | nil =>
    rw [chainMix,Bool.and_eq_true,decide_eq_true_eq,Bool.or_eq_true] at h
    refine ⟨i,x,hk.trans h.1,by rw [march];linarith,?_⟩
    exact h.2.imp (node_sound he) (node_soundF he)
  | cons p xs ih =>
    rcases p with ⟨j,y⟩
    rw [chainMix,Bool.and_eq_true,Bool.and_eq_true,decide_eq_true_eq] at h
    obtain ⟨⟨⟨hi,hx⟩,hj⟩,hh⟩ := h
    rw [march]
    split
    next hkj =>
      rw [pairTest,Bool.or_eq_true,Bool.and_eq_true,Bool.and_eq_true] at hj
      rcases hj with h₀|h₁
      · obtain ⟨s,z,hk,hz,ho⟩ := Offer.segment he hi hx hkj (node_sound he h₀.1) (node_sound he h₀.2)
        exact ⟨s,z,hk,hz,Or.inl ho⟩
      obtain ⟨s,z,hk,hz,ho⟩ := OfferF.segment he hi hx hkj (node_soundF he h₁.1) (node_soundF he h₁.2)
      exact ⟨s,z,hk,hz,Or.inr ho⟩
    exact ih hh

def Mixed (b u a w l e q t r : ℕ) :=
  Suitable b u a w l e q t r ∨ SuitableF b u a w l e q t r

theorem bdr_mix (he : 0<e) (hq : q≤u) (ht : t≤w)
    (h : chainMix b u a w l e i x xs=true) :
    Mixed b u a w l e q t (bdr u q i x xs t) := by
  obtain ⟨s,z,hs,hz,hh⟩ := march_mix he
    (Nat.div_le_div_right (Nat.mul_le_mul hq ht)) h
  have hr : 0<6*radius u := by unfold radius;split <;> decide
  have hx : q*t < 6*radius u*(s+1) := by
    rw [Nat.mul_comm (6*radius u)]
    exact (Nat.div_lt_iff_lt_mul hr).mp (Nat.lt_succ_of_le hs)
  exact hh.imp (fun h => ⟨s,z,hx,hz,h⟩) (fun h => ⟨s,z,hx,hz,h⟩)

def pageMix (b u a w l e i x : ℕ) (xs : List Node) :=
  decide (floorCash u≤fuel b u ∧ b*a<2130706433 ∧ a≤l ∧ l<4000000 ∧
    0<e ∧ w≤a ∧ w-u≤a-b) && chainMix b u a w l e i x xs

end Pine71.Swell.Harvest
end


set_option autoImplicit false
set_option maxHeartbeats 1600000
set_option maxRecDepth 26000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Pine71.Swell.Harvest
open Finset Banner
open scoped Classical
variable {a b c d e h i j k l m n p q r s t u v w x y z : ℕ} {cuts : List ℕ} {xs : List Node}

structure Basics (b u a w l e : ℕ) : Prop where
  floor : floorCash u≤fuel b u
  small : b*a<2130706433
  labels : a≤l
  bound : l<4000000
  positive : 0<e
  large : w≤a
  residual : w-u≤a-b

theorem page_basic (h : pageMix b u a w l e i x xs=true) :
    Basics b u a w l e ∧ chainMix b u a w l e i x xs=true := by
  rw [pageMix,Bool.and_eq_true,decide_eq_true_eq] at h
  obtain ⟨⟨hf,hb,hl,hh,he,ha,ht⟩,hn⟩ := h
  exact ⟨⟨hf,hb,hl,hh,he,ha,ht⟩,hn⟩


def pageMixBands (b u a w l e : ℕ) (bands : List LabelChain) :=
  decide (floorCash u≤fuel b u ∧ b*a<2130706433 ∧ a≤l ∧ l<4000000 ∧
    0<e ∧ w≤a ∧ w-u≤a-b) &&
    bands.all (fun p => chainMix b u a w p.j e p.i p.x p.xs)

theorem pageBands_basic {bands : List LabelChain} (h : pageMixBands b u a w l e bands=true) :
    Basics b u a w l e ∧
    ∀ p ∈ bands, ∀ q ≤ u, ∀ t≤w, Mixed b u a w p.j e q t (p.rate u q t) := by
  rw [pageMixBands,Bool.and_eq_true,decide_eq_true_eq,List.all_eq_true] at h
  obtain ⟨⟨hf,hb,hl,hh,he,ha,ht⟩,hn⟩ := h
  exact ⟨⟨hf,hb,hl,hh,he,ha,ht⟩,fun p hp q hq t htw => bdr_mix he hq htw (hn p hp)⟩

end Pine71.Swell.Harvest
end
end HarvestCard

noncomputable section
namespace Pine71.Swell.Harvest
open Finset Contact Biv DoubleCut Koala73.Geometry.HalyardP16
open scoped Classical
variable {a b u w z r p f l e c t q i j x : ℕ} {xs : List Node}


structure Brook (b u r f q a w z p l e c : ℕ) : Prop extends Basics b u a w l e where
  main : f≠2
  supply : ∃ v : ℕ → ℕ,
    (∑ t ∈ range (w+1),incrementBrook r a w z p f b u q t*v t)≤(l+1)*c ∧
      ∀ t≤w,Bands (fun j k => Mixed b u a w j e q t k) 0 (l+1) (v t)

theorem brookCard (h : pageMix b u a w l e i x xs=true)
    (ok : w≤a ∧ w≤2*p+z ∧ w≤3*p ∧ w-u≤a-b ∧ w-u≤2*(p-f)+(z-r) ∧ w-u≤3*(p-f) ∧
      q≤u ∧ q≤2*f+r ∧ r≤z ∧ 2*f≤q ∧ f≤p ∧ f≠2 ∧ f≤b ∧ q≤3*f ∧ u≤w ∧ b≤a ∧ 3≤q)
    (hc : brookCheck a w z p b u r f q i x c xs=true) :
    Brook b u r f q a w z p l e c := by
  obtain ⟨h₀,h₁,h₂,h₃,h₄,h₅,hu,hr,hz,hi,hf,hne,hd,hq,hu',hb,hq'⟩ := ok
  obtain ⟨ha',hc'⟩ := page_basic h
  refine ⟨ha',hne,oneBand (g:= incrementBrook r a w z p f b u q) (good:= fun t j r => Mixed b u a w j e q t r) (bdr u q i x xs) ?_ (fun t ht => bdr_mix ha'.positive hu ht hc')⟩
  unfold brookCheck at hc
  split at hc
  · contradiction
  rename_i v hv
  rw [range_eq_Ico]
  exact (RowPlan.scaled_sound
    (brookPlan_sound ⟨h₀,h₁,h₂⟩ ⟨h₃,h₄,h₅⟩ hu hr hz hi hf hne hd hq hu' hb)
    (Nat.zero_le _) (by omega) hv).trans (of_decide_eq_true hc)


theorem brookCardBands {bands : List LabelChain} (h : pageMixBands b u a w l e bands=true)
    (ok : w≤a ∧ w≤2*p+z ∧ w≤3*p ∧ w-u≤a-b ∧ w-u≤2*(p-f)+(z-r) ∧ w-u≤3*(p-f) ∧
      q≤u ∧ q≤2*f+r ∧ r≤z ∧ 2*f≤q ∧ f≤p ∧ f≠2 ∧ f≤b ∧ q≤3*f ∧ u≤w ∧ b≤a ∧ 3≤q)
    (hc : bandsCheck (brookPlan a w z p b u r f q) w u q l c bands=true) :
    Brook b u r f q a w z p l e c := by
  obtain ⟨h₀,h₁,h₂,h₃,h₄,h₅,hu,hr,hz,hi,hf,hne,hd,hq,hu',hb,hq'⟩ := ok
  obtain ⟨ha',hval⟩ := pageBands_basic h
  refine ⟨ha',hne,?_⟩
  exact bands_sound (good:= fun t j r => Mixed b u a w j e q t r)
    (brookPlan_sound ⟨h₀,h₁,h₂⟩ ⟨h₃,h₄,h₅⟩ hu hr hz hi hf hne hd hq hu' hb) (by omega)
    (fun p ht => hval p ht q hu) hc

end Pine71.Swell.Harvest
end
end UnitHarvestOffer

section UnitHarvestSelect
set_option autoImplicit false
set_option linter.unusedSectionVars false

section
/-! Every interpolated polynomial must exhaust the regular sample budget. -/
set_option maxHeartbeats 2300000
set_option maxRecDepth 14000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Pine71.Swell.Harvest
open Deck
open Gauge
open Pool
open Finset Module
open scoped Classical Pointwise

variable {E Φ : Type} [Field E] [Field Φ] [Algebra E Φ]
  {S T U V W A B : Submodule E Φ} {f g h : Polynomial Φ}
  {a b c d e i j k l m n p q r s t : ℕ}
  {x y z : Φ}

variable {v : Scale Φ} {q₀ q₁ μ η α β γ ω τ κ r₀ : ℚ} {δ : Derivation ℤ Φ Φ}

open MvPolynomial Koala73.Geometry
local notation "Coord" => Fin 4
variable {φ : MvPolynomial Coord E →ₐ[E] Φ} {u : Coord → E}
  {P Q H : MvPolynomial Coord E}
  {D : Derivation ℤ (MvPolynomial Coord E) (MvPolynomial Coord E)}

variable {w₁ w₂ : Coord → ℕ} {w w' : ℕ} {B₀ : Box Coord}

open Koala73.Protocol
open Layers Census

variable {ι : Coord} {ν : Coord →₀ ℕ}

variable {d₀ : Derivation ℤ E E} {D₀ δ₀ η₀ : Derivation ℤ Φ Φ}

variable {family : Family} {J : K → Coord → E} {I₀ : Finset K} {ξ : K →+* E}
    {B₁ : Box Coord} {u₀ : E} {b₀ u₁ : ℕ} {r₁ : Rate} {basis : family.Basis}

open Tests
variable {k₀ : Type} [Field k₀] [Algebra (Polynomial k₀) E]
  [IsFractionRing (Polynomial k₀) E] [Infinite E] [CharP E 2130706433]
local notation "toE" => MvPolynomial.map (σ:=Coord) (algebraMap (Polynomial k₀) E)

theorem fuel_le (hx : floorCash u₁≤fuel b u₁) :
    1000000*((fuel b u₁:ℚ)+4)+Layers.discard b u₁ ≤ budget b u₁ := by
  have h : 720*(1000000*(fuel b u₁+4))+Tests.fee b u₁ b u₁≤720*budget b u₁ := by
    unfold fuel at *
    unfold floorCash at hx
    split_ifs at hx <;> omega
  have h' : 720*(1000000*((fuel b u₁:ℚ)+4))+(Tests.fee b u₁ b u₁:ℚ)≤720*(budget b u₁:ℚ) := by
    exact_mod_cast h
  rw [fee_eq] at h'
  unfold Layers.discard
  linarith only [h']

theorem clear_price (h : Full family J H b u₁ I₀) (g : Concrete k₀ family J)
    (hn : budget b u₁<I₀.card) (hx : floorCash u₁≤fuel b u₁) :
    1000000*((fuel b u₁:ℚ)+4) < (clearSet H J I₀).card ∧
    60000000000000000 ≤ (clearSet H J I₀).card ∧
      (vertical u₁ ≤ 7 ∨ vertical u₁ ≤ 13 ∧ 90000000000000000 ≤ (clearSet H J I₀).card ∨ vertical u₁ ≤ 19 ∧ 155000000000000000 ≤ (clearSet H J I₀).card ∨ 185000000000000000 ≤ (clearSet H J I₀).card) := by
  have hs := h.singular g.toSetup
  have hc : ((I₀.filter (fun z => eval (J z) (pderiv 3 H)=0)).card:ℚ) +
      (clearSet H J I₀).card = I₀.card := by
    exact_mod_cast card_filter_add_card_filter_not (s:=I₀)
      (fun z => eval (J z) (pderiv 3 H)=0)
  have ht : 1000000*((fuel b u₁:ℚ)+4) < (clearSet H J I₀).card := by
    linarith only [hs,hc,fuel_le hx,(Nat.cast_lt.mpr hn : (budget b u₁:ℚ)<I₀.card)]
  refine ⟨ht,?_⟩
  have h₁ : 1000000*(fuel b u₁+4) < (clearSet H J I₀).card := by exact_mod_cast ht
  unfold floorCash at hx
  split at hx
  next he => exact ⟨by omega,Or.inl (by rw [he];decide)⟩
  split at hx
  · exact ⟨by omega,Or.inr (Or.inl ⟨by unfold vertical;split <;> omega,by omega⟩)⟩
  split at hx
  · exact ⟨by omega,Or.inr (Or.inr (Or.inl ⟨by unfold vertical;split <;> omega,by omega⟩))⟩
  exact ⟨by omega,Or.inr (Or.inr (Or.inr (by omega)))⟩

theorem regular (h : Full family J H b u₁ I₀) (g : Concrete k₀ family J)
    (hn : budget b u₁<I₀.card) (hx : floorCash u₁≤fuel b u₁)
    (hp : core b u₁) (hr : ShortEq k₀ H)
    (hφ : Banner.principal φ H) (hf : Fractions φ.toRingHom) :
    ∃ (B₁ : Box Coord) (v₀ : K → Scale Φ),Tile B₁ (horizontal b u₁) (vertical u₁) ∧
      Setting B₁ H φ b u₁ 6 (clearSet H J I₀) J v₀ ((rate b u₁:ℚ)^2) (117790/6) := by
  have hs : clearSet H J I₀⊆I₀ := filter_subset _ _
  have ht := (clear_price h g hn hx).2
  have hh := h.restrict hs (card_pos.mp (by have := ht.1;omega))
  have he : ∀ z∈clearSet H J I₀,eval (J z) (pderiv 3 H)≠0 := fun z hz => (mem_filter.mp hz).2
  obtain ⟨_,_,_,_,hv,hs',_⟩ := bounds hp
  obtain ⟨B,hB⟩ := tile hv hs'
  have hT := tile_rates hh g hp hB ht hr he
  obtain ⟨v,hv⟩ := has_setting (A₀:=((rate b u₁:ℚ)^2)) (l₀:=6) hφ hf
    (h.model hB.toRoom) (by decide) (by simpa only [Nat.cast_ofNat] using hT) he
  exact ⟨B,v,hB,hv⟩

theorem select (hh : Full family J H b u₁ I₀) (g : Concrete k₀ family J)
    (hn : budget b u₁<I₀.card) (hx : floorCash u₁≤fuel b u₁)
    (hp : core b u₁) (hr : ShortEq k₀ H)
    (hm : u₁=5→ pderiv 2 (pderiv 3 H)≠0)
    (hφ : Banner.principal φ H) (hf : Fractions φ.toRingHom)
    (ρ : K→+*k₀) (h₀ : h≠0) (hroof : h∈Banner.roof φ l a w (n+1))
    (hsmall : b*a<2130706433) (hl : l<4000000)
    (hμ : 0<μ) (hk : (k:ℚ)<τ) (hτ : τ≤l)
    (hu : Banner.width H*n<6*radius u₁*(k+1))
    (hslant : ∀z∈clearSet H J I₀,slanted φ (J z) μ τ (algebraMap E Φ (lifted E (ρ z))) h) :
    1000000*((fuel b u₁:ℚ)+4) < shared l k μ τ (price b u₁ a w)
      (price b u₁ (b-1) (u₁-2)) := by
  let _ : CharP Φ 2130706433 := charP_of_injective_ringHom (algebraMap E Φ).injective _
  have hsep : φ (pderiv 3 H)≠0 := fun he =>
    partial_out hh.derivative (Ideal.mem_span_singleton.mpr ((hφ _).mp he))
  obtain ⟨δ,hd⟩ := has_shift hφ hf g.d
  obtain ⟨B,v,hB,hSet⟩ := regular hh g hn hx hp hr hφ hf
  have hv : Plane.Multiplicity φ δ (radius u₁) := by
    unfold radius
    split
    · subst u₁
      exact Plane.mixed_multiplicity hφ hf hsep hd hSet.model.law (hm rfl)
    · exact Plane.single φ δ
  have hb : H.totalDegree<2130706433 := hh.degree.le.trans_lt (hh.small.trans_lt (by decide))
  rw [←hh.degree] at hsmall
  have hguard := Plane.guarded hφ hf hsep hd hb hsmall hv hu h₀ hroof
  obtain ⟨_,_,hu₀,_,_,_,hs,ht,_⟩ := bounds hp
  let ζ : K →+* E := (lifted E).comp ρ
  have hz : ∀ z,g.d (ζ z)=0 := fun _ => g.properties.deriv.constant _
  have hsum := hSet.combined hf hd ζ.injective hz
    (fun z he => g.jets.aligned z (hh.inside (mem_filter.mp he).1))
    le_rfl (show u₁-3+1 ≤ u₁-2 by omega) h₀ hroof (hl.trans (by decide)) hμ hk hτ hguard
    hslant
  rw [hB.price_eq,hB.price_eq] at hsum
  exact lt_of_lt_of_le (clear_price hh g hn hx).1 hsum

theorem selectBF (hh : Full family J H b u₁ I₀) (g : Concrete k₀ family J)
    (hn : budget b u₁<I₀.card) (hx : floorCash u₁≤fuel b u₁)
    (hp : core b u₁) (hr : ShortEq k₀ H)
    (hm : u₁=5→ pderiv 2 (pderiv 3 H)≠0)
    (hφ : Banner.principal φ H) (hf : Fractions φ.toRingHom)
    (ρ : K→+*k₀) (h₀ : h≠0) (hroof : h∈Banner.roof φ l a w (n+1))
    (hsmall : b*a<2130706433) (hl : l<4000000)
    (hμ : 0<μ) (hk₀ : 0<k) (hk : (k:ℚ)<τ) (hτ : τ≤l)
    (hu : Banner.width H*n<6*radius u₁*(k+1))
    (hslant : ∀z∈clearSet H J I₀,slanted φ (J z) μ τ (algebraMap E Φ (lifted E (ρ z))) h) :
    1000000*((fuel b u₁:ℚ)+4) < sharpened l k μ τ (price b u₁ a w)
      (price b u₁ (b-1) (u₁-2)) := by
  let _ : CharP Φ 2130706433 := charP_of_injective_ringHom (algebraMap E Φ).injective _
  have hsep : φ (pderiv 3 H)≠0 := fun he =>
    partial_out hh.derivative (Ideal.mem_span_singleton.mpr ((hφ _).mp he))
  obtain ⟨δ,hd⟩ := has_shift hφ hf g.d
  obtain ⟨B,v,hB,hSet⟩ := regular hh g hn hx hp hr hφ hf
  have hv : Plane.Multiplicity φ δ (radius u₁) := by
    unfold radius
    split
    · subst u₁
      exact Plane.mixed_multiplicity hφ hf hsep hd hSet.model.law (hm rfl)
    · exact Plane.single φ δ
  have hb : H.totalDegree<2130706433 := hh.degree.le.trans_lt (hh.small.trans_lt (by decide))
  rw [←hh.degree] at hsmall
  have hguard := Plane.guarded hφ hf hsep hd hb hsmall hv hu h₀ hroof
  obtain ⟨_,_,hu₀,_,_,_,hs,ht,_⟩ := bounds hp
  let ζ : K →+* E := (lifted E).comp ρ
  have hz : ∀ z,g.d (ζ z)=0 := fun _ => g.properties.deriv.constant _
  have hsum := hSet.facet hf hd ζ.injective hz
    (fun z he => g.jets.aligned z (hh.inside (mem_filter.mp he).1))
    le_rfl (show u₁-3+1 ≤ u₁-2 by omega) h₀ hroof (hl.trans (by decide)) hμ hk₀ hk hτ hguard
    hslant
  rw [hB.price_eq,hB.price_eq] at hsum
  exact lt_of_lt_of_le (clear_price hh g hn hx).1 hsum

theorem rejectB (hh : Full family J H b u₁ I₀) (g : Concrete k₀ family J)
    (hn : budget b u₁<I₀.card) (hp : core b u₁) (hr : ShortEq k₀ H)
    (hm : u₁=5→ pderiv 2 (pderiv 3 H)≠0)
    (hφ : Banner.principal φ H) (hf : Fractions φ.toRingHom)
    (ρ : K→+*k₀) (h₀ : h≠0) (hroof : h∈Banner.roof φ l a w (n+1))
    (page : Basics b u₁ a w l e)
    (hs : Mixed b u₁ a w l e (Banner.width H) n r)
    (hd : d≤1031) (he : e≤m)
    (ht : ∀z∈clearSet H J I₀,∀ i j : ℕ,47234*j+d*i≤r → hazard u₁*j≤m →
      h∈Sprig.touch φ (J z) (algebraMap E Φ (lifted E (ρ z))) i (j+1)) :
    False := by
  rcases hs with hs | hs
  · obtain ⟨k,y,hu,hy,ho⟩ := hs
    obtain ⟨κ,μ,τ,hκ,hμ,hk,hτ,ha,hb,hc,hcost⟩ := ho.slope page.positive
    refine (hcost.toll hp page.bound hμ hk).not_gt
      (select hh g hn page.floor hp hr hm hφ hf ρ h₀ hroof page.small page.bound
        hμ hk hτ hu ?_)
    intro z hz i j hij
    have h₁ : 0<κ := lt_of_lt_of_le (by norm_num) hκ
    have h₂ : (d:ℚ)≤κ*μ := by rw [←ha];exact_mod_cast hd
    have h₃ : κ*(μ*τ)<r+1 := hb.trans_lt hy
    have h₄ : hazard u₁*(μ*τ)≤m := hc.trans (Nat.cast_le.mpr he)
    obtain ⟨h₅,h₆⟩ := Gauge.slant_index h₁ (by exact_mod_cast hκ : (47234:ℕ)≤κ)
      h₂ hμ.le h₃ h₄ hij
    exact ht z hz i j h₅ h₆
  · obtain ⟨k,y,hu,hy,ho⟩ := hs
    obtain ⟨κ,μ,τ,hκ,hμ,hk,hτ,ha,hb,hc,hcost⟩ := ho.slope page.positive
    have hk₀ : 0<k := by exact_mod_cast ho.step
    refine (hcost.toll hp page.bound hμ hk₀ hk).not_gt
      (selectBF hh g hn page.floor hp hr hm hφ hf ρ h₀ hroof page.small page.bound
        hμ hk₀ hk hτ hu ?_)
    intro z hz i j hij
    have h₁ : 0<κ := lt_of_lt_of_le (by norm_num) hκ
    have h₂ : (d:ℚ)≤κ*μ := by rw [←ha];exact_mod_cast hd
    have h₃ : κ*(μ*τ)<r+1 := hb.trans_lt hy
    have h₄ : hazard u₁*(μ*τ)≤m := hc.trans (Nat.cast_le.mpr he)
    obtain ⟨h₅,h₆⟩ := Gauge.slant_index h₁ (by exact_mod_cast hκ : (47234:ℕ)≤κ)
      h₂ hμ.le h₃ h₄ hij
    exact ht z hz i j h₅ h₆


end Pine71.Swell.Harvest
end
end
end UnitHarvestSelect
