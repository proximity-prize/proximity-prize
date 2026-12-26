import ProximityPrize.SubmissionLower.BevelRows

/-! A quadrature rule on finite progressions, with no polynomial extrapolation
assumptions outside the interval being summed. -/
set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option maxRecDepth 20000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Swell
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

end Aster71.Swell
end
