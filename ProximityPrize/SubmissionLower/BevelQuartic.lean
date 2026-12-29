import ProximityPrize.SubmissionLower.DoubleGuard
set_option linter.all false
set_option Elab.async false
set_option autoImplicit false

section BevelQuartic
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
end BevelQuartic

section BevelGrid
set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option maxRecDepth 20000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Swell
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

/-- Evaluate the two signs separately when all Newton samples are nonnegative. -/
def fast5 (n : ℕ) : ℤ → ℤ → ℤ → ℤ → ℤ → ℤ
  | .ofNat a, .ofNat b, .ofNat c, .ofNat d, .ofNat e =>
    let p := Nat.mul n (Nat.sub n 1)
    let q := Nat.mul p (Nat.sub n 2)
    let r := Nat.mul q (Nat.sub n 3)
    let s := Nat.mul r (Nat.sub n 4)
    Int.subNatNat (Nat.add (Nat.add (Nat.add (Nat.add (Nat.mul (Nat.mul 120 n) a) (Nat.mul (Nat.mul 60 p) b)) (Nat.mul (Nat.mul 20 q) (Nat.add c a))) (Nat.mul (Nat.mul 5 r) (Nat.add d (Nat.mul 3 b)))) (Nat.mul s (Nat.add (Nat.add e (Nat.mul 6 c)) a)))
      (Nat.add (Nat.add (Nat.add (Nat.mul (Nat.mul 60 p) a) (Nat.mul (Nat.mul 40 q) b)) (Nat.mul (Nat.mul 5 r) (Nat.add (Nat.mul 3 c) a))) (Nat.mul (Nat.mul 4 s) (Nat.add d b)))
  | a, b, c, d, e => newtonSum n a b c d e


private theorem nat5_add (a b : ℕ) : Nat.add a b = a+b := rfl
private theorem nat5_mul (a b : ℕ) : Nat.mul a b = a*b := rfl
private theorem nat5_sub (a b : ℕ) : Nat.sub a b = a-b := rfl

private theorem fast5_eq (n : ℕ) (a b c d e : ℤ) :
    fast5 n a b c d e = newtonSum n a b c d e := by
  unfold fast5
  split
  · rw [Int.subNatNat_eq_coe]
    simp only [nat5_add, nat5_sub, nat5_mul, Int.ofNat_eq_natCast]
    unfold newtonSum
    by_cases hn : n < 4
    · interval_cases n <;> norm_num <;> ring
    · simp only [Nat.cast_mul, Nat.cast_add, Nat.cast_ofNat]
      rw [Nat.cast_sub (by omega : 1 ≤ n),Nat.cast_sub (by omega : 2 ≤ n),Nat.cast_sub (by omega : 3 ≤ n),Nat.cast_sub (by omega : 4 ≤ n)]
      push_cast
      ring
  · rfl

def quadratureFast (f : ℕ → ℤ) (n : ℕ) :=
  fast5 n (f 0) (f 1) (f 2) (f 3) (f 4)

theorem quadratureFast_eq : quadratureFast = quadrature := by
  funext f n
  exact fast5_eq n _ _ _ _ _

def gridSum (f : ℕ → ℤ) (h i j : ℕ) (A B : ℤ) :=
  iSum (fun r =>
    quadratureFast (fun k => let t := i+r+h*k; f t*(A+B*t)) (many (j-i) h r)) h

theorem grid_eq {f : ℕ → ℤ} (hh : 0<h) (hf : Series f h i j) (A B : ℤ) :
    120*(∑ t ∈ Ico i j,f t*(A+B*t)) = gridSum f h i j A B := by
  rw [sum_Ico_eq_sum_range,residue_sum _ hh,mul_sum,gridSum,quadratureFast_eq,iSum_eq]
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

end Aster71.Swell
end
end BevelGrid
