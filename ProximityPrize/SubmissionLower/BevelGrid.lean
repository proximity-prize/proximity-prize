import ProximityPrize.SubmissionLower.BevelQuartic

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

end Aster71.Swell
end
