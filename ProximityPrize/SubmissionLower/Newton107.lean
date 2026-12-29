import ProximityPrize.SubmissionLower.BevelQuartic
set_option Elab.async false
set_option linter.all false
set_option autoImplicit false
set_option maxHeartbeats 12000000
set_option maxRecDepth 24000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Swell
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
end Aster71.Swell
end
