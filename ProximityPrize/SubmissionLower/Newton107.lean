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

/-- Evaluate the two signs separately when all Newton samples are nonnegative. -/
def fast6 (n : ℕ) : ℤ → ℤ → ℤ → ℤ → ℤ → ℤ → ℤ
  | .ofNat a, .ofNat b, .ofNat c, .ofNat d, .ofNat e, .ofNat f =>
    let p := Nat.mul n (Nat.sub n 1)
    let q := Nat.mul p (Nat.sub n 2)
    let r := Nat.mul q (Nat.sub n 3)
    let s := Nat.mul r (Nat.sub n 4)
    let t := Nat.mul s (Nat.sub n 5)
    Int.subNatNat (Nat.add (Nat.mul 6 (Nat.add (Nat.add (Nat.add (Nat.add (Nat.mul (Nat.mul 120 n) a) (Nat.mul (Nat.mul 60 p) b)) (Nat.mul (Nat.mul 20 q) (Nat.add c a))) (Nat.mul (Nat.mul 5 r) (Nat.add d (Nat.mul 3 b)))) (Nat.mul s (Nat.add (Nat.add e (Nat.mul 6 c)) a)))) (Nat.mul t (Nat.add (Nat.add f (Nat.mul 10 d)) (Nat.mul 5 b))))
      (Nat.add (Nat.mul 6 (Nat.add (Nat.add (Nat.add (Nat.mul (Nat.mul 60 p) a) (Nat.mul (Nat.mul 40 q) b)) (Nat.mul (Nat.mul 5 r) (Nat.add (Nat.mul 3 c) a))) (Nat.mul (Nat.mul 4 s) (Nat.add d b)))) (Nat.mul t (Nat.add (Nat.add (Nat.mul 5 e) (Nat.mul 10 c)) a)))
  | a, b, c, d, e, f => newton6 n a b c d e f


private theorem nat6_add (a b : ℕ) : Nat.add a b = a+b := rfl
private theorem nat6_mul (a b : ℕ) : Nat.mul a b = a*b := rfl
private theorem nat6_sub (a b : ℕ) : Nat.sub a b = a-b := rfl

private theorem fast6_eq (n : ℕ) (a b c d e f : ℤ) :
    fast6 n a b c d e f = newton6 n a b c d e f := by
  unfold fast6
  split
  · rw [Int.subNatNat_eq_coe]
    simp only [nat6_add, nat6_sub, nat6_mul, Int.ofNat_eq_natCast]
    unfold newton6 newtonSum
    by_cases hn : n < 5
    · interval_cases n <;> norm_num <;> ring
    · simp only [Nat.cast_mul, Nat.cast_add, Nat.cast_ofNat]
      rw [Nat.cast_sub (by omega : 1 ≤ n),Nat.cast_sub (by omega : 2 ≤ n),Nat.cast_sub (by omega : 3 ≤ n),Nat.cast_sub (by omega : 4 ≤ n),Nat.cast_sub (by omega : 5 ≤ n)]
      push_cast
      ring
  · rfl

def sample6Fast (f : ℕ → ℤ) (n : ℕ) :=
  fast6 n (f 0) (f 1) (f 2) (f 3) (f 4) (f 5)

theorem sample6Fast_eq : sample6Fast = sample6 := by
  funext f n
  exact fast6_eq n _ _ _ _ _ _

def fifthPanel (f : ℕ → ℤ) (i j : ℕ) :=
  iSum (fun r => sample6Fast (fun k => f (i+r+2*k)) (many (j-i) 2 r)) 2

theorem fifthPanel_eq (h : ∀ r<2, SeriesFit (many (j-i) 2 r) 5 (fun k => f (i+r+2*k))) :
    fifthPanel f i j = 720*(∑ t ∈ Ico i j,f t) := by
  rw [sum_Ico_eq_sum_range,residue_sum _ (by decide : 0<2),mul_sum,fifthPanel,sample6Fast_eq,iSum_eq]
  refine sum_congr rfl fun r hr => ?_
  simp_rw [←add_assoc i r]
  exact (sample6_eq (h r (mem_range.mp hr))).symm
end Aster71.Swell
end
