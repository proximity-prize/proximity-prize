import ProximityPrize.SubmissionLower.TiltCost7113
set_option Elab.async false
set_option linter.all false

section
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

private def ln5 (n : ℕ) (k : ℕ → ℤ) : ℤ :=
  Nat.casesOn n (k 0) (fun m => k m.succ)

private theorem ln5_eq (n : ℕ) (k : ℕ → ℤ) : ln5 n k = k n := by
  cases n <;> rfl

/-- Evaluate the two signs separately when all Newton samples are nonnegative. -/
def fast5 (n : ℕ) : ℤ → ℤ → ℤ → ℤ → ℤ → ℤ
  | .ofNat a, .ofNat b, .ofNat c, .ofNat d, .ofNat e =>
    ln5 (Nat.mul n (Nat.sub n 1)) fun p =>
    ln5 (Nat.mul p (Nat.sub n 2)) fun q =>
    ln5 (Nat.mul q (Nat.sub n 3)) fun r =>
    ln5 (Nat.mul r (Nat.sub n 4)) fun s =>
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
  · simp only [ln5_eq]
    rw [Int.subNatNat_eq_coe]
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
end

section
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

private def ln6 (n : ℕ) (k : ℕ → ℤ) : ℤ :=
  Nat.casesOn n (k 0) (fun m => k m.succ)

private theorem ln6_eq (n : ℕ) (k : ℕ → ℤ) : ln6 n k = k n := by
  cases n <;> rfl

/-- Evaluate the two signs separately when all Newton samples are nonnegative. -/
def fast6 (n : ℕ) : ℤ → ℤ → ℤ → ℤ → ℤ → ℤ → ℤ
  | .ofNat a, .ofNat b, .ofNat c, .ofNat d, .ofNat e, .ofNat f =>
    ln6 (Nat.mul n (Nat.sub n 1)) fun p =>
    ln6 (Nat.mul p (Nat.sub n 2)) fun q =>
    ln6 (Nat.mul q (Nat.sub n 3)) fun r =>
    ln6 (Nat.mul r (Nat.sub n 4)) fun s =>
    ln6 (Nat.mul s (Nat.sub n 5)) fun t =>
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
  · simp only [ln6_eq]
    rw [Int.subNatNat_eq_coe]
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
end

set_option autoImplicit false
set_option maxHeartbeats 9000000
set_option maxRecDepth 24000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Bevel.Tilt
open Finset Aster71.Swell
variable {a b c d e g h i j k l m n p q r s t u v w x y z R B G Z₀ : ℕ}

def slabAt (m G B Z₀ j : ℕ) :=
  slab36 m (G+j:ℕ) (B-j:ℕ) (min ((B-j)/2) (Z₀-j)+1:ℕ)
theorem slabFits {f : ℕ → ℕ} (hd : LinearOn n (fun k => G+f k))
    (hx : LinearOn n (fun k => B-f k))
    (hn : LinearOn n (fun k => min ((B-f k)/2) (Z₀-f k)+1)) (m : ℕ) :
    SeriesFit n 5 (fun k => slabAt m G B Z₀ (f k)) := by
  have D := hd.fits
  have fx := hx.fits
  have N := hn.fits
  have M := fixed (n:=n) m
  have A := ((((fixed 3).mul M).mul (M.add (fixed 1))).add
    ((fixed 6).mul (D.sq.sub (M.mul D)))).add ((((fixed 3).mul (D.sub M)).mul fx))
  have A' := A.add (fx.mul (((fixed 2).mul fx).add (fixed 1)))
  have W := N.sub (fixed 1)
  have J := fx.add (fixed 1)
  have U := ((fixed 6).mul J).mul A'
  have V := ((fixed 3).mul (((fixed 2).mul A').add
    (J.mul (((fixed 5).mul fx).add (fixed 2))))).mul W
  have H := ((((fixed 18).mul fx).add (fixed 12)).mul W).mul (((fixed 2).mul N).sub (fixed 1))
  have P := ((fixed 24).mul N).mul W.sq
  obtain ⟨q,hq,eq⟩ := N.mul (((U.sub V).add H).sub P)
  exact ⟨q,hq.trans (by decide),eq⟩

theorem slab_panel (hh : j ≤ min B Z₀ + 1)
    (hc : j ≤ 2*Z₀+2-B ∨ 2*Z₀+2-B ≤ i) (m G : ℕ) :
    fifthPanel (slabAt m G B Z₀) i j =
      720*∑ t ∈ Ico i j, slabAt m G B Z₀ t := by
  apply fifthPanel_eq
  intro r hr
  have reach (k : ℕ) (hk : k<many (j-i) 2 r) : i+r+2*k<j := by
    have := (within (by decide : 0<2) hr).mp hk
    omega
  refine slabFits ?_ ?_ ?_ _
  · exact ⟨↑(G+(i+r)),2,fun k _ => by dsimp only;omega⟩
  · refine ⟨↑(B-(i+r)),-2,fun k hk => ?_⟩
    have := reach k hk
    dsimp only
    omega
  · rcases hc with hc|hc
    · refine ⟨↑((B-(i+r))/2+1),-1,fun k hk => ?_⟩
      have := reach k hk
      dsimp only
      omega
    · refine ⟨↑(Z₀-(i+r)+1),-2,fun k hk => ?_⟩
      have := reach k hk
      dsimp only
      omega

private def lnq (n : ℕ) (k : ℕ → ℤ) : ℤ :=
  Nat.casesOn n (k 0) (fun m => k m.succ)

private theorem lnq_eq (n : ℕ) (k : ℕ → ℤ) : lnq n k = k n := by
  cases n <;> rfl

def quick36 (w z p R m : ℕ) :=
  lnq (Nat.sub (Nat.add w z) (Nat.add (Nat.mul 2 R) 2)) fun B =>
  lnq (Nat.sub (Nat.add p z) (Nat.add R 1)) fun Z₀ =>
  lnq (Nat.add (if Nat.ble B Z₀ then B else Z₀) 1) fun n =>
  lnq (let c := Nat.sub (Nat.add (Nat.mul 2 Z₀) 2) B; if Nat.ble n c then n else c) fun l =>
  lnq (Nat.sub (Nat.add R 1) z) fun G =>
  let f := slabAt m G B Z₀
  (fifthPanel f 0 l + fifthPanel f l n) / 720

theorem totalSum (m G B Z₀ n : ℕ) :
    total36 m G B Z₀ n = ∑ j ∈ range n, slabAt m G B Z₀ j := by
  induction n with
  | zero => simp [total36]
  | succ n ih => rw [total36,ih,sum_range_succ];rfl

theorem quick36_eq (w z p R m : ℕ) : quick36 w z p R m = packed36 w z p R m := by
  unfold quick36
  simp only [lnq_eq, Nat.add_eq, Nat.sub_eq, Nat.mul_eq]
  have mEq (x y : ℕ) : (if Nat.ble x y then x else y) = min x y := by
    simp only [Nat.ble_eq]; split
    · exact (min_eq_left ‹_›).symm
    · exact (min_eq_right (Nat.le_of_not_ge ‹_›)).symm
  simp only [mEq]
  let B := w+z-(2*R+2)
  let Z₀ := p+z-(R+1)
  let n := min B Z₀+1
  let l := min n (2*Z₀+2-B)
  let f := slabAt m (R+1-z) B Z₀
  change (fifthPanel f 0 l + fifthPanel f l n) / 720 = total36 m (R+1-z) B Z₀ n
  have h : l≤n := min_le_left ..
  rw [slab_panel (i:=0) (j:=l) (B:=B) (Z₀:=Z₀) h (Or.inl (min_le_right ..)),
    slab_panel (i:=l) (j:=n) (B:=B) (Z₀:=Z₀) le_rfl (by unfold l;omega),←mul_add,
    sum_Ico_consecutive _ (by omega) h,←range_eq_Ico,totalSum]
  omega

end Aster71.Bevel.Tilt
end
