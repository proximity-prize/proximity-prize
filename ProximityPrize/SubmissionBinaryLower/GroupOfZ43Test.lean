import ProximityPrize.SubmissionBinaryLower.GroupOfExteriorGraphCapture6411
import ProximityPrize.SubmissionBinaryLower.Z43Local

-- Source unit Z43Normal.lean
section UnitOfZ43Normal
namespace ProximityPrize.SubmissionBinaryLower.B6443Zero
open B6430ZeroMiddleDirect B6430Wall1Hasse2

open Polynomial ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open B6401Params (wY N Ndom)
open B6401ContactKerD B6401QuotInterp B6401KerDOrders
open B6407Table4Common B6407Table4Common.KerD45Data B6407Table4Common.KerD45Syzygy
open B6407ExteriorNative B6407TerminalResultant B6407ProfileTowerMinors B6407ZeroMiddle
open B6407NativePlace (sum_multiplicities_le_degree sum_multiplicities_eq_degree)
open B6407H16Total (nativeExceptional)
open scoped Classical BigOperators

set_option autoImplicit false
set_option maxHeartbeats 2000000
set_option maxRecDepth 5000

local notation (priority := high) "X" => Polynomial.X
local notation "K" => BinaryIRSProfile.Field
local notation "I" => BinaryIRSProfile.Index
local notation "L" => AlgebraicClosure BinaryIRSProfile.Field
local notation "E" => FractionRing K[X]


/-- If the left side has smaller local order than the first summand, it
must have precisely the order of the second, even if a cancellation
elsewhere made the order of the full right hand side large. -/
theorem z43_second {F : Type*} [Field F] [CharP F 2] (x : F) (A B D : F[X])
    (An : A ≠ 0) (eq : A = B+D)
    (lt : A.rootMultiplicity x < B.rootMultiplicity x) :
    D ≠ 0 ∧ A.rootMultiplicity x = D.rootMultiplicity x := by
  have eq2 : D = A+B := by
    rw [eq, add_comm B, add_assoc, CharTwo.add_self_eq_zero, add_zero]
  have h := rootMultiplicity_add (p:=B) (q:=D) x (by rw [←eq];exact An)
  rw [←eq] at h
  have dn : D ≠ 0 := by
    intro hn
    rw [hn,add_zero] at eq
    exact lt.ne (congrArg (fun P : F[X] => P.rootMultiplicity x) eq)
  have h2 := rootMultiplicity_add (p:=A) (q:=B) x (by rw [←eq2];exact dn)
  rw [←eq2] at h2
  exact ⟨dn,by omega⟩

theorem z43_fourth {F : Type*} [Field F] [CharP F 2] (x μ : F) (a c d v W M : F[X])
    (hn : μ ≠ 0) (an : a ≠ 0) (cn : c ≠ 0) (dn : d ≠ 0) (wn : W ≠ 0) (mn : M ≠ 0)
    (eq : C μ * (a * c * d^4) = W * M * d^4 + C μ * (a^2 * v^4))
    (lt : a.rootMultiplicity x + c.rootMultiplicity x < W.rootMultiplicity x + M.rootMultiplicity x) :
    (c.rootMultiplicity x) % 4 = (a.rootMultiplicity x) % 4 := by
  have hn' := C_ne_zero.mpr hn
  have n4 : d^4 ≠ 0 := pow_ne_zero 4 dn
  have n := mul_ne_zero hn' (mul_ne_zero (mul_ne_zero an cn) n4)
  have e := rootMultiplicity_mul (x := x) n
  rw [rootMultiplicity_C_ne_zero _ hn, zero_add, rootMultiplicity_mul (mul_ne_zero (mul_ne_zero an cn) n4),
      rootMultiplicity_mul (mul_ne_zero an cn),rootMultiplicity_pow_eq _ dn] at e
  have h := rootMultiplicity_mul (x := x) (mul_ne_zero (mul_ne_zero wn mn) n4)
  rw [rootMultiplicity_mul (mul_ne_zero wn mn), rootMultiplicity_pow_eq _ dn] at h
  obtain ⟨vn4,hv⟩ := z43_second x _ _ _ n eq (by rw [e,h];omega)
  have vn : v ≠ 0 := by
    intro z
    apply vn4
    rw [z,zero_pow (by decide),mul_zero,mul_zero]
  rw [e,rootMultiplicity_mul vn4, rootMultiplicity_C_ne_zero _ hn,zero_add,
    rootMultiplicity_mul (mul_ne_zero (pow_ne_zero 2 an) (pow_ne_zero 4 vn)),
    rootMultiplicity_pow_eq _ an,rootMultiplicity_pow_eq _ vn] at hv
  omega

noncomputable def z43_poly {F : Type*} [Field F] (s : Finset F) : F[X] :=
  ∏ x ∈ s, (X-C x)

theorem z43_poly_n {F : Type*} [Field F] (s : Finset F) :
    z43_poly s ≠ 0 :=
  Finset.prod_ne_zero_iff.mpr fun _ _ => X_sub_C_ne_zero _

theorem z43_poly_deg {F : Type*} [Field F] (s : Finset F) :
    (z43_poly s).natDegree = s.card :=
  natDegree_finsetProd_X_sub_C_eq_card s (fun a => a)

theorem z43_poly_ord {F : Type*} [Field F] (s : Finset F) (x : F) :
    (z43_poly s).rootMultiplicity x = if x ∈ s then 1 else 0 := by
  induction s using Finset.induction_on with
  | empty => simp [z43_poly]
  | @insert a s ha ih =>
    have h : z43_poly (insert a s) = (X-C a) * z43_poly s := Finset.prod_insert ha
    rw [h,rootMultiplicity_mul (mul_ne_zero (X_sub_C_ne_zero a) (z43_poly_n s)),ih,
      rootMultiplicity_X_sub_C]
    by_cases he : x = a
    · simp [he,ha]
    · simp [he]

theorem z43_dvd {F : Type*} [Field F] [IsAlgClosed F] {p q : F[X]} (pn : p ≠ 0)
    (qn : q ≠ 0) (hh : ∀ x : F, p.rootMultiplicity x ≤ q.rootMultiplicity x) : p ∣ q := by
  apply ((IsAlgClosed.splits p).dvd_iff_roots_le_roots pn qn).mpr
  rw [Multiset.le_iff_count]
  intro x
  rw [count_roots,count_roots]
  exact hh x

theorem z43_gradient {F : Type*} [Field F] [CharP F 2] (a c M W P₀ V Z₀ U₀ H : F[X])
    (fr : P₀ = a * V^4 + c * W^4) (grad : (a*c).derivative = W)
    (factor : P₀ * Z₀^12 * U₀^7 = a * M^11 * H) :
    a^2 * M^10 * (M*(H*U₀)).derivative = W^5 * Z₀^12 * U₀^8 := by
  have g : (a*P₀).derivative = W^5 := by
    rw [show a*P₀ = a^2 * V^4 + a*c * W^4 by rw [fr]; ring,
        derivative_add,derivative_mul,derivative_mul,char2_derivative_sq,
        char2_derivative_pow4,char2_derivative_pow4,grad]
    ring
  have h : a^2 * M^10 * (M*(H*U₀)) = a * P₀ * Z₀^12 * U₀^8 := by
    linear_combination -(a*U₀) * factor
  have d0 : ∀ (P : F[X]) (k : ℕ), (P^(2*k)).derivative = 0 := by
    intro P k
    rw [mul_comm,pow_mul,char2_derivative_sq]
  have dz : (Z₀^12).derivative = 0 := d0 Z₀ 6
  have du : (U₀^8).derivative = 0 := d0 U₀ 4
  have dm : (M^10).derivative = 0 := d0 M 5
  have d := congrArg derivative h
  rw [derivative_mul,derivative_mul,char2_derivative_sq,dm] at d
  conv_rhs at d => rw [derivative_mul, derivative_mul, g, dz, du]
  simpa only [zero_mul,mul_zero,zero_add,add_zero] using d

end ProximityPrize.SubmissionBinaryLower.B6443Zero
end UnitOfZ43Normal

-- Source unit Z43Test.lean
section UnitOfZ43Test
namespace ProximityPrize.SubmissionBinaryLower.B6443Zero
open B6430ZeroMiddleDirect B6430Wall1Hasse2

open Polynomial ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open B6401Params (wY N Ndom)
open B6401ContactKerD B6401QuotInterp B6401KerDOrders
open B6407Table4Common B6407Table4Common.KerD45Data B6407Table4Common.KerD45Syzygy
open B6407ExteriorNative B6407TerminalResultant B6407ProfileTowerMinors B6407ZeroMiddle
open B6407NativePlace (sum_multiplicities_le_degree sum_multiplicities_eq_degree)
open B6407H16Total (nativeExceptional)
open scoped Classical BigOperators

set_option autoImplicit false
set_option maxHeartbeats 2000000
set_option maxRecDepth 5000

local notation (priority := high) "X" => Polynomial.X
local notation "K" => BinaryIRSProfile.Field
local notation "I" => BinaryIRSProfile.Index
local notation "L" => AlgebraicClosure BinaryIRSProfile.Field
local notation "E" => FractionRing K[X]


/-- Local arithmetic at a simple k=1 root outside the residual factor. -/
def z43clean (A m : ℕ) : Prop :=
  0 < A ∧ ∃ w : ℕ, A ≤ w ∧ m + 2*A + 2 = 5*w ∧
    w % 4 = (2*A+2) % 4 ∧ (A < w → A % 4 = 1)

/-- Local arithmetic outside the roots of the k=1 and residual factors. -/
def z43other (A m : ℕ) : Prop :=
  m ≤ 3*A ∨ (4 ∣ A ∧ ∃ q : ℕ, m = 3*A + 20*q)

theorem z43_clean_32 (A m : ℕ) (h : z43clean A m) (dv : 32 ∣ m) : 64 ≤ m := by
  obtain ⟨_,w,_,_,_,_⟩ := h
  omega

theorem z43_clean_64 (A m : ℕ) (h : z43clean A m) (dv : 64 ∣ m) : 464 ≤ 3*m + 16*A := by
  obtain ⟨_,w,_,_,_,_⟩ := h
  by_cases h64 : m = 64
  · have hb : 17 ≤ A := by omega
    omega
  by_cases h128 : m = 128
  · have hb : 5 ≤ A := by omega
    omega
  omega

theorem z43_exterior_loss (A m k r : ℕ) (h : z43other A m) (hk : k < 5)
    (dv : 2^k ∣ m) (loss : m ≤ r + 2^k) : 4*m ≤ 12*A + 5*r := by
  rcases h with hu | ⟨ha,q,hq⟩
  · omega
  have hk' : 2^k ≤ 16 := Nat.pow_le_pow_right (by decide) (show k ≤ 4 by omega)
  by_cases z : A = 0
  · interval_cases k <;> norm_num at dv loss <;> omega
  · omega

/-- Only use the first nonzero test. The vanishing tests of lower order
force divisibility at unit roots by precisely the needed power of two. -/
theorem z43_loc {F : Type*} [Field F] [CharP F 2]
    (x : F) (J D₀ : F[X]) (k A e : ℕ) (p : Prop) [Decidable p]
    (jn : J ≠ 0) (hk : k < 5) (lt : ∀ i, i < k → hasseD (2^i) J D₀ = 0)
    (nr : hasseD (2^k) J D₀ ≠ 0)
    (good : p → z43clean A (J.rootMultiplicity x))
    (other : ¬p → e = 0 → z43other A (J.rootMultiplicity x))
    (unit : e = 0 → 0 < J.rootMultiplicity x → D₀.eval x ≠ 0) :
    4 * (J.rootMultiplicity x) ≤ 12*A + (if p then 52 else 0) +
      64 * e + 5 * ((hasseD (2^k) J D₀).rootMultiplicity x) := by
  have loss := order43_R x J D₀ _ nr
  have hk' : 2^k ≤ 16 := Nat.pow_le_pow_right (by decide) (show k ≤ 4 by omega)
  by_cases he : e = 0
  · by_cases hp : p
    · have hA := (good hp).1
      rw [ite_eq_left hp]
      omega
    · by_cases hz : 0 < J.rootMultiplicity x
      · have d := order43_div x J D₀ jn (unit he hz) k lt
        have h := z43_exterior_loss A _ k _ (other hp he) hk d loss
        omega
      · omega
  · omega

theorem z43_test {F : Type*} [Field F] [CharP F 2] [IsAlgClosed F]
    (a J D₀ H : F[X]) (s : Finset F) (b : ℕ) (jn : J ≠ 0)
    (dep : D₀.natDegree ≤ b)
    (cap : ∀ i, (hasseD i J D₀).natDegree ≤ D₀.natDegree+b)
    (good : ∀ x ∈ s, z43clean (a.rootMultiplicity x) (J.rootMultiplicity x) ∧ D₀.eval x ≠ 0)
    (other : ∀ x ∉ s, H.rootMultiplicity x = 0 →
      z43other (a.rootMultiplicity x) (J.rootMultiplicity x))
    (unit : ∀ x, H.rootMultiplicity x = 0 → 0 < J.rootMultiplicity x → D₀.eval x ≠ 0) :
    4 * J.natDegree ≤ 12 * a.natDegree + 52 * s.card + 64 * H.natDegree + 5 * (D₀.natDegree+b) ∨
    32 * s.card ≤ 2*b ∨
    128 * s.card ≤ J.natDegree ∨ 272 * s.card ≤ 16 * a.natDegree + 6*b := by
  by_cases some : ∃ k : ℕ, k < 5 ∧ hasseD (2^k) J D₀ ≠ 0
  · left
    let k := Nat.find some
    obtain ⟨hk,nr⟩ : k < 5 ∧ hasseD (2^k) J D₀ ≠ 0 := Nat.find_spec some
    have lt : ∀ i, i < k → hasseD (2^i) J D₀ = 0 := by
      intro i hi
      by_contra hn
      exact Nat.find_min some hi ⟨by omega,hn⟩
    let roots := J.roots.toFinset
    have pt (x : F) (_ : x ∈ roots) :=
      z43_loc x J D₀ k (a.rootMultiplicity x) (H.rootMultiplicity x) (x ∈ s) jn hk lt nr
        (fun hx => (good x hx).1) (other x) (unit x)
    have h := Finset.sum_le_sum pt
    simp only [Finset.sum_add_distrib, ← Finset.mul_sum] at h
    have hcard : (∑ x ∈ roots, if x ∈ s then (52:ℕ) else 0) ≤ s.card * 52 := by
      rw [← Finset.sum_filter, Finset.sum_const,smul_eq_mul]
      exact Nat.mul_le_mul_right _ (Finset.card_le_card fun _ h => (Finset.mem_filter.mp h).2)
    have hJ := sum_multiplicities_eq_degree J roots (by exact Finset.Subset.refl _)
    have ha := sum_multiplicities_le_degree a roots
    have hh := sum_multiplicities_le_degree H roots
    have hr := (sum_multiplicities_le_degree (hasseD (2^k) J D₀) roots).trans (cap _)
    omega
  · right
    have lo : ∀ i, i < 5 → hasseD (2^i) J D₀ = 0 := by
      intro i hi
      by_contra hn
      exact some ⟨i,hi,hn⟩
    by_cases hz : hasseD 32 J D₀ = 0
    · right
      have lo6 : ∀ i, i < 6 → hasseD (2^i) J D₀ = 0 := by
        intro i hi
        by_cases hi5 : i = 5
        · subst i
          exact hz
        exact lo i (by omega)
      by_cases hz64 : hasseD 64 J D₀ = 0
      · left
        have lo7 : ∀ i, i < 7 → hasseD (2^i) J D₀ = 0 := by
          intro i hi
          by_cases hi6 : i=6
          · subst i; exact hz64
          exact lo6 i (by omega)
        have pt : ∀ x ∈ s, 128 ≤ J.rootMultiplicity x := by
          intro x hx
          have div : 128 ∣ J.rootMultiplicity x := order43_div x J D₀ jn (good x hx).2 7 lo7
          have old := z43_clean_32 _ _ (good x hx).1 (by omega)
          omega
        have h := (Finset.sum_le_sum pt).trans (sum_multiplicities_le_degree J s)
        simpa only [Finset.sum_const,smul_eq_mul,mul_comm] using h
      · right
        have pt : ∀ x ∈ s, 272 ≤ 16 * a.rootMultiplicity x +
            3 * (hasseD 64 J D₀).rootMultiplicity x := by
          intro x hx
          have cost := z43_clean_64 _ _ (good x hx).1
            (order43_div x J D₀ jn (good x hx).2 6 lo6)
          have loss := order43_R x J D₀ 64 hz64
          omega
        have h := Finset.sum_le_sum pt
        simp only [Finset.sum_add_distrib, Finset.sum_const,smul_eq_mul,← Finset.mul_sum] at h
        have ha := sum_multiplicities_le_degree a s
        have hr := (sum_multiplicities_le_degree (hasseD 64 J D₀) s).trans (cap 64)
        omega
    · left
      have pt : ∀ x ∈ s, 32 ≤ (hasseD 32 J D₀).rootMultiplicity x := by
        intro x hx
        have h64 := z43_clean_32 _ _ (good x hx).1 (order43_div x J D₀ jn (good x hx).2 5 lo)
        have loss := order43_R x J D₀ 32 hz
        omega
      have h := (Finset.sum_le_sum pt).trans
        ((sum_multiplicities_le_degree _ s).trans (cap 32))
      rw [Finset.sum_const,smul_eq_mul,mul_comm] at h
      omega
theorem z43_unit1 {F : Type*} [Field F] (p : F[X]) (x : F)
    (hp : p ≠ 0) (h1 : p.rootMultiplicity x = 1) :
    p.derivative.eval x ≠ 0 := by
  have hdvd : (X - C x) ^ 1 ∣ p := h1 ▸ pow_rootMultiplicity_dvd p x
  rw [pow_one] at hdvd
  rcases hdvd with ⟨q, hq⟩
  have hqn : q.eval x ≠ 0 := by
    intro hqz
    have hqdvd : X - C x ∣ q := dvd_iff_isRoot.mpr hqz
    have h2 : (X - C x) ^ 2 ∣ p := by
      rw [hq, sq]
      exact mul_dvd_mul_left _ hqdvd
    have hle := (Polynomial.le_rootMultiplicity_iff hp).mpr h2
    omega
  have hev : p.derivative.eval x ≠ 0 := by
    rw [hq, derivative_mul, derivative_sub, derivative_X, derivative_C, sub_zero, one_mul,
      eval_add, eval_mul, eval_sub, eval_X, eval_C, sub_self, zero_mul, add_zero]
    exact hqn
  exact hev


/-- The locator cancellation turns the entire derivative budget into twice
the small residual-plus-one-site degree. -/
theorem z43_bounded {F : Type*} [Field F] [CharP F 2] [IsAlgClosed F]
    (M a H : F[X]) (μ : F) (s : Finset F) (t h : ℕ)
    (mn : M ≠ 0) (hn : H ≠ 0) (nn : μ ≠ 0)
    (lin : ∀ i, M.coeff i ≠ 0 → ∃ k : ℕ, i = 2^k)
    (md : M.derivative = C μ)
    (hd : H.natDegree ≤ h) (ad : a.natDegree ≤ t)
    (room : 12*t + 58*s.card + 70*h < 4 * M.natDegree)
    (balance : 120*t + 28*(s.card+h) ≤ 17*M.natDegree)
    (jn : (M*(H*z43_poly s)).derivative ≠ 0)
    (one : ∀ x ∈ s, H.rootMultiplicity x = 0 →
      z43clean (a.rootMultiplicity x) ((M*(H*z43_poly s)).derivative.rootMultiplicity x))
    (other : ∀ x ∉ s, H.rootMultiplicity x = 0 →
      z43other (a.rootMultiplicity x) ((M*(H*z43_poly s)).derivative.rootMultiplicity x)) :
    120 * (s.filter fun x => H.rootMultiplicity x = 0).card ≤
      M.natDegree + s.card + h := by
  let clean := s.filter fun x => H.rootMultiplicity x = 0
  let B := H * z43_poly s
  let J := (M*B).derivative
  have bn : B ≠ 0 := mul_ne_zero hn (z43_poly_n s)
  have bd : B.natDegree ≤ s.card + h := by
    unfold B
    rw [natDegree_mul hn (z43_poly_n _),z43_poly_deg]
    omega
  have jd : J.natDegree ≤ M.natDegree + s.card + h := by
    have d := natDegree_derivative_le (M*B)
    rw [natDegree_mul mn bn] at d
    unfold J
    omega
  have eq : J = M * B.derivative + C μ * B := by rw [←md,add_comm]; exact derivative_mul
  have sd : (C μ * B).natDegree ≤ s.card + h := by
    rw [natDegree_mul (C_ne_zero.mpr nn) bn,natDegree_C,zero_add]; exact bd
  have cap (i : ℕ) := order43_cap M J B.derivative (C μ * B) i lin eq (s.card+h)
    ((natDegree_derivative_le B).trans ((Nat.sub_le _ _).trans bd)) sd
  have good : ∀ x ∈ clean, z43clean (a.rootMultiplicity x) (J.rootMultiplicity x) ∧
        B.derivative.eval x ≠ 0 := by
    intro x hx
    obtain ⟨hs,hx⟩ := Finset.mem_filter.mp hx
    refine ⟨one x hs hx,z43_unit1 B x bn ?_⟩
    rw [rootMultiplicity_mul bn,hx,z43_poly_ord,ite_eq_left hs]
  have rest : ∀ x ∉ clean, H.rootMultiplicity x = 0 →
      z43other (a.rootMultiplicity x) (J.rootMultiplicity x) := by
    intro x hx hh
    exact other x (fun p => hx (Finset.mem_filter.mpr ⟨p,hh⟩)) hh
  have unit : ∀ x, H.rootMultiplicity x = 0 → 0 < J.rootMultiplicity x →
      B.derivative.eval x ≠ 0 := by
    intro x hh hj
    by_cases hs : x ∈ s
    · exact (good x (Finset.mem_filter.mpr ⟨hs,hh⟩)).2
    have ben : B.eval x ≠ 0 := by
      intro hx
      have hB := (rootMultiplicity_pos bn).mpr (show B.IsRoot x from hx)
      rw [rootMultiplicity_mul bn,hh,z43_poly_ord,ite_eq_right hs] at hB
      omega
    intro be
    have hv : J.eval x = 0 := (rootMultiplicity_pos jn).mp hj
    rw [eq,eval_add,eval_mul,be,mul_zero,zero_add,eval_mul,eval_C] at hv
    exact (mul_ne_zero nn ben) hv
  have dep := (natDegree_derivative_le B).trans ((Nat.sub_le _ _).trans bd)
  change 120 * clean.card ≤ _
  rcases z43_test a J B.derivative H clean (s.card+h) jn dep cap good rest unit with lose|little|high|bounded
  · by_cases emp : clean.card = 0
    · rw [emp]; omega
    have cc : clean.card ≤ s.card := Finset.card_filter_le _ _
    obtain ⟨x,hx⟩ := Finset.card_pos.mp (Nat.pos_of_ne_zero emp)
    have db : B.derivative ≠ 0 := fun z => (good x hx).2 (by rw [z,eval_zero])
    have jl : M.natDegree + B.derivative.natDegree ≤ J.natDegree := by
      rw [eq,natDegree_add_eq_left_of_natDegree_lt (by rw [natDegree_mul mn db]; omega),
        natDegree_mul mn db]
    omega
  · omega
  · omega
  · omega
end ProximityPrize.SubmissionBinaryLower.B6443Zero
end UnitOfZ43Test
