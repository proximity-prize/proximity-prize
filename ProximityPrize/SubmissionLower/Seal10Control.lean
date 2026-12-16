import ProximityPrize.SubmissionLower.Seal10Banks
import ProximityPrize.SubmissionLower.R6966ProofSpreadInterval

/-!
The middle terminal bank at agreement 179526. We retain full multiplicity
at every miss after stripping a graph, and use only the misses in pricing
the residual space. This allows one cut depth per order and graph degree.
-/
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 1400000
set_option maxRecDepth 20000
set_option backward.isDefEq.respectTransparency false
set_option maxSynthPendingDepth 24

namespace Koala6980.Part44
noncomputable section
open Research6966 Finset Polynomial Module
open Research6966.Pade (Row Controls misses)
open Research6966.PadeRank (Plane box mem_box)
open Research6966.TerminalProjection (fibrePoint)
open scoped Polynomial

section Rank
variable {K : Type*} [Field K]

/-- Restrict a space to a line or graph. The image consists of multiples
of a single ordinate divisor. Only an upper bound on the kernel is needed. -/
private theorem split_rank (V T : Submodule K (Plane K))
    [FiniteDimensional K V] [FiniteDimensional K T]
    (f : Plane K →ₗ[K] K[X]) (d : Plane K) (ys : Finset K) (r b : ℕ)
    (cap : ∀ P ∈ V, f P ≠ 0 → (f P).natDegree < b)
    (div : ∀ P ∈ V, (∏ y ∈ ys, (Polynomial.X - C y : K[X])) ^ r ∣ f P)
    (ker : ∀ P ∈ V, f P = 0 → ∃ Q ∈ T, d * Q = P) :
    finrank K V ≤ (b - r * ys.card) + finrank K T := by
  classical
  let g := f.domRestrict V
  let D : K[X] := (∏ y ∈ ys, (Polynomial.X - C y : K[X])) ^ r
  have dn : D ≠ 0 :=
    pow_ne_zero _ (prod_ne_zero_iff.mpr (fun y _ => X_sub_C_ne_zero y))
  have dd : D.natDegree = r * ys.card := by
    dsimp only [D]
    rw [natDegree_pow, natDegree_prod _ _ (fun y _ => X_sub_C_ne_zero y)]
    simp [Nat.mul_comm]
  let U := degreeLT K (b - r * ys.card)
  have image : g.range ≤ U.map (Algebra.lmul K K[X] D) := by
    rintro _ ⟨P, rfl⟩
    obtain ⟨Q, eq⟩ := div P.val P.property
    change f P.val = D * Q at eq
    refine ⟨Q, ?_, eq.symm⟩
    by_cases z : Q = 0
    · rw [z]
      exact U.zero_mem
    have bound := cap P.val P.property (by rw [eq]; exact mul_ne_zero dn z)
    rw [eq, natDegree_mul dn z, dd] at bound
    apply mem_degreeLT.mpr
    rw [degree_eq_natDegree z, Nat.cast_lt]
    omega
  have dimU : finrank K U = b - r * ys.card := by
    simpa [U] using (degreeLTEquiv K (b - r * ys.card)).finrank_eq
  have img : finrank K g.range ≤ finrank K U :=
    (Submodule.finrank_mono image).trans (Submodule.finrank_map_le _ _)
  let M := T.map (Algebra.lmul K (Plane K) d)
  let inc : g.ker →ₗ[K] M :=
    (V.subtype.comp g.ker.subtype).codRestrict M (by
      intro x
      obtain ⟨Q, hQ, eq⟩ := ker x.val.val x.val.property x.property
      exact ⟨Q, hQ, eq⟩)
  have inj : Function.Injective inc := by
    intro x y eq
    have e := congrArg (fun z : M => (z : Plane K)) eq
    exact Subtype.ext (Subtype.ext e)
  have null : finrank K g.ker ≤ finrank K T :=
    (LinearMap.finrank_le_finrank_of_injective inj).trans (Submodule.finrank_map_le _ _)
  have dims : finrank K g.range + finrank K g.ker = finrank K V :=
    g.finrank_range_add_finrank_ker
  rw [← dims]
  exact Nat.add_le_add (img.trans_eq dimU) null

private theorem coeff_cap {P : Plane K} {b j z : ℕ} (mem : P ∈ box K b j)
    (nz : P.coeff z ≠ 0) : (P.coeff z).natDegree + z < b := by
  have top : (P.coeff z).coeff (P.coeff z).natDegree ≠ 0 := by
    rw [coeff_natDegree]
    exact leadingCoeff_ne_zero.mpr nz
  by_contra bad
  apply top
  apply mem z (P.coeff z).natDegree
  simp only [PadeRank.positions, mem_filter, mem_product, mem_range]
  omega

/-- Filtering by highest slope coefficient works for arbitrary chosen
slopes and includes the case of an empty ordinate set. -/
theorem slope_rank (s : Finset K) (v : K → K) (k b j : ℕ)
    (V : Submodule K (Plane K)) (sub : V ≤ box K b j)
    (contact : ∀ P ∈ V, ∀ y ∈ s, P ∈ (fibrePoint y (v y)) ^ k) :
    finrank K V ≤ ∑ z ∈ range j, ((b - z) - (k - z) * s.card) := by
  classical
  induction j generalizing V with
  | zero =>
    have eq : V = ⊥ := by
      apply eq_bot_iff.mpr
      intro P hP
      change P = 0
      by_contra nz
      exact Nat.not_lt_zero _ ((mem_box nz).mp (sub hP)).2
    rw [eq, finrank_bot, Finset.sum_range_zero]
  | succ j ih =>
    let f : Plane K →ₗ[K] K[X] := (Polynomial.lcoeff K[X] j).restrictScalars K
    let T := V ⊓ f.ker
    have cap (P : Plane K) (hP : P ∈ V) : P.natDegree ≤ j := by
      by_cases nz : P = 0
      · simp [nz]
      exact Nat.le_of_lt_succ ((mem_box nz).mp (sub hP)).2
    have fit : T ≤ box K b j := by
      intro P hP
      by_cases zero : P = 0
      · rw [zero]
        exact (box K b j).zero_mem
      have bound := (mem_box zero).mp (sub hP.1)
      apply (mem_box zero).mpr
      refine ⟨bound.1, lt_of_le_of_ne (cap P hP.1) ?_⟩
      intro eq
      have van : P.coeff j = 0 := hP.2
      rw [← eq, coeff_natDegree] at van
      exact leadingCoeff_ne_zero.mpr zero van
    letI : FiniteDimensional K V := Submodule.finiteDimensional_of_le sub
    letI : FiniteDimensional K T := Submodule.finiteDimensional_of_le fit
    rw [sum_range_succ, add_comm]
    refine (split_rank V T f 1 s (k - j) (b - j) ?_ ?_ ?_).trans
      (Nat.add_le_add_left (ih T fit (fun P h => contact P h.1)) _)
    · intro P hP nz
      have bound := coeff_cap (z := j) (sub hP) nz
      change (P.coeff j).natDegree < b - j
      omega
    · intro P hP
      rw [← Finset.prod_pow]
      apply Finset.prod_dvd_of_coprime
      · intro x _ y _ ne
        apply IsCoprime.pow
        exact Polynomial.isCoprime_X_sub_C_of_isUnit_sub (sub_ne_zero.mpr ne).isUnit
      · intro y hy
        have pe := (PadeJetOrder.point_order_iff P y (v y) k).mp (contact P hP y hy) j
        rw [Polynomial.coeff_taylor_of_natDegree_le _ (cap P hP)] at pe
        exact pe
    · intro P hP zero
      exact ⟨P, ⟨hP, zero⟩, one_mul P⟩

private def restrictGraph (G : Row K) (j : ℕ) : Plane K →ₗ[K] K[X] where
  toFun P := ∑ z ∈ range (j+1), P.coeff z * G.b^z * G.a^(j-z)
  map_add' := by intro P Q; simp [add_mul, sum_add_distrib]
  map_smul' := by intro r P; simp [Finset.smul_sum]

private theorem restrict_eq (G : Row K) (j : ℕ) (P : Plane K) (cap : P.natDegree ≤ j) :
    restrictGraph G j P = TerminalProjection.cleared G.a G.b P j := by
  rw [TerminalProjection.cleared, P.sum_over_range' (fun _ => by simp) (j+1)
    (Nat.lt_succ_of_le cap)]
  rfl

private theorem regular {G : Row K} (gp : G.primitive) {v : K → K} {x : K}
    (hit : G.err v x = 0) : G.a.eval x ≠ 0 := by
  intro z
  have h : G.a.eval x * v x = G.b.eval x := sub_eq_zero.mp hit
  obtain ⟨p, q, cop⟩ := gp.2
  have test := congrArg (eval x) cop
  simp [← h, z] at test

/-- An upper bound using an unclipped slope cap on each restriction.
The missed points keep order r throughout, even at zeros of the denominator. -/
theorem mixed_rank {G : Row K} (gp : G.primitive) (hits off : Finset K)
    (v : K → K) (good : ∀ y ∈ hits, G.err v y = 0)
    (bad : ∀ y ∈ off, G.err v y ≠ 0) (r k b j t : ℕ)
    (V : Submodule K (Plane K))
    (tk : t ≤ k) (tj : t ≤ j) (tb : G.graphDegree * t < b)
    (sub : V ≤ box K b j)
    (onHit : ∀ P ∈ V, ∀ y ∈ hits, P ∈ (fibrePoint y (v y)) ^ k)
    (onMiss : ∀ P ∈ V, ∀ y ∈ off, P ∈ (fibrePoint y (v y)) ^ r) :
    finrank K V ≤
      (∑ i ∈ range t, ((b + (G.graphDegree-1)*(j-1) -
        (G.graphDegree + (G.graphDegree-1))*i) - (k-i)*hits.card)) +
      ∑ z ∈ range (j-t), ((b-G.graphDegree*t-z) - (r-z)*off.card) := by
  classical
  induction t generalizing k b j V with
  | zero => simpa using slope_rank off v r b j V sub onMiss
  | succ t ih =>
    let a := G.graphDegree
    let T := V.comap (Algebra.lmul K (Plane K) G.polynomial)
    have mul (Q : Plane K) (hQ : Q ∈ T) : G.polynomial * Q ∈ V := hQ
    have fit : T ≤ box K (b-a) (j-1) := by
      intro Q hQ
      by_cases z : Q = 0
      · rw [z]
        exact (box K (b-a) (j-1)).zero_mem
      have pn := G.polynomial_ne gp
      obtain ⟨c₁, c₂⟩ := (mem_box (mul_ne_zero pn z)).mp (sub (mul Q hQ))
      rw [Pade.totalJet_mul pn z, G.total_polynomial gp] at c₁
      rw [natDegree_mul pn z, G.slope_degree gp] at c₂
      apply (mem_box z).mpr
      dsimp only [a]
      omega
    letI : FiniteDimensional K V := Submodule.finiteDimensional_of_le sub
    letI : FiniteDimensional K T := Submodule.finiteDimensional_of_le fit
    have cap (P : Plane K) (hP : P ∈ V) : P.natDegree ≤ j-1 := by
      by_cases z : P = 0
      · simp [z]
      have hi := ((mem_box z).mp (sub hP)).2
      omega
    have step : finrank K V ≤ (b + (a-1)*(j-1) - k*hits.card) + finrank K T := by
      apply split_rank V T (restrictGraph G (j-1)) G.polynomial hits k (b+(a-1)*(j-1))
      · intro P hP nz
        rw [restrict_eq G _ _ (cap P hP)]
        have width := TerminalProjection.ordinate_width G.a G.b P (j-1) a (b-1)
          (cap P hP) (by unfold a Row.graphDegree; omega)
          (by unfold a Row.graphDegree; omega) (le_max_right ..)
          (fun i hi => by
            have := coeff_cap (sub hP) (mem_support_iff.mp hi)
            omega)
        omega
      · intro P hP
        rw [restrict_eq G _ _ (cap P hP)]
        exact TerminalProjection.all_sheets G.a G.b P hits v _ _ (cap P hP)
          (fun y hy => ⟨regular gp (good y hy), sub_eq_zero.mp (good y hy), onHit P hP y hy⟩)
      · intro P hP zero
        rw [restrict_eq G _ _ (cap P hP)] at zero
        have dv : G.polynomial ∣ P := by
          by_contra nd
          exact TerminalProjection.nonzero_of_avoids G.a G.b P _ (cap P hP) gp.1
            (G.polynomial_primitive gp) nd zero
        obtain ⟨Q, eq⟩ := dv
        refine ⟨Q, ?_, eq.symm⟩
        change G.polynomial * Q ∈ V
        rwa [← eq]
    have nextHit : ∀ Q ∈ T, ∀ y ∈ hits, Q ∈ (fibrePoint y (v y)) ^ (k-1) := by
      intro Q hQ y hy
      have h := onHit _ (mul Q hQ) y hy
      apply PadeJetOrder.strip G.a G.b Q y (v y) _ (regular gp (good y hy))
        (sub_eq_zero.mp (good y hy))
      rw [Nat.sub_add_cancel (by omega : 1 ≤ k)]
      exact h
    have nextMiss : ∀ Q ∈ T, ∀ y ∈ off, Q ∈ (fibrePoint y (v y)) ^ r := by
      intro Q hQ y hy
      exact PadeJetOrder.strip_off G.a G.b Q y (v y) r
        (fun eq => bad y hy (sub_eq_zero.mpr eq)) (onMiss _ (mul Q hQ) y hy)
    rw [Nat.mul_succ] at tb
    have rest := ih (k-1) (b-a) (j-1) T (by omega) (by omega)
      (by dsimp only [a]; omega) fit nextHit nextMiss
    apply step.trans
    rw [Finset.sum_range_succ']
    simp only [Nat.mul_zero, Nat.sub_zero]
    -- Reindex the two residual sums after removing the first restriction.
    dsimp only [a] at rest ⊢
    have shift : (G.graphDegree-1)*(j-1) =
        (G.graphDegree-1)*(j-1-1) + (G.graphDegree-1) ∨ j = 1 := by
      by_cases one : j = 1
      · exact Or.inr one
      left
      rw [← Nat.mul_succ, show (j-1-1).succ = j-1 by omega]
    have reindex (i : ℕ) (hi : i ∈ range t) :
        b + (G.graphDegree-1)*(j-1) - (G.graphDegree+(G.graphDegree-1))*(i+1) -
          (k-(i+1))*hits.card =
        b-G.graphDegree + (G.graphDegree-1)*(j-1-1) -
          (G.graphDegree+(G.graphDegree-1))*i - (k-1-i)*hits.card := by
      have := mem_range.mp hi
      rw [Nat.mul_succ, show k-(i+1)=k-1-i by omega]
      omega
    rw [sum_congr (rfl : range t = range t) reindex, Nat.mul_succ G.graphDegree t,
      show j-(t+1) = j-1-t by omega,
      show b-(G.graphDegree*t+G.graphDegree) = b-G.graphDegree-G.graphDegree*t by omega]
    omega

end Rank

/-! The cut depth depends only on the degree and the order. This makes the
unrounded upper bound convex in the number of missed ordinates. -/

def delay (a : ℕ) : ℕ :=
  if a = 1 then 45 else if a = 2 then 30 else if a = 3 then 15 else if a = 4 then 8 else 0

def depth (a k : ℕ) : ℕ := min (k - delay a) (min 645 (2921 / a))

private theorem depth_bounds (a k : ℕ) :
    depth a k ≤ k ∧ depth a k ≤ 645 ∧ a * depth a k ≤ 2921 := by
  have le : depth a k ≤ min 645 (2921/a) := min_le_right ..
  have lk : depth a k ≤ k - delay a := min_le_left ..
  refine ⟨lk.trans (Nat.sub_le ..), le.trans (min_le_left ..), ?_⟩
  rw [Nat.mul_comm]
  exact (Nat.mul_le_mul_right a (le.trans (min_le_right ..))).trans (Nat.div_mul_le_self ..)

def demand (a f k : ℕ) : ℕ :=
  let t := depth a k
  (∑ i ∈ range t, ((2922 + (a-1)*644 - (a+(a-1))*i) - (k-i)*(36-f))) +
  ∑ z ∈ range (645-t), ((2922-a*t-z) - (k-z)*f)

private def fee (a f k : ℕ) : ℕ :=
  let t := depth a k
  let b := 2922 + (a-1)*644
  let s := a + (a-1)
  (SpreadLines.affine b s t - SpreadLines.minSum b s (k*(36-f)) (36-f) t) +
    if t = 645 then 0 else SpreadWindow.lex (2921-a*t) (644-t) f k

private theorem price_affine (b s n k t : ℕ) (h : s*(t-1) ≤ b) :
    (∑ i ∈ range t, ((b-s*i)-(k-i)*n)) ≤
      SpreadLines.affine b s t - SpreadLines.minSum b s (k*n) n t := by
  have eq : (∑ i ∈ range t, (b-s*i)) + (∑ i ∈ range t, s*i) = t*b := by
    rw [← sum_add_distrib]
    calc
      _ = ∑ _i ∈ range t, b := by
        apply sum_congr rfl
        intro i hi
        have le : i ≤ t-1 := by have := mem_range.mp hi; omega
        exact Nat.sub_add_cancel ((Nat.mul_le_mul_left s le).trans h)
      _ = _ := by simp
  rw [← mul_sum, sum_range_id] at eq
  have paid := SpreadLines.minSum_le b s (k*n) n t
  have swap (i : ℕ) : k*n - n*i = (k-i)*n := by
    rw [Nat.mul_comm n i, Nat.sub_mul]
  simp only [swap] at paid
  have split : (∑ i ∈ range t, ((b-s*i)-(k-i)*n)) +
      (∑ i ∈ range t, min (b-s*i) ((k-i)*n)) = ∑ i ∈ range t, (b-s*i) := by
    rw [← sum_add_distrib]
    exact sum_congr rfl (fun i _ => by omega)
  unfold SpreadLines.affine
  omega

private theorem demand_le (a f k : ℕ) : demand a f k ≤ fee a f k := by
  let t := depth a k
  obtain ⟨_, tj, tb⟩ := depth_bounds a k
  change t ≤ 645 at tj
  change a*t ≤ 2921 at tb
  have last : (a+(a-1))*(t-1) ≤ 2922+(a-1)*644 := by
    rw [Nat.add_mul]
    exact Nat.add_le_add ((Nat.mul_le_mul_left a (Nat.sub_le _ 1)).trans (by omega))
      (Nat.mul_le_mul_left _ (by omega))
  refine Nat.add_le_add (price_affine _ _ (36-f) k t last) ?_
  change (∑ z ∈ range (645-t), ((2922-a*t-z)-(k-z)*f)) ≤
    if t = 645 then 0 else SpreadWindow.lex (2921-a*t) (644-t) f k
  by_cases full : t = 645
  · simp [full]
  rw [if_neg full, show 645-t = (644-t)+1 by omega,
    show 2922-a*t = (2921-a*t)+1 by omega]
  exact SpreadWindow.lex_ge ..

private theorem convex_term (b d l m u x y : ℕ) (bal : (x+y)*m = x*l + y*u) :
    (x+y)*(b-d*m) ≤ x*(b-d*l) + y*(b-d*u) := by
  have eq : (x+y)*(d*m) = x*(d*l)+y*(d*u) := by
    calc
      _ = d*((x+y)*m) := by ring
      _ = _ := by rw [bal]; ring
  rw [Nat.mul_sub_left_distrib, eq, Nat.add_mul,
    Nat.mul_sub_left_distrib, Nat.mul_sub_left_distrib]
  omega

private theorem convex_sum (n x y : ℕ) (L M U : ℕ → ℕ)
    (step : ∀ i, (x+y)*M i ≤ x*L i + y*U i) :
    (x+y)*(∑ i ∈ range n, M i) ≤
      x*(∑ i ∈ range n, L i) + y*(∑ i ∈ range n, U i) := by
  rw [mul_sum, mul_sum, mul_sum, ← sum_add_distrib]
  exact sum_le_sum fun i _ => step i

private theorem convex_demand (a l m u k x y : ℕ) (bal : (x+y)*m = x*l + y*u)
    (rev : (x+y)*(36-m) = x*(36-l) + y*(36-u)) :
    (x+y)*demand a m k ≤ x*demand a l k + y*demand a u k := by
  simp only [demand]
  rw [Nat.mul_add (x+y), Nat.mul_add x, Nat.mul_add y,
    add_add_add_comm (x * _) _ (y * _) _]
  apply Nat.add_le_add
  · apply convex_sum
    intro i
    exact convex_term _ (k-i) _ _ _ x y rev
  · apply convex_sum
    intro i
    exact convex_term _ (k-i) _ _ _ x y bal

/-- Only the two endpoints for each degree need computation. -/
private def bill (a f : ℕ) :=
  MiscMom.lp (fun i => fee a f (Nat.add i 1)) 715

private theorem to_bill (a f : ℕ) :
    (∑ i ∈ range 715, demand a f (i+1)) ≤ bill a f := by
  have eq : bill a f = P1_7_1_3.evaluate (fun i => fee a f (i+1)) 715 :=
    MiscMom.lp_eq (fun i => fee a f (Nat.add i 1))
      (fun i => fee a f (i+1)) (fun _ => rfl) 715
  rw [eq, P1_7_1_3.evaluate_eq]
  exact sum_le_sum (fun _ _ => demand_le ..)

def allowance (a : ℕ) : ℕ :=
  if a = 1 then 9 else if a = 2 then 6 else if a = 3 then 3 else if a = 4 then 1 else 0

def firstForbidden (a : ℕ) : ℕ := if a ≤ 4 then allowance a + 1 else 0

private theorem between_bills {a l m u : ℕ} (low : l ≤ m) (high : m ≤ u) (small : u ≤ 36)
    (hl : bill a l ≤ 423828628) (hu : bill a u ≤ 423828628) :
    (∑ i ∈ range 715, demand a m (i+1)) ≤ 423828628 := by
  by_cases same : l = m
  · rw [← same]
    exact (to_bill ..).trans hl
  let x := u-m
  let y := m-l
  have pos : 0 < x+y := by dsimp [x, y]; omega
  have bal : (x+y)*m = x*l + y*u := by
    have eq₁ : u = x+m := by dsimp [x]; omega
    have eq₂ : m = y+l := by dsimp [y]; omega
    rw [eq₁, eq₂]
    ring
  have rev : (x+y)*(36-m) = x*(36-l)+y*(36-u) := by
    have p := Nat.mul_le_mul_left x (show l ≤ 36 by omega)
    have q := Nat.mul_le_mul_left y small
    rw [Nat.mul_sub_left_distrib, bal, Nat.add_mul, Nat.mul_sub_left_distrib,
      Nat.mul_sub_left_distrib]
    omega
  apply Nat.le_of_mul_le_mul_left _ pos
  calc
    _ ≤ x*(∑ i ∈ range 715, demand a l (i+1)) + y*(∑ i ∈ range 715, demand a u (i+1)) :=
      convex_sum _ _ _ _ _ _ (fun i => convex_demand a l m u (i+1) x y bal rev)
    _ ≤ x*423828628+y*423828628 :=
      Nat.add_le_add (Nat.mul_le_mul_left _ ((to_bill ..).trans hl))
        (Nat.mul_le_mul_left _ ((to_bill ..).trans hu))
    _ = _ := (Nat.add_mul ..).symm

private def Checked (a : ℕ) : Prop :=
  bill a (firstForbidden a) ≤ 423828628 ∧ bill a (18-a) ≤ 423828628

-- Keep the kernel computations independent and bounded.
section Receipts
set_option maxHeartbeats 6000000
private theorem check1 : Checked 1 := by
  unfold Checked
  constructor <;> decide +kernel
private theorem check2 : Checked 2 := by
  unfold Checked
  constructor <;> decide +kernel
private theorem check3 : Checked 3 := by
  unfold Checked
  constructor <;> decide +kernel
private theorem check4 : Checked 4 := by
  unfold Checked
  constructor <;> decide +kernel
private theorem check5 : Checked 5 := by
  unfold Checked
  constructor <;> decide +kernel
private theorem check6 : Checked 6 := by
  unfold Checked
  constructor <;> decide +kernel
private theorem check7 : Checked 7 := by
  unfold Checked
  constructor <;> decide +kernel
private theorem check8 : Checked 8 := by
  unfold Checked
  constructor <;> decide +kernel
private theorem check9 : Checked 9 := by
  unfold Checked
  constructor <;> decide +kernel
private theorem check10 : Checked 10 := by
  unfold Checked
  constructor <;> decide +kernel
private theorem check11 : Checked 11 := by
  unfold Checked
  constructor <;> decide +kernel
private theorem check12 : Checked 12 := by
  unfold Checked
  constructor <;> decide +kernel
private theorem check13 : Checked 13 := by
  unfold Checked
  constructor <;> decide +kernel
private theorem check14 : Checked 14 := by
  unfold Checked
  constructor <;> decide +kernel
private theorem check15 : Checked 15 := by
  unfold Checked
  constructor <;> decide +kernel
private theorem check16 : Checked 16 := by
  unfold Checked
  constructor <;> decide +kernel
private theorem check17 : Checked 17 := by
  unfold Checked
  constructor <;> decide +kernel
private theorem check18 : Checked 18 := by
  unfold Checked
  constructor <;> decide +kernel
end Receipts

theorem forbidden_sum {a f : ℕ} (positive : 1 ≤ a) (budget : a + f ≤ 18)
    (bad : firstForbidden a ≤ f) :
    (∑ i ∈ range 715, demand a f (i+1)) ≤ 423828628 := by
  have hi : a ≤ 18 := by omega
  have checked : Checked a := by
    interval_cases a
    · exact check1
    · exact check2
    · exact check3
    · exact check4
    · exact check5
    · exact check6
    · exact check7
    · exact check8
    · exact check9
    · exact check10
    · exact check11
    · exact check12
    · exact check13
    · exact check14
    · exact check15
    · exact check16
    · exact check17
    · exact check18
  exact between_bills bad (show f ≤ 18-a by omega) (by omega) checked.1 checked.2

open K1_14 (FX L Shape Equation)
open K1_14_1 (PoleData CRTLift)
open K1_14_3 (Surface Parent SeedField SeedClosure ProjectedProduct)
open KoalaRect (area rectDebit rectEvaluated rectPower)
open Pade.Native (Sep sheets)
open SpreadBucket (raw)
open scoped Classical

def terminal : Shape := ⟨2103, 2921, 644, 352000⟩
def axes : Fin 2 → ℕ := fun _ => 176000
private abbrev nodesPaid : ℕ := 282967413882880
private abbrev polePaid : ℕ := 2028725625756

private theorem node_bound : P1_7_1.nodeRows terminal ≤ nodesPaid :=
  Part29.middle_ok.nodes.le

private theorem pole_bound : P1_7_1.groupedPoleMoment terminal.B terminal.J ≤ polePaid :=
  Part29.middle_ok.moment.1

private def charge (h : ℕ) : ℕ :=
  rectDebit h nodesPaid polePaid axes + area axes * (2*h) * 423828628

private theorem supply {h : ℕ} (lo : 2600 ≤ h) (hi : h ≤ 3017) :
    charge h < area axes * raw terminal 179526 h := by
  have endpts (z : ℕ) (hz : z = 2600 ∨ z = 3017) :
      charge z < area axes * raw terminal 179526 z := by
    have vol : Part29.fullVolume terminal.B terminal.J (terminal.m*179526)
        (131071-z) = raw terminal 179526 z :=
      Part29.fullVolume_eq terminal (by decide) (by change 644 < 131071-z; omega)
        (by change 2921*(131071-z) < 2103*179526; omega)
    rw [← vol]
    rcases hz with rfl | rfl <;> decide +kernel
  let price := (axes 0 + axes 1 + 2) * polePaid + 2 * area axes * 423828628
  have cost (z : ℕ) : charge z = area axes * nodesPaid + z * price := by
    unfold charge price rectDebit
    ring
  have rev (z : ℕ) (hz : 2600 ≤ z) (top : z ≤ 3017) :
      area axes * raw terminal 179526 z =
        area axes * raw terminal 179526 2600 + (z-2600) * (area axes * SpreadBucket.slope terminal) := by
    rw [SpreadBucket.raw_affine (s := terminal) (A := 179526) hz (by omega) (by decide)]
    ring
  have left := endpts 2600 (Or.inl rfl)
  have right := endpts 3017 (Or.inr rfl)
  rw [cost] at left
  rw [cost, rev 3017 (by decide) le_rfl] at right
  rw [cost, rev h lo hi]
  exact SpreadBucket.affine_pos lo hi left right

/-- The summed native ranks exceed the full quota at every middle height. -/
theorem terminal_supply {h : ℕ} (lo : 2600 ≤ h) (hi : h ≤ 3017)
    {D : PoleData h} (Crt : CRTLift D) (word : K1.I → L) :
    area axes * (2*h) * 423828628 <
      ∑ W ∈ range (terminal.m*179526), finrank FX (rectEvaluated Crt word terminal W axes) := by
  let N := terminal.m*179526
  have recover : N-1+1 = N := by unfold N; decide
  have width : K1_14_1.rawWidthCond h terminal (N-1) := by
    intro q hq j _
    rw [recover]
    have paid : terminal.B * (131071-h) ≤ N := by
      change 2921 * (131071-h) ≤ 2103 * 179526
      omega
    exact (Nat.mul_le_mul_right _ hq).trans (paid.trans (Nat.le_add_right ..))
  have floor := KoalaRect.rectRankFloor (by omega : 0 < h) (by omega)
    (by change h < 2130706433; omega) Crt word terminal (N-1) axes (by decide)
    (by decide) width node_bound pole_bound
  rw [recover] at floor
  by_contra! no
  exact ((supply lo hi).trans_le floor).not_ge (Nat.add_le_add_left no _)

/-- Rank upper bound for one selected set of 36 distinct fibre ordinates. -/
theorem selection_rank {h : ℕ} (lo : 2600 ≤ h) {D : PoleData h}
    (Crt : CRTLift D) (word : K1.I → L) {parents : Finset Surface}
    (geo : ∀ q ∈ parents, Parent q)
    (pass : ∀ q ∈ parents, TerminalBanks.Pass Crt word 179526 terminal q)
    (s : Finset SeedClosure) (v : SeedClosure → SeedClosure) (size : s.card = 36)
    (pts : ∀ y ∈ s, ∃ q ∈ parents, K1_14_3.OnSeedFibre q y (v y))
    {G : Row SeedClosure} (gp : G.primitive) :
    (∑ W ∈ range (terminal.m*179526), finrank FX (rectEvaluated Crt word terminal W axes)) ≤
      area axes * (2*h) *
        (∑ i ∈ range 715, demand G.graphDegree (misses G v s).card (i+1)) := by
  classical
  let V (W : ℕ) := PadeBankRank.rows Crt word terminal W axes
  let ord := rectPower 179526 h terminal
  have contact (W : ℕ) (hw : W < terminal.m*179526) :
      ∀ P ∈ V W, ∀ y ∈ s, P ∈ (fibrePoint y (v y)) ^ ord W := by
    let r := (terminal.m*179526-1-W)/(2*h)
    have rd : r*(2*h) ≤ terminal.m*179526-1-W := Nat.div_mul_le_self _ _
    have small : r+1 < K1.p := by
      have le : r ≤ terminal.m*179526-1-W := Nat.div_le_self _ _
      have top : terminal.m*179526 < K1.p := by decide
      omega
    have enough : W+2*h*r < terminal.m*179526 := by rw [Nat.mul_comm (2*h)]; omega
    have exp : ord W = r+1 := Nat.add_comm 1 r
    rw [exp]
    intro P hP y hy
    exact PadeBankRank.rows_contact Crt word axes
      (show TerminalBanks.inside terminal terminal from ⟨by decide, le_rfl, le_rfl, le_rfl⟩)
      small enough geo pass (pts y hy) P hP
  apply SpreadBucket.sum_by_order (s := terminal) (A := 179526) (K := 715)
    (scale := area axes) (by omega : 0 < h)
    (fun W => finrank FX (rectEvaluated Crt word terminal W axes))
    (demand G.graphDegree (misses G v s).card)
  · intro W hw _
    let u := s.filter (fun y => G.err v y = 0)
    let m := misses G v s
    have part : u.card + m.card = s.card := s.card_filter_add_card_filter_not _
    have hu : u.card = 36-m.card := by omega
    obtain ⟨tk, tj, tb⟩ := depth_bounds G.graphDegree (ord W)
    have rank := mixed_rank gp u m v (fun _ hy => (mem_filter.mp hy).2)
      (fun _ hy => (mem_filter.mp hy).2) (ord W) (ord W) 2922 645
      (depth G.graphDegree (ord W)) (V W) tk tj (Nat.lt_succ_of_le tb)
      (PadeBankRank.rows_shape Crt word terminal W axes)
      (fun P hP y hy => contact W hw P hP y (mem_filter.mp hy).1)
      (fun P hP y hy => contact W hw P hP y (mem_filter.mp hy).1)
    rw [hu] at rank
    rw [Nat.mul_comm (area axes)]
    exact (PadeBankRank.bank_dimension Crt word terminal W axes).trans (Nat.mul_le_mul_right _ rank)
  · intro W hw past
    have rank := slope_rank s v (ord W) 2922 645 (V W)
      (PadeBankRank.rows_shape Crt word terminal W axes) (contact W hw)
    change 715 < ord W at past
    rw [size] at rank
    have zero : (∑ z ∈ range 645, ((2922-z)-(ord W-z)*36)) = 0 := by
      apply sum_eq_zero
      intro z hz
      have := mem_range.mp hz
      omega
    rw [zero] at rank
    have bound := (PadeBankRank.bank_dimension Crt word terminal W axes).trans
      (Nat.mul_le_mul_right (area axes) rank)
    exact Nat.eq_zero_of_le_zero (by simpa only [zero_mul] using bound)

/-- Exclude every forbidden graph of interpolation cost at most seventeen.
The embedding transports all chosen slopes, including the misses. -/
theorem selection_control {h : ℕ} (lo : 2600 ≤ h) (hi : h ≤ 3017) {D : PoleData h}
    (Crt : CRTLift D) (word : K1.I → L) {parents : Finset Surface}
    (geo : ∀ q ∈ parents, Parent q)
    (pass : ∀ q ∈ parents, TerminalBanks.Pass Crt word 179526 terminal q)
    (s : Finset Sep) (v : Sep → Sep) (size : s.card = 36)
    (pts : ∀ y ∈ s, sheets parents y (v y))
    {G : Row Sep} (gp : G.primitive) (small : G.graphDegree + (misses G v s).card ≤ 18) :
    G.graphDegree ≤ 4 ∧ (misses G v s).card ≤ allowance G.graphDegree := by
  classical
  let emb : Sep →+* SeedClosure := (separableClosure SeedField SeedClosure).val.toRingHom
  let t := s.image emb
  let w (z : SeedClosure) := if hz : ∃ x ∈ s, emb x = z then emb (v hz.choose) else 0
  have atPoint (x : Sep) (hx : x ∈ s) : w (emb x) = emb (v x) := by
    have mem : ∃ y ∈ s, emb y = emb x := ⟨x, hx, rfl⟩
    simp only [w, dite_eq_left mem, emb.injective mem.choose_spec.2]
  have off (x : Sep) (hx : x ∈ s) :
      (G.map emb).err w (emb x) ≠ 0 ↔ G.err v x ≠ 0 := by
    have eq : (G.map emb).err w (emb x) = emb (G.err v x) := by
      simp only [Row.err, Row.map, atPoint x hx, eval_map_apply, map_sub, map_mul]
    simp only [eq, ne_eq, map_eq_zero_iff emb emb.injective]
  have transport : misses (G.map emb) w t = (misses G v s).image emb := by
    ext z
    constructor
    · intro hz
      obtain ⟨inT, wrong⟩ := mem_filter.mp hz
      obtain ⟨x, hx, rfl⟩ := mem_image.mp inT
      exact mem_image.mpr ⟨x, mem_filter.mpr ⟨hx, (off x hx).mp wrong⟩, rfl⟩
    · intro hz
      obtain ⟨x, hx, rfl⟩ := mem_image.mp hz
      obtain ⟨hxs, wrong⟩ := mem_filter.mp hx
      exact mem_filter.mpr ⟨mem_image.mpr ⟨x, hxs, rfl⟩, (off x hxs).mpr wrong⟩
  have actual (y : SeedClosure) (hy : y ∈ t) :
      ∃ q ∈ parents, K1_14_3.OnSeedFibre q y (w y) := by
    obtain ⟨x, hx, rfl⟩ := mem_image.mp hy
    rw [atPoint x hx]
    exact (Pade.Native.sheets_iff ..).mp (pts x hx)
  have rank := selection_rank lo Crt word geo pass t w
    ((card_image_of_injective _ emb.injective).trans size) actual
    ((Row.primitive_map emb).mpr gp)
  rw [Row.degree_map, transport, card_image_of_injective _ emb.injective] at rank
  have positive : 1 ≤ G.graphDegree := by unfold Row.graphDegree; omega
  have lt : (misses G v s).card < firstForbidden G.graphDegree := by
    by_contra! bad
    have bound := forbidden_sum positive small bad
    have top := rank.trans (Nat.mul_le_mul_left _ bound)
    exact (terminal_supply lo hi Crt word).not_ge top
  unfold firstForbidden at lt
  split at lt <;> omega

private theorem local_graph {h : ℕ} (lo : 2600 ≤ h) (hi : h ≤ 3017) {D : PoleData h}
    (Crt : CRTLift D) (word : K1.I → L) {parents : Finset Surface}
    (geo : ∀ q ∈ parents, Parent q)
    (pass : ∀ q ∈ parents, TerminalBanks.Pass Crt word 179526 terminal q)
    (s : Finset Sep) (v : Sep → Sep) (size : s.card = 36)
    (pts : ∀ y ∈ s, sheets parents y (v y)) :
    ∃ G : Row Sep, G.primitive ∧ G.graphDegree ≤ 4 ∧
      (misses G v s).card ≤ allowance G.graphDegree := by
  classical
  let emb : L →+* SeedField := ((algebraMap K1_14.Seeds SeedField).comp MvPolynomial.C).comp
    (algebraMap L FX)
  letI : Infinite SeedField := Infinite.of_injective emb emb.injective
  letI : Infinite Sep :=
    Infinite.of_injective (algebraMap SeedField Sep) (algebraMap SeedField Sep).injective
  obtain ⟨l, _, upper, ⟨G, u, gp, sub, _, kept, good⟩, _⟩ :=
    Pade.interpolation_alternatives s v (by omega)
  have outside : misses G v s ⊆ s \ u := by
    intro x hx
    obtain ⟨xs, bad⟩ := mem_filter.mp hx
    exact mem_sdiff.mpr ⟨xs, fun xu => bad (good x xu)⟩
  have count := card_le_card outside
  have split := card_sdiff_add_card_eq_card sub
  exact ⟨G, gp, selection_control lo hi Crt word geo pass s v size pts gp (by omega)⟩

theorem total_cost {a : ℕ} (pos : 1 ≤ a) (cap : a ≤ 4) : allowance a + a ≤ 10 := by
  interval_cases a <;> decide

/-- Sharpen a common control by padding an arbitrary offending selection
to 36 ordinates. On the overlap we choose the offending slope. Uniqueness
is applied to the restricted sheet relation with these exact slopes. -/
theorem sharpen {K : Type*} [Field K] [DecidableEq K] (sheet : K → K → Prop)
    (initial : ∃ (s : Finset K) (v : K → K), s.card = 36 ∧ ∀ x ∈ s, sheet x (v x))
    (fit : ∀ (s : Finset K) (v : K → K), s.card = 36 → (∀ x ∈ s, sheet x (v x)) →
      ∃ F : Row K, F.primitive ∧ F.graphDegree ≤ 4 ∧
        (misses F v s).card ≤ allowance F.graphDegree)
    {G : Row K} (gp : G.primitive) (weak : Controls G sheet 10) :
    Controls G sheet (G.graphDegree + allowance G.graphDegree) := by
  intro T v bad
  obtain ⟨s, v₀, size, actual⟩ := initial
  have small := weak T v bad
  have pad : 36-T.card ≤ (s \ T).card := by
    have split := card_sdiff_add_card_inter s T
    have cut : (s ∩ T).card ≤ T.card := card_le_card inter_subset_right
    omega
  obtain ⟨u, sub, count⟩ := exists_subset_card_eq pad
  have disj : Disjoint T u :=
    disjoint_left.mpr (fun x hT hu => (mem_sdiff.mp (sub hu)).2 hT)
  let S := T ∪ u
  let w (x : K) := if x ∈ T then v x else v₀ x
  have len : S.card = 36 := by
    unfold S
    rw [card_union_of_disjoint disj, count]
    omega
  have real (x : K) (hx : x ∈ S) : sheet x (w x) := by
    by_cases hT : x ∈ T
    · rw [show w x = v x by simp [w, hT]]
      exact (bad x hT).1
    have hu := (mem_union.mp hx).resolve_left hT
    simpa [w, hT] using actual x (mem_sdiff.mp (sub hu)).1
  obtain ⟨F, fp, cap, cost⟩ := fit S w len real
  let single (x y : K) := x ∈ S ∧ y = w x
  have init : ∃ (t : Finset K) (b : K → K), t.card = 36 ∧ ∀ x ∈ t, single x (b x) :=
    ⟨S, w, len, fun _ hx => ⟨hx, rfl⟩⟩
  have gc : Controls G single 10 := by
    intro t b sel
    apply weak t b
    intro x hx
    obtain ⟨⟨mem, eq⟩, ne⟩ := sel x hx
    exact ⟨by rw [eq]; exact real x mem, ne⟩
  have fc : Controls F single 10 := by
    intro t b sel
    have inc : t ⊆ misses F w S := by
      intro x hx
      obtain ⟨⟨mem, eq⟩, ne⟩ := sel x hx
      exact mem_filter.mpr ⟨mem, by simpa only [Row.err, eq] using ne⟩
    have bound := total_cost (by unfold Row.graphDegree; omega : 1 ≤ F.graphDegree) cap
    have := card_le_card inc
    omega
  obtain ⟨c, cn, eq⟩ := Pade.unique_control single 36 10 (by decide) init gp fp gc fc
  rw [eq, Row.degree_scale G cn] at cost
  have inc : T ⊆ misses (G.scale c) w S := by
    intro x hx
    refine mem_filter.mpr ⟨mem_union_left _ hx, ?_⟩
    rw [Row.err_scale]
    exact mul_ne_zero cn (by simpa only [Row.err, w, if_pos hx] using (bad x hx).2)
  have := (card_le_card inc).trans cost
  omega

/-- Degree-dependent control on all genuine sheets, over the seed field. -/
theorem control36 {h : ℕ} (lo : 2600 ≤ h) (hi : h ≤ 3017) {D : PoleData h}
    (Crt : CRTLift D) (word : K1.I → L) {parents : Finset Surface}
    (geo : ∀ q ∈ parents, Parent q)
    (pass : ∀ q ∈ parents, TerminalBanks.Pass Crt word 179526 terminal q)
    (initial : ∃ (s : Finset Sep) (v : Sep → Sep), s.card = 36 ∧
      ∀ x ∈ s, sheets parents x (v x)) :
    ∃ G : Row SeedField, G.primitive ∧ 1 ≤ G.graphDegree ∧ G.graphDegree ≤ 4 ∧
      Controls (G.map (algebraMap SeedField Sep)) (sheets parents)
        (G.graphDegree + allowance G.graphDegree) := by
  classical
  have fit := local_graph lo hi Crt word geo pass
  obtain ⟨F, fp, fc, weak⟩ := Pade.global_of_local (sheets parents) 36 10 4 (by decide)
    initial (by
      intro s v hs pts
      obtain ⟨P, pp, deg, m⟩ := fit s v hs pts
      have := total_cost (by unfold Row.graphDegree; omega : 1 ≤ P.graphDegree) deg
      exact ⟨P, pp, deg, by omega⟩)
  obtain ⟨G, gp, deg, common⟩ := Pade.descend_control (K := SeedField) (sheets parents) 36 10
    (by decide) initial (fun σ _ _ hy => Pade.Native.stable parents σ hy) fp weak
  have strong := sharpen (sheets parents) initial fit
    ((Row.primitive_map (algebraMap SeedField Sep)).mpr gp) common
  rw [Row.degree_map] at strong
  exact ⟨G, gp, by unfold Row.graphDegree; omega, deg.le.trans fc, strong⟩

/-- Direct entrance for a projected product already chosen by the caller. -/
theorem projected_control {h : ℕ} (lo : 2600 ≤ h) (hi : h ≤ 3017) {D : PoleData h}
    (Crt : CRTLift D) (word : K1.I → L) {parents : Finset Surface}
    (geo : ∀ q ∈ parents, Parent q)
    (pass : ∀ q ∈ parents, TerminalBanks.Pass Crt word 179526 terminal q)
    {f : Equation} (full : ProjectedProduct parents f) (large : 36 ≤ f.natDegree) :
    ∃ G : Row SeedField, G.primitive ∧ 1 ≤ G.graphDegree ∧ G.graphDegree ≤ 4 ∧
      Controls (G.map (algebraMap SeedField Sep)) (sheets parents)
        (G.graphDegree + allowance G.graphDegree) := by
  classical
  have nonempty : parents.Nonempty := by
    by_contra no
    have dvd : f ∣ (1 : Equation) :=
      NativeOrdinateMass.divides_of_member full (fun q hq => (no ⟨q, hq⟩).elim)
    have le := natDegree_le_of_dvd dvd one_ne_zero
    rw [natDegree_one] at le
    omega
  obtain ⟨g, s, v, pr, size, pts⟩ := Pade.Native.projected_sheets parents nonempty geo
  have le : f.natDegree ≤ g.natDegree :=
    natDegree_le_of_dvd (NativeOrdinateMass.divides_of_member full pr.vanishes) pr.primitive.ne_zero
  obtain ⟨T, sub, count⟩ := exists_subset_card_eq (show 36 ≤ s.card by omega)
  exact control36 lo hi Crt word geo pass ⟨T, v, count, fun x hx => pts x (sub hx)⟩

#print axioms mixed_rank
#print axioms forbidden_sum
#print axioms terminal_supply
#print axioms total_cost
#print axioms projected_control
end
end Koala6980.Part44
