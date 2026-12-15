import ProximityPrize.SubmissionLower.R6966ProofPadeRank

/-!
Upper window of the 6979 calculation.  Use the actual leading slope degree
in each Bézout test.  A pivot is charged only for its possible ordinate
degrees after removal of graph factors, including orders at the misses.
The box lengths used by PadeRank are exclusive.
-/

set_option autoImplicit false
set_option maxHeartbeats 1200000

namespace Koala6979.Part46
open Finset Polynomial Module Research6966
open Pade (Row totalJet)
open PadeRank (Plane box)
open TerminalProjection (fibrePoint)
open scoped Polynomial
noncomputable section

/-- p is graph degree minus one, g the ordinate degree of its leading
slope coefficient.  n points are on the graph, f are off it. -/
def Test (B p n k z t : ℕ) : Prop :=
  t ≤ k ∧ t ≤ z ∧ n * (k-t) + (2*p+1)*t ≤ B + p*z

def debit (n f k z t : ℕ) := n*(k-z) + f*(k-(z-t))

/-- A finite superset of the possible leading ordinate exponents at
slope degree z. Only this set of coordinates will be read. -/
def pivots (B p g n f k z : ℕ) : Finset ℕ := by
  classical
  exact (range (B+1)).filter fun i => ∃ t, Test B p n k z t ∧
    g*t + debit n f k z t ≤ i ∧ i + z + (p-g)*t ≤ B

theorem pivot_count {B p g n f k z : ℕ}
    (live : 0 < (pivots B p g n f k z).card) :
    ∃ t, Test B p n k z t ∧ (pivots B p g n f k z).card + z +
      p*t + debit n f k z t ≤ B+1 := by
  classical
  let S := pivots B p g n f k z
  have ne : S.Nonempty := card_pos.mp live
  have size : S.card ≤ S.max' ne + 1 - S.min' ne := by
    have sub : S ⊆ Icc (S.min' ne) (S.max' ne) :=
      fun i hi => mem_Icc.mpr ⟨min'_le S i hi, le_max' S i hi⟩
    simpa only [Nat.card_Icc] using card_le_card sub
  obtain ⟨a,ha,lo,_⟩ := (mem_filter.mp (show S.min' ne ∈ pivots B p g n f k z
    from S.min'_mem ne)).2
  obtain ⟨b,hb,_,hi⟩ := (mem_filter.mp (show S.max' ne ∈ pivots B p g n f k z
    from S.max'_mem ne)).2
  let t := min a b
  have ht : Test B p n k z t := by
    rcases le_total a b with h|h
    · simpa only [t,min_eq_left h] using ha
    · simpa only [t,min_eq_right h] using hb
  have gl := Nat.mul_le_mul_left g (show t ≤ a from min_le_left ..)
  have gh := Nat.mul_le_mul_left (p-g) (show t ≤ b from min_le_right ..)
  have dl : debit n f k z t ≤ debit n f k z a := by
    have h : t ≤ a := min_le_left ..
    unfold debit
    exact Nat.add_le_add le_rfl (Nat.mul_le_mul_left f (by omega : k-(z-t) ≤ k-(z-a)))
  have cost := Nat.mul_le_mul_right t (show p ≤ g+(p-g) by omega)
  rw [Nat.add_mul] at cost
  refine ⟨t,ht,?_⟩
  change S.card + z + p*t + debit n f k z t ≤ B+1
  change 0 < S.card at live
  omega

section Field
variable {K : Type*} [Field K]

private theorem top_bound (Q : Plane K) (nz : Q ≠ 0) :
    Q.leadingCoeff.natDegree + Q.natDegree ≤ totalJet Q := by
  refine (Pade.totalJet_le Q _).mp le_rfl Q.natDegree Q.leadingCoeff.natDegree ?_
  rw [coeff_natDegree, coeff_natDegree]
  exact leadingCoeff_ne_zero.mpr (leadingCoeff_ne_zero.mpr nz)

/-- Distinct ordinates give independent leading-coefficient roots, also
when the slope at each ordinate is chosen independently. -/
private theorem top_roots (s : Finset K) (v : K → K) (m : K → ℕ)
    (Q : Plane K) (nz : Q ≠ 0)
    (ord : ∀ y ∈ s, Q ∈ (fibrePoint y (v y))^(m y)) :
    (∑ y ∈ s, (m y - Q.natDegree)) ≤ Q.leadingCoeff.natDegree := by
  classical
  let factor := fun y : K => (X-C y : K[X])^(m y-Q.natDegree)
  have div : (∏ y ∈ s, factor y) ∣ Q.leadingCoeff := by
    apply Finset.prod_dvd_of_coprime
    · intro x _ y _ h
      exact ((isCoprime_X_sub_C_of_isUnit_sub (sub_ne_zero.mpr h).isUnit).pow_left).pow_right
    · intro y hy
      have d := (PadeJetOrder.point_order_iff _ _ _ _).mp (ord y hy) Q.natDegree
      have lead : (taylor (C (v y)) Q).coeff Q.natDegree = Q.leadingCoeff := by
        rw [← natDegree_taylor Q (C (v y)),coeff_natDegree,leadingCoeff_taylor]
      rw [lead] at d
      exact d
  have deg := natDegree_le_of_dvd div (leadingCoeff_ne_zero.mpr nz)
  rw [natDegree_prod s factor (fun y _ => pow_ne_zero _ (X_sub_C_ne_zero y))] at deg
  simpa [factor,natDegree_pow] using deg

/-- Stop at an avoiding quotient, or when the on-graph order runs out.
The off-graph order j does not change in the recursion. -/
private theorem remove_graph [DecidableEq K] (G : Row K) (gp : G.primitive)
    (s : Finset K) (v : K → K) (j k : ℕ) (Q : Plane K) (nz : Q ≠ 0)
    (ord : ∀ y ∈ s, Q ∈ (fibrePoint y (v y))^(if G.err v y = 0 then k else j)) :
    let p := G.graphDegree-1
    let g := G.polynomial.leadingCoeff.natDegree
    let n := (s.filter (fun y => G.err v y = 0)).card
    let f := (Pade.misses G v s).card
    let z := Q.natDegree
    let i := Q.leadingCoeff.natDegree
    ∃ t, Test (totalJet Q) p n k z t ∧
      g*t + (n*(k-z) + f*(j-(z-t))) ≤ i ∧ i+z+(p-g)*t ≤ totalJet Q := by
  classical
  let p := G.graphDegree-1
  let g := G.polynomial.leadingCoeff.natDegree
  let H := s.filter (fun y => G.err v y = 0)
  let M := Pade.misses G v s
  have gpdeg : G.graphDegree = p+1 := by unfold p Row.graphDegree; omega
  have gle : g ≤ p := by
    have cap := top_bound G.polynomial (G.polynomial_ne gp)
    rw [G.slope_degree gp,G.total_polynomial gp,gpdeg] at cap
    exact Nat.le_of_succ_le_succ cap
  have start (r : ℕ) (P : Plane K) (pn : P ≠ 0)
      (po : ∀ y ∈ s, P ∈ (fibrePoint y (v y))^(if G.err v y = 0 then r else j)) :
      H.card*(r-P.natDegree) + M.card*(j-P.natDegree) ≤ P.leadingCoeff.natDegree := by
    let m := fun y => if G.err v y = 0 then r else j
    have h := top_roots s v m P pn po
    have e (y : K) : m y - P.natDegree =
        if G.err v y = 0 then r-P.natDegree else j-P.natDegree := by
      unfold m
      split <;> rfl
    simp only [e,Finset.sum_ite,Finset.sum_const,nsmul_eq_mul,Nat.cast_id] at h
    exact h
  change ∃ t, Test (totalJet Q) p H.card k Q.natDegree t ∧
    g*t + (H.card*(k-Q.natDegree) + M.card*(j-(Q.natDegree-t))) ≤
      Q.leadingCoeff.natDegree ∧ Q.leadingCoeff.natDegree + Q.natDegree +
        (p-g)*t ≤ totalJet Q
  induction k generalizing Q with
  | zero =>
    refine ⟨0,by simp [Test],?_,?_⟩
    · simpa only [Nat.mul_zero,zero_add,Nat.sub_zero] using start 0 Q nz ord
    · simpa using top_bound Q nz
  | succ k ih =>
    by_cases div : G.polynomial ∣ Q
    · obtain ⟨R,rfl⟩ := div
      have rn := right_ne_zero_of_mul nz
      have orderR (y : K) (hy : y ∈ s) :
          R ∈ (fibrePoint y (v y))^(if G.err v y = 0 then k else j) := by
        have h := ord y hy
        by_cases hit : G.err v y = 0
        · rw [ite_eq_left hit] at h ⊢
          have eq : G.a.eval y * v y = G.b.eval y := sub_eq_zero.mp hit
          have reg : G.a.eval y ≠ 0 := by
            intro az
            obtain ⟨u,w,bz⟩ := gp.2
            have bad := congrArg (eval y) bz
            simp [← eq,az] at bad
          exact PadeJetOrder.strip G.a G.b R y (v y) k reg eq h
        · rw [ite_eq_right hit] at h ⊢
          exact PadeJetOrder.strip_off G.a G.b R y (v y) j (sub_ne_zero.mp hit) h
      obtain ⟨t,⟨tk,tz,force⟩,lo,hi⟩ := ih R rn orderR
      have gn := G.polynomial_ne gp
      rw [Pade.totalJet_mul gn rn,G.total_polynomial gp,gpdeg,natDegree_mul gn rn,
        G.slope_degree gp,leadingCoeff_mul,natDegree_mul (leadingCoeff_ne_zero.mpr gn)
          (leadingCoeff_ne_zero.mpr rn)]
      refine ⟨t+1,⟨by omega,by omega,?_⟩,?_,?_⟩
      · rw [Nat.add_sub_add_right,Nat.mul_succ,Nat.mul_add p 1,mul_one]
        omega
      · rw [Nat.mul_succ,show k+1-(1+R.natDegree)=k-R.natDegree by omega,
          show 1+R.natDegree-(t+1)=R.natDegree-t by omega]
        dsimp only [g] at lo ⊢
        omega
      · rw [Nat.mul_succ]
        dsimp only [g] at gle hi ⊢
        omega
    · have bound := Pade.bezout_sheet_order gp H v (fun y hy => (mem_filter.mp hy).2)
        Q (totalJet Q) Q.natDegree (k+1) le_rfl le_rfl (by
          intro y hy
          obtain ⟨ys,hit⟩ := mem_filter.mp hy
          simpa only [ite_eq_left hit] using ord y ys) div
      have cost := Nat.mul_le_mul_left p (min_le_right (totalJet Q) Q.natDegree)
      change H.card*(k+1) ≤ totalJet Q + p * min (totalJet Q) Q.natDegree at bound
      refine ⟨0,⟨Nat.zero_le _,Nat.zero_le _,?_⟩,?_,?_⟩
      · rw [Nat.sub_zero,Nat.mul_zero,add_zero]
        exact bound.trans (Nat.add_le_add le_rfl cost)
      · simpa only [Nat.mul_zero,zero_add,Nat.sub_zero] using start (k+1) Q nz ord
      · simpa using top_bound Q nz

/-- The coefficient readout is injective on any simultaneous contact space.
The choices of slope and of the subspace can be arbitrary. -/
theorem pivot_rank [DecidableEq K] (G : Row K) (gp : G.primitive)
    (s : Finset K) (v : K → K) (B J k : ℕ) (V : Submodule K (Plane K))
    (shape : V ≤ box K (B+1) (J+1))
    (contact : ∀ Q ∈ V, ∀ y ∈ s, Q ∈ (fibrePoint y (v y))^k) :
    finrank K V ≤ ∑ z ∈ range (J+1),
      (pivots B (G.graphDegree-1) G.polynomial.leadingCoeff.natDegree
        (s.filter (fun y => G.err v y = 0)).card (Pade.misses G v s).card k z).card := by
  classical
  let cols := pivots B (G.graphDegree-1) G.polynomial.leadingCoeff.natDegree
    (s.filter (fun y => G.err v y = 0)).card (Pade.misses G v s).card k
  let S := (range (J+1)).sigma (fun z => cols z)
  let read : V →ₗ[K] (S → K) :=
    { toFun := fun P a => (P.val.coeff a.val.1).coeff a.val.2
      map_add' := by intro P Q; funext a; simp
      map_smul' := by intro r P; funext a; simp }
  have detect (P : V) (nz : P.val ≠ 0) : read P ≠ 0 := by
    have cap := top_bound _ nz
    obtain ⟨bt,sj⟩ := (PadeRank.mem_box nz).mp (shape P.property)
    obtain ⟨t,⟨tk,tz,force⟩,lo,hi⟩ := remove_graph G gp s v k k P.val nz
      (fun y hy => by simpa only [ite_self] using contact _ P.property y hy)
    have ib : P.val.leadingCoeff.natDegree < B+1 :=
      (Nat.le_add_right _ _).trans_lt (cap.trans_lt bt)
    have inside : P.val.leadingCoeff.natDegree ∈ cols P.val.natDegree := by
      unfold cols pivots
      refine mem_filter.mpr ⟨mem_range.mpr ib, t,
        ⟨tk,tz,force.trans (Nat.add_le_add (Nat.lt_succ_iff.mp bt) le_rfl)⟩,lo,?_⟩
      exact hi.trans (Nat.lt_succ_iff.mp bt)
    have mem : (⟨P.val.natDegree,P.val.leadingCoeff.natDegree⟩ : Σ _ : ℕ, ℕ) ∈ S :=
      Finset.mem_sigma.mpr ⟨mem_range.mpr sj,inside⟩
    intro zero
    have e := congrFun zero ⟨_,mem⟩
    change (P.val.coeff P.val.natDegree).coeff P.val.leadingCoeff.natDegree = 0 at e
    rw [coeff_natDegree,coeff_natDegree] at e
    exact leadingCoeff_ne_zero.mpr (leadingCoeff_ne_zero.mpr nz) e
  have inj : Function.Injective read := by
    intro P Q e
    by_contra ne
    have diff : read (P-Q) = read P - read Q := read.map_sub P Q
    exact detect (P-Q) (fun h => ne (sub_eq_zero.mp (Subtype.ext h)))
      (diff.trans (sub_eq_zero.mpr e))
  have rank := LinearMap.finrank_le_finrank_of_injective inj
  rw [Module.finrank_pi,Fintype.card_coe] at rank
  simpa only [S,Finset.card_sigma,cols] using rank

end Field

#print axioms pivot_count
#print axioms pivot_rank

/-! Numerical summation.  A single band handles a range of degrees and
miss counts.  For a live pivot in the band we have
  N*k ≤ L + D*t,   (N+D)*k ≤ M + D*(k-(z-t)).
They charge two positive parts in addition to the common (k-z) charge. -/

structure Band where
  N : ℕ
  D : ℕ
  U : ℕ
  P : ℕ
  F : ℕ

namespace Band

def fits (b : Band) (p n f : ℕ) : Prop :=
  b.N ≤ n ∧ b.N ≤ b.D + (2*p+1) ∧ p ≤ b.U ∧ b.P ≤ p ∧ b.F ≤ f

def L (b : Band) (z : ℕ) := 2788+b.U*z
def M (b : Band) (z : ℕ) := b.L z+b.D*z
def base (b : Band) (z : ℕ) := b.D*(2789-z)
def weight (b : Band) := (40-b.F)*b.D
def penalty (b : Band) (z k : ℕ) :=
  b.P*(b.N*k-b.L z) + b.F*((b.N+b.D)*k-b.M z) + b.weight*(k-z)
def refund (b : Band) (z k : ℕ) :=
  b.P*(b.L z-b.N*k) + b.F*(b.M z-(b.N+b.D)*k) + b.weight*(z-k)
def intercept (b : Band) (z : ℕ) :=
  b.base z + b.P*b.L z + b.F*b.M z + b.weight*z
def slope (b : Band) :=
  b.P*b.N + b.F*(b.N+b.D) + b.weight

private theorem debit_le {n f F k z t : ℕ} (num : n+f=40) (few : F≤f) :
    F*(k-(z-t)) + (40-F)*(k-z) ≤ debit n f k z t := by
  have h := Nat.mul_le_mul_left (f-F) (show k-z ≤ k-(z-t) by omega)
  have e : 40-F = n+(f-F) := by omega
  have h' : F*(k-(z-t)) + (f-F)*(k-(z-t)) = f*(k-(z-t)) := by
    rw [← Nat.add_mul, Nat.add_sub_of_le few]
  unfold debit
  rw [e,Nat.add_mul]
  omega

private theorem charge {p n f g k z : ℕ} {b : Band}
    (num : n+f=40) (fit : b.fits p n f)
    (live : 0 < (pivots 2788 p g n f k z).card) :
    b.D*(pivots 2788 p g n f k z).card + b.penalty z k ≤ b.base z := by
  obtain ⟨t,⟨tk,tz,force⟩,budget⟩ := pivot_count live
  obtain ⟨hn,hd,hu,hp,hf⟩ := fit
  have first : b.N*k ≤ b.L z + b.D*t := by
    have e : b.N*(k-t)+b.N*t = b.N*k := by
      rw [← Nat.mul_add,Nat.sub_add_cancel tk]
    have h := Nat.mul_le_mul_right t hd
    rw [Nat.add_mul] at h
    have h₁ := Nat.mul_le_mul_right (k-t) hn
    have h₂ := Nat.mul_le_mul_right z hu
    unfold L
    omega
  have one : b.P*(b.N*k-b.L z) ≤ b.D*(p*t) := by
    have a : b.N*k-b.L z ≤ b.D*t := by omega
    exact (Nat.mul_le_mul hp a).trans_eq (by ring)
  have two : b.F*((b.N+b.D)*k-b.M z) ≤ b.D*(b.F*(k-(z-t))) := by
    have h := Nat.mul_le_mul_left b.D (show t+k ≤ z+(k-(z-t)) by omega)
    rw [Nat.mul_add,Nat.mul_add] at h
    have a : (b.N+b.D)*k-b.M z ≤ b.D*(k-(z-t)) := by
      rw [Nat.add_mul,M]
      omega
    exact (Nat.mul_le_mul_left b.F a).trans_eq (by ring)
  have three : b.weight*(k-z) = b.D*((40-b.F)*(k-z)) := by unfold weight; ring
  have all := Nat.mul_le_mul_left b.D (show (pivots 2788 p g n f k z).card +
      p*t + (b.F*(k-(z-t)) + (40-b.F)*(k-z)) ≤ 2789-z by
    have := debit_le (k:=k) (z:=z) (t:=t) num hf
    omega)
  simp only [Nat.mul_add] at all
  unfold penalty base
  omega

private theorem balance (b : Band) (z k : ℕ) :
    b.penalty z k + b.intercept z = b.base z + b.refund z k + b.slope*k := by
  have diff (a x y : ℕ) : a*(x-y) + a*y = a*(y-x) + a*x := by
    rw [← Nat.mul_add,← Nat.mul_add,show x-y+y=y-x+x by omega]
  have h₁ := diff b.P (b.N*k) (b.L z)
  have h₂ := diff b.F ((b.N+b.D)*k) (b.M z)
  have h₃ := diff b.weight k z
  have scale : b.slope*k = b.P*(b.N*k) + b.F*((b.N+b.D)*k) + b.weight*k := by
    unfold slope
    ring
  rw [scale]
  unfold penalty intercept refund
  omega

/-- The refund is usable on the initial segment where even an empty
pivot satisfies the charge inequality. -/
def stop (b : Band) (z : ℕ) :=
  if b.penalty z (max z 69) ≤ b.base z then max z 69 else 0

private theorem pointwise {p n f : ℕ} (g k z : ℕ) {b : Band}
    (num : n+f=40) (fit : b.fits p n f) :
    b.D*(pivots 2788 p g n f k z).card +
      (if k ≤ b.stop z then b.refund z k else 0) ≤ b.intercept z - b.slope*k := by
  have eq := balance b z k
  by_cases live : 0 < (pivots 2788 p g n f k z).card
  · have bound := charge num fit live
    split <;> omega
  rw [Nat.eq_zero_of_not_pos live,Nat.mul_zero,zero_add]
  split
  · rename_i hk
    have h : b.penalty z k ≤ b.base z := by
      unfold stop at hk
      split at hk
      · rename_i ok
        refine le_trans ?_ ok
        unfold penalty
        exact Nat.add_le_add (Nat.add_le_add
          (Nat.mul_le_mul_left _ (Nat.sub_le_sub_right (Nat.mul_le_mul_left _ hk) _))
          (Nat.mul_le_mul_left _ (Nat.sub_le_sub_right (Nat.mul_le_mul_left _ hk) _)))
          (Nat.mul_le_mul_left _ (Nat.sub_le_sub_right hk _))
      · simp [Nat.eq_zero_of_le_zero hk,penalty]
    omega
  · exact Nat.zero_le _

/-- Sum of (A - S*k)₊ for k from 1 to r, with positive S. -/
def line (A S r : ℕ) :=
  let u := min r (A/S)
  u*A - S*(u*(u-1)/2+u)

private theorem sum_line (A S r : ℕ) (pos : 0<S) :
    (∑ i ∈ range r, (A-S*(i+1))) = line A S r := by
  let u := min r (A/S)
  have trunc : (∑ i ∈ range u, (A-S*(i+1))) = ∑ i ∈ range r, (A-S*(i+1)) := by
    apply sum_subset (range_mono (min_le_left ..))
    intro i hi out
    have hi' := mem_range.mp hi
    have hout : ¬ i < min r (A/S) := fun h => out (mem_range.mpr h)
    have h := (Nat.div_lt_iff_lt_mul pos).mp (show A/S < i+1 by omega)
    exact Nat.sub_eq_zero_of_le (by rw [Nat.mul_comm]; exact h.le)
  have sum : (∑ i ∈ range u, (A-S*(i+1))) + (∑ i ∈ range u, S*(i+1)) = u*A := by
    rw [← Finset.sum_add_distrib]
    calc
      _ = ∑ _ ∈ range u, A := by
        refine sum_congr rfl ?_
        intro i hi
        have le : i+1 ≤ A/S := (show i+1 ≤ u from mem_range.mp hi).trans (min_le_right ..)
        exact Nat.sub_add_cancel (by rw [Nat.mul_comm]; exact (Nat.le_div_iff_mul_le pos).mp le)
      _ = u*A := by simp
  rw [← Finset.mul_sum,Finset.sum_add_distrib,Finset.sum_range_id] at sum
  simp only [Finset.sum_const,Finset.card_range,nsmul_eq_mul,Nat.cast_id,mul_one] at sum
  rw [← trunc]
  change _ = u*A - S*(u*(u-1)/2+u)
  omega

def cost (b : Band) (z : ℕ) :=
  let w := b.stop z
  line (b.intercept z) b.slope (b.intercept z / b.slope) -
    (b.P * line (b.L z) b.N w + b.F * line (b.M z) (b.N+b.D) w +
      b.weight * line z 1 w)

private theorem order_sum {p n f : ℕ} (g z r : ℕ) {b : Band}
    (num : n+f=40) (fit : b.fits p n f) (hn : 0<b.N) (hs : 0<b.slope) :
    b.D * (∑ i ∈ range r, (pivots 2788 p g n f (i+1) z).card) ≤ b.cost z := by
  let u := max (max r (b.stop z)) (b.intercept z / b.slope)
  have below : r ≤ u := by unfold u; omega
  have full : b.stop z ≤ u := by unfold u; omega
  have ref : (∑ i ∈ range u, if i+1 ≤ b.stop z then b.refund z (i+1) else 0) =
      b.P * line (b.L z) b.N (b.stop z) +
      b.F * line (b.M z) (b.N+b.D) (b.stop z) +
      b.weight * line z 1 (b.stop z) := by
    have cut : (range u).filter (fun i => i+1 ≤ b.stop z) = range (b.stop z) := by
      ext i
      simp only [mem_filter,mem_range]
      omega
    rw [← Finset.sum_filter,cut]
    unfold refund
    rw [Finset.sum_add_distrib,Finset.sum_add_distrib,← Finset.mul_sum,← Finset.mul_sum,
      ← Finset.mul_sum,← sum_line _ _ _ hn,← sum_line _ _ _ (show 0<b.N+b.D by omega),
      ← sum_line _ _ _ (show 0<1 by decide)]
    simp only [one_mul]
  have tot := Finset.sum_le_sum (s:=range u) (fun i _ => pointwise g (i+1) z num fit)
  rw [Finset.sum_add_distrib,← Finset.mul_sum,ref,sum_line _ _ _ hs] at tot
  have eq : line (b.intercept z) b.slope u =
      line (b.intercept z) b.slope (b.intercept z / b.slope) := by
    have sub : b.intercept z / b.slope ≤ u := le_max_right ..
    simp only [line,min_eq_right sub,min_self]
  rw [eq] at tot
  apply le_trans (Nat.mul_le_mul_left b.D
    (Finset.sum_le_sum_of_subset_of_nonneg (range_mono below) (by intros; exact Nat.zero_le _)))
  dsimp only [cost]
  exact Nat.le_sub_of_add_le tot

/-- Evaluate only the 593 one-dimensional formulas. -/
def bill (b : Band) (len : ℕ) : ℕ :=
  Nat.rec (motive := fun _ => ℕ) 0 (fun z prev => prev + b.cost z) len

private theorem bill_eq (b : Band) (len : ℕ) :
    b.bill len = ∑ z ∈ range len, b.cost z := by
  induction len with
  | zero => simp [bill]
  | succ len ih =>
    change b.bill len + b.cost len = _
    rw [Finset.sum_range_succ,ih]

def Paid (b : Band) : Prop :=
  0 < b.N ∧ 0 < b.slope ∧ b.bill 593 < b.D * 432825335

section
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000

private theorem quad : Paid ⟨40,37,1,1,0⟩ := by unfold Paid; decide +kernel
private theorem quadMiss : Paid ⟨22,19,1,1,1⟩ := by unfold Paid; decide +kernel
private theorem two : Paid ⟨38,37,0,0,2⟩ := by unfold Paid; decide +kernel
private theorem more : Paid ⟨21,20,0,0,3⟩ := by unfold Paid; decide +kernel
private theorem small : Paid ⟨23,18,4,2,0⟩ := by unfold Paid; decide +kernel
private theorem medium : Paid ⟨26,15,10,4,0⟩ := by unfold Paid; decide +kernel
private theorem large : Paid ⟨32,9,19,4,0⟩ := by unfold Paid; decide +kernel
end

private theorem cover {p n f : ℕ} (num : n+f=40) (cap : p+f≤19)
    (bad : 0<p ∨ 2≤f) : ∃ b : Band, b.Paid ∧ b.fits p n f := by
  by_cases zero : p=0
  · by_cases lo : f≤2
    · exact ⟨_,two,by simp only [fits]; omega⟩
    · exact ⟨_,more,by simp only [fits]; omega⟩
  by_cases one : p=1
  · by_cases full : f=0
    · exact ⟨_,quad,by simp only [fits]; omega⟩
    · exact ⟨_,quadMiss,by simp only [fits]; omega⟩
  by_cases h : p≤4
  · exact ⟨_,small,by simp only [fits]; omega⟩
  by_cases h' : p≤10
  · exact ⟨_,medium,by simp only [fits]; omega⟩
  exact ⟨_,large,by simp only [fits]; omega⟩

end Band

/-- Total capacity at positive orders, for every forbidden interpolant.
No upper limit on the order horizon is required. -/
theorem pivot_sum {p n f : ℕ} (g r : ℕ) (num : n+f=40) (cap : p+f≤19)
    (bad : 0<p ∨ 2≤f) :
    (∑ i ∈ range r, ∑ z ∈ range 593,
      (pivots 2788 p g n f (i+1) z).card) ≤ 432825334 := by
  obtain ⟨b,⟨hn,hs,bill⟩,fit⟩ := Band.cover num cap bad
  have h := Finset.sum_le_sum (s:=range 593)
    (fun z _ => Band.order_sum g z r num fit hn hs)
  rw [← Finset.mul_sum,← Band.bill_eq,Finset.sum_comm] at h
  exact Nat.le_of_lt_succ (Nat.lt_of_mul_lt_mul_left (h.trans_lt bill))

#print axioms pivot_sum

/-! Connecting the pivot count to a rectangular bank. -/

/-- Each positive order occurs at most step times, even when the final
interval is shorter. -/
theorem repeat_bound (Z step : ℕ) (pos : 0 < step) (C : ℕ → ℕ) :
    (∑ W ∈ range Z, C ((Z-1-W)/step)) ≤ step * ∑ i ∈ range Z, C i := by
  let index := fun W : ℕ => (Z-1-W)/step
  have maps : ∀ W ∈ range Z, index W ∈ range Z := by
    intro W hW
    have := mem_range.mp hW
    exact mem_range.mpr ((Nat.div_le_self (Z-1-W) step).trans_lt (by omega))
  change (∑ W ∈ range Z, C (index W)) ≤ _
  rw [← Finset.sum_fiberwise_of_maps_to (g:=index) maps,Finset.mul_sum]
  refine sum_le_sum fun i _ => ?_
  let S := (range Z).filter (fun W => index W = i)
  have sub : S ⊆ Ico (Z-(i+1)*step) (Z-i*step) := by
    intro W hW
    obtain ⟨mem,eq⟩ := mem_filter.mp hW
    have hw := mem_range.mp mem
    change (Z-1-W)/step = i at eq
    have hl := (Nat.le_div_iff_mul_le pos).mp eq.ge
    have hu := (Nat.div_lt_iff_lt_mul pos).mp (show (Z-1-W)/step < i+1 by omega)
    exact mem_Ico.mpr ⟨by omega,by omega⟩
  have card := card_le_card sub
  rw [Nat.card_Ico,Nat.succ_mul] at card
  calc
    _ = ∑ _ ∈ S, C i := sum_congr rfl fun W hw => congrArg C (mem_filter.mp hw).2
    _ = S.card*C i := by simp
    _ ≤ step*C i := Nat.mul_le_mul_right _ (by omega)

/-- Bidegree (200000,200000) at multiplier 2000. The 179613 agreement
floor only weakens the inequality in the 179643 profile. -/
abbrev top : ℕ := 2000*179613
abbrev area : ℕ := 200001*200001

/-- Numerical specialization of the rectangle lower bound. R W is the
native rank at cutoff W. The input includes the pole and node charges. -/
def Supply (h : ℕ) (R : ℕ → ℕ) : Prop :=
  area * (1478349*top + 420214032 - (131071-h)*2270925522) ≤
    area*237206388080640 + h*400002*1635321538543 + ∑ W ∈ range top, R W

section
set_option maxRecDepth 18000
set_option maxHeartbeats 4000000

private def grades (g : ℕ → ℕ) (r : ℕ) : ℕ :=
  Nat.rec (motive := fun _ => ℕ) 0 (fun q prev => prev + g q) r

private theorem grades_eq (g : ℕ → ℕ) (r : ℕ) :
    (∑ q ∈ range r, g q) = grades g r := by
  induction r with
  | zero => simp [grades]
  | succ r ih =>
    change _ = grades g r + g r
    rw [Finset.sum_range_succ,ih]

private theorem slot_count : (∑ q ∈ range 2789, (min q 592+1)) = 1478349 := by
  rw [grades_eq]
  decide +kernel

private theorem slot_index :
    (∑ q ∈ range 2789, (min q 592+1)*((min q 592+1)-1)/2) = 420214032 := by
  rw [grades_eq]
  decide +kernel

private theorem slot_grade :
    (∑ q ∈ range 2789, (min q 592+1)*q) = 2270925522 := by
  rw [grades_eq]
  decide +kernel
end

/-- Instantiate with the inequality from KoalaRect.rectRankFloor at
cutoff top-1, after rewriting top-1+1 and unfolding the rectangle debit.
Only a lower bound on the volume is needed, so truncation is harmless. -/
theorem supply_of_rectangle {h : ℕ} {R : ℕ → ℕ}
    (floor : area * (∑ q ∈ range 2789, ∑ j ∈ range (min q 592+1),
        (top+j-q*(131071-h))) ≤
      area*237206388080640 + h*400002*1635321538543 + ∑ W ∈ range top, R W) :
    Supply h R := by
  have a : (∑ q ∈ range 2789, ∑ j ∈ range (min q 592+1), (top+j)) =
      1478349*top + 420214032 := by
    have row (m t : ℕ) : (∑ j ∈ range m, (t+j)) = m*t + m*(m-1)/2 := by
      calc
        _ = (∑ _ ∈ range m, t) + (∑ j ∈ range m, j) := by
          rw [← Finset.sum_add_distrib]
        _ = _ := by
          simp only [Finset.sum_const,card_range,nsmul_eq_mul,Nat.cast_id,Finset.sum_range_id]
    calc
      _ = ∑ q ∈ range 2789, ((min q 592+1)*top + (min q 592+1)*((min q 592+1)-1)/2) :=
        Finset.sum_congr rfl fun q _ => row (min q 592+1) top
      _ = _ := by rw [Finset.sum_add_distrib,← Finset.sum_mul,slot_count,slot_index]
  have b : (∑ q ∈ range 2789, ∑ _ ∈ range (min q 592+1), q*(131071-h)) =
      (131071-h)*2270925522 := by
    simp only [Finset.sum_const,card_range,nsmul_eq_mul,Nat.cast_id,← Nat.mul_assoc]
    rw [← Finset.sum_mul,slot_grade,Nat.mul_comm]
  have total : (∑ q ∈ range 2789, ∑ j ∈ range (min q 592+1), (top+j)) ≤
      (∑ q ∈ range 2789, ∑ j ∈ range (min q 592+1), (top+j-q*(131071-h))) +
      (∑ q ∈ range 2789, ∑ _ ∈ range (min q 592+1), q*(131071-h)) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun q _ => ?_
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_le_sum fun j _ => by omega
  rw [a,b] at total
  unfold Supply
  exact (Nat.mul_le_mul_left area (Nat.sub_le_of_le_add total)).trans floor

theorem window_quota {h : ℕ} (lo : 2734 ≤ h) (hi : h ≤ 33599)
    {R : ℕ → ℕ} (floor : Supply h R) :
    2*h*432873413*area < ∑ W ∈ range top, R W := by
  unfold Supply at floor
  unfold top area at floor ⊢
  omega

section Bank
variable {E : Type*} [Field E]

/-- Local obstruction on exactly forty distinct ordinates in the field of
the bank. Each law in the hypotheses concerns actual rows, with arbitrary
ranks below the indicated per-cutoff dimension. -/
theorem window_pivot [DecidableEq E] {h : ℕ} (lo : 2734 ≤ h) (hi : h ≤ 33599)
    (R : ℕ → ℕ) (V : ℕ → Submodule E (Plane E))
    (floor : Supply h R)
    (rank : ∀ W < top, R W ≤ finrank E (V W) * area)
    (shape : ∀ W < top, V W ≤ box E 2789 593)
    (s : Finset E) (v : E → E) (size : s.card = 40)
    (ord : ∀ W < top, ∀ r : ℕ, r+1 < 2130706433 → W+2*h*r < top →
      ∀ y ∈ s, ∀ Q ∈ V W, Q ∈ (fibrePoint y (v y))^(r+1))
    (G : Row E) (gp : G.primitive)
    (short : G.graphDegree + (Pade.misses G v s).card ≤ 20) :
    G.graphDegree = 1 ∧ (Pade.misses G v s).card ≤ 1 := by
  classical
  let p := G.graphDegree-1
  let g := G.polynomial.leadingCoeff.natDegree
  let n := (s.filter (fun y => G.err v y = 0)).card
  let f := (Pade.misses G v s).card
  have num : n+f=40 := (s.card_filter_add_card_filter_not (fun y => G.err v y = 0)).trans size
  have pos : 1 ≤ G.graphDegree := by unfold Row.graphDegree; omega
  change G.graphDegree + f ≤ 20 at short
  by_contra no
  have bad : 0<p ∨ 2≤f := by
    change ¬ (G.graphDegree = 1 ∧ f ≤ 1) at no
    unfold p
    omega
  have sp : 0 < 2*h := by omega
  let C := fun i => ∑ z ∈ range 593, (pivots 2788 p g n f (i+1) z).card
  have paid : (∑ i ∈ range top, C i) ≤ 432825334 :=
    pivot_sum (p:=p) g top num (by unfold p; omega) bad
  have total := (repeat_bound top (2*h) sp C).trans (Nat.mul_le_mul_left (2*h) paid)
  have upper : (∑ W ∈ range top, R W) ≤ 2*h*432825334*area := by
    refine le_trans ?_ (Nat.mul_le_mul_right area total)
    rw [Finset.sum_mul]
    refine Finset.sum_le_sum fun W hw => ?_
    have wt := mem_range.mp hw
    let r := (top-1-W)/(2*h)
    have small : r+1 < 2130706433 := by
      have e : r ≤ top-1-W := Nat.div_le_self _ _
      unfold top at e
      omega
    have cut : W+2*h*r < top := by
      have e : r*(2*h) ≤ top-1-W := (Nat.le_div_iff_mul_le sp).mp le_rfl
      rw [Nat.mul_comm r (2*h)] at e
      omega
    refine (rank W wt).trans (Nat.mul_le_mul_right _ ?_)
    exact pivot_rank G gp s v 2788 592 (r+1) (V W) (shape W wt)
      (fun Q hQ y hy => ord W wt r small cut y hy Q hQ)
  have strict := window_quota lo hi floor
  unfold area at upper strict
  omega

variable {K : Type*} [Field K] [Infinite K]

/-- A local selection may live in a smaller field than the bank. Apply
Padé interpolation there and test its image in the coefficient field. -/
theorem forty_collinear [DecidableEq K] (φ : K →+* E)
    {h : ℕ} (lo : 2734 ≤ h) (hi : h ≤ 33599)
    (R : ℕ → ℕ) (V : ℕ → Submodule E (Plane E))
    (floor : Supply h R)
    (rank : ∀ W < top, R W ≤ finrank E (V W) * area)
    (shape : ∀ W < top, V W ≤ box E 2789 593)
    (s : Finset K) (v : K → K) (size : s.card = 40)
    (ord : ∀ W < top, ∀ r : ℕ, r+1 < 2130706433 → W+2*h*r < top →
      ∀ y ∈ s, ∀ Q ∈ V W, Q ∈ (fibrePoint (φ y) (φ (v y)))^(r+1)) :
    ∃ G : Row K, G.primitive ∧ G.graphDegree = 1 ∧ (Pade.misses G v s).card ≤ 1 := by
  classical
  obtain ⟨l,_,ub,⟨G,t,gp,sub,_,kept,hits⟩,_⟩ :=
    Pade.interpolation_alternatives s v (by omega)
  have outside : Pade.misses G v s ⊆ s \ t := by
    intro y hy
    obtain ⟨ys,miss⟩ := mem_filter.mp hy
    exact mem_sdiff.mpr ⟨ys,fun yt => miss (hits y yt)⟩
  have short : G.graphDegree+(Pade.misses G v s).card ≤ 20 := by
    have := card_le_card outside
    have eq := card_sdiff_add_card_eq_card sub
    omega
  let F : Row E := ⟨G.a.map φ,G.b.map φ⟩
  let w : E → E := Function.extend φ (fun y => φ (v y)) (fun _ => 0)
  have good (y : K) : w (φ y) = φ (v y) := φ.injective.extend_apply _ _ _
  have fp : F.primitive := by
    refine ⟨?_,?_⟩
    · exact (map_ne_zero_iff (mapRingHom φ) (map_injective φ φ.injective)).mpr gp.1
    · exact gp.2.map (mapRingHom φ)
  have deg : F.graphDegree = G.graphDegree := by
    simp only [F,Row.graphDegree,natDegree_map_eq_of_injective φ.injective]
  have errors (y : K) : F.err w (φ y) ≠ 0 ↔ G.err v y ≠ 0 := by
    have e : F.err w (φ y) = φ (G.err v y) := by
      simp only [F,Row.err,good,eval_map_apply,map_sub,map_mul]
    rw [e,map_ne_zero_iff φ φ.injective]
  have count : (Pade.misses F w (s.image φ)).card = (Pade.misses G v s).card := by
    have eq : Pade.misses F w (s.image φ) = (Pade.misses G v s).image φ := by
      ext x
      constructor
      · intro hx
        obtain ⟨mem,miss⟩ := mem_filter.mp hx
        obtain ⟨y,hy,rfl⟩ := mem_image.mp mem
        exact mem_image.mpr ⟨y,mem_filter.mpr ⟨hy,(errors y).mp miss⟩,rfl⟩
      · intro hx
        obtain ⟨y,hy,rfl⟩ := mem_image.mp hx
        obtain ⟨mem,miss⟩ := mem_filter.mp hy
        exact mem_filter.mpr ⟨mem_image_of_mem _ mem,(errors y).mpr miss⟩
    rw [eq,card_image_of_injective _ φ.injective]
  have conclusion := window_pivot lo hi R V floor rank shape (s.image φ) w
    ((card_image_of_injective _ φ.injective).trans size) (by
      intro W hw r hr cut x hx
      obtain ⟨y,hy,rfl⟩ := mem_image.mp hx
      rw [good]
      exact ord W hw r hr cut y hy) F fp (by rw [deg,count]; exact short)
  rw [deg,count] at conclusion
  exact ⟨G,gp,conclusion⟩

/-- Uniform control. Different slopes on one ordinate are allowed.
After this theorem one can apply Pade.descend_control with e=40, c=2. -/
theorem window_control (φ : K →+* E) {h : ℕ} (lo : 2734 ≤ h) (hi : h ≤ 33599)
    (R : ℕ → ℕ) (V : ℕ → Submodule E (Plane E))
    (floor : Supply h R)
    (rank : ∀ W < top, R W ≤ finrank E (V W) * area)
    (shape : ∀ W < top, V W ≤ box E 2789 593)
    (sheet : K → K → Prop)
    (initial : ∃ (s : Finset K) (v : K → K), s.card = 40 ∧ ∀ y ∈ s, sheet y (v y))
    (ord : ∀ W < top, ∀ r : ℕ, r+1 < 2130706433 → W+2*h*r < top →
      ∀ y u, sheet y u → ∀ Q ∈ V W, Q ∈ (fibrePoint (φ y) (φ u))^(r+1)) :
    ∃ G : Row K, G.primitive ∧ G.graphDegree = 1 ∧ Pade.Controls G sheet 2 := by
  classical
  obtain ⟨G,gp,low,control⟩ := Pade.global_of_local sheet 40 2 1 (by decide) initial (by
    intro s v size hv
    obtain ⟨F,fp,eq,miss⟩ := forty_collinear φ lo hi R V floor rank shape s v size
      (fun W hw r hr cut y hy => ord W hw r hr cut y (v y) (hv y hy))
    exact ⟨F,fp,eq.le,by omega⟩)
  exact ⟨G,gp,by unfold Row.graphDegree at low ⊢; omega,control⟩

end Bank

/-- Read global control as an ordinary line. Every forty-point selection
has at least thirty-nine hits on this same line. -/
theorem affine_count {K : Type*} [Field K] [DecidableEq K] {sheet : K → K → Prop}
    (law : ∃ G : Row K, G.primitive ∧ G.graphDegree = 1 ∧ Pade.Controls G sheet 2) :
    ∃ a b : K, ∀ (s : Finset K) (v : K → K), (∀ y ∈ s, sheet y (v y)) →
      s.card ≤ (s.filter (fun y => v y = a*y+b)).card + 1 := by
  obtain ⟨G,gp,deg,ctrl⟩ := law
  have d := deg
  unfold Row.graphDegree at d
  have den : G.a = C (G.a.coeff 0) := eq_C_of_natDegree_eq_zero (by omega)
  have num : G.b = C (G.b.coeff 1)*X + C (G.b.coeff 0) :=
    eq_X_add_C_of_natDegree_le_one (by omega)
  have nz : G.a.coeff 0 ≠ 0 := by
    intro zero
    exact gp.1 (den.trans (by rw [zero,C_0]))
  let a := (G.a.coeff 0)⁻¹ * G.b.coeff 1
  let b := (G.a.coeff 0)⁻¹ * G.b.coeff 0
  refine ⟨a,b,?_⟩
  intro s v chosen
  let off := s.filter (fun y => ¬ v y = a*y+b)
  have charge := ctrl off v (by
    intro y hy
    obtain ⟨mem,miss⟩ := mem_filter.mp hy
    refine ⟨chosen y mem,fun zero => miss ?_⟩
    have hit : G.a.eval y * v y = G.b.eval y := sub_eq_zero.mp zero
    rw [den,num] at hit
    simp only [eval_C,eval_add,eval_mul,eval_X] at hit
    calc
      v y = (G.a.coeff 0)⁻¹ * (G.a.coeff 0 * v y) := by
        rw [← mul_assoc,inv_mul_cancel₀ nz,one_mul]
      _ = a*y+b := by rw [hit]; unfold a b; ring)
  have partition : (s.filter (fun y => v y = a*y+b)).card + off.card = s.card :=
    s.card_filter_add_card_filter_not _
  omega

#print axioms repeat_bound
#print axioms supply_of_rectangle
#print axioms window_quota
#print axioms window_pivot
#print axioms forty_collinear
#print axioms window_control
#print axioms affine_count

end
end Koala6979.Part46
