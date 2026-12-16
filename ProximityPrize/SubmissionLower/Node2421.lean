import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Ring
import ProximityPrize.SubmissionLower.NodeContact2421

section Pack
namespace Koala6971.TrimBank.Window2421.Fees
open scoped BigOperators

def nodeGain (q k c : ℕ) :=
  let K := min q (min 2258 ((10480-q)/2))
  min (2*(K-k)) (min (2*(2258-k-c)) (2258-2*c))

namespace NodeCalc

/- We work throughout with six times the price. S and P are the first and
second discrete primitives of the positive part along a progression. -/
def S (t x : ℕ) : ℕ :=
  let a := x / t
  let b := x % t
  6*(a+1)*b + 3*t*a*(a+1)

def P (t x : ℕ) : ℕ :=
  let a := x / t
  let b := x % t
  3*(a+1)*(a+2)*b + t*a*(a+1)*(a+2)

theorem sp_step (t x : ℕ) (ht : 0 < t) :
    S t x = 6*x + S t (x-t) ∧ P t x = S t x + P t (x-t) := by
  by_cases hx : x < t
  · simp [S, P, Nat.div_eq_of_lt hx, Nat.mod_eq_of_lt hx, Nat.sub_eq_zero_of_le hx.le]
  · obtain ⟨a, rfl⟩ := Nat.exists_eq_add_of_le (Nat.le_of_not_lt hx)
    have h := Nat.mod_add_div a t
    simp only [S, P, Nat.add_sub_cancel_left, Nat.add_div_left _ ht, Nat.add_mod_left]
    constructor
    · conv_rhs => lhs; rhs; rhs; rw [← h]
      ring
    · ring

theorem sstep (t x : ℕ) (ht : 0 < t) :
    S t x = 6*x + S t (x-t) := (sp_step t x ht).1

theorem pstep (t x : ℕ) (ht : 0 < t) :
    P t x = S t x + P t (x-t) := (sp_step t x ht).2

theorem s26 (x : ℕ) :
    S 2 x = S 6 x + S 6 (x-2) + S 6 (x-4) := by
  induction x using Nat.strong_induction_on with
  | ind x ih =>
    by_cases hx : x < 6
    · have : x = 0 ∨ x = 1 ∨ x = 2 ∨ x = 3 ∨ x = 4 ∨ x = 5 := by omega
      rcases this with rfl|rfl|rfl|rfl|rfl|rfl <;> decide
    · have h1 := sstep 2 x (by decide)
      have h2 := sstep 2 (x-2) (by decide)
      have h3 := sstep 2 (x-4) (by decide)
      have h4 := sstep 6 x (by decide)
      have h5 := sstep 6 (x-2) (by decide)
      have h6 := sstep 6 (x-4) (by decide)
      have h7 := ih (x-6) (by omega)
      simp only [Nat.sub_sub, Nat.reduceAdd] at *
      omega

def R1 (x : ℕ) := P 2 x + P 2 (x-1)
def R3 (x : ℕ) :=
  P 6 x + P 6 (x-2) + P 6 (x-4) + P 6 (x-3) + P 6 (x-5) + P 6 (x-7)

theorem r1step (x : ℕ) : R1 x = S 2 x + R1 (x-1) := by
  unfold R1
  have h := pstep 2 x (by decide)
  simp only [Nat.sub_sub, Nat.reduceAdd]
  omega

theorem r3step (x : ℕ) : R3 x = S 2 x + R3 (x-3) := by
  unfold R3
  have h0 := s26 x
  have h1 := pstep 6 x (by decide)
  have h2 := pstep 6 (x-2) (by decide)
  have h3 := pstep 6 (x-4) (by decide)
  simp only [Nat.sub_sub, Nat.reduceAdd] at *
  omega

def cells (x a b m : ℕ) :=
  ∑ c ∈ Finset.range (m+1), (x - 2 * min a (b-c))

theorem cells_flat (x a b m : ℕ) (hm : m+a ≤ b) :
    cells x a b m = (m+1)*(x-2*a) := by
  unfold cells
  calc
    _ = ∑ _c ∈ Finset.range (m+1), (x-2*a) := by
      apply Finset.sum_congr rfl
      intro c hc
      have := Finset.mem_range.mp hc
      rw [min_eq_left (by omega : a ≤ b-c)]
    _ = _ := by simp

theorem cells_ramp (x a b m : ℕ) (ha : a ≤ b) (hm : b-a ≤ m) (hm' : m ≤ b) :
    6*cells x a b m + S 2 (x-2*a) =
      S 2 (x-2*(b-m)) + (b-a+1)*(6*(x-2*a)) := by
  induction m, hm using Nat.le_induction with
  | base =>
    rw [cells_flat _ _ _ _ (by omega), show b-(b-a) = a by omega]
    ring
  | succ m hm ih =>
    specialize ih (by omega)
    have hs := sstep 2 (x-2*(b-(m+1))) (by decide)
    rw [show x-2*(b-(m+1))-2 = x-2*(b-m) by omega] at hs
    unfold cells at *
    rw [Finset.sum_range_succ, min_eq_right (by omega : b-(m+1) ≤ a)]
    omega


def row (q K k : ℕ) :=
  6 * cells (5000+k-q) (min (K-k) (min (2258-k) 1129))
                        (min (2258-k) 1129) (min k (2258-k))

def Kmax (q : ℕ) := min q (min 2258 ((10480-q)/2))

theorem row_eq (q k : ℕ) :
    row q (Kmax q) k =
      6 * ∑ c ∈ Finset.range (min k (2258-k)+1), (5000+k-q-nodeGain q k c) := by
  unfold row cells
  congr 1
  apply Finset.sum_congr rfl
  intro c hc
  unfold nodeGain
  change 5000+k-q-2*min (min (Kmax q-k) (min (2258-k) 1129))
    (min (2258-k) 1129-c) =
    5000+k-q-min (2*(Kmax q-k)) (min (2*(2258-k-c)) (2258-2*c))
  have he : min (min (Kmax q-k) (min (2258-k) 1129)) (min (2258-k) 1129-c) =
            min (Kmax q-k) (min (2258-k) 1129-c) := by
    rw [min_assoc, min_eq_right (Nat.sub_le _ _)]
  rw [he]
  generalize Kmax q-k = t
  omega

def total (q K m : ℕ) := ∑ k ∈ Finset.range m, row q K k

theorem telescope (q K l u : ℕ) (A D : ℕ → ℕ) (hlu : l ≤ u)
    (h : ∀ k, l ≤ k → k < u →
      row q K k + A k + D (k+1) = A (k+1) + D k) :
    total q K u = total q K l + (A u + D l - (A l + D u)) := by
  have htotal : total q K u + A l + D u = total q K l + A u + D l := by
    induction u, hlu using Nat.le_induction with
    | base => rfl
    | succ u hu ih =>
      specialize ih (fun k h1 h2 => h k h1 (by omega))
      have hs := h u hu (by omega)
      have ht : total q K (u+1) = total q K u + row q K u := Finset.sum_range_succ _ _
      omega
  have hmono : total q K l ≤ total q K u := by
    exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono hlu)
      (fun _ _ _ => Nat.zero_le _)
  omega

def x1 (q k : ℕ) := 2741+k-q
def x2 (q k : ℕ) := 2739+3*k-q
def x3 (q K k : ℕ) := 4997+3*k-2*K-q
def x4 (q k : ℕ) := 4999+k-q

def A0 (q K k : ℕ) := (k+1)*S 3 (x3 q K k)
def D0 (q K k : ℕ) := P 3 (x3 q K k)
def A1 (q k : ℕ) := R3 (x2 q k) + S 1 (x1 q k)
def D1 (q k : ℕ) := R1 (x1 q k)
def A2 (q K k : ℕ) := R3 (x2 q k) + (k+1-(K-1129))*S 3 (x3 q K k)
def D2 (q K k : ℕ) := R3 (x3 q K k) + P 3 (x3 q K k)
def A3 (q K k : ℕ) := R1 (x4 q k) + (2259-K)*S 3 (x3 q K k)
def D3 (q K k : ℕ) := R3 (x3 q K k)


theorem weighted (u x : ℕ) :
    u*(6*x) + u*S 3 (x-3) + P 3 x =
      (u+1)*S 3 x + P 3 (x-3) := by
  rw [pstep 3 x (by decide), sstep 3 x (by decide)]
  ring

theorem row0 (q K k : ℕ) (hK : K ≤ 1129) (hk : k < K+1) :
    row q K k + A0 q K k + D0 q K (k+1) = A0 q K (k+1) + D0 q K k := by
  unfold row A0 D0
  rw [min_eq_left (by omega : k ≤ 2258-k), min_eq_right (by omega : 1129 ≤ 2258-k),
      min_eq_left (by omega : K-k ≤ 1129), cells_flat _ _ _ _ (by omega),
      show 5000+k-q-2*(K-k) = x3 q K (k+1) by unfold x3; omega,
      show x3 q K k = x3 q K (k+1)-3 by unfold x3; omega,
      ← Nat.mul_assoc, Nat.mul_comm 6, Nat.mul_assoc]
  exact weighted _ _

theorem row1 (q K k : ℕ) (hK : K ≤ 2258) (hk : k < K-1129) :
    row q K k + A1 q k + D1 q (k+1) = A1 q (k+1) + D1 q k := by
  unfold row A1 D1
  rw [min_eq_left (by omega : k ≤ 2258-k), min_eq_right (by omega : 1129 ≤ 2258-k),
      min_eq_right (by omega : 1129 ≤ K-k)]
  have h := cells_ramp (5000+k-q) 1129 1129 k (by omega) (by omega) (by omega)
  rw [show 5000+k-q-2*1129 = x1 q (k+1) by unfold x1; omega,
      show 5000+k-q-2*(1129-k) = x2 q (k+1) by unfold x2; omega,
      show 1129-1129+1=1 by decide, one_mul] at h
  rw [show x2 q k = x2 q (k+1)-3 by unfold x2; omega,
      show x1 q k = x1 q (k+1)-1 by unfold x1; omega]
  have h1 := r3step (x2 q (k+1))
  have h2 := r1step (x1 q (k+1))
  have h3 := sstep 1 (x1 q (k+1)) (by decide)
  omega


theorem row2 (q K k : ℕ) (hK : 1129 ≤ K) (hl : K-1129 ≤ k) (hk : k < 1129) :
    row q K k + A2 q K k + D2 q K (k+1) = A2 q K (k+1) + D2 q K k := by
  unfold row A2 D2
  rw [min_eq_left (by omega : k ≤ 2258-k), min_eq_right (by omega : 1129 ≤ 2258-k),
      min_eq_left (by omega : K-k ≤ 1129)]
  have h := cells_ramp (5000+k-q) (K-k) 1129 k (by omega) (by omega) (by omega)
  rw [show 5000+k-q-2*(K-k) = x3 q K (k+1) by unfold x3; omega,
      show 5000+k-q-2*(1129-k) = x2 q (k+1) by unfold x2; omega,
      show 1129-(K-k)+1 = k+1-(K-1129) by omega] at h
  rw [show x2 q k = x2 q (k+1)-3 by unfold x2; omega,
      show x3 q K k = x3 q K (k+1)-3 by unfold x3; omega,
      show k+1+1-(K-1129) = k+1-(K-1129)+1 by omega]
  have h1 := r3step (x2 q (k+1))
  have h2 := r3step (x3 q K (k+1))
  have h3 := weighted (k+1-(K-1129)) (x3 q K (k+1))
  omega

theorem row3 (q K k : ℕ) (hK : K ≤ 2258) (hl : 1129 ≤ k) (hk : k < K+1) :
    row q K k + A3 q K k + D3 q K (k+1) = A3 q K (k+1) + D3 q K k := by
  unfold row A3 D3
  rw [min_eq_right (by omega : 2258-k ≤ k), min_eq_left (by omega : 2258-k ≤ 1129),
      min_eq_left (by omega : K-k ≤ 2258-k)]
  have h := cells_ramp (5000+k-q) (K-k) (2258-k) (2258-k) (by omega) (by omega) (by omega)
  rw [show 5000+k-q-2*(K-k) = x3 q K (k+1) by unfold x3; omega,
      show 5000+k-q-2*(2258-k-(2258-k)) = x4 q (k+1) by unfold x4; omega,
      show 2258-k-(K-k)+1 = 2259-K by omega] at h
  rw [show x4 q k = x4 q (k+1)-1 by unfold x4; omega,
      show x3 q K k = x3 q K (k+1)-3 by unfold x3; omega]
  have h1 := r1step (x4 q (k+1))
  have h2 := r3step (x3 q K (k+1))
  have h3 := congrArg (fun z => (2259-K)*z) (sstep 3 (x3 q K (k+1)) (by decide))
  rw [Nat.mul_add] at h3
  omega

def segment (A D : ℕ → ℕ) (l u : ℕ) := A u + D l - (A l + D u)

def price (q : ℕ) :=
  let K := Kmax q
  if K ≤ 1129 then segment (A0 q K) (D0 q K) 0 (K+1) else
  segment (A1 q) (D1 q) 0 (K-1129) +
  segment (A2 q K) (D2 q K) (K-1129) 1129 +
  segment (A3 q K) (D3 q K) 1129 (K+1)

theorem price_eq (q : ℕ) :
    price q = total q (Kmax q) (Kmax q+1) := by
  have hK : Kmax q ≤ 2258 := by unfold Kmax; omega
  have hz : total q (Kmax q) 0 = 0 := by simp [total]
  unfold price
  dsimp only
  split
  · rename_i h
    rw [telescope q (Kmax q) 0 _ (A0 q (Kmax q)) (D0 q (Kmax q)) (by omega)
      (fun k _ hk => row0 q _ k h hk), hz, zero_add]
    rfl
  · rw [telescope q (Kmax q) 1129 _ (A3 q (Kmax q)) (D3 q (Kmax q)) (by omega)
          (fun k hl hk => row3 q _ k hK hl hk),
        telescope q (Kmax q) (Kmax q-1129) 1129 (A2 q (Kmax q)) (D2 q (Kmax q))
          (by omega) (fun k hl hk => row2 q _ k (by omega) hl hk),
        telescope q (Kmax q) 0 (Kmax q-1129) (A1 q) (D1 q) (by omega)
          (fun k _ hk => row1 q _ k hK hk), hz, zero_add]
    rfl


/- The remaining 6790 terms are evaluated in two nested folds to bound the
kernel recursion depth. 6790 = 70 * 97. -/
def fold (f : ℕ → ℕ) (start : ℕ) : ℕ → ℕ
  | 0 => 0
  | n+1 => fold f start n + f (start+n)

theorem fold_eq (f : ℕ → ℕ) (start n : ℕ) :
    (∑ i ∈ Finset.range start, f i) + fold f start n =
    ∑ i ∈ Finset.range (start+n), f i := by
  induction n with
  | zero => simp [fold]
  | succ n ih =>
    rw [fold, ← Nat.add_assoc, ih, ← Nat.add_assoc, Finset.sum_range_succ]

def batch (i : ℕ) := fold price (97*i) 97

theorem batch_eq (n : ℕ) :
    fold batch 0 n = ∑ q ∈ Finset.range (97*n), price q := by
  induction n with
  | zero => simp [fold]
  | succ n ih =>
    rw [fold, zero_add, batch, ih, fold_eq, Nat.mul_succ]


set_option maxHeartbeats 1500000
theorem chk0 : batch 0 = 4637711232 := by decide +kernel
theorem chk1 : batch 1 = 31362413838 := by decide +kernel
theorem chk2 : batch 2 = 83068801800 := by decide +kernel
theorem chk3 : batch 3 = 158163348060 := by decide +kernel
theorem chk4 : batch 4 = 255052525560 := by decide +kernel
theorem chk5 : batch 5 = 372142807242 := by decide +kernel
theorem chk6 : batch 6 = 507840666048 := by decide +kernel
theorem chk7 : batch 7 = 660552574920 := by decide +kernel
theorem chk8 : batch 8 = 828685006800 := by decide +kernel
theorem chk9 : batch 9 = 1010644434630 := by decide +kernel
theorem chk10 : batch 10 = 1204837331352 := by decide +kernel
theorem chk11 : batch 11 = 1409340708888 := by decide +kernel
theorem chk12 : batch 12 = 1606526621640 := by decide +kernel
theorem chk13 : batch 13 = 1773375007290 := by decide +kernel
theorem chk14 : batch 14 = 1909612340520 := by decide +kernel
theorem chk15 : batch 15 = 2016832148388 := by decide +kernel
theorem chk16 : batch 16 = 2096627957952 := by decide +kernel
theorem chk17 : batch 17 = 2150593296270 := by decide +kernel
theorem chk18 : batch 18 = 2180321690400 := by decide +kernel
theorem chk19 : batch 19 = 2187406667400 := by decide +kernel
theorem chk20 : batch 20 = 2173441754328 := by decide +kernel
theorem chk21 : batch 21 = 2140020478242 := by decide +kernel
theorem chk22 : batch 22 = 2088736366200 := by decide +kernel
theorem chk23 : batch 23 = 2022066366750 := by decide +kernel
theorem chk24 : batch 24 = 1950040819200 := by decide +kernel
theorem chk25 : batch 25 = 1877954706600 := by decide +kernel
theorem chk26 : batch 26 = 1805868594000 := by decide +kernel
theorem chk27 : batch 27 = 1733782481400 := by decide +kernel
theorem chk28 : batch 28 = 1661698668300 := by decide +kernel
theorem chk29 : batch 29 = 1589676726744 := by decide +kernel
theorem chk30 : batch 30 = 1517875681752 := by decide +kernel
theorem chk31 : batch 31 = 1446472562190 := by decide +kernel
theorem chk32 : batch 32 = 1375644426618 := by decide +kernel
theorem chk33 : batch 33 = 1305568333596 := by decide +kernel
theorem chk34 : batch 34 = 1236421341690 := by decide +kernel
theorem chk35 : batch 35 = 1168380509460 := by decide +kernel
theorem chk36 : batch 36 = 1101622895466 := by decide +kernel
theorem chk37 : batch 37 = 1036325558274 := by decide +kernel
theorem chk38 : batch 38 = 972665556444 := by decide +kernel
theorem chk39 : batch 39 = 910819947906 := by decide +kernel
theorem chk40 : batch 40 = 850955079336 := by decide +kernel
theorem chk41 : batch 41 = 793147971048 := by decide +kernel
theorem chk42 : batch 42 = 737403503736 := by decide +kernel
theorem chk43 : batch 43 = 683721677406 := by decide +kernel
theorem chk44 : batch 44 = 632102492058 := by decide +kernel
theorem chk45 : batch 45 = 582545947686 := by decide +kernel
theorem chk46 : batch 46 = 535052044296 := by decide +kernel
theorem chk47 : batch 47 = 489620781888 := by decide +kernel
theorem chk48 : batch 48 = 446252160456 := by decide +kernel
theorem chk49 : batch 49 = 404946180006 := by decide +kernel
theorem chk50 : batch 50 = 365702840538 := by decide +kernel
theorem chk51 : batch 51 = 328522142046 := by decide +kernel
theorem chk52 : batch 52 = 293404084536 := by decide +kernel
theorem chk53 : batch 53 = 260348668008 := by decide +kernel
theorem chk54 : batch 54 = 229355892456 := by decide +kernel
theorem chk55 : batch 55 = 200425757886 := by decide +kernel
theorem chk56 : batch 56 = 173558264298 := by decide +kernel
theorem chk57 : batch 57 = 148753411686 := by decide +kernel
theorem chk58 : batch 58 = 126011200056 := by decide +kernel
theorem chk59 : batch 59 = 105331629408 := by decide +kernel
theorem chk60 : batch 60 = 86714699736 := by decide +kernel
theorem chk61 : batch 61 = 70146637980 := by decide +kernel
theorem chk62 : batch 62 = 55372060104 := by decide +kernel
theorem chk63 : batch 63 = 42257419188 := by decide +kernel
theorem chk64 : batch 64 = 30903946938 := by decide +kernel
theorem chk65 : batch 65 = 21326511654 := by decide +kernel
theorem chk66 : batch 66 = 13525633548 := by decide +kernel
theorem chk67 : batch 67 = 7500779808 := by decide +kernel
theorem chk68 : batch 68 = 3252451236 := by decide +kernel
theorem chk69 : batch 69 = 780235494 := by decide +kernel

theorem appendCheck (n a b : ℕ) (h : fold batch 0 n = a) (h' : batch n = b) :
    fold batch 0 (n+1) = a+b := by
  rw [fold, zero_add, h, h']

theorem numeric : fold batch 0 70 = 62281649939910 := by
  have f0 : fold batch 0 0 = 0 := rfl
  have f1 : fold batch 0 1 = 4637711232 := appendCheck 0 0 _ f0 chk0
  have f2 : fold batch 0 2 = 36000125070 := appendCheck 1 4637711232 _ f1 chk1
  have f3 : fold batch 0 3 = 119068926870 := appendCheck 2 36000125070 _ f2 chk2
  have f4 : fold batch 0 4 = 277232274930 := appendCheck 3 119068926870 _ f3 chk3
  have f5 : fold batch 0 5 = 532284800490 := appendCheck 4 277232274930 _ f4 chk4
  have f6 : fold batch 0 6 = 904427607732 := appendCheck 5 532284800490 _ f5 chk5
  have f7 : fold batch 0 7 = 1412268273780 := appendCheck 6 904427607732 _ f6 chk6
  have f8 : fold batch 0 8 = 2072820848700 := appendCheck 7 1412268273780 _ f7 chk7
  have f9 : fold batch 0 9 = 2901505855500 := appendCheck 8 2072820848700 _ f8 chk8
  have f10 : fold batch 0 10 = 3912150290130 := appendCheck 9 2901505855500 _ f9 chk9
  have f11 : fold batch 0 11 = 5116987621482 := appendCheck 10 3912150290130 _ f10 chk10
  have f12 : fold batch 0 12 = 6526328330370 := appendCheck 11 5116987621482 _ f11 chk11
  have f13 : fold batch 0 13 = 8132854952010 := appendCheck 12 6526328330370 _ f12 chk12
  have f14 : fold batch 0 14 = 9906229959300 := appendCheck 13 8132854952010 _ f13 chk13
  have f15 : fold batch 0 15 = 11815842299820 := appendCheck 14 9906229959300 _ f14 chk14
  have f16 : fold batch 0 16 = 13832674448208 := appendCheck 15 11815842299820 _ f15 chk15
  have f17 : fold batch 0 17 = 15929302406160 := appendCheck 16 13832674448208 _ f16 chk16
  have f18 : fold batch 0 18 = 18079895702430 := appendCheck 17 15929302406160 _ f17 chk17
  have f19 : fold batch 0 19 = 20260217392830 := appendCheck 18 18079895702430 _ f18 chk18
  have f20 : fold batch 0 20 = 22447624060230 := appendCheck 19 20260217392830 _ f19 chk19
  have f21 : fold batch 0 21 = 24621065814558 := appendCheck 20 22447624060230 _ f20 chk20
  have f22 : fold batch 0 22 = 26761086292800 := appendCheck 21 24621065814558 _ f21 chk21
  have f23 : fold batch 0 23 = 28849822659000 := appendCheck 22 26761086292800 _ f22 chk22
  have f24 : fold batch 0 24 = 30871889025750 := appendCheck 23 28849822659000 _ f23 chk23
  have f25 : fold batch 0 25 = 32821929844950 := appendCheck 24 30871889025750 _ f24 chk24
  have f26 : fold batch 0 26 = 34699884551550 := appendCheck 25 32821929844950 _ f25 chk25
  have f27 : fold batch 0 27 = 36505753145550 := appendCheck 26 34699884551550 _ f26 chk26
  have f28 : fold batch 0 28 = 38239535626950 := appendCheck 27 36505753145550 _ f27 chk27
  have f29 : fold batch 0 29 = 39901234295250 := appendCheck 28 38239535626950 _ f28 chk28
  have f30 : fold batch 0 30 = 41490911021994 := appendCheck 29 39901234295250 _ f29 chk29
  have f31 : fold batch 0 31 = 43008786703746 := appendCheck 30 41490911021994 _ f30 chk30
  have f32 : fold batch 0 32 = 44455259265936 := appendCheck 31 43008786703746 _ f31 chk31
  have f33 : fold batch 0 33 = 45830903692554 := appendCheck 32 44455259265936 _ f32 chk32
  have f34 : fold batch 0 34 = 47136472026150 := appendCheck 33 45830903692554 _ f33 chk33
  have f35 : fold batch 0 35 = 48372893367840 := appendCheck 34 47136472026150 _ f34 chk34
  have f36 : fold batch 0 36 = 49541273877300 := appendCheck 35 48372893367840 _ f35 chk35
  have f37 : fold batch 0 37 = 50642896772766 := appendCheck 36 49541273877300 _ f36 chk36
  have f38 : fold batch 0 38 = 51679222331040 := appendCheck 37 50642896772766 _ f37 chk37
  have f39 : fold batch 0 39 = 52651887887484 := appendCheck 38 51679222331040 _ f38 chk38
  have f40 : fold batch 0 40 = 53562707835390 := appendCheck 39 52651887887484 _ f39 chk39
  have f41 : fold batch 0 41 = 54413662914726 := appendCheck 40 53562707835390 _ f40 chk40
  have f42 : fold batch 0 42 = 55206810885774 := appendCheck 41 54413662914726 _ f41 chk41
  have f43 : fold batch 0 43 = 55944214389510 := appendCheck 42 55206810885774 _ f42 chk42
  have f44 : fold batch 0 44 = 56627936066916 := appendCheck 43 55944214389510 _ f43 chk43
  have f45 : fold batch 0 45 = 57260038558974 := appendCheck 44 56627936066916 _ f44 chk44
  have f46 : fold batch 0 46 = 57842584506660 := appendCheck 45 57260038558974 _ f45 chk45
  have f47 : fold batch 0 47 = 58377636550956 := appendCheck 46 57842584506660 _ f46 chk46
  have f48 : fold batch 0 48 = 58867257332844 := appendCheck 47 58377636550956 _ f47 chk47
  have f49 : fold batch 0 49 = 59313509493300 := appendCheck 48 58867257332844 _ f48 chk48
  have f50 : fold batch 0 50 = 59718455673306 := appendCheck 49 59313509493300 _ f49 chk49
  have f51 : fold batch 0 51 = 60084158513844 := appendCheck 50 59718455673306 _ f50 chk50
  have f52 : fold batch 0 52 = 60412680655890 := appendCheck 51 60084158513844 _ f51 chk51
  have f53 : fold batch 0 53 = 60706084740426 := appendCheck 52 60412680655890 _ f52 chk52
  have f54 : fold batch 0 54 = 60966433408434 := appendCheck 53 60706084740426 _ f53 chk53
  have f55 : fold batch 0 55 = 61195789300890 := appendCheck 54 60966433408434 _ f54 chk54
  have f56 : fold batch 0 56 = 61396215058776 := appendCheck 55 61195789300890 _ f55 chk55
  have f57 : fold batch 0 57 = 61569773323074 := appendCheck 56 61396215058776 _ f56 chk56
  have f58 : fold batch 0 58 = 61718526734760 := appendCheck 57 61569773323074 _ f57 chk57
  have f59 : fold batch 0 59 = 61844537934816 := appendCheck 58 61718526734760 _ f58 chk58
  have f60 : fold batch 0 60 = 61949869564224 := appendCheck 59 61844537934816 _ f59 chk59
  have f61 : fold batch 0 61 = 62036584263960 := appendCheck 60 61949869564224 _ f60 chk60
  have f62 : fold batch 0 62 = 62106730901940 := appendCheck 61 62036584263960 _ f61 chk61
  have f63 : fold batch 0 63 = 62162102962044 := appendCheck 62 62106730901940 _ f62 chk62
  have f64 : fold batch 0 64 = 62204360381232 := appendCheck 63 62162102962044 _ f63 chk63
  have f65 : fold batch 0 65 = 62235264328170 := appendCheck 64 62204360381232 _ f64 chk64
  have f66 : fold batch 0 66 = 62256590839824 := appendCheck 65 62235264328170 _ f65 chk65
  have f67 : fold batch 0 67 = 62270116473372 := appendCheck 66 62256590839824 _ f66 chk66
  have f68 : fold batch 0 68 = 62277617253180 := appendCheck 67 62270116473372 _ f67 chk67
  have f69 : fold batch 0 69 = 62280869704416 := appendCheck 68 62277617253180 _ f68 chk68
  have f70 : fold batch 0 70 = 62281649939910 := appendCheck 69 62280869704416 _ f69 chk69
  exact f70

def raw (q : ℕ) :=
  ∑ k ∈ Finset.range (min q (min 2258 ((10480-q)/2)) + 1),
    ∑ c ∈ Finset.range (min k (2258-k)+1), (5000+k-q-nodeGain q k c)

theorem raw_eq (q : ℕ) : 6 * raw q = price q := by
  rw [raw, price_eq, total, Finset.mul_sum]
  exact Finset.sum_congr rfl (fun k _ => (row_eq q k).symm)

theorem raw_total (n : ℕ) :
    6 * (∑ q ∈ Finset.range (97*n), raw q) = fold batch 0 n := by
  rw [batch_eq, Finset.mul_sum]
  exact Finset.sum_congr rfl (fun q _ => raw_eq q)

theorem close {x : ℕ} (h : 6*x = 62281649939910) :
    x ≤ 10380274989985 := by omega

theorem close_sum (m n : ℕ) (hm : m = 97*n) (hn : fold batch 0 n = 62281649939910) :
    (∑ q ∈ Finset.range m,
       ∑ k ∈ Finset.range (min q (min 2258 ((10480-q)/2)) + 1),
         ∑ c ∈ Finset.range (min k (2258-k) + 1),
            (5000+k-q-nodeGain q k c)) ≤ 10380274989985 := by
  subst m
  simpa only [raw] using close ((raw_total n).trans hn)

end NodeCalc

theorem node_price :
    (∑ q ∈ Finset.range 6790,
       ∑ k ∈ Finset.range (min q (min 2258 ((10480-q)/2)) + 1),
         ∑ c ∈ Finset.range (min k (2258-k) + 1),
            (5000+k-q-nodeGain q k c)) ≤ 10380274989985 :=
  NodeCalc.close_sum 6790 70 (by decide) NodeCalc.numeric

#print axioms node_price
end Koala6971.TrimBank.Window2421.Fees
end Pack

section Pack
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 18000
set_option maxHeartbeats 1500000
namespace Koala6971.TrimBank.Window2421
noncomputable section
open K1 K1_13 K1_13_4 K1_13_4_2

theorem node_bound (C : ℕ) (α w : Geom) (V : Submodule Geom PhysicalRow)
    [Module.Finite Geom V] (hC : C = 10297 ∨ C = 14433)
    (fit : ∀ F ∈ V, Caps box F ∧ seedDegree F ≤ C)
    (clip : ∀ F ∈ V, clipped F) :
    codimIn V (contactAt α w) ≤ (C+1)*10380274989985 :=
  node_bound_of_price (by simpa only [Pivot.cnt, Pivot.gain, Pivot.limit, Fees.nodeGain] using Fees.node_price) C α w V hC fit clip

#print axioms node_bound
end
end Koala6971.TrimBank.Window2421
end Pack
