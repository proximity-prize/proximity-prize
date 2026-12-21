import ProximityPrize.SubmissionLower.ProofFullClipped7054

set_option autoImplicit false
set_option Elab.async false

section FullBandStep7054

set_option maxHeartbeats 650000
set_option maxRecDepth 14000
set_option backward.isDefEq.respectTransparency false

namespace Koala7054.Columns
noncomputable section

open Finset Koala7000.TriNodeRank Koala7000.Plucker
open scoped BigOperators
variable {D w q k s b r a τ x M u : ℕ}


namespace Band
variable {g f i z A B t n h j l y v : ℕ} {θ : ℤ}


def block (θ x : ℤ) : ℤ := let y : ℤ := x.toNat; y*(2*θ+y-1)
def cube (θ x : ℤ) : ℤ := let y : ℤ := x.toNat; y*(y+1)*(3*θ+y-1)

lemma diff (θ x : ℤ) :
    cube θ x - cube θ (x-1) = 3*block θ x := by
  unfold cube block
  dsimp
  by_cases hx : 0 < x
  · rw [Int.toNat_of_nonneg (show 0 ≤ x by omega),
      Int.toNat_of_nonneg (show 0 ≤ x-1 by omega)]
    ring
  simp [show x.toNat = 0 by omega,show (x-1).toNat = 0 by omega]

lemma slice (θ x : ℤ) (n : ℕ) :
    3 * (∑ i ∈ range n, block θ (x-i)) = cube θ x - cube θ (x-n) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [sum_range_succ,mul_add,ih,←diff]
    push_cast
    rw [←sub_sub]
    ring

def term (θ : ℤ) (n t a b k : ℕ) : ℤ :=
  if t ≤ k ∧ k+a < n+b then θ+k-t else 0

lemma term_sum (θ : ℤ) (n t a b : ℕ) (hs : b ≤ a) :
    2 * (∑ k ∈ range n, term θ n t a b k) = block θ (n+b-a-t:ℤ) := by
  have he : ((range n).filter fun k => t ≤ k ∧ k+a < n+b) = Ico t (n+b-a) := by
    ext k;simp only [mem_filter,mem_range,mem_Ico];omega
  unfold term block
  rw [←Finset.sum_filter,he,Finset.sum_Ico_eq_sum_range]
  rw [show ((n:ℤ)+b-a-t).toNat = n+b-a-t by omega]
  have h (x : ℕ) : θ+↑(t+x)-t = θ+1*x := by push_cast;ring
  simp only [h]
  rw [affine_sum]
  ring

end Band

end
end Koala7054.Columns

end FullBandStep7054

section FullBandDual7054

set_option maxHeartbeats 850000
set_option maxRecDepth 14000
set_option backward.isDefEq.respectTransparency false

namespace Koala7054.Columns
noncomputable section

open Finset Koala7000.TriNodeRank Koala7000.Plucker
open scoped BigOperators
variable {D w q k s b r a τ x M u : ℕ}


namespace Band
variable {g f i z A B t n h j l y v : ℕ} {θ : ℤ}


def cutoff (D w q s : ℕ) := w+(D+w)-q-s
def start (D w A q s l : ℕ) : ℤ := A+1+(cutoff D w q s:ℤ)-q-w-l
def localGain (D w g A s l q k : ℕ) : ℤ :=
  (if cutoff D w q s ≤ k then
    (start D w A q s l + k - cutoff D w q s) *
      ((cCount w w (w/2) (D+w) q k:ℤ) - rCount w (D+w) g q k) else 0)
  - (↑(k-(w+l)-q:ℕ):ℤ)*cCount w w (w/2) (D+w) q k

lemma local_le (hq : q ≤ D) (hh : D+s+l ≤ A+1+w) (hA : D ≤ A+1) :
    localGain D w g A s l q k ≤
      (A+1+(↑(k-(w+l):ℕ):ℤ)-q)*uCount w w (w/2) (D+w) g q k
      - (↑(k-(w+l)-q:ℕ):ℤ)*cCount w w (w/2) (D+w) q k := by
  have hp : 0 ≤ (A:ℤ)+1+↑(k-(w+l):ℕ)-q := by
    by_cases h : cutoff D w q s ≤ k
    · unfold cutoff at h;omega
    omega
  unfold localGain
  refine sub_le_sub ?_ le_rfl
  split
  next hk =>
    have hl : 0 ≤ start D w A q s l + k - cutoff D w q s := by
      unfold start cutoff at *;omega
    refine le_trans (mul_le_mul_of_nonneg_left ?_ hl)
      (mul_le_mul_of_nonneg_right (show (start D w A q s l + k - cutoff D w q s) ≤
        (A:ℤ)+1+↑(k-(w+l):ℕ)-q by unfold start;omega) (Int.ofNat_nonneg _))
    unfold uCount;omega
  exact mul_nonneg hp (Int.ofNat_nonneg _)

lemma at_grade (hh : D+s+l ≤ A+1+w) (hA : D ≤ A+1) :
    (∑ q ∈ range (D+1), localGain D w g A s l q k) ≤
      ((A:ℤ)+1)*gradeU D w w (w/2) (D+w) g k-gradeG D w w (w/2) (D+w) g k := by
  have h := Int.ofNat_le.mpr (grade_dual D w w (w/2) (D+w) g k (k-(w+l)))
  rw [gradeNum] at h
  simp only [Nat.cast_add,Nat.cast_mul,Nat.cast_sum] at h
  rw [le_sub_iff_add_le]
  apply le_of_add_le_add_right (a := (↑(k-(w+l):ℕ):ℤ)*gradeU D w w (w/2) (D+w) g k)
  rw [add_assoc]
  refine (add_le_add le_rfl h).trans ?_
  unfold gradeU
  rw [Nat.cast_sum,←sum_add_distrib,←sum_add_distrib,Finset.mul_sum,Finset.mul_sum,←sum_add_distrib]
  apply sum_le_sum
  intro q hq
  refine (add_le_add (local_le (Nat.le_of_lt_succ (mem_range.mp hq)) hh hA) le_rfl).trans_eq ?_
  ring

end Band

end
end Koala7054.Columns

end FullBandDual7054

section FullBandExpand7054

set_option maxHeartbeats 820000
set_option maxRecDepth 14000
set_option backward.isDefEq.respectTransparency false

namespace Koala7054.Columns
noncomputable section

open Finset Koala7000.TriNodeRank Koala7000.Plucker
open scoped BigOperators
variable {D w q k s b r a τ x M u : ℕ}


namespace Band
variable {g f i z A B t n h j l y v : ℕ} {θ : ℤ}


def zone (q : ℕ) := ((range (q+1)) ×ˢ (range (q+1))).filter fun yz => yz.1+yz.2 ≤ q

lemma zone_mem {p : ℕ × ℕ} : p ∈ zone q ↔ p.1+p.2 ≤ q := by
  simp only [zone,mem_filter,mem_product,mem_range];omega

lemma row_eq :
    rCount w (D+w) g q k =
    ∑ p ∈ zone q, if p.1+q+k+2*p.2 < w+(D+w)+3*min p.2 g then 1 else 0 := by
  rw [←sum_filter]
  simp [rCount,zone,filter_filter]

lemma col_sum (θ : ℤ) (ht : w ≤ t) :
    (if t ≤ k then (θ+k-t)*(cCount w w (w/2) (D+w) q k:ℤ) else 0) =
    ∑ p ∈ layer q w, term θ (w+(D+w)) t (depth p) 0 k := by
  rw [cols,Nat.cast_sum,Finset.mul_sum]
  split
  next h =>
    apply Finset.sum_congr rfl
    intro p _
    simp [term,h,activeCol,le_trans (ht.trans h) (Nat.le_add_right k (depth p)),mul_ite]
  next h => simp [term,h]

lemma row_sum (θ : ℤ) (t : ℕ) :
    (if t ≤ k then (θ+k-t)*(rCount w (D+w) g q k:ℤ) else 0) =
    ∑ p ∈ zone q, term θ (w+(D+w)) t (p.1+q+2*p.2) (3*min p.2 g) k := by
  rw [row_eq,Nat.cast_sum,Finset.mul_sum]
  split
  next h =>
    apply Finset.sum_congr rfl
    intro p _
    rw [show p.1+q+k+2*p.2 = k+(p.1+q+2*p.2) by omega]
    simp [term,h,mul_ite]
  next h => simp [term,h]

lemma pen_sum (ht : w ≤ t) :
    (↑(k-t:ℕ):ℤ)*cCount w w (w/2) (D+w) q k =
    ∑ p ∈ layer q w, term 0 (w+(D+w)) t (depth p) 0 k := by
  rw [←col_sum _ ht]
  split
  next h => rw [Nat.cast_sub h,zero_add]
  next h => simp [Nat.sub_eq_zero_of_le (le_of_not_ge h)]

lemma expand (hs : s ≤ w) (hq : q ≤ D) :
    localGain D w g A s l q k =
    (∑ p ∈ layer q w, term (start D w A q s l) (w+(D+w)) (cutoff D w q s) (depth p) 0 k)
    - (∑ p ∈ zone q, term (start D w A q s l) (w+(D+w)) (cutoff D w q s)
      (p.1+q+2*p.2) (3*min p.2 g) k)
    - (∑ p ∈ layer q w, term 0 (w+(D+w)) (w+l+q) (depth p) 0 k) := by
  have ht : w ≤ cutoff D w q s := by unfold cutoff;omega
  rw [←col_sum _ ht,←row_sum,←pen_sum (by omega : w ≤ w+l+q)]
  unfold localGain
  rw [Nat.sub_sub]
  split <;> ring

end Band

end
end Koala7054.Columns

end FullBandExpand7054

section FullBandStack7054

set_option maxHeartbeats 800000
set_option maxRecDepth 14000
set_option backward.isDefEq.respectTransparency false

namespace Koala7054.Columns
noncomputable section

open Finset Koala7000.TriNodeRank Koala7000.Plucker
open scoped BigOperators
variable {D w q k s b r a τ x M u : ℕ}


namespace Band
variable {g f i z A B t n h j l y v : ℕ} {θ : ℤ}


def stack (θ ξ : ℤ) (q w : ℕ) := ∑ p ∈ layer q w, block θ (ξ-p.1-p.2)
def bank (θ : ℤ) (q s g : ℕ) := ∑ p ∈ zone q, block θ ((s:ℤ)-2*p.2+3*min p.2 g-p.1)

lemma col_stack (θ : ℤ) (n t w q : ℕ) :
    2*(∑ k ∈ range n, ∑ p ∈ layer q w, term θ n t (depth p) 0 k) =
      stack θ ((n:ℤ)-t) q w := by
  rw [sum_comm,Finset.mul_sum]
  apply sum_congr rfl
  intro p hp
  rw [term_sum θ _ _ _ _ (Nat.zero_le _)]
  congr 1
  unfold depth
  push_cast
  ring

lemma row_stack (θ : ℤ) (hs : s ≤ w) (hq : q ≤ D) :
    2*(∑ k ∈ range (w+(D+w)), ∑ p ∈ zone q,
      term θ (w+(D+w)) (cutoff D w q s) (p.1+q+2*p.2) (3*min p.2 g) k) =
      bank θ q s g := by
  rw [sum_comm,Finset.mul_sum]
  apply sum_congr rfl
  intro p hp
  rw [zone_mem] at hp
  rw [term_sum θ _ _ _ _ (by omega)]
  congr 1
  unfold cutoff
  omega

lemma local_stack (hs : s ≤ w) (hq : q ≤ D) :
    2*(∑ k ∈ range (w+(D+w)), localGain D w g A s l q k) =
      stack (start D w A q s l) ((q:ℤ)+s) q w -
      bank (start D w A q s l) q s g - stack 0 ((D:ℤ)+w-q-l) q w := by
  simp only [expand hs hq,Finset.sum_sub_distrib,mul_sub]
  rw [col_stack,row_stack _ hs hq,col_stack]
  rw [show (↑(w+(D+w)):ℤ)-cutoff D w q s = (q:ℤ)+s by unfold cutoff;omega,
    show (↑(w+(D+w)):ℤ)-(w+l+q:ℕ) = (D:ℤ)+w-q-l by omega]

end Band

end
end Koala7054.Columns

end FullBandStack7054

section FullBandSeries7054

set_option maxHeartbeats 1120000
set_option maxRecDepth 14000
set_option backward.isDefEq.respectTransparency false

namespace Koala7054.Columns
noncomputable section

open Finset Koala7000.TriNodeRank Koala7000.Plucker
open scoped BigOperators
variable {D w q k s b r a τ x M u : ℕ}


namespace Band
variable {g f i z A B t n h j l y v : ℕ} {θ : ℤ}


def poly (θ x : ℤ) := x*(x+1)*(3*θ+x-1)
def series (θ x y : ℤ) (n : ℕ) : ℤ :=
  let a : ℤ := n
  let c := a*(a-1)
  12*a*poly θ x + 6*y*c*(3*x*x+6*θ*x+3*θ-1)
    + 6*y*y*(x+θ)*c*(2*a-1) + 3*y*y*y*c*c

lemma series_sum (θ x y : ℤ) (n : ℕ) :
    12*(∑ i ∈ range n, poly θ (x+y*i)) = series θ x y n := by
  induction n with
  | zero => simp [series]
  | succ n ih =>
    rw [sum_range_succ,mul_add,ih]
    unfold series poly
    push_cast
    ring

def rampDown (θ x : ℤ) (r n : ℕ) :=
  series θ x (-↑r) (min n ((x+(r:ℤ)-1).toNat / r))
def rampUp (θ x : ℤ) (r n : ℕ) :=
  rampDown θ (x+r*((n:ℤ)-1)) r n

lemma down (θ x : ℤ) (hr : r = 1 ∨ r = 2) (n : ℕ) :
    12*(∑ i ∈ range n, cube θ (x-r*i)) = rampDown θ x r n := by
  let k := min n ((x+(r:ℤ)-1).toNat / r)
  have hk : k ≤ n := min_le_left _ _
  rw [←sum_subset (range_mono hk) (f:=fun i : ℕ => cube θ (x-r*i)) ?_]
  · rw [rampDown,←series_sum]
    apply congrArg (fun z : ℤ => 12*z)
    apply sum_congr rfl
    intro i hi
    rw [mem_range] at hi
    have ha : 0 ≤ x-r*i := by unfold k at hi;rcases hr with rfl|rfl <;> norm_num at * <;> omega
    unfold cube poly
    dsimp
    rw [Int.toNat_of_nonneg ha]
    ring
  intro i hi hb
  rw [mem_range] at hi hb
  have ha : (x-r*i).toNat = 0 := by unfold k at hb;rcases hr with rfl|rfl <;> norm_num at * <;> omega
  simp [cube,ha]

lemma up (θ x : ℤ) (hr : r = 1 ∨ r = 2) (n : ℕ) :
    12*(∑ i ∈ range n, cube θ (x+r*i)) = rampUp θ x r n := by
  rw [rampUp,←down _ _ hr,←Finset.sum_range_reflect (f:=fun i => cube θ (x+r*i))]
  congr 1
  apply sum_congr rfl
  intro i hi
  rw [mem_range] at hi
  congr 1
  rw [Nat.cast_sub (by omega : i ≤ n-1),Nat.cast_sub (by omega : 1 ≤ n)]
  push_cast
  ring

end Band

end
end Koala7054.Columns

end FullBandSeries7054

section FullBandFold7054

set_option maxHeartbeats 904000
set_option maxRecDepth 14000
set_option backward.isDefEq.respectTransparency false

namespace Koala7054.Columns
noncomputable section

open Finset Koala7000.TriNodeRank Koala7000.Plucker
open scoped BigOperators
variable {D w q k s b r a τ x M u : ℕ}


namespace Band
variable {g f i z A B t n h j l y v : ℕ} {θ : ℤ}


lemma level {R : Type} [AddCommMonoid R] (q w : ℕ) (f : ℕ × ℕ → R) :
    ∑ p ∈ layer q w, f p =
    ∑ i ∈ range (min q (w/2)+1), ∑ j ∈ range (min q (w-i)+1-i), f (i+j,i) := by
  rw [Finset.sum_sigma']
  refine sum_bij (fun p _ => ⟨p.2,p.1-p.2⟩) ?_ ?_ ?_ ?_
  · intro p hp
    rw [layer_mem] at hp
    simp only [mem_sigma,mem_range];omega
  · rintro ⟨i,j⟩ hi ⟨a,b⟩ ha he
    rw [layer_mem] at hi ha
    have h1 : j = b := congrArg Sigma.fst he
    have h2 : i-j = a-b := congrArg (fun t => t.2) he
    simp only [Prod.mk.injEq];simp only at hi ha;omega
  · rintro ⟨i,j⟩ hp
    simp only [mem_sigma,mem_range] at hp
    exact ⟨(i+j,i),by rw [layer_mem];simp only;omega,by simp⟩
  intro p hp
  rw [layer_mem] at hp
  simp [Nat.add_sub_of_le hp.1]

lemma zone_by {R : Type} [AddCommMonoid R] (q : ℕ) (f : ℕ × ℕ → R) :
    ∑ p ∈ zone q, f p = ∑ i ∈ range (q+1), ∑ j ∈ range (q+1-i), f (j,i) := by
  rw [Finset.sum_sigma']
  refine sum_bij (fun p _ => ⟨p.2,p.1⟩) ?_ ?_ ?_ ?_
  · intro p hp
    rw [zone_mem] at hp
    simp only [mem_sigma,mem_range];omega
  · rintro ⟨i,j⟩ hi ⟨a,b⟩ ha he
    have h1 : j = b := congrArg Sigma.fst he
    have h2 : i = a := congrArg (fun t => t.2) he
    rw [h1,h2]
  · rintro ⟨i,j⟩ hp
    simp only [mem_sigma,mem_range] at hp
    exact ⟨(j,i),by rw [zone_mem];simp only;omega,rfl⟩
  intros;rfl

lemma compressed (θ ξ : ℤ) (q w : ℕ) :
    3 * stack θ ξ q w =
    ∑ i ∈ range (min q (w/2)+1),
      (cube θ (ξ-2*i) - cube θ (ξ-i-1-min q (w-i))) := by
  rw [stack,level,Finset.mul_sum]
  apply sum_congr rfl
  intro i hi
  rw [mem_range] at hi
  have he (j : ℕ) : ξ - ↑(i+j) - i = ξ - 2*i - j := by push_cast;ring
  simp only [he]
  rw [slice]
  congr 2
  omega

lemma deposits (θ : ℤ) (q s g : ℕ) :
    3 * bank θ q s g =
    ∑ i ∈ range (q+1),
      (cube θ ((s:ℤ)-2*i+3*min i g) - cube θ ((s:ℤ)-q-1-i+3*min i g)) := by
  rw [bank,zone_by,Finset.mul_sum]
  apply sum_congr rfl
  intro i hi
  rw [mem_range] at hi
  dsimp
  rw [slice]
  congr 2
  omega

end Band

end
end Koala7054.Columns

end FullBandFold7054

section FullBandShelf7054

set_option maxHeartbeats 875000
set_option maxRecDepth 14000
set_option backward.isDefEq.respectTransparency false

namespace Koala7054.Columns
noncomputable section

open Finset Koala7000.TriNodeRank Koala7000.Plucker
open scoped BigOperators
variable {D w q k s b r a τ x M u : ℕ}


namespace Band
variable {g f i z A B t n h j l y v : ℕ} {θ : ℤ}


lemma portions {m : ℕ} (hm : m ≤ n) {F G H : ℕ → ℤ}
    (hg : ∀ i < m, F i = G i) (hh : ∀ i < n-m, F (m+i) = H i) :
    (∑ i ∈ range n, F i) = (∑ i ∈ range m, G i) + ∑ i ∈ range (n-m), H i := by
  calc
    _ = ∑ i ∈ range (m+(n-m)), F i := by rw [Nat.add_sub_of_le hm]
    _ = _ := by
      rw [sum_range_add]
      exact congrArg₂ (·+·) (sum_congr rfl (fun i hi => hg i (mem_range.mp hi)))
        (sum_congr rfl (fun i hi => hh i (mem_range.mp hi)))

def shelf (θ ξ : ℤ) (q w : ℕ) : ℤ :=
  let n := min q (w/2)+1
  let j := min n (w+1-q)
  rampDown θ ξ 2 n - (rampDown θ (ξ-q-1) 1 j + (12:ℤ)*(n-j:ℕ)*cube θ (ξ-w-1))

lemma shelf_sum (θ ξ : ℤ) (q w : ℕ) :
    36 * stack θ ξ q w = shelf θ ξ q w := by
  let n := min q (w/2)+1
  let j := min n (w+1-q)
  have hx :
      (∑ i ∈ range n, cube θ (ξ-i-1-min q (w-i))) =
        (∑ i ∈ range j, cube θ (ξ-q-1-(1:ℕ)*i)) +
          ∑ _i ∈ range (n-j), cube θ (ξ-w-1) := by
    refine portions (min_le_left _ _) ?_ ?_
    · intro i hi
      unfold j n at hi
      congr 1
      norm_num;omega
    intro i hi
    unfold j n at hi
    congr 1
    unfold n
    omega
  rw [show (36:ℤ) = 12*3 by decide,mul_assoc,compressed,sum_sub_distrib,hx,mul_sub,mul_add]
  have hr := down θ ξ (by decide : (2:ℕ) = 1 ∨ (2:ℕ) = 2) n
  norm_num only [Nat.cast_ofNat] at hr
  rw [hr,down θ _ (by decide : (1:ℕ) = 1 ∨ (1:ℕ) = 2),sum_const,card_range,nsmul_eq_mul,←mul_assoc]
  rfl

end Band

end
end Koala7054.Columns

end FullBandShelf7054

section FullBandVault7054

set_option maxHeartbeats 907000
set_option maxRecDepth 14000
set_option backward.isDefEq.respectTransparency false

namespace Koala7054.Columns
noncomputable section

open Finset Koala7000.TriNodeRank Koala7000.Plucker
open scoped BigOperators
variable {D w q k s b r a τ x M u : ℕ}


namespace Band
variable {g f i z A B t n h j l y v : ℕ} {θ : ℤ}


def vault (θ : ℤ) (q s g : ℕ) : ℤ :=
  let j := min (q+1) (g+1)
  let k := q+1-j
  rampUp θ s 1 j - rampUp θ ((s:ℤ)-q-1) 2 j +
    (rampDown θ ((s:ℤ)-2*j+3*g) 2 k - rampDown θ ((s:ℤ)-q-1-j+3*g) 1 k)

lemma vault_sum (θ : ℤ) (q s g : ℕ) :
    36 * bank θ q s g = vault θ q s g := by
  let j := min (q+1) (g+1)
  let k := q+1-j
  have hx :
      (∑ i ∈ range (q+1),
      (cube θ ((s:ℤ)-2*i+3*min i g) - cube θ ((s:ℤ)-q-1-i+3*min i g))) =
      (∑ i ∈ range j, (cube θ ((s:ℤ)+↑(1:ℕ)*i) - cube θ ((s:ℤ)-q-1+↑(2:ℕ)*i))) +
      ∑ i ∈ range k, (cube θ ((s:ℤ)-2*j+3*g-↑(2:ℕ)*i) -
        cube θ ((s:ℤ)-q-1-j+3*g-↑(1:ℕ)*i)) := by
    refine portions (min_le_left _ _) ?_ ?_
    · intro i hi
      rw [min_eq_left (by omega : i ≤ g)]
      norm_num
      congr 2 <;> ring
    intro i hi
    rw [min_eq_right (by omega : g ≤ min (q+1) (g+1)+i)]
    unfold j
    push_cast
    congr 2 <;> ring
  rw [show (36:ℤ) = 12*3 by decide,mul_assoc,deposits,hx,mul_add,
    sum_sub_distrib,sum_sub_distrib,mul_sub,mul_sub,up _ _ (by decide),up _ _ (by decide),
    down _ _ (by decide),down _ _ (by decide)]
  rfl

end Band

end
end Koala7054.Columns

end FullBandVault7054

section FullBandGain7054

set_option maxHeartbeats 790000
set_option maxRecDepth 14000
set_option backward.isDefEq.respectTransparency false

namespace Koala7054.Columns
noncomputable section

open Finset Koala7000.TriNodeRank Koala7000.Plucker
open scoped BigOperators
variable {D w q k s b r a τ x M u : ℕ}


namespace Band
variable {g f i z A B t n h j l y v : ℕ} {θ : ℤ}


def line (D w g A s l q : ℕ) : ℤ :=
  let θ := start D w A q s l
  shelf θ ((q:ℤ)+s) q w - vault θ q s g - shelf 0 ((D:ℤ)+w-q-l) q w

def amount (D w g A s l : ℕ) := tally (line D w g A s l) (D+1)

lemma line_eq (hs : s ≤ w) (hq : q ≤ D) :
    line D w g A s l q = 72 * ∑ k ∈ range (w+(D+w)), localGain D w g A s l q k := by
  rw [show (72:ℤ) = 36*2 by decide,mul_assoc,local_stack hs hq,mul_sub,mul_sub,
    shelf_sum,vault_sum,shelf_sum]
  rfl

def Earn (D w g A : ℕ) (a : ℤ) : Prop :=
  a ≤ 72 * (((A:ℤ)+1)*pluckerU D w w (w/2) (D+w) g - pluckerG D w w (w/2) (D+w) g)

lemma earn (hs : s ≤ w) (hh : D+s+l ≤ A+1+w) (hA : D ≤ A+1) :
    Earn D w g A (amount D w g A s l) := by
  rw [Earn,amount,tally_eq,pluckerU,pluckerG,Nat.cast_sum,Nat.cast_sum,Finset.mul_sum,
    ←Finset.sum_sub_distrib]
  have he : ∀ q ∈ range (D+1), line D w g A s l q =
      72 * ∑ k ∈ range (w+(D+w)), localGain D w g A s l q k :=
    fun _ hq => line_eq hs (Nat.le_of_lt_succ (mem_range.mp hq))
  rw [sum_congr rfl he,←Finset.mul_sum,sum_comm]
  exact mul_le_mul_of_nonneg_left (sum_le_sum fun k _ => at_grade hh hA) (by decide)

lemma ordinary (hw : w ≤ D) :
    Earn D w 0 A (36*((A:ℤ)+1)*(table D w).degree - 3*(table D w).loss) := by
  unfold Earn
  rw [units D w,table_degree hw]
  linarith only [table_loss hw]

end Band

end
end Koala7054.Columns

end FullBandGain7054

section FullBandBudget7054

set_option maxHeartbeats 850000
set_option maxRecDepth 14000
set_option backward.isDefEq.respectTransparency false

namespace Koala7054.Columns
noncomputable section

open Finset Koala7000.TriNodeRank Koala7000.Plucker
open scoped BigOperators
variable {D w q k s b r a τ x M u : ℕ}


namespace Band
variable {g f i z A B t n h j l y v : ℕ} {θ : ℤ}


def ticket (C : Table) (F : ℤ) (N S T v k h A B : ℕ) (a b : ℤ) : ℤ :=
  3*((A:ℤ)+1)*(B+1)*net C F N S T v k + (B+1:ℤ)*h*a + (A+1:ℤ)*h*b

lemma budget {S T : ℕ} {ρ σ : ℤ}
    (hw : w ≤ D) (hs : 2*w ≤ S) (ha : Earn D w g A ρ) (hb : Earn D w f B σ)
    (hp : 0 < ticket (table D w) (nodeFee D w S) 262144 S T v k h A B ρ σ) :
    Contact.Budget h S T k D w w (w/2) g f A B v := by
  unfold Contact.Budget
  rw [ProximityPrize.Benchmark.IRSProfile.card_index]
  unfold ticket net at hp
  rw [table_count,table_degree hw,table_income,table_rank hw hs] at hp
  have ha' := mul_le_mul_of_nonneg_left ha (by positivity : 0 ≤ (B+1:ℤ)*h)
  have hb' := mul_le_mul_of_nonneg_left hb (by positivity : 0 ≤ (A+1:ℤ)*h)
  push_cast at hp ⊢
  linarith only [hp,ha',hb']

end Band

end
end Koala7054.Columns

end FullBandBudget7054
