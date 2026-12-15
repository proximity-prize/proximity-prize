import ProximityPrize.SubmissionLower.Pack_K1_14_3_2_7Proof
import Mathlib.Data.Nat.Prime.Factorial
set_option Elab.async false

-- merged module Beyond70Binomial
section Merged_Beyond70Binomial
set_option Elab.async false

namespace Beyond70Binomial
open CJ0

local instance : Fact (Nat.Prime CJ0.p) := ⟨KoalaBear.is_prime⟩
abbrev F := ZMod CJ0.p






def totalFact (r : Jet) : ℕ := r.a.factorial * r.b.factorial * r.c.factorial







































































































end Beyond70Binomial

end Merged_Beyond70Binomial

-- merged module Beyond70Slice
section Merged_Beyond70Slice

section RankPartition

open scoped BigOperators

namespace Beyond70RankPartition
open Module


































end Beyond70RankPartition
end RankPartition

section

set_option Elab.async false
set_option maxHeartbeats 2000000

namespace Beyond70Slice
open CJ0
open scoped BigOperators

local instance : Fact (Nat.Prime CJ0.p) := ⟨KoalaBear.is_prime⟩

def colLower (g : ℤ) (b : ℕ) : ℕ := ((-g - b + 1) / 2).toNat
def colUpper (s : Source) (q : ℕ) (g : ℤ) : ℕ := min s.C ((s.m : ℤ) - q - g - 1).toNat
def rowLower (s : Source) (q b : ℕ) (g : ℤ) : ℕ :=
  max (colLower g b) ((3*q-(2*b : ℤ)+g+1)-s.m).toNat
def rowUpper (q b : ℕ) (g : ℤ) : ℕ :=
  min (q-b+1) (3*q-(2*b : ℤ)+g+1).toNat

private theorem row_data {s : Source} {q : ℕ} {g : ℤ} (r : ↥(blockRows s.m q g)) :
    r.val.q = q ∧ 0 ≤ g + (r.val.v : ℤ) + 3*(r.val.a : ℤ) ∧
      g + (r.val.v : ℤ) + 3*(r.val.a : ℤ) < s.m := by
  rcases r with ⟨⟨c,b,a⟩,hr⟩
  change (⟨c,b,a⟩ : Jet) ∈ blockRows s.m q g at hr
  rw [blockRows, Finset.mem_filter] at hr
  refine ⟨?_, hr.2.1, hr.2.2⟩
  have hh := hr.1
  rw [Finset.mem_sigma, Finset.mem_sigma, Finset.mem_range, Finset.mem_range,
    Finset.mem_singleton] at hh
  change c < q+1 ∧ b < q-c+1 ∧ a = q-(b+c) at hh

  change a + b + c = q
  omega




private theorem col_bounds {s : Source} (hs : ShapeOK s) {q : ℕ} {g : ℤ}
    (r : ↥(blockRows s.m q g)) (j : ↥(blockCols s q g))
    (h : blockEntry r.val j.val ≠ 0) :
    colLower g r.val.b ≤ j.val.c ∧ j.val.c ≤ colUpper s q g ∧ j.val.c ≤ r.val.c := by
  have hguard : j.val.b ≤ r.val.b ∧ j.val.c ≤ r.val.c ∧
      r.val.a + (r.val.b-j.val.b) + (r.val.c-j.val.c) = j.val.a := by
    by_contra hg
    exact h (by simp [blockEntry, hg])
  have hr := row_data r
  have hj := (Finset.mem_filter.mp j.property)
  have hc := (hs.support j.val hj.1).2.2
  have hv := hj.2.2
  simp only [Jet.v, Jet.q, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat] at hv hr
  unfold colLower colUpper
  refine ⟨?_, le_min hc ?_, hguard.2.1⟩
  all_goals omega

private theorem row_bounds {s : Source} {q : ℕ} {g : ℤ}
    (r : ↥(blockRows s.m q g)) (hl : colLower g r.val.b ≤ r.val.c) :
    rowLower s q r.val.b g ≤ r.val.c ∧ r.val.c < rowUpper q r.val.b g := by
  have hr := row_data r
  simp only [Jet.q, Jet.v, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat] at hr
  unfold rowLower rowUpper
  refine ⟨max_le hl ?_, lt_min ?_ ?_⟩
  all_goals omega












































































def sliceCap (s : Source) (q u b : ℕ) : ℕ :=
  let cmin := (s.J+1-(u+b))/2
  let cmax := min s.C (s.m+s.J-(q+u+1))
  let rmin := max cmin (3*q+u+1-(2*b+s.J+s.m))
  let rmax := min (q-b+1) (3*q+u+1-(2*b+s.J))
  min (rmax-rmin) (cmax+1-cmin)


























end Beyond70Slice
end

end Merged_Beyond70Slice
