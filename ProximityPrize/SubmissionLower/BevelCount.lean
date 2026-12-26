import ProximityPrize.SubmissionLower.BevelUpper

set_option linter.unusedSectionVars false
section
set_option maxHeartbeats 1200000
set_option maxRecDepth 16000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Bevel
open Aster71.Contact Koala73.Geometry.Halyard71 MvPolynomial Finset Module Koala73.Geometry Koala73.Loom Koala73.Pivot7101
open Layers Raw Census
open scoped Classical Pointwise
local notation "Coord" => Fin 4

variable {k : Type} [Field k] {a b c d e f h i j l m n p q r s t u v w z q₀ r₀ L : ℕ}
  {F G H Q R : Form k} {x y : Shape} {α β : k}
local notation "cc" => MvPolynomial.C (σ:=Coord) (R:=Polynomial k)
local notation "xx" => MvPolynomial.X (R:=Polynomial k) (σ:=Coord)





def ceil4 (x : ℕ) := (x+3)/4
def delta34 (x : ℕ) := (x+2)/3-(x+3)/4
def level (e s : ℕ) := s+min (3*s) (2*s+e)
def rowGain (e h q : ℕ) :=
  ∑ r ∈ range q,(ceil4 (h-r)+delta34 (h-r-4*e))

theorem less_level (e s h : ℕ) :
    level e s < h ↔ s < ceil4 h + delta34 (h-4*e) := by
  unfold level ceil4 delta34
  omega

theorem below_count (hn : h ≤ n) (e : ℕ) :
    (∑ s ∈ range n, if level e s < h then 1 else 0) =
      ceil4 h + delta34 (h-4*e) := by
  have he : (range n).filter (fun s => level e s < h) =
      range (ceil4 h + delta34 (h-4*e)) := by
    ext s
    rw [mem_filter,mem_range,mem_range,←less_level]
    unfold level
    omega
  rw [←sum_filter,he,sum_const,card_range,smul_eq_mul,mul_one]

def spent (e q h s : ℕ) := if q ≤ s then h-(q+level e (s-q)) else 0

theorem shifted (hn : h ≤ n) (hq : q ≤ n) (e : ℕ) :
    (∑ s ∈ range n,spent e q h s) = ∑ s ∈ range n,(h-q-level e s) := by
  conv_lhs => rw [show n=q+(n-q) by omega,sum_range_add]
  have hz : (∑ s ∈ range q,spent e q h s)=0 := by
    refine sum_eq_zero fun s hs => ?_
    rw [spent,if_neg (not_le.mpr (mem_range.mp hs))]
  rw [hz,zero_add]
  trans ∑ s ∈ range (n-q),(h-q-level e s)
  · refine sum_congr rfl fun s _ => ?_
    rw [spent,if_pos (by omega),show q+s-q=s by omega,Nat.sub_sub]
  refine sum_subset (range_mono (Nat.sub_le n q)) fun s hs ht => ?_
  rw [mem_range] at ht
  unfold level
  omega

theorem row_split (hn : h ≤ n) (hq : q ≤ n) (e : ℕ) :
    (∑ s ∈ range n,(h-level e s)) =
      (∑ s ∈ range n,spent e q h s) + rowGain e h q := by
  have hh (s : ℕ) : h-level e s = h-q-level e s +
      ∑ r ∈ range q,if level e s < h-r then 1 else 0 := by
    have he : (range q).filter (fun r => level e s < h-r) = range (min q (h-level e s)) := by
      ext r
      rw [mem_filter,mem_range,mem_range]
      omega
    rw [←sum_filter,he,sum_const,card_range,smul_eq_mul,mul_one]
    omega
  rw [shifted hn hq]
  refine (sum_congr rfl (fun s _ => hh s)).trans ?_
  rw [sum_add_distrib,sum_comm (s:=range n) (t:=range q)]
  congr 1
  refine sum_congr rfl fun r _ => below_count (by omega) e

end Aster71.Bevel
end
end
