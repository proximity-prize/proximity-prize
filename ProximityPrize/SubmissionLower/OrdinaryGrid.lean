import ProximityPrize.SubmissionLower.BevelMarch

set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option maxRecDepth 20000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Swell
open Finset Contact Biv Koala73.Geometry.Halyard71
open scoped Classical
variable {a b c d e h i j k l m n p q r s t u v w x y z : ℕ}

/-- Clear the denominator in the ordinary volume before summing its row progression. -/
def plainEval (a w q t : ℕ) : ℤ :=
  if q ≤ t then
    let z := t-q
    ↑(3*((w+1-z)*num z*(2*a+1+z%2+num z-w)))
  else 0

theorem plainEval_eq (ha : w≤a) (q t : ℕ) :
    plainEval a w q t = 6*((Banner.row a w q t).card:ℤ) := by
  rw [slices,plainEval]
  split
  · rw [tail_sum]
    have he (t : ℕ) :
        2*(∑ i ∈ range (num t),∑ j ∈ range (w+1-t),(a+1-(j+second t i+third t i))) =
          (w+1-t)*(num t)*(2*a+1+t%2+num t-w) := by
      rw [mul_sum,sum_congr rfl (fun i hi => cross ha (mem_range.mp hi)),←mul_sum,ascending,
        mul_assoc,show 2*a+1+t%2-w+num t=2*a+1+t%2+num t-w by omega]
    dsimp only
    rw [←he]
    push_cast
    ring
  simp

def ordinarySlice (w q i j : ℕ) := decide (j ≤ q ∨ q + w < i ∨ (q ≤ i ∧ j ≤ q+w+1))

theorem ordinary_eval_series (ha : w≤a) (hc : ordinarySlice w q i j=true) :
    Series (plainEval a w q) 6 i j := by
  intro r hr
  have reach (k : ℕ) (hk : k < many (j-i) 6 r) : i+r+6*k<j := by
    have := (within (by decide : 0<6) hr).mp hk
    omega
  rw [ordinarySlice,decide_eq_true_eq] at hc
  rcases hc with h|h|⟨hi,hj⟩
  · refine Cubic.zero fun k hk => ?_
    have := reach k hk
    simp [plainEval,show ¬ q ≤ i+r+6*k by omega]
  · refine Cubic.zero fun k hk => ?_
    simp [plainEval,show q ≤ i+r+6*k by omega,show w+1-(i+r+6*k-q)=0 by omega]
  let z := i+r-q
  let A : ℤ := ↑(w+1-z)
  let B : ℤ := ↑(num z)
  let C : ℤ := ↑(2*a+1+z%2+num z-w)
  refine ⟨3*A*B*C,3*(A*(B+C)-6*B*C),3*(A-6*(B+C)),-18,?_⟩
  intro k hk
  have ht := reach k hk
  have hz : i+r+6*k-q=z+6*k := by unfold z;omega
  have hm : num (z+6*k)=num z+k := by unfold num;omega
  have hw : (↑(w+1-(z+6*k)):ℤ)=A-6*k := by unfold A z;omega
  have ht' : (↑(2*a+1+(z+6*k)%2+num (z+6*k)-w):ℤ)=C+k := by
    rw [hm]
    unfold C
    omega
  simp only [plainEval,ite_eq_left (by omega : q ≤ i+r+6*k),hz,Nat.cast_mul,hw,ht']
  rw [hm,Nat.cast_add]
  unfold B
  ring

theorem shift_order (hb : b ≤ a) (hu : u ≤ w) (hq : q ≤ u)
    (h : ∃ c d : ℕ, 2*c+3*d=q ∧ c+d ≤ b) (t : ℕ) :
    (Banner.row (a-b) (w-u) q t).card ≤ (Banner.row a w 0 t).card := by
  obtain ⟨c,d,he,hd⟩ := h
  let y : Shape := Finsupp.single 2 c + Finsupp.single 3 d
  refine card_le_card_of_injOn (fun x => x+y) ?_ (fun x _ x' _ he => add_right_cancel he)
  intro x hx
  change x ∈ Banner.row (a-b) (w-u) q t at hx
  rw [Banner.row,mem_filter,entry,ord_eq,deg_eq,Banner.tail_eq] at hx
  change x+y ∈ Banner.row a w 0 t
  rw [Banner.row,mem_filter,entry,ord_eq,deg_eq,Banner.tail_eq]
  simp only [y,Finsupp.add_apply,Finsupp.single_apply]
  norm_num at *
  omega

def ordinaryPlan (a w b u q : ℕ) : RowPlan where
  eval := fun t => plainEval a w 0 t - plainEval (a-b) (w-u) q t
  stride := 6
  valid := fun i j => ordinarySlice w 0 i j && ordinarySlice (w-u) q i j
  breaks := [q,w-u+q+1]

theorem ordinaryPlan_sound (ha : w ≤ a) (ht : w-u ≤ a-b) (hb : b ≤ a) (hu : u ≤ w)
    (hq : q ≤ u) (h : ∃ c d : ℕ,2*c+3*d=q ∧ c+d ≤ b) :
    (ordinaryPlan a w b u q).Sound (Banner.increment a w b u q) := by
  refine ⟨by exact Nat.succ_pos 5,?_,?_⟩
  · intro t
    simp only [ordinaryPlan,plainEval_eq ha,plainEval_eq ht,Banner.increment,
      Nat.cast_sub (shift_order hb hu hq h t),mul_sub]
  intro i j hh
  simp only [ordinaryPlan,Bool.and_eq_true] at hh ⊢
  exact (ordinary_eval_series ha hh.1).sub (ordinary_eval_series ht hh.2)

end Aster71.Swell
end
