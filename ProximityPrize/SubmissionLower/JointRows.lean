import ProximityPrize.SubmissionLower.JointRamp
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 1200000
set_option maxRecDepth 16000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Contact.JointSeed
open Finset Koala73.Geometry.Halyard71 Koala73.Geometry Koala73.Pivot7101
open scoped Classical

def clipped (base : ℕ → ℕ → ℕ → ℕ) (extra : ℕ → ℕ → ℕ → ℕ) (b c d : ℕ) :=
  if c+d ≤ 36 then
    base b c d + (if b+c+d ≤ 57 then extra b c d else 0)
  else 0

theorem count_rows (F : Shape → ℕ) (base : ℕ → ℕ → ℕ → ℕ)
    (extra : ℕ → ℕ → ℕ → ℕ)
    (hs : ∀ b c d, base b c d = ∑ i ∈ range (182-(b+c+d)),F (vec i b c d))
    (he : ∀ b c d,b+c+d ≤ 57 → extra b c d = ∑ j ∈ range 14,F (vec (182-(b+c+d)+j) b c d)) :
    rows 84 23 (clipped base extra) = ∑ x ∈ tiles,F x := by
  rw [tiles,sum_filter]
  refine rows_eq fun b c d hw _ => ?_
  have h0 : ∀ a, (vec a b c d).degree = a+b+c+d := by intro a; rw [deg_eq];rfl
  have h1 : ∀ a, (vec a b c d) 1+(vec a b c d) 2+(vec a b c d) 3 = b+c+d := fun _ => rfl
  have h2 : ∀ a, (vec a b c d) 2+(vec a b c d) 3 = c+d := fun _ => rfl
  simp only [h0,h1,h2,clipped]
  by_cases hc : c+d ≤ 36
  · simp only [hc,true_and,ite_true]
    rw [show 195+1-(b+c+d) = 182-(b+c+d)+14 by omega,sum_range_add,hs]
    refine congrArg₂ Nat.add ?_ ?_
    · refine sum_congr rfl fun i hi => ?_
      rw [mem_range] at hi
      rw [ite_eq_left (show headroom (i+b+c+d) (b+c+d) from Or.inl (by omega))]
    by_cases hv : b+c+d ≤ 57
    · rw [ite_eq_left hv,he b c d hv]
      refine sum_congr rfl fun j _ => ?_
      rw [ite_eq_left (show headroom _ (b+c+d) from Or.inr hv)]
    rw [ite_eq_right hv]
    symm
    refine sum_eq_zero fun j _ => ?_
    rw [ite_eq_right (by unfold headroom;omega)]
  simp only [hc,false_and,ite_false,sum_const_zero]

def extraFee (m b c d : ℕ) :=
  ramp (m-125-Tickets.Joint.saved 84 23 36 (57-(b+c+d)) b c d) 1 14
def extraCol (p q _ _ _ : ℕ) := ramp (q-182*p) p 14

theorem fee_rows (m : ℕ) : rows 84 23 (clipped (baseFee m) (extraFee m)) = bill m := by
  refine count_rows _ _ _ ?_ ?_
  · intro b c d
    rw [base_eq]
    refine sum_congr rfl fun i hi => ?_
    rw [mem_range] at hi
    rw [charge,deg_eq]
    change _ = Tickets.Joint.fee 84 23 36 (m-offset (i+b+c+d)) (i-offset (i+b+c+d)) b c d
    rw [offset,ite_eq_left (by omega),Nat.sub_zero,Nat.sub_zero]
  intro b c d h
  rw [extraFee,ramp_eq (by decide)]
  refine sum_congr rfl fun j _ => ?_
  rw [charge,deg_eq]
  let i := 182-(b+c+d)+j
  change _ = Tickets.Joint.fee 84 23 36 (m-offset (i+b+c+d)) (i-offset (i+b+c+d)) b c d
  have he : offset (i+b+c+d) = 125+j := by unfold offset i;split <;> omega
  rw [he,show i-(125+j)=57-(b+c+d) by unfold i;omega,Tickets.Joint.fee]
  omega

theorem col_rows {p : ℕ} (hp : 0 < p) (q : ℕ) :
    rows 84 23 (clipped (rowCols 181 p q) (extraCol p q)) = heightSum p q := by
  refine count_rows _ _ _ ?_ ?_
  · intro b c d
    rw [rowCols,ramp_eq hp]
    refine sum_congr rfl fun i _ => ?_
    rw [deg_eq,←Nat.sub_add_eq]
    change q-((b+c+d)*p+i*p)=q-p*(i+b+c+d)
    rw [show (b+c+d)*p+i*p=p*(i+b+c+d) by ring]
  intro b c d h
  rw [extraCol,ramp_eq hp]
  refine sum_congr rfl fun j _ => ?_
  rw [deg_eq,←Nat.sub_add_eq]
  change q-(182*p+j*p) = q-p*(182-(b+c+d)+j+b+c+d)
  rw [show 182-(b+c+d)+j+b+c+d=182+j by omega]
  rw [show 182*p+j*p=p*(182+j) by ring]

end Aster71.Contact.JointSeed
end
