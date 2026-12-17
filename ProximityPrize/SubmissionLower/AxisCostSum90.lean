import ProximityPrize.SubmissionLower.AxisMenu90

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 1300000
set_option maxRecDepth 15000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Research6966.AxisWitness89.Ray90
open Finset Polynomial Module
open K1_14 (Shape Equation L Jet FX Seeds)
open K1_14_1 (PoleData CRTLift)
open K1_14_3 (SeedField SeedClosure Surface Parent ProjectedProduct OnSeedFibre OrderAt fibreRow)
open PadeNativeQuotient (Native axis axis_le axis_mul)
open KoalaRect (axisDegree axisDegree_le_iff axisDegree_mul axisDegree_pow)
open scoped Classical
variable {parents:Finset Surface} {H F : Equation} {P Q : Jet} {G:Pade.Row SeedField} {i k t:ℕ}
open K1_14_2_2_2_1 (jetDegree jetDegree_le jetDegree_mul jetDegree_C)
open KoalaRect (rectPower rectEvaluated)

namespace Slice
variable (s:Slice)
open HelperWindowGrouping (sumCount sumCount_eq)

theorem mass_ok (t:ℕ) : s.full t=s.mass t := by
  have cap (i:ℕ) (h:i∈range (s.j t+1)) : i≤s.b t+1 := by
    have := min_le_right (900-t) (s.b t)
    change s.j t≤_ at this
    simp only [mem_range] at h;omega
  unfold full mass
  simp only
  rw [Finset.sum_tsub_distrib _ cap, Finset.sum_const,Finset.card_range,smul_eq_mul,Finset.sum_range_id]
  unfold triangle
  simp only [Nat.add_sub_cancel]

private theorem stops_ok (f v n e:ℕ) (hn:0<n) (i:ℕ) :
    i≤stops f v n e ↔ n*i≤f ∧ e*i≤v := by
  by_cases z:e=0
  · subst e
    simp only [stops,show Nat.ble 0 0=true by rfl,Bool.cond_true,Nat.le_div_iff_mul_le hn,zero_mul,zero_le,and_true]
    rw [mul_comm]
  have no:Nat.ble e 0=false:=by exact Bool.eq_false_iff.mpr (fun h=>z (Nat.eq_zero_of_le_zero (Nat.ble_eq.mp h)))
  simp only [stops,no,Bool.cond_false,le_min_iff,Nat.le_div_iff_mul_le hn,Nat.le_div_iff_mul_le (show 0<e by omega)]
  rw [mul_comm i n,mul_comm i e]

private theorem integral (f v n e:ℕ) (hn:0<n) (l:ℕ) (le:l≤stops f v n e) :
    6*(∑ i∈range l,(f-n*(i+1))*(v-e*(i+1)))+3*(f*e+v*n)*l*(l+1)
      = 6*l*f*v+n*e*l*(l+1)*(2*l+1) := by
  induction l with
  | zero=>simp
  | succ l ih=>
    have h:=(stops_ok f v n e hn (l+1)).mp le
    have prev:=ih (by omega)
    rw [sum_range_succ]
    zify [h.1,h.2] at prev ⊢
    linear_combination prev

private theorem planar_ok (f v n e:ℕ) (hn:0<n) (l:ℕ) :
    (∑ i∈range l,(f-n*(i+1))*(v-e*(i+1))) ≤ planar f v n e := by
  let t:=stops f v n e
  have bound : (∑ i∈range l,(f-n*(i+1))*(v-e*(i+1))) ≤
      ∑ i∈range t,(f-n*(i+1))*(v-e*(i+1)) := by
    rcases le_total l t with h|h
    · exact sum_le_sum_of_subset_of_nonneg (range_mono h) (by intros;omega)
    apply le_of_eq
    symm
    apply sum_subset (range_mono h)
    intro i _ hi
    have no:¬i+1≤t:=by simp only [mem_range] at hi;omega
    have loss:=mt (stops_ok f v n e hn (i+1)).mpr no
    by_cases q:n*(i+1)≤f
    · rw [Nat.sub_eq_zero_of_le (show v≤e*(i+1) by omega),mul_zero]
    · rw [Nat.sub_eq_zero_of_le (show f≤n*(i+1) by omega),zero_mul]
  have eq:=integral f v n e hn t le_rfl
  change _ ≤ (6*t*f*v+n*e*t*(t+1)*(2*t+1)-3*(f*e+v*n)*t*(t+1))/6
  omega

private theorem sweep (t l:ℕ) (act:s.active t=true) :
    (∑ i∈range l,s.row t (i+1)) =
    s.left t * (∑ i∈range (l-t), (s.ordinate t-s.n*s.z-s.n*(i+1))*(s.right t-s.e*s.z-s.e*(i+1)))+
      if 0<t ∧ t≤l then s.full t else 0 := by
  induction l with
  | zero=>simp;omega
  | succ l ih=>
    rw [sum_range_succ,ih,row,act,Bool.cond_true]
    by_cases h:t≤l
    · rw [if_pos (show t<l+1 by omega),show l+1-t=l-t+1 by omega,sum_range_succ]
      simp only [projected,show l+1-t=l-t+1 by omega,
        show (0<t∧t≤l+1)=(0<t∧t≤l) by simp only [h,show t≤l+1 by omega]]
      ring
    · rw [if_neg (show ¬t<l+1 by omega),if_neg (show ¬(0<t∧t≤l) by omega)]
      rw [show l-t=0 by omega,show l+1-t=0 by omega]
      by_cases last:t=l+1
      · simp [last]
      · simp [last,show ¬t≤l+1 by omega]

theorem dense_ok (hn:0<s.n) (l t:ℕ) :
    (∑ i∈range l,s.row t (i+1))≤s.dense t := by
  cases h:s.active t with
  | false=>simp only [row,dense,h,Bool.cond_false,sum_const_zero,le_refl]
  | true=>
    rw [sweep s t l h,dense,h,Bool.cond_true]
    refine Nat.add_le_add (Nat.mul_le_mul_left _ (planar_ok _ _ _ _ hn _)) ?_
    cases t with
    | zero=>simp
    | succ t=>
      rw [show Nat.ble (t+1) 0=false by exact Bool.eq_false_iff.mpr (fun k=>by have:=Nat.ble_eq.mp k;omega)]
      rw [Bool.cond_false,mass_ok]
      split<;>omega

theorem cook_ok (hn:0<s.n) (lite:Bool) :
    (∑ i∈range 1061,s.cost lite (i+1)) ≤ s.cook lite := by
  cases lite with
  | true=>
    simp only [cost,cook,Bool.cond_true,sumCount_eq,vertex,edge,sparse,mass_ok]
    exact le_rfl
  | false=>

    simp only [cost,cook,Bool.cond_false,sumCount_eq]
    refine le_trans (b:=∑ i∈range (s.z+1061), if i+1≤s.z then s.edge 0 else s.fee (i+1-s.z)) ?_ ?_
    · exact sum_le_sum_of_subset (range_mono (Nat.le_add_left ..))
    rw [sum_range_add]
    refine Nat.add_le_add ?_ ?_
    · rw [show s.z*s.mass 0=∑ _∈range s.z,s.mass 0 by simp]
      apply sum_le_sum
      intro i h
      rw [if_pos (show i+1≤s.z by have:=mem_range.mp h;omega)]
      simp [edge,mass_ok,active]
    · have eq (i:ℕ) : (if s.z+i+1≤s.z then s.edge 0 else s.fee (s.z+i+1-s.z)) = s.fee (i+1) := by
        rw [if_neg (by omega),show s.z+i+1-s.z=i+1 by omega]
      simp_rw [eq,fee]
      rw [sum_comm]
      exact sum_le_sum (fun t _=>s.dense_ok hn 1061 t)

end Slice

end Research6966.AxisWitness89.Ray90
end
