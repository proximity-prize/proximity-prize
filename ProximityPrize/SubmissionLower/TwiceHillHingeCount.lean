import ProximityPrize.SubmissionLower.TwiceHillFanBound
set_option linter.all false

namespace Twice
set_option autoImplicit false
set_option maxHeartbeats 2750000
set_option maxRecDepth 14000
set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSectionVars false

/- Two envelopes cross at or before a fixed vertical cut. The smaller
   slope saves the mass of each slice beyond the cut. -/
noncomputable section
namespace Iris71.Geo.Radial.Hill.Mosaic.Hinge
open _root_.Twice.Atlas71 Atlas71.Multi Gauss MvPolynomial Module Finset
open Koala73.Geometry
open scoped Classical Pointwise
open Tilt Beam Flow Ruling
open Iris71.Certificate
open ProximityPrize.Benchmark Koala73.Protocol Koala73.Slices Koala73.Slices.Orbit
open _root_.Atlas71.Physical _root_.Twice.Atlas71.Physical
variable {P : Ideal R} {d A B i j n k t T : ℕ} {F Q J D N : R}
variable {q : Tray} {w v : Meter} {c e x y : ℚ}

private def gate : Tilt := ⟨1,0,0,0,1⟩
theorem above_card (q : Tray) (i j : ℕ) :
    (∑ a : Slice q i, if j ≤ a.val 2 then (1:ℚ) else 0) = (finrank Ω (bin q i j):ℚ) := by
  have he : gate.sublevel q i j = fringe q i j := by
    apply Submodule.ext
    intro Q
    rw [mem_sublevel,fringe,Submodule.mem_inf,mem_restrictSupport_iff]
    simp only [pay,gate,key,zero_mul,one_mul,add_zero,zero_add,Nat.cast_lt]
    exact ⟨fun h => ⟨h.1,fun _ he => h.2 _ he⟩,fun h => ⟨h.1,fun _ he => h.2 he⟩⟩
  have hh := hits_eq gate q i j
  rw [he] at hh
  simp only [hits,pay,key,gate,zero_mul,one_mul,add_zero,zero_add,Nat.cast_le] at hh
  rw [hh]
  have hr := Submodule.finrank_sup_add_finrank_inf_eq (fringe q i j)
    (times (MvPolynomial.X 2 ^ j) (bin q i j))
  have hx : (MvPolynomial.X 2 : R)^j ≠ 0 := pow_ne_zero _ (X_ne_zero _)
  rw [split_jet,cut_disjoint,finrank_bot,add_zero,rank_times hx] at hr
  rw [hr,Nat.cast_add]
  ring

structure Crosses (T : ℕ) (w v : Meter) : Prop where
  step : ∀ j e, v (j+1) e-v j e ≤ w (j+1) e-w j e
  high : ∀ j e, T ≤ j → v j e ≤ w j e

def envelope (w v : Meter) : Meter := fun j z => min (w j z) (v j z)

theorem envelope_step (h : Crosses T w v) (j z : ℕ) :
    envelope w v (j+1) z-envelope w v j z ≤ w (j+1) z-w j z := by
  unfold envelope
  rcases le_total (w j z) (v j z) with a|a
  · rw [min_eq_left a]
    exact sub_le_sub (min_le_left _ _) le_rfl
  rw [min_eq_right a]
  exact (sub_le_sub (min_le_right _ _) le_rfl).trans (h.step j z)

theorem envelope_cost (a : Costs q w c x x) (b : Costs q v e y y)
    (h : Crosses T w v) : Costs q (envelope w v) c x x := by
  refine ⟨fun j z => le_min (a.nn j z) (b.nn j z),fun j => ?_,fun i j => ?_,
    fun j z => min_le_min (a.mono j z) (b.mono j z)⟩
  · exact (sum_le_sum fun z _ => min_le_left (w j z) (v j z)).trans (a.start j)
  exact (sum_le_sum fun z _ => envelope_step h j (z+q.b*i)).trans (a.inc i j)

theorem envelope_inc (a : Costs q w c x x) (b : Costs q v e y y)
    (h : Crosses T w v) (i t : ℕ) :
    (∑ n ∈ range t, (paid (envelope w v) q (i+1) (i+1) n-paid (envelope w v) q (i+1) i n)) +
      (x-y)*finrank Ω (bin q (i+1) (T-i)) ≤ (x+1)*finrank Ω (bin q (i+1) 0) := by
  have hc := envelope_cost a b h
  let W := envelope w v
  let f := fun j z => W (j+i+1) (z+q.b*(i+1))-W (j+i) (z+q.b*(i+1))
  have hs := sum_on_shelf q (i+1) (fun j z => f j z+1)
    (fun j _ => x+1-(x-y)*(if T-i ≤ j then 1 else 0)) (fun j => by
      by_cases hj : T-i ≤ j
      · simp only [if_pos hj,mul_one,show x+1-(x-y)=y+1 by ring]
        rw [sum_add_distrib,sum_const,sum_const,card_range,nsmul_eq_mul,nsmul_eq_mul,mul_add]
        refine add_le_add (le_trans (sum_le_sum fun z _ => ?_) (b.inc _ (j+i))) le_rfl
        have h₀ : T ≤ j+i := by omega
        unfold f W envelope
        rw [min_eq_right (h.high _ _ h₀),min_eq_right (h.high _ _ (Nat.le_succ_of_le h₀))]
      simp only [if_neg hj,mul_zero,sub_zero]
      rw [sum_add_distrib,sum_const,sum_const,card_range,nsmul_eq_mul,nsmul_eq_mul,mul_add]
      exact add_le_add (hc.inc _ (j+i)) le_rfl)
  rw [sum_sub_distrib,←Finset.mul_sum,above_card,sum_const,card_univ,nsmul_eq_mul,slice_card,
    mul_comm _ (x+1)] at hs
  rw [←le_sub_iff_add_le]
  refine le_trans ?_ hs
  simp only [paid,←sum_sub_distrib]
  rw [sum_comm]
  refine sum_le_sum fun u _ => ?_
  rw [sum_sub_distrib,integer_steps,integer_steps]
  simp only [f,fee,←Nat.add_assoc]
  have he := Tilt.rise (W (u.val 2+i+1) (u.val 4+q.b*(i+1))) (f (u.val 2) (u.val 4)) t
    (sub_nonneg.mpr (hc.mono _ _))
  simp only [f,sub_sub_cancel] at he
  exact he

theorem envelope_total (l : PlaneLaw P F d) (a : Costs (tray F A B) w c x x)
    (b : Costs (tray F A B) v e y y) (h : Crosses T w v) {V : ℕ → System}
    (hu : ∀ n, V n ≤ bin (tray F A B) 0 0)
    (ho : ∀ n, ∀ i < k, excludes (envelope w v) F (V n) (tray F A B) i n)
    (hk : mass (tray F A B) k 0 = 0) (t : ℕ) :
    (∑ n ∈ range t, (finrank Ω (V n):ℚ)) +
      (x-y)*series k (fun j => (finrank Ω (bin (tray F A B) j (T+1-j)):ℚ)) ≤
      c*finrank Ω (bin (tray F A B) 0 0)+x*(∑ a : Slice (tray F A B) 0, (a.val 2:ℚ)) +
      (x+1)*series k (fun j => (finrank Ω (bin (tray F A B) j 0):ℚ)) := by
  have hf := sum_le_sum (s:=range t) fun n _ => layer_step l (hu n) (ho n) hk
  rw [sum_add_distrib] at hf
  refine (add_le_add hf le_rfl).trans ?_
  rw [add_assoc]
  refine add_le_add (start_sum (envelope_cost a b h) t) ?_
  rw [sum_comm,series,series,Finset.mul_sum,Finset.mul_sum,←sum_add_distrib]
  apply sum_le_sum
  intro i _
  rw [Nat.add_sub_add_right]
  exact envelope_inc a b h i t

def rebate (q : Tray) (T r k : ℕ) :=
  sumN k fun i => r*ink q (r*i+r) (T-r*i)

theorem rebate_le (g : Grid (mass q)) (T r k : ℕ) :
    (rebate q T r k:ℚ) ≤ series (r*k) (fun j => mass q j (T+1-j)) := by
  rw [rebate,sumN_eq,Nat.cast_sum,←total_segments]
  refine sum_le_sum fun i _ => ?_
  rw [Nat.cast_mul]
  have he : (r:ℚ)*ink q (r*i+r) (T-r*i) =
      ∑ _z ∈ range r, mass q (r*i+r) (T-r*i) := by
    rw [sum_const,card_range,nsmul_eq_mul]
    rfl
  rw [he]
  refine sum_le_sum fun z hz => ?_
  apply g.anti
  · exact Nat.add_le_add_left (mem_range.mp hz) _
  omega
end Iris71.Geo.Radial.Hill.Mosaic.Hinge
end
end Twice
