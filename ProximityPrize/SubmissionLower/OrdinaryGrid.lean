import ProximityPrize.SubmissionLower.BevelRate
import ProximityPrize.SubmissionLower.MixedTotal
set_option Elab.async false
set_option linter.all false

set_option autoImplicit false

section OrdinaryGrid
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
end OrdinaryGrid

section ScaledMarch
set_option autoImplicit false
set_option maxHeartbeats 1600000
set_option maxRecDepth 24000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Swell
open Finset
open scoped Classical
variable {a b c d e h i j k l m n p q r s t u v w x y z : ℕ}
namespace RowPlan
variable {P : RowPlan} {g : ℕ → ℕ} {xs : List Node}

def ramp (P : RowPlan) (s t q d i x j y : ℕ) :=
  let a := min t (max s ((i*d+q-1)/q))
  let den := (j-i)*d
  let b := y-x
  add (P.constantSum s a x) (P.splitSum t ((x:ℤ)*den-(i:ℤ)*d*b) (q*b) den a P.breaks)

theorem threshold (hq : 0<q) (hd : 0<d) :
    (i*d+q-1)/q ≤ k ↔ i ≤ q*k/d := by
  rw [Nat.le_div_iff_mul_le hd,←Nat.lt_succ_iff,Nat.div_lt_iff_lt_mul hq,
    Nat.succ_mul,Nat.mul_comm k q]
  omega

theorem ramp_sound (h : P.Sound g) (hs : s≤t) (hi : i<j) (hq : 0<q) (hd : 0<d)
    (hh : P.ramp s t q d i x j y=some c) :
    (∑ k ∈ Ico s t,g k*(x+(q*k/d-i)*(y-x)/(j-i))) ≤ c := by
  let a := min t (max s ((i*d+q-1)/q))
  obtain ⟨m,n,hm,hn,rfl⟩ := add_some hh
  have ha : s≤a := le_min hs (le_max_left ..)
  have ht : a≤t := min_le_left ..
  rw [←sum_Ico_consecutive _ ha ht]
  refine add_le_add ?_ (split_sound h (Nat.mul_pos (Nat.sub_pos_of_lt hi) hd) hn ?_)
  · refine le_trans (le_of_eq ?_) (constant_sound h hm)
    refine sum_congr rfl fun k hk => ?_
    rw [mem_Ico] at hk
    have hh : ¬i≤q*k/d := by
      rw [←threshold hq hd]
      try dsimp only [a] at hk
      omega
    simp [show q*k/d-i=0 by omega]
  intro k hk
  rw [mem_Ico] at hk
  have hi' : i≤q*k/d := by rw [←threshold hq hd];dsimp only [a] at hk;omega
  have hb : (↑((q*k/d-i)*(y-x)/(j-i)):ℤ)*↑(j-i) ≤ (↑(q*k/d-i):ℤ)*↑(y-x) := by
    exact_mod_cast Nat.div_mul_le_self ((q*k/d-i)*(y-x)) (j-i)
  have hc : (↑(q*k/d):ℤ)*d ≤ ↑q*k := by exact_mod_cast Nat.div_mul_le_self (q*k) d
  rw [Nat.cast_sub hi'] at hb
  rw [Nat.cast_add,Nat.cast_mul]
  have h₁ := mul_le_mul_of_nonneg_right hb (Nat.cast_nonneg (α:=ℤ) d)
  have h₂ := mul_le_mul_of_nonneg_right hc (Nat.cast_nonneg (α:=ℤ) (y-x))
  linear_combination h₁ + h₂

def scaled (P : RowPlan) (w u q s i x : ℕ) : List Node → Option ℕ
  | [] => P.constantSum s (w+1) x
  | ⟨j,y⟩::xs =>
    let r := max s (stop w u q j)
    if i<j then add (P.ramp s r q (6*radius u) i x j y) (P.scaled w u q r j y xs) else none

theorem scaled_sound (h : P.Sound g) (hs : s≤w+1) (hq : 0<q)
    (hh : P.scaled w u q s i x xs=some c) :
    (∑ k ∈ Ico s (w+1),g k*bdr u q i x xs k) ≤ c := by
  induction xs generalizing c s i x with
  | nil =>
    simp only [bdr,march]
    exact constant_sound h hh
  | cons p xs ih =>
    rcases p with ⟨j,y⟩
    rw [scaled] at hh
    split at hh
    · rename_i hi
      let r := max s (stop w u q j)
      obtain ⟨m,n,hm,hn,rfl⟩ := add_some hh
      have ha : s≤r := le_max_left ..
      have ht : r≤w+1 := max_le hs (min_le_left ..)
      have hd : 0<6*radius u := by unfold radius;split <;> decide
      rw [←sum_Ico_consecutive _ ha ht]
      refine add_le_add (le_trans (le_of_eq ?_) (ramp_sound h ha hi hq hd hm)) (le_trans (le_of_eq ?_) (ih ht hn))
      · refine sum_congr rfl fun k hk => ?_
        rw [mem_Ico] at hk
        have ht' := (stop_iff (j:=j) (u:=u) hq (hk.2.trans_le ht)).mp (by dsimp only [r] at hk; omega)
        rw [bdr,march,ite_eq_left ht']
      refine sum_congr rfl fun k hk => ?_
      rw [mem_Ico] at hk
      have ht' := mt (stop_iff (j:=j) (u:=u) hq hk.2).mpr (by dsimp only [r] at hk; omega)
      rw [bdr,march,ite_eq_right ht',bdr]
    contradiction

end RowPlan
end Aster71.Swell
end
end ScaledMarch

section OrdinaryBank
set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option maxRecDepth 24000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Swell
open Finset Banner
open scoped Classical
variable {a b c d e h i j k l m n p q r s t u v w x y z : ℕ} {xs : List Node}

def plainCheck (a w b u q i x c : ℕ) (xs : List Node) :=
  match (ordinaryPlan a w b u q).scaled w u q 0 i x xs with
  | none => false
  | some v => decide (v ≤ c)

theorem plain_bound (ha : w ≤ a) (ht : w-u ≤ a-b) (hb : b ≤ a) (hu : u ≤ w)
    (hq : 0<q) (hq' : q ≤ u) (he : ∃ c d : ℕ, 2*c+3*d=q ∧ c+d ≤ b)
    (hok : plainCheck a w b u q i x c xs=true) :
    rowSeries (count a w b u q) w u q 0 i x xs ≤ c := by
  unfold plainCheck at hok
  split at hok
  · contradiction
  rename_i z hz
  rw [decide_eq_true_eq] at hok
  rw [rowSeries_eq _ hq (Nat.zero_le _)]
  have hs := RowPlan.scaled_sound (ordinaryPlan_sound ha ht hb hu hq' he) (Nat.zero_le _) hq hz
  simp_rw [count_eq ha ht] at hs
  exact hs.trans hok

theorem plainCard (hp : pageMix b u a w l e i x xs=true) (hb : b ≤ a) (hu : u ≤ w)
    (hs : 2 ≤ start u) (hd : u ≤ 3*b)
    (hc : ∀ q, start u ≤ q → q ≤ u → plainCheck a w b u q i x c xs=true) :
    Card b u a w l e c := by
  have hp' := hp
  simp only [pageMix,Bool.and_eq_true,decide_eq_true_eq] at hp'
  obtain ⟨⟨_,_,_,_,_,ha,ht⟩,_⟩ := hp'
  refine card hp ?_
  intro q hq hk
  refine plain_bound ha ht hb hu (by omega) hk ?_ (hc q hq hk)
  rcases (show q%3=0 ∨ q%3=1 ∨ q%3=2 by omega) with h|h|h
  · exact ⟨0,q/3,by omega⟩
  · exact ⟨2,q/3-1,by omega⟩
  exact ⟨1,q/3,by omega⟩

end Aster71.Swell
end
end OrdinaryBank
