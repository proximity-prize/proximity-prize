import ProximityPrize.SubmissionLower.RankFractions7066

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 2300000
set_option maxRecDepth 20000
set_option backward.isDefEq.respectTransparency false

namespace Koala7054.Layer.Two
noncomputable section

open Finset Module
open scoped Classical BigOperators
open K1 (K)
open Koala7000.IsolatedJet22J (BaseField p7000)
open Koala7000.TriNodeRank (triCount)
open Koala7044.Five Koala7044.Seed Koala7049.Lift
open Rect Rect.Ladder Rect.Ladder.LocalCount Rect.Ladder.Route

variable {u del} {M : P1.ModelAt 35619 u del} {Γ : Finset K} {F : P1.FamilyAt 178798 M Γ}
variable {D w A B ss tt T i k n t m : ℕ} {W : Ideal Poly5} {x : Jets5}

/-- A numeric fold rather than enumeration of the polynomial support. -/
def total (f : ℕ → ℕ) : ℕ → ℕ
  | 0 => 0
  | n+1 => total f n + f n

lemma total_sum (f : ℕ → ℕ) (n : ℕ) : total f n = ∑ j ∈ range n, f j := by
  induction n with
  | zero => simp [total]
  | succ n ih => rw [total,ih,sum_range_succ]

def outside (D w i : ℕ) := points (D-i) (w-i)
def inside (D w t i : ℕ) := points (D-i) (w-2*t)
def head (D w t : ℕ) := total (fun j => outside D w (j+1)) t
def moment (D w t : ℕ) := total (fun j => (j+1)*outside D w (j+1)) t
def rest (D w t : ℕ) := total (fun j =>
  outside D w (t+j+1) - inside D w t (t+j+1)) (t-1)
def heavyBill (D w : ℕ) := total (fun j => points (D-(j+1)) (w-2*(j+1))) (w/2)

def check (D w m T count : ℕ) : Bool :=
  let t := T+1
  decide (3*w ≤ D ∧ 2*t ≤ w ∧ w+1 ≤ p7000 ∧ T ≤ m ∧ points D w = 2*count ∧
    3*t*t*inside D w t t ≤ 2*moment D w t ∧
    head D w t + rest D w t ≤ (m-T)*points D w+t*inside D w t t ∧
    heavyBill D w ≤ (m-T)*points D w)

lemma early_total {r : ℕ → ℕ} {U : ℕ} {L : ℚ}
    (ht : 0 < t) (hl : L ≤ 1)
    (hc : 3*t*t*inside D w t t ≤ 2*moment D w t)
    (hb : ∀ i < t, (r i : ℚ) + L*U*inside D w t t ≤
        interp (slope t (i+1)) L * U * outside D w (i+1)) :
    (∑ j ∈ range t, r j) + U*(t*inside D w t t) ≤ U * head D w t := by
  have hsum (i : ℕ) (hi : i ∈ range t) :
      (3*t:ℚ) * (r i:ℚ) + 3*t*L*U*inside D w t t +
        2*(1-L)*U*(((i+1)*outside D w (i+1):ℕ):ℚ) ≤
      (3*t:ℚ)*U*outside D w (i+1) := by
    have hx := mul_le_mul_of_nonneg_left (hb i (mem_range.mp hi)) (by positivity : 0 ≤ (3*t:ℚ))
    have hs := congrArg (fun z : ℚ => z*(1-L)*U*outside D w (i+1)) (slope_mul ht (i+1))
    unfold interp at hx
    rw [Nat.cast_mul]
    linarith only [hx,hs]
  have h1 := sum_le_sum hsum
  have h2 : (3*t*t*(inside D w t t):ℚ) ≤ 2*(moment D w t:ℚ) := by exact_mod_cast hc
  have h3 := mul_le_mul_of_nonneg_left h2
    (mul_nonneg (sub_nonneg.mpr hl) (Nat.cast_nonneg (α:=ℚ) U))
  unfold moment at h3
  rw [total_sum,Nat.cast_sum] at h3
  rw [sum_add_distrib,sum_add_distrib,sum_const,card_range,nsmul_eq_mul,
    ←mul_sum,←mul_sum,←mul_sum] at h1
  apply (Nat.cast_le (α:=ℚ)).mp
  unfold head
  rw [total_sum]
  simp only [Nat.cast_mul,Nat.cast_add,Nat.cast_sum]
  apply le_of_mul_le_mul_left _ (by positivity : (0:ℚ) < 3*t)
  linarith only [h1,h3]

lemma full_prefix (hw : w ≤ D) :
    (∑ j ∈ range T, used M F D w A B ss tt j) ≤ units A B * (T*points D w) := by
  have h0 := sum_le_sum (s:=range T) (f:=fun j => used M F D w A B ss tt j)
    (g:=fun _ => units A B * points D w) (fun _ _ => dense_rank hw)
  rw [sum_const,card_range,smul_eq_mul,mul_left_comm] at h0
  exact h0

lemma exceeds (h : Supply M F D w A B m ss tt)
    (hc : points D w = 2*triCount D w w (w/2))
    (hz : denseRows M F D w A B ss tt n = ⊥) :
    units A B * (m*points D w) < ∑ j ∈ range n, used M F D w A B ss tt j := by
  have ht := h.required (fun _ => finite_dense) hz
  unfold used units
  rw [←mul_sum,hc]
  convert Nat.mul_lt_mul_of_pos_left ht (by decide : 0 < 2) using 1 <;> ring

namespace Side
variable (h : Side M F D w A B ss tt T W x)
include h

lemma small_sum (hw : peak5 wt x = 1) (hd : 3*w ≤ D) (hwt : 2*(T+1) ≤ w)
    (hp : w+1 ≤ p7000)
    (hc : 3*(T+1)*(T+1)*inside D w (T+1) (T+1) ≤ 2*moment D w (T+1)) :
    (∑ j ∈ range (T+1), used M F D w A B ss tt (T+j)) +
      units A B*((T+1)*inside D w (T+1) (T+1)) ≤ units A B * head D w (T+1) := by
  refine early_total (L:=retain D w A B (T+1) x) (Nat.succ_pos _) retained.2 hc ?_
  intro i hi
  have hu := h.early (i:=i+1) (n:=T+i) hw (by omega) (by omega) (by omega)
    (by omega) (by omega) hwt
  have h1 := (Nat.cast_le (α:=ℚ)).mpr hu
  rw [Nat.cast_add] at h1
  refine (add_le_add le_rfl (small_bound hd hwt (geo_pos hw.ge))).trans (h1.trans ?_)
  exact large_bound hd (Nat.succ_pos _) hi hwt

lemma late_sum (hw : peak5 wt x = 1) (hd : 3*w ≤ D) (hwt : 2*(T+1) ≤ w)
    (hp : w+1 ≤ p7000) :
    (∑ j ∈ range T, used M F D w A B ss tt (T+(T+1+j))) ≤ units A B*rest D w (T+1) := by
  unfold rest
  rw [Nat.add_sub_cancel,total_sum,mul_sum]
  apply sum_le_sum
  intro j hj
  have hj' := mem_range.mp hj
  let i := T+1+j+1
  have hq := h.late (i:=i) (n:=T+(T+1+j)) hw (by omega) (by unfold i;omega)
    (by unfold i;omega) (by unfold i;omega) (by unfold i;omega) hwt
  unfold outside inside
  rw [Nat.mul_sub]
  exact Nat.le_sub_of_add_le hq

lemma heavy_sum (hw : 2 ≤ peak5 wt x) (hd : 3*w ≤ D) (hp : w+1 ≤ p7000) :
    (∑ j ∈ range (w/2), used M F D w A B ss tt (T+j)) ≤ units A B*heavyBill D w := by
  unfold heavyBill
  rw [total_sum,mul_sum]
  apply sum_le_sum
  intro j hj
  have hj' := mem_range.mp hj
  exact h.heavy (i:=j+1) hw (by omega) (by omega) (by omega) (by omega)

theorem no_width (hs : Supply M F D w A B m ss tt)
    (hc : check D w m T (triCount D w w (w/2)) = true) :
    peak5 wt x = 0 := by
  simp only [check,decide_eq_true_eq] at hc
  obtain ⟨hd,hwt,hp,ht,he,hm,h₁,h₂⟩ := hc
  have h0 := full_prefix (M:=M) (F:=F) (A:=A) (B:=B) (T:=T) (ss:=ss) (tt:=tt) (by omega : w ≤ D)
  have hu : units A B*(m*points D w) = units A B*(T*points D w)+units A B*((m-T)*points D w) := by
    rw [←Nat.mul_add,←Nat.add_mul,Nat.add_sub_of_le ht]
  by_contra hz
  rcases eq_or_lt_of_le (show 1 ≤ peak5 wt x by omega) with hl | hh
  · have hc := exceeds hs he (h.stop_light hl.symm (by omega))
    rw [show 2*(T+1)-1=T+1+T by omega,sum_range_add,sum_range_add,hu] at hc
    have h3 := h.small_sum hl.symm hd hwt hp hm
    have h4 := h.late_sum hl.symm hd hwt hp
    have h5 := Nat.mul_le_mul_left (units A B) h₁
    rw [Nat.mul_add,Nat.mul_add] at h5
    omega
  have hc := exceeds hs he (h.stop_heavy hh (by omega))
  rw [sum_range_add,hu] at hc
  have h3 := h.heavy_sum hh hd hp
  have h4 := Nat.mul_le_mul_left (units A B) h₂
  omega

end Side
end
end Koala7054.Layer.Two
