import ProximityPrize.SubmissionLower.BendStrip
set_option Elab.async false
set_option linter.all false

set_option autoImplicit false
section
/-! Count tail slices by parametrizing the second and third derivative exponents. -/
set_option maxHeartbeats 1000000
set_option maxRecDepth 14000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.LinearRows
open Finset
open scoped Classical
variable {a b c d e f g h i j k l m n p q r s t u v w : ℕ}

open Contact Biv Koala73.Geometry.Halyard71

def tails (w t : ℕ) := (sheets w).filter (fun x => x.2.1+2*x.2.2.1=t)

theorem slices (a w q t : ℕ) :
    (Banner.rowLin a w q t).card =
      if q≤t then ∑ x ∈ tails w (t-q),(a+1-prefixDegree x) else 0 := by
  by_cases hq : q≤t
  · rw [ite_eq_left hq]
    let f (x : Shape) := if Banner.tailLin x+q=t then 1 else 0
    have he : (Banner.rowLin a w q t).card = ∑ x ∈ Contact.entries a w w,f x := by
      simp [f,Banner.rowLin]
    rw [he,tails,sum_filter]
    refine sheet_transfer a w _ _ fun b c d s _ => ?_
    simp_rw [f,Banner.tail_eqLin]
    change ∑ _ ∈ range (a+1-(b+c+d)),(if c+2*d+q=t then 1 else 0) =
      (if c+2*d=t-q then a+1-(b+c+d) else 0)
    simp [show (c+2*d+q=t)=(c+2*d=t-q) from propext (by omega)]
  · rw [ite_eq_right hq,card_eq_zero]
    exact eq_empty_of_forall_notMem fun x hx =>
      hq (by rw [←(mem_filter.mp hx).2];exact Nat.le_add_left ..)

theorem descending {f : ℕ → ℕ} (h : ∀ j<n,2*f j+2*j=k+(n-1)) :
    2*∑ j ∈ range n,f j = n*k := by
  have he : ∑ j ∈ range n,(2*f j+2*j) = ∑ _ ∈ range n,(k+(n-1)) :=
    sum_congr rfl fun j hj => h j (mem_range.mp hj)
  rw [sum_add_distrib,←mul_sum,←mul_sum,mul_comm 2 (∑ j ∈ range n,j),
    sum_range_id_mul_two,sum_const,card_range,smul_eq_mul,mul_add] at he
  exact Nat.add_right_cancel he


def length (w t : ℕ) := min (t/2+1) (w+t/2+1-2*t)
def rem (w t : ℕ) := w+t/2-2*t
def cut (t : ℕ) := t-t/2
def plot (w t : ℕ) (x : Σ _ : ℕ, ℕ) : Cell :=
  (x.2,t-2*(t/2-x.1),t/2-x.1,rem w t-x.1-x.2)
theorem tails_mem : (b,c,d,s) ∈ tails w t ↔ b+2*c+3*d+s=w ∧ c+2*d=t := by
  rw [tails,mem_filter,sheet_mem]
theorem slices_sum (a w t : ℕ) :
    ∑ x ∈ tails w t,(a+1-prefixDegree x) =
      ∑ i ∈ range (length w t), ∑ j ∈ range (rem w t-i+1),(a+1-(j+cut t+i)) := by
  symm
  rw [sum_sigma']
  refine sum_bij' (fun x _ => plot w t x) (fun y _ => ⟨t/2-y.2.2.1,y.1⟩)
    ?_ ?_ ?_ ?_ ?_
  · rintro ⟨i,j⟩ hij
    simp only [mem_sigma,mem_range,length,rem] at hij
    rw [plot,tails_mem]
    simp only [rem];omega
  · rintro ⟨b,c,d,s⟩ h
    rw [tails_mem] at h
    simp only [mem_sigma,mem_range,length,rem];omega
  · rintro ⟨i,j⟩ hij
    simp only [mem_sigma,mem_range,length] at hij
    change (⟨t/2-(t/2-i),j⟩ : Σ _ : ℕ,ℕ)=⟨i,j⟩
    rw [show t/2-(t/2-i)=i by omega]
  · rintro ⟨b,c,d,s⟩ h
    rw [tails_mem] at h
    simp only [plot,rem,Prod.mk.injEq,true_and];omega
  · rintro ⟨i,j⟩ hij
    simp only [mem_sigma,mem_range,length] at hij
    change a+1-(j+cut t+i)=a+1-(j+(t-2*(t/2-i))+(t/2-i))
    unfold cut;omega

def integrated (z h n : ℤ) :=
  6*n*(z+1)*h-3*(z+1+h)*n*(n-1)+n*(n-1)*(2*n-1)
def vol (a w t : ℕ) :=
  (integrated (rem w t) (2*(a-cut t:ℕ)+2-(rem w t:ℤ)) (length w t)/12).toNat
theorem families (ha : w≤a) (hn : n≤length w t) :
    12*((∑ i ∈ range n,∑ j ∈ range (rem w t-i+1),(a+1-(j+cut t+i)):ℕ):ℤ) =
      integrated (rem w t) (2*(a-cut t:ℕ)+2-(rem w t:ℤ)) n := by
  induction n with
  | zero => simp [integrated]
  | succ n ih =>
    have hn' := hn
    unfold length at hn'
    have hm : rem w t + cut t ≤ a := by unfold rem cut;omega
    have hr : n≤rem w t := by unfold rem;omega
    have hf : 2*∑ j ∈ range (rem w t-n+1),(a+1-(j+cut t+n)) =
        (rem w t-n+1)*(2*(a-cut t)+2-rem w t-n) := by
      refine descending fun j hj => ?_
      omega
    have hg := congrArg (fun y : ℕ => (y:ℤ)) hf
    simp only [Nat.cast_mul,Nat.cast_ofNat,Nat.cast_add,Nat.cast_one,
      Nat.cast_sub hr,Nat.cast_sub (by omega : n≤2*(a-cut t)+2-rem w t),
      Nat.cast_sub (by omega : rem w t≤2*(a-cut t)+2)] at hg
    rw [sum_range_succ,Nat.cast_add,mul_add,ih (by omega),Nat.cast_succ]
    unfold integrated
    linear_combination 6*hg

theorem volume (ha : w≤a) (t : ℕ) :
    ∑ x ∈ tails w t,(a+1-prefixDegree x)=vol a w t := by
  rw [slices_sum,vol,←families ha le_rfl,Int.mul_ediv_cancel_left _ (by decide),Int.toNat_natCast]

def count (a w b u q t : ℕ) :=
  vol a w t-(if q≤t then vol (a-b) (w-u) (t-q) else 0)

theorem count_eq (ha : w≤a) (ht : w-u≤a-b) (q t : ℕ) :
    Banner.incrementLin a w b u q t=count a w b u q t := by
  rw [Banner.incrementLin,slices,slices,ite_eq_left (Nat.zero_le _),Nat.sub_zero,volume ha,
    volume ht,count]
end Aster71.LinearRows
end
end
