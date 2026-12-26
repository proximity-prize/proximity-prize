import ProximityPrize.SubmissionLower.TwiceHillProof
set_option linter.all false

namespace Twice
set_option autoImplicit false
set_option maxHeartbeats 2250000
set_option maxRecDepth 14000
set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSectionVars false

/- The price on each of several equal subintervals of the last coordinate
   comes from a separate tangent. Each tangent is compared to the same
   lower bound, and the slopes are nonincreasing in the interval index. -/
noncomputable section
namespace Iris71.Geo.Radial.Hill.Mosaic
open _root_.Twice.Atlas71 Atlas71.Multi Gauss MvPolynomial Module Finset
open Koala73.Geometry
open scoped Classical Pointwise
open Tilt Beam Flow Ruling
open Iris71.Certificate
variable {q : Tray} {B i j k b : ℕ}

structure Fan where
  size : ℕ
  span : ℕ
  front : Piece
  part : ℕ → Piece

def Fan.duo (z : Fan) (k : ℕ) : Duo := ⟨z.span*k,z.front,z.part k⟩
def Fan.seg (z : Fan) (b e : ℕ) := min (z.size-1) (e/(b*z.span))
def Fan.read (z : Fan) (b : ℕ) : Meter :=
  fun j e => (z.part (z.seg b e)).pay j ((e:ℚ)/b)
def Fan.slope (z : Fan) (b e : ℕ) : ℚ := (z.part (z.seg b e)).v
def Fan.center (z : Fan) (k : ℕ) :=
  sumN k (fun l => z.span*(2*(z.part l).d+(z.part l).s*(2*(z.span*l)+z.span)))
def Fan.speed (z : Fan) (k : ℕ) := sumN k (fun l => z.span*(z.part l).v)
def Fan.sound (z : Fan) (B : ℕ) : Prop := 0 < z.size ∧ 0 < z.span ∧ z.span*z.size=B ∧
  ∀ k < z.size, (z.duo k).sound B ∧ (0 < k → (z.part k).v ≤ (z.part (k-1)).v)

variable {z : Fan}

theorem Fan.bound_seg (hz : z.sound B) (b e : ℕ) : z.seg b e < z.size := by
  have h := hz.1
  unfold seg
  omega

theorem Fan.as_duo (z : Fan) (b j e : ℕ) :
    z.read b j e = (z.duo (z.seg b e)).read b j e := by
  have h : b*(z.span*z.seg b e) ≤ e := by
    rw [←Nat.mul_assoc,Nat.mul_comm]
    exact (Nat.mul_le_mul_right _ (min_le_right _ _)).trans (Nat.div_mul_le_self ..)
  simp only [read,duo,Duo.read,ite_eq_right (not_lt.mpr h)]

theorem Fan.floor (hz : z.sound B) (hb : 0 < b) {e : ℕ} (hj : j ≤ 28892) :
    (z.front.d:ℚ)+z.front.v*j ≤ z.read b j e := by
  rw [z.as_duo]
  exact Duo.floor (hz.2.2.2 _ (bound_seg hz b e)).1 hb hj

theorem Fan.on_span (hz : z.sound B) (hb : 0 < b) (hk : k < z.size)
    {e : ℕ} (he : e < b*z.span) : z.seg b (b*(z.span*k)+e) = k := by
  have hp := Nat.mul_pos hb hz.2.1
  have h : (b*(z.span*k)+e)/(b*z.span)=k := by
    have h₀ : k ≤ (b*(z.span*k)+e)/(b*z.span) :=
      (Nat.le_div_iff_mul_le hp).mpr (by rw [Nat.mul_comm k, Nat.mul_assoc];omega)
    have h₁ : (b*(z.span*k)+e)/(b*z.span)<k+1 :=
      (Nat.div_lt_iff_lt_mul hp).mpr (by rw [Nat.mul_comm (k+1),Nat.mul_succ,Nat.mul_assoc];omega)
    omega
  rw [seg,h,min_eq_right (by omega : k ≤ z.size-1)]

theorem Fan.change (z : Fan) (b j e : ℕ) :
    z.read b (j+1) e-z.read b j e = z.slope b e := by
  unfold read slope Piece.pay
  push_cast
  ring

theorem Fan.prices (hz : z.sound B) (hb : 0 < b) (j k : ℕ) (hk : k ≤ z.size) :
    2*(∑ e ∈ range (b*(z.span*k)), z.read b j e) ≤
      b*((z.center k:ℚ)+2*z.speed k*j) ∧
    (∑ e ∈ range (b*(z.span*k)), z.slope b e) = (b:ℚ)*z.speed k := by
  induction k with
  | zero => simp [center,speed,sumN]
  | succ k ih =>
    obtain ⟨h₀,h₁⟩ := ih (by omega)
    have hread : (∑ e ∈ range (b*z.span), z.read b j (b*(z.span*k)+e)) =
        ∑ e ∈ range (b*z.span), (z.part k).pay j (((b*(z.span*k)+e:ℕ):ℚ)/b) := by
      refine sum_congr rfl fun e he => ?_
      rw [read,on_span hz hb (show k < z.size by omega) (mem_range.mp he)]
    have hslope : (∑ e ∈ range (b*z.span), z.slope b (b*(z.span*k)+e)) =
        ∑ _e ∈ range (b*z.span), ((z.part k).v:ℚ) := by
      refine sum_congr rfl fun e he => ?_
      rw [slope,on_span hz hb (show k < z.size by omega) (mem_range.mp he)]
    have hc : z.center (k+1) = z.center k+
        z.span*(2*(z.part k).d+(z.part k).s*(2*(z.span*k)+z.span)) := rfl
    have hv : z.speed (k+1) = z.speed k+z.span*(z.part k).v := rfl
    rw [Nat.mul_succ,Nat.mul_add,sum_range_add,sum_range_add,hread,hslope,h₁,hc,hv]
    rw [sum_const,card_range,nsmul_eq_mul]
    have hp := half_range (z.part k) hb z.span (z.span*k) j
    push_cast at hp ⊢
    constructor
    · linarith only [h₀,hp]
    · ring

theorem Fan.antitone (hz : z.sound B) (b : ℕ) : Antitone (z.slope b) := by
  intro i j hij
  have he : z.seg b i ≤ z.seg b j :=
    min_le_min le_rfl (Nat.div_le_div_right hij)
  have hk := bound_seg hz b j
  have h (l k : ℕ) (h₁ : l ≤ k) (h₂ : k < z.size) : (z.part k).v ≤ (z.part l).v := by
    induction k with
    | zero => rw [show l=0 by omega]
    | succ k ih =>
      rcases eq_or_lt_of_le h₁ with rfl|h'
      · exact le_rfl
      have ha := (hz.2.2.2 _ h₂).2 (Nat.succ_pos k)
      exact ha.trans (ih (by omega) (by omega))
  exact Nat.cast_le.mpr (h _ _ he hk)

private theorem tail_average (f : ℕ → ℚ) (hf : Antitone f) (m n : ℕ) :
    ((m:ℚ)+n)*(∑ j ∈ range n, f (j+m)) ≤ n*(∑ i ∈ range (m+n), f i) := by
  have e (i : ℕ) (hi : i ∈ range m) : (∑ j ∈ range n, f (j+m)) ≤ (n:ℚ)*f i := by
    calc
      _ ≤ ∑ _j ∈ range n, f i := sum_le_sum fun j _ => hf ((mem_range.mp hi).le.trans (Nat.le_add_left m j))
      _ = _ := by rw [sum_const,card_range,nsmul_eq_mul]
  have q := sum_le_sum e
  rw [sum_const,card_range,nsmul_eq_mul,←Finset.mul_sum] at q
  rw [sum_range_add]
  simp_rw [Nat.add_comm m]
  linarith only [q]

theorem Fan.cost (hz : z.sound q.B) (hb : 0 < q.b) (hB : 0 < q.B) {C V : ℕ}
    (hc : z.center z.size ≤ 2*q.B*C) (hs : z.speed z.size ≤ q.B*V) :
    Costs q (z.read q.b) C V V := by
  have hc' : (z.center z.size:ℚ) ≤ 2*q.B*C := by exact_mod_cast hc
  have hv' : (z.speed z.size:ℚ) ≤ q.B*V := by exact_mod_cast hs
  refine ⟨fun j e => ?_,fun j => ?_,fun i j => ?_,fun j e => ?_⟩
  · unfold read Piece.pay
    positivity
  · have h := (prices hz hb j z.size le_rfl).1
    rw [hz.2.2.1] at h
    rw [Nat.cast_mul]
    have h₂ := mul_le_mul_of_nonneg_left hc' (Nat.cast_nonneg (α:=ℚ) q.b)
    have h₃ := mul_le_mul_of_nonneg_right hv' (show (0:ℚ) ≤ q.b*(j:ℚ) by positivity)
    linarith only [h,h₂,h₃]
  · simp_rw [change]
    by_cases hi : i ≤ q.B
    · have h₀ := (prices hz hb j z.size le_rfl).2
      rw [hz.2.2.1] at h₀
      have h₁ := tail_average _ (antitone hz q.b) (q.b*i) (q.b*(q.B-i))
      have he : q.b*i+q.b*(q.B-i) = q.b*q.B := by rw [←Nat.mul_add,Nat.add_sub_of_le hi]
      rw [←Nat.cast_add,he,h₀] at h₁
      apply le_of_mul_le_mul_left _ (show (0:ℚ) < (q.b*q.B:ℕ) by positivity)
      refine h₁.trans ?_
      rw [Nat.cast_mul q.b q.B]
      have h₂ := mul_le_mul_of_nonneg_left hv'
        (show (0:ℚ) ≤ ((q.b*(q.B-i):ℕ):ℚ)*q.b by positivity)
      linarith only [h₂]
    simp [Nat.sub_eq_zero_of_le (by omega : q.B ≤ i)]
  · rw [←sub_nonneg,change,slope]
    positivity

end Iris71.Geo.Radial.Hill.Mosaic
end
end Twice
