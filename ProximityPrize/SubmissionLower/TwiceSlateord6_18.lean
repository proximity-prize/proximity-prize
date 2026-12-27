-- SkyQuartet
import ProximityPrize.SubmissionLower.TwiceSky106
set_option Elab.async false
set_option linter.all false

namespace Twice
set_option autoImplicit false
set_option maxHeartbeats 2200000
set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Iris71.Geo.Radial.Mosaic
open Finset
variable {q : Tray} {B b : ℕ}

/-- Four successive affine bounds, with cuts measured in units of the sheet width. -/
structure Quartet where
  K : ℕ
  L : ℕ
  M : ℕ
  front : Piece
  second : Piece
  third : Piece
  back : Piece

namespace Quartet

def headPair (z : Quartet) : Duo := ⟨z.K,z.front,z.second⟩
def crossPair (z : Quartet) : Duo := ⟨z.L,z.second,z.third⟩
def tailPair (z : Quartet) : Duo := ⟨z.M,z.third,z.back⟩
def part (z : Quartet) (b e : ℕ) : Piece :=
  if e < b*z.L then (if e < b*z.K then z.front else z.second)
  else (if e < b*z.M then z.third else z.back)
def read (z : Quartet) (b : ℕ) : Meter := fun j e => (z.part b e).pay j ((e:ℚ)/b)

def center (z : Quartet) (B : ℕ) : ℕ :=
  z.headPair.center z.L + (z.M-z.L)*(2*z.third.d+z.third.s*(z.L+z.M)) +
    (B-z.M)*(2*z.back.d+z.back.s*(B+z.M))

def speed (z : Quartet) (B : ℕ) : ℕ :=
  z.headPair.speed z.L + (z.M-z.L)*z.third.v + (B-z.M)*z.back.v

def sound (z : Quartet) (B : ℕ) :=
  0 < z.front.v ∧ z.K ≤ z.L ∧ z.L ≤ z.M ∧ z.M ≤ B ∧
  z.second.v ≤ z.front.v ∧ z.third.v ≤ z.second.v ∧ z.back.v ≤ z.third.v ∧
  z.headPair.sound B ∧ (Duo.mk z.L z.front z.third).sound B ∧
  (Duo.mk z.M z.front z.back).sound B

instance (z : Quartet) (B : ℕ) : Decidable (z.sound B) := by
  unfold sound Duo.sound
  infer_instance

theorem floor {z : Quartet} (hz : z.sound B) (hb : 0 < b) {j e : ℕ} (hj : j ≤ 28892) :
    (z.front.d:ℚ)+z.front.v*j ≤ z.read b j e := by
  obtain ⟨_,_,_,_,_,_,_,ha,hc,hd⟩ := hz
  unfold read part
  split
  · exact Duo.floor ha hb hj
  next he =>
    split
    · simpa only [Duo.read,if_neg he] using (Duo.floor hc hb (e:=e) hj)
    next he' =>
      simpa only [Duo.read,if_neg he'] using (Duo.floor hd hb (e:=e) hj)

theorem begin_sum (z : Quartet) (hb : 0 < b) (hz : z.sound B) (j : ℕ) :
    2*(∑ e ∈ range (b*B), z.read b j e) ≤
      b*((z.center B:ℚ)+2*z.speed B*j) := by
  obtain ⟨_,hk,hl,hm,_⟩ := hz
  have hM : b*B = b*z.M+b*(B-z.M) := by rw [←Nat.left_distrib,Nat.add_sub_of_le hm]
  have hL : b*z.M = b*z.L+b*(z.M-z.L) := by rw [←Nat.left_distrib,Nat.add_sub_of_le hl]
  have left : (∑ i ∈ range (b*z.L), z.read b j i) =
      ∑ i ∈ range (b*z.L), z.headPair.read b j i := by
    refine sum_congr rfl fun e h => ?_
    simp only [read,part,if_pos (mem_range.mp h),Duo.read,headPair]
  have inside : (∑ i ∈ range (b*(z.M-z.L)), z.read b j (b*z.L+i)) =
      ∑ i ∈ range (b*(z.M-z.L)), z.third.pay j (((b*z.L+i:ℕ):ℚ)/b) := by
    refine sum_congr rfl fun e h => ?_
    have he : b*z.L+e < b*z.M := by rw [hL]; exact Nat.add_lt_add_left (mem_range.mp h) _
    simp only [read,part,if_neg (not_lt.mpr (Nat.le_add_right (b*z.L) e)),if_pos he]
  have right : (∑ i ∈ range (b*(B-z.M)), z.read b j (b*z.M+i)) =
      ∑ i ∈ range (b*(B-z.M)), z.back.pay j (((b*z.M+i:ℕ):ℚ)/b) := by
    refine sum_congr rfl fun e _ => ?_
    have ht := Nat.le_add_right (b*z.M) e
    simp only [read,part,if_neg (not_lt.mpr ht),if_neg (not_lt.mpr ((Nat.mul_le_mul_left b hl).trans ht))]
  rw [hM,sum_range_add,right]
  conv_lhs =>
    arg 2
    arg 1
    rw [hL,sum_range_add,left,inside]
  rw [mul_add,mul_add]
  refine le_trans (add_le_add (add_le_add (z.headPair.begin_sum hb hk j)
    (half_range _ hb _ z.L j)) (half_range _ hb _ z.M j)) ?_
  simp only [center,speed,Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat,Nat.cast_sub hl,Nat.cast_sub hm]
  exact le_of_eq (by ring)

theorem change (z : Quartet) (b j e : ℕ) :
    z.read b (j+1) e-z.read b j e = ((z.part b e).v:ℚ) := by
  unfold read Piece.pay
  push_cast
  ring

theorem increment (z : Quartet) (hz : z.sound B) (b i j : ℕ) :
    (B:ℚ)*(∑ e ∈ range (b*(B-i)), (z.read b (j+1) (e+b*i)-z.read b j (e+b*i))) ≤
      (b*(B-i):ℕ)*(z.speed B:ℚ) := by
  obtain ⟨_,hk,hl,hm,hv₁,hv₂,hv₃,_⟩ := hz
  have hkl := hk.trans (hl.trans hm)
  have hlm := hl.trans hm
  have p₁ := z.headPair.increment (B:=B) hkl hv₁ b i j
  have p₂ := z.crossPair.increment (B:=B) hlm hv₂ b i j
  have p₃ := z.tailPair.increment (B:=B) hm hv₃ b i j
  have spread (e : ℕ) :
      z.read b (j+1) e-z.read b j e =
      (z.headPair.read b (j+1) e-z.headPair.read b j e)+
      (z.crossPair.read b (j+1) e-z.crossPair.read b j e)+
      (z.tailPair.read b (j+1) e-z.tailPair.read b j e)-
      ((z.second.v:ℚ)+z.third.v) := by
    simp only [change,Duo.change,part,headPair,crossPair,tailPair]
    by_cases h : e < b*z.L
    · have he := h.trans_le (Nat.mul_le_mul_left b hl)
      simp only [if_pos h,if_pos he]
      split <;> ring
    · have he := not_lt.mpr ((Nat.mul_le_mul_left b hk).trans (not_lt.mp h))
      simp only [if_neg h,if_neg he]
      split <;> ring
  simp_rw [spread]
  rw [sum_sub_distrib,sum_add_distrib,sum_add_distrib,sum_const,card_range,nsmul_eq_mul]
  simp only [speed,Duo.speed,headPair,crossPair,tailPair,Nat.cast_add,Nat.cast_mul,
    Nat.cast_sub hk,Nat.cast_sub hl,Nat.cast_sub hm,Nat.cast_sub hkl,Nat.cast_sub hlm] at p₁ p₂ p₃ ⊢
  linarith only [p₁,p₂,p₃]

theorem cost (z : Quartet) (hb : 0 < q.b) (hB : 0 < q.B)
    (hz : z.sound q.B) {C V : ℕ}
    (hc : z.center q.B ≤ 2*q.B*C) (hs : z.speed q.B ≤ q.B*V) :
    Costs q (z.read q.b) C V V := by
  have h₀ : (z.center q.B:ℚ) ≤ 2*q.B*C := by exact_mod_cast hc
  have h₁ : (z.speed q.B:ℚ) ≤ q.B*V := by exact_mod_cast hs
  refine ⟨fun j e => ?_,fun j => ?_,fun i j => ?_,fun j e => ?_⟩
  · unfold read Piece.pay
    positivity
  · have h := z.begin_sum hb hz j
    rw [Nat.cast_mul]
    have h₂ := mul_le_mul_of_nonneg_left h₀ (Nat.cast_nonneg (α:=ℚ) q.b)
    have h₃ := mul_le_mul_of_nonneg_right h₁
      (show (0:ℚ) ≤ q.b*(j:ℚ) by positivity)
    linarith only [h,h₂,h₃]
  · apply le_of_mul_le_mul_left _ (show (0:ℚ) < q.B by positivity)
    have h := z.increment hz q.b i j
    have he := mul_le_mul_of_nonneg_left h₁ (Nat.cast_nonneg (α:=ℚ) (q.b*(q.B-i)))
    linarith only [h,he]
  · rw [←sub_nonneg,change]
    positivity

end Quartet
end Iris71.Geo.Radial.Mosaic
end
end Twice
