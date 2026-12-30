import ProximityPrize.SubmissionLower.QuinticCurve
set_option autoImplicit false
set_option linter.all false
set_option Elab.async false
set_option maxHeartbeats 4200000
set_option maxRecDepth 32000
noncomputable section
namespace Iris71.Geo.Radial.Quintic
open Finset
def axisJet860 (D W i : ℕ) :=
  jets6 (D+1-6*(i+1)) (W+1-(i+1))
structure AxisSums860 (D W n U V Z₂ : ℕ) : Prop where
  zero : blocks (axisJet860 D W) n = U
  one : blocks (fun i => axisJet860 D W i * (i+1)) n = V
  two : blocks (fun i => axisJet860 D W i * (i+1) * (i+1)) n = Z₂

theorem AxisSums860.calcDrift {D W n U V Z₂ : ℕ} (r : AxisSums860 D W n U V Z₂)
    {A B a b F : ℕ} (ha : a*n ≤ A) (hb : b*n ≤ B)
    (hf : F + V*(a*B+A*b) = U*(A*B) + Z₂*(a*b)) :
    drift D W A B 6 a b n = F := by
  suffices h : drift D W A B 6 a b n + V*(a*B+A*b) = F + V*(a*B+A*b) from Nat.add_right_cancel h
  rw [hf,←r.zero,←r.one,←r.two]
  unfold drift
  simp only [blocks_eq,Finset.sum_mul,← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i hi => ?_
  have hi' : i+1 ≤ n := Finset.mem_range.mp hi
  obtain ⟨x,hx⟩ := Nat.exists_eq_add_of_le ((Nat.mul_le_mul_left a hi').trans ha)
  obtain ⟨y,hy⟩ := Nat.exists_eq_add_of_le ((Nat.mul_le_mul_left b hi').trans hb)
  rw [hx,hy,Nat.add_sub_cancel_left,Nat.add_sub_cancel_left]
  unfold axisJet860
  ring
end Iris71.Geo.Radial.Quintic
namespace Iris71.Geo.Radial.Quintic
open Finset

private theorem axisJoin860 (f : ℕ → ℕ) (l n : ℕ) :
    blocks f (l+n) = blocks f l + blocks (fun i => f (l+i)) n := by
  simp only [blocks_eq, Finset.sum_range_add]

theorem AxisSums860.append {D W l U V Z₂ : ℕ} (p : AxisSums860 D W l U V Z₂)
    (n : ℕ) {t u v z : ℕ} (ht : l+n=t)
    (hu : U+blocks (fun i => axisJet860 D W (l+i)) n = u)
    (hv : V+blocks (fun i => axisJet860 D W (l+i)*(l+i+1)) n = v)
    (hz : Z₂+blocks (fun i => axisJet860 D W (l+i)*(l+i+1)*(l+i+1)) n = z) :
    AxisSums860 D W t u v z := by
  subst t
  constructor
  · rw [axisJoin860, p.zero]
    exact hu
  · rw [axisJoin860, p.one]
    exact hv
  · rw [axisJoin860, p.two]
    exact hz

theorem AxisSums860.calcLast {D W n U V Z₂ : ℕ} (r : AxisSums860 D W n U V Z₂)
    {A B a b F t : ℕ} (ht : t=n+1) (hz : B ≤ b*t)
    (ha : a*n ≤ A) (hb : b*n ≤ B)
    (hf : F + V*(a*B+A*b) = U*(A*B) + Z₂*(a*b)) :
    drift D W A B 6 a b t = F := by
  have prior := r.calcDrift ha hb hf
  subst t
  unfold drift at prior ⊢
  rw [blocks_eq] at prior ⊢
  rw [Finset.sum_range_succ, prior,Nat.sub_eq_zero_of_le hz,mul_zero,add_zero]

end Iris71.Geo.Radial.Quintic
end

