import ProximityPrize.SubmissionLower.TwiceHillHingeCount
set_option linter.all false

namespace Twice
set_option autoImplicit false
set_option maxHeartbeats 3250000
set_option maxRecDepth 14000
set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSectionVars false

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
variable {q : Tray} {w v : Meter} {z z' : Fan}

def crossesAt (T : ℕ) (z z' : Fan) (k : ℕ) :=
  let a := z.part k
  let b := z'.part k
  b.v ≤ a.v ∧ b.s ≤ a.s ∧ b.d+b.v*T+b.s*(z.span*k) ≤ a.d+a.v*T+a.s*(z.span*k)
instance (T : ℕ) (z z' : Fan) (k : ℕ) : Decidable (crossesAt T z z' k) := by
  unfold crossesAt
  dsimp only
  infer_instance

theorem crossing (hz : z.sound B) (hs : z.size=z'.size) (ha : z.span=z'.span)
    (hc : ∀ k < z.size, crossesAt T z z' k) {b : ℕ} (hb : 0 < b) :
    Crosses T (z.read b) (z'.read b) := by
  have eq (e : ℕ) : z'.seg b e = z.seg b e := by simp only [Fan.seg,hs,ha]
  constructor
  · intro j e
    rw [Fan.change,Fan.change,Fan.slope,Fan.slope,eq]
    exact_mod_cast (hc _ (Fan.bound_seg hz b e)).1
  intro j e hj
  obtain ⟨hv,hs',hle⟩ := hc _ (Fan.bound_seg hz b e)
  have h₀ := Nat.cast_le (α:=ℚ) |>.mpr hle
  push_cast at h₀
  have h₁ := mul_nonneg (sub_nonneg.mpr (Nat.cast_le (α:=ℚ) |>.mpr hv))
    (sub_nonneg.mpr (Nat.cast_le (α:=ℚ) |>.mpr hj))
  have hu : ((z.span*z.seg b e:ℕ):ℚ) ≤ (e:ℚ)/b := by
    rw [le_div_iff₀ (by positivity)]
    exact_mod_cast (show z.span*z.seg b e*b ≤ e from by
      rw [Nat.mul_comm _ b,←Nat.mul_assoc,Nat.mul_comm]
      exact (Nat.mul_le_mul_right _ (min_le_right _ _)).trans (Nat.div_mul_le_self ..))
  rw [Nat.cast_mul] at hu
  have h₂ := mul_nonneg (sub_nonneg.mpr (Nat.cast_le (α:=ℚ) |>.mpr hs')) (sub_nonneg.mpr hu)
  simp only [Fan.read,Piece.pay,eq]
  linarith only [h₀,h₁,h₂]

theorem scale_crosses {m : ℚ} (h : Crosses T w v) (hm : 0 ≤ m) :
    Crosses T (fun j e => m*w j e) (fun j e => m*v j e) := by
  refine ⟨fun j e => ?_,fun j e hj => mul_le_mul_of_nonneg_left (h.high j e hj) hm⟩
  simp only [←mul_sub]
  exact mul_le_mul_of_nonneg_left (h.step j e) hm

def charge (p : Pitch) (q : Tray) (T y r k : ℕ) :=
  p.units q r k - 4*(p.v-y)*rebate q T r k

theorem bound {p : Pitch} {r y : ℕ} {u : ℚ}
    (l : PlaneLaw P F d) (ha : 0 < planeA F) (hb : 0 < planeB F)
    {V : ℕ → System} {m : ℚ} (hm : 0 ≤ m)
    (hu : ∀ n, V n ≤ bin (tray F A B) 0 0)
    (ho : ∀ n, ∀ i < r*k, excludes (envelope w v) F (V n) (tray F A B) i n)
    (hc : Costs (tray F A B) w (m*p.c) (m*p.v) (m*p.v))
    (hd : Costs (tray F A B) v u (m*y) (m*y))
    (h : Crosses T w v) (hy : y ≤ p.v)
    (h₂ : m*p.v+1 ≤ m*((denRoof:ℚ)-p.u))
    (hg : p.good (tray F A B) r k = true) (t : ℕ) :
    4*(6*(∑ n ∈ range t, (finrank Ω (V n):ℚ))) ≤
      m*(charge p (tray F A B) T y r k:ℚ)*planeA F*planeB F := by
  let q := tray F A B
  have g := mass_grid (A:=A) (B:=B) l ha hb
  have hz : mass q (r*k) 0 = 0 := by
    obtain ⟨_,_,_,_,hh⟩ := of_decide_eq_true hg
    exact grid_zero_at _ (by simpa [q] using hh)
  have he := envelope_total l hc hd h hu ho hz t
  have h0 : 6*(finrank Ω (bin q 0 0):ℚ) = (wall q:ℚ)*q.a*q.b := by
    rw [mass_six,first_mass,wall]
    push_cast;ring
  have hi : 6*(m*p.c*finrank Ω (bin q 0 0)+m*p.v*(∑ a : Slice q 0, (a.val 2:ℚ))) =
      m*(p.c*(wall q:ℚ)+p.v*(column q.A q.B 0:ℚ))*q.a*q.b := by
    linarith only [congrArg (fun x : ℚ => m*p.c*x) h0,congrArg (fun x : ℚ => m*p.v*x) (vertical_sum q)]
  have hj := mul_le_mul_of_nonneg_right h₂
    (show 0 ≤ series (r*k) (fun i => (finrank Ω (bin q i 0):ℚ)) by unfold series;positivity)
  have hs' : 6*series (r*k) (fun i => (finrank Ω (bin q i 0):ℚ)) =
      series (r*k) (fun i => mass q i 0)*q.a*q.b := by
    simp only [series,Finset.mul_sum,Finset.sum_mul,mass_six]
  have hr : 6*series (r*k) (fun i => (finrank Ω (bin q i (T+1-i)):ℚ)) =
      series (r*k) (fun i => mass q i (T+1-i))*q.a*q.b := by
    simp only [series,Finset.mul_sum,Finset.sum_mul,mass_six]
  have ht := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (Tilt.raw p q r k g hg) hm) (Nat.cast_nonneg q.a)) (Nat.cast_nonneg q.b)
  have hs'' := congrArg (fun z : ℚ => m*((denRoof:ℚ)-p.u)*z) hs'
  have hc' : (rebate q T r k:ℚ)*q.a*q.b ≤ 6*series (r*k)
      (fun i => (finrank Ω (bin q i (T+1-i)):ℚ)) := by
    rw [hr]
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
      (rebate_le g T r k) (Nat.cast_nonneg _)) (Nat.cast_nonneg _)
  have hm' := mul_le_mul_of_nonneg_left hc' (mul_nonneg hm (sub_nonneg.mpr
    (Nat.cast_le (α:=ℚ) |>.mpr hy)))
  have hu' := nat_sub_up (p.units q r k) (4*(p.v-y)*rebate q T r k)
  rw [Nat.cast_mul,Nat.cast_mul,Nat.cast_ofNat,Nat.cast_sub hy] at hu'
  have hv := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left hu' hm) (Nat.cast_nonneg q.a)) (Nat.cast_nonneg q.b)
  unfold charge
  dsimp only [q,tray] at *
  linarith only [he,hi,hj,hs'',ht,hm',hv]
end Iris71.Geo.Radial.Hill.Mosaic.Hinge
end
end Twice
