import ProximityPrize.SubmissionLower.RevisedPrincipal
import ProximityPrize.SubmissionLower.RevisedIntegral
set_option linter.all false
set_option Elab.async false
set_option autoImplicit false
section
set_option maxHeartbeats 1800000
set_option maxRecDepth 18000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Iris71.Certificate.Corridor.Section
open Atlas71 Atlas71.Multi Atlas71.Physical Koala73.Geometry Finset Module
open ProximityPrize.Benchmark Koala73.Protocol Koala73.Slices Koala73.Slices.Orbit
open Iris71.Geo
open MvPolynomial (degreeOf pderiv)
open scoped Classical
variable {N : Net Ω (Fin 5)} {G C M d b₁ : ℕ} {E z b t : ℚ} {rows : Layers (value M)}
variable {g J : Decoders} {w : K} {Γ Δ : Finset K} {cut : K → Ideal R}
variable {A₀ : Finset (Ideal R)} {φ : Ideal R → R} {P : Ideal R}
variable {r : I → K} {B₁ V₁ : Polynomial K}  {F : R}
local notation "unitC" => Atlas71.Physical.factor
local notation "whole" => AlgHom.id Ω R

variable {a τ m₀ : ℚ} {I₀ : Finset (Ideal R)} {ω : Ideal R → ℚ}
def beginAt := value 215000
def median := value 900000
theorem begin_lt : beginAt < median := by norm_num [beginAt,median,value,rat]
theorem last_lt : lastAt < beginAt := by norm_num [lastAt,beginAt,value,rat]
def stair (z τ a : ℚ) : ℕ → ℚ
| 1 => lastAt
| 2 => beginAt
| 3 => τ
| 4 => z
| _ => a
def markAt : ℕ → ℚ
| 0 => 0
| 1 => lastAt
| _ => beginAt
structure Late (N : Net Ω (Fin 5)) (C : ℕ) (z : ℚ) (P : Ideal R) (d : ℕ) (τ : ℚ) : Prop where
  prime : P.IsPrime
  dimP : dim P = d
  lower : median ≤ τ
  upper : τ ≤ z
  top : age N C P ≤ markAt d
  above : ∀ J : Ideal R, J.IsPrime → J < P → dim J < 5 → stair z τ 0 (dim J) ≤ age N C J
theorem Late.site (hl : Late N C z P d τ) (hs : ScaleEq G C E) (hd : d+b₁ ≤ 5)
    (hq : Nonempty (Probe N whole P 5 (normal5 b₁ G C d))) (a : ℚ) :
    Site N whole stageBox (unitC C) (spaceMass 5 Atlas71.Physical.Revised.limits) 5 P (markAt d) (fiveCost b₁ E P d) d
      (stair z τ a) := by
  refine ⟨hl.dimP,fiveCost_nn hs.large,⟨_,hq,(five_mass hs hd).le⟩,hl.top,?_⟩
  intro J hj hJ hu
  have hv := hl.above J hj hJ hu
  have hd' := dim_strict hj hJ hl.prime.ne_top
  have hv' : 1 ≤ dim J := by omega
  change stair z τ a (dim J) ≤ age N C J
  have he : stair z τ a (dim J) = stair z τ 0 (dim J) := by interval_cases he : dim J <;> rfl
  rw [he];exact hv
theorem Late.raw (hl : Late N C z P d τ) (q : Weigh N G C) (hd : d ≤ 5) :
    Nonempty (Probe N whole P 5 (normal5 0 G C d)) := by
  letI := hl.prime.comap whole
  refine get_probe (u:=univ) (restriction_id ..) hl.prime q.valid (solves_all _ _) (fun i _ => q.high i)
    (by change dim P ≤ _;simp [hl.dimP,hd]) (r:=0) rfl (Fintype.card_fin _) ?_
  change normalProduct N.w univ * G ^ ((univ : Finset (Fin 5)).card - dim P) ≤ _
  simp [normalProduct,hl.dimP,normal5]
theorem Late.both (hl : Late N C z P d τ) (q : Weigh N G C) (hd : d ≤ 3)
    (ht : TwoLight P) : Nonempty (Probe N whole P 5 (normal5 2 G C d)) := by
  obtain ⟨Q,_⟩ := q.two (restriction_id ..) hl.prime ht (hl.dimP.le.trans hd) (n:=5) (r:=0) rfl rfl
  change Probe N whole P 5 (C*C*G^(3-dim P)) at Q
  rw [normal5,pow_two,show 5-d-2=3-d by omega,← hl.dimP]
  exact ⟨Q⟩
def width5 (z : ℚ) (d : ℕ) (τ : ℚ) :=
  match d with
  | 0 => lastAt*beginAt*τ*z
  | 1 => (beginAt-lastAt)*(τ-lastAt)*(z-lastAt)
  | _ => (τ-beginAt)*(z-beginAt)
theorem width5_pos (hz : median < z) (ht : median ≤ τ) (d : ℕ) : 0 < width5 z d τ := by
  have h₁ := lastAt_pos
  have h₂ := h₁.trans last_lt
  have h₃ := h₂.trans (begin_lt.trans_le ht)
  have h₄ := (lastAt_pos.trans (last_lt.trans (begin_lt.trans hz)))
  have hv := sub_pos.mpr last_lt
  have hw := sub_pos.mpr (last_lt.trans (begin_lt.trans_le ht))
  have hx := sub_pos.mpr (last_lt.trans (begin_lt.trans (hz)))
  have hy := sub_pos.mpr (begin_lt.trans_le ht)
  have hz := sub_pos.mpr (begin_lt.trans (hz))
  unfold width5;split <;> positivity
theorem mark_le (hz : median < z) (hd : d ≤ 2) : markAt d ≤ z := by
  have h₀ := (lastAt_pos.trans (last_lt.trans (begin_lt.trans hz))).le
  have h₁ := (begin_lt.trans (hz)).le
  have h₂ := last_lt.le.trans h₁
  interval_cases d <;> assumption
theorem reach (hz : median < z) (hd : d ≤ 2) (ht : median ≤ τ) (ha : z < a)
    (j : ℕ) (hj : j < 5) (hl : d ≤ j) : markAt d ≤ stair z τ a (j+1) := by
  have h₀ := lastAt_pos.le
  have h₁ := last_lt.le
  have h₂ := begin_lt.le.trans ht
  have h₃ := begin_lt.le.trans (hz.le)
  have h₄ := ha.le
  interval_cases d <;> interval_cases j <;> simp [markAt,stair] <;> linarith
theorem under (hz : median < z) (ht : τ ≤ z) (j : ℕ) (hj : j < 4) : stair z τ a (j+1) ≤ z := by
  have h₁ := (begin_lt.trans (hz)).le
  have h₂ := last_lt.le.trans h₁
  interval_cases j <;> first | exact ht | exact h₁ | exact h₂ | exact le_refl _
theorem stair_eq (hz : median < z) (hd : d ≤ 2) (ht : τ ≤ z) (ha : z < a) (x : ℚ) :
    (a-markAt d)*(x*width5 z d τ) = rise a (markAt d) (stair z τ a) x d 5 := by
  have h₁ := (begin_lt.trans (hz)).le.trans ha.le
  have h₂ := last_lt.le.trans h₁
  interval_cases d <;>
    simp [width5,markAt,stair,rise,min_eq_right h₁,min_eq_right h₂,
      min_eq_right (ht.trans ha.le),min_eq_right ha.le] <;> ring
def jointShare (z E : ℚ) (P : Ideal R) (d : ℕ) (x : ℚ) :=
  (if d = 0 then 1 else 1/2 : ℚ) * (fiveCost 2 E P d * width5 z d x)

theorem joint_nonneg (hz : median < z) (he : 0 < E) (ht : median ≤ τ) : 0 ≤ jointShare z E P d τ := by
  have hh := mul_nonneg (fiveCost_nn (b₁:=2) (P:=P) (d:=d) he) (width5_pos hz ht d).le
  unfold jointShare
  split <;> exact mul_nonneg (by norm_num) hh

theorem joint_le (hz : median < z) (he : 0 < E) (hd : d ≤ 1) (ht : median ≤ τ) (hu : τ ≤ z)
    (ha : z < a) : a*jointShare z E P d τ ≤
      rise a (markAt d) (stair z τ a) (fiveCost 2 E P d) d 5 := by
  rw [← stair_eq hz (by omega) hu ha, jointShare, ← mul_assoc]
  refine mul_le_mul_of_nonneg_right ?_
    (mul_nonneg (fiveCost_nn he) (width5_pos hz ht _).le)
  have hx : 2*lastAt ≤ z := by
    exact (show 2*lastAt ≤ median by norm_num [lastAt,median,value,rat]).trans hz.le
  interval_cases d <;> simp [markAt] <;> linarith

theorem blended_total (ss : WindowSurvey N G C E rows) (hz : median < z)
    (hm : z < m₀) (hu : m₀ < value M)
    (hp : ∀ i ∈ I₀, Pick N C z i)
    (hl : ∀ i ∈ I₀, dim i ≠ 4 → dim i ≤ 1 ∧ TwoLight i ∧ Late N C z i (dim i) (ω i)) :
    (m₀ - z + 1673/10000*z) *
      ((∑ i ∈ I₀, if dim i = 4 then 0 else jointShare z E i (dim i) (ω i)) +
      ((m₀-z)/m₀)*∑ i ∈ I₀, if dim i = 4 then divWeight E i else 0) ≤ 1673/10000 := by
  have hb : z ≤ z := le_rfl
  have hpos : 0 < z := lastAt_pos.trans (last_lt.trans (begin_lt.trans hz))
  refine Focus.blended (L:=id) (U:=I₀) (b₀:=z)
    (z:=fun i => if dim i = 4 then z else markAt (dim i))
    (q:=fun i => if dim i = 4 then divWeight E i else fiveCost 2 E i (dim i))
    (k:=dim)
    (y₀:=fun i a j => if dim i = 4 then a else stair z (ω i) a j)
    (ℓ:=fun i => if dim i = 4 then 0 else jointShare z E i (dim i) (ω i))
    (fun i => if dim i = 4 then divWeight E i else 0) ss.five
    (fun i hi j hj => (hp i hi).antichain (hp j hj)) ?_ ?_ ?_ ?_ ?_
    (hpos.le.trans hb) ?_ ?_ hm hu ?_
  · intro a ha i hi
    by_cases hd : dim i = 4
    · simp only [hd,ite_true]
      exact (hp i hi).divSite ss hd le_rfl a
    simp only [if_neg hd]
    obtain ⟨hn,hq,ht⟩ := hl i hi hd
    exact ht.site ss.scale (by omega) (ht.both ss.weights (by omega) hq) a
  · intro a ha i hi j hj hk
    by_cases hd : dim i = 4
    · simpa only [hd,ite_true] using ha.le
    simp only [if_neg hd]
    obtain ⟨hn,hq,ht⟩ := hl i hi hd
    exact reach hz (by omega) ht.lower (hb.trans_lt ha) j hj hk
  · intro a _ i _;split <;> exact le_rfl
  · intro a ha i hi j hj hk hx
    by_cases hd : dim i = 4
    · omega
    simp only [if_neg hd]
    exact (under hz (hl i hi hd).2.2.upper j hx).trans hb
  · intro i hi
    split
    · exact ⟨hpos.le.trans hb,le_rfl⟩
    rename_i hd
    have he := (hl i hi hd).1
    refine ⟨?_,(mark_le hz (by omega)).trans hb⟩
    rcases he.eq_or_lt with h|h
    · rw [h];exact lastAt_pos.le
    rw [show dim i = 0 by omega];exact le_rfl
  · intro i hi;split
    · exact le_rfl
    rename_i hd
    exact joint_nonneg hz ss.scale.large (hl i hi hd).2.2.lower
  · intro i _;split
    · exact fiveCost_nn ss.scale.large
    exact le_rfl
  intro a ha i hi
  by_cases hd : dim i = 4
  · simp only [hd,ite_true,mul_zero,zero_add]
    simp [rise,mul_comm]
  simp only [if_neg hd,mul_zero,add_zero]
  obtain ⟨hn,_,ht⟩ := hl i hi hd
  exact joint_le hz ss.scale.large hn ht.lower ht.upper (hb.trans_lt ha)
end Iris71.Certificate.Corridor.Section
end
end
