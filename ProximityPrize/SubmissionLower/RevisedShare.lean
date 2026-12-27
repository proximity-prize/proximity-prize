import ProximityPrize.SubmissionLower.RevisedStride
import ProximityPrize.SubmissionLower.RevisedRegister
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
variable {g : Decoders} {w : K} {Γ Δ : Finset K} {cut : K → Ideal R}
variable {A₀ : Finset (Ideal R)} {φ : Ideal R → R} {J P : Ideal R}
variable {r : I → K} {B₁ V₁ : Polynomial K} {a : ℕ} {F : R}
local notation "unitC" => Atlas71.Physical.factor
local notation "whole" => AlgHom.id Ω R
theorem full_face : stageBox = «Y» * S^3120000 * T^276800 := by
  rw [← seedBox]
  change boxSpace slots Ω 88024 28896 _ = _
  congr 1
  funext i; fin_cases i <;> rfl
theorem wide_ge (hp : P.IsPrime) : 1 ≤ deg P stageBox := by
  have hh : 0 < deg P stageBox := deg_positive hp.ne_top (padded_good ..) (padded_ample slots Ω Atlas71.Physical.Revised.limits)
  unfold deg mixed at hh ⊢
  have hcast : (0:ℤ) < symbol P (List.replicate (dim P) stageBox) := by exact_mod_cast hh
  exact_mod_cast (show (1:ℤ) ≤ symbol P (List.replicate (dim P) stageBox) by omega)
theorem area5_line (hp : dim P = 1) :
    area5 P 1 = lineH P + Settlement.A*lineN P + Settlement.B*lineR P := by
  have h₀ : ProperList ([] : List System) := by simp [ProperList]
  rw [area5,deg,hp,List.replicate_succ,List.replicate_zero,full_face,
    mixed_plus h₀ hp.le (jet_good.mul (S_good.pow _)) T_good,
    mixed_plus h₀ hp.le jet_good S_good]
  unfold lineH lineN lineR Settlement.A Settlement.B
  push_cast;ring
variable {i₁ j₁ : Bin} {τ x m₀ b₀ : ℚ}
def lineError (P : Ideal R) (τ : ℚ) :=
  35*lineR P + lineN P + 710000000*(17/10000)*timeL τ*lineH P
def lineBill (I : Finset (Ideal R)) (t₀ : Ideal R → ℚ) :=
  ∑ P ∈ curvePart I, lineError P (t₀ P)

theorem curve_debit (hp : dim P = 1) (hn : median ≤ τ) (hz : median < z) :
    lineError P τ ≤ 710000000/(z-lastAt)*(area5 P 1*width5 z 1 τ) := by
  have h₁ : 0 ≤ lineN P := lineN_nn hp.le
  have h₂ : 0 ≤ lineR P := mixed_nonneg (l:=[T]) (by simpa [ProperList] using T_good) hp.le
  have he : 171/20000 ≤ timeL τ := by
    unfold timeL
    norm_num [median,lastAt,value,rat] at hn ⊢
    linarith
  have hu := mul_le_mul_of_nonneg_right he h₁
  have hv := mul_le_mul_of_nonneg_right he h₂
  unfold lineError
  rw [area5_line hp]
  change _ ≤ _ * (_ * ((beginAt-lastAt)*timeL τ*(z-lastAt)))
  rw [←mul_assoc _ _ (z-lastAt),←mul_assoc _ _ (z-lastAt)]
  have hpos := sub_pos.mpr (last_lt.trans (begin_lt.trans hz))
  rw [mul_right_comm _ _ (z-lastAt),div_mul_cancel₀ _ hpos.ne']
  norm_num [lastAt,beginAt,value,rat,Settlement.A,Settlement.B]
  linarith only [hu,hv,h₁,h₂]

theorem joint_point (he : 0 < E) (hz : median < z) (hP : P.IsPrime)
    (hp : house*E^3/(lastAt*beginAt*median*z) ≤ b₀) :
    1 ≤ b₀ * jointShare z E P 0 median := by
  have hh : 1 ≤ area5 P 0 := by simpa [area5] using wide_ge hP
  have hn := house_pos
  have hd := width5_pos hz (le_refl median) 0
  have hv : 0 < b₀ := lt_of_lt_of_le (div_pos (mul_pos hn (pow_pos he _)) hd) hp
  rw [jointShare,ite_eq_left rfl,one_mul,fiveCost,div_mul_eq_mul_div,← mul_div_assoc,
    le_div_iff₀ (by positivity),one_mul]
  have h₀ := (div_le_iff₀ hd).mp hp
  exact h₀.trans (mul_le_mul_of_nonneg_left (by simpa using (mul_le_mul_of_nonneg_right hh hd.le)) hv.le)
theorem joint_line (he : 0 < E) (hz : median < z)
    (hp : 2*(house*E^2*710000000/(z-lastAt)) ≤ b₀)
    (hP : dim P = 1) (ht : median ≤ τ) :
    lineError P τ ≤ b₀ * jointShare z E P 1 τ := by
  apply (curve_debit hP ht hz).trans
  refine le_trans ?_ (mul_le_mul_of_nonneg_right hp (joint_nonneg hz he ht))
  rw [jointShare,ite_eq_right (by decide : ¬(1:ℕ)=0),fiveCost]
  have hn := house_pos
  have hd := sub_pos.mpr (last_lt.trans (begin_lt.trans hz))
  exact le_of_eq (by norm_num;field_simp)
theorem Pick.late (q : Pick N C z P) (hz : median < z) (hd : dim P ≤ 2) :
    Late N C z P (dim P) median := by
  refine ⟨q.prime,rfl,le_rfl,hz.le,?_,?_⟩
  · have hh := q.small
    interval_cases he : dim P
    · exact hh
    · exact (show age N C P ≤ value 45000 from hh).trans (by norm_num [markAt,lastAt,value,rat])
    exact hh
  intro J hj hl hv
  have hx := q.pure J hj hl hv
  have h₀ := dim_strict hj hl q.prime.ne_top
  have hpos : 1 ≤ dim J := by omega
  interval_cases he : dim J
  · exact (show age N C J > value 45000 from hx).le.trans' (by norm_num [stair,lastAt,value,rat])
  · exact hx.le
  · exact hx.le
  exact hx.le

theorem Chosen.late {F₀ : Ideal R} (h : Chosen N C i₁ P F₀) (q : Pick N C (gateTime j₁) P)
    (hc : median < value i₁.stop) (hu : value i₁.stop ≤ gateTime j₁) (hd : dim P ≤ 2) :
    Late N C (gateTime j₁) P (dim P) (closeTime i₁ N C F₀) := by
  have hq := q.late (hc.trans_le hu) hd
  refine ⟨q.prime,rfl,(h.low hc q hd).le,(h.high hc).trans hu,hq.top,?_⟩
  intro J hj hl hv
  have h₀ := hq.above J hj hl hv
  by_cases he : dim J = 3
  · rw [he]
    have hh := h.least J hj he hl.le
    change closeTime i₁ N C F₀ ≤ _
    unfold closeTime;split <;> rename_i hn
    · rwa [ite_eq_left hn] at hh
    rw [ite_eq_right hn] at hh
    exact max_le (begin_lt.le.trans (q.over 3 (by decide) J hj hl he)) hh
  interval_cases hh : dim J <;> first | exact h₀ | omega
end Iris71.Certificate.Corridor.Section
end
end
