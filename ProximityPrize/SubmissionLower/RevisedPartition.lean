import ProximityPrize.SubmissionLower.Sky060
import ProximityPrize.SubmissionLower.RevisedPrincipal
import ProximityPrize.SubmissionLower.RevisedRegister
set_option linter.all false
set_option Elab.async false

section AgMerge_RevisedIntegral
set_option autoImplicit false
section
set_option maxHeartbeats 1800000
set_option maxRecDepth 12000
noncomputable section
namespace Atlas71.Multi
open Iris71 Finset
variable {a b m q x y d v μ : ℚ} {rows : Layers μ}

/-- A supporting line for the cost of a family with two starting times. -/
theorem rising_tangent (hb : 0 ≤ b) (hm : b < m) (ha : b < a) (hq : 0 ≤ q)
    (hx : 0 ≤ x) (hy : 1-b*y > 0) (hd : 0 ≤ d)
    (hx' : a*x = a*y + (b*q/m)*(a-m))
    (hd' : d*(1-b*y) = (m-b)*b*q/m^2)
    (hv : v ≤ 1) (h : (a-b*v)*x ≤ 1-v) :
    (a-b)*(y+d) - (m-b)*d ≤ (1-v)*(1-b*y) := by
  have hp := hb.trans_lt ha
  have hn := hb.trans_lt hm
  have ht : (a-b)*x ≤ (1-v)*(1-b*x) := by linarith only [h]
  -- The residual denominator is positive.
  have hr : 0 < 1-b*x := by
    by_contra! hu
    have h₁ := ht.trans (mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr hv) hu)
    have h₂ := nonpos_of_mul_nonpos_right h₁ (sub_pos.mpr ha)
    rw [le_antisymm h₂ hx] at hu
    norm_num at hu
  have hw : (1-b*x)*d*(a-m) ≤ (a-b)*(x-y) := by
    have he : a*((a-b)*(x-y)-(1-b*x)*d*(a-m)) =
        ((b^2*q/m^2)+(b^2*q/m)*d)*(a-m)^2 := by
      have he' : a*(x-y) = b*q/m*(a-m) := by linarith only [hx']
      calc
        _ = ((a-b)+b*d*(a-m))*(a*(x-y)) - a*(d*(1-b*y))*(a-m) := by ring
        _ = _ := by rw [he',hd']; field_simp;ring
    exact sub_nonneg.mp (nonneg_of_mul_nonneg_right (he.symm ▸ (show 0 ≤
       ((b^2*q/m^2)+(b^2*q/m)*d)*(a-m)^2 by positivity)) hp)
  apply le_of_mul_le_mul_left _ hr
  linarith only [hw,mul_le_mul_of_nonneg_left ht hy.le]

theorem mixed_integral (hb : 0 ≤ b) (hm : b < m) (hu : m < μ)
    (hx : 0 ≤ x) (hq : 0 ≤ q)
    (h : ∀ i < rows.n, b < rows.level i → ∀ v : ℚ, 0 ≤ v → v ≤ 1 → v^5 < rows.R i →
      (1-b/rows.level i*v)*(rows.level i*x+(rows.level i-b)*q) ≤ 1-v) :
    (m-b+1673/10000*b)*(x+((m-b)/m)*q) ≤ 1673/10000 := by
  have hp := hb.trans_lt hm
  let y := x+((m-b)/m)*q
  have hn : 0 ≤ y := add_nonneg hx (mul_nonneg (div_nonneg (sub_nonneg.mpr hm.le) hp.le) hq)
  have hh : ∃ i < rows.n, 0 < rows.R i ∧ m < rows.level i := by
    by_contra! hs
    have he : ∀ j < 1, rows.Width (strip 1 j) m := by
      intro j hj
      have he' : j = 0 := by omega
      exact ⟨hp.le,fun i hi hr => hs i hi (by simpa [he',strip] using hr)⟩
    exact hu.not_ge (by simpa using rows.integrate (by decide : 0 < 1) he)
  obtain ⟨i,hi,hv,ha⟩ := hh
  have hy : 0 < 1-b*y := by
    have he := h i hi (hm.trans ha) 0 le_rfl (by norm_num) (by simpa using hv)
    simp only [mul_zero,sub_zero,one_mul] at he
    have h₀ : m*y ≤ 1 := by
      have h₁ : m*y = m*x+(m-b)*q := by unfold y;field_simp
      rw [h₁]
      linarith only [he,mul_le_mul_of_nonneg_right ha.le hx,
        mul_le_mul_of_nonneg_right ha.le hq]
    by_cases h' : y = 0
    · simp [h']
    exact sub_pos.mpr ((mul_lt_mul_of_pos_right hm (lt_of_le_of_ne hn (Ne.symm h'))).trans_le h₀)
  let d := (m-b)*b*q/m^2/(1-b*y)
  have hd : 0 ≤ d := by unfold d; have := sub_pos.mpr hm; positivity
  by_cases hz : y+d = 0
  · change _ * y ≤ _
    rw [show y = 0 by linarith only [hz,hn,hd]]
    norm_num
  have hs := lt_of_le_of_ne (add_nonneg hn hd) (Ne.symm hz)
  let z := b + (m-b)*d/(y+d)
  have hl : b ≤ z := le_add_of_nonneg_right (div_nonneg (mul_nonneg (sub_nonneg.mpr hm.le) hd) hs.le)
  have he (a : ℚ) : (a-z)*(y+d) = (a-b)*(y+d)-(m-b)*d := by
    unfold z
    rw [sub_add_eq_sub_sub,sub_mul,div_mul_cancel₀ _ hs.ne']
  have ht : (μ-z)*(y+d) ≤ 1673/10000*(1-b*y) := by
    apply fifth_integral (rows:=rows) (hb.trans hl) hs.le hy.le
    intro j hj h₀ v hv hw hr
    rw [he]
    let a := rows.level j
    have ha : b < a := hl.trans_lt h₀
    have h₁ := hb.trans_lt ha
    let u := x+((a-b)/a)*q
    have hu' : 0 ≤ u := add_nonneg hx (mul_nonneg (div_nonneg (sub_nonneg.mpr ha.le) h₁.le) hq)
    refine rising_tangent hb hm ha hq hu' hy hd ?_ (div_mul_cancel₀ _ hy.ne') hw ?_
    · unfold u y;field_simp;ring
    have hw' : (a-b*v)*u = (1-b/a*v)*(a*x+(a-b)*q) := by unfold u;field_simp
    rw [hw']
    exact h j hj ha v hv hw hr
  rw [he] at ht
  change _ * y ≤ _
  linarith only [ht,mul_le_mul_of_nonneg_right hu.le hs.le]
end Atlas71.Multi
end
end

section
set_option maxHeartbeats 1250000
set_option maxRecDepth 12000
noncomputable section
namespace Atlas71.Multi
open Finset Koala73.Geometry
open scoped Classical
variable {σ K τ F ι : Type} [Field K] [Field F] [Algebra K F] [Fintype σ] [Fintype τ]
local notation "A" => MvPolynomial σ K
local notation "B" => MvPolynomial τ F
variable {J P : Ideal (MvPolynomial τ F)}
variable {D E : Submodule F (MvPolynomial τ F)}
variable {n m r j t : ℕ}
variable {U : Finset ι} {T : ι → JetTest τ F}
variable {v : ℕ → ι → ℚ} {c b : ℕ → ℚ} {d : ℕ → ℕ}
variable {Λ W : ℚ} {N : Net K σ} {π : MvPolynomial σ K →ₐ[K] MvPolynomial τ F}
variable {z : ι → ℚ} {low : ι → ℕ → ℚ}
variable {q : ι → ℚ} {k : ι → ℕ} {a x : ℚ} {y : ℕ → ℚ} {l : ℕ}
variable {L : ι → Ideal (MvPolynomial τ F)}
variable {u S s «Z» B₀ R : ℚ} {κ : Type} [Fintype κ] {e : (Fin 3 ⊕ κ) ≃ τ}
variable {lim : κ → ℕ} {ℓ : ι → ℚ}
variable [Infinite F]
variable {μ : ℚ} {rows : Iris71.Layers μ}
variable {v₀ b₀ x₀ : ℚ}
variable {y₀ : ι → ℚ → ℕ → ℚ}

theorem Focus.blended {m₀ : ℚ} (L₁ : ι → ℚ) (h : Focus N π e lim Λ 5 rows)
    (hn : ∀ i ∈ U, ∀ j ∈ U, L i ≤ L j → i = j)
    (hh : ∀ a > b₀, ∀ i ∈ U, Site N π (paddedBox e F lim) Λ (spaceMass 5 lim) 5
      (L i) (z i) (q i) (k i) (y₀ i a))
    (hd : ∀ a > b₀, ∀ i ∈ U, ∀ j < 5, k i ≤ j → z i ≤ y₀ i a (j+1))
    (hy : ∀ a > b₀, ∀ i ∈ U, y₀ i a 5 ≤ a)
    (hq : ∀ a > b₀, ∀ i ∈ U, ∀ j < 5, k i ≤ j → j < 4 → y₀ i a (j+1) ≤ b₀)
    (ha : ∀ i ∈ U, 0 ≤ z i ∧ z i ≤ b₀) (hb : 0 ≤ b₀)
    (ho : ∀ i ∈ U, 0 ≤ ℓ i)
    (hp : ∀ i ∈ U, 0 ≤ L₁ i) (hm : b₀ < m₀) (hu : m₀ < μ)
    (hg : ∀ a > b₀, ∀ i ∈ U, a*ℓ i+(a-b₀)*L₁ i ≤ rise a (z i) (y₀ i a) (q i) (k i) 5) :
    (m₀-b₀+1673/10000*b₀)*((∑ i ∈ U, ℓ i)+((m₀-b₀)/m₀)*∑ i ∈ U, L₁ i) ≤ 1673/10000 := by
  apply mixed_integral (rows:=rows) hb hm hu (sum_nonneg ho) (sum_nonneg hp)
  intro i hi h₀ v hv hw hr
  obtain ⟨t,d,ht,he,hs⟩ := h.layer _ hi ((pow_nonneg hv 5).trans_lt hr)
  have hp := hb.trans_lt h₀
  have hu := div_nonneg hb hp.le
  have hl := (div_le_one hp).mpr h₀.le
  have hx := h.clock.sum (z:=z) (q:=q) (k:=k) (low:=fun j => y₀ j (rows.level i))
    ht hs.stage he hn (by rw [hs.volume];exact hh _ h₀) (hd _ h₀) (hy _ h₀) (Factors.drop hu)
    (fun j hj => Balance.commonDrop h₀ (ha _ hj).2 (ha _ hj).1 (hq _ h₀ j hj))
  have ht' := sub_nonneg.mpr ((mul_le_of_le_one_right hu hw).trans hl)
  have hc := (mul_le_mul_of_nonneg_left ((sum_le_sum (hg _ h₀)).trans hx) ht').trans
    (hs.leak hu hl hv hw hr.le)
  rw [sum_add_distrib,←mul_sum,←mul_sum] at hc
  exact hc
end Atlas71.Multi
end
end
section
set_option maxHeartbeats 1800000
set_option maxRecDepth 12000
noncomputable section
namespace Atlas71.Multi
open Iris71 Finset
variable {a b m q x y d v μ : ℚ} {rows : Layers μ}

theorem offset_integral {s : ℚ} (hs₀ : 0 ≤ s) (hb : 0 ≤ b) (hm : b < m) (hu : m < μ-s)
    (hx : 0 ≤ x) (hq : 0 ≤ q)
    (h : ∀ i < rows.n, b < (rows.level i-s) → ∀ v : ℚ, 0 ≤ v → v ≤ 1 → v^5 < rows.R i →
      (1-b/(rows.level i-s)*v)*((rows.level i-s)*x+((rows.level i-s)-b)*q) ≤ 1-v) :
    (m-b+1673/10000*b)*(x+((m-b)/m)*q) ≤ 1673/10000 := by
  have hp := hb.trans_lt hm
  let y := x+((m-b)/m)*q
  have hn : 0 ≤ y := add_nonneg hx (mul_nonneg (div_nonneg (sub_nonneg.mpr hm.le) hp.le) hq)
  have hh : ∃ i < rows.n, 0 < rows.R i ∧ m < (rows.level i-s) := by
    by_contra! hs
    have he : ∀ j < 1, rows.Width (strip 1 j) (m+s) := by
      intro j hj
      have he' : j = 0 := by omega
      exact ⟨add_nonneg hp.le hs₀,fun i hi hr => sub_le_iff_le_add.mp (hs i hi (by simpa [he',strip] using hr))⟩
    exact hu.not_ge (sub_le_iff_le_add.mpr (by simpa using rows.integrate (by decide : 0 < 1) he))
  obtain ⟨i,hi,hv,ha⟩ := hh
  have hy : 0 < 1-b*y := by
    have he := h i hi (hm.trans ha) 0 le_rfl (by norm_num) (by simpa using hv)
    simp only [mul_zero,sub_zero,one_mul] at he
    have h₀ : m*y ≤ 1 := by
      have h₁ : m*y = m*x+(m-b)*q := by unfold y;field_simp
      rw [h₁]
      linarith only [he,mul_le_mul_of_nonneg_right ha.le hx,
        mul_le_mul_of_nonneg_right ha.le hq]
    by_cases h' : y = 0
    · simp [h']
    exact sub_pos.mpr ((mul_lt_mul_of_pos_right hm (lt_of_le_of_ne hn (Ne.symm h'))).trans_le h₀)
  let d := (m-b)*b*q/m^2/(1-b*y)
  have hd : 0 ≤ d := by unfold d; have := sub_pos.mpr hm; positivity
  by_cases hz : y+d = 0
  · change _ * y ≤ _
    rw [show y = 0 by linarith only [hz,hn,hd]]
    norm_num
  have hs := lt_of_le_of_ne (add_nonneg hn hd) (Ne.symm hz)
  let z := b + (m-b)*d/(y+d)
  have hl : b ≤ z := le_add_of_nonneg_right (div_nonneg (mul_nonneg (sub_nonneg.mpr hm.le) hd) hs.le)
  have he (a : ℚ) : (a-z)*(y+d) = (a-b)*(y+d)-(m-b)*d := by
    unfold z
    rw [sub_add_eq_sub_sub,sub_mul,div_mul_cancel₀ _ hs.ne']
  have ht : (μ-s-z)*(y+d) ≤ 1673/10000*(1-b*y) := by
    rw [sub_sub]
    apply fifth_integral (rows:=rows) (add_nonneg hs₀ (hb.trans hl)) hs.le hy.le
    intro j hj h₀ v hv hw hr
    rw [←sub_sub,he]
    let a := (rows.level j-s)
    have ha : b < a := hl.trans_lt (by unfold a;linarith only [h₀])
    have h₁ := hb.trans_lt ha
    let u := x+((a-b)/a)*q
    have hu' : 0 ≤ u := add_nonneg hx (mul_nonneg (div_nonneg (sub_nonneg.mpr ha.le) h₁.le) hq)
    refine rising_tangent hb hm ha hq hu' hy hd ?_ (div_mul_cancel₀ _ hy.ne') hw ?_
    · unfold u y;field_simp;ring
    have hw' : (a-b*v)*u = (1-b/a*v)*(a*x+(a-b)*q) := by unfold u;field_simp
    rw [hw']
    exact h j hj ha v hv hw hr
  rw [he] at ht
  change _ * y ≤ _
  linarith only [ht,mul_le_mul_of_nonneg_right hu.le hs.le]
end Atlas71.Multi
end
end

section
set_option maxHeartbeats 1250000
set_option maxRecDepth 12000
noncomputable section
namespace Atlas71.Multi
open Finset Koala73.Geometry
open scoped Classical
variable {σ K τ F ι : Type} [Field K] [Field F] [Algebra K F] [Fintype σ] [Fintype τ]
local notation "A" => MvPolynomial σ K
local notation "B" => MvPolynomial τ F
variable {J P : Ideal (MvPolynomial τ F)}
variable {D E : Submodule F (MvPolynomial τ F)}
variable {n m r j t : ℕ}
variable {U : Finset ι} {T : ι → JetTest τ F}
variable {v : ℕ → ι → ℚ} {c b : ℕ → ℚ} {d : ℕ → ℕ}
variable {Λ W : ℚ} {N : Net K σ} {π : MvPolynomial σ K →ₐ[K] MvPolynomial τ F}
variable {z : ι → ℚ} {low : ι → ℕ → ℚ}
variable {q : ι → ℚ} {k : ι → ℕ} {a x : ℚ} {y : ℕ → ℚ} {l : ℕ}
variable {L : ι → Ideal (MvPolynomial τ F)}
variable {u S s «Z» B₀ R : ℚ} {κ : Type} [Fintype κ] {e : (Fin 3 ⊕ κ) ≃ τ}
variable {lim : κ → ℕ} {ℓ : ι → ℚ}
variable [Infinite F]
variable {μ : ℚ} {rows : Iris71.Layers μ}
variable {v₀ b₀ x₀ : ℚ}
variable {y₀ : ι → ℚ → ℕ → ℚ}


theorem Focus.offset {m₀ : ℚ} (L₁ : ι → ℚ) (h : Focus N π e lim Λ 5 rows)
    (hn : ∀ i ∈ U, ∀ j ∈ U, L i ≤ L j → i = j)
    (hh : ∀ a > b₀, ∀ i ∈ U, Site N π (paddedBox e F lim) Λ (spaceMass 5 lim) 5
      (L i) (z i) (q i) (k i) (y₀ i a))
    (hd : ∀ a > b₀, ∀ i ∈ U, ∀ j < 5, k i ≤ j → z i ≤ y₀ i a (j+1))
    (hy : ∀ a > b₀, ∀ i ∈ U, y₀ i a 5 ≤ a)
    (hq : ∀ a > b₀, ∀ i ∈ U, ∀ j < 5, k i ≤ j → j < 4 → y₀ i a (j+1) ≤ b₀)
    (ha : ∀ i ∈ U, z i = x₀ ∨ (z i = b₀ ∧ k i = 4))
    (hb : 0 ≤ x₀) (hs : x₀ ≤ b₀)
    (ho : ∀ i ∈ U, 0 ≤ ℓ i)
    (hp : ∀ i ∈ U, 0 ≤ L₁ i) (hm : b₀ < m₀) (hu : m₀ < μ)
    (hg : ∀ a > b₀, ∀ i ∈ U, (a-x₀)*ℓ i+(a-b₀)*L₁ i ≤ rise a (z i) (y₀ i a) (q i) (k i) 5) :
    (m₀-b₀+1673/10000*(b₀-x₀))*((∑ i ∈ U, ℓ i)+((m₀-b₀)/(m₀-x₀))*∑ i ∈ U, L₁ i) ≤ 1673/10000 := by
  have hh' := offset_integral (rows:=rows) hb (sub_nonneg.mpr hs)
    (show b₀-x₀ < m₀-x₀ by linarith) (show m₀-x₀ < μ-x₀ by linarith) (sum_nonneg ho) (sum_nonneg hp)
  rw [sub_sub_sub_cancel_right] at hh'
  apply hh'
  intro i hi ht₀ v hv hw hr
  have h₀ : b₀ < rows.level i := by linarith only [ht₀]
  obtain ⟨t,d,ht,he,hw'⟩ := h.layer _ hi ((pow_nonneg hv 5).trans_lt hr)
  have hn' := sub_pos.mpr (hs.trans_lt h₀)
  have hu' := div_nonneg (sub_nonneg.mpr hs) hn'.le
  have hl := (div_le_one hn').mpr (sub_le_sub h₀.le (le_refl x₀))
  have hx := h.clock.sum (z:=z) (q:=q) (k:=k) (low:=fun j => y₀ j (rows.level i))
    ht hw'.stage he hn (by rw [hw'.volume];exact hh _ h₀) (hd _ h₀) (hy _ h₀) (Factors.drop hu')
    (by
      intro j hj
      rcases ha j hj with h|⟨h,he⟩
      · rw [h]
        exact Balance.drop (hs.trans_lt h₀) hs (hq _ h₀ j hj)
      rw [h,he]
      refine ⟨h₀,?_,fun _ _ _ _ => le_rfl⟩
      intro l hl hl'
      rw [show l = 4 by omega]
      simp [dropScale])
  have ht' := sub_nonneg.mpr ((mul_le_of_le_one_right hu' hw).trans hl)
  have hc := (mul_le_mul_of_nonneg_left ((sum_le_sum (hg _ h₀)).trans hx) ht').trans
    (hw'.leak hu' hl hv hw hr.le)
  rw [sum_add_distrib,←mul_sum,←mul_sum] at hc
  rw [sub_sub_sub_cancel_right]
  exact hc
end Atlas71.Multi
end
end
end AgMerge_RevisedIntegral

section AgMerge_RevisedSprint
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
variable {r : I → K} {B₁ V₁ : Polynomial K} {a : ℕ} {F : R}
local notation "unitC" => Atlas71.Physical.factor
local notation "whole" => AlgHom.id Ω R

variable {I₀ J₀ : Finset (Ideal R)} {m₀ τ : ℚ}
def quickStep (z : ℚ) (a : ℚ) (j : ℕ) := if j = 4 then z else a
structure Quick (N : Net Ω (Fin 5)) (C : ℕ) (z τ : ℚ) (P : Ideal R) : Prop where
  prime : P.IsPrime
  dimP : dim P = 3
  early : age N C P ≤ τ
  clear : ∀ J : Ideal R, J.IsPrime → J < P → dim J = 4 → z < age N C J
theorem Quick.advance_raw (hf : Quick N C z τ P) (q : Weigh N G C) :
    Nonempty (Probe N whole P 5 (normal5 0 G C 3)) := by
  letI := hf.prime.comap whole
  refine get_probe (u:=univ) (restriction_id ..) hf.prime q.valid
    (solves_all _ _) (fun i _ => q.high i)
    (by change dim P ≤ _;simp [hf.dimP]) (r:=0) rfl (Fintype.card_fin _) ?_
  change normalProduct N.w univ * G ^ ((univ : Finset (Fin 5)).card - dim P) ≤ _
  simp [normalProduct,hf.dimP,normal5]
theorem Quick.advance_one (hf : Quick N C z τ P) (q : Weigh N G C) (hh : OneLight P) :
    Nonempty (Probe N whole P 5 (normal5 1 G C 3)) := by
  obtain ⟨Q,_⟩ := q.one (π:=whole) (restriction_id ..) hf.prime hh hf.dimP (n:=5) (r:=0) rfl rfl
  rw [normal5,show 5-3-1=1 from rfl,pow_one,pow_one,mul_comm]
  exact ⟨Q⟩
theorem Quick.advance (hf : Quick N C z τ P) (ss : WindowSurvey N G C E rows) (a : ℚ) :
    Site N whole stageBox (unitC C) (spaceMass 5 Atlas71.Physical.Revised.limits) 5 P τ (fiveCost (divLevel P) E P 3)
      3 (quickStep z a) := by
  have hb : 3+divLevel P ≤ 5 := by unfold divLevel; split <;> decide
  have hq : Nonempty (Probe N whole P 5 (normal5 (divLevel P) G C 3)) := by
    unfold divLevel
    split
    · exact hf.advance_one ss.weights (by assumption)
    exact hf.advance_raw ss.weights
  refine ⟨hf.dimP,fiveCost_nn ss.scale.large,⟨_,hq,(five_mass ss.scale hb).le⟩,hf.early,?_⟩
  intro J hj hJ hu
  have hd := dim_strict hj hJ hf.prime.ne_top
  rw [hf.dimP] at hd
  have he : dim J = 4 := by omega
  rw [he]
  exact (hf.clear J hj hJ he).le

theorem speed (ss : WindowSurvey N G C E rows) (hs₀ : 0 ≤ τ) (hs : τ ≤ z)
    (hm : z < m₀) (hu : m₀ < value M)
    (h₃ : ∀ i ∈ I₀, Quick N C z τ i)
    (h₄ : ∀ i ∈ J₀, Pick N C z i ∧ dim i = 4) :
    (m₀-z+1673/10000*(z-τ))*
      ((∑ i ∈ I₀, fiveCost (divLevel i) E i 3 * (z-τ))+
      ((m₀-z)/(m₀-τ))*∑ i ∈ J₀, divWeight E i) ≤ 1673/10000 := by
  have hn : ∀ i ∈ I₀ ∪ J₀, ∀ j ∈ I₀ ∪ J₀, i ≤ j → i = j := by
    intro i hi j hj h
    rcases mem_union.mp hi with hi|hi <;> rcases mem_union.mp hj with hj|hj
    · exact prime_eq_of_dim (h₃ i hi).prime (h₃ j hj).prime.ne_top h
        (by rw [(h₃ i hi).dimP,(h₃ j hj).dimP])
    · exact prime_eq_of_dim (h₃ i hi).prime (h₄ j hj).1.prime.ne_top h
        (by rw [(h₃ i hi).dimP,(h₄ j hj).2];decide)
    · by_contra hh
      obtain ⟨hp,hd⟩ := h₄ i hi
      have ht := hp.small
      rw [hd,atDim] at ht
      exact ht.not_gt ((h₃ j hj).clear _ hp.prime (lt_of_le_of_ne h hh) hd)
    exact (h₄ i hi).1.antichain (h₄ j hj).1 h
  have hd : Disjoint I₀ J₀ := by
    refine disjoint_left.mpr (fun i hi hj => ?_)
    have := (h₃ i hi).dimP
    have := (h₄ i hj).2
    omega
  have hh (i) (hi : i ∈ I₀ ∪ J₀) (h : i ∉ J₀) := h₃ i ((mem_union.mp hi).resolve_right h)
  have split_sum (u w : Ideal R → ℚ) :
      (∑ i ∈ I₀ ∪ J₀, if i ∈ J₀ then u i else w i) =
      (∑ i ∈ I₀, w i) + ∑ i ∈ J₀, u i := by
    rw [sum_union hd]
    exact congrArg₂ (· + ·) (sum_congr rfl fun i hi => if_neg (disjoint_left.mp hd hi))
      (sum_congr rfl fun i hi => if_pos hi)
  have hv := Focus.offset (L:=id) (U:=I₀ ∪ J₀) (b₀:=z) (x₀:=τ)
    (z:=fun i => if i ∈ J₀ then z else τ)
    (q:=fun i => if i ∈ J₀ then divWeight E i else fiveCost (divLevel i) E i 3)
    (k:=fun i => if i ∈ J₀ then 4 else 3)
    (y₀:=fun i a j => if i ∈ J₀ then a else quickStep z a j)
    (ℓ:=fun i => if i ∈ J₀ then 0 else fiveCost (divLevel i) E i 3 * (z-τ))
    (fun i => if i ∈ J₀ then divWeight E i else 0) ss.five hn
    (by
      intro a ha i hi
      by_cases hj : i ∈ J₀
      · simp only [if_pos hj]
        exact (h₄ i hj).1.divSite ss (h₄ i hj).2 le_rfl a
      simp only [if_neg hj]
      exact (hh i hi hj).advance ss a)
    (by
      intro a ha i hi j hj hk
      split
      · exact ha.le
      unfold quickStep
      split
      · exact hs
      exact hs.trans ha.le)
    (by intro a _ i _;split <;> exact le_rfl)
    (by
      intro a ha i hi j hj hk hx
      split <;> rename_i hv
      · rw [if_pos hv] at hk
        omega
      rw [if_neg hv] at hk
      rw [show j = 3 by omega]
      rfl)
    (by intro i _;split <;> simp [*])
    hs₀ hs
    (by intro i _;split;exact le_rfl;exact mul_nonneg (fiveCost_nn ss.scale.large) (sub_nonneg.mpr hs))
    (by intro i _;split;exact fiveCost_nn ss.scale.large;exact le_rfl)
    hm hu (by
      intro a ha i _
      by_cases hj : i ∈ J₀ <;> simp [hj,quickStep,rise,min_eq_right ha.le] <;> exact le_of_eq (by ring))
  rw [split_sum (fun _ => 0) (fun i => fiveCost (divLevel i) E i 3 * (z-τ)),
    split_sum (divWeight E) (fun _ => 0),sum_const_zero,sum_const_zero,zero_add,add_zero] at hv
  exact hv
end Iris71.Certificate.Corridor.Section
end
end
end AgMerge_RevisedSprint

section AgMerge_RevisedStride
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
end AgMerge_RevisedStride

section AgMerge_RevisedShare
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
end AgMerge_RevisedShare

section AgMerge_RevisedMixed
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
variable {g J : Decoders} {w₀ : K} {Γ Δ : Finset K} {cut : K → Ideal R}
variable {A₀ : Finset (Ideal R)} {φ : Ideal R → R} {P : Ideal R}
variable {r : I → K} {B₁ V₁ : Polynomial K} {a : ℕ} {F : R}
local notation "unitC" => Atlas71.Physical.factor
local notation "whole" => AlgHom.id Ω R

variable {i₁ j₁ : Bin} {τ x m₀ b₀ : ℚ}
def pointsOnly (Γ : Finset K) (cut : K → Ideal R) := Γ.filter fun z => dim (cut z) = 0
theorem Regular.mixed_bill {p₁ : ℚ} (q : Regular N C i₁ j₁ g w₀ Γ Δ cut)
    (ss : WindowSurvey N G C E rows) (hsTime : value i₁.stop < gateTime j₁)
    (hb₀ : house*E^3/(lastAt*beginAt*median*gateTime j₁) ≤ b₀)
    (hb₁ : 2*(house*E^2*710000000/(gateTime j₁-lastAt)) ≤ b₀)
    (hm : gateTime j₁ < m₀) (hu : m₀ < value M)
    (hc : p₁*Census.scale ≤ b₀*((m₀-gateTime j₁)/m₀))
    (hmax : b₀*(1673/10000) ≤ x*Census.scale*(m₀-gateTime j₁+1673/10000*gateTime j₁)) :
    ((pointsOnly Γ cut).card:ℚ) + lineBill (kids Δ cut)
      (fun i => closeTime i₁ N C (seating N C i₁ i)) +
      p₁*Census.scale*(∑ i ∈ (divisors Γ cut).image cut, divWeight E i) ≤ x*Census.scale := by
  have hz : median < gateTime j₁ := q.time.trans hsTime
  let picks₀ := (pointsOnly Γ cut).image cut
  let picks₁ := curvePart (kids Δ cut)
  let t' := fun i => closeTime i₁ N C (seating N C i₁ i)
  let ω := fun i => if dim i = 0 then median else t' i
  have hs (v) (hv : v ∈ pointsOnly Γ cut) : cut v = stamp g w₀ v := by
    obtain ⟨h,h'⟩ := mem_filter.mp hv
    exact prime_eq_of_dim (q.has v h).prime (stamp_prime g w₀ v).ne_top (q.onMark v h)
      (by rw [h'];exact Nat.zero_le _)
  have hx (i) (hi : i ∈ picks₀) : Pick N C (gateTime j₁) i ∧ dim i = 0 ∧ TwoLight i := by
    obtain ⟨v,hv,rfl⟩ := mem_image.mp hi
    obtain ⟨h,h'⟩ := mem_filter.mp hv
    exact ⟨q.has v h,h',by rw [hs v hv];exact stamp_light ..⟩
  have hy (i) (hi : i ∈ picks₁) : Pick N C (gateTime j₁) i ∧ dim i = 1 ∧ TwoLight i ∧ Late N C (gateTime j₁) i 1 (t' i) := by
    have hv : i ∈ kids Δ cut := (mem_filter.mp hi).1
    obtain ⟨h₀,hd,hu,hc⟩ := q.kid hv
    have hb := (mem_filter.mp hi).2
    unfold rankKid at hb
    have hi₁ : dim i = 1 := by omega
    have hline : Line i := by
      rcases hc with hl|hl
      · exact hl.2
      have := hl.2.size
      omega
    have hl := (seated N C i₁ i).late h₀ q.time hsTime.le hu
    rw [hi₁] at hl
    exact ⟨h₀,hi₁,hline.light,hl⟩
  have pick (i) (hi : i ∈ picks₀ ∪ picks₁) : Pick N C (gateTime j₁) i ∧ dim i ≤ 1 ∧ TwoLight i ∧
      Late N C (gateTime j₁) i (dim i) (ω i) := by
    dsimp only [ω]
    rcases mem_union.mp hi with h|h
    · obtain ⟨hp,hd,hl⟩ := hx i h
      rw [ite_eq_left hd]
      exact ⟨hp,by omega,hl,hp.late hz (by omega)⟩
    obtain ⟨hp,hd,hl,ht⟩ := hy i h
    rw [hd,ite_eq_right (by decide : ¬(1:ℕ)=0)]
    exact ⟨hp,le_rfl,hl,ht⟩
  let divs := (divisors Γ cut).image cut
  have hv (i) (hi : i ∈ divs) : Pick N C (gateTime j₁) i ∧ dim i = 4 := by
    obtain ⟨v,hv,rfl⟩ := mem_image.mp hi
    obtain ⟨h,h'⟩ := mem_filter.mp hv
    exact ⟨q.has v h,h'⟩
  have ha (i) (hi : i ∈ picks₀ ∪ picks₁) : dim i ≠ 4 := by
    have := (pick i hi).2.1
    omega
  have hd : Disjoint (picks₀ ∪ picks₁) divs :=
    disjoint_left.mpr (fun i hi hj => ha i hi (hv i hj).2)
  have hh := blended_total (I₀:=(picks₀ ∪ picks₁) ∪ divs) (ω:=ω) ss hz hm hu
    (fun i hi => (mem_union.mp hi).elim (fun h => (pick i h).1) (fun h => (hv i h).1))
    (fun i hi hn => (pick i ((mem_union.mp hi).resolve_right (fun h => hn (hv i h).2))).2)
  have split_sum (u w : Ideal R → ℚ) :
      (∑ i ∈ (picks₀ ∪ picks₁) ∪ divs, if dim i = 4 then u i else w i) =
      (∑ i ∈ picks₀ ∪ picks₁, w i) + ∑ i ∈ divs, u i := by
    rw [sum_union hd]
    exact congrArg₂ (· + ·) (sum_congr rfl fun i hi => if_neg (ha i hi))
      (sum_congr rfl fun i hi => if_pos (hv i hi).2)
  rw [split_sum (fun _ => 0) (fun i => jointShare (gateTime j₁) E i (dim i) (ω i)),
    split_sum (divWeight E) (fun _ => 0),sum_const_zero,sum_const_zero,zero_add,add_zero] at hh
  have hx' : 0 < gateTime j₁ := lastAt_pos.trans (last_lt.trans (begin_lt.trans hz))
  have hn : 0 ≤ b₀ := le_trans (div_nonneg (mul_nonneg house_pos.le (pow_nonneg ss.scale.large.le _))
    (width5_pos hz (le_refl median) 0).le) hb₀
  have hb : b₀*((∑ i ∈ picks₀ ∪ picks₁, jointShare (gateTime j₁) E i (dim i) (ω i))+
        ((m₀-gateTime j₁)/m₀)*∑ i ∈ divs, divWeight E i) ≤ x*Census.scale := by
    apply le_of_mul_le_mul_right _ (show 0 < m₀-gateTime j₁+1673/10000*gateTime j₁ from
      add_pos (sub_pos.mpr hm) (by positivity))
    linarith only [hmax,mul_le_mul_of_nonneg_left hh hn]
  have hdis : Disjoint picks₀ picks₁ := by
    refine disjoint_left.mpr fun i hi hj => ?_
    have h := (hx i hi).2.1
    have h' := (hy i hj).2.1
    omega
  have hcard : picks₀.card = (pointsOnly Γ cut).card := by
    apply card_image_of_injOn
    intro i hi j hj he
    rw [hs i hi,hs j hj] at he
    exact stamp_inj g w₀ he
  rw [mul_add,mul_sum,←mul_assoc] at hb
  refine le_trans (add_le_add ?_ (mul_le_mul_of_nonneg_right hc
    (sum_nonneg (s:=divs) (fun i _ => show 0 ≤ divWeight E i from fiveCost_nn ss.scale.large)))) hb
  rw [sum_union hdis]
  refine add_le_add ?_ ?_
  · rw [← hcard,show (picks₀.card:ℚ) = ∑ _ ∈ picks₀, (1:ℚ) by simp]
    refine sum_le_sum fun i hi => ?_
    have hd := (hx i hi).2.1
    rw [show ω i = median by exact ite_eq_left hd,hd]
    exact joint_point ss.scale.large hz (hx i hi).1.prime hb₀
  unfold lineBill
  refine sum_le_sum fun i hi => ?_
  obtain ⟨_,hd,_,hl⟩ := hy i hi
  rw [show ω i = t' i by exact ite_eq_right (by omega),hd]
  exact joint_line ss.scale.large hz hb₁ hd hl.lower
end Iris71.Certificate.Corridor.Section
end
end
end AgMerge_RevisedMixed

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
variable {g J : Decoders} {w₀ : K} {Γ Δ : Finset K} {cut : K → Ideal R}
variable {A₀ : Finset (Ideal R)} {φ : Ideal R → R} {P : Ideal R}
variable {r : I → K} {B₁ V₁ : Polynomial K} {a : ℕ} {F : R}
local notation "unitC" => Atlas71.Physical.factor
local notation "whole" => AlgHom.id Ω R

variable {i₁ j₁ : Bin} {τ x m₀ b₀ : ℚ}
def badOwner (N : Net Ω (Fin 5)) (C : ℕ) (P : Ideal R) :=
  P ≠ ⊥ ∧ ¬ Parent P (isAxis P)
def drops (N : Net Ω (Fin 5)) (C : ℕ) (i₁ : Bin) (Γ : Finset K) (cut : K → Ideal R) :=
  Γ.filter fun z => badOwner N C (home N C i₁ cut z)
def failsLine (Γ : Finset K) (cut : K → Ideal R) :=
  Γ.filter fun z => dim (cut z) = 1 ∧ ¬Line (cut z)
def failsSurface (Γ : Finset K) (cut : K → Ideal R) :=
  Γ.filter fun z => dim (cut z) = 2 ∧ ¬Surface (cut z)
def keepOnly (N : Net Ω (Fin 5)) (C : ℕ) (i₁ : Bin) (Γ : Finset K) (cut : K → Ideal R) :=
  Γ.filter fun z => Usable N C i₁ (cut z)
def extra3 (P : Ideal R) : ℚ :=
  if OneLight P then 371882391 * area5 P 3 else 6700000 * area5 P 3

theorem Assignment.keep (sel : Assignment N C (gateTime j₁) g w₀ Γ cut)
    (hc : median < value i₁.stop) : Regular N C i₁ j₁ g w₀ Γ (keepOnly N C i₁ Γ cut) cut :=
  ⟨sel,hc,Finset.filter_subset ..,fun _ h => (mem_filter.mp h).2⟩
theorem Assignment.cover (sel : Assignment N C (gateTime j₁) g w₀ Γ cut) (i₁ : Bin) : (Γ.card:ℚ) ≤ (keepOnly N C i₁ Γ cut).card + (Section.divisors Γ cut).card +
    (drops N C i₁ Γ cut).card + (pointsOnly Γ cut).card +
    (failsLine Γ cut).card + ((failsSurface Γ cut).card:ℚ) := by
  have hc : Γ ⊆ keepOnly N C i₁ Γ cut ∪ (Section.divisors Γ cut ∪ (drops N C i₁ Γ cut ∪
      (pointsOnly Γ cut ∪ (failsLine Γ cut ∪ failsSurface Γ cut)))) := by
    intro z hz
    simp only [keepOnly,Section.divisors,drops,pointsOnly,failsLine,failsSurface,mem_union,mem_filter,hz,true_and]
    by_cases ht : dim (cut z) = 4
    · exact .inr (.inl ht)
    by_cases hb : badOwner N C (home N C i₁ cut z)
    · exact .inr (.inr (.inl hb))
    by_cases h₀ : dim (cut z) = 0
    · exact .inr (.inr (.inr (.inl h₀)))
    by_cases hl : dim (cut z) = 1 ∧ ¬Line (cut z)
    · exact .inr (.inr (.inr (.inr (.inl hl))))
    by_cases hs : dim (cut z) = 2 ∧ ¬Surface (cut z)
    · exact .inr (.inr (.inr (.inr (.inr hs))))
    have h₅ := (sel.has z hz).proper
    left
    refine ⟨by omega,by omega,?_,fun he => Classical.byContradiction fun h => hb ⟨he,h⟩⟩
    intro hd
    have hh : dim (cut z) = 1 ∨ dim (cut z) = 2 := by omega
    rcases hh with hh|hh
    · exact .inl ⟨by rw [rankKid,hh],Classical.byContradiction fun h => hl ⟨hh,h⟩⟩
    exact .inr ⟨by rw [rankKid,hh],Classical.byContradiction fun h => hs ⟨hh,h⟩⟩
  have hu := Finset.card_le_card hc
  have hv : Γ.card ≤ (keepOnly N C i₁ Γ cut).card + ((Section.divisors Γ cut).card +
      ((drops N C i₁ Γ cut).card + ((pointsOnly Γ cut).card +
      ((failsLine Γ cut).card + (failsSurface Γ cut).card)))) := by
    apply le_trans hu
    iterate 4
      apply le_trans (card_union_le _ _)
      apply Nat.add_le_add_left
    exact card_union_le _ _
  simp only [←add_assoc] at hv
  exact_mod_cast hv
theorem Assignment.quick_bill (sel : Assignment N C (gateTime j₁) g w₀ Γ cut)
    (ss : WindowSurvey N G C E rows) (hg : value i₁.stop ≤ gateTime j₁)
    (hd : ∀ P : Ideal R, Quick N C (gateTime j₁) (value i₁.stop) P → (¬∃ axis, Parent P axis) →
      ∀ Δ ⊆ Γ, On g w₀ P Δ → (Δ.card:ℚ) ≤ extra3 P)
    (hm : gateTime j₁ < m₀) (hu : m₀ < value M)
    {u w : ℚ} (hp : 0 ≤ u)
    (hq : 371882391 * (house*E) ≤ u*Census.scale*(gateTime j₁-value i₁.stop))
    (hr : 6700000 * (house*E^2) ≤ u*Census.scale*(gateTime j₁-value i₁.stop))
    (hc : w ≤ u*((m₀-gateTime j₁)/(m₀-value i₁.stop)))
    (hx : u*(1673/10000) ≤ x*(m₀-gateTime j₁+1673/10000*(gateTime j₁-value i₁.stop))) :
    ((drops N C i₁ Γ cut).card:ℚ) +
      w*Census.scale*(∑ i ∈ (Section.divisors Γ cut).image cut, divWeight E i) ≤ x*Census.scale := by
  let B₀ := drops N C i₁ Γ cut
  let R₀ := B₀.image (home N C i₁ cut)
  have hh (P) (hP : P ∈ R₀) : Quick N C (gateTime j₁) (value i₁.stop) P ∧ ¬∃ axis, Parent P axis := by
    obtain ⟨z,hz,rfl⟩ := mem_image.mp hP
    obtain ⟨hz,hne,hbad⟩ := mem_filter.mp hz
    have h₀ := seated N C i₁ (cut z)
    obtain ⟨hp,hd,hv⟩ := h₀.real hne
    refine ⟨⟨hp,hd,hv,?_⟩,?_⟩
    · intro J hj hJ he
      have h := (sel.has z hz).pure J hj (hJ.trans_le h₀.cover) (by omega)
      rw [he] at h
      exact h
    rintro ⟨axis,h⟩
    exact hbad (by rw [h.axis_eq];exact h)

  let V₀ := (Section.divisors Γ cut).image cut
  have hv (i) (hi : i ∈ V₀) : Pick N C (gateTime j₁) i ∧ dim i = 4 := by
    obtain ⟨v,hv,rfl⟩ := mem_image.mp hi
    obtain ⟨h,h'⟩ := mem_filter.mp hv
    exact ⟨sel.has v h,h'⟩
  have hh' := speed ss (by unfold value rat; positivity) hg hm hu (fun i hi => (hh i hi).1) hv
  have hs : 0 ≤ Census.scale := by norm_num [Census.scale]
  have he : u*Census.scale*((∑ i ∈ R₀, fiveCost (divLevel i) E i 3 * (gateTime j₁-value i₁.stop))+
      ((m₀-gateTime j₁)/(m₀-value i₁.stop))*∑ i ∈ V₀, divWeight E i) ≤ x*Census.scale := by
    apply le_of_mul_le_mul_right _ (show 0 < m₀-gateTime j₁+1673/10000*(gateTime j₁-value i₁.stop) from
      add_pos_of_pos_of_nonneg (sub_pos.mpr hm) (mul_nonneg (by norm_num) (sub_nonneg.mpr hg)))
    linarith only [mul_le_mul_of_nonneg_left hh' (mul_nonneg hp hs),mul_le_mul_of_nonneg_right hx hs]
  rw [mul_add,mul_sum] at he
  refine le_trans (add_le_add ?_ ?_) he
  swap
  ·
    rw [←mul_assoc]
    apply mul_le_mul_of_nonneg_right _ (sum_nonneg (s:=V₀) (fun _ _ => fiveCost_nn ss.scale.large))
    linarith only [mul_le_mul_of_nonneg_right hc hs]
  rw [← fiber_sum (I₀:=R₀) B₀ (home N C i₁ cut) (fun i hi => mem_image_of_mem _ hi)]
  refine le_trans (b:=∑ i ∈ R₀, extra3 i) (sum_le_sum ?_) (sum_le_sum ?_)
  ·
    intro P hP
    refine hd P (hh P hP).1 (hh P hP).2 _ ?_ ?_
    · exact fun _ hz => (mem_filter.mp (fiber_mem.mp hz).1).1
    intro z hz f hf
    obtain ⟨hz,he⟩ := fiber_mem.mp hz
    rw [←he] at hf
    exact sel.onMark z (mem_filter.mp hz).1 ((seated N C i₁ (cut z)).cover hf)
  let y := u*Census.scale
  intro i hi
  rw [fiveCost,div_mul_eq_mul_div (area5 i 3),mul_div_assoc' y]
  apply (le_div_iff₀ (mul_pos house_pos (pow_pos ss.scale.large _))).mpr
  have ha := area5_nn i 3

  have ht₁ := mul_le_mul_of_nonneg_left hq ha
  have ht₀ := mul_le_mul_of_nonneg_left hr ha
  by_cases hv' : OneLight i <;>
    norm_num [divLevel,hv',extra3,y] <;> linarith only [ht₁,ht₀]
end Iris71.Certificate.Corridor.Section
end
end
