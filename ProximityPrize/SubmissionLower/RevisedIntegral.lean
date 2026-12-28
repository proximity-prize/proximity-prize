import ProximityPrize.SubmissionLower.Sky060
set_option linter.all false
set_option Elab.async false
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
