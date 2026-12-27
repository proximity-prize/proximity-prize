import ProximityPrize.SubmissionLower.TwiceCrossReverse
set_option Elab.async false
set_option linter.all false

namespace Twice
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 2500000
set_option maxRecDepth 18000
set_option backward.isDefEq.respectTransparency false

noncomputable section
namespace Iris71.Geo
open _root_.Twice.Atlas71 Atlas71.Multi _root_.Atlas71.Physical _root_.Twice.Atlas71.Physical Koala73.Geometry Finset Module
open scoped Classical
local instance shadowInf : Infinite (Generic 1) :=
  Infinite.of_injective _ (algebraMap Ω (Generic 1)).injective
variable {U V : System} {c f F : R} {r : ℚ} {d : ℕ → ℕ}

/-- The loss in first mixed degree for a factor that survives restriction of
the first seed. The normalization is chosen so the whole box has cost 88024. -/
def faceLoss (f : R) : ℚ :=
  3/4 * (staticFee slots f / spaceVolume) + (wt (seedF slots 1) f:ℚ)*88024/(4*277200)

theorem faceLoss_nn (f : R) : 0 ≤ faceLoss f :=
  add_nonneg (mul_nonneg (by norm_num) (div_nonneg (area_pos _ _) (by norm_num [spaceVolume])))
    (by positivity)

theorem faceLoss_mul (hc : c ≠ 0) (hf : f ≠ 0) :
    faceLoss (c*f) = faceLoss c + faceLoss f := by
  simp only [faceLoss,staticFee,area_formula,wt,
    sup_weight_mul_field _ (jetF_add slots) hc hf,
    sup_weight_mul_field _ (idxF_add slots) hc hf,
    sup_weight_mul_field _ (seedF_add slots 1) hc hf,Nat.cast_add]
  ring

theorem faceLoss_pow (hc : c ≠ 0) (n : ℕ) : faceLoss (c^n) = n*faceLoss c := by
  unfold faceLoss staticFee
  rw [area_formula,area_formula,wt_pow (jetF_add slots) hc,wt_pow (idxF_add slots) hc,
    wt_pow (seedF_add slots 1) hc]
  push_cast
  ring

theorem faceLoss_max (hf : f ∈ boxSpace slots Ω 88021 28892 limits) :
    faceLoss f ≤ 88024 - (3/4 * (jetArea 3 3 / spaceVolume) + 88024/(4*277200)) := by
  obtain ⟨h₁,h₂,h₃⟩ := (box_mem slots).mp hf
  have h₁' : (wt (jetF slots) f:ℚ) ≤ 88021 := by exact_mod_cast h₁
  have h₂' : (wt (idxF slots) f:ℚ) ≤ 28892 := by exact_mod_cast h₂
  have h₃' : (wt (seedF slots 1) f:ℚ) ≤ 277199 :=
    by exact_mod_cast (show wt (seedF slots 1) f ≤ 277199 from h₃ 1)
  norm_num [faceLoss,staticFee,area_formula,spaceVolume]
  linarith only [h₁',h₂',h₃']

theorem faceLoss_width (hc : c ≠ 0) (hpr : Primitive V)
    (hf : f ∈ V) (ht : Attains slots V f)
    (p : LayerData fourSlots (rest orderS limits)
      (liftSystem (Generic 1) (generic slotsS Ω) (multiple c V)) 4 r d) :
    ratio d 1 * 88024 = faceLoss f +
      (3/4 * (jetArea 3 3 / spaceVolume) + 88024/(4*277200)) := by
  obtain ⟨b,hb,hb',hbj,hbi,hbs⟩ := LayerData.first_width (n:=2) alignS hc hpr hf ht p
  have ht₄ := unit4 (E:=fourSlots) (rest orderS limits) hb
  have he : d 0 = spaceMass 4 (rest orderS limits) := p.volume
  have hi : orderS (.inl 0) = 1 := rfl
  have hl : rest orderS limits 0 = 277199 := rfl
  rw [hb',hbj,hbi,hbs 0,hi,hl,← he] at ht₄
  unfold Atlas71.Multi.normalized at ht₄
  rw [mul_div_right_comm] at ht₄
  unfold ratio
  rw [ht₄]
  simp only [faceLoss,staticFee,area_formula,Nat.cast_add]
  push_cast
  ring

theorem forced_width (hv : U ≤ boxSpace slots Ω 88021 28892 limits) (hF : F ≠ 0)
    (hd : ∀ f ∈ U, F ∣ f)
    (p : LayerData fourSlots (rest orderS limits)
      (liftSystem (Generic 1) (generic slotsS Ω) U) 4 r d) :
    p.four.r₁ * 88024 + faceLoss F ≤ 88024 := by
  have hn : U ≠ ⊥ := by
    intro hz
    have hh : liftSystem (Generic 1) (generic slotsS Ω) U = ⊥ := by simp [liftSystem,hz]
    apply p.pos
    rw [hh]
    exact bot_unique (enlarge_le (by intro f hf _ _;rw [Submodule.mem_bot] at hf;simp [hf]))
  have hV := discount_ne hn hd
  obtain ⟨c,hc,hdiv,hpr⟩ := split_content hV
  let V := discount (discount U F) c
  have hm : multiple (F*c) V = U := by
    rw [show multiple (F*c) V = multiple F (multiple c V) from by
      apply le_antisymm
      · rintro _ ⟨g,hg,rfl⟩
        exact ⟨c*g,⟨g,hg,rfl⟩,(mul_assoc F c g).symm⟩
      rintro _ ⟨_,⟨g,hg,rfl⟩,rfl⟩
      exact ⟨g,hg,mul_assoc F c g⟩]
    rw [show multiple c V = discount U F from multiple_discount _ hdiv,
      multiple_discount _ hd]
  have hsub : V ≤ boxSpace slots Ω 88021 28892 limits :=
    fun _ h => divide_box slots hc (divide_box slots hF (hv h))
  have := (box_good slots Ω 88021 28892 limits).2
  have : Module.Finite Ω V := Submodule.finiteDimensional_of_le hsub
  obtain ⟨⟨f,hf⟩,ht⟩ := (general_attain slots (show V ≠ ⊥ from discount_ne hV hdiv)).choose
  have hh := faceLoss_width (d:=d) (r:=r) (mul_ne_zero hF hc) hpr hf ht
    (by rw [hm];exact p)
  have hcf : F*(c*f) ∈ U := hf
  have hk := faceLoss_max (hv hcf)
  rw [faceLoss_mul hF (mul_ne_zero hc ht.1),faceLoss_mul hc ht.1] at hk
  change ratio d 1 * 88024 + faceLoss F ≤ 88024
  linarith only [hk,hh,faceLoss_nn c]

variable {N : Net Ω (Fin 5)} {C D : ℕ} {z k : ℚ}
local notation "unitC" => Atlas71.Physical.factor

/-- A common factor accumulating after time z forces an affine upper
bound on the first residual of each section. -/
def Shadow (N : Net Ω (Fin 5)) (C : ℕ) (z k : ℚ) : Prop :=
  ∀ {t : ℕ} {r : ℚ} {d : ℕ → ℕ}, t ≤ N.T →
  ∀ p : LayerData fourSlots (rest orderS limits)
    (liftSystem (Generic 1) (generic slotsS Ω) (N.V t)) 4 r d,
    p.four.r₁ ≤ 1 - k*((t:ℚ)/unitC C - z)

theorem shadow_of_force (hc : 0 < C) (hd : 0 < D) (hk : 0 ≤ k)
    (hcost : k*D ≤ faceLoss F*C)
    (hb : ∀ t, N.V t ≤ boxSpace slots Ω 88021 28892 limits)
    (hn : F ≠ 0) (hf : ∀ i ≤ N.T, ∀ j : ℕ,
      z*unitC C + (j:ℚ)*D < i → ∀ f ∈ N.V i, F^(j+1) ∣ f) :
    Shadow N C z k := by
  intro t r d ht p
  have hC : 0 < (C:ℚ) := by exact_mod_cast hc
  have hD : 0 < (D:ℚ) := by exact_mod_cast hd
  have hcu : 0 < unitC C := by unfold Atlas71.Physical.factor; positivity
  rcases le_or_gt ((t:ℚ)/unitC C) z with h|h
  · linarith only [p.four.bound,mul_nonpos_of_nonneg_of_nonpos hk (sub_nonpos.mpr h)]
  let y := ((t:ℚ)-z*unitC C)/D
  have hy : 0 < y := div_pos (sub_pos.mpr ((lt_div_iff₀ hcu).mp h)) hD
  obtain ⟨j,hj⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ceil_pos.mpr hy).ne'
  have hj₁ : (j:ℚ) < y := Nat.lt_ceil.mp (by rw [hj]; omega)
  have hj₂ := Nat.le_ceil y
  rw [hj,Nat.cast_succ] at hj₂
  have hlt : z*unitC C + (j:ℚ)*D < t := by
    linarith only [(lt_div_iff₀ hD).mp hj₁]
  have hh := forced_width (hb t) (pow_ne_zero (j+1) hn) (hf t ht j hlt) p
  rw [faceLoss_pow hn,Nat.cast_succ] at hh
  have hs := mul_le_mul_of_nonneg_left ((div_le_iff₀ hD).mp hj₂) hk
  have hs' := mul_le_mul_of_nonneg_left hcost (show 0 ≤ (j:ℚ)+1 by positivity)
  have he : ((t:ℚ)/unitC C)*unitC C = t := div_mul_cancel₀ _ hcu.ne'
  unfold Atlas71.Physical.factor at *
  apply le_of_mul_le_mul_right _ hC
  linarith only [mul_le_mul_of_nonneg_right hh hC.le,hs,hs',congrArg (fun a : ℚ => k*a) he]
end Iris71.Geo
end
end Twice
