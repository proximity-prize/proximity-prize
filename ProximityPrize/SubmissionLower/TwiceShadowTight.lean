import ProximityPrize.SubmissionLower.TwiceSky056
import ProximityPrize.SubmissionLower.TwiceShadowCap
set_option linter.all false
set_option Elab.async false

namespace Twice
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 2500000
set_option maxRecDepth 18000
set_option backward.isDefEq.respectTransparency false

noncomputable section
namespace Iris71.Geo.DivisorBox
open _root_.Twice.Atlas71 Atlas71.Multi _root_.Atlas71.Physical _root_.Twice.Atlas71.Physical Koala73.Geometry Finset Module
open ProximityPrize.Benchmark Koala73.Protocol Koala73.Slices Koala73.Slices.Orbit
open Koala6971.Order2 (Source2)
open scoped Classical
variable {G C h a₀ b₀ : ℕ} {N : Net Ω (Fin 5)} {F : R}
variable {t z μ : ℚ} {rows : Layers μ}
variable {g : Decoders} {w₀ : K} {Γ : Finset K} {U₁ : Submodule K1_14.L Source2}
local notation "unitC" => Atlas71.Physical.factor

/-- Scalar equations require only the weaker value estimate. The quartic
case retains the seed restrictions of the original certificate. -/
structure LightLaw (F : R) (loose : Bool) : Prop where
  x : wt (jetF slots) F ≤ 9
  y : wt (idxF slots) F ≤ 1
  a : wt (seedF slots 0) F ≤ 35000
  b : wt (seedF slots 1) F ≤ 34
  cubic : 0 < wt (idxF slots) F → wt (seedF slots 1) F ≤ 30
  rate : 0 < wt (idxF slots) F → wt (jetF slots) F ≤ 3 ∨
    (wt (jetF slots) F ≤ 5 ∧ wt (seedF slots 1) F ≤ (if loose then 7 else 5) ∧
      wt (seedF slots 0) F ≤ 325 ∧ (4 < wt (jetF slots) F → wt (seedF slots 1) F = 0))

structure PricedFactors (N : Net Ω (Fin 5)) (t : ℚ) (G C : ℕ) (loose : Bool) : Prop where
  weights : Weigh N G C
  rich : ∃ i ≤ N.T, t < (i:ℚ) ∧ ∃ f ∈ N.V i, f ≠ 0 ∧ SmallFactor f
  cheap_static : ∀ {F}, Force N t G F → staticFee slots F < 93/10
  moving : ∀ {F}, Force N t C F → LightLaw F loose

theorem Tight.priced (h : Tight N t G C) : PricedFactors N t G C true := by
  refine ⟨h.weights,h.rich,fun {_} hf => h.cheap_static hf,?_⟩
  intro f hf
  obtain ⟨hx,hy,ha,hb,hr⟩ := h.moving hf
  exact ⟨by omega,hy,ha,by omega,fun _ => hb,hr⟩

theorem lightLaw_of_faceLoss (hf : faceLoss F < 256/100)
    (ha : wt (seedF slots 0) F ≤ 35000) : LightLaw F false := by
  norm_num [faceLoss,staticFee,area_formula,spaceVolume] at hf
  have h₁ := Nat.cast_nonneg (α:=ℚ) (wt (jetF slots) F)
  have h₂ := Nat.cast_nonneg (α:=ℚ) (wt (idxF slots) F)
  have h₃ := Nat.cast_nonneg (α:=ℚ) (wt (seedF slots 1) F)
  refine ⟨?_,?_,ha,?_,?_,?_⟩
  · suffices (wt (jetF slots) F:ℚ) < 10 from by
      have : wt (jetF slots) F < 10 := by exact_mod_cast this
      omega
    linarith only [hf,h₂,h₃]
  · suffices (wt (idxF slots) F:ℚ) < 2 from by
      have : wt (idxF slots) F < 2 := by exact_mod_cast this
      omega
    linarith only [hf,h₁,h₃]
  · suffices (wt (seedF slots 1) F:ℚ) < 35 from by
      have : wt (seedF slots 1) F < 35 := by exact_mod_cast this
      omega
    linarith only [hf,h₁,h₂]
  · intro hy
    have hy' : (1:ℚ) ≤ wt (idxF slots) F := by exact_mod_cast hy
    suffices (wt (seedF slots 1) F:ℚ) < 31 from by
      have : wt (seedF slots 1) F < 31 := by exact_mod_cast this
      omega
    linarith only [hf,h₁,hy']
  intro hy
  have hy' : (1:ℚ) ≤ wt (idxF slots) F := by exact_mod_cast hy
  left
  suffices (wt (jetF slots) F:ℚ) < 4 from by
    have : wt (jetF slots) F < 4 := by exact_mod_cast this
    omega
  linarith only [hf,hy',h₃]

theorem high_or_shadow (s₀ : Supply g w₀ Γ h U₁) (sc : Scale h a₀ b₀)
    (sa : Pattern U₁ h rows) (hm : z + 1/100 ≤ μ) (hw : a₀ ≤ 18*b₀) :
    PricedFactors (sc.net g w₀ Γ) (z*unitC (3*(h-19)*b₀)) (3*(h-19)*a₀) (3*(h-19)*b₀) false ∨
      Shadow (sc.net g w₀ Γ) (3*(h-19)*b₀) z (256/100) := by
  let L := sc.net g w₀ Γ
  have hh : 0 < h-19 := by have := sc.low;omega
  have hb := sc.pos
  have ha := hb.trans sc.heavy
  have hC : 0 < 3*(h-19)*b₀ := by positivity
  have hG : 0 < 3*(h-19)*a₀ := by positivity
  have hcu : 0 < unitC (3*(h-19)*b₀) := sc.factor_pos
  have hl : rows.Width (strip 1 0) (L.top ⊥/unitC (3*(h-19)*b₀)) := by
    refine ⟨div_nonneg (Nat.cast_nonneg _) hcu.le,?_⟩
    intro i hi hr
    rw [strip,Nat.cast_zero,zero_div,sa.rank,levelRank] at hr
    rw [← sc.level sa i]
    apply div_le_div_of_nonneg_right _ hcu.le
    apply Nat.cast_le.mpr
    by_contra! hsmall
    rw [sa.num] at hi
    have he : L.V (b₀*(i+1)) = ⊥ :=
      bot_unique fun _ hf => by
        have h := L.vanish (Nat.mul_le_mul_left b₀ hi) hsmall hf
        rw [Submodule.mem_bot];exact h
    have hrank : drop U₁ h i ≤ finrank Ω (L.V (b₀*(i+1))) := s₀.rank_at sc hi
    rw [he,finrank_bot] at hrank
    rw [Nat.eq_zero_of_le_zero hrank,Nat.cast_zero,mul_zero,zero_div] at hr
    exact lt_irrefl _ hr
  have bound : μ ≤ L.top ⊥/unitC (3*(h-19)*b₀) := by
    simpa using rows.integrate (N:=1) (by decide) (x:=fun _ => L.top ⊥/unitC (3*(h-19)*b₀))
      (fun i hi => by have : i=0 := by omega
                      subst i;exact hl)
  obtain ⟨f,hf,hn⟩ := L.attain (show (⊥ : Ideal R) ≠ ⊤ from bot_ne_top)
  have htop := (le_div_iff₀ hcu).mp (hm.trans bound)
  have ht : z*unitC (3*(h-19)*b₀) + (103:ℚ)*(3*(h-19)*b₀:ℕ) < L.top ⊥ := by
    unfold Atlas71.Physical.factor at *
    linarith only [htop,Nat.cast_pos (α:=ℚ) |>.mpr hC]
  have htop' : z*unitC (3*(h-19)*b₀) < L.top ⊥ := by
    linarith only [ht,Nat.cast_pos (α:=ℚ) |>.mpr hC]
  have hbox : SmallFactor f := sc.box _ _ _ _ hf
  apply or_iff_not_imp_right.mpr
  intro hno
  refine ⟨sc.weigh _ _ _,⟨L.top ⊥,L.top_le _,htop',f,hf,by simpa using hn,hbox⟩,?_,?_⟩
  · intro H hH
    have hcost : faceLoss H * (3*(h-19)*b₀:ℕ) < (256/100:ℚ)*(3*(h-19)*a₀:ℕ) :=
      lt_of_not_ge (fun hc => hno (shadow_of_force hC hG (by norm_num) hc
        (fun j => sc.box _ _ _ j) hH.1 hH.2))
    have hG' : (3*(h-19)*a₀:ℕ) ≤ 18*(3*(h-19)*b₀:ℕ) := by
      linarith only [Nat.mul_le_mul_left (3*(h-19)) hw]
    have hle : (↑(3*(h-19)*a₀:ℕ):ℚ) ≤ 18*(3*(h-19)*b₀:ℕ) := by exact_mod_cast hG'
    have ht' : faceLoss H < 256/100*18 := by
      apply lt_of_mul_lt_mul_right _ (Nat.cast_nonneg (3*(h-19)*b₀))
      linarith only [hcost,hle]
    norm_num [faceLoss,spaceVolume] at ht'
    linarith only [ht',Nat.cast_nonneg (α:=ℚ) (wt (seedF slots 1) H)]
  intro H hH
  have hcost : faceLoss H * (3*(h-19)*b₀:ℕ) < (256/100:ℚ)*(3*(h-19)*b₀:ℕ) :=
    lt_of_not_ge (fun hc => hno (shadow_of_force hC hC (by norm_num) hc
      (fun j => sc.box _ _ _ j) hH.1 hH.2))
  apply lightLaw_of_faceLoss (lt_of_mul_lt_mul_right hcost (Nat.cast_nonneg _))
  have hd := hH.2 _ (L.top_le ⊥) 103 ht _ hf
  have hx := ((box_mem slots).mp (factorBox hd (show f ≠ 0 by simpa using hn) hbox)).2.2 0
  rw [wt_pow (seedF_add slots 0) hH.1] at hx
  change _ ≤ 3611999 at hx
  omega
end Iris71.Geo.DivisorBox
end
end Twice
