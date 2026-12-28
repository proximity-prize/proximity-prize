import ProximityPrize.SubmissionLower.RevisedBroad
import ProximityPrize.SubmissionLower.RevisedLines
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
open Iris71.Geo Atlas71.Last
open MvPolynomial (degreeOf pderiv)
open scoped Classical
variable {N : Net Ω (Fin 5)} {G C M d b₁ : ℕ} {E z b t : ℚ} {rows : Layers (value M)}
variable {g : Decoders} {w₀ : K} {Γ Δ : Finset K} {cut : K → Ideal R}
variable {A₀ : Finset (Ideal R)} {φ : Ideal R → R} {P : Ideal R}
variable {r : I → K} {B₁ V₁ : Polynomial K} {a : ℕ} {F : R}
local notation "unitC" => Atlas71.Physical.factor
local notation "whole" => AlgHom.id Ω R

variable {τ : ℚ} {z₀ : K} {J : Ideal R}
variable {h : ℕ} {D : Settlement.Frame}
theorem still_static (hp : P.IsPrime) (hd : dim (jetIdeal P) = 2)
    (hz : On g w₀ P Γ) (hs : Γ ⊆ Δ) (hx : jetMass P < 11)
    (pk : Ruling.Tuned.Agreement g w₀ Δ h) (hn : 250220000000000000 = Δ.card) (ht : Span72 h) :
    (Γ.card:ℚ) ≤ Ruling.Tuned.trimRate 84024 * jetMass P ^ 3 := by
  obtain ⟨f,hf,he⟩ := prime_view hp jet_inj
    (show dim (jetIdeal P) + 1 = Fintype.card (Fin 3) by rw [hd,Fintype.card_fin])
  change Prime (fromJet f) at hf
  change jetIdeal P = Ideal.span {f} at he
  have hv : fromJet f ∈ P := by
    change f ∈ jetIdeal P
    rw [he];exact Ideal.mem_span_singleton_self _
  have hnz : f ≠ 0 := fun h => hf.ne_zero (by rw [h,map_zero])
  have hh : jetMass P = staticFee slots (fromJet f) := by
    rw [jetMass,deg,hd,he,List.replicate_succ,List.replicate_one,jet_area_eq hnz];ring
  rw [hh] at hx ⊢
  exact Ruling.Tuned.static_tuned pk hn ht hf (fixed_jet f) hx hs (fun z h => hz z h _ hv)

theorem defective (hp : P.IsPrime) (hd : dim P = 2) (hm : ¬ TwoLight P)
    (hj : dim (jetIdeal P) = 2)
    (hz : On g w₀ P Γ) (hs : Γ ⊆ Δ)
    (pk : Ruling.Tuned.Agreement g w₀ Δ h) (hn : 250220000000000000 = Δ.card) (ht : Span72 h)
    (h₁ : area5 P 2 ≤ D.surfaces) (h₂ : D.surfaces < 11*Settlement.p) :
    (Γ.card:ℚ) ≤ D.rate * area5 P 2 := by
  have hm' := jet_cost hp hm (hd.trans hj.symm)
  rw [hd] at hm'
  have hx := jetMass_nn P
  have hp₀ : 0 < Settlement.p := by norm_num [Settlement.p]
  have he : jetMass P ≤ D.surfaces/Settlement.p := by
    apply (le_div_iff₀ hp₀).mpr
    rw [mul_comm]
    exact hm'.trans h₁
  have hy : jetMass P < 11 := he.trans_lt ((div_lt_iff₀ hp₀).mpr h₂)
  have hv := still_static hp hj hz hs hy pk hn ht
  have hb := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hx he 2) hx
  rw [←pow_succ] at hb
  have hr : 155/100000*(D.surfaces/Settlement.p)^2*Settlement.scale/Settlement.p ≤ D.rate :=
    le_max_right _ _
  have hc : Ruling.Tuned.trimRate 84024 ≤ 155/100000*Settlement.scale := by
    norm_num [Ruling.Tuned.trimRate,Dual.V,Settlement.scale]
  calc
    _ ≤ _ := hv
    _ ≤ _ := mul_le_mul_of_nonneg_right hc (pow_nonneg hx 3)
    _ ≤ _ := mul_le_mul_of_nonneg_left hb (by norm_num [Settlement.scale] : (0:ℚ) ≤ 155/100000*Settlement.scale)
    _ = (155/100000*(D.surfaces/Settlement.p)^2*Settlement.scale/Settlement.p)*(Settlement.p*jetMass P) := by field_simp
    _ ≤ _ := mul_le_mul hr hm' (mul_nonneg hp₀.le hx)
      ((show (0:ℚ) ≤ 14175 by norm_num).trans (le_max_left _ _))

def includeSide (P : Ideal R) : Prop := Nonconstant P 3 ∧ Nonconstant P 4 ∧ OneLight P
def bothFees (J : Ideal R) := 14860000000 * edgeCost S J 1 + 29300000 * edgeCost T J 1
def budgetSide (D : Settlement.Frame) (J : Ideal R) :=
  D.rate * area5 J 2 + if includeSide J then bothFees J else 0

theorem surplus (hp : P.IsPrime) (hd : dim P = 2)
    (pk : Ruling.Tuned.Agreement g w₀ Δ h) (ht : Span72 h) (hn : 250220000000000000 = Δ.card)
    (hs : Γ ⊆ Δ) (hz : On g w₀ P Γ) (hb : ¬ Surface P)
    (ha : area5 P 2 ≤ D.surfaces) (hc : D.surfaces < 11*Settlement.p)
    (h₅ : includeSide P → edgeCost S P 1 ≤ 2813875)
    (h₆ : includeSide P → edgeCost T P 1 ≤ 31717083) :
    (Γ.card:ℚ) ≤ budgetSide D P := by
  have h₀ := area5_floor hp hd
  have h₃' := area5_nn P 2
  have ht' := edge_nn (d:=1) T_good hd
  have hs' := edge_nn (d:=1) S_good hd
  have h₁ : D.rate * area5 P 2 ≤ budgetSide D P := by
    apply le_add_of_nonneg_right
    split
    · unfold bothFees; positivity
    exact le_rfl
  have h₄' : 14175 * area5 P 2 ≤ D.rate * area5 P 2 := mul_le_mul_of_nonneg_right (le_max_left _ _) h₃'
  have h₂ : 1 ≤ budgetSide D P := by norm_num at h₀; linarith only [h₀,h₁,h₄']
  rcases Γ.eq_empty_or_nonempty with rfl|⟨z,hz'⟩
  · exact le_trans (by simp) h₂
  by_cases hv : Nonconstant P 0
  case neg => exact (fixed_at_zero hz hv pk hs).trans h₂
  by_cases h₃ : Nonconstant P 3
  case neg => exact (single_s hz h₃).trans h₂
  by_cases h₄ : Nonconstant P 4
  case neg => exact (single_t hz h₄).trans h₂
  have hh₀ : P ≤ stamp g w₀ z := fun _ h => hz z hz' _ h
  have he := jet_low_dim hp hv hh₀
  have hj := (jet_dimension hp).1.trans hd.le
  by_cases hh : TwoLight P
  · have hi : includeSide P := ⟨h₃,h₄,two_one hh⟩
    have h₇ : seedIdeal P ≠ ⊥ := fun h => hb ⟨hp,hd,h,hv,hh⟩
    have hf : pEquation ∉ P := by
      intro he
      have hx := (graph_minimum (d:=1) hp hd h₃ he hh₀).trans (h₆ hi)
      norm_num [p7000] at hx
    have hu := edge_charge (d:=1) hp hd h₇ hf hz
    rw [budgetSide,if_pos hi,bothFees]
    norm_num [p7000] at hu
    linarith only [hu,ht',hs',h₄',h₃']
  by_cases hf : dim (jetIdeal P) = 2
  · exact (defective hp hd hh hf hz hs pk hn ht ha hc).trans h₁
  have h₈ : dim (jetIdeal P) = 1 := by omega
  by_cases hL : OneLight P
  case neg =>
    have hy := seed_price (n:=p7000) hp (by rw [hd,h₈]) (.inr ⟨rfl,hL⟩)
    rw [hd] at hy
    norm_num [p7000,Settlement.B] at hy
    norm_num [Settlement.p] at hc
    have ht' := jet_count pk ht.high hs hp h₈ hz (by linarith only [ha,hc,hy])
    linarith only [hy,ht',h₄',h₁,h₃']
  have hi : includeSide P := ⟨h₃,h₄,hL⟩
  rw [budgetSide,if_pos hi,bothFees]
  by_cases hI : dim (removeOne 3 P) = 2
  · have hv' := trace_forward hp hd h₈ hI
    have hu := jet_count_four pk ht.high hs hp h₈ hz (hv'.trans ((h₅ hi).trans (by norm_num)))
    linarith only [hu,h₄',h₃',hv',ht',hs']
  have hu := broad_fee pk ht.high hs hp hd h₈ hI hz (h₆ hi)
  linarith only [hu,h₄',h₃']
end Iris71.Certificate.Corridor.Section
end
end
