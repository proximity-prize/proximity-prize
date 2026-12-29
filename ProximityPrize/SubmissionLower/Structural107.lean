import ProximityPrize.SubmissionLower.Switch107
import ProximityPrize.SubmissionLower.FlexibleHalt
set_option Elab.async false
set_option linter.all false
set_option autoImplicit false
set_option maxHeartbeats 3100000
set_option maxRecDepth 22000
set_option backward.isDefEq.respectTransparency false

noncomputable section
namespace Aster71.Swell

open Finset
open scoped Classical
variable {a b c d e h i j l m n p q r s t u v w : ℕ}

open MvPolynomial Module Koala73.Geometry Koala73.Loom
open Layers Raw Census Contact Banner Tests
open ProximityPrize.Benchmark Koala73.Protocol
open scoped Pointwise
local notation "Coord" => Fin 4
variable {k : Type} [Field k] {fam : Family} {ρ : K →+* k} {z : K}
  {R H : Form k} {D : Polynomial k} {S : Axis k} {δ γ : ℕ}
  {μ : I → ℕ} {J : Finset I} {P : Polynomial k}

variable {E Φ : Type} [Field E] [Field Φ] [Algebra E Φ]
  [Algebra (Polynomial k) E] [IsFractionRing (Polynomial k) E]
  [CharP k 2130706433] [CharP E 2130706433] [Infinite E]
  {φ : MvPolynomial Coord E →ₐ[E] Φ}
  {y : Polynomial Φ}

local notation "toE" => MvPolynomial.map (σ:=Coord) (algebraMap (Polynomial k) E)
local notation "jets" => fieldJet E ρ fam


open Clipped Bevel

open Aster71.Contact.Triple
open Aster71.Step14
open Aster71.Contact.Triple.LineEight
variable {f : Info} {x : Bevel.Window} {sheet : Aster71.Step14.Sheet}

theorem priceSeven14 (hb : 9≤b) (ht : b≤13) :
    565800000000000*firstCost (↑(b-1:ℕ)) 5 + discard b 7 ≤ (income b 7 : ℚ) := by
  have h : 565800000000000*180*(6*(b-1)*5^2)+Tests.fee b 7 b 7 ≤
      720*income b 7+565800000000000*180*(3*5^3) := by
    interval_cases b <;> decide +kernel
  have hh := graph_cleared h
  push_cast at hh
  unfold firstCost
  norm_num at hh ⊢
  exact hh

theorem smallSeven14 (g : Inlet ρ fam R E) (hh : PrimeCase fam jets R H)
    (hu : Raw.index H=7) (hb : 9≤H.totalDegree) (ht : H.totalDegree≤13)
    (he : Clipped.endWeight H≤1) (hd : pderiv 2 (pderiv 3 (toE H))=0) : False := by
  obtain ⟨table⟩ := g.table
  have he' : Clipped.endWeight (toE H)≤1 := (Clipped.base_top _).le.trans he
  have hf := hh.full.graph_countC_five table (hh.toAtom.short g.seed)
    (show Raw.index H=5+2 from hu) (show H.totalDegree-1≤17 by omega)
    (by decide) (by decide) he' hd (by omega) (by omega)
    (show firstCost (↑(H.totalDegree-1:ℕ)) 5 ≤ firstCost (↑(H.totalDegree-1:ℕ)) 5 from le_rfl)
  rw [hu] at hf
  apply hh.large.not_ge
  rw [hu]
  exact (Nat.cast_le (α:=ℚ)).mp (hf.trans (by simpa only [Nat.cast_ofNat] using priceSeven14 hb ht))

theorem priceGate14 (h : (u=5 ∧ b=15) ∨ (u=6 ∧ 2≤b ∧ b≤17) ∨ (u=7 ∧ 9≤b ∧ b≤17)) :
    floorCash u≤cash b u := by
  rcases h with ⟨rfl,rfl⟩|⟨rfl,hl,hr⟩|⟨rfl,hl,hr⟩
  · decide +kernel
  · interval_cases b <;> decide +kernel
  interval_cases b <;> decide +kernel

theorem Trace.routeQuad14 (τ : Trace ρ fam D S) (g : Inlet ρ fam R E)
    (hh : PrimeCase fam jets R H)
    (hgate : floorCash (Raw.index H) ≤ cash H.totalDegree (Raw.index H))
    (hu : Raw.index H≤7) (ht : Clipped.endWeight H=2)
    (hs : topSlope H=H.totalDegree+v)
    (hl : i≤ altitude (131071+D.natDegree) H) (hr : altitude (131071+D.natDegree) H<j)
    (hc : Ready14 H.totalDegree (Raw.index H) (Bevel.topPair H) 2 v i j) : False := by
  obtain ⟨gap,p,hm,_,_,hp,hc⟩ := hc.get g hh
  obtain rfl := hp rfl
  have hc := hc.resolve_right (by rintro ⟨h,_⟩; cases h)
  obtain ⟨sheet,x,h₁,h₂,hc⟩ := hc _ hl hr
  exact τ.quad14 g hh hgate hu ht rfl (pairHigh14 hu) hs hm hc h₁ h₂

theorem Trace.routeLin14 (τ : Trace ρ fam D S) (g : Inlet ρ fam R E)
    (hh : PrimeCase fam jets R H)
    (hgate : floorCash (Raw.index H) ≤ cash H.totalDegree (Raw.index H))
    (hu : Raw.index H=6) (ht : Clipped.endWeight H≤1)
    (hmix : pderiv 2 (pderiv 3 (toE H))≠0)
    (hs : topSlope H=H.totalDegree+v)
    (hl : i≤ altitude (131071+D.natDegree) H) (hr : altitude (131071+D.natDegree) H<j)
    (hc : Ready14 H.totalDegree (Raw.index H) (Bevel.topPair H) 1 v i j) : False := by
  obtain ⟨gap,p,hm,hE,hO,_,hc⟩ := hc.get g hh
  rcases hc with hc|⟨_,rfl,rfl,hf⟩
  case inr => exact τ.fork14 g hh hgate hu ht hmix hs hm (hO rfl).2 hl hr hf
  obtain ⟨sheet,x,h₁,h₂,hc⟩ := hc _ hl hr
  exact τ.lin14 g hh hgate hu ht hmix rfl hs hm hE hO hc h₁ h₂

theorem Trace.routePlain14 (τ : Trace ρ fam D S) (g : Inlet ρ fam R E)
    (hh : PrimeCase fam jets R H)
    (hgate : floorCash (Raw.index H) ≤ cash H.totalDegree (Raw.index H))
    (hcase : (Raw.index H=5 ∧ H.totalDegree=15) ∨ (Raw.index H=7 ∧ 14≤H.totalDegree ∧ H.totalDegree≤17))
    (ht : Clipped.endWeight H≤1)
    (hw : (Banner.width (toE H)=5 ∧ (Raw.index H=5 ∨ H.totalDegree≤14)) ∨
      (Banner.width (toE H)=6 ∧ Raw.index H=7))
    (hs : topSlope H=H.totalDegree+v)
    (hl : i≤ altitude (131071+D.natDegree) H) (hr : altitude (131071+D.natDegree) H<j)
    (hc : Ready14 H.totalDegree (Raw.index H) 3 0 v i j) : False := by
  cases hc with
  | fixed h =>
    obtain ⟨sheet,x,h₁,h₂,hc₁⟩ := h _ hl hr
    exact τ.plain14 g hh hgate hcase ht hw hs (Means.standard hh rfl) hc₁ h₁ h₂
  | pair h₁ h₂ =>
    by_cases hg : ∃ z ∈ fam.labels, eval (jets z) (toE H) ≠ 0
    · have hm1 : Means ρ fam E H (data14 H 3 0 1 0) :=
        ⟨by simpa [data14,Info.lane,Affine.lane,Affine.budget] using hh.large, fun _ => hg⟩
      obtain ⟨sheet,x,h₁',h₂',hc₁⟩ := h₁ _ hl hr
      exact τ.plain14 g hh hgate hcase ht hw hs hm1 hc₁ h₁' h₂'
    · have hv : 250219999999999999 < (hits fam jets H).card := by
        push Not at hg
        refine lt_of_lt_of_le (show 250219999999999999 < fam.labels.card by
          rw [←g.seed.count]; decide) (Finset.card_le_card ?_)
        intro z hz; exact mem_filter.mpr ⟨hz, hg z hz⟩
      have hm2 : Means ρ fam E H (data14 H 3 0 2 0) :=
        ⟨by simpa [data14,Info.lane,Affine.lane,Affine.budget] using hv, fun h => by cases h⟩
      obtain ⟨sheet,x,h₁',h₂',hc₁⟩ := h₂ _ hl hr
      exact τ.plain14 g hh hgate hcase ht hw hs hm2 hc₁ h₁' h₂'
  | both ht' => cases ht'
  | fork ht' => cases ht'
end Aster71.Swell
end
