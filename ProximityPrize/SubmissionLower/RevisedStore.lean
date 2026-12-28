import ProximityPrize.SubmissionLower.PriceAtlas7112
import ProximityPrize.SubmissionLower.RevisedMaps
set_option Elab.async false
set_option linter.all false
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
open Auction
variable {i j : Bin} {k f : ℕ} {L : Layers (value M)}
theorem quoted_at (hk : k ≤ 4) (hi : i ∈ Settlement.lane k) : Quoted k i := by
  interval_cases k
  · exact Auction.approved0 i hi
  · exact Auction.approved1 i hi
  · exact Auction.approved2 i hi
  · exact Auction.approved3 i hi
  · exact Auction.approved4 i hi

theorem Regular.quotes (q : Regular N C i j g w₀ Γ Δ cut)
    (s : Selection N G C E L f (Settlement.lane k) i j)
    (pick : Ideal R → Dual.Family)
    (p : QuotePanel) (hv : Verified p) (hi : p.sheet.law.hi = i.hi)
    (hf : p.sheet.rate = fees k i)
    (hs : ∀ P ∈ sponsors N C i Δ cut, p.Classified (registerRow N C i E Δ cut pick P)) :
    ∀ P ∈ sponsors N C i Δ cut, ∃ x : Quote,
      x.Applies (registerRow N C i E Δ cut pick P) ∧ 10000000000000000 ≤ x.score (fees k i) := by
  let row := registerRow N C i E Δ cut pick
  have positive (P) (hp : P ∈ sponsors N C i Δ cut) : 0 ≤ (row P).Q := by
    obtain ⟨x,hx,_⟩ := hv.covered (hs P hp)
    exact le_trans (mul_nonneg (Dual.val_nn _) hx.nonneg) hx.child
  intro P hp
  obtain ⟨x,hx,hc⟩ := hv.covered (hs P hp)
  unfold Auction.Sheet.earned at hc
  rw [hi,hf] at hc
  refine ⟨x.quote i.hi,hx.applies ?_,of_decide_eq_true hc⟩
  have hh : (row P).Q ≤ ∑ a ∈ sponsors N C i Δ cut, (row a).Q := single_le_sum positive hp
  exact hh.trans ((q.credit_total _ pick).le.trans (max_lt_iff.mp (q.children.both s)).1.le)
end Iris71.Certificate.Corridor.Section
end
end
