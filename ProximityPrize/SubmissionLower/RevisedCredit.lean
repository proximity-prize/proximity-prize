import ProximityPrize.SubmissionLower.PriceAtlas7112
import ProximityPrize.SubmissionLower.RevisedRetain
import ProximityPrize.SubmissionLower.RevisedScreen

section PackRevisedStore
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
end PackRevisedStore

section PackRevisedCredit
set_option Elab.async false
set_option linter.all false
set_option autoImplicit false
section
set_option maxHeartbeats 3400000
set_option maxRecDepth 35000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Iris71.Certificate.Corridor.Auction
open Finset Settlement Iris71.Dual
open scoped Classical
variable {ι : Type} {I : Finset ι} {r : ι → Dual.Entry} {s : Scheme}

def spare (k : ℕ) := (lane k).all fun i => decide (100000000 ≤ (fees k i).main)
theorem spare_value {k : ℕ} (hk : k ≤ 4) {i : Bin} (hi : i ∈ lane k) : 1 ≤ value (fees k i).main := by
  have h : spare k = true := by interval_cases k <;> decide +kernel
  have hv : 100000000 ≤ (fees k i).main := of_decide_eq_true (List.all_eq_true.mp h i hi)
  exact (show (1:ℚ) ≤ value 100000000 by norm_num [value,rat]).trans (Dual.val_le.mpr hv)

theorem combined {upper : ℕ} {x : ℚ} {y : ℕ} (hc : s.Covers I r)
    (h₀ : 1 ≤ value s.main) (hx : 0 ≤ x)
    (hq : (∑ i ∈ I, (r i).Q)+x ≤ rat 200 upper)
    (hl : (∑ i ∈ I, (s.lots.map (fun a => a.collect (r i))).sum) ≤ budget y) :
    (∑ i ∈ I, (r i).N) + x ≤ budget (s.main * upper * 500000 + y) := by
  have hu := sum_le_sum hc.2
  unfold Scheme.charge at hu
  rw [sum_add_distrib,←mul_sum] at hu
  have hh := mul_le_mul_of_nonneg_left hq (show 0 ≤ value s.main from Dual.val_nn s.main)
  have he := mul_le_mul_of_nonneg_right h₀ hx
  have hy : value s.main * rat 200 upper + budget y = budget (s.main * upper * 500000 + y) := by
    unfold budget value rat;push_cast;ring
  rw [←hy]
  linarith only [hu,hh,he,hl]

theorem weighted {k M e : ℕ} {i j : Bin} {card : ℕ} {x : ℚ}
    (hk : k ≤ 4) (hi : i ∈ lane k) (hj : j ∈ lane k) (hadj : i=j ∨ i.hi=j.lo)
    (hs : (mkFrame M e i j).safe (price k i)) (ok : testWindow k M e = true)
    (hc : (fees k i).Covers I r)
    (hx : 0 ≤ x) (hq : (∑ a ∈ I, (r a).Q)+x ≤ rat 200 i.hi)
    (loss : (card:ℚ)/scale ≤ (∑ a ∈ I, (r a).N) + x + (mkFrame M e i j).bill ∨
      ((card:ℚ)/scale ≤ (∑ a ∈ I, (r a).N) + x + wide (mkFrame M e i j)) ∧
      (∀ b ∈ (fees k i).lots, b.Trim (group k i) I r)) :
    card < 264940000000000000 := by
  have hv := verified k hk i hi
  simp only [Scheme.valid,Bool.and_eq_true,decide_eq_true_eq,List.all_eq_true] at hv
  have hu (y : ℕ) := combined (y:=y) hc (spare_value hk hi) hx hq
  apply (Nat.cast_lt (α:=ℚ)).mp
  push_cast
  rcases loss with he|⟨he,ht⟩
  · obtain ⟨_,_,_,_,_,_,_,_,_,_,hb⟩ := hs
    have hr : (∑ a ∈ I, (r a).N) + x ≤ budget (price k i) := by
      rw [← hv.1]
      exact hu _ (Scheme.total_lots hc.1 hv.2)
    unfold budget at hr
    unfold Settlement.scale at he
    linarith only [hr,hb,he]
  have hw := adjust_of_test ok hi hj hadj
  have hr : (∑ a ∈ I, (r a).N) + x ≤ budget ((fees k i).thin (group k i) i.hi) :=
    hu _ (lots_trim hc.1 hv.2 ht)
  unfold adjust at hw
  unfold Settlement.scale at he
  linarith only [hr,he,hw]
end Iris71.Certificate.Corridor.Auction
end
end
end PackRevisedCredit
