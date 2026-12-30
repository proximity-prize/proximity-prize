import ProximityPrize.SubmissionLower.SummitLedger7114
import ProximityPrize.SubmissionLower.SummitLots7114
set_option Elab.async false
set_option linter.all false
section
set_option autoImplicit false
set_option maxRecDepth 36000
set_option maxHeartbeats 36000000
namespace Iris71.Certificate.Corridor.Auction.Peak
open Finset Iris71.Dual Settlement
variable {ι : Type*} {I : Finset ι} {r : ι → Entry} {z : ι → ℚ} {s : Scheme}

theorem combined {upper n : ℕ} {x : ℚ}
    (hc : ∀ i ∈ I, (r i).N ≤ charge s (r i) (z i))
    (h₀ : 1 ≤ value s.main) (hx : 0 ≤ x)
    (hq : (∑ i ∈ I, (r i).Q)+x ≤ rat 200 upper)
    (hl : (∑ i ∈ I, (s.lots.map (fun a => collect a (row (r i) (z i) a.slot))).sum) ≤ budget n) :
    (∑ i ∈ I, (r i).N) + x ≤ budget (s.main*upper*500000 + n) := by
  have hu := sum_le_sum hc
  unfold charge at hu
  rw [sum_add_distrib,←mul_sum] at hu
  have hh := mul_le_mul_of_nonneg_left hq (show 0 ≤ value s.main from Dual.val_nn s.main)
  have he := mul_le_mul_of_nonneg_right h₀ hx
  have hy : value s.main * rat 200 upper + budget n = budget (s.main * upper * 500000 + n) := by
    unfold budget value rat;push_cast;ring
  rw [←hy]
  linarith only [hu,hh,he,hl]

theorem allMain : (bp0::peakLane).all (fun i => decide (100000000 ≤ (sale i).main)) = true := by
  decide +kernel

theorem weighted {i j : Bin} {card : ℕ} {x : ℚ}
    (hi : i ∈ bp0::peakLane)
    (hs : (mkFrame 11372577 15058 i j).safe (peakCost i))
    (hgrid : ∀ a ∈ (sale i).lots, a.Full I (fun v => row (r v) (z v) a.slot))
    (hrow : ∀ a ∈ I, ∃ x : Quote, Applies x (r a) (z a) ∧ 10000000000000000 ≤ score x (sale i))
    (hx : 0 ≤ x) (hq : (∑ a ∈ I, (r a).Q)+x ≤ rat 200 i.hi)
    (loss : (card:ℚ)/scale ≤ (∑ a ∈ I, (r a).N) + x + (mkFrame 11372577 15058 i j).bill) :
    card < 264940000000000000 := by
  have hv := List.all_eq_true.mp auctionOk i hi
  change legal (sale i) i.hi (peakCost i) = true at hv
  simp only [legal,Scheme.valid,Bool.and_eq_true,decide_eq_true_eq,List.all_eq_true] at hv
  have ok : ∀ a ∈ (sale i).lots, 0 < a.denom ∧ a.steps ≤ 150 :=
    fun a ha => ⟨hv.1.2 a ha,hv.2 a ha⟩
  have hc : ∀ a ∈ I, (r a).N ≤ charge (sale i) (r a) (z a) := by
    intro a ha
    obtain ⟨x,u,h⟩ := hrow a ha
    exact cover u ok h
  have spare : 100000000 ≤ (sale i).main :=
    of_decide_eq_true (List.all_eq_true.mp allMain i hi)
  have h₀ := (show (1:ℚ) ≤ value 100000000 by norm_num [value,rat]).trans (Dual.val_le.mpr spare)
  have hr : (∑ a ∈ I, (r a).N) + x ≤ budget (peakCost i) := by
    rw [← hv.1.1]
    exact combined hc h₀ hx hq (collect_all hgrid ok)
  obtain ⟨_,_,_,_,_,_,_,_,_,_,hb⟩ := hs
  apply (Nat.cast_lt (α:=ℚ)).mp
  push_cast
  unfold budget at hr
  unfold Settlement.scale at loss
  linarith only [hr,hb,loss]
end Iris71.Certificate.Corridor.Auction.Peak
end
