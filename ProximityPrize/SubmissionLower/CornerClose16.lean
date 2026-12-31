import ProximityPrize.SubmissionLower.CornerExit7117
import ProximityPrize.SubmissionLower.CornerAssembly16

set_option Elab.async false
set_option linter.all false
set_option autoImplicit false
set_option maxRecDepth 36000
set_option maxHeartbeats 36000000
set_option backward.isDefEq.respectTransparency false
namespace Iris71.Certificate.Corridor.Auction.Peak
open Finset Settlement Iris71.Dual
variable {ι : Type} {I : Finset ι} {r : ι → Dual.Entry} {z : ι → ℚ}

theorem weightedCorner {i j : Bin} {card : ℕ} {x : ℚ}
    (sale : Scheme)
    (legalSale : ∃ cost, legal sale i.hi cost = true ∧ cost ≤ cornerCost i)
    (spare : 100000000 ≤ sale.main)
    (hs : (mkFrame 11130545 14977 i j).safeFor (tightCorner i) (cornerCost i))
    (hgrid : ∀ a ∈ sale.lots, a.Full I (fun v => row (r v) (z v) a.slot))
    (hrow : ∀ a ∈ I, ∃ x : Quote, Applies x (r a) (z a) ∧ 10000000000000000 ≤ score x sale)
    (hx : 0 ≤ x) (hq : (∑ a ∈ I, (r a).Q)+x ≤ rat 200 i.hi)
    (he : (card:ℚ)/scale ≤ (∑ a ∈ I, (r a).N) + x + (mkFrame 11130545 14977 i j).billFor (tightCorner i)) :
    card < 264940000000000000 := by
  obtain ⟨cost,hv,le⟩ := legalSale
  simp only [legal,Scheme.valid,Bool.and_eq_true,decide_eq_true_eq,List.all_eq_true] at hv
  have ok : ∀ a ∈ sale.lots, 0 < a.denom ∧ a.steps ≤ 150 :=
    fun a ha => ⟨hv.1.2 a ha,hv.2 a ha⟩
  have hc : ∀ a ∈ I, (r a).N ≤ charge sale (r a) (z a) := by
    intro a ha
    obtain ⟨x,u,h⟩ := hrow a ha
    exact cover u ok h
  have h₀ := (show (1:ℚ) ≤ value 100000000 by norm_num [value,rat]).trans (Dual.val_le.mpr spare)
  have hu (y : ℕ) := combined (n:=y) hc h₀ hx hq
  apply (Nat.cast_lt (α:=ℚ)).mp
  push_cast
  have hb := hs.2
  have hr : (∑ a ∈ I, (r a).N) + x ≤ budget cost := by
    rw [← hv.1.1]
    exact hu _ (collect_all hgrid ok)
  unfold budget at hr
  unfold Settlement.scale at he
  have hle : (cost:ℚ) ≤ cornerCost i := by exact_mod_cast le
  linarith only [hr,hb,he,hle]
end Iris71.Certificate.Corridor.Auction.Peak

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
open Settlement Auction
variable {i j : Bin} {h e f k : ℕ} {L : Layers (value M)}


theorem CornerReport.bound {tab : Layers (value 11130545)}
    (r : CornerReport N C tab i Γ cut) (sel : Assignment N C (gateTime j) g w₀ Γ cut)
    (s : Selection N G C (14977/1000) tab 3000000 (cb0::cornerLane) i j)
    (hs : (mkFrame 11130545 14977 i j).safeFor (tightCorner i) (cornerCost i))
    (u : Ruling.Tuned.Agreement g w₀ Γ h) (hh : Span72 h) (hn : 264940000000000000 = Γ.card)
    (narrow : NarrowWhen (tightCorner i) N C j) : False := by
  have ht : median < value i.stop := lt_of_eq_of_lt
    (show median=mid by norm_num [median,mid,value,rat]) hs.1.2.2.1
  have keep := sel.keep ht
  have reg : Regular N C i j g w₀ Γ r.kept cut :=
    ⟨sel,ht,r.sub.trans keep.sub,fun z hz => keep.ok z (r.sub hz)⟩
  obtain ⟨hx,hq⟩ := reg.net_credit s
  rw [←reg.credit_total _ r.pick] at hq
  apply hn.le.not_gt
  refine Peak.weightedCorner (r:=registerRow N C i (14977/1000) r.kept cut r.pick)
    (z:=r.z) r.sale r.sale_ok r.main_ok hs r.grid r.quotes hx hq.le ?_
  exact sel.balanceConditional s hs.1 corner_screen u hh hn r.debit
    (by norm_num [Frame.fixedCharge,mkFrame]) narrow

end Iris71.Certificate.Corridor.Section
end

noncomputable section
namespace Atlas71.Physical.Mixed.Numeric
open Atlas71.Multi Iris71 Iris71.Geo Iris71.Geo.Radial.Quintic
open Iris71.Certificate.Corridor Iris71.Certificate.Corridor.Auction
open Iris71.Certificate.Corridor.Section
open Koala73.Protocol Koala73.Slices Koala73.Slices.Orbit
open scoped Classical

theorem rejectChosen7117 : ¬ ChosenCorner7117 := by
  rintro ⟨g,w,t,h,m,u,hn,hl,ht,hs,hm,h5,h6,lift,c,N,tab,i,j,sel,safe,bands,narrow,hits⟩
  obtain ⟨cut,chosen⟩ := chooseCut (c*1000) (gateTime j) hits
  obtain ⟨ledger⟩ := corner_report u hn hl ht hs hm h5 h6 lift sel safe.1 bands hits cut chosen
  exact ledger.bound chosen sel safe u ⟨by omega,by omega⟩ hn narrow

theorem no_corner16 : ¬ Corner7116 := fun h => rejectChosen7117 (corner16_chosen h)
theorem no_top7117 : ¬ RidgeTop7117 := fun h => rejectChosen7117 (top17_chosen h)

end Atlas71.Physical.Mixed.Numeric
end
