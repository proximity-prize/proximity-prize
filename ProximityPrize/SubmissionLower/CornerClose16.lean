import ProximityPrize.SubmissionLower.CornerRedeem16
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

theorem mainCorner : (cb0::cornerLane).all (fun i => decide (100000000 ≤ (saleCorner i).main)) = true := by
  decide +kernel

theorem weightedCorner {i j : Bin} {card : ℕ} {x : ℚ}
    (hi : i ∈ cb0::cornerLane)
    (hs : (mkFrame 11360328 14974 i j).safe (cornerCost i))
    (hgrid : ∀ a ∈ (saleCorner i).lots, a.Full I (fun v => row (r v) (z v) a.slot))
    (hrow : ∀ a ∈ I, ∃ x : Quote, Applies x (r a) (z a) ∧ 10000000000000000 ≤ score x (saleCorner i))
    (hx : 0 ≤ x) (hq : (∑ a ∈ I, (r a).Q)+x ≤ rat 200 i.hi)
    (he : (card:ℚ)/scale ≤ (∑ a ∈ I, (r a).N) + x + (mkFrame 11360328 14974 i j).bill) :
    card < 264940000000000000 := by
  have hv := List.all_eq_true.mp auctionOkCorner i hi
  change legal (saleCorner i) i.hi (cornerCost i) = true at hv
  simp only [legal,Scheme.valid,Bool.and_eq_true,decide_eq_true_eq,List.all_eq_true] at hv
  have ok : ∀ a ∈ (saleCorner i).lots, 0 < a.denom ∧ a.steps ≤ 150 :=
    fun a ha => ⟨hv.1.2 a ha,hv.2 a ha⟩
  have hc : ∀ a ∈ I, (r a).N ≤ charge (saleCorner i) (r a) (z a) := by
    intro a ha
    obtain ⟨x,u,h⟩ := hrow a ha
    exact cover u ok h
  have spare := of_decide_eq_true (List.all_eq_true.mp mainCorner i hi)
  have h₀ := (show (1:ℚ) ≤ value 100000000 by norm_num [value,rat]).trans (Dual.val_le.mpr spare)
  have hu (y : ℕ) := combined (n:=y) hc h₀ hx hq
  apply (Nat.cast_lt (α:=ℚ)).mp
  push_cast
  obtain ⟨_,_,_,_,_,_,_,_,_,_,hb⟩ := hs
  have hr : (∑ a ∈ I, (r a).N) + x ≤ budget (cornerCost i) := by
    rw [← hv.1.1]
    exact hu _ (collect_all hgrid ok)
  unfold budget at hr
  unfold Settlement.scale at he
  linarith only [hr,hb,he]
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


theorem CornerReport.bound {tab : Layers (value 11360328)}
    (r : CornerReport N C tab i Γ cut) (sel : Assignment N C (gateTime j) g w₀ Γ cut)
    (s : Selection N G C (14974/1000) tab 5135242 (cb0::cornerLane) i j)
    (hs : (mkFrame 11360328 14974 i j).safe (cornerCost i))
    (u : Ruling.Tuned.Agreement g w₀ Γ h) (hh : Span72 h) (hn : 264940000000000000 = Γ.card)
    (narrow : Narrow N C j) : False := by
  have ht : median < value i.stop := lt_of_eq_of_lt
    (show median=mid by norm_num [median,mid,value,rat]) hs.2.2.1
  have keep := sel.keep ht
  have reg : Regular N C i j g w₀ Γ r.kept cut :=
    ⟨sel,ht,r.sub.trans keep.sub,fun z hz => keep.ok z (r.sub hz)⟩
  obtain ⟨hx,hq⟩ := reg.net_credit s
  rw [←reg.credit_total _ r.pick] at hq
  apply hn.le.not_gt
  refine Peak.weightedCorner s.located.row hs ?_ (fun P hp => Peak.quotesCorner s.located.row (r.classified P hp)) hx hq.le ?_
  · intro a ha
    obtain ⟨n,w,ℓ,lo,hi,hg,hm,hc⟩ := r.grid a ha
    exact Lot.of_grid hg hm hc
  exact sel.balanceNarrow s hs corner_screen u hh hn r.debit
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

theorem no_corner16 : ¬ Corner7116 := by
  rintro ⟨g,w,t,h,m,u,hn,hl,ht,hs,hm,h5,h6,lift⟩
  have ready : peakCorner16.Ready := ⟨valid88021_64474,peakCorner16_ok⟩
  have ok : peakCorner16.matches h m := by simp [Panel.matches,peakCorner16]; omega
  obtain ⟨r,B,V,f,a,ch,agree,he⟩ := u
  obtain ⟨nh,U,works⟩ := Panel.obtain_layer ready ok hm ch agree ⟨⟨by omega,by omega⟩,he.2⟩
    (fun C τ ha hb hc => lift C τ ha hb (by omega))
  have view : View peakCorner16 h m nh := ⟨ready,ok,Donor.hi works⟩
  obtain ⟨N,tab,i,j,sel,safe,narrow,hits⟩ := view.selectCornerNarrow works
  obtain ⟨cut,chosen⟩ := chooseCut (peakCorner16.cost h*1000) (gateTime j) hits
  have u : Ruling.Tuned.Agreement g w t h := ⟨r,B,V,f,a,ch,agree,he⟩
  obtain ⟨ledger⟩ := corner_report u hn hl (by omega) (by omega) hm h5 h6 lift sel safe hits cut chosen
  exact ledger.bound chosen sel safe u ⟨by omega,by omega⟩ hn narrow

end Atlas71.Physical.Mixed.Numeric
end
