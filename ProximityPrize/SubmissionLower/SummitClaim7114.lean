import ProximityPrize.SubmissionLower.SummitGeneric
import ProximityPrize.SubmissionLower.SummitReduce
import ProximityPrize.SubmissionLower.SummitCap7114
import ProximityPrize.SubmissionLower.SummitVenues7114
import ProximityPrize.SubmissionLower.SummitRedeem7114
import ProximityPrize.SubmissionLower.SummitBooks0
import ProximityPrize.SubmissionLower.SummitBooks1
import ProximityPrize.SubmissionLower.SummitBooks2
import ProximityPrize.SubmissionLower.SummitBooks3
import ProximityPrize.SubmissionLower.SummitBooks4
import ProximityPrize.SubmissionLower.SummitBooks5
import ProximityPrize.SubmissionLower.SummitBooks6
import ProximityPrize.SubmissionLower.SummitBooks7
import ProximityPrize.SubmissionLower.SummitBooks8
import ProximityPrize.SubmissionLower.SummitBooks9
import ProximityPrize.SubmissionLower.SummitBooks10
import ProximityPrize.SubmissionLower.SummitBooks11
set_option Elab.async false
set_option linter.all false
section
set_option autoImplicit false
set_option maxRecDepth 36000
set_option maxHeartbeats 36000000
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
open Settlement Auction
variable {i j : Bin} {h e f k : ℕ} {L : Layers (value M)}

theorem peak_screen : checkList (bp0::peakLane) 11372577 15058 = true := by decide +kernel
structure PeakReport (N : Net Ω (Fin 5)) (C : ℕ) (L : Layers (value 11372577))
    (i : Bin) (Γ : Finset K) (cut : K → Ideal R) where
  kept : Finset K
  sub : kept ⊆ keepOnly N C i Γ cut
  pick : Ideal R → Dual.Family
  active : Ideal R → Bool
  z : Ideal R → ℚ
  debit : remain N C i Γ cut (∑ P ∈ sponsors N C i kept cut, (registerRow N C i (15058/1000) kept cut pick P).N)
  reg : Register N C (15058/1000) i (sponsors N C i kept cut) active (registerRow N C i (15058/1000) kept cut pick)
  src : FourSourcesB Interval.billPeakB N C L i (sponsors N C i kept cut) (registerRow N C i (15058/1000) kept cut pick)
  grid : ∀ a ∈ (Peak.sale i).lots, GridBound (sponsors N C i kept cut)
    (fun P => Peak.row (registerRow N C i (15058/1000) kept cut pick P) (z P) a.slot) a
  classified : ∀ P ∈ sponsors N C i kept cut, Peak.Classified (Peak.venue i)
    (registerRow N C i (15058/1000) kept cut pick P) (z P)

theorem PeakReport.bound {tab : Layers (value 11372577)}
    (r : PeakReport N C tab i Γ cut) (sel : Assignment N C (gateTime j) g w₀ Γ cut)
    (s : Selection N G C (15058/1000) tab 5135242 (bp0::peakLane) i j)
    (hs : (mkFrame 11372577 15058 i j).safe (peakCost i))
    (hnarrow : ∀ {F : R}, DivisorBox.Force N (gateTime j*unitC C) C F → ¬ DivisorBox.Heavy F 4 1 0 6)
    (u : Ruling.Tuned.Agreement g w₀ Γ h) (hh : Span72 h) (hn : 264940000000000000 = Γ.card) : False := by
  have ht : median < value i.stop := lt_of_eq_of_lt
    (show median=mid by norm_num [median,mid,value,rat]) hs.2.2.1
  have keep := sel.keep ht
  have reg : Regular N C i j g w₀ Γ r.kept cut :=
    ⟨sel,ht,r.sub.trans keep.sub,fun z hz => keep.ok z (r.sub hz)⟩
  obtain ⟨hx,hq⟩ := reg.net_creditPeak s
  rw [←reg.credit_total _ r.pick] at hq
  apply hn.le.not_gt
  refine Peak.weighted s.located.row hs ?_ (fun P hp => Peak.quotes s.located.row (r.classified P hp)) hx hq.le
    (sel.balancePeak_narrow s hs peak_screen hnarrow u hh hn r.debit)
  intro a ha
  obtain ⟨n,w,ℓ,lo,hi,hg,hm,hc⟩ := r.grid a ha
  exact Lot.of_grid hg hm hc

end Iris71.Certificate.Corridor.Section
end

noncomputable section
namespace Atlas71.Physical.Mixed.Numeric
open Atlas71.Multi Iris71 Iris71.Geo Iris71.Geo.Radial.Quintic
open Iris71.Certificate.Corridor Iris71.Certificate.Corridor.Auction
open Iris71.Certificate.Corridor.Section
open Koala73.Protocol Koala73.Slices Koala73.Slices.Orbit
open scoped Classical
def PeakReported : Prop :=
  ∀ {g w t h m}, Ruling.Tuned.Agreement g w t h → 264940000000000000 = t.card →
    1033 ≤ h → h ≤ 1165 → 827 ≤ m → m ≤ h →
    Catalog.Tight5 g w t h m → Iris71.Geo.Radial.Sextic.Catalog.Price6 g w t h m →
    (∀ C τ : ℕ, 2*h+m ≤ C → C ≤ τ → 47284+h ≤ τ+2*m → Atlas71.Lift.HasMixedLift g w t h τ C) →
    ∀ {N : Net Ω (Fin 5)} {tab : Layers (value 11372577)} {i j : Bin},
    Selection N (3*h*15058) (3*h*1000) (15058/1000) tab 5135242 (bp0::peakLane) i j →
    (Settlement.mkFrame 11372577 15058 i j).safe (Settlement.peakCost i) →
    (∀ z ∈ t, N.top (RingHom.ker (MvPolynomial.aeval (R:=Ω) (point g w z))) = 0) →
    (∀ {F : R}, DivisorBox.Force N (gateTime j*Atlas71.Physical.factor (3*h*1000)) (3*h*1000) F → ¬ DivisorBox.Heavy F 4 1 0 6) →
    ∀ cut, Assignment N (3*h*1000) (gateTime j) g w t cut → Nonempty (PeakReport N (3*h*1000) tab i t cut)

theorem no_peak (funded : PeakReported) : ¬ Peak7114 := by
  rintro ⟨g,w,t,h,m,u,hn,hl,ht,hs,hm,h5,h6,lift,N,tab,i,j,sel,safe,hits,narrow⟩
  obtain ⟨cut,chosen⟩ := chooseCut (3*h*1000) (gateTime j) hits
  obtain ⟨ledger⟩ := funded u hn hl ht hs hm h5 h6 lift sel safe hits narrow cut chosen
  exact ledger.bound chosen sel safe narrow u ⟨by omega,by omega⟩ hn
end Atlas71.Physical.Mixed.Numeric
end
end
section
set_option autoImplicit false
set_option maxRecDepth 36000
set_option maxHeartbeats 36000000
namespace Iris71.Certificate.Corridor.Auction.Peak
set_option backward.isDefEq.respectTransparency false

def Enrolled (i : Bin) := ∃ m, StampedB m i (venue i).core.sheet

private theorem add_book {i : Bin} {l : List Bin} (h : Enrolled i) (t : ∀ j ∈ l, Enrolled j) :
    ∀ j ∈ i::l, Enrolled j := by
  intro j hj
  rcases List.mem_cons.mp hj with hj|hj
  · exact hj.symm ▸ h
  exact t j hj

theorem enrolled : ∀ i ∈ bp0 :: peakLane, Enrolled i := by
  exact
    add_book (i:=bp0) ⟨pkg0,verified0⟩ <|
    add_book (i:=bp1) ⟨pkg1,verified1⟩ <|
    add_book (i:=bp2) ⟨pkg2,verified2⟩ <|
    add_book (i:=bp3) ⟨pkg3,verified3⟩ <|
    add_book (i:=bp4) ⟨pkg4,verified4⟩ <|
    add_book (i:=bp5) ⟨pkg5,verified5⟩ <|
    add_book (i:=bp6) ⟨pkg6,verified6⟩ <|
    add_book (i:=bp7) ⟨pkg7,verified7⟩ <|
    add_book (i:=bp8) ⟨pkg8,verified8⟩ <|
    add_book (i:=bp9) ⟨pkg9,verified9⟩ <|
    add_book (i:=bp10) ⟨pkg10,verified10⟩ <|
    add_book (i:=bp11) ⟨pkg11,verified11⟩ <|
    add_book (i:=bp12) ⟨pkg12,verified12⟩ <|
    add_book (i:=bp13) ⟨pkg13,verified13⟩ <|
    add_book (i:=bp14) ⟨pkg14,verified14⟩ <|
    add_book (i:=bp15) ⟨pkg15,verified15⟩ <|
    add_book (i:=bp16) ⟨pkg16,verified16⟩ <|
    add_book (i:=bp17) ⟨pkg17,verified17⟩ <|
    add_book (i:=bp18) ⟨pkg18,verified18⟩ <|
    add_book (i:=bp19) ⟨pkg19,verified19⟩ <|
    add_book (i:=bp20) ⟨pkg20,verified20⟩ <|
    add_book (i:=bp21) ⟨pkg21,verified21⟩ <|
    add_book (i:=bp22) ⟨pkg22,verified22⟩ <|
    add_book (i:=bp23) ⟨pkg23,verified23⟩ <|
    add_book (i:=bp24) ⟨pkg24,verified24⟩ <|
    add_book (i:=bp25) ⟨pkg25,verified25⟩ <|
    add_book (i:=bp26) ⟨pkg26,verified26⟩ <|
    add_book (i:=bp27) ⟨pkg27,verified27⟩ <|
    add_book (i:=bp28) ⟨pkg28,verified28⟩ <|
    add_book (i:=bp29) ⟨pkg29,verified29⟩ <|
    add_book (i:=bp30) ⟨pkg30,verified30⟩ <|
    add_book (i:=bp31) ⟨pkg31,verified31⟩ <|
    add_book (i:=bp32) ⟨pkg32,verified32⟩ <|
    add_book (i:=bp33) ⟨pkg33,verified33⟩ <|
    add_book (i:=bp34) ⟨pkg34,verified34⟩ <|
    add_book (i:=bp35) ⟨pkg35,verified35⟩ <|
    add_book (i:=bp36) ⟨pkg36,verified36⟩ <|
    add_book (i:=bp37) ⟨pkg37,verified37⟩ <|
    add_book (i:=bp38) ⟨pkg38,verified38⟩ <|
    add_book (i:=bp39) ⟨pkg39,verified39⟩ <|
    add_book (i:=bp40) ⟨pkg40,verified40⟩ <|
    add_book (i:=bp41) ⟨pkg41,verified41⟩ <|
    add_book (i:=bp42) ⟨pkg42,verified42⟩ <|
    add_book (i:=bp43) ⟨pkg43,verified43⟩ <|
    add_book (i:=bp44) ⟨pkg44,verified44⟩ <|
    add_book (i:=bp45) ⟨pkg45,verified45⟩ <|
    add_book (i:=bp46) ⟨pkg46,verified46⟩ <|
    add_book (i:=bp47) ⟨pkg47,verified47⟩ <|
    add_book (i:=bp48) ⟨pkg48,verified48⟩ <|
    add_book (i:=bp49) ⟨pkg49,verified49⟩ <|
    add_book (i:=bp50) ⟨pkg50,verified50⟩ <|
    add_book (i:=bp51) ⟨pkg51,verified51⟩ <|
    add_book (i:=bp52) ⟨pkg52,verified52⟩ <|
    add_book (i:=bp53) ⟨pkg53,verified53⟩ <|
    add_book (i:=bp54) ⟨pkg54,verified54⟩ <|
    add_book (i:=bp55) ⟨pkg55,verified55⟩ <|
    add_book (i:=bp56) ⟨pkg56,verified56⟩ <|
    fun j hj => by simp at hj
end Iris71.Certificate.Corridor.Auction.Peak
end
