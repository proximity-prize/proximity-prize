import ProximityPrize.SubmissionLower.P16Spring14
import ProximityPrize.SubmissionLower.P16Supply9
import ProximityPrize.SubmissionLower.P16Spring10
import ProximityPrize.SubmissionLower.P16Spring12
import ProximityPrize.SubmissionLower.P16Spring1
import ProximityPrize.SubmissionLower.P16Spring5
import ProximityPrize.SubmissionLower.P16Spring34
import ProximityPrize.SubmissionLower.P16TaxChoice
import ProximityPrize.SubmissionLower.P16Fund12z0
import ProximityPrize.SubmissionLower.P16Spring0
import ProximityPrize.SubmissionLower.P16Spring32
import ProximityPrize.SubmissionLower.P16Slateord9_5
import ProximityPrize.SubmissionLower.P16Spring8
import ProximityPrize.SubmissionLower.P16Fund8z3
import ProximityPrize.SubmissionLower.P16Fund9z2
import ProximityPrize.SubmissionLower.P16Fund10z2
import ProximityPrize.SubmissionLower.P16Fund11z3
import ProximityPrize.SubmissionLower.P16EarlyStep7

set_option linter.all false
set_option Elab.async false

section UnitFund12z1
set_option autoImplicit false
set_option maxHeartbeats 26000000
set_option maxRecDepth 22000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Pine71.Tests
open Layers Raw Census Finset Biv Tests
theorem issue12x11p21700 : TaxBill 11 12 175000000000000000 21700000000000000 := by
  refine ⟨start12_11_21700,160,67,[],
    finalPath [75343615261959983615154433119283286287205169517833511501824,676742271393932235039355496066971598848,704815104],⟨by decide,by decide,Or.inl launchstart12_11_21700⟩,Passstart12_11_21700.valid,?_⟩
  decide +kernel

theorem paid12x11 : Funded 11 12 :=
  ⟨175000000000000000,(PayPath.tax PayPath.start issue12x11p21700),by decide +kernel⟩

theorem issue12x12p21900 : TaxBill 12 12 175000000000000000 21900000000000000 := by
  refine ⟨start12_12_21900,172,72,[],
    finalPath [75343615261959983615154266641265259514294329758794955882496,165220281102034237070155149702332416,8810188800],⟨by decide,by decide,Or.inl launchstart12_12_21900⟩,Passstart12_12_21900.valid,?_⟩
  decide +kernel

theorem paid12x12 : Funded 12 12 :=
  ⟨175000000000000000,(PayPath.tax PayPath.start issue12x12p21900),by decide +kernel⟩

theorem issue12x13p22100 : TaxBill 13 12 175000000000000000 22100000000000000 := by
  refine ⟨start12_13_22100,160,67,[],
    finalPath [18394437319814449124793522129215151248459239738495205376,41595597916527385075969802895360,172032],⟨by decide,by decide,Or.inl launchstart12_13_22100⟩,Passstart12_13_22100.valid,?_⟩
  decide +kernel

theorem paid12x13 : Funded 13 12 :=
  ⟨175000000000000000,(PayPath.tax PayPath.start issue12x13p22100),by decide +kernel⟩

theorem issue12x14p22300 : TaxBill 14 12 175000000000000000 22300000000000000 := by
  refine ⟨start12_14_22300,160,67,[],
    finalPath [4490829423782824493357793488577917637494006303686656,41595597916527385075969802895360],⟨by decide,by decide,Or.inl launchstart12_14_22300⟩,Passstart12_14_22300.valid,?_⟩
  decide +kernel

theorem paid12x14 : Funded 14 12 :=
  ⟨175000000000000000,(PayPath.tax PayPath.start issue12x14p22300),by decide +kernel⟩

theorem issue12x15p22500 : TaxBill 15 12 175000000000000000 22500000000000000 := by
  refine ⟨start12_15_22500,160,67,[],
    finalPath [1096393902290728636073680050922195398853537038336,812454867613353269872558080],⟨by decide,by decide,Or.inl launchstart12_15_22500⟩,Passstart12_15_22500.valid,?_⟩
  decide +kernel

theorem paid12x15 : Funded 15 12 :=
  ⟨175000000000000000,(PayPath.tax PayPath.start issue12x15p22500),by decide +kernel⟩

theorem issue12x16p22700 : TaxBill 16 12 175000000000000000 22700000000000000 := by
  refine ⟨start12_16_22700,160,67,[],
    finalPath [267674292551447420916425793534402248275132416,56682244677326264598528],⟨by decide,by decide,Or.inl launchstart12_16_22700⟩,Passstart12_16_22700.valid,?_⟩
  decide +kernel

theorem paid12x16 : Funded 16 12 :=
  ⟨175000000000000000,(PayPath.tax PayPath.start issue12x16p22700),by decide +kernel⟩

theorem issue12x17p22900 : TaxBill 17 12 175000000000000000 22900000000000000 := by
  refine ⟨start12_17_22900,170,71,[],
    finalPath [267674292551447420916425793534402248275132416,48426083779426123776],⟨by decide,by decide,Or.inl launchstart12_17_22900⟩,Passstart12_17_22900.valid,?_⟩
  decide +kernel

theorem paid12x17 : Funded 17 12 :=
  ⟨175000000000000000,(PayPath.tax PayPath.start issue12x17p22900),by decide +kernel⟩

end Pine71.Tests
end
end UnitFund12z1

section UnitFunded12
set_option autoImplicit false
set_option maxHeartbeats 26000000
set_option maxRecDepth 22000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Pine71.Tests
open Layers Raw Census Finset Biv Tests
theorem fund12 (b : ℕ) (hl : 4≤b) (hh : b≤27) : Funded b 12 := by
  interval_cases b
  · exact paid12x4
  · exact paid12x5
  · exact paid12x6
  · exact paid12x7
  · exact paid12x8
  · exact paid12x9
  · exact paid12x10
  · exact paid12x11
  · exact paid12x12
  · exact paid12x13
  · exact paid12x14
  · exact paid12x15
  · exact paid12x16
  · exact paid12x17
  · exact paid12x18
  · exact paid12x19
  · exact paid12x20
  · exact paid12x21
  · exact paid12x22
  · exact paid12x23
  · exact paid12x24
  · exact paid12x25
  · exact paid12x26
  · exact paid12x27
end Pine71.Tests
end
end UnitFunded12

section UnitPaid
set_option autoImplicit false
set_option maxHeartbeats 2100000
set_option maxRecDepth 24000
set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSectionVars false
noncomputable section
namespace Pine71.Contact
open MvPolynomial Finset Module Koala73.Geometry Koala73.Loom Koala73.PinePivot16
open Layers Raw Census
open scoped Classical Pointwise
local notation "Coord" => Fin 4

variable {k : Type} [Field k] {a b c d e f h i j l m n p q r s t u v w : ℕ}
  {F G H Q R : Form k} {x y : Shape} {α β : k}
local notation "cc" => MvPolynomial.C (σ:=Coord) (R:=Polynomial k)
local notation "xx" => MvPolynomial.X (R:=Polynomial k) (σ:=Coord)

variable {E : Type} [Field E] [Algebra (Polynomial k) E] [IsFractionRing (Polynomial k) E]
local notation "ν" => algebraMap (Polynomial k) E
local notation "toE" => MvPolynomial.map (σ:=Coord) (algebraMap (Polynomial k) E)
local notation "CE" => MvPolynomial.C (σ:=Coord) (R:=E)
local notation "XE" => MvPolynomial.X (σ:=Coord) (R:=E)

open ProximityPrize.Benchmark Koala73.Protocol
variable {fam : Family} {ρ : K →+* k} {z : K}

variable [CharP k 2130706433] [CharP E 2130706433] [Infinite E]
  {δ : ℕ}

local notation "jets" => fieldJet E ρ fam

open Tests
variable {p q : ℕ}

variable {D : Polynomial k} {S : Banner.Axis k}


theorem wide_funded {b u : ℕ} (hg : wideGarden b u) : Funded b u := by
  unfold wideGarden garden at hg
  have hl : 5 ≤ u := by omega
  have hu : u ≤ 12 := by omega
  interval_cases u
  · exact fund5 _ (by omega) (by omega)
  · exact fund6 _ (by omega) (by omega)
  · exact fund7 _ (by omega) (by omega)
  · exact fund8 _ (by omega) (by omega)
  · exact fund9 _ (by omega) (by omega)
  · exact fund10 _ (by omega) (by omega)
  · exact fund11 _ (by omega) (by omega)
  · exact fund12 _ (by omega) (by omega)

theorem into_core {b u : ℕ} (hg : wideGarden b u) (htall : u=5 → 15≤b) : core b u := by
  have hl := hg.2
  have hu : u ≤ 12 := by unfold wideGarden garden at hg;omega
  interval_cases u <;> simp [wideGarden,garden,core,narrow] at hg htall ⊢ <;> omega

theorem settle (src : Source ρ fam R E) (fit : Fits fam 132102)
    (τ : Swell.Trace ρ fam D S)
    (h : First15 fam jets R H) (pick : Ranked fam jets R H)
    (hg : wideGarden H.totalDegree (Raw.index H)) :
    ∃ G, PrimeCase fam jets R G := by
  by_contra halt
  obtain ⟨n,bill,rule,gr,ht⟩ := wide_funded hg
  have hr : Rich fam jets R H n := by
    clear gr rule
    induction bill with
    | start => exact h.toRich
    | tax _ z ih => exact advanceTax src fit τ ih pick halt z
    | split _ z ih => exact advanceSplit src fit τ ih pick halt z
  by_cases hs : H.totalDegree=20 ∧ Raw.index H=5
  · have known : n=145000000000000000 := by
      have he := rule.resolve_left (by omega)
      rw [he,hs.1,hs.2]
      decide +kernel
    have hc : Solo H.totalDegree (Raw.index H) n := by
      rw [hs.1,hs.2,known];exact degreeTwenty
    exact hc.reject src hr fit τ
  obtain ⟨q⟩ := src.table
  have htall : Raw.index H = 5 → 15 ≤ H.totalDegree := by
    intro hu
    by_contra! hs
    have hv := gr hu (by omega)
    rw [decide_eq_true (by omega : H.totalDegree ≤ 14)] at hv
    exact hr.reject q src.seed (graph_sound hv)
  have he : n=yield15 H.totalDegree (Raw.index H) := rule.resolve_left (by omega)
  have hm : Raw.index H = 5 → mixedLead E H := by
    intro hu
    by_contra hx
    exact hr.large.not_ge (hr.graph q src.seed (graph_sound (gr hu (by omega))) (fun he => (hx he).elim))
  rw [he] at hr
  have hr' : Rich fam jets R H (income H.totalDegree (Raw.index H)) :=
    ⟨hr.toAtom,hr.full,lt_of_le_of_lt (yield15_ge _ _) hr.large⟩
  have hcase := into_core hg htall
  exact halt ⟨H,hr',hcase,hm,ht.sound⟩

end Pine71.Contact
end
end UnitPaid
