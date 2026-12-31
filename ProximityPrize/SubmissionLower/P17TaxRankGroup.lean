import ProximityPrize.SubmissionLower.P16BevelPoint
import ProximityPrize.SubmissionLower.P16BevelTangent
import ProximityPrize.SubmissionLower.P16QuinticRelation
import ProximityPrize.SubmissionLower.P16RegularFactors

section PartP16TaxRank
set_option linter.all false
set_option Elab.async false

set_option autoImplicit false

section Arc181
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option autoImplicit false
section
/-! Prioritize the largest ordinary cases and then any factor above the intermediate bound. -/
set_option maxHeartbeats 900000
set_option maxRecDepth 14000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Pine71.Raw
open MvPolynomial Finset Koala73.Geometry Koala73.Loom Census
open scoped Classical

local notation "Coord" => Fin 4
variable {k E : Type} [Field k] [Field E] [Algebra (Polynomial k) E]
  [IsFractionRing (Polynomial k) E] {b u a w m n i j d : ℕ}
  {R S H F G Q : MvPolynomial Coord (Polynomial k)}
  {x : Coord → E}
local notation "ν" => algebraMap (Polynomial k) E
local notation "toE" => MvPolynomial.map (σ:=Coord) (algebraMap (Polynomial k) E)

open Layers Koala73.Protocol
variable {f : Family} {y : K → Coord → E} {T S₀ : Finset K}
  {W : Trial} {D : MvPolynomial Coord (Polynomial k)}
  [CharP E 2130706433] [Infinite E]

open Tests




def special15 (b u : ℕ) :=
  (b=23 ∧ u=6) ∨ (b=26 ∧ u=7) ∨ (b=28 ∧ u=8) ∨ (b=30 ∧ u=9)
instance : Decidable (special15 b u) := by unfold special15;infer_instance

def rankCost (b u n : ℕ) :=
  let q := if special15 b u then 900 else priority b u
  q + if (1055<q ∧ q<1903 ∧ 46000000000000000<n) then 2000 else 0

theorem rankCost_mono {b u n m : ℕ} (hn : m≤n) :
    rankCost b u m ≤ rankCost b u n := by
  let q := if special15 b u then 900 else priority b u
  change q + (if (1055<q ∧ q<1903 ∧ 46000000000000000<m) then 2000 else 0) ≤
    q + (if (1055<q ∧ q<1903 ∧ 46000000000000000<n) then 2000 else 0)
  split_ifs <;> omega

theorem rankCost_floor (b u n : ℕ) (h : ¬ special15 b u) :
    priority b u ≤ rankCost b u n := by
  simp only [rankCost,if_neg h]
  omega

def Ranked (f : Family) (y : K → Coord → E) (R H : MvPolynomial Coord (Polynomial k)) :=
  (∀ G,Atom R G → (index G ≤ 12 ∧ G.totalDegree ≤ broad.limit (index G)) →
    openingPrice G.totalDegree (index G) < (hits f y G).card →
    rankCost G.totalDegree (index G) (hits f y G).card ≤
    rankCost H.totalDegree (index H) (hits f y H).card) ∧
  (∀ G,Atom R G → G.totalDegree = H.totalDegree → index G = index H →
    (hits f y G).card ≤ (hits f y H).card)

theorem Ranked.short (h : Ranked f y R H) (hu : index H ≤ 4) (hd : H.totalDegree ≤ 30) :
    ShortPick f y R H := by
  refine ⟨?_,h.2⟩
  intro G hG hgg hlt
  by_contra! hbig
  have he := h.1 G hG hgg (lt_of_le_of_lt (opening_le _ _) hbig)
  have hz : priority H.totalDegree (index H) < 900 := by
    unfold priority;split <;> omega
  have nh : ¬ special15 H.totalDegree (index H) := by unfold special15;omega
  have hmid : rankCost H.totalDegree (index H) (hits f y H).card = priority H.totalDegree (index H) := by
    simp only [rankCost,if_neg nh]
    split <;> omega
  rw [hmid] at he
  by_cases hv : special15 G.totalDegree (index G)
  · simp only [rankCost,if_pos hv] at he
    omega
  exact hlt.not_ge ((rankCost_floor _ _ _ hv).trans he)

theorem Seed.start_rank (hr : Seed f y R) (g : Concrete k f y)
    (hit : ∃ H,Opening f y R H ∧ (index H ≤ 12 ∧ H.totalDegree ≤ broad.limit (index H))) :
    ∃ H,Rich f y R H (openingPrice H.totalDegree (index H)) ∧ possible broad H.totalDegree (index H) ∧
      index H ≤ 12 ∧ Ranked f y R H := by
  classical
  let grade := fun (G : MvPolynomial Coord (Polynomial k)) => rankCost G.totalDegree (index G) (hits f y G).card
  let s := (range 16380).filter fun n => ∃ H,Opening f y R H ∧ (index H ≤ 12 ∧ H.totalDegree ≤ broad.limit (index H)) ∧ grade H = n
  have inside {G} (h : Opening f y R G) (hl : (index G ≤ 12 ∧ G.totalDegree ≤ broad.limit (index G))) : grade G ∈ s := by
    refine mem_filter.mpr ⟨mem_range.mpr ?_,G,h,hl,rfl⟩
    have := h.toAtom.degree hr
    unfold grade rankCost
    dsimp only
    unfold priority
    split_ifs <;> omega
  obtain ⟨J,hJ,hj⟩ := hit
  have hs : s.Nonempty := ⟨_,inside hJ hj⟩
  obtain ⟨A,hA,hp,ha⟩ := (mem_filter.mp (max'_mem s hs)).2
  let counts := (range (f.labels.card+1)).filter fun c =>
    ∃ G, Atom R G ∧ G.totalDegree = A.totalDegree ∧ index G = index A ∧ (hits f y G).card = c
  have belongs {G} (hG : Atom R G) (hd : G.totalDegree = A.totalDegree)
      (hu : index G = index A) : (hits f y G).card ∈ counts := by
    refine mem_filter.mpr ⟨mem_range.mpr (Nat.lt_succ_of_le ?_),G,hG,hd,hu,rfl⟩
    exact card_le_card (filter_subset _ _)
  have hnonempty : counts.Nonempty := ⟨_,belongs hA.toAtom rfl rfl⟩
  obtain ⟨H,hH₀,hb,hu,hm⟩ := (mem_filter.mp (max'_mem counts hnonempty)).2
  have hi : index H ≤ 12 ∧ H.totalDegree ≤ broad.limit (index H) := by rwa [hu,hb]
  have hH : Opening f y R H := by
    refine ⟨hH₀,?_⟩
    rw [hu,hb,hm]
    have hh := hA.large
    exact hh.trans_le (le_max' counts _ (belongs hA.toAtom rfl rfl))
  have hh : Ranked f y R H := by
    constructor
    · intro G hG hgg h
      have hg : Opening f y R G := ⟨hG,h⟩
      have t := (le_max' s _ (inside hg hgg)).trans ha.ge
      rw [hb,hu,hm]
      exact t.trans (rankCost_mono (le_max' counts _ (belongs hA.toAtom rfl rfl)))
    · intro G hG hd hw
      rw [hm]
      exact le_max' counts _ (belongs hG (hd.trans hb) (hw.trans hu))
  have h₁ := hH.rich g hr (hi.1.trans (by decide))
  exact ⟨H,h₁,h₁.possible (W:=broad) hr hi.2,hi.1,hh⟩
end Pine71.Raw
end
end
end Arc181
end PartP16TaxRank

section PartP16CreditEntry
set_option linter.all false
set_option Elab.async false

set_option autoImplicit false
set_option maxHeartbeats 2600000
set_option maxRecDepth 18000
set_option backward.isDefEq.respectTransparency false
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


theorem Launch.fast_first (h : Launch ρ fam F E) (hc : fam.labels.card = 264940000000000000)
    (fit : Fits fam 132140) (g : Concrete k fam jets)
    (reg : RegularFactors F E)
    (mode : (F.totalDegree ≤ 97 ∧ Raw.index F ≤ 46) ∨ (MoreData (ρ:=ρ) g ∧
        ((F.totalDegree ≤ 228 ∧ Raw.index F ≤ 100) ∨ MotionData (ρ:=ρ) g))) :
    ∃ H, Atom F H ∧ ((Raw.index H ≤ 12 ∧ H.totalDegree ≤ broad.limit (Raw.index H)) ∨
      Edge H.totalDegree (Raw.index H)) ∧
      openingPrice H.totalDegree (Raw.index H) < (hits fam jets H).card := by
  by_contra! no
  have cap (H) (hH : Atom F H) : (locus jets fam.labels H).card ≤ screenPrice H.totalDegree (Raw.index H) := by
    by_contra! hn
    have hl : openingPrice H.totalDegree (Raw.index H) < (hits fam jets H).card := by
      have hle : openingPrice H.totalDegree (Raw.index H) ≤ screenPrice H.totalDegree (Raw.index H) :=
        Nat.mul_le_mul_right _ (by unfold charge15 enlarged;omega)
      exact hle.trans_lt hn
    have hg : Excess fam jets F 1 H ⟨0,0,0,0,[]⟩ := by
      refine ⟨hH,by simpa using hH.divides,?_⟩
      rw [sites_one]
      exact lt_of_le_of_lt (by simp [Trial.price]) hl
    have hd := Reserve.one (W:=focusOnly) fam jets F rfl rfl
    have hq := fun x hx => (site_mem.mp (show x ∈ sites fam jets 1 H from hx)).1.2
    have hx := (degree_factor h.ne hH.divides).trans h.low
    have hi := (index_factor h.ne hH.divides).trans h.thin
    have hu : PolyBox k (219*178305) (toE H) :=
      polyBox_map (altitude_iff.mp ((altitude_factors _ h.ne hH.divides).trans h.head.le))
    have bill : bill15 (Raw.index H) ≤ (sites fam jets 1 H).card := by
      rw [sites_one]
      exact (bill15_le (index_le_degree H) hi).trans hn.le
    obtain ⟨hf,ha⟩ := Aperture.focus (reg H hH) g hg.incidence hd.prior hq hg.positive hx hi hu (by decide) bill
    have low := hf.low
    have he : broad.limit (Raw.index H) < H.totalDegree := by
      by_contra! hh
      have small : Raw.index H ≤ 12 := by
        by_contra! hbig
        have hu : broad.limit (Raw.index H) = 0 := by
          unfold broad Trial.limit
          rw [List.getElem?_eq_none (by simp;omega)]
          rfl
        exact hH.degree_pos.not_ge (hh.trans hu.le)
      exact (no H hH (Or.inl ⟨small,hh⟩)).not_gt hl
    have hu₀ := index_le_degree H
    by_cases hover : 82 ≤ Raw.index H ∧ fastStart (Raw.index H) ≤ H.totalDegree
    · have htest := fastScan.sound fastReady hover.1 hi hover.2 hx low
      have hm := mode.resolve_left fun hsmall => by
        have := (index_factor h.ne hH.divides).trans hsmall.2
        omega
      have hh := hf.price_fast (compact_supply ρ fam (fun {_} hz => fit _ hz))
        (early_supply Biv.launch_surplus ρ fam (fun {_} hz => fit _ hz))
        g hd.prior hq ha hu (by decide) htest hi hm.1
        (hm.2.imp_left (fun hsmall => ⟨(degree_factor h.ne hH.divides).trans hsmall.1,
          (index_factor h.ne hH.divides).trans hsmall.2⟩))
      rw [sites_one] at hh
      exact hn.not_ge hh
    have small : Raw.index H≤100 := by
      by_contra! hbig
      exact hover ⟨by omega,by unfold fastStart;rw [if_neg (by omega)];omega⟩
    by_cases hmid : 22 ≤ Raw.index H ∧ midStart (Raw.index H) ≤ H.totalDegree
    · have hm := mode.symm.imp (fun h => h.1) (fun hsmall =>
        And.intro ((degree_factor h.ne hH.divides).trans hsmall.1)
          ((index_factor h.ne hH.divides).trans hsmall.2))
      have htest := midScan.sound midReady hmid.1 small (by omega) hmid.2 hx low
      have hh := hf.price_mid (compact_supply ρ fam (fun {_} hz => fit _ hz))
        (early_supply Biv.launch_surplus ρ fam (fun {_} hz => fit _ hz))
        g hd.prior hq ha hu (by decide) htest (by omega) hm
      rw [sites_one] at hh
      exact hn.not_ge hh
    have hu₁ : Raw.index H ≤ 37 := by
      unfold midStart at hmid
      split at hmid <;> omega
    obtain ⟨hw,hw'⟩ := low_window low hu₁
    have clear : bottom7110 (Raw.index H) ≤ H.totalDegree ∧ H.totalDegree ≤ top7110 (Raw.index H) := by
      have hh : H.totalDegree ≤ top7110 (Raw.index H) := by
        unfold midStart at hmid
        rw [ite_eq_left hu₁] at hmid
        split at hw <;> omega
      refine ⟨?_,hh⟩
      by_contra! hbad
      exact (no H hH (Or.inr ⟨low,by omega,hu₀,he,hbad⟩)).not_gt hl
    obtain ⟨n₀,hpos,hle,Hstart⟩ := screenScan.sound screened low low hu₁ clear.1 clear.2
    have hh := hf.price_start (tiny_supply ρ fam (fun {_} hz => fit _ hz))
      (early_supply Biv.launch_surplus ρ fam (fun {_} hz => fit _ hz))
      g hd.prior hq ha hu (by decide) hpos Hstart low
    rw [sites_one] at hh
    exact hn.not_ge (hh.le.trans hle)
  have ht := spread_fast h.ne g.jets.values cap
  have he : locus jets fam.labels F = fam.labels := filter_true_of_mem h.vanishes
  rw [he,hc] at ht
  unfold screenPrice enlarged charge15 at ht
  have := h.low
  have := h.thin
  omega


theorem pickedSource (ρ : K →+* k) (fam : Family) (fit : Fits fam 132140)
    (hc : fam.labels.card = 264940000000000000) :
    ∃ R : Form k,Source ρ fam R E ∧
      ∃ H,Opening fam (fieldJet E ρ fam) R H ∧
        ((Raw.index H ≤ 12 ∧ H.totalDegree ≤ broad.limit (Raw.index H)) ∨
          Edge H.totalDegree (Raw.index H)) := by
  obtain ⟨g⟩ := realized (E:=E) Biv.sources ρ fam (fun {_} hz => (fit _ hz).trans (by decide))
  obtain ⟨F,h,mode⟩ := complete_launch ρ fam fit g
  obtain ⟨R,hr,hb,hu,ha,hv,reg⟩ := regularize h.ne h.vanishes
  have hh : Launch ρ fam R E :=
    ⟨hr,hb.trans h.low,hu.trans h.thin,ha.trans_lt h.head,hv⟩
  obtain ⟨H,hH,cap,large⟩ := hh.fast_first hc fit g reg
    (mode.imp (fun hx => ⟨hb.trans hx.1,hu.trans hx.2⟩)
      (fun hx => ⟨hx.1,hx.2.imp_left fun hy => ⟨hb.trans hy.1,hu.trans hy.2⟩⟩))
  exact ⟨R,⟨⟨hr,hh.low,hh.thin,hh.head,hv,hc.symm,reg⟩,fit,⟨g⟩⟩,H,⟨hH,large⟩,cap⟩

end Pine71.Contact
end
end PartP16CreditEntry
