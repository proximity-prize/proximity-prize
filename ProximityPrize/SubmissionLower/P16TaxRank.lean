import ProximityPrize.SubmissionLower.P16BevelPoint
import ProximityPrize.SubmissionLower.P16BevelTangent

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
  q + if 1903≤q ∨ (1055<q ∧ 46000000000000000<n) then (if q=1914 then 1336 else 2000) else 0

theorem rankCost_mono {b u n m : ℕ} (hn : m≤n) :
    rankCost b u m ≤ rankCost b u n := by
  let q := if special15 b u then 900 else priority b u
  change q + (if 1903≤q ∨ (1055<q ∧ 46000000000000000<m) then (if q=1914 then 1336 else 2000) else 0) ≤
    q + (if 1903≤q ∨ (1055<q ∧ 46000000000000000<n) then (if q=1914 then 1336 else 2000) else 0)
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
