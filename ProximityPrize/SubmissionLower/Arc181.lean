import ProximityPrize.SubmissionLower.Arc116
import ProximityPrize.SubmissionLower.Pair6
set_option Elab.async true
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option Elab.async true
set_option autoImplicit false
section
/-! Start with a factor above the uniform price. Prefer an index at least five so all higher-index exceptions cost at most the uniform price in the remaining case. -/
set_option maxHeartbeats 900000
set_option maxRecDepth 14000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Raw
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




def ShortPick (f : Family) (y : K → Coord → E) (R H : MvPolynomial Coord (Polynomial k)) :=
  (∀ G,Atom R G → (index G ≤ 12 ∧ G.totalDegree ≤ broad.limit (index G)) → priority H.totalDegree (index H) < priority G.totalDegree (index G) →
    (hits f y G).card ≤ primary.price (index G)) ∧
  (∀ G,Atom R G → G.totalDegree = H.totalDegree → index G = index H →
    (hits f y G).card ≤ (hits f y H).card)

theorem Seed.start_max (hr : Seed f y R) (g : Concrete k f y)
    (hit : ∃ H,Excess f y R 1 H primary ∧ (index H ≤ 12 ∧ H.totalDegree ≤ broad.limit (index H))) :
    ∃ H,Rich f y R H (primary.price (index H)) ∧ possible broad H.totalDegree (index H) ∧
      index H ≤ 12 ∧ ShortPick f y R H := by
  classical
  let grade := fun (G : MvPolynomial Coord (Polynomial k)) => priority G.totalDegree (index G)
  let s := (range 16380).filter fun n => ∃ H,Excess f y R 1 H primary ∧ (index H ≤ 12 ∧ H.totalDegree ≤ broad.limit (index H)) ∧ grade H = n
  have inside {G} (h : Excess f y R 1 G primary) (hl : (index G ≤ 12 ∧ G.totalDegree ≤ broad.limit (index G))) : grade G ∈ s := by
    refine mem_filter.mpr ⟨mem_range.mpr ?_,G,h,hl,rfl⟩
    have := h.toAtom.degree hr
    unfold grade priority
    omega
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
  have hH : Excess f y R 1 H primary := by
    refine ⟨hH₀,by simpa using hH₀.divides,?_⟩
    rw [sites_one,hu,hm]
    have hh := hA.large
    rw [sites_one] at hh
    exact hh.trans_le (le_max' counts _ (belongs hA.toAtom rfl rfl))
  have hh : ShortPick f y R H := by
    constructor
    · intro G hG hgg hlt
      by_contra! h
      have hg : Excess f y R 1 G primary := ⟨hG,by simpa using hG.divides,by rwa [sites_one]⟩
      rw [hb,hu] at hlt
      exact hlt.not_ge ((le_max' s _ (inside hg hgg)).trans ha.ge)
    · intro G hG hd hw
      rw [hm]
      exact le_max' counts _ (belongs hG (hd.trans hb) (hw.trans hu))
  obtain ⟨h₁,_⟩ := (show Excess f y R 1 H focusOnly from ⟨hH.toAtom,hH.joint,hH.large⟩).focus g hr
    PassfocusOnly.valid (Reserve.one _ _ _ rfl rfl)
  exact ⟨H,h₁,h₁.possible (W:=broad) hr hi.2,hi.1,hh⟩
end Aster71.Raw
end
end
