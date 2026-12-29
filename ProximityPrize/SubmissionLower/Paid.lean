import ProximityPrize.SubmissionLower.Arc053
import ProximityPrize.SubmissionLower.Funded5
import ProximityPrize.SubmissionLower.Funded6
import ProximityPrize.SubmissionLower.Funded7
import ProximityPrize.SubmissionLower.Funded8
import ProximityPrize.SubmissionLower.Funded9
import ProximityPrize.SubmissionLower.Funded10
import ProximityPrize.SubmissionLower.Funded11
import ProximityPrize.SubmissionLower.Funded12
import ProximityPrize.SubmissionLower.Arc180
import ProximityPrize.SubmissionLower.BevelRetries
set_option linter.all false
set_option Elab.async false
set_option autoImplicit false
set_option maxHeartbeats 2100000
set_option maxRecDepth 24000
set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSectionVars false
noncomputable section
namespace Aster71.Contact
open MvPolynomial Finset Module Koala73.Geometry Koala73.Loom Koala73.Pivot7101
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

private theorem wide_funded {b u : ℕ} (hg : wideGarden b u) : Funded b u := by
  unfold wideGarden narrow at hg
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

theorem settle (src : Source ρ fam R E) (fit : Fits fam 132078)
    (τ : Swell.Trace ρ fam D S)
    (h : First fam jets R H) (pick : ShortPick fam jets R H)
    (hg : wideGarden H.totalDegree (Raw.index H)) :
    ∃ G, PrimeCase fam jets R G := by
  have g : Inlet ρ fam R E := ⟨src.seed,fit,src.table⟩
  by_contra halt
  have six : ∀ {G : Form k} {n : ℕ}, Rich fam jets R G n →
      (Raw.index G=6 ∧ 2 ≤ G.totalDegree ∧ G.totalDegree ≤ 21 ∨
       Raw.index G=5 ∧ 15 ≤ G.totalDegree ∧ G.totalDegree ≤ 19) →
      (hits fam jets G).card ≤ income G.totalDegree (Raw.index G) := by
    intro G n he hcase
    by_contra! hi
    have hn : narrow G.totalDegree (Raw.index G) := by unfold narrow;omega
    have hmeta : ∃ n₀, ((Raw.index G=5 ∧ G.totalDegree≤14 ∨ n₀=income G.totalDegree (Raw.index G)) ∧
        (Raw.index G=5 → graphI G.totalDegree (Raw.index G) n₀ (decide (G.totalDegree≤14))) ∧
        Below G.totalDegree (Raw.index G) (256+G.totalDegree) (111+Raw.index G) (income G.totalDegree (Raw.index G))) := by
      rcases hcase with ⟨hu6,hlo,hhi⟩|⟨hu5,hlo,hhi⟩
      · rw [hu6]; obtain ⟨n₀,_,h₀⟩ := fund6 _ hlo (by omega); exact ⟨n₀,h₀⟩
      · rw [hu5]; obtain ⟨n₀,_,h₀⟩ := fund5 G.totalDegree (by omega) (by omega); exact ⟨n₀,h₀⟩
    obtain ⟨n₀,rule₀,gr₀,hp⟩ := hmeta
    have hh : Rich fam jets R G (income G.totalDegree (Raw.index G)) := ⟨he.toAtom,he.full,hi⟩
    refine halt ⟨G,hh,⟨Or.inl hn,by omega⟩,?_,hp.sound⟩
    intro hfive
    by_contra hm
    have heq : n₀=income G.totalDegree (Raw.index G) := rule₀.resolve_left (by omega)
    have hgr := gr₀ hfive
    rw [decide_eq_false (by omega : ¬G.totalDegree ≤ 14),heq] at hgr
    obtain ⟨q⟩ := src.table
    exact hi.not_ge (hh.graph q src.seed (graph_sound hgr) (fun h => (hm h).elim))
  have hmain : ∃ n, Rich fam jets R H n ∧
      (Raw.index H=5 ∧ H.totalDegree≤14 ∨ n=income H.totalDegree (Raw.index H)) ∧
      (Raw.index H=5 → graphI H.totalDegree (Raw.index H) n (decide (H.totalDegree≤14))) ∧
      Below H.totalDegree (Raw.index H) (256+H.totalDegree) (111+Raw.index H) (income H.totalDegree (Raw.index H)) := by
    obtain ⟨n,bill,rule,gr,ht⟩ := wide_funded hg
    exact ⟨n,climbRich src fit τ h.toRich pick (fun hx => g.early_bound40 hx) (fun hx => six hx) bill,rule,gr,ht⟩
  obtain ⟨n,hr,rule,gr,ht⟩ := hmain
  obtain ⟨q⟩ := src.table
  have htall : Raw.index H = 5 → 15 ≤ H.totalDegree := by
    intro hu
    by_contra! hs
    have hv := gr hu
    rw [decide_eq_true (by omega : H.totalDegree ≤ 14)] at hv
    exact hr.reject q src.seed (graph_sound hv)
  have he : n=income H.totalDegree (Raw.index H) := rule.resolve_left (by omega)
  have hm : Raw.index H = 5 → mixedLead E H := by
    intro hu
    by_contra hx
    exact hr.large.not_ge (hr.graph q src.seed (graph_sound (gr hu)) (fun he => (hx he).elim))
  rw [he] at hr
  exact halt ⟨H,hr,⟨hg,htall⟩,hm,ht.sound⟩

end Aster71.Contact
end
