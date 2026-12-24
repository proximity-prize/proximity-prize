import ProximityPrize.SubmissionLower.Arc198
set_option Elab.async true
set_option autoImplicit false
set_option linter.unusedSectionVars false
section
/-! After the arithmetic surplus checks a physical ordinary or terminal factor must exist. -/
set_option maxHeartbeats 1000000
set_option maxRecDepth 16000
set_option backward.isDefEq.respectTransparency false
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

namespace Inlet
variable {δ : ℕ}
local notation "jets" => fieldJet E ρ fam
open Tests

theorem brook_rich (hi : Raw.index R ≤ 67) (src : Inlet ρ fam R E)
    (h : First fam jets R H) (pick : ShortPick fam jets R H)
    (hg : narrow H.totalDegree (Raw.index H))
    (ok : slimI (day H.totalDegree (Raw.index H)).val (night H.totalDegree (Raw.index H))
      H.totalDegree (Raw.index H) n = true) :
    Rich fam jets R H n :=
  slim hi src h pick (short_day hg) (day _ _).property (fun e v => (dusk _ _).property) ok

theorem brook_price (hi : Raw.index R ≤ 67) (src : Inlet ρ fam R E)
    (h : First fam jets R H) (pick : ShortPick fam jets R H)
    (hh : PrimeCase fam jets R H)
    (bad : Swell.Bank.level H.totalDegree (Raw.index H) < 777) :
    H.totalDegree=12 ∧ Raw.index H=5 ∧ Rich fam jets R H 116600000000000000 := by
  have hw : (H.totalDegree=10 ∨ H.totalDegree=11 ∨ H.totalDegree=12) ∧ Raw.index H=5 := by
    unfold Swell.Bank.level at bad
    split_ifs at bad <;> omega
  obtain ⟨hb,hu⟩ := hw
  obtain ⟨q⟩ := src.table
  rcases hb with hb|hb|hb
  · have g := brook_rich (n:=102000000000000000) hi src h pick hh.band.1
      (by rw [hb,hu];decide +kernel)
    exact (g.reject q src.seed (graph_sound (by rw [hb,hu];decide +kernel))).elim
  · have g := brook_rich (n:=115200000000000000) hi src h pick hh.band.1
      (by rw [hb,hu];decide +kernel)
    exact (g.reject q src.seed (graph_sound (by rw [hb,hu];decide +kernel))).elim
  exact ⟨hb,hu,brook_rich hi src h pick hh.band.1 (by rw [hb,hu];decide +kernel)⟩
end Inlet
end Aster71.Contact
end
end
