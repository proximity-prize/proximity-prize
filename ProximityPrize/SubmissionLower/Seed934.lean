import ProximityPrize.SubmissionLower.JointTable
import ProximityPrize.SubmissionLower.Arc031
set_option autoImplicit false
section
/-! Sample jets, interpolation order, and the initial physical polynomial. -/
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

variable [CharP k 2130706433]

theorem flat_seed (ρ : K →+* k) (fam : Family) (hcount : 242500000000000000 = fam.labels.card) :
    ∃ F : Form k,Seed fam (fieldJet E ρ fam) F ∧ F.totalDegree ≤ 195 ∧ Raw.index F ≤ 84 ∧
        altitude 132005 F < 145*178421 ∧ accepts (grid ρ) (word ρ fam) 145 F := by
  obtain ⟨F,hF,hn⟩ := JointSeed.small_pick (grid ρ) (word ρ fam) IRSProfile.card_index
  obtain ⟨hp,ha⟩ := mem_vault.mp hF
  obtain ⟨hb,hh⟩ := (physical_iff (by decide)).mp hp
  obtain ⟨hd,hi⟩ := full_box.mp (box_mono le_rfl le_rfl (by decide : 23 ≤ 84) hb)
  refine ⟨F,⟨hn,hd.trans (by decide),hi.trans (by decide),hh.trans_le (by decide),fun z hz => ?_,hcount⟩,hd,hi,hh,ha⟩
  rw [←aeval_eq_eval,←thick_one]
  exact sample_order (j:=0) (g:=46416) hz (fam.degree hz) (by decide)
    (by rw [mul_zero,add_zero];exact hh) ha

end Aster71.Contact
end
end
