import ProximityPrize.SubmissionLower.FourthLaunch
import ProximityPrize.SubmissionLower.Arc119
import ProximityPrize.SubmissionLower.Debit
import ProximityPrize.SubmissionLower.Arc181
set_option linter.all false
set_option Elab.async false
set_option autoImplicit false
set_option maxHeartbeats 6000000
set_option maxRecDepth 120000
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

theorem entryGuard : limits broad (fun b u =>
    decide (Below b u (256+b) (111+u) (primary.price u))) = true := by decide +kernel


def lightBand : Trial := ⟨0,0,0,0,[9, 12, 15, 18, 21, 24, 27, 30, 33, 31, 25, 19, 13, 6]⟩

theorem lightGuard : limits lightBand (fun b u =>
    decide (Below b u (256+b) (111+u) (price7110 b u))) = true := by decide +kernel

theorem lightPossible {b u : ℕ} (h : 3 ≤ u) (hd : u ≤ 3*b)
    (hc : (u ≤ 12 ∧ b ≤ broad.limit u) ∨ Edge b u)
    (hn : price7110 b u < primary.price u) : possible lightBand b u := by
  have hi : u ≤ 16 := hc.elim (fun a => a.1.trans (by decide)) (fun a => a.2.1)
  have hl : 150*b < 452*u := by
    change (1908 * max u (3*b-657) + 150*b)*1000000000000 < 2360*u*1000000000000 at hn
    omega
  refine ⟨h,by omega,hd,?_⟩
  have aux : check (fun i =>
      let v := i+3
      decide (min (max (broad.limit v) (bottom7110 v-1)) ((452*v-1)/150) ≤ lightBand.limit v))
      14 = true := by decide +kernel
  obtain ⟨i,rfl⟩ : ∃ i, u=i+3 := ⟨u-3,by omega⟩
  have bound := of_decide_eq_true (checked aux (show i < 14 by omega))
  refine le_trans ?_ bound
  apply le_min
  · rcases hc with he|he
    · exact he.2.trans (le_max_left ..)
    · exact (Nat.le_sub_one_of_lt he.2.2.2.2).trans (le_max_right ..)
  · omega

def PrimaryHit (ρ : K →+* k) (f : Family) (R : Form k) (E : Type) [Field E]
    [Algebra (Polynomial k) E] [IsFractionRing (Polynomial k) E] : Prop :=
  ∃ H, Excess f (fieldJet E ρ f) R 1 H primary ∧
    (Raw.index H ≤ 12 ∧ H.totalDegree ≤ broad.limit (Raw.index H))

def LightTransfer (ρ : K →+* k) (E : Type) [Field E] [Algebra (Polynomial k) E]
    [IsFractionRing (Polynomial k) E] : Prop :=
  ∀ {f : Family} {R H : Form k} {D : Polynomial k} {S : Banner.Axis k},
    Swell.Trace ρ f D S → Source ρ f R E → Fits f 132078 →
    Rich f (fieldJet E ρ f) R H (price7110 H.totalDegree (Raw.index H)) →
    possible lightBand H.totalDegree (Raw.index H) →
    (hits f (fieldJet E ρ f) H).card ≤ primary.price (Raw.index H) → PrimaryHit ρ f R E

end Aster71.Contact
end
