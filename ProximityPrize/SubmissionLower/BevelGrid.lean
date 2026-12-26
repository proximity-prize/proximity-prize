-- LargeSupply
import ProximityPrize.SubmissionLower.BevelFree
import ProximityPrize.SubmissionLower.JointRows
import ProximityPrize.SubmissionLower.MixedChain
import ProximityPrize.SubmissionLower.Bentcrop6_8
import ProximityPrize.SubmissionLower.Bentdouble6_13_2
import ProximityPrize.SubmissionLower.Bentcrop6_6
import ProximityPrize.SubmissionLower.Bentcrop6_7
import ProximityPrize.SubmissionLower.Bentdouble6_13_3

set_option autoImplicit false

section LargeSupply
set_option autoImplicit false
set_option maxHeartbeats 3200000
set_option maxRecDepth 30000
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


def wide_freshSum : ℚ := 4662191073500753621261390927422/46340

structure wide_OpeningSurplus : Prop where
  two : 3*columns 1440000 236497 236497 132042 (1071284*178382) +
      3*columns 1420072 215781 215781 132042 (1071284*178382) +
      3*columns 1399410 194450 194450 132042 (1071284*178382) +
      3*columns 1378108 172396 172396 132042 (1071284*178382) +
      3*columns 1355703 148684 148684 132042 (1071284*178382) +
      3*columns 1330788 121103 121103 132042 (1071284*178382) +
      3*columns 1300693 85348 85348 132042 (1071284*178382) +
        262144*cost 1440000 630000 630000 1071284 + 4662191073500753621261390927422 ≤
    columns 1440000 630000 630000 132042 (1071284*178382) +
        3*columns 1420072 236497 236497 132042 (1071284*178382) +
      3*columns 1399410 215781 215781 132042 (1071284*178382) +
      3*columns 1378108 194450 194450 132042 (1071284*178382) +
      3*columns 1355703 172396 172396 132042 (1071284*178382) +
      3*columns 1330788 148684 148684 132042 (1071284*178382) +
      3*columns 1300693 121103 121103 132042 (1071284*178382) +
      3*columns 1260183 85348 85348 132042 (1071284*178382) +
        262144*3046606698922688038004371
theorem wide_early_scalar {r a b n : ℕ} {s : ℚ} (he : 46340*s≤(r:ℚ))
    (hh : a+r ≤ b) (ht : b ≤ a+46340*n) : s ≤ (n:ℚ) := by
  apply le_of_mul_le_mul_left _ (by decide : (0:ℚ)<46340)
  apply he.trans
  have hx : r ≤ 46340*n := Nat.le_of_add_le_add_left (hh.trans ht)
  exact_mod_cast hx

variable [CharP k 2130706433] [CharP E 2130706433] [Infinite E]

theorem wide_early_bill (ρ : K →+* k) (fam : Family)
    (hdeg : ∀ {z}, z ∈ fam.labels → (fam.g z).natDegree ≤ 132042) :
    columns 1440000 630000 630000 132042 (1071284*178382) +
        3*columns 1420072 236497 236497 132042 (1071284*178382) +
      3*columns 1399410 215781 215781 132042 (1071284*178382) +
      3*columns 1378108 194450 194450 132042 (1071284*178382) +
      3*columns 1355703 172396 172396 132042 (1071284*178382) +
      3*columns 1330788 148684 148684 132042 (1071284*178382) +
      3*columns 1300693 121103 121103 132042 (1071284*178382) +
      3*columns 1260183 85348 85348 132042 (1071284*178382) +
        262144*3046606698922688038004371 ≤
      3*columns 1440000 236497 236497 132042 (1071284*178382) +
      3*columns 1420072 215781 215781 132042 (1071284*178382) +
      3*columns 1399410 194450 194450 132042 (1071284*178382) +
      3*columns 1378108 172396 172396 132042 (1071284*178382) +
      3*columns 1355703 148684 148684 132042 (1071284*178382) +
      3*columns 1330788 121103 121103 132042 (1071284*178382) +
      3*columns 1300693 85348 85348 132042 (1071284*178382) +
        262144*cost 1440000 630000 630000 1071284 +
        46340*∑ j ∈ range 1440000,finrank E (firstTier E ρ fam 1071284 1440000 630000 j) := by
  have h := LargeCut.corner_bound (grid ρ) (word ρ fam) 132042 (1071284*178382)
  rw [IRSProfile.card_index] at h
  refine h.trans (Nat.add_le_add_left ?_ _)
  apply tally (fun n => finrank k (vault (grid ρ) (word ρ fam) 1071284 1440000 630000 630000 132042 n))
    (fun j => finrank E (firstTier E ρ fam 1071284 1440000 630000 j)) (1071284*178382) 46340 1440000
  · rw [vault_zero,finrank_bot]
  · exact fun j i hi => strata_step hi
  obtain ⟨z,hz,_⟩ := fam.pair
  rw [(firstStage ρ fam hdeg 1071284 1440000 630000 1440000).small (Nat.lt_succ_self _) ⟨z,hz⟩,finrank_bot]

def wide_early_supply (h : wide_OpeningSurplus) (ρ : K →+* k) (fam : Family)
    (hdeg : ∀ {z}, z ∈ fam.labels → (fam.g z).natDegree ≤ 132042) :
    Supply fam.labels (fieldJet E ρ fam) 1440000 630000 1440000 (fun _ _ => True) wide_freshSum where
  spaces := firstTier E ρ fam 1071284 1440000 630000
  proper := fun j _ => firstStage ρ fam hdeg 1071284 1440000 630000 j
  rows := fun _ _ _ _ => Submodule.subset_span trivial
  lower := wide_early_scalar (by unfold wide_freshSum;norm_num) h.two (wide_early_bill ρ fam hdeg)


end Aster71.Contact
end
noncomputable section
namespace Aster71.Biv
open Finset Contact
set_option maxHeartbeats 4500000 in
set_option maxRecDepth 300000 in
theorem wide_launch_surplus : Contact.wide_OpeningSurplus := by
  constructor
  rewrite [large_cost,
    linear_fast (by decide) (by decide),
    linear_fast (by decide) (by decide),
    linear_fast (by decide) (by decide),
    linear_fast (by decide) (by decide),
    linear_fast (by decide) (by decide),
    linear_fast (by decide) (by decide),
    linear_fast (by decide) (by decide),
    linear_fast (by decide) (by decide),
    linear_fast (by decide) (by decide),
    linear_fast (by decide) (by decide),
    linear_fast (by decide) (by decide),
    linear_fast (by decide) (by decide),
    linear_fast (by decide) (by decide),
    linear_fast (by decide) (by decide),
    linear_fast (by decide) (by decide)]
  decide +kernel

end Aster71.Biv
end
end LargeSupply

section OpeningDeny
set_option autoImplicit false
set_option maxHeartbeats 1800000
noncomputable section
namespace Aster71.Layers
open MvPolynomial Finset Module Koala73.Geometry Koala73.Loom Census Contact Tests
open scoped Classical Pointwise
local notation "Coord" => Fin 4
variable {E J : Type} [Field E] [Infinite E]
  {H D : MvPolynomial Coord E} {b u n : ℕ}
  {T S : Finset J} {y : J → Coord → E} {P : ℕ → MvPolynomial Coord E → Prop}
theorem openingDeny (h : Licensed 144500 63000 b u 0 0 0 n (peakFee b u) freshSum ∨
      (widePair b u ∧ n = 2695*u*1000000000000))
    (hh : Supply T y 144500 63000 144500 P freshSum) (hp : Prior D T y 144500 63000 0 0 0)
    (hw : Supply T y 1440000 630000 1440000 P wide_freshSum)
    (hpw : Prior D T y 1440000 630000 0 0 0)
    (hH : TypeCap H b u) (hi : 3 ∈ H.vars) (hd : pderiv 3 H ≠ 0)
    (ha : Accessible (Ideal.span {H})) (hf : 0 < (peakFee b u:ℚ))
    (hS : S ⊆ T) (hn : S.card = n) (hS' : S.Nonempty)
    (hD : ∀ x ∈ S,eval (y x) D ≠ 0)
    (hX : ∀ x ∈ S,eval (y x) H = 0)
    (hc : ∀ {B : Box Coord} {l : ℕ}, Band B H b u (sRate b u) (vRate u) l →
      ∀ e : J → ℕ, (∀ x ∈ S,H ∈ thick (y x) (e x)) → 0 < ∑ x ∈ S,e x →
        B.Scene H S y e ((peakFee b u:ℚ)/(l:ℚ)^2) (117200/(l:ℚ))) : False := by
  rcases h with he|⟨hp₁,rfl⟩
  · exact Licensed.deny he hh hp hH hi hd ha hf hS hn hS' hD hX hc
  have hσ : (100608352902476340553763291:ℚ) ≤ wide_freshSum := by norm_num [wide_freshSum]
  unfold widePair at hp₁
  rcases hp₁ with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · have hfee : peakFee 217 89 = 5947682640 := by decide +kernel
    rw [hfee,Nat.cast_ofNat] at hc
    exact B217U89_deny hσ hw hpw hH hi hd ha hS hn hS' hD hX hc
  · have hfee : peakFee 217 92 = 5774396940 := by decide +kernel
    rw [hfee,Nat.cast_ofNat] at hc
    exact B217U92_deny hσ hw hpw hH hi hd ha hS hn hS' hD hX hc
  · have hfee : peakFee 215 93 = 5769155410 := by decide +kernel
    rw [hfee,Nat.cast_ofNat] at hc
    exact B215U93_deny hσ hw hpw hH hi hd ha hS hn hS' hD hX hc
  · have hfee : peakFee 216 93 = 5769155410 := by decide +kernel
    rw [hfee,Nat.cast_ofNat] at hc
    exact B216U93_deny hσ hw hpw hH hi hd ha hS hn hS' hD hX hc
  · have hfee : peakFee 217 93 = 5769155410 := by decide +kernel
    rw [hfee,Nat.cast_ofNat] at hc
    exact B217U93_deny hσ hw hpw hH hi hd ha hS hn hS' hD hX hc
end Aster71.Layers
end
end OpeningDeny
