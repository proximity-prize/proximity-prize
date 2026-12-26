-- LargeSupply
import ProximityPrize.SubmissionLower.BevelFree
import ProximityPrize.SubmissionLower.JointRows
import ProximityPrize.SubmissionLower.MixedChain
import ProximityPrize.SubmissionLower.Bentcrop6_8
import ProximityPrize.SubmissionLower.Bentdouble6_13_2
import ProximityPrize.SubmissionLower.Bentcrop6_6
import ProximityPrize.SubmissionLower.Bentcrop6_7
import ProximityPrize.SubmissionLower.Bentdouble6_13_3
set_option linter.all false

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


def wide_freshSum : ℚ := 4639989071796005336139306425466/46339

structure wide_OpeningSurplus : Prop where
  two : 3*columns 1440000 236497 236497 132034 (1071284*178373) +
      3*columns 1420072 215781 215781 132034 (1071284*178373) +
      3*columns 1399410 194450 194450 132034 (1071284*178373) +
      3*columns 1378108 172396 172396 132034 (1071284*178373) +
      3*columns 1355703 148684 148684 132034 (1071284*178373) +
      3*columns 1330788 121103 121103 132034 (1071284*178373) +
      3*columns 1300693 85348 85348 132034 (1071284*178373) +
        262144*cost 1440000 630000 630000 1071284 + 4639989071796005336139306425466 ≤
    columns 1440000 630000 630000 132034 (1071284*178373) +
        3*columns 1420072 236497 236497 132034 (1071284*178373) +
      3*columns 1399410 215781 215781 132034 (1071284*178373) +
      3*columns 1378108 194450 194450 132034 (1071284*178373) +
      3*columns 1355703 172396 172396 132034 (1071284*178373) +
      3*columns 1330788 148684 148684 132034 (1071284*178373) +
      3*columns 1300693 121103 121103 132034 (1071284*178373) +
      3*columns 1260183 85348 85348 132034 (1071284*178373) +
        262144*3046606698922688038004371
theorem wide_early_scalar {r a b n : ℕ} {s : ℚ} (he : 46339*s≤(r:ℚ))
    (hh : a+r ≤ b) (ht : b ≤ a+46339*n) : s ≤ (n:ℚ) := by
  apply le_of_mul_le_mul_left _ (by decide : (0:ℚ)<46339)
  apply he.trans
  have hx : r ≤ 46339*n := Nat.le_of_add_le_add_left (hh.trans ht)
  exact_mod_cast hx

variable [CharP k 2130706433] [CharP E 2130706433] [Infinite E]

theorem wide_early_bill (ρ : K →+* k) (fam : Family)
    (hdeg : ∀ {z}, z ∈ fam.labels → (fam.g z).natDegree ≤ 132034) :
    columns 1440000 630000 630000 132034 (1071284*178373) +
        3*columns 1420072 236497 236497 132034 (1071284*178373) +
      3*columns 1399410 215781 215781 132034 (1071284*178373) +
      3*columns 1378108 194450 194450 132034 (1071284*178373) +
      3*columns 1355703 172396 172396 132034 (1071284*178373) +
      3*columns 1330788 148684 148684 132034 (1071284*178373) +
      3*columns 1300693 121103 121103 132034 (1071284*178373) +
      3*columns 1260183 85348 85348 132034 (1071284*178373) +
        262144*3046606698922688038004371 ≤
      3*columns 1440000 236497 236497 132034 (1071284*178373) +
      3*columns 1420072 215781 215781 132034 (1071284*178373) +
      3*columns 1399410 194450 194450 132034 (1071284*178373) +
      3*columns 1378108 172396 172396 132034 (1071284*178373) +
      3*columns 1355703 148684 148684 132034 (1071284*178373) +
      3*columns 1330788 121103 121103 132034 (1071284*178373) +
      3*columns 1300693 85348 85348 132034 (1071284*178373) +
        262144*cost 1440000 630000 630000 1071284 +
        46339*∑ j ∈ range 1440000,finrank E (firstTier E ρ fam 1071284 1440000 630000 j) := by
  have h := LargeCut.corner_bound (grid ρ) (word ρ fam) 132034 (1071284*178373)
  rw [IRSProfile.card_index] at h
  refine h.trans (Nat.add_le_add_left ?_ _)
  apply tally (fun n => finrank k (vault (grid ρ) (word ρ fam) 1071284 1440000 630000 630000 132034 n))
    (fun j => finrank E (firstTier E ρ fam 1071284 1440000 630000 j)) (1071284*178373) 46339 1440000
  · rw [vault_zero,finrank_bot]
  · exact fun j i hi => strata_step hi
  obtain ⟨z,hz,_⟩ := fam.pair
  rw [(firstStage ρ fam hdeg 1071284 1440000 630000 1440000).small (Nat.lt_succ_self _) ⟨z,hz⟩,finrank_bot]

def wide_early_supply (h : wide_OpeningSurplus) (ρ : K →+* k) (fam : Family)
    (hdeg : ∀ {z}, z ∈ fam.labels → (fam.g z).natDegree ≤ 132034) :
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


section LaunchReach
set_option autoImplicit false
set_option maxHeartbeats 11000000
set_option maxRecDepth 50000
set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSectionVars false
noncomputable section
namespace Aster71.Tests
open Layers Raw Census Finset Contact
variable {a b u v i j m n l r t z s w d c A f κ h k p q ε L₀ : ℕ} {W V : Trial} {D : Window} {x : ℚ}

def reachBudget := 100131402744901817823848301

theorem reachHorizontalI (hq : 0 < q) (hh : 1440003*20*q ≤ p*s) :
    ((1440000+3:ℕ):ℚ)*20 ≤ (p:ℚ)/q*s := by
  have hq' : (0:ℚ) < q := by exact_mod_cast hq
  rw [div_mul_eq_mul_div,le_div_iff₀ hq']
  exact_mod_cast hh

theorem reachVerticalI (hq : 0 < q) (hh : 630003*q ≤ p*v) :
    ((630000+3:ℕ):ℚ) ≤ (p:ℚ)/q*v := by
  have hq' : (0:ℚ) < q := by exact_mod_cast hq
  rw [div_mul_eq_mul_div,le_div_iff₀ hq']
  exact_mod_cast hh

theorem reachBudget_lt : (reachBudget:ℚ) < wide_freshSum := by norm_num [reachBudget,wide_freshSum]

def reachValidI (A h k c z d f κ n l j : ℕ) :=
  0 < h ∧ 0 < k ∧ 0 < d ∧ 0 < f ∧
    scanSlope reachBudget A h k z d f κ n 0 (openingSlopes j) = true

instance : Decidable (reachValidI A h k c z d f κ n l j) := by unfold reachValidI;infer_instance
theorem reachValidI.sound (hv : reachValidI A h k c z d f κ n l j) :
    Valid h k c z ((d:ℚ)/f) n l A κ wide_freshSum := by
  obtain ⟨h₁,h₂,h₃,h₄,h₅⟩ := hv
  exact scanSlope.valid h₅ h₁ h₃ h₄ reachBudget_lt c l

def reachGateI (b u r t z n m L₀ s f κ ε p q j : ℕ) :=
  let k := mv b u s b u
  let c := mv b u s r t
  let y := mv b u s 1440003 630003
  0 < b ∧ 0 < u ∧ z*b ≤ 1440000 ∧ z*u ≤ 630000 ∧
    33*vRate u ≤ s ∧ 40*b ≤ s+40 ∧ k ≤ κ ∧
    0 < q ∧ 1440003*20*q ≤ p*s ∧ 630003*q ≤ p*vRate u ∧
    117200*y*p*min (6*(720*n)+3*κ*f) (12*(720*n)+κ*f) ≤ ε^2*f*(q*6*f) ∧
    reachValidI (occI 1440000 630000 b u r t z) (hv b u s) k c (y+ε+z*c) (720*n) f κ (depthBound 1440000 r z L₀) m j

instance : Decidable (reachGateI b u r t z n m L₀ s f κ ε p q j) := by
  unfold reachGateI;dsimp only;infer_instance

theorem reachGateI.sound (hg : reachGateI b u r t z n m L₀ s f κ ε p q j) :
    Gate 1440000 630000 b u r t z n m L₀ s f κ ε ((p:ℚ)/q) wide_freshSum := by
  obtain ⟨hb,hu,ha,hw,hs,hb',hk,hq,hh,ht,he,hg'⟩ := hg
  refine ⟨by exact_mod_cast hs,by exact_mod_cast hb',?_,?_,
    reachHorizontalI hq hh,reachVerticalI hq ht,?_,?_,le_rfl⟩
  · rw [←hv_eq hs]
    exact_mod_cast hg'.1
  · rw [←mv_eq hs]
    exact_mod_cast hk
  · rw [←mv_eq hs]
    exact improvedMargin hg'.2.2.2.1 hq he
  rw [←hv_eq hs,←mv_eq hs,←mv_eq hs,←mv_eq hs,density_eq,
    ←occI_eq hb hu ha hw]
  have hh' : Valid (hv b u s) (mv b u s b u) (mv b u s r t)
      (↑(mv b u s 1440003 630003+ε+z*mv b u s r t:ℕ)) ((↑(720*n:ℕ):ℚ)/f)
      (depthBound 1440000 r z L₀) m (occI 1440000 630000 b u r t z) κ wide_freshSum := reachValidI.sound hg'
  simp only [Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat] at hh' ⊢
  intro J
  exact hh'
def reachWindowI (D : Window) (u r t z n f : ℕ) :=
  let κ := max (mv D.lo u D.left D.lo u) (mv D.hi u D.right D.hi u)
  let s := min D.left D.right
  let v := vRate u
  let p := max (1440003*20*v) (630003*s)
  let q := s*v
  D.hi ≤ 220 ∧ 0 < D.eps ∧
    reachGateI D.lo u r t z n D.hi D.lo D.left f κ D.eps p q D.first ∧
    reachGateI D.hi u r t z n D.hi D.lo D.right f κ D.eps p q D.last

instance : Decidable (reachWindowI D u r t z n f) := by
  unfold reachWindowI;dsimp only;infer_instance

theorem reachWindowI.sound (h : reachWindowI D u r t z n f) (hu : 3 ≤ u) (hl : D.lo ≤ b) (hv : b ≤ D.hi) :
    Licensed 1440000 630000 b u r t z n f wide_freshSum := by
  obtain ⟨ha,hb,h₁,h₂⟩ := h
  exact Licensed.between h₁.1 h₁.sound h₂.sound (by positivity) (by positivity) hu ha hl hv

theorem reach219x93 :
    Licensed 1440000 630000 219 93 0 0 0 (2695*93*1000000000000) (peakFee 219 93) wide_freshSum := by
  have hh : reachWindowI ⟨219,219,8720,8720,3705282675244,1219,1219⟩ 93 0 0 0 (2695*93*1000000000000) (peakFee 219 93) := by decide +kernel
  exact hh.sound (by decide) le_rfl le_rfl

theorem reach220x93 :
    Licensed 1440000 630000 220 93 0 0 0 (2695*93*1000000000000) (peakFee 220 93) wide_freshSum := by
  have hh : reachWindowI ⟨220,220,8760,8760,3717510789349,1220,1220⟩ 93 0 0 0 (2695*93*1000000000000) (peakFee 220 93) := by decide +kernel
  exact hh.sound (by decide) le_rfl le_rfl

end Aster71.Tests
end
end LaunchReach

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
  unfold widePair at hp₁
  rcases hp₁ with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · exact Licensed.deny reach219x93 hw hpw hH hi hd ha hf hS hn hS' hD hX hc
  · exact Licensed.deny reach220x93 hw hpw hH hi hd ha hf hS hn hS' hD hX hc
end Aster71.Layers
end
end OpeningDeny
