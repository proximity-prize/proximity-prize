import ProximityPrize.SubmissionLower.Arc202
set_option Elab.async true
set_option autoImplicit false
set_option linter.unusedSectionVars false
/- AsterSampleStage71 -/
section
/-! Filtering by physical height gives the required multiplicity and short-equation certificates at the two scales. -/
set_option maxHeartbeats 1000000
set_option maxRecDepth 16000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Contact.Grove
open Aster71.Contact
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

def heightAt (m j : ℕ) := m*178460-46499*j

def tier (E : Type) [Field E] [Algebra (Polynomial k) E] (ρ : K →+* k)
    (fam : Family) (m a w j : ℕ) :=
  strata E (grid ρ) (word ρ fam) m a w 131961 (heightAt m j)

variable [CharP k 2130706433]

variable (fit : Fits fam 131961)
include fit in
theorem vault_order (hf : F ∈ vault (grid ρ) (word ρ fam) m a w w 131961 (heightAt m j))
    (hz : z ∈ fam.labels) : toE F ∈ thick (fieldJet E ρ fam z) (j+1) := by
  by_cases hh : 0 < heightAt m j
  · obtain ⟨hp,ha⟩ := mem_vault.mp hf
    have ht := ((physical_iff hh).mp hp).2
    exact sample_order (g:=46499) hz (fit z hz) (by decide) (Nat.lt_sub_iff_add_lt.mp ht) ha
  rw [Nat.eq_zero_of_not_pos hh,vault_zero,Submodule.mem_bot] at hf
  rw [hf,map_zero]
  exact zero_mem _

theorem tier_stage (ρ : K →+* k) (fam : Family) (fit : Fits fam 131961) (m a w j : ℕ) :
    Stage fam.labels (fieldJet E ρ fam) a w (j+1) (tier E ρ fam m a w j) := by
  refine ⟨strata_cap,?_⟩
  intro R hR z hz
  have hs : tier E ρ fam m a w j ≤ (thick (fieldJet E ρ fam z) (j+1)).restrictScalars E := by
    apply Submodule.span_le.mpr
    rintro _ ⟨F,hF,rfl⟩
    exact vault_order fit hF hz
  exact hs hR

theorem tier_bill (ρ : K →+* k) (fam : Family) (fit : Fits fam 131961) (m a w : ℕ) :
    columns a w w 131961 (m*178460) ≤
      262144*cost a w w m + 46499*∑ j ∈ range a,finrank E (tier E ρ fam m a w j) := by
  have h := vault_bound (grid ρ) (word ρ fam) m a w w 131961 (m*178460)
  rw [IRSProfile.card_index] at h
  refine h.trans (Nat.add_le_add_left ?_ _)
  apply tally (fun n => finrank k (vault (grid ρ) (word ρ fam) m a w w 131961 n))
    (fun j => finrank E (tier E ρ fam m a w j)) (m*178460) 46499 a
  · rw [vault_zero,finrank_bot]
  · exact fun j i hi => strata_step hi
  obtain ⟨z,hz,_⟩ := fam.pair
  rw [(tier_stage ρ fam fit m a w a).small (Nat.lt_succ_self _) ⟨z,hz⟩,finrank_bot]

theorem step_scalar {r a b n : ℕ} {s : ℚ} (he : 46499*s=(r:ℚ))
    (hh : a+r ≤ b) (ht : b ≤ a+46499*n) : s ≤ (n:ℚ) := by
  apply le_of_mul_le_mul_left _ (by decide : (0:ℚ)<46499)
  rw [he]
  have hx : r ≤ 46499*n := Nat.le_of_add_le_add_left (hh.trans ht)
  exact_mod_cast hx


def fund : ℚ := 900701692677394392566/46499
theorem enough : 262144*cost 15988 6891 6891 11930 + 900701692677394392566 ≤
    columns 15988 6891 6891 131961 (11930*178460) := by
  rewrite [Biv.reserve_cost,Biv.linear_fast (by decide) (by decide)]
  decide +kernel

def supply (ρ : K →+* k) (fam : Family) (fit : Fits fam 131961) :
    Supply fam.labels (fieldJet E ρ fam) 15988 6891 15988 (fun _ _ => True) fund where
  spaces := tier E ρ fam 11930 15988 6891
  proper := fun j _ => tier_stage ρ fam fit 11930 15988 6891 j
  rows := fun _ _ _ _ => Submodule.subset_span trivial
  lower := step_scalar (by unfold fund;norm_num) enough (tier_bill ρ fam fit 11930 15988 6891)
end Aster71.Contact.Grove
end
end
/- AsterGroveAfford71 -/
section
/-! Connection from checked width intervals to the actual size of a factor, using either one or two physical scales. -/
set_option maxHeartbeats 900000
set_option maxRecDepth 14000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Layers
open MvPolynomial Finset Module Koala73.Geometry Koala73.Loom Census Koala73.Protocol
open scoped Classical Pointwise
local notation "Coord" => Fin 4

variable {E : Type} [Field E] [Infinite E] [CharP E 2130706433]
  {k : Type} [Field k] [Algebra (Polynomial k) E] [IsFractionRing (Polynomial k) E]
  {H F G D : MvPolynomial Coord E} {x : Coord → E}
  {B : Box Coord} {b u i j m n a w q r t z l v : ℕ}
  {f : Family} {T S : Finset K} {y : K → Coord → E} {e : K → ℕ}
  {A C₀ σ s : ℚ}

local notation "ν" => algebraMap (Polynomial k) E

def GrovePlain (b u r t z n : ℕ) :=
  Licensed 15988 6891 b u r t z n (116700^2) Contact.Grove.fund

def GroveAfford (b u r t z n : ℕ) :=
  GrovePlain b u r t z n ∨
    ((occupancy 7619 3284 b u r t z 7619:ℚ) < shortSum ∧
      Licensed 15988 6891 b u r t z n 7700000000 Contact.Grove.fund)

namespace Full
variable (h : Full f y H b u T)
variable (stock : Supply f.labels y 15988 6891 15988 (fun _ _ => True) Contact.Grove.fund)
include h stock

theorem grove_plain (g : Setup f y) (hp : Prior D f.labels y 15988 6891 r t z)
    (hd : ∀ x ∈ T,eval (y x) D ≠ 0)
    (ha : Accessible (Ideal.span {H})) (h₀ : 0 < n)
    (he : GrovePlain b u r t z n) : T.card < n := by
  by_contra! hn
  obtain ⟨S,hS,hs⟩ := exists_subset_card_eq hn
  refine Licensed.deny he stock hp h.toTypeCap h.active h.derivative ha
    (by positivity) (hS.trans h.inside) hs (card_pos.mp (hs.symm ▸ h₀))
    (fun x hx => hd x (hS hx)) (fun x hx => h.vanishes x (hS hx)) ?_
  intro B l hb e ho hw
  have hj := g.jets.sub (hS.trans h.inside) (le_refl (3 : Coord))
  exact hb.scene g.rates (by decide) hj ho hw (by positivity)
    (hb.ordinary g.rates (by decide) hj)

theorem grove_afford (g : Concrete k f y) (hp : Prior D f.labels y 15988 6891 r t z)
    (hd : ∀ x ∈ T,eval (y x) D ≠ 0)
    (ha : Accessible (Ideal.span {H})) (hR : PolyBox k m H)
    (hm : m ≤ 1100000000) (h₀ : 0 < n) (he : GroveAfford b u r t z n) :
    T.card < n := by
  rcases he with he|⟨hs₀,he⟩
  · exact h.grove_plain stock g.toSetup hp hd ha h₀ he
  have hx := g.supply'.auxiliary (hp.narrow (by decide) (by decide) le_rfl le_rfl le_rfl)
    h.toTypeCap h.derivative (h.coprime hd) (by decide) hs₀
  by_contra! hn
  obtain ⟨S,hS,hs⟩ := exists_subset_card_eq hn
  refine Licensed.deny he stock hp h.toTypeCap h.active h.derivative ha
    (by positivity) (hS.trans h.inside) hs (card_pos.mp (hs.symm ▸ h₀))
    (fun x hx => hd x (hS hx)) (fun x hx => h.vanishes x (hS hx)) ?_
  intro B l hb e ho hw
  have hj := g.jets_at (hS.trans h.inside)
  exact hb.scene g.rates (by decide) hj ho hw (by positivity)
    (hb.solid g.rates g.properties hj hR hm (by
      obtain ⟨F,hF,hdeg,hsf,hv⟩ := hx.subset (hS.trans h.inside)
      exact ⟨F,hF,hdeg.trans (by decide),hsf,hv⟩))

end Full
end Aster71.Layers
end
end
