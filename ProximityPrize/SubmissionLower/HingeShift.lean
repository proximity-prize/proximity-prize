import ProximityPrize.SubmissionLower.BevelPoint
import ProximityPrize.SubmissionLower.Slateord10_8
import ProximityPrize.SubmissionLower.Arc037
set_option linter.all false
set_option Elab.async false

section AgMerge_JointRows
set_option autoImplicit false
set_option maxHeartbeats 2100000
set_option maxRecDepth 24000
set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 4800000
set_option maxRecDepth 30000
noncomputable section
namespace Aster71.Contact.ShortCut
open Aster71.Biv Module
theorem first_178382 :
    3*columns 7619 1199 1199 132040 (5684*178353) +
      3*columns 7556 1128 1128 132040 (5684*178353) +
      3*columns 7483 1047 1047 132040 (5684*178353) +
      3*columns 7399 952 952 132040 (5684*178353) +
      3*columns 7302 842 842 132040 (5684*178353) +
      3*columns 7190 713 713 132040 (5684*178353) +
      3*columns 7062 556 556 132040 (5684*178353) +
        262144*cost 7619 3284 3284 5684 + 16754851927405605936 ≤
    columns 7619 3284 3284 132040 (5684*178353) +
        3*columns 7556 1199 1199 132040 (5684*178353) +
      3*columns 7483 1128 1128 132040 (5684*178353) +
      3*columns 7399 1047 1047 132040 (5684*178353) +
      3*columns 7302 952 952 132040 (5684*178353) +
      3*columns 7190 842 842 132040 (5684*178353) +
      3*columns 7062 713 713 132040 (5684*178353) +
      3*columns 6915 556 556 132040 (5684*178353) +
        262144*8947782165515 := by
  rewrite [primary_cost,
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

private theorem combine_first {x y u v p q : ℕ}
    (ha : u+v+p ≤ x+y) (hb : x+y ≤ u+v+q) : p ≤ q :=
  Nat.le_of_add_le_add_left (ha.trans hb)

theorem firstRank {k ι : Type} [Field k] [Fintype ι]
    (pin msg : ι → k) (hc : Fintype.card ι = 262144) :
    16754851927405605936 ≤ finrank k (vault pin msg 5684 7619 3284 3284 132040 (5684*178353)) := by
  have h := corner_bound pin msg 132040 (5684*178353)
  rw [hc] at h
  exact combine_first first_178382 h

end Aster71.Contact.ShortCut
end
section
/-! The smaller interpolation scale produces an independent physical equation of degree at most 7619. -/
set_option maxHeartbeats 900000
set_option maxRecDepth 14000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Layers
open MvPolynomial Finset Module Koala73.Geometry Koala73.Loom Census
open scoped Classical Pointwise

local notation "Coord" => Fin 4
variable {E J : Type} [Field E]
  {H F G D : MvPolynomial Coord E} {x : Coord → E}
  {B : Box Coord} {V : Submodule E (MvPolynomial Coord E)}
  {b u i j m n a w q r t z : ℕ}
  {T S : Finset J} {y : J → Coord → E} {e : J → ℕ}
  {A C : ℚ}

variable {k : Type} [Field k] [Algebra (Polynomial k) E]
  [CharP E 2130706433] {σ : ℚ}

def compactRow (k : Type) [Field k] [Algebra (Polynomial k) E] (T : Finset J)
    (y : J → Coord → E) (a j : ℕ) (F : MvPolynomial Coord E) :=
  F.totalDegree ≤ a ∧ WeightCap Fin.val 110 F ∧ ShortEq k F ∧ ∀ x ∈ T,F ∈ thick (y x) j

def compactWitness (k : Type) [Field k] [Algebra (Polynomial k) E] (T : Finset J)
    (y : J → Coord → E) (a : ℕ) (H : MvPolynomial Coord E) :=
  ∃ F,F ∉ Ideal.span {H} ∧ F.totalDegree ≤ a ∧ WeightCap Fin.val 110 F ∧ ShortEq k F ∧ ∀ x ∈ T,eval (y x) F = 0

theorem compactRow.lower (h : compactRow k T y a (j+1) F) : compactRow k T y a j F :=
  ⟨h.1,h.2.1,h.2.2.1,fun x hx => thick_anti _ (Nat.le_succ j) (h.2.2.2 _ hx)⟩

theorem compactRow.diff (h : compactRow k T y a (j+1) F) : compactRow k T y a j (pderiv 3 F) := by
  refine ⟨?_,((h.2.1.pd 3).mono (Nat.sub_le ..)),short_partial h.2.2.1,fun x hx => partial_thick 3 (h.2.2.2 x hx)⟩
  exact total_of_cap (((WeightCap.of_total h.1).pd _).mono (Nat.sub_le ..))

theorem compactRow.extract (h : compactRow k T y a (j+1) F) (hh : Prime H)
    (hd : pderiv 3 H ≠ 0) (hj : j < 2130706433) (hf : ¬H^(j+1) ∣ F) :
    compactWitness k T y a H := by
  induction j generalizing F with
  | zero =>
    rw [zero_add,pow_one] at hf
    refine ⟨F,fun he => hf (Ideal.mem_span_singleton.mp he),h.1,h.2.1,h.2.2.1,fun x hx => ?_⟩
    rw [←aeval_eq_eval,←thick_one]
    exact h.2.2.2 x hx
  | succ j ih =>
    by_cases hn : H^(j+1) ∣ F
    · exact ih h.diff (by omega) (drop_power hh hd (by omega) hj hf hn)
    exact ih h.lower (by omega) hn

theorem Supply.compactAux (h : Supply T y a w a (compactRow k T y a) σ)
    (hp : Prior D T y a w r t z) (hH : TypeCap H b u) (hd : pderiv 3 H ≠ 0)
    (hc : IsRelPrime D H) (ha : a ≤ 2130706433)
    (hs : (occupancy a w b u r t z a:ℚ) < σ) :
    compactWitness k T y a H := by
  obtain ⟨j,hj,F,hF,hn⟩ := h.extra hp hH hc hs
  exact hF.extract hH.prime hd (hj.trans_le ha) hn

end Aster71.Layers
end
end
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


def freshSum : ℚ := 44440254709763415145927916/46313

def firstHeight (m j : ℕ) := m*178353-46313*j

def firstTier (E : Type) [Field E] [Algebra (Polynomial k) E] (ρ : K →+* k)
    (fam : Family) (m a w j : ℕ) :=
  strata E (grid ρ) (word ρ fam) m a w 132040 (firstHeight m j)

theorem firstVault (hf : F ∈ vault (grid ρ) (word ρ fam) m a w w 132040 (firstHeight m j))
    (hdeg : ∀ {z}, z ∈ fam.labels → (fam.g z).natDegree ≤ 132040)
    (hz : z ∈ fam.labels) : toE F ∈ thick (fieldJet E ρ fam z) (j+1) := by
  by_cases hh : 0 < firstHeight m j
  · obtain ⟨hp,ha⟩ := mem_vault.mp hf
    have ht := ((physical_iff hh).mp hp).2
    exact sample_order (g:=46313) hz (hdeg hz) (by decide) (Nat.lt_sub_iff_add_lt.mp ht) ha
  rw [Nat.eq_zero_of_not_pos hh,vault_zero,Submodule.mem_bot] at hf
  rw [hf,map_zero]
  exact zero_mem _

theorem firstStage (ρ : K →+* k) (fam : Family)
    (hdeg : ∀ {z}, z ∈ fam.labels → (fam.g z).natDegree ≤ 132040) (m a w j : ℕ) :
    Stage fam.labels (fieldJet E ρ fam) a w (j+1) (firstTier E ρ fam m a w j) := by
  refine ⟨strata_cap,?_⟩
  intro R hR z hz
  have hs : firstTier E ρ fam m a w j ≤ (thick (fieldJet E ρ fam z) (j+1)).restrictScalars E := by
    apply Submodule.span_le.mpr
    rintro _ ⟨F,hF,rfl⟩
    exact firstVault hF hdeg hz
  exact hs hR

structure OpeningSurplus : Prop where
  two : 3*columns 144500 23527 23527 132040 (107530*178353) +
      3*columns 142598 21536 21536 132040 (107530*178353) +
      3*columns 140580 19412 19412 132040 (107530*178353) +
      3*columns 138418 17118 17118 132040 (107530*178353) +
      3*columns 136067 14592 14592 132040 (107530*178353) +
      3*columns 133453 11720 11720 132040 (107530*178353) +
      3*columns 130435 8225 8225 132040 (107530*178353) +
        262144*cost 144500 63000 63000 107530 + 44440254709763415145927916 ≤
    columns 144500 63000 63000 132040 (107530*178353) +
        3*columns 142598 23527 23527 132040 (107530*178353) +
      3*columns 140580 21536 21536 132040 (107530*178353) +
      3*columns 138418 19412 19412 132040 (107530*178353) +
      3*columns 136067 17118 17118 132040 (107530*178353) +
      3*columns 133453 14592 14592 132040 (107530*178353) +
      3*columns 130435 11720 11720 132040 (107530*178353) +
      3*columns 126643 8225 8225 132040 (107530*178353) +
        262144*29405339901726933349
theorem early_scalar {r a b n : ℕ} {s : ℚ} (he : 46313*s≤(r:ℚ))
    (hh : a+r ≤ b) (ht : b ≤ a+46313*n) : s ≤ (n:ℚ) := by
  apply le_of_mul_le_mul_left _ (by decide : (0:ℚ)<46313)
  apply he.trans
  have hx : r ≤ 46313*n := Nat.le_of_add_le_add_left (hh.trans ht)
  exact_mod_cast hx

variable [CharP k 2130706433] [CharP E 2130706433] [Infinite E]

theorem early_bill (ρ : K →+* k) (fam : Family)
    (hdeg : ∀ {z}, z ∈ fam.labels → (fam.g z).natDegree ≤ 132040) :
    columns 144500 63000 63000 132040 (107530*178353) +
        3*columns 142598 23527 23527 132040 (107530*178353) +
      3*columns 140580 21536 21536 132040 (107530*178353) +
      3*columns 138418 19412 19412 132040 (107530*178353) +
      3*columns 136067 17118 17118 132040 (107530*178353) +
      3*columns 133453 14592 14592 132040 (107530*178353) +
      3*columns 130435 11720 11720 132040 (107530*178353) +
      3*columns 126643 8225 8225 132040 (107530*178353) +
        262144*29405339901726933349 ≤
      3*columns 144500 23527 23527 132040 (107530*178353) +
      3*columns 142598 21536 21536 132040 (107530*178353) +
      3*columns 140580 19412 19412 132040 (107530*178353) +
      3*columns 138418 17118 17118 132040 (107530*178353) +
      3*columns 136067 14592 14592 132040 (107530*178353) +
      3*columns 133453 11720 11720 132040 (107530*178353) +
      3*columns 130435 8225 8225 132040 (107530*178353) +
        262144*cost 144500 63000 63000 107530 +
        46313*∑ j ∈ range 144500,finrank E (firstTier E ρ fam 107530 144500 63000 j) := by
  have h := MidCut.corner_bound (grid ρ) (word ρ fam) 132040 (107530*178353)
  rw [IRSProfile.card_index] at h
  refine h.trans (Nat.add_le_add_left ?_ _)
  apply tally (fun n => finrank k (vault (grid ρ) (word ρ fam) 107530 144500 63000 63000 132040 n))
    (fun j => finrank E (firstTier E ρ fam 107530 144500 63000 j)) (107530*178353) 46313 144500
  · rw [vault_zero,finrank_bot]
  · exact fun j i hi => strata_step hi
  obtain ⟨z,hz,_⟩ := fam.pair
  rw [(firstStage ρ fam hdeg 107530 144500 63000 144500).small (Nat.lt_succ_self _) ⟨z,hz⟩,finrank_bot]

def early_supply (h : OpeningSurplus) (ρ : K →+* k) (fam : Family)
    (hdeg : ∀ {z}, z ∈ fam.labels → (fam.g z).natDegree ≤ 132040) :
    Supply fam.labels (fieldJet E ρ fam) 144500 63000 144500 (fun _ _ => True) freshSum where
  spaces := firstTier E ρ fam 107530 144500 63000
  proper := fun j _ => firstStage ρ fam hdeg 107530 144500 63000 j
  rows := fun _ _ _ _ => Submodule.subset_span trivial
  lower := early_scalar (by unfold freshSum;norm_num) h.two (early_bill ρ fam hdeg)


theorem firstRow (hf : F ∈ physical k 7619 3284 3284 132040 n)
    (hn : n ≤ 5684*178353) : ShortEq k (toE F) := by
  refine ⟨F,10903,5684*178353+50*7619,⟨?_,?_⟩,by decide,rfl⟩
  · intro x hx
    obtain ⟨he,ht⟩ := phys_mem.mp hf x hx
    have hd := (entry.mp he).1
    omega
  intro x hx
  obtain ⟨hd,hw,_⟩ := entry.mp (phys_mem.mp hf x hx).1
  exact Nat.add_le_add hd hw
theorem firstShort (ρ : K →+* k) (fam : Family)
    (hdeg : ∀ {z}, z ∈ fam.labels → (fam.g z).natDegree ≤ 132040) (j : ℕ) :
    firstTier E ρ fam 5684 7619 3284 j ≤
      Submodule.span E {F | brief k fam.labels (fieldJet E ρ fam) 7619 (j+1) F} := by
  apply Submodule.span_mono
  rintro _ ⟨F,hF,rfl⟩
  exact ⟨(flat_mem.mp (vault_cap (E:=E) hF)).1,
    Finset.sup_le_iff.mp (flat_mem.mp (vault_cap (E:=E) hF)).2,
    firstRow (mem_vault.mp hF).1 (Nat.sub_le ..),fun z hz => firstVault hF hdeg hz⟩
theorem firstBill (ρ : K →+* k) (fam : Family)
    (hdeg : ∀ {z}, z ∈ fam.labels → (fam.g z).natDegree ≤ 132040) (m a w : ℕ) :
    finrank k (vault (grid ρ) (word ρ fam) m a w w 132040 (m*178353)) ≤
      46313*∑ j ∈ range a,finrank E (firstTier E ρ fam m a w j) := by
  apply tally (fun n => finrank k (vault (grid ρ) (word ρ fam) m a w w 132040 n))
    (fun j => finrank E (firstTier E ρ fam m a w j)) (m*178353) 46313 a
  · rw [vault_zero,finrank_bot]
  · exact fun j i hi => strata_step hi
  obtain ⟨z,hz,_⟩ := fam.pair
  rw [(firstStage ρ fam hdeg m a w a).small (Nat.lt_succ_self _) ⟨z,hz⟩,finrank_bot]
def tinySum : ℚ := 16754851927405605936/46313

def tiny_supply (ρ : K →+* k) (fam : Family)
    (hdeg : ∀ {z}, z ∈ fam.labels → (fam.g z).natDegree ≤ 132040) :
    Supply fam.labels (fieldJet E ρ fam) 7619 3284 7619
      (brief k fam.labels (fieldJet E ρ fam) 7619) tinySum where
  spaces := firstTier E ρ fam 5684 7619 3284
  proper := fun j _ => firstStage ρ fam hdeg 5684 7619 3284 j
  rows := fun j _ => firstShort ρ fam hdeg j
  lower := by
    have hr := (ShortCut.firstRank (grid ρ) (word ρ fam) IRSProfile.card_index).trans
      (firstBill (E:=E) ρ fam hdeg 5684 7619 3284)
    apply le_of_mul_le_mul_left _ (by decide : (0:ℚ)<46313)
    unfold tinySum
    rw [mul_div_cancel₀ _ (by decide : (46313:ℚ) ≠ 0)]
    exact_mod_cast hr


set_option maxHeartbeats 4000000 in
set_option maxRecDepth 30000 in
theorem compactRank {k ι : Type} [Field k] [Fintype ι] (pin msg : ι → k)
    (hc : Fintype.card ι = 262144) :
    10121023444 ≤ finrank k (vault pin msg 188 253 110 110 132040 (188*178353)) := by
  have h := vault_bound pin msg 188 253 110 110 132040 (188*178353)
  rw [hc] at h
  apply Nat.le_of_add_le_add_left (Nat.le_trans _ h)
  rewrite [Biv.linear_fast (by decide) (by decide),Biv.cost_fast (by decide)]
  decide +kernel

theorem smallRow (hf : F ∈ physical k 253 110 110 132040 n)
    (hn : n ≤ 188*178353) : ShortEq k (toE F) := by
  refine ⟨F,363,188*178353+50*253,⟨?_,?_⟩,by decide,rfl⟩
  · intro x hx
    obtain ⟨he,ht⟩ := phys_mem.mp hf x hx
    have hd := (entry.mp he).1
    omega
  intro x hx
  obtain ⟨hd,hw,_⟩ := entry.mp (phys_mem.mp hf x hx).1
  exact Nat.add_le_add hd hw
theorem smallShort (ρ : K →+* k) (fam : Family)
    (hdeg : ∀ {z}, z ∈ fam.labels → (fam.g z).natDegree ≤ 132040) (j : ℕ) :
    firstTier E ρ fam 188 253 110 j ≤
      Submodule.span E {F | compactRow k fam.labels (fieldJet E ρ fam) 253 (j+1) F} := by
  apply Submodule.span_mono
  rintro _ ⟨F,hF,rfl⟩
  exact ⟨(flat_mem.mp (vault_cap (E:=E) hF)).1,
    Finset.sup_le_iff.mp (flat_mem.mp (vault_cap (E:=E) hF)).2,
    smallRow (mem_vault.mp hF).1 (Nat.sub_le ..),fun z hz => firstVault hF hdeg hz⟩
def compactSum : ℚ := 10121023444/46313

def compact_supply (ρ : K →+* k) (fam : Family)
    (hdeg : ∀ {z}, z ∈ fam.labels → (fam.g z).natDegree ≤ 132040) :
    Supply fam.labels (fieldJet E ρ fam) 253 110 253
      (compactRow k fam.labels (fieldJet E ρ fam) 253) compactSum where
  spaces := firstTier E ρ fam 188 253 110
  proper := fun j _ => firstStage ρ fam hdeg 188 253 110 j
  rows := fun j _ => smallShort ρ fam hdeg j
  lower := by
    have hr := (compactRank (grid ρ) (word ρ fam) IRSProfile.card_index).trans
      (firstBill (E:=E) ρ fam hdeg 188 253 110)
    apply le_of_mul_le_mul_left _ (by decide : (0:ℚ)<46313)
    unfold compactSum
    rw [mul_div_cancel₀ _ (by decide : (46313:ℚ) ≠ 0)]
    exact_mod_cast hr

end Aster71.Contact
end
noncomputable section
namespace Aster71.Biv
open Finset Contact
set_option maxHeartbeats 4500000 in
set_option maxRecDepth 30000 in
theorem launch_surplus : Contact.OpeningSurplus := by
  constructor
  rewrite [reserve_cost,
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

section
set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Layers
open Finset
variable {J : Type} {S : Finset J} {w : J → ℕ}
variable {y h k c z d U W a κ R : ℚ} {i j N m : ℕ}

/-- Sum with two certified slopes, meeting exactly at column M. -/
theorem kink_sum (F : ℕ → ℚ) (hf : ∀ j, 0 ≤ F j) (y : ℚ) (hd : 0 < d)
    (ha : 0 ≤ a) (M N : ℕ)
    (hl : ∀ j, F j ≤ cube (y-(j+1:ℕ)*d))
    (hr : ∀ j, F (M+j) ≤ cube (y-M*d-(j+1:ℕ)*((1+a)*d))) :
    ∑ j ∈ range N,F j ≤ tail y d - a/(1+a)*tail (y-M*d) d := by
  have hq : 0 < (1+a)*d := by positivity
  have head (j : ℕ) :
      F j ≤ tail (y-j*d) d - tail (y-(j+1:ℕ)*d) d := by
    have hs := right_end (y-(j+1:ℕ)*d) hd
    rw [show y-(j+1:ℕ)*d+d=y-j*d by push_cast;ring] at hs
    exact (hl j).trans hs
  have ht := sum_le_sum (s:=range M) (fun j _ => head j)
  rw [sum_range_sub' (fun j : ℕ => tail (y-j*d) d),Nat.cast_zero,zero_mul,sub_zero] at ht
  have last (j : ℕ) :
      F (M+j) ≤ tail (y-M*d-j*((1+a)*d)) ((1+a)*d) -
        tail (y-M*d-(j+1:ℕ)*((1+a)*d)) ((1+a)*d) := by
    have hs := right_end (y-M*d-(j+1:ℕ)*((1+a)*d)) hq
    rw [show y-M*d-(j+1:ℕ)*((1+a)*d)+(1+a)*d=y-M*d-j*((1+a)*d) by push_cast;ring] at hs
    exact (hr j).trans hs
  have hlast := telescope (F:=fun j => F (M+j))
    (P:=fun j => tail (y-M*d-j*((1+a)*d)) ((1+a)*d)) (fun _ => tail_pos _ hq) last N
  rw [Nat.cast_zero,zero_mul,sub_zero] at hlast
  have hm : range N ⊆ range (M+N) := range_mono (by omega)
  refine (sum_le_sum_of_subset_of_nonneg hm (fun j _ _ => hf j)).trans ?_
  rw [sum_range_add]
  refine (add_le_add ht hlast).trans_eq ?_
  unfold tail
  field_simp
  <;> ring

def meanExtra (S : Finset J) (w : J → ℕ) := (∑ x ∈ S,((w x:ℚ)-1))/(S.card:ℚ)

theorem mean_bounds (hs : S.Nonempty) (hw : ∀ x ∈ S,1 ≤ w x ∧ w x ≤ m)
    (hd : 0 < d) (hb : d*(∑ x ∈ S,((w x:ℚ)-1)*w x) ≤ S.card*κ) :
    0 ≤ meanExtra S w ∧ 6*d*meanExtra S w ≤ 6*d+κ := by
  have hn : (0:ℚ) < S.card := Nat.cast_pos.mpr (card_pos.mpr hs)
  unfold meanExtra
  constructor
  · apply div_nonneg _ hn.le
    exact sum_nonneg (fun x hx => sub_nonneg.mpr (by exact_mod_cast (hw x hx).1))
  have he (e : ℕ) : 6*((e:ℚ)-1) ≤ 6 + ((e:ℚ)-1)*e := by
    by_cases hl : e ≤ 3
    · interval_cases e <;> norm_num
    have hu : (4:ℚ) ≤ e := by exact_mod_cast (show 4 ≤ e by omega)
    nlinarith
  have hi := sum_le_sum (s:=S) fun x _ => he (w x)
  rw [←mul_sum,sum_add_distrib,sum_const,nsmul_eq_mul] at hi
  rw [←mul_div_assoc,div_le_iff₀ hn]
  linarith only [mul_le_mul_of_nonneg_left hi hd.le,hb]

theorem mean_first (hs : S.Nonempty) (hw : ∀ x ∈ S,1 ≤ w x ∧ w x ≤ m)
    (i j : ℕ) :
    (j:ℚ)-i*meanExtra S w ≤ meanDebt S w i (i+j) := by
  have hn : (0:ℚ) < S.card := Nat.cast_pos.mpr (card_pos.mpr hs)
  have hp (x : J) (hx : x ∈ S) : (j:ℚ)-i*((w x:ℚ)-1) ≤ debt (i+j) i (w x) := by
    have hz : i+j ≤ (i+j-i*w x)*w x+i*w x := by
      have hi := Nat.mul_le_mul_left (i+j-i*w x) (hw x hx).1
      rw [Nat.mul_one] at hi
      omega
    have hz' : (i:ℚ)+j ≤ debt (i+j) i (w x)+i*w x := by unfold debt;exact_mod_cast hz
    linarith only [hz']
  have he := sum_le_sum (s:=S) hp
  rw [sum_sub_distrib,←mul_sum,sum_const,nsmul_eq_mul] at he
  unfold meanDebt meanExtra
  field_simp
  linarith only [he]

theorem mean_second (hs : S.Nonempty) (hd : 0 < d)
    (hb : d*(∑ x ∈ S,((w x:ℚ)-1)*w x) ≤ S.card*κ) (i j : ℕ) :
    (1+meanExtra S w)*d*j-i*κ ≤ d*meanDebt S w i (i+j) := by
  have hn : (0:ℚ) < S.card := Nat.cast_pos.mpr (card_pos.mpr hs)
  have hp (x : J) : (j:ℚ)+j*((w x:ℚ)-1)-i*(((w x:ℚ)-1)*w x) ≤ debt (i+j) i (w x) := by
    have hz := Nat.mul_le_mul_right (w x) (show i+j ≤ (i+j-i*w x)+i*w x by omega)
    have hz' : ((i:ℚ)+j)*w x ≤ debt (i+j) i (w x)+i*w x*w x := by
      unfold debt
      rw [Nat.add_mul (i+j-i*w x)] at hz
      exact_mod_cast hz
    linarith only [hz']
  have he := sum_le_sum (s:=S) fun x _ => hp x
  rw [sum_sub_distrib,sum_add_distrib,←mul_sum,←mul_sum,sum_const,nsmul_eq_mul] at he
  unfold meanDebt meanExtra
  field_simp
  linarith only [mul_le_mul_of_nonneg_left he hd.le,mul_le_mul_of_nonneg_left hb (Nat.cast_nonneg i)]

end Aster71.Layers
end
end

section
set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Layers
open Finset
variable {J : Type} {S : Finset J} {w : J → ℕ}
variable {h k c z d U W a κ A σ : ℚ} {N m M : ℕ}

theorem mean_limit (hs : S.Nonempty) (hw : ∀ x ∈ S,1 ≤ w x ∧ w x ≤ m)
    (hd : 0 < d) (hc : 0 ≤ c) (ha : 0 ≤ a)
    (hb : d*(∑ x ∈ S,((w x:ℚ)-1)*w x) ≤ S.card*κ)
    (hu : U+d*meanExtra S w ≤ k) (ha' : a ≤ meanExtra S w)
    (ht : a = 0 ∨ U+κ ≤ k+M*a*d) (hv : U+M*d ≤ W) (z : ℚ) (i : ℕ) (R : ℕ) :
    ∑ j ∈ range R, cube (z-i*k-(i+j+1:ℕ)*c-d*meanDebt S w i (i+j+1)) ≤
      tail (z-i*U) d - a/(1+a)*tail (z-i*W) d := by
  have h₀ (j : ℕ) :
      z-i*k-(i+j+1:ℕ)*c-d*meanDebt S w i (i+j+1) ≤ z-i*U-(j+1:ℕ)*d := by
    rw [Nat.add_assoc]
    linarith only [mul_le_mul_of_nonneg_left hu (Nat.cast_nonneg i),
      mul_le_mul_of_nonneg_left (mean_first hs hw i (j+1)) hd.le,
      show (0:ℚ) ≤ (i+(j+1):ℕ)*c by positivity]
  have h₁ (j : ℕ) :
      cube (z-i*k-(i+(M*i+j)+1:ℕ)*c-d*meanDebt S w i (i+(M*i+j)+1)) ≤
        cube (z-i*U-(M*i:ℕ)*d-(j+1:ℕ)*((1+a)*d)) := by
    apply cube_mono
    rcases ht with hz|ht
    · subst a
      refine (h₀ (M*i+j)).trans ?_
      push_cast;linarith only
    have h' := mean_second hs hd hb i (M*i+j+1)
    rw [Nat.add_assoc i]
    have h₂ := mul_le_mul_of_nonneg_right ha' (show (0:ℚ) ≤ d*(M*i+j+1:ℕ) by positivity)
    have h₃ := mul_le_mul_of_nonneg_left ht (Nat.cast_nonneg i : (0:ℚ) ≤ i)
    have h₄ : (0:ℚ) ≤ (i+(M*i+j+1):ℕ)*c := by positivity
    push_cast at h' h₂ h₄ ⊢
    linarith only [h',h₂,h₃,h₄]
  refine (kink_sum _ (fun _ => cube_pos _) (z-i*U) hd ha (M*i) R
    (fun j => cube_mono (h₀ j)) h₁).trans ?_
  refine sub_le_sub_left (mul_le_mul_of_nonneg_left (tail_mono ?_ hd) (by positivity)) _
  push_cast
  linarith only [mul_le_mul_of_nonneg_left hv (Nat.cast_nonneg i : (0:ℚ) ≤ i)]

theorem mean_cost (hs : S.Nonempty) (hw : ∀ x ∈ S,1 ≤ w x ∧ w x ≤ m)
    (hd : 0 < d) (hc : 0 ≤ c) (ha : 0 ≤ a)
    (hb : d*(∑ x ∈ S,((w x:ℚ)-1)*w x) ≤ S.card*κ)
    (hu : U+d*meanExtra S w ≤ k) (ha' : a ≤ meanExtra S w)
    (ht : a = 0 ∨ U+κ ≤ k+M*a*d) (hv : U+M*d ≤ W) (z : ℚ) (N : ℕ) (h : ℚ) :
    meanBill h k c z d N S w ≤ (gross h z U N - a/(1+a)*gross h z W N)/d := by
  have hh := sum_le_sum (s:=range N)
    (fun i _ => mean_limit hs hw hd hc ha hb hu ha' ht hv z i 144500)
  unfold meanBill meanCell scaled
  simp only [←sum_div]
  refine (div_le_div_of_nonneg_right hh (by positivity : (0:ℚ) ≤ 6*720*h^2)).trans_eq ?_
  unfold tail fourth
  rw [sum_sub_distrib,←mul_sum,←sum_div,←sum_div,gross,gross,powers,powers]
  ring

end Aster71.Layers
end
end
end AgMerge_JointRows

section AgMerge_MixedChain
set_option autoImplicit false

section
set_option autoImplicit false
set_option maxHeartbeats 2000000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Tests
open Layers Finset

structure SlopeBand where
  hi : ℕ
  cut : ℕ
  before : ℕ
  far : ℕ

variable {h k c z d f κ n m A L p : ℕ} {B : SlopeBand} {σ : ℚ}

def SlopeBand.test (B : SlopeBand) (L A h k z d f κ n p : ℕ) :=
  0 < B.before ∧ 0 < B.far ∧
  B.before*f*1000 + d*B.hi ≤ k*f*1000 ∧
  (p=0 ∨ (B.before+κ)*f*1000 ≤ k*f*1000+B.cut*p*d) ∧
  B.before*f+B.cut*d ≤ B.far*f ∧
  A*normI h*d*(1000+p) + (1000+p)*powerI z B.before n 4*f <
    L*normI h*d*(1000+p) + p*powerI z B.far n 4*f

instance openingSlopeDecision : Decidable (B.test L A h k z d f κ n p) := by
  unfold SlopeBand.test
  infer_instance

theorem SlopeBand.sound (ht : B.test L A h k z d f κ n p)
    (hh : 0 < h) (hd : 0 < d) (hf : 0 < f)
    {J : Type} {S : Finset J} {w : J → ℕ}
    (hs : S.Nonempty) (hw : ∀ x ∈ S, 1 ≤ w x ∧ w x ≤ m)
    (hb : ((d:ℚ)/f)*(∑ x ∈ S,((w x:ℚ)-1)*w x) ≤ S.card*κ)
    (hl : (p:ℚ)/1000 ≤ meanExtra S w) (hr : meanExtra S w ≤ (B.hi:ℚ)/1000) (c : ℕ) :
    (A:ℚ)+meanBill h k c z ((d:ℚ)/f) n S w < L := by
  obtain ⟨hu,hv,h₁,h₂,h₃,h₄⟩ := ht
  have hf' : (0:ℚ) < f := by positivity
  have hd' : (0:ℚ) < d := by positivity
  have hr' : 0 < (d:ℚ)/f := by positivity
  have h₁' : (B.before:ℚ)+d/(f:ℚ)*meanExtra S w ≤ k := by
    refine le_trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left hr hr'.le)) ?_
    have hi : (B.before:ℚ)*f*1000 + d*B.hi ≤ (k:ℚ)*f*1000 := by exact_mod_cast h₁
    field_simp
    linarith only [hi]
  have h₂' : (p:ℚ)/1000 = 0 ∨ (B.before:ℚ)+κ ≤ k+B.cut*((p:ℚ)/1000)*((d:ℚ)/f) := by
    rcases h₂ with eq|ineq
    · left;simp [eq]
    right
    have hi : ((B.before:ℚ)+κ)*f*1000 ≤ (k:ℚ)*f*1000+B.cut*(p:ℚ)*d := by exact_mod_cast ineq
    field_simp
    linarith only [hi]
  have h₃' : (B.before:ℚ) + B.cut*((d:ℚ)/f) ≤ B.far := by
    have hi : (B.before:ℚ)*f+B.cut*(d:ℚ) ≤ B.far*(f:ℚ) := by exact_mod_cast h₃
    field_simp
    linarith only [hi]
  have he := mean_cost hs hw hr' (Nat.cast_nonneg c) (by positivity : 0 ≤ (p:ℚ)/1000)
    hb h₁' hl h₂' h₃' z n h
  refine lt_of_le_of_lt (add_le_add le_rfl he) ?_
  rw [gross_score hu,gross_score hv]
  have h₄' : (A:ℚ)*normI h*d*(1000+p) + (1000+(p:ℚ))*powerI z B.before n 4*f <
      (L:ℚ)*normI h*d*(1000+p) + (p:ℚ)*powerI z B.far n 4*f := by exact_mod_cast h₄
  have hn : (0:ℚ) < normI h := by unfold normI;positivity
  field_simp
  linarith only [h₄']

def scanSlope (L A h k z d f κ n : ℕ) : ℕ → List SlopeBand → Bool
  | p, [] => decide (6000*d+1000*κ*f ≤ 6*d*p)
  | p, B::bs => decide (B.test L A h k z d f κ n p) && scanSlope L A h k z d f κ n B.hi bs

theorem scanSlope.sound {bs : List SlopeBand} (ht : scanSlope L A h k z d f κ n p bs)
    (hh : 0 < h) (hd : 0 < d) (hf : 0 < f)
    {J : Type} {S : Finset J} {w : J → ℕ}
    (hs : S.Nonempty) (hw : ∀ x ∈ S, 1 ≤ w x ∧ w x ≤ m)
    (hb : ((d:ℚ)/f)*(∑ x ∈ S,((w x:ℚ)-1)*w x) ≤ S.card*κ)
    (hl : (p:ℚ)/1000 ≤ meanExtra S w) (c : ℕ) (hp : p = 0 ∨ (p:ℚ)/1000 < meanExtra S w) :
    (A:ℚ)+meanBill h k c z ((d:ℚ)/f) n S w < L := by
  induction bs generalizing p with
  | nil =>
    simp only [scanSlope,decide_eq_true_eq] at ht
    have hi : (6000:ℚ)*d+1000*κ*f ≤ 6*(d:ℚ)*p := by exact_mod_cast ht
    have hr := (mean_bounds hs hw (by positivity) hb).2
    have hf' : (0:ℚ) < f := by positivity
    field_simp at hr
    rcases hp with hp|hp
    · subst p
      rw [Nat.cast_zero,mul_zero] at hi
      exact False.elim ((not_le.mpr (by positivity)) hi)
    have hw' := mul_lt_mul_of_pos_left hp (show (0:ℚ) < d by positivity)
    linarith only [hr,hi,hw']
  | cons B bs ih =>
    simp only [scanSlope,Bool.and_eq_true,decide_eq_true_eq] at ht
    rcases le_or_gt (meanExtra S w) ((B.hi:ℚ)/1000) with he|he
    · exact SlopeBand.sound ht.1 hh hd hf hs hw hb hl he c
    exact ih ht.2 he.le (Or.inr he)

theorem scanSlope.valid {bs : List SlopeBand}
    (ht : scanSlope L A h k z d f κ n 0 bs)
    (hh : 0 < h) (hd : 0 < d) (hf : 0 < f) (hσ : (L:ℚ) < σ) (c m : ℕ) :
    Valid h k c z ((d:ℚ)/f) n m A κ σ := by
  intro J S w hs hw hb
  have hl := (mean_bounds hs hw (by positivity) hb).1
  exact lt_trans (scanSlope.sound ht hh hd hf hs hw hb (by simpa using hl) c (Or.inl rfl)) hσ
end Aster71.Tests
end
end

set_option autoImplicit false
set_option maxHeartbeats 2100000
set_option maxRecDepth 24000
set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSectionVars false
noncomputable section
namespace Aster71.Tests
open Layers Raw Census Finset Contact
variable {a b u v i j m n l r t z s w d c A f κ h k p q ε L₀ : ℕ} {W V : Trial} {D : Window} {x : ℚ}

def startBudget := 959563291295390390298

theorem startBudget_lt : (startBudget:ℚ) < freshSum := by norm_num [startBudget,freshSum]

def startPay (A a κ d f : ℕ) := (startBudget-A-a-2)*d/(κ*f)

theorem startPay_ok (hd : 0 < d) (hf : 0 < f) (ha : A+a+2 ≤ startBudget)
    (hx : Step a x) (κ : ℕ) :
    (A:ℚ)+x+κ*startPay A a κ d f/((d:ℚ)/f) < freshSum := by
  have hd' : (0:ℚ) < d := by exact_mod_cast hd
  have ht : startPay A a κ d f*(κ*f) ≤ (startBudget-A-a-2)*d := Nat.div_mul_le_self ..
  have he : (startPay A a κ d f:ℚ)*(κ*f) ≤ ((startBudget-A-a-2:ℕ):ℚ)*d := by exact_mod_cast ht
  have ht' : (κ:ℚ)*startPay A a κ d f/((d:ℚ)/f) ≤ ((startBudget-A-a-2:ℕ):ℚ) := by
    rw [div_div_eq_mul_div,div_le_iff₀ hd']
    linarith only [he]
  have ha' : (A:ℚ)+a+2+((startBudget-A-a-2:ℕ):ℚ) = (startBudget:ℚ) := by
    exact_mod_cast (show A+a+2+(startBudget-A-a-2)=startBudget by omega)
  linarith only [ha',hx.2,ht',startBudget_lt]
def startCenteredI (A h k c z d f κ n : ℕ) :=
  let g := k+c
  let q := c*f+d
  let b := centerI h z g f q n
  A+b+2 ≤ startBudget ∧ premiumOK b (premI h z g n) (startPay A b κ d f) q d

instance : Decidable (startCenteredI A h k c z d f κ n) := by
  unfold startCenteredI;dsimp only;infer_instance

theorem startCenteredI.sound (hg : startCenteredI A h k c z d f κ n) (hh : 0 < h)
    (hk : 0 < k) (hd : 0 < d) (hf : 0 < f) (m : ℕ) :
    Valid h k c z ((d:ℚ)/f) n m A κ freshSum := by
  obtain ⟨ha,hp⟩ := hg
  have hb := centerI_ok hh (show 0 < k+c by omega) hf (show 0 < c*f+d by omega) z n
  have ht := hp.sound hf (premI_ok hh (show 0 < k+c by omega) z n)
    (premium_pos (by positivity) z h n) hb
  rw [add_ratio hf,Nat.cast_add] at ht hb
  have hr : 0 < (d:ℚ)/f := by positivity
  intro J
  exact (centered_bound (Nat.cast_nonneg c) hr (by positivity : 0 < (h:ℚ)) (by positivity)
    (Nat.cast_nonneg _) ht m).valid hr (startPay_ok hd hf ha hb κ)
def openingSlopes : ℕ → List SlopeBand
  | 2 => [⟨219,0,188382297230,188382297230⟩,
      ⟨446,32,182317230994,1037304541901⟩,
      ⟨877,15,170801620650,571576922638⟩,
      ⟨1703,7,148732260687,335760734948⟩,
      ⟨2212,3,135132618773,215287679171⟩]
  | 3 => [⟨218,0,207075046923,207075046923⟩,
      ⟨453,33,200404973821,1137053537169⟩,
      ⟨921,15,187121594195,612870941171⟩,
      ⟨1811,7,161860466275,360543494864⟩,
      ⟨2253,3,149315052184,234464921580⟩]
  | 4 => [⟨185,0,209222046447,209222046447⟩,
      ⟨368,39,204027904414,1310976206552⟩,
      ⟨717,19,194122136274,733404642444⟩,
      ⟨1445,9,173459101301,428908709487⟩,
      ⟨2260,4,150326720115,263859879309⟩]
  | 5 => [⟨212,0,211644896444,211644896444⟩,
      ⟨440,34,205099122576,1181223295873⟩,
      ⟨884,16,192352089254,651704641394⟩,
      ⟨1797,7,166140284247,367107025809⟩,
      ⟨2264,3,152732931632,238861535159⟩]
  | 6 => [⟨178,0,213874218057,213874218057⟩,
      ⟨352,41,208878759052,1385969673910⟩,
      ⟨685,20,199318484061,773509174236⟩,
      ⟨1358,10,179996967337,467092312425⟩,
      ⟨2272,4,153756452796,268594590831⟩]
  | 7 => [⟨145,0,216074830136,216074830136⟩,
      ⟨267,52,212572266926,1705468061380⟩,
      ⟨484,27,206342297937,981499729673⟩,
      ⟨950,14,192963654856,594897137979⟩,
      ⟨1834,7,167584426351,368551167913⟩,
      ⟨2279,3,154808683494,240937287021⟩]
  | 8 => [⟨111,0,218304151749,218304151749⟩,
      ⟨189,68,216064808057,2168313154651⟩,
      ⟨304,40,212763211589,1361144591938⟩,
      ⟨525,24,206418404462,895447232672⟩,
      ⟨1011,13,192465570691,565689519305⟩,
      ⟨2003,6,163985712459,336242919512⟩,
      ⟨2286,3,155860914193,241989517720⟩]
  | 9 => [⟨235,0,214040090143,214040090143⟩,
      ⟨501,31,206316572871,1106425728662⟩,
      ⟨1030,14,190956645664,597457554731⟩,
      ⟨2057,6,161136900406,335351575721⟩,
      ⟨2268,3,155010350991,242117688649⟩]
  | 10 => [⟨203,0,216266278358,216266278358⟩,
      ⟨417,36,210052621605,1255340673491⟩,
      ⟨837,17,197857594333,691465841057⟩,
      ⟨1670,8,173670790244,405957023997⟩,
      ⟨2276,4,156075108037,272218224914⟩]
  | 11 => [⟨170,0,218521502352,218521502352⟩,
      ⟨330,44,213875777677,1491450063316⟩,
      ⟨630,22,205165043912,843952186732⟩,
      ⟨1254,11,187046717679,506440289089⟩,
      ⟨2283,5,157168900862,302347796958⟩]
  | 12 => [⟨136,0,220805762126,220805762126⟩,
      ⟨247,56,217582790632,1843586426899⟩,
      ⟨436,30,212095028360,1083168404932⟩,
      ⟨839,16,200393609335,664966076840⟩,
      ⟨1651,8,176816556609,409102790362⟩,
      ⟨2291,4,158233657909,274376774786⟩]
  | 13 => [⟨102,0,223090021899,223090021899⟩,
      ⟨170,75,221115588912,2398799030341⟩,
      ⟨266,45,218328154107,1524938218965⟩,
      ⟨443,28,213188821185,1026190639319⟩,
      ⟨825,16,202097153524,666669621029⟩,
      ⟨1628,8,178781422811,411067656564⟩,
      ⟨2298,4,159327450734,275470567611⟩]
  | 14 => [⟨67,0,225403317452,225403317452⟩,
      ⟨99,116,224474172517,3592624561927⟩,
      ⟨132,78,223515991803,2488306770889⟩,
      ⟨176,58,222238417517,1906313612222⟩,
      ⟨242,44,220322056088,1497896341727⟩,
      ⟨366,31,216721619465,1116830775256⟩,
      ⟨625,20,209201352648,789916937029⟩,
      ⟨1201,11,192476743817,511870315227⟩,
      ⟨2305,5,160421243560,305600139656⟩]
  | 15 => [⟨211,0,228214943625,228214943625⟩,
      ⟨443,35,221198530930,1279709066924⟩,
      ⟨913,16,206984246589,690874777329⟩,
      ⟨1875,7,177890328428,389592435627⟩,
      ⟨2293,3,165248688313,255978162827⟩]
  | 16 => [⟨178,0,230554867845,230554867845⟩,
      ⟨355,42,225201828849,1495414472042⟩,
      ⟨707,20,214556237172,819419400597⟩,
      ⟨1492,9,190815358008,463003781550⟩,
      ⟨2301,4,166348643047,287321275732⟩]
  | 17 => [⟨233,0,230692647989,230692647989⟩,
      ⟨502,32,222466845002,1201001029388⟩,
      ⟨1059,14,205434234355,633542940024⟩,
      ⟨2137,6,172469864019,355945023592⟩,
      ⟨2297,3,167577193097,259314772884⟩]
  | 18 => [⟨200,0,233089540487,233089540487⟩,
      ⟨412,38,226606751516,1388616095474⟩,
      ⟨854,17,213090748094,732937033549⟩,
      ⟨1733,8,186211637216,430845183313⟩,
      ⟨2304,4,168750917864,291067690913⟩]
  | 19 => [⟨167,0,235486432985,235486432985⟩,
      ⟨326,46,230624341256,1637267231310⟩,
      ⟨627,23,221420004084,924741449111⟩,
      ⟨1288,11,201207157338,537578283221⟩,
      ⟨2312,5,169894063438,322790029749⟩]
  | 20 => [⟨134,0,237883325482,237883325482⟩,
      ⟨244,58,234519614224,2008112823423⟩,
      ⟨436,31,228648409117,1176603400241⟩,
      ⟨836,17,216416731812,736263017267⟩,
      ⟨1698,8,190057467221,434691013318⟩,
      ⟨2319,4,171067788205,293384561254⟩]
  | 21 => [⟨100,0,240310797173,240310797173⟩,
      ⟨167,78,238261991225,2623439065665⟩,
      ⟨262,47,235356967865,1672579051181⟩,
      ⟨441,29,229883292271,1116679896871⟩,
      ⟨819,17,218324357218,738170642673⟩,
      ⟨1672,8,192240305365,436873851462⟩,
      ⟨2327,4,172210933779,294527706828⟩]
  | 22 => [⟨220,0,235528563362,235528563362⟩,
      ⟨469,34,227830671502,1278948435499⟩,
      ⟨990,15,211723837530,675452262823⟩,
      ⟨2094,6,177593425429,363084795546⟩,
      ⟨2307,3,171008481790,263754166849⟩]
  | 23 => [⟨187,0,237983458058,237983458058⟩,
      ⟨379,41,232047734214,1499572096681⟩,
      ⟨771,19,219928964699,807318303403⟩,
      ⟨1580,9,194918544962,473155600138⟩,
      ⟨2315,4,172195852123,295856765535⟩]
  | 24 => [⟨155,0,240407437525,240407437525⟩,
      ⟨297,50,236017475099,1781778892741⟩,
      ⟨566,25,227701278672,1000581987493⟩,
      ⟨1176,12,208842989377,579825729611⟩,
      ⟨2322,5,173414137684,327990279449⟩]
  | 25 => [⟨121,0,242893247449,242893247449⟩,
      ⟨215,65,239987215984,2249477058919⟩,
      ⟨369,36,235226270817,1348174491519⟩,
      ⟨694,20,225178821603,843483388660⟩,
      ⟨1409,10,203074433330,512226716859⟩,
      ⟨2330,5,174601508017,329177649782⟩]
  | 26 => [⟨87,0,245379057373,245379057373⟩,
      ⟨140,91,243740550270,3057026330378⟩,
      ⟨210,56,241576484285,1972829272044⟩,
      ⟨329,37,237897572111,1381761021166⟩,
      ⟨574,23,230323341165,941373593281⟩,
      ⟨1102,13,214000100595,615898069182⟩,
      ⟨2167,6,181075382399,366566752516⟩,
      ⟨2338,3,175788878351,268534563410⟩]
  | 27 => [⟨52,0,247895782525,247895782525⟩,
      ⟨73,154,247246562730,5008191729067⟩,
      ⟨91,110,246690088619,3647365207431⟩,
      ⟨110,88,246102699281,2966642794331⟩,
      ⟨133,73,245391649029,2502203318786⟩,
      ⟨165,60,244402361721,2099316062891⟩,
      ⟨216,48,242825685075,1726756646011⟩,
      ⟨310,36,239919653610,1352867874312⟩,
      ⟨500,25,234045760223,1006926469044⟩,
      ⟨924,15,220937703401,684666128694⟩,
      ⟨1878,7,191444575553,407851174023⟩,
      ⟨2346,4,176976248684,300637162096⟩]
  | 28 => [⟨211,0,240185575520,240185575520⟩,
      ⟨445,36,232866135880,1358933772876⟩,
      ⟨935,16,217539104154,718013609486⟩,
      ⟨1933,7,186322006884,405279602967⟩,
      ⟨2315,3,174373178069,268212147819⟩]
  | 29 => [⟨179,0,242669175171,242669175171⟩,
      ⟨360,43,237007557330,1582032790409⟩,
      ⟨712,21,225997118212,882869906460⟩,
      ⟨1458,10,202662494401,515459060234⟩,
      ⟨2323,4,175605591457,300724217790⟩]
  | 30 => [⟨146,0,245184054478,245184054478⟩,
      ⟨277,53,241086419466,1898908218377⟩,
      ⟨520,27,233485462916,1078036190663⟩,
      ⟨1044,14,217094922867,655010115033⟩,
      ⟨2142,6,182749859938,370427799438⟩,
      ⟨2331,3,176838004844,270676974594⟩]
  | 31 => [⟨113,0,247698933786,247698933786⟩,
      ⟨197,70,245071442633,2434647403459⟩,
      ⟨328,40,240973807620,1492160070949⟩,
      ⟨598,23,232528300343,951960401757⟩,
      ⟨1198,12,213760506393,589116385392⟩,
      ⟨2339,5,178070418231,334468701148⟩]
  | 32 => [⟨79,0,250245092749,250245092749⟩,
      ⟨124,101,248837508203,3408082823108⟩,
      ⟨179,64,247117127091,2249015148417⟩,
      ⟨267,44,244364517312,1620669406974⟩,
      ⟨437,29,239046975693,1146157016607⟩,
      ⟨816,17,227191985848,758946147763⟩,
      ⟨1689,8,199884845650,450122098316⟩,
      ⟨2347,4,179302831619,304421457952⟩]
  | 33 => [⟨45,0,252791251713,252791251713⟩,
      ⟨61,180,252290777208,5882628962187⟩,
      ⟨73,133,251915421329,4412109746897⟩,
      ⟨84,111,251571345107,3723613225844⟩,
      ⟨95,96,251227268884,3254074300873⟩,
      ⟨108,85,250820633349,2909591442923⟩,
      ⟨124,75,250320158843,2596294402585⟩,
      ⟨146,65,249632006398,2282809684308⟩,
      ⟨179,55,248599777731,1968980889808⟩,
      ⟨232,45,246941955932,1654526502177⟩,
      ⟨334,34,243751430961,1307259754791⟩,
      ⟨553,23,236901186169,956333287583⟩,
      ⟨1067,13,220823442685,627458978267⟩,
      ⟨2149,6,186978854262,374656793762⟩,
      ⟨2355,3,180535245006,274374214756⟩]
  | _ => []

def startValidI (A h k c z d f κ n l j : ℕ) :=
  0 < h ∧ 0 < k ∧ 0 < d ∧ 0 < f ∧
    (if j = 1 then startCenteredI A h k c z d f κ n
     else scanSlope startBudget A h k z d f κ n 0 (openingSlopes j) = true)
instance : Decidable (startValidI A h k c z d f κ n l j) := by unfold startValidI;infer_instance
theorem startValidI.sound (hv : startValidI A h k c z d f κ n l j) :
    Valid h k c z ((d:ℚ)/f) n l A κ freshSum :=
  by
    obtain ⟨h₁,h₂,h₃,h₄,h₅⟩ := hv
    split at h₅
    · exact startCenteredI.sound h₅ h₁ h₂ h₃ h₄ l
    exact scanSlope.valid h₅ h₁ h₃ h₄ startBudget_lt c l

theorem improvedMargin {y : ℕ} (hf : 0 < f) (hq : 0 < q)
    (hh : 117300*y*p*min (6*(720*n)+3*κ*f) (12*(720*n)+κ*f) ≤ ε^2*f*(q*6*f)) :
    117300*(y:ℚ)*(p/q)*min (density f n+κ/2) (2*density f n+κ/6) ≤ (ε:ℚ)^2*f := by
  have hf' : (0:ℚ) < f := by exact_mod_cast hf
  have hq' : (0:ℚ) < q := by exact_mod_cast hq
  rcases le_total (6*(720*n)+3*κ*f) (12*(720*n)+κ*f) with ha|ha
  · rw [min_eq_left ha] at hh
    have he : 117300*(y:ℚ)*p*(6*(720*n)+3*κ*f) ≤ (ε:ℚ)^2*f*(q*6*f) := by exact_mod_cast hh
    refine le_trans (mul_le_mul_of_nonneg_left (min_le_left _ _) (by positivity)) ?_
    rw [density_eq,Nat.cast_mul,Nat.cast_ofNat]
    field_simp
    linarith only [he]
  rw [min_eq_right ha] at hh
  have he : 117300*(y:ℚ)*p*(12*(720*n)+κ*f) ≤ (ε:ℚ)^2*f*(q*6*f) := by exact_mod_cast hh
  refine le_trans (mul_le_mul_of_nonneg_left (min_le_right _ _) (by positivity)) ?_
  rw [density_eq,Nat.cast_mul,Nat.cast_ofNat]
  field_simp
  linarith only [he]

def startGateI (b u r t z n m L₀ s f κ ε p q j : ℕ) :=
  let k := mv b u s b u
  let c := mv b u s r t
  let y := mv b u s 144503 63003
  0 < b ∧ 0 < u ∧ z*b ≤ 144500 ∧ z*u ≤ 63000 ∧
    33*vRate u ≤ s ∧ 40*b ≤ s+40 ∧ k ≤ κ ∧
    0 < q ∧ 144503*20*q ≤ p*s ∧ 63003*q ≤ p*vRate u ∧
    117300*y*p*min (6*(720*n)+3*κ*f) (12*(720*n)+κ*f) ≤ ε^2*f*(q*6*f) ∧
    startValidI (occI 144500 63000 b u r t z) (hv b u s) k c (y+ε+z*c) (720*n) f κ (depthBound 144500 r z L₀) m j

instance : Decidable (startGateI b u r t z n m L₀ s f κ ε p q j) := by
  unfold startGateI;dsimp only;infer_instance

theorem startGateI.sound (hg : startGateI b u r t z n m L₀ s f κ ε p q j) :
    Gate 144500 63000 b u r t z n m L₀ s f κ ε ((p:ℚ)/q) freshSum := by
  obtain ⟨hb,hu,ha,hw,hs,hb',hk,hq,hh,ht,he,hg'⟩ := hg
  refine ⟨by exact_mod_cast hs,by exact_mod_cast hb',?_,?_,
    horizontalI hq hh,verticalI hq ht,?_,?_,le_rfl⟩
  · rw [←hv_eq hs]
    exact_mod_cast hg'.1
  · rw [←mv_eq hs]
    exact_mod_cast hk
  · rw [←mv_eq hs]
    exact improvedMargin hg'.2.2.2.1 hq he
  rw [←hv_eq hs,←mv_eq hs,←mv_eq hs,←mv_eq hs,density_eq,
    ←occI_eq hb hu ha hw]
  have hh' : Valid (hv b u s) (mv b u s b u) (mv b u s r t)
      (↑(mv b u s 144503 63003+ε+z*mv b u s r t:ℕ)) ((↑(720*n:ℕ):ℚ)/f)
      (depthBound 144500 r z L₀) m (occI 144500 63000 b u r t z) κ freshSum := startValidI.sound hg'
  simp only [Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat] at hh' ⊢
  intro J
  exact hh'
def startWindowI (D : Window) (u r t z n f : ℕ) :=
  let κ := max (mv D.lo u D.left D.lo u) (mv D.hi u D.right D.hi u)
  let s := min D.left D.right
  let v := vRate u
  let p := max (144503*20*v) (63003*s)
  let q := s*v
  D.hi ≤ 229 ∧ 0 < D.eps ∧
    startGateI D.lo u r t z n D.hi D.lo D.left f κ D.eps p q D.first ∧
    startGateI D.hi u r t z n D.hi D.lo D.right f κ D.eps p q D.last

instance : Decidable (startWindowI D u r t z n f) := by
  unfold startWindowI;dsimp only;infer_instance

theorem startWindowI.sound (h : startWindowI D u r t z n f) (hu : 3 ≤ u) (hl : D.lo ≤ b) (hv : b ≤ D.hi) :
    Licensed 144500 63000 b u r t z n f freshSum := by
  obtain ⟨ha,hb,h₁,h₂⟩ := h
  exact Licensed.between h₁.1 h₁.sound h₂.sound (by positivity) (by positivity) hu ha hl hv

private theorem cheapMixedChain (l : ℕ) (hi : l*46307 < 16732204148784413012) : l*46313 < 16754851927405605936 := by
  have ha : l < 361332069639243 := by
    exact lt_of_not_ge (fun h => hi.not_ge ((show 16732204148784413012 ≤ 361332069639243*46307 by decide).trans (Nat.mul_le_mul_right _ h)))
  exact lt_of_le_of_lt (Nat.mul_le_mul_right _ (show l ≤ 361332069639242 from Nat.le_of_lt_succ ha)) (by decide)

def openingLight (l u r t z : ℕ) :=
  0 < l ∧ 0 < u ∧
    (if z*l ≤ 7619 ∧ z*u ≤ 3284 then occI 7619 3284 l u r t z
     else occI 7619 3284 l u 0 0 0)*46307 < 16732204148784413012

instance : Decidable (openingLight l u r t z) := by unfold openingLight;infer_instance

theorem openingLight.sound (h : openingLight l u r t z) (hl : l ≤ b) :
    (occupancy 7619 3284 b u r t z 7619:ℚ) < tinySum := by
  obtain ⟨hb,hu,hh⟩ := h
  replace hh := cheapMixedChain _ hh
  refine lt_of_le_of_lt (Nat.cast_le.mpr (occupancy_width hl ..)) ?_
  split at hh
  · rename_i ha
    rw [←occI_eq hb hu ha.1 ha.2,tinySum,lt_div_iff₀ (by norm_num)]
    exact_mod_cast hh
  · rename_i ha
    rw [occupancy_unshifted ha,←occI_eq hb hu (by simp) (by simp),tinySum,
        lt_div_iff₀ (by norm_num)]
    exact_mod_cast hh


def peakFee (b u : ℕ) : ℕ :=
  if 15 ≤ u ∧ u ≤ 98 then Trace.fresh (vRate u) (decide (90 ≤ u ∧ 201 ≤ b)) else 7660000000

theorem peak_pos (b u : ℕ) : 0 < (peakFee b u:ℚ) := by
  unfold peakFee
  split
  · unfold Trace.fresh Trace.cash
    positivity
  norm_num

def widePair (b u : ℕ) :=
  (b=217 ∧ u=89) ∨ (b=217 ∧ u=92) ∨ (b=215 ∧ u=93) ∨ (b=216 ∧ u=93) ∨ (b=217 ∧ u=93)
instance {b u : ℕ} : Decidable (widePair b u) := by unfold widePair;infer_instance

def firstFee (b u n : ℕ) :=
  Licensed 144500 63000 b u 0 0 0 n (117300^2) freshSum ∨
    ((occupancy 7619 3284 b u 0 0 0 7619:ℚ) < tinySum ∧
      ((90 ≤ u ∧ 201 ≤ b) → (occupancy 253 110 b u 0 0 0 253:ℚ) < compactSum) ∧
      (Licensed 144500 63000 b u 0 0 0 n (peakFee b u) freshSum ∨
        (widePair b u ∧ n = 2695*u*1000000000000)))

def firstRate (u : ℕ) := 2695*u*1000000000000

def initialI (u : ℕ) (D : Window) :=
  if openingLight D.lo u 0 0 0 then
    (u ≤ 89 ∨ D.hi ≤ 200 ∨ 201 ≤ D.lo) ∧
    ((90 ≤ u ∧ 201 ≤ D.lo) → occI 253 110 D.lo u 0 0 0 * 46313 < 10121023444) ∧
    ((widePair D.lo u ∧ D.hi = D.lo) ∨
      startWindowI D u 0 0 0 (firstRate u) (peakFee D.lo u))
    else startWindowI D u 0 0 0 (firstRate u) (117300^2)

instance : Decidable (initialI u D) := by unfold initialI;infer_instance

theorem initialI.sound (h : initialI u D) (hu : 3≤u) (hl : D.lo≤b) (hv : b≤D.hi) :
    firstFee b u (firstRate u) := by
  unfold initialI at h
  split at h
  · rename_i hh
    obtain ⟨cut,hw,ht⟩ := h
    have transfer : 90 ≤ u ∧ 201 ≤ b ↔ 90 ≤ u ∧ 201 ≤ D.lo := by omega
    have eq : peakFee D.lo u = peakFee b u := by
      simp only [peakFee,transfer]
    rw [eq] at ht
    refine Or.inr ⟨hh.sound hl,?_,?_⟩
    case refine_2 =>
      rcases ht with ⟨hp,he⟩|ht
      · have hb : b = D.lo := by omega
        exact Or.inr ⟨hb.symm ▸ hp,rfl⟩
      exact Or.inl (ht.sound hu hl hv)
    intro hot
    have hh' := hw (transfer.mp hot)
    refine lt_of_le_of_lt (Nat.cast_le.mpr (occupancy_width hl ..)) ?_
    rw [←occI_eq (by omega) (by omega) (by simp) (by simp),compactSum,lt_div_iff₀ (by norm_num)]
    exact_mod_cast hh'
  exact Or.inl (by simpa only [Nat.cast_pow,Nat.cast_ofNat] using h.sound hu hl hv)

def initialCover (u : ℕ) : ℕ → List Window → Bool
  | l,[] => decide (217<l)
  | l,D::L => decide (D.lo≤l ∧ initialI u D) && initialCover u (D.hi+1) L

theorem initialCover.sound {L : List Window} (hc : initialCover u l L=true)
    (hu : 3≤u) (hl : l≤b) (hb : b≤217) : firstFee b u (firstRate u) := by
  induction L generalizing l with
  | nil =>
    rw [initialCover,decide_eq_true_eq] at hc
    omega
  | cons D L ih =>
    rw [initialCover,Bool.and_eq_true,decide_eq_true_eq] at hc
    rcases le_or_gt b D.hi with he|he
    · exact hc.1.2.sound hu (hc.1.1.trans hl) he
    exact ih hc.2 he

def initialScan : ℕ → List (List Window) → Bool
  | i,[] => decide (93 < i)
  | i,L::M => initialCover i (lowerI broad false i) L && initialScan (i+1) M

theorem initialScan.sound {M : List (List Window)} (hc : initialScan i M=true)
    (hi : i≤u) (hu : 3≤u) (hu' : u≤93) (hh : u≤3*b) (hl : broad.limit u<b)
    (hb : b≤217) : firstFee b u (firstRate u) := by
  induction M generalizing i with
  | nil =>
    rw [initialScan,decide_eq_true_eq] at hc
    omega
  | cons L M ih =>
    rw [initialScan,Bool.and_eq_true] at hc
    rcases eq_or_lt_of_le hi with rfl|he
    · exact initialCover.sound hc.1 hu (by simp [lowerI];omega) hb
    exact ih hc.2 he

end Aster71.Tests
end
end AgMerge_MixedChain

set_option autoImplicit false
set_option maxHeartbeats 56000000
set_option maxRecDepth 24000
set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSectionVars false
noncomputable section
namespace Aster71.Tests
open Layers Raw Census Finset Contact
variable {u b l i : ℕ} {D : Window}
def price7110 (u : ℕ) := 2557*u*1000000000000
def bottom7110 (u : ℕ) : ℕ := ([46, 45, 43, 41, 39, 36, 33, 30, 25, 19, 12, 5, 5, 6, 6, 6, 7, 7, 7, 8, 8, 8, 9, 9, 9, 10, 10, 10, 11, 11, 11, 12, 12, 12, 13, 13, 13, 14, 14, 14, 15, 15, 15, 16, 16, 16, 17, 17, 17, 18, 18, 18, 19, 19, 19, 20, 20, 20, 21, 21, 21, 22, 22, 22, 23, 23, 23, 24, 24, 24, 25, 25, 25, 26, 26, 26, 27, 27, 27, 28, 28, 28, 29, 29, 29, 30, 30, 30, 31, 35, 45, 58, 73, 92, 1, 1] : List ℕ)[u-3]?.getD 1
def top7110 (u : ℕ) : ℕ := ([229, 229, 229, 229, 229, 229, 229, 229, 229, 229, 229, 229, 229, 229, 229, 229, 229, 229, 229, 229, 229, 229, 229, 229, 229, 229, 229, 229, 229, 229, 229, 229, 229, 229, 229, 229, 229, 229, 229, 229, 229, 229, 229, 229, 229, 229, 229, 229, 229, 229, 229, 229, 229, 229, 229, 229, 229, 229, 229, 229, 229, 229, 227, 226, 224, 222, 221, 219, 217, 216, 214, 212, 210, 208, 206, 205, 202, 200, 198, 196, 194, 191, 194, 192, 189, 187, 184, 181, 178, 174, 171, 167, 162, 155, 0, 0] : List ℕ)[u-3]?.getD 0

def screenI (u : ℕ) (D : Window) :=
  if openingLight D.lo u 0 0 0 then
    (u ≤ 89 ∨ D.hi ≤ 200 ∨ 201 ≤ D.lo) ∧
    ((90 ≤ u ∧ 201 ≤ D.lo) → occI 253 110 D.lo u 0 0 0 * 46313 < 10121023444) ∧
    (
      startWindowI D u 0 0 0 (price7110 u) (peakFee D.lo u))
    else startWindowI D u 0 0 0 (price7110 u) (117300^2)

instance : Decidable (screenI u D) := by unfold screenI;infer_instance

theorem screenI.sound (h : screenI u D) (hu : 3≤u) (hl : D.lo≤b) (hv : b≤D.hi) :
    firstFee b u (price7110 u) := by
  unfold screenI at h
  split at h
  · rename_i hh
    obtain ⟨cut,hw,ht⟩ := h
    have transfer : 90 ≤ u ∧ 201 ≤ b ↔ 90 ≤ u ∧ 201 ≤ D.lo := by omega
    have eq : peakFee D.lo u = peakFee b u := by
      simp only [peakFee,transfer]
    rw [eq] at ht
    refine Or.inr ⟨hh.sound hl,?_,?_⟩
    case refine_2 =>
      exact Or.inl (ht.sound hu hl hv)
    intro hot
    have hh' := hw (transfer.mp hot)
    refine lt_of_le_of_lt (Nat.cast_le.mpr (occupancy_width hl ..)) ?_
    rw [←occI_eq (by omega) (by omega) (by simp) (by simp),compactSum,lt_div_iff₀ (by norm_num)]
    exact_mod_cast hh'
  exact Or.inl (by simpa only [Nat.cast_pow,Nat.cast_ofNat] using h.sound hu hl hv)

def screenCover (u : ℕ) : ℕ → List Window → Bool
  | l,[] => decide (top7110 u<l)
  | l,D::L => decide (D.lo≤l ∧ screenI u D) && screenCover u (D.hi+1) L

theorem screenCover.sound {L : List Window} (hc : screenCover u l L=true)
    (hu : 3≤u) (hl : l≤b) (hb : b≤top7110 u) : firstFee b u (price7110 u) := by
  induction L generalizing l with
  | nil =>
    rw [screenCover,decide_eq_true_eq] at hc
    omega
  | cons D L ih =>
    rw [screenCover,Bool.and_eq_true,decide_eq_true_eq] at hc
    rcases le_or_gt b D.hi with he|he
    · exact hc.1.2.sound hu (hc.1.1.trans hl) he
    exact ih hc.2 he

def screenScan : ℕ → List (List Window) → Bool
  | i,[] => decide (98 < i)
  | i,L::M => screenCover i (bottom7110 i) L && screenScan (i+1) M

theorem screenScan.sound {M : List (List Window)} (hc : screenScan i M=true)
    (hi : i≤u) (hu : 3≤u) (hu' : u≤98) (hh : bottom7110 u ≤ b)
    (hb : b≤top7110 u) : firstFee b u (price7110 u) := by
  induction M generalizing i with
  | nil =>
    rw [screenScan,decide_eq_true_eq] at hc
    omega
  | cons L M ih =>
    rw [screenScan,Bool.and_eq_true] at hc
    rcases eq_or_lt_of_le hi with rfl|he
    · exact screenCover.sound hc.1 hu hh hb
    exact ih hc.2 he

-- Chunked screenScan evaluation (8 x 12 rows) for MEMGATE <= 6 GiB; preserves exact `screened`.
private def launch7110_c0 : List (List Window) := [
  [⟨46,51,1800,2000,1031372289,1,1⟩,⟨52,57,2040,2240,1960113858,1,1⟩,⟨58,68,2280,2680,2143466959,1,1⟩,⟨69,91,2720,3600,2483514925,1,1⟩,⟨92,137,3640,5440,3052113431,1,1⟩,⟨138,229,5480,9120,3951395980,1,1⟩],
  [⟨45,45,1760,1760,2434412793,1,1⟩,⟨46,48,1800,1880,2515287373,1,1⟩,⟨49,54,1920,2120,2669718891,1,1⟩,⟨55,66,2160,2600,2954543940,1,1⟩,⟨67,89,2640,3520,3435325996,1,1⟩,⟨90,136,3560,5400,4252825851,1,1⟩,⟨137,229,5440,9120,5527342130,1,1⟩],
  [⟨43,43,1680,1680,3059863032,1,1⟩,⟨44,46,1720,1800,3165802258,1,1⟩,⟨47,52,1840,2040,3367763558,1,1⟩,⟨53,64,2080,2520,3739339347,1,1⟩,⟨65,88,2560,3480,4389920657,1,1⟩,⟨89,135,3520,5360,5445724129,1,1⟩,⟨136,229,5400,9120,7108705082,1,1⟩],
  [⟨41,41,1600,1600,3654307396,1,1⟩,⟨42,44,1640,1720,3786493502,1,1⟩,⟨45,50,1760,1960,4038049441,1,1⟩,⟨51,62,2000,2440,4499682304,1,1⟩,⟨63,86,2480,3400,5305510734,1,1⟩,⟨87,134,3440,5320,6635200349,1,1⟩,⟨135,229,5360,9120,8703110893,1,1⟩],
  [⟨39,40,1520,1560,4271257927,1,1⟩,⟨41,43,1600,1680,4429114436,1,1⟩,⟨44,49,1720,1920,4729313860,1,1⟩,⟨50,61,1960,2400,5279702230,1,1⟩,⟨62,85,2440,3360,6239670890,1,1⟩,⟨86,133,3400,5280,7823819236,1,1⟩,⟨134,229,5320,9120,10315918660,1,1⟩],
  [⟨36,37,1400,1440,4748042756,1,1⟩,⟨38,40,1480,1560,4936887924,1,1⟩,⟨41,46,1600,1800,5294865075,1,1⟩,⟨47,58,1840,2280,5948140885,1,1⟩,⟨59,82,2320,3240,7081469667,1,1⟩,⟨83,131,3280,5200,8978643736,1,1⟩,⟨132,229,5240,9120,11951652243,1,1⟩],
  [⟨33,34,1280,1320,5169895083,1,1⟩,⟨35,37,1360,1440,5392456677,1,1⟩,⟨38,43,1480,1680,5812790805,1,1⟩,⟨44,55,1720,2160,6575867529,1,1⟩,⟨56,80,2200,3160,7942336668,1,1⟩,⟨81,130,3200,5160,10165698087,1,1⟩,⟨131,229,5200,9120,13614414426,1,1⟩],
  [⟨30,30,1160,1160,5443530100,1,1⟩,⟨31,33,1200,1280,5706960322,1,1⟩,⟨34,39,1320,1520,6201435033,1,1⟩,⟨40,52,1560,2040,7160895498,1,1⟩,⟨53,77,2080,3040,8727747828,1,1⟩,⟨78,128,3080,5080,11311026890,1,1⟩,⟨129,229,5120,9120,15308033615,1,1⟩],
  [⟨25,25,960,960,5515434439,1,1⟩,⟨26,28,1000,1080,5831461142,1,1⟩,⟨29,34,1120,1320,6418629946,1,1⟩,⟨35,47,1360,1840,7541852921,1,1⟩,⟨48,73,1880,2880,9414662081,1,1⟩,⟨74,125,2920,4960,12398704810,1,1⟩,⟨126,229,5000,9120,17036122250,1,1⟩],
  [⟨19,19,720,720,5835702304,1,1⟩,⟨20,22,760,840,6097892803,1,1⟩,⟨23,29,880,1120,6517505775,1,1⟩,⟨30,42,1160,1640,7829294064,1,1⟩,⟨43,69,1680,2720,10050194640,1,1⟩,⟨70,122,2760,4840,13468134934,1,1⟩,⟨123,229,4880,9120,18802101729,1,1⟩],
  [⟨12,12,693,693,6379361021,1,1⟩,⟨13,19,693,720,6824391961,1,1⟩,⟨20,33,760,1280,8524950687,1,1⟩,⟨34,61,1320,2400,10293988890,1,1⟩,⟨62,117,2440,4640,14390340398,1,1⟩,⟨118,229,4680,9120,20609213607,1,1⟩],
  [⟨5,12,797,797,7095373179,1,1⟩,⟨13,19,759,759,7526762409,1,1⟩,⟨20,33,760,1280,9664515225,1,1⟩,⟨34,61,1320,2400,11153327442,1,1⟩,⟨62,117,2440,4640,15619454243,1,1⟩,⟨118,229,4680,9120,22460525106,1,1⟩]
]
private def launch7110_c1 : List (List Window) := [
  [⟨5,33,825,1280,11512180361,1,1⟩,⟨34,61,1320,2400,13269405927,1,1⟩,⟨62,117,2440,4640,18588429467,1,1⟩,⟨118,229,4680,9120,26764953463,1,1⟩],
  [⟨6,61,1440,2400,14232210580,1,1⟩,⟨62,117,2440,4640,19974841933,1,1⟩,⟨118,229,4680,9120,28881002379,1,1⟩],
  [⟨6,61,1530,2400,15203747349,1,1⟩,⟨62,117,2440,4640,21381863401,1,1⟩,⟨118,229,4680,9120,31050153311,1,1⟩],
  [⟨6,61,1023,2400,19081406131,1,1⟩,⟨62,117,2440,4640,22810482636,1,1⟩,⟨118,229,4680,9120,33274910408,1,1⟩],
  [⟨7,118,1710,4680,24374967945,1,1⟩,⟨119,229,4720,9120,35557625207,1,1⟩],
  [⟨7,118,1800,4680,25857618430,1,1⟩,⟨119,229,4720,9120,37900500621,1,1⟩],
  [⟨7,118,1890,4680,27364842981,1,1⟩,⟨119,229,4720,9120,40305595470,1,1⟩],
  [⟨8,118,1980,4680,28897452984,1,1⟩,⟨119,229,4720,9120,42774829488,1,1⟩],
  [⟨8,118,2070,4680,30456214162,1,1⟩,⟨119,229,4720,9120,45309988715,1,1⟩],
  [⟨8,118,2160,4680,32041847490,1,1⟩,⟨119,229,4720,9120,47912731187,1,1⟩],
  [⟨9,119,2250,4720,33820988014,1,1⟩,⟨120,229,4760,9120,50584592824,1,1⟩],
  [⟨9,119,2340,4720,35472333909,1,1⟩,⟨120,229,4760,9120,53326993428,1,1⟩]
]
private def launch7110_c2 : List (List Window) := [
  [⟨9,119,2430,4720,37152808406,1,1⟩,⟨120,229,4760,9120,56141242731,1,1⟩],
  [⟨10,119,2520,4720,38862971273,1,1⟩,⟨120,229,4760,9120,59028546410,1,1⟩],
  [⟨10,119,2610,4720,40603342545,1,1⟩,⟨120,229,4760,9120,61990012014,1,1⟩],
  [⟨10,119,2700,4720,45770345084,1,1⟩,⟨120,229,4760,9120,69791382723,1,1⟩],
  [⟨11,120,2790,4760,47938679272,1,1⟩,⟨121,229,4800,9120,73081635024,1,1⟩],
  [⟨11,120,2880,4760,49906231658,1,1⟩,⟨121,229,4800,9120,76450849440,1,1⟩],
  [⟨11,120,2970,4760,51906750078,1,1⟩,⟨121,229,4800,9120,79899881418,1,1⟩],
  [⟨12,120,3060,4760,53940607577,1,1⟩,⟨121,229,4800,9120,83429512180,1,1⟩],
  [⟨12,229,9120,9120,87040453336,1,1⟩],
  [⟨12,229,9120,9120,90733351292,1,1⟩],
  [⟨13,229,9120,9120,94508791437,1,1⟩],
  [⟨13,229,9120,9120,98367302103,1,1⟩]
]
private def launch7110_c3 : List (List Window) := [
  [⟨13,229,9120,9120,102309358307,1,1⟩],
  [⟨14,229,9120,9120,106335385281,1,1⟩],
  [⟨14,229,9120,9120,110445761779,1,1⟩],
  [⟨14,229,9120,9120,114640823189,1,1⟩],
  [⟨15,229,9120,9120,118920864440,1,1⟩],
  [⟨15,229,9120,9120,123286142721,1,1⟩],
  [⟨15,229,9120,9120,127736880022,1,1⟩],
  [⟨16,229,9120,9120,132273265497,1,1⟩],
  [⟨16,229,9120,9120,136895457673,1,1⟩],
  [⟨16,229,9120,9120,141603586499,1,1⟩],
  [⟨17,229,4410,9120,146022544197,1,1⟩],
  [⟨17,229,4500,9120,149686994572,1,1⟩]
]
private def launch7110_c4 : List (List Window) := [
  [⟨17,229,4590,9120,158520462337,1,1⟩],
  [⟨18,229,4680,9120,162361412515,1,1⟩],
  [⟨18,229,4770,9120,166238469685,1,1⟩],
  [⟨18,229,4860,9120,170151940063,1,1⟩],
  [⟨19,229,4950,9120,174102117418,1,1⟩],
  [⟨19,229,5040,9120,178089283292,1,1⟩],
  [⟨19,229,5130,9120,182113707227,1,1⟩],
  [⟨20,229,5220,9120,186175646991,1,1⟩],
  [⟨20,229,5310,9120,190275348801,1,1⟩],
  [⟨20,229,5400,9120,194413047551,1,1⟩],
  [⟨21,229,5490,9120,198588967032,1,1⟩],
  [⟨21,229,5580,9120,202803320163,1,1⟩]
]
private def launch7110_c5 : List (List Window) := [
  [⟨21,229,5670,9120,207056309205,1,1⟩],
  [⟨22,125,4059,4960,164333479122,1,1⟩,⟨126,177,5000,7040,190801057268,1,1⟩,⟨178,203,7080,8080,195652266511,1,1⟩,⟨204,216,8120,8600,203537995582,1,1⟩,⟨217,229,8640,9120,211348125989,1,1⟩],
  [⟨22,125,4125,4960,168252569238,1,1⟩,⟨126,177,5000,7040,196116158317,1,1⟩,⟨178,203,7080,8080,199577035725,1,1⟩,⟨204,216,8120,8600,207665561901,1,1⟩,⟨217,223,8640,8880,211989255930,1,1⟩,⟨224,226,8920,9000,213835933674,1,1⟩,⟨227,227,9040,9040,214450675084,1,1⟩],
  [⟨22,125,4191,4960,172214331201,1,1⟩,⟨126,177,5000,7040,201507765573,1,1⟩,⟨178,203,7080,8080,203534611413,1,1⟩,⟨204,216,8120,8600,211829101402,1,1⟩,⟨217,223,8640,8880,216263908439,1,1⟩,⟨224,226,8920,9000,218158250317,1,1⟩],
  [⟨23,126,4257,5000,177398002496,1,1⟩,⟨127,178,5040,7080,206880892171,1,1⟩,⟨179,204,7120,8120,208182082226,1,1⟩,⟨205,217,8160,8640,216679705234,1,1⟩,⟨218,223,8680,8880,220576410591,1,1⟩,⟨224,224,8920,8920,221224400850,1,1⟩],
  [⟨23,126,4323,5000,181479245351,1,1⟩,⟨127,178,5040,7080,212427841629,1,1⟩,⟨179,204,7120,8120,212221954308,1,1⟩,⟨205,217,8160,8640,220931974769,1,1⟩,⟨218,220,8680,8760,222931325829,1,1⟩,⟨221,222,8800,8840,224262125965,1,1⟩],
  [⟨23,126,4389,5000,185602880326,1,1⟩,⟨127,178,5040,7080,218052520464,1,1⟩,⟨179,204,7120,8120,216295232318,1,1⟩,⟨205,217,8160,8640,225220873542,1,1⟩,⟨218,220,8680,8760,227270072073,1,1⟩,⟨221,221,8800,8800,227952302783,1,1⟩],
  [⟨24,126,4455,5000,189768598178,1,1⟩,⟨127,178,5040,7080,223755269808,1,1⟩,⟨179,204,7120,8120,220402018943,1,1⟩,⟨205,217,8160,8640,229546520890,1,1⟩,⟨218,219,8680,8720,230946803317,1,1⟩],
  [⟨24,126,4521,5000,193976079333,1,1⟩,⟨127,178,5040,7080,229536425124,1,1⟩,⟨179,204,7120,8120,224542408903,1,1⟩,⟨205,217,8160,8640,233909027677,1,1⟩],
  [⟨24,126,4587,5000,198224994163,1,1⟩,⟨127,178,5040,7080,235396315978,1,1⟩,⟨179,204,7120,8120,228716489117,1,1⟩,⟨205,211,8160,8400,233890654318,1,1⟩,⟨212,214,8440,8520,236101493173,1,1⟩,⟨215,216,8560,8600,237573248276,1,1⟩],
  [⟨25,127,4653,5040,203599434184,1,1⟩,⟨128,178,5080,7080,240383249242,1,1⟩,⟨179,204,7120,8120,232924338856,1,1⟩,⟨205,211,8160,8400,238221540000,1,1⟩,⟨212,214,8440,8520,240485178181,1,1⟩],
  [⟨25,127,4719,5040,207003268994,1,1⟩,⟨128,178,5080,7080,246377834253,1,1⟩,⟨179,204,7120,8120,237166029896,1,1⟩,⟨205,211,8160,8400,242588040522,1,1⟩,⟨212,212,8440,8440,243360864248,1,1⟩]
]
private def launch7110_c6 : List (List Window) := [
  [⟨25,127,4785,5040,210425108684,1,1⟩,⟨128,178,5080,7080,252451791786,1,1⟩,⟨179,204,7120,8120,241441626672,1,1⟩,⟨205,208,8160,8280,244614883121,1,1⟩,⟨209,210,8320,8360,246198875866,1,1⟩],
  [⟨26,127,4851,5040,213864892768,1,1⟩,⟨128,178,5080,7080,258605424686,1,1⟩,⟨179,204,7120,8120,245751186427,1,1⟩,⟨205,208,8160,8280,248997771001,1,1⟩],
  [⟨26,127,4917,5040,217322554786,1,1⟩,⟨128,178,5080,7080,264839029018,1,1⟩,⟨179,204,7120,8120,250094759359,1,1⟩,⟨205,206,8160,8200,251756096564,1,1⟩],
  [⟨26,127,4983,5040,220798022366,1,1⟩,⟨128,178,5080,7080,271152893917,1,1⟩,⟨179,204,7120,8120,254472388761,1,1⟩,⟨205,205,8160,8160,255322113704,1,1⟩],
  [⟨27,128,5080,5080,224689022309,1,1⟩,⟨129,179,5120,7120,277493214852,1,1⟩,⟨180,192,7160,7640,248423356440,1,1⟩,⟨193,198,7680,7880,253661984093,1,1⟩,⟨199,201,7920,8000,256275047085,1,1⟩,⟨202,202,8040,8040,257145173421,1,1⟩],
  [⟨27,77,5115,5115,202792009812,1,1⟩,⟨78,128,5115,5115,229521945027,1,1⟩,⟨129,179,5120,7120,283972422972,1,1⟩,⟨180,192,7160,7640,252637442107,1,1⟩,⟨193,198,7680,7880,257991834027,1,1⟩,⟨199,200,7920,7960,259772966308,1,1⟩],
  [⟨27,77,5181,5181,208217815598,1,1⟩,⟨78,128,5181,5181,234257283073,1,1⟩,⟨129,179,5181,7120,288817547429,1,1⟩,⟨180,192,7160,7640,257632567927,1,1⟩,⟨193,198,7680,7880,262354273411,1,1⟩],
  [⟨28,78,5247,5247,214477647293,1,1⟩,⟨79,128,5247,5247,239052680319,1,1⟩,⟨129,179,5247,7120,293556567260,1,1⟩,⟨180,192,7160,7640,263584230661,1,1⟩,⟨193,195,7680,7760,263956060966,1,1⟩,⟨196,196,7800,7800,264887591223,1,1⟩],
  [⟨28,78,5313,5313,220133384240,1,1⟩,⟨79,128,5313,5313,243908822272,1,1⟩,⟨129,179,5313,7120,298328225088,1,1⟩,⟨180,192,7160,7640,269611283915,1,1⟩,⟨193,194,7680,7720,267371406989,1,1⟩],
  [⟨28,53,5379,5379,206598105982,1,1⟩,⟨54,78,5379,5379,225896333967,1,1⟩,⟨79,128,5379,5379,248826398113,1,1⟩,⟨129,179,5379,7120,303132496908,1,1⟩,⟨180,186,7160,7400,269736566455,1,1⟩,⟨187,189,7440,7520,267546247117,1,1⟩,⟨190,191,7560,7600,268830475017,1,1⟩],
  [⟨29,79,5445,5445,236697121792,1,1⟩,⟨80,129,5445,5445,259924507084,1,1⟩,⟨130,179,5445,7120,314503110983,1,1⟩,⟨180,192,7160,7640,287800087369,1,1⟩,⟨193,194,7680,7720,281937449552,1,1⟩],
  [⟨29,54,5511,5511,222219768268,1,1⟩,⟨55,79,5511,5511,241459525123,1,1⟩,⟨80,129,5511,5511,265071291913,1,1⟩,⟨130,179,5511,7120,319457153957,1,1⟩,⟨180,192,7160,7640,294168070542,1,1⟩]
]
private def launch7110_c7 : List (List Window) := [
  [⟨29,41,5577,5577,216841483142,1,1⟩,⟨42,54,5577,5577,227880336854,1,1⟩,⟨55,79,5577,5577,246184039720,1,1⟩,⟨80,129,5577,5577,270282430398,1,1⟩,⟨130,179,5577,7120,324443954174,1,1⟩,⟨180,186,7160,7400,294036741760,1,1⟩,⟨187,189,7440,7520,291678753929,1,1⟩],
  [⟨30,42,5643,5643,223191127174,1,1⟩,⟨43,54,5643,5643,233646439870,1,1⟩,⟨55,79,5643,5643,250965259247,1,1⟩,⟨80,129,5643,5643,275558631394,1,1⟩,⟨130,179,5643,7120,329463464352,1,1⟩,⟨180,186,7160,7400,300385376466,1,1⟩,⟨187,187,7440,7440,295783743224,1,1⟩],
  [⟨30,42,5994,5994,231870245996,1,1⟩,⟨43,54,5709,5709,239519333664,1,1⟩,⟨55,79,5709,5709,255803826349,1,1⟩,⟨80,129,5709,5709,280900606752,1,1⟩,⟨130,179,5709,7120,334515631107,1,1⟩,⟨180,183,7160,7280,303338055846,1,1⟩,⟨184,184,7320,7320,301149273036,1,1⟩],
  [⟨30,42,6367,6367,241571565556,1,1⟩,⟨43,54,5775,5775,245958407085,1,1⟩,⟨55,79,5775,5775,261312732417,1,1⟩,⟨80,129,5775,5775,286960520272,1,1⟩,⟨130,179,5775,7120,340338124334,1,1⟩,⟨180,181,7160,7200,308036304758,1,1⟩],
  [⟨31,43,6762,6762,248363947421,1,1⟩,⟨44,55,5841,5841,252996470055,1,1⟩,⟨56,80,5841,5841,266802221078,1,1⟩,⟨81,130,5841,5841,292969034031,1,1⟩,⟨131,155,5841,6160,312804281695,1,1⟩,⟨156,168,6200,6680,320830271498,1,1⟩,⟨169,174,6720,6920,315764075687,1,1⟩,⟨175,177,6960,7040,313996789875,1,1⟩,⟨178,178,7080,7080,312554343733,1,1⟩],
  [⟨35,37,7180,7180,250898951270,1,1⟩,⟨38,43,6838,6838,253184113745,1,1⟩,⟨44,55,6512,6512,258784320630,1,1⟩,⟨56,80,5907,5907,271837233312,1,1⟩,⟨81,130,5907,5907,298533773662,1,1⟩,⟨131,155,5907,6160,317327439444,1,1⟩,⟨156,168,6200,6680,327387979190,1,1⟩,⟨169,174,6720,6920,322255062648,1,1⟩],
  [⟨45,45,6914,6914,259303724221,1,1⟩,⟨46,46,6585,6585,259290895663,1,1⟩,⟨47,49,6585,6585,260846974376,1,1⟩,⟨50,55,6585,6585,263958339224,1,1⟩,⟨56,68,6272,6272,270597867800,1,1⟩,⟨69,80,5973,5973,277175280909,1,1⟩,⟨81,130,5973,5973,304425511306,1,1⟩,⟨131,155,5973,6160,322143750242,1,1⟩,⟨156,168,6200,6680,334291305812,1,1⟩,⟨169,171,6720,6800,325094125707,1,1⟩],
  [⟨58,58,6658,6658,270550938832,1,1⟩,⟨59,60,6658,6658,271608439606,1,1⟩,⟨61,63,6341,6341,272968537803,1,1⟩,⟨64,69,6039,6039,276209837414,1,1⟩,⟨70,81,6039,6039,282891869289,1,1⟩,⟨82,130,6039,6039,310132773772,1,1⟩,⟨131,155,6039,6160,326719627396,1,1⟩,⟨156,162,6200,6440,332450271437,1,1⟩,⟨163,165,6480,6560,329370911419,1,1⟩,⟨166,167,6600,6640,329122689092,1,1⟩],
  [⟨73,74,6410,6410,284147198356,1,1⟩,⟨75,75,6105,6105,284717790390,1,1⟩,⟨76,81,6105,6105,288124418569,1,1⟩,⟨82,106,6105,6105,302308243763,1,1⟩,⟨107,130,6105,6105,315910412728,1,1⟩,⟨131,155,6105,6160,331320108164,1,1⟩,⟨156,162,6200,6440,339016973052,1,1⟩],
  [⟨92,92,6171,6171,299785976267,1,1⟩,⟨93,93,6171,6171,300364614683,1,1⟩,⟨94,94,6171,6171,300943230168,1,1⟩,⟨95,100,6171,6171,304414448849,1,1⟩,⟨101,106,6171,6171,307884874427,1,1⟩,⟨107,130,6171,6171,321759158876,1,1⟩,⟨131,155,6171,6171,336200111204,1,1⟩],
  [],
  []
]
def launch7110 : List (List Window) :=
  launch7110_c0 ++ launch7110_c1 ++ launch7110_c2 ++ launch7110_c3 ++ launch7110_c4 ++ launch7110_c5 ++ launch7110_c6 ++ launch7110_c7

private def screenScanChunk : ℕ → List (List Window) → Bool
  | _, [] => true
  | i, L :: M => screenCover i (bottom7110 i) L && screenScanChunk (i + 1) M

private theorem screenScan_append (i : ℕ) (A B : List (List Window))
    (hA : screenScanChunk i A = true) (hB : screenScan (i + A.length) B = true) :
    screenScan i (A ++ B) = true := by
  induction A generalizing i with
  | nil => simpa using hB
  | cons L M ih =>
    simp only [List.cons_append, screenScan, screenScanChunk, Bool.and_eq_true] at hA ⊢
    refine ⟨hA.1, ih (i + 1) hA.2 ?_⟩
    simpa [List.length_cons, Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using hB

private theorem screenScan_of_chunk_end (i : ℕ) (A : List (List Window))
    (hA : screenScanChunk i A = true) (hEnd : 98 < i + A.length) :
    screenScan i A = true := by
  have h := screenScan_append i A [] hA (by simp [screenScan, hEnd])
  simpa using h

private theorem screened_c0 : screenScanChunk 3 launch7110_c0 = true := by decide +kernel
private theorem screened_c1 : screenScanChunk 15 launch7110_c1 = true := by decide +kernel
private theorem screened_c2 : screenScanChunk 27 launch7110_c2 = true := by decide +kernel
private theorem screened_c3 : screenScanChunk 39 launch7110_c3 = true := by decide +kernel
private theorem screened_c4 : screenScanChunk 51 launch7110_c4 = true := by decide +kernel
private theorem screened_c5 : screenScanChunk 63 launch7110_c5 = true := by decide +kernel
private theorem screened_c6 : screenScanChunk 75 launch7110_c6 = true := by decide +kernel
private theorem screened_c7 : screenScanChunk 87 launch7110_c7 = true := by decide +kernel

theorem screened : screenScan 3 launch7110 = true := by
  unfold launch7110
  have h7 : screenScan 87 launch7110_c7 = true := screenScan_of_chunk_end 87 launch7110_c7 screened_c7 (by decide)
  have h6 : screenScan 75 (launch7110_c6 ++ launch7110_c7) = true := screenScan_append 75 launch7110_c6 launch7110_c7 screened_c6 h7
  have h5 : screenScan 63 (launch7110_c5 ++ (launch7110_c6 ++ launch7110_c7)) = true := screenScan_append 63 launch7110_c5 (launch7110_c6 ++ launch7110_c7) screened_c5 h6
  have h4 : screenScan 51 (launch7110_c4 ++ (launch7110_c5 ++ launch7110_c6 ++ launch7110_c7)) = true := screenScan_append 51 launch7110_c4 (launch7110_c5 ++ launch7110_c6 ++ launch7110_c7) screened_c4 h5
  have h3 : screenScan 39 (launch7110_c3 ++ (launch7110_c4 ++ launch7110_c5 ++ launch7110_c6 ++ launch7110_c7)) = true := screenScan_append 39 launch7110_c3 (launch7110_c4 ++ launch7110_c5 ++ launch7110_c6 ++ launch7110_c7) screened_c3 h4
  have h2 : screenScan 27 (launch7110_c2 ++ (launch7110_c3 ++ launch7110_c4 ++ launch7110_c5 ++ launch7110_c6 ++ launch7110_c7)) = true := screenScan_append 27 launch7110_c2 (launch7110_c3 ++ launch7110_c4 ++ launch7110_c5 ++ launch7110_c6 ++ launch7110_c7) screened_c2 h3
  have h1 : screenScan 15 (launch7110_c1 ++ (launch7110_c2 ++ launch7110_c3 ++ launch7110_c4 ++ launch7110_c5 ++ launch7110_c6 ++ launch7110_c7)) = true := screenScan_append 15 launch7110_c1 (launch7110_c2 ++ launch7110_c3 ++ launch7110_c4 ++ launch7110_c5 ++ launch7110_c6 ++ launch7110_c7) screened_c1 h2
  have h0 : screenScan 3 (launch7110_c0 ++ (launch7110_c1 ++ launch7110_c2 ++ launch7110_c3 ++ launch7110_c4 ++ launch7110_c5 ++ launch7110_c6 ++ launch7110_c7)) = true := screenScan_append 3 launch7110_c0 (launch7110_c1 ++ launch7110_c2 ++ launch7110_c3 ++ launch7110_c4 ++ launch7110_c5 ++ launch7110_c6 ++ launch7110_c7) screened_c0 h1
  simpa only [List.append_assoc] using h0
end Aster71.Tests
end
