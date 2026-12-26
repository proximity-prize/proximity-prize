-- PrimeSupply
import ProximityPrize.SubmissionLower.Slateord10_8
import ProximityPrize.SubmissionLower.BevelPoint
import ProximityPrize.SubmissionLower.Arc037
set_option linter.all false
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 2100000
set_option maxRecDepth 24000
set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 4800000
set_option maxRecDepth 30000
noncomputable section
namespace Aster71.Contact.ShortCut
open Aster71.Biv Module
theorem small_bill_cost : Contact.cost 7619 3284 3284 5660 = 9380800798242902 := by
  rewrite [cost_fast (by decide)]
  decide +kernel

theorem first_178382 :
    3*columns 7619 1199 1199 132034 (5660*178373) +
      3*columns 7556 1128 1128 132034 (5660*178373) +
      3*columns 7483 1047 1047 132034 (5660*178373) +
      3*columns 7399 952 952 132034 (5660*178373) +
      3*columns 7302 842 842 132034 (5660*178373) +
      3*columns 7190 713 713 132034 (5660*178373) +
      3*columns 7062 556 556 132034 (5660*178373) +
        262144*cost 7619 3284 3284 5660 + 17711116783558918356 ≤
    columns 7619 3284 3284 132034 (5660*178373) +
        3*columns 7556 1199 1199 132034 (5660*178373) +
      3*columns 7483 1128 1128 132034 (5660*178373) +
      3*columns 7399 1047 1047 132034 (5660*178373) +
      3*columns 7302 952 952 132034 (5660*178373) +
      3*columns 7190 842 842 132034 (5660*178373) +
      3*columns 7062 713 713 132034 (5660*178373) +
      3*columns 6915 556 556 132034 (5660*178373) +
        262144*8895142250549 := by
  rewrite [small_bill_cost,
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
    17711116783558918356 ≤ finrank k (vault pin msg 5660 7619 3284 3284 132034 (5660*178373)) := by
  have h := corner_bound pin msg 132034 (5660*178373)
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


def freshSum : ℚ := 46561503890930254457579612/46339

def firstHeight (m j : ℕ) := m*178373-46339*j

def firstTier (E : Type) [Field E] [Algebra (Polynomial k) E] (ρ : K →+* k)
    (fam : Family) (m a w j : ℕ) :=
  strata E (grid ρ) (word ρ fam) m a w 132034 (firstHeight m j)

theorem firstVault (hf : F ∈ vault (grid ρ) (word ρ fam) m a w w 132034 (firstHeight m j))
    (hdeg : ∀ {z}, z ∈ fam.labels → (fam.g z).natDegree ≤ 132034)
    (hz : z ∈ fam.labels) : toE F ∈ thick (fieldJet E ρ fam z) (j+1) := by
  by_cases hh : 0 < firstHeight m j
  · obtain ⟨hp,ha⟩ := mem_vault.mp hf
    have ht := ((physical_iff hh).mp hp).2
    exact sample_order (g:=46339) hz (hdeg hz) (by decide) (Nat.lt_sub_iff_add_lt.mp ht) ha
  rw [Nat.eq_zero_of_not_pos hh,vault_zero,Submodule.mem_bot] at hf
  rw [hf,map_zero]
  exact zero_mem _

theorem firstStage (ρ : K →+* k) (fam : Family)
    (hdeg : ∀ {z}, z ∈ fam.labels → (fam.g z).natDegree ≤ 132034) (m a w j : ℕ) :
    Stage fam.labels (fieldJet E ρ fam) a w (j+1) (firstTier E ρ fam m a w j) := by
  refine ⟨strata_cap,?_⟩
  intro R hR z hz
  have hs : firstTier E ρ fam m a w j ≤ (thick (fieldJet E ρ fam z) (j+1)).restrictScalars E := by
    apply Submodule.span_le.mpr
    rintro _ ⟨F,hF,rfl⟩
    exact firstVault hF hdeg hz
  exact hs hR

structure OpeningSurplus : Prop where
  two : 3*columns 144500 23527 23527 132034 (107530*178373) +
      3*columns 142598 21536 21536 132034 (107530*178373) +
      3*columns 140580 19412 19412 132034 (107530*178373) +
      3*columns 138418 17118 17118 132034 (107530*178373) +
      3*columns 136067 14592 14592 132034 (107530*178373) +
      3*columns 133453 11720 11720 132034 (107530*178373) +
      3*columns 130435 8225 8225 132034 (107530*178373) +
        262144*cost 144500 63000 63000 107530 + 46561503890930254457579612 ≤
    columns 144500 63000 63000 132034 (107530*178373) +
        3*columns 142598 23527 23527 132034 (107530*178373) +
      3*columns 140580 21536 21536 132034 (107530*178373) +
      3*columns 138418 19412 19412 132034 (107530*178373) +
      3*columns 136067 17118 17118 132034 (107530*178373) +
      3*columns 133453 14592 14592 132034 (107530*178373) +
      3*columns 130435 11720 11720 132034 (107530*178373) +
      3*columns 126643 8225 8225 132034 (107530*178373) +
        262144*29405339901726933349
theorem early_scalar {r a b n : ℕ} {s : ℚ} (he : 46339*s≤(r:ℚ))
    (hh : a+r ≤ b) (ht : b ≤ a+46339*n) : s ≤ (n:ℚ) := by
  apply le_of_mul_le_mul_left _ (by decide : (0:ℚ)<46339)
  apply he.trans
  have hx : r ≤ 46339*n := Nat.le_of_add_le_add_left (hh.trans ht)
  exact_mod_cast hx

variable [CharP k 2130706433] [CharP E 2130706433] [Infinite E]

theorem early_bill (ρ : K →+* k) (fam : Family)
    (hdeg : ∀ {z}, z ∈ fam.labels → (fam.g z).natDegree ≤ 132034) :
    columns 144500 63000 63000 132034 (107530*178373) +
        3*columns 142598 23527 23527 132034 (107530*178373) +
      3*columns 140580 21536 21536 132034 (107530*178373) +
      3*columns 138418 19412 19412 132034 (107530*178373) +
      3*columns 136067 17118 17118 132034 (107530*178373) +
      3*columns 133453 14592 14592 132034 (107530*178373) +
      3*columns 130435 11720 11720 132034 (107530*178373) +
      3*columns 126643 8225 8225 132034 (107530*178373) +
        262144*29405339901726933349 ≤
      3*columns 144500 23527 23527 132034 (107530*178373) +
      3*columns 142598 21536 21536 132034 (107530*178373) +
      3*columns 140580 19412 19412 132034 (107530*178373) +
      3*columns 138418 17118 17118 132034 (107530*178373) +
      3*columns 136067 14592 14592 132034 (107530*178373) +
      3*columns 133453 11720 11720 132034 (107530*178373) +
      3*columns 130435 8225 8225 132034 (107530*178373) +
        262144*cost 144500 63000 63000 107530 +
        46339*∑ j ∈ range 144500,finrank E (firstTier E ρ fam 107530 144500 63000 j) := by
  have h := MidCut.corner_bound (grid ρ) (word ρ fam) 132034 (107530*178373)
  rw [IRSProfile.card_index] at h
  refine h.trans (Nat.add_le_add_left ?_ _)
  apply tally (fun n => finrank k (vault (grid ρ) (word ρ fam) 107530 144500 63000 63000 132034 n))
    (fun j => finrank E (firstTier E ρ fam 107530 144500 63000 j)) (107530*178373) 46339 144500
  · rw [vault_zero,finrank_bot]
  · exact fun j i hi => strata_step hi
  obtain ⟨z,hz,_⟩ := fam.pair
  rw [(firstStage ρ fam hdeg 107530 144500 63000 144500).small (Nat.lt_succ_self _) ⟨z,hz⟩,finrank_bot]

def early_supply (h : OpeningSurplus) (ρ : K →+* k) (fam : Family)
    (hdeg : ∀ {z}, z ∈ fam.labels → (fam.g z).natDegree ≤ 132034) :
    Supply fam.labels (fieldJet E ρ fam) 144500 63000 144500 (fun _ _ => True) freshSum where
  spaces := firstTier E ρ fam 107530 144500 63000
  proper := fun j _ => firstStage ρ fam hdeg 107530 144500 63000 j
  rows := fun _ _ _ _ => Submodule.subset_span trivial
  lower := early_scalar (by unfold freshSum;norm_num) h.two (early_bill ρ fam hdeg)


theorem firstRow (hf : F ∈ physical k 7619 3284 3284 132034 n)
    (hn : n ≤ 5660*178373) : ShortEq k (toE F) := by
  refine ⟨F,10903,5660*178373+50*7619,⟨?_,?_⟩,by decide,rfl⟩
  · intro x hx
    obtain ⟨he,ht⟩ := phys_mem.mp hf x hx
    have hd := (entry.mp he).1
    omega
  intro x hx
  obtain ⟨hd,hw,_⟩ := entry.mp (phys_mem.mp hf x hx).1
  exact Nat.add_le_add hd hw
theorem firstShort (ρ : K →+* k) (fam : Family)
    (hdeg : ∀ {z}, z ∈ fam.labels → (fam.g z).natDegree ≤ 132034) (j : ℕ) :
    firstTier E ρ fam 5660 7619 3284 j ≤
      Submodule.span E {F | brief k fam.labels (fieldJet E ρ fam) 7619 (j+1) F} := by
  apply Submodule.span_mono
  rintro _ ⟨F,hF,rfl⟩
  exact ⟨(flat_mem.mp (vault_cap (E:=E) hF)).1,
    Finset.sup_le_iff.mp (flat_mem.mp (vault_cap (E:=E) hF)).2,
    firstRow (mem_vault.mp hF).1 (Nat.sub_le ..),fun z hz => firstVault hF hdeg hz⟩
theorem firstBill (ρ : K →+* k) (fam : Family)
    (hdeg : ∀ {z}, z ∈ fam.labels → (fam.g z).natDegree ≤ 132034) (m a w : ℕ) :
    finrank k (vault (grid ρ) (word ρ fam) m a w w 132034 (m*178373)) ≤
      46339*∑ j ∈ range a,finrank E (firstTier E ρ fam m a w j) := by
  apply tally (fun n => finrank k (vault (grid ρ) (word ρ fam) m a w w 132034 n))
    (fun j => finrank E (firstTier E ρ fam m a w j)) (m*178373) 46339 a
  · rw [vault_zero,finrank_bot]
  · exact fun j i hi => strata_step hi
  obtain ⟨z,hz,_⟩ := fam.pair
  rw [(firstStage ρ fam hdeg m a w a).small (Nat.lt_succ_self _) ⟨z,hz⟩,finrank_bot]
def tinySum : ℚ := 17711116783558918356/46339

def tiny_supply (ρ : K →+* k) (fam : Family)
    (hdeg : ∀ {z}, z ∈ fam.labels → (fam.g z).natDegree ≤ 132034) :
    Supply fam.labels (fieldJet E ρ fam) 7619 3284 7619
      (brief k fam.labels (fieldJet E ρ fam) 7619) tinySum where
  spaces := firstTier E ρ fam 5660 7619 3284
  proper := fun j _ => firstStage ρ fam hdeg 5660 7619 3284 j
  rows := fun j _ => firstShort ρ fam hdeg j
  lower := by
    have hr := (ShortCut.firstRank (grid ρ) (word ρ fam) IRSProfile.card_index).trans
      (firstBill (E:=E) ρ fam hdeg 5660 7619 3284)
    apply le_of_mul_le_mul_left _ (by decide : (0:ℚ)<46339)
    unfold tinySum
    rw [mul_div_cancel₀ _ (by decide : (46339:ℚ) ≠ 0)]
    exact_mod_cast hr


set_option maxHeartbeats 4000000 in
set_option maxRecDepth 30000 in
theorem compactRank {k ι : Type} [Field k] [Fintype ι] (pin msg : ι → k)
    (hc : Fintype.card ι = 262144) :
    48668059094 ≤ finrank k (vault pin msg 188 253 110 110 132034 (188*178373)) := by
  have h := vault_bound pin msg 188 253 110 110 132034 (188*178373)
  rw [hc] at h
  apply Nat.le_of_add_le_add_left (Nat.le_trans _ h)
  rewrite [Biv.linear_fast (by decide) (by decide),Biv.cost_fast (by decide)]
  decide +kernel

theorem smallRow (hf : F ∈ physical k 253 110 110 132034 n)
    (hn : n ≤ 188*178373) : ShortEq k (toE F) := by
  refine ⟨F,363,188*178373+50*253,⟨?_,?_⟩,by decide,rfl⟩
  · intro x hx
    obtain ⟨he,ht⟩ := phys_mem.mp hf x hx
    have hd := (entry.mp he).1
    omega
  intro x hx
  obtain ⟨hd,hw,_⟩ := entry.mp (phys_mem.mp hf x hx).1
  exact Nat.add_le_add hd hw
theorem smallShort (ρ : K →+* k) (fam : Family)
    (hdeg : ∀ {z}, z ∈ fam.labels → (fam.g z).natDegree ≤ 132034) (j : ℕ) :
    firstTier E ρ fam 188 253 110 j ≤
      Submodule.span E {F | compactRow k fam.labels (fieldJet E ρ fam) 253 (j+1) F} := by
  apply Submodule.span_mono
  rintro _ ⟨F,hF,rfl⟩
  exact ⟨(flat_mem.mp (vault_cap (E:=E) hF)).1,
    Finset.sup_le_iff.mp (flat_mem.mp (vault_cap (E:=E) hF)).2,
    smallRow (mem_vault.mp hF).1 (Nat.sub_le ..),fun z hz => firstVault hF hdeg hz⟩
def compactSum : ℚ := 48668059094/46339

def compact_supply (ρ : K →+* k) (fam : Family)
    (hdeg : ∀ {z}, z ∈ fam.labels → (fam.g z).natDegree ≤ 132034) :
    Supply fam.labels (fieldJet E ρ fam) 253 110 253
      (compactRow k fam.labels (fieldJet E ρ fam) 253) compactSum where
  spaces := firstTier E ρ fam 188 253 110
  proper := fun j _ => firstStage ρ fam hdeg 188 253 110 j
  rows := fun j _ => smallShort ρ fam hdeg j
  lower := by
    have hr := (compactRank (grid ρ) (word ρ fam) IRSProfile.card_index).trans
      (firstBill (E:=E) ρ fam hdeg 188 253 110)
    apply le_of_mul_le_mul_left _ (by decide : (0:ℚ)<46339)
    unfold compactSum
    rw [mul_div_cancel₀ _ (by decide : (46339:ℚ) ≠ 0)]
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
set_option Elab.async false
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
set_option Elab.async false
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
    (fun i _ => mean_limit hs hw hd hc ha hb hu ha' ht hv z i 1440000)
  unfold meanBill meanCell scaled
  simp only [←sum_div]
  refine (div_le_div_of_nonneg_right hh (by positivity : (0:ℚ) ≤ 6*720*h^2)).trans_eq ?_
  unfold tail fourth
  rw [sum_sub_distrib,←mul_sum,←sum_div,←sum_div,gross,gross,powers,powers]
  ring

end Aster71.Layers
end
end
