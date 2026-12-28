import ProximityPrize.SubmissionLower.BevelBank
import ProximityPrize.SubmissionLower.Arc037
import ProximityPrize.SubmissionLower.Arc020
import ProximityPrize.SubmissionLower.Arc018
import ProximityPrize.SubmissionLower.Arc029
import ProximityPrize.SubmissionLower.BevelTangent
import ProximityPrize.SubmissionLower.Firm12List0

set_option linter.all false
set_option Elab.async false

section UnitHingeShift
-- PrimeSupply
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
    3*columns 7619 1199 1199 132078 (5684*178344) +
      3*columns 7556 1128 1128 132078 (5684*178344) +
      3*columns 7483 1047 1047 132078 (5684*178344) +
      3*columns 7399 952 952 132078 (5684*178344) +
      3*columns 7302 842 842 132078 (5684*178344) +
      3*columns 7190 713 713 132078 (5684*178344) +
      3*columns 7062 556 556 132078 (5684*178344) +
        262144*cost 7619 3284 3284 5684 + 15420079016980111404 ≤
    columns 7619 3284 3284 132078 (5684*178344) +
        3*columns 7556 1199 1199 132078 (5684*178344) +
      3*columns 7483 1128 1128 132078 (5684*178344) +
      3*columns 7399 1047 1047 132078 (5684*178344) +
      3*columns 7302 952 952 132078 (5684*178344) +
      3*columns 7190 842 842 132078 (5684*178344) +
      3*columns 7062 713 713 132078 (5684*178344) +
      3*columns 6915 556 556 132078 (5684*178344) +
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
    15420079016980111404 ≤ finrank k (vault pin msg 5684 7619 3284 3284 132078 (5684*178344)) := by
  have h := corner_bound pin msg 132078 (5684*178344)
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


def freshSum : ℚ := 41076417641445931966687968/46266

def firstHeight (m j : ℕ) := m*178344-46266*j

def firstTier (E : Type) [Field E] [Algebra (Polynomial k) E] (ρ : K →+* k)
    (fam : Family) (m a w j : ℕ) :=
  strata E (grid ρ) (word ρ fam) m a w 132078 (firstHeight m j)

theorem firstVault (hf : F ∈ vault (grid ρ) (word ρ fam) m a w w 132078 (firstHeight m j))
    (hdeg : ∀ {z}, z ∈ fam.labels → (fam.g z).natDegree ≤ 132078)
    (hz : z ∈ fam.labels) : toE F ∈ thick (fieldJet E ρ fam z) (j+1) := by
  by_cases hh : 0 < firstHeight m j
  · obtain ⟨hp,ha⟩ := mem_vault.mp hf
    have ht := ((physical_iff hh).mp hp).2
    exact sample_order (g:=46266) hz (hdeg hz) (by decide) (Nat.lt_sub_iff_add_lt.mp ht) ha
  rw [Nat.eq_zero_of_not_pos hh,vault_zero,Submodule.mem_bot] at hf
  rw [hf,map_zero]
  exact zero_mem _

theorem firstStage (ρ : K →+* k) (fam : Family)
    (hdeg : ∀ {z}, z ∈ fam.labels → (fam.g z).natDegree ≤ 132078) (m a w j : ℕ) :
    Stage fam.labels (fieldJet E ρ fam) a w (j+1) (firstTier E ρ fam m a w j) := by
  refine ⟨strata_cap,?_⟩
  intro R hR z hz
  have hs : firstTier E ρ fam m a w j ≤ (thick (fieldJet E ρ fam z) (j+1)).restrictScalars E := by
    apply Submodule.span_le.mpr
    rintro _ ⟨F,hF,rfl⟩
    exact firstVault hF hdeg hz
  exact hs hR

structure OpeningSurplus : Prop where
  two : 3*columns 144500 23527 23527 132078 (107530*178344) +
      3*columns 142598 21536 21536 132078 (107530*178344) +
      3*columns 140580 19412 19412 132078 (107530*178344) +
      3*columns 138418 17118 17118 132078 (107530*178344) +
      3*columns 136067 14592 14592 132078 (107530*178344) +
      3*columns 133453 11720 11720 132078 (107530*178344) +
      3*columns 130435 8225 8225 132078 (107530*178344) +
        262144*cost 144500 63000 63000 107530 + 41076417641445931966687968 ≤
    columns 144500 63000 63000 132078 (107530*178344) +
        3*columns 142598 23527 23527 132078 (107530*178344) +
      3*columns 140580 21536 21536 132078 (107530*178344) +
      3*columns 138418 19412 19412 132078 (107530*178344) +
      3*columns 136067 17118 17118 132078 (107530*178344) +
      3*columns 133453 14592 14592 132078 (107530*178344) +
      3*columns 130435 11720 11720 132078 (107530*178344) +
      3*columns 126643 8225 8225 132078 (107530*178344) +
        262144*29405339901726933349
theorem early_scalar {r a b n : ℕ} {s : ℚ} (he : 46266*s≤(r:ℚ))
    (hh : a+r ≤ b) (ht : b ≤ a+46266*n) : s ≤ (n:ℚ) := by
  apply le_of_mul_le_mul_left _ (by decide : (0:ℚ)<46266)
  apply he.trans
  have hx : r ≤ 46266*n := Nat.le_of_add_le_add_left (hh.trans ht)
  exact_mod_cast hx

variable [CharP k 2130706433] [CharP E 2130706433] [Infinite E]

theorem early_bill (ρ : K →+* k) (fam : Family)
    (hdeg : ∀ {z}, z ∈ fam.labels → (fam.g z).natDegree ≤ 132078) :
    columns 144500 63000 63000 132078 (107530*178344) +
        3*columns 142598 23527 23527 132078 (107530*178344) +
      3*columns 140580 21536 21536 132078 (107530*178344) +
      3*columns 138418 19412 19412 132078 (107530*178344) +
      3*columns 136067 17118 17118 132078 (107530*178344) +
      3*columns 133453 14592 14592 132078 (107530*178344) +
      3*columns 130435 11720 11720 132078 (107530*178344) +
      3*columns 126643 8225 8225 132078 (107530*178344) +
        262144*29405339901726933349 ≤
      3*columns 144500 23527 23527 132078 (107530*178344) +
      3*columns 142598 21536 21536 132078 (107530*178344) +
      3*columns 140580 19412 19412 132078 (107530*178344) +
      3*columns 138418 17118 17118 132078 (107530*178344) +
      3*columns 136067 14592 14592 132078 (107530*178344) +
      3*columns 133453 11720 11720 132078 (107530*178344) +
      3*columns 130435 8225 8225 132078 (107530*178344) +
        262144*cost 144500 63000 63000 107530 +
        46266*∑ j ∈ range 144500,finrank E (firstTier E ρ fam 107530 144500 63000 j) := by
  have h := MidCut.corner_bound (grid ρ) (word ρ fam) 132078 (107530*178344)
  rw [IRSProfile.card_index] at h
  refine h.trans (Nat.add_le_add_left ?_ _)
  apply tally (fun n => finrank k (vault (grid ρ) (word ρ fam) 107530 144500 63000 63000 132078 n))
    (fun j => finrank E (firstTier E ρ fam 107530 144500 63000 j)) (107530*178344) 46266 144500
  · rw [vault_zero,finrank_bot]
  · exact fun j i hi => strata_step hi
  obtain ⟨z,hz,_⟩ := fam.pair
  rw [(firstStage ρ fam hdeg 107530 144500 63000 144500).small (Nat.lt_succ_self _) ⟨z,hz⟩,finrank_bot]

def early_supply (h : OpeningSurplus) (ρ : K →+* k) (fam : Family)
    (hdeg : ∀ {z}, z ∈ fam.labels → (fam.g z).natDegree ≤ 132078) :
    Supply fam.labels (fieldJet E ρ fam) 144500 63000 144500 (fun _ _ => True) freshSum where
  spaces := firstTier E ρ fam 107530 144500 63000
  proper := fun j _ => firstStage ρ fam hdeg 107530 144500 63000 j
  rows := fun _ _ _ _ => Submodule.subset_span trivial
  lower := early_scalar (by unfold freshSum;norm_num) h.two (early_bill ρ fam hdeg)


theorem firstRow (hf : F ∈ physical k 7619 3284 3284 132078 n)
    (hn : n ≤ 5684*178344) : ShortEq k (toE F) := by
  refine ⟨F,10903,5684*178344+50*7619,⟨?_,?_⟩,by decide,rfl⟩
  · intro x hx
    obtain ⟨he,ht⟩ := phys_mem.mp hf x hx
    have hd := (entry.mp he).1
    omega
  intro x hx
  obtain ⟨hd,hw,_⟩ := entry.mp (phys_mem.mp hf x hx).1
  exact Nat.add_le_add hd hw
theorem firstShort (ρ : K →+* k) (fam : Family)
    (hdeg : ∀ {z}, z ∈ fam.labels → (fam.g z).natDegree ≤ 132078) (j : ℕ) :
    firstTier E ρ fam 5684 7619 3284 j ≤
      Submodule.span E {F | brief k fam.labels (fieldJet E ρ fam) 7619 (j+1) F} := by
  apply Submodule.span_mono
  rintro _ ⟨F,hF,rfl⟩
  exact ⟨(flat_mem.mp (vault_cap (E:=E) hF)).1,
    Finset.sup_le_iff.mp (flat_mem.mp (vault_cap (E:=E) hF)).2,
    firstRow (mem_vault.mp hF).1 (Nat.sub_le ..),fun z hz => firstVault hF hdeg hz⟩
theorem firstBill (ρ : K →+* k) (fam : Family)
    (hdeg : ∀ {z}, z ∈ fam.labels → (fam.g z).natDegree ≤ 132078) (m a w : ℕ) :
    finrank k (vault (grid ρ) (word ρ fam) m a w w 132078 (m*178344)) ≤
      46266*∑ j ∈ range a,finrank E (firstTier E ρ fam m a w j) := by
  apply tally (fun n => finrank k (vault (grid ρ) (word ρ fam) m a w w 132078 n))
    (fun j => finrank E (firstTier E ρ fam m a w j)) (m*178344) 46266 a
  · rw [vault_zero,finrank_bot]
  · exact fun j i hi => strata_step hi
  obtain ⟨z,hz,_⟩ := fam.pair
  rw [(firstStage ρ fam hdeg m a w a).small (Nat.lt_succ_self _) ⟨z,hz⟩,finrank_bot]
def tinySum : ℚ := 15420079016980111404/46266

def tiny_supply (ρ : K →+* k) (fam : Family)
    (hdeg : ∀ {z}, z ∈ fam.labels → (fam.g z).natDegree ≤ 132078) :
    Supply fam.labels (fieldJet E ρ fam) 7619 3284 7619
      (brief k fam.labels (fieldJet E ρ fam) 7619) tinySum where
  spaces := firstTier E ρ fam 5684 7619 3284
  proper := fun j _ => firstStage ρ fam hdeg 5684 7619 3284 j
  rows := fun j _ => firstShort ρ fam hdeg j
  lower := by
    have hr := (ShortCut.firstRank (grid ρ) (word ρ fam) IRSProfile.card_index).trans
      (firstBill (E:=E) ρ fam hdeg 5684 7619 3284)
    apply le_of_mul_le_mul_left _ (by decide : (0:ℚ)<46266)
    unfold tinySum
    rw [mul_div_cancel₀ _ (by decide : (46266:ℚ) ≠ 0)]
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

-- PrimeWindow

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

def startBudget := 887831618066094582774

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
  | 11 => [⟨183,0,218521502352,218521502352⟩,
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
      ⟨247,45,246941955932,1654526502177⟩,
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
    (hh : 117445*y*p*min (6*(720*n)+3*κ*f) (12*(720*n)+κ*f) ≤ ε^2*f*(q*6*f)) :
    117445*(y:ℚ)*(p/q)*min (density f n+κ/2) (2*density f n+κ/6) ≤ (ε:ℚ)^2*f := by
  have hf' : (0:ℚ) < f := by exact_mod_cast hf
  have hq' : (0:ℚ) < q := by exact_mod_cast hq
  rcases le_total (6*(720*n)+3*κ*f) (12*(720*n)+κ*f) with ha|ha
  · rw [min_eq_left ha] at hh
    have he : 117445*(y:ℚ)*p*(6*(720*n)+3*κ*f) ≤ (ε:ℚ)^2*f*(q*6*f) := by exact_mod_cast hh
    refine le_trans (mul_le_mul_of_nonneg_left (min_le_left _ _) (by positivity)) ?_
    rw [density_eq,Nat.cast_mul,Nat.cast_ofNat]
    field_simp
    linarith only [he]
  rw [min_eq_right ha] at hh
  have he : 117445*(y:ℚ)*p*(12*(720*n)+κ*f) ≤ (ε:ℚ)^2*f*(q*6*f) := by exact_mod_cast hh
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
    117445*y*p*min (6*(720*n)+3*κ*f) (12*(720*n)+κ*f) ≤ ε^2*f*(q*6*f) ∧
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
  D.hi ≤ 247 ∧ 0 < D.eps ∧
    startGateI D.lo u r t z n D.hi D.lo D.left f κ D.eps p q D.first ∧
    startGateI D.hi u r t z n D.hi D.lo D.right f κ D.eps p q D.last

instance : Decidable (startWindowI D u r t z n f) := by
  unfold startWindowI;dsimp only;infer_instance

theorem startWindowI.sound (h : startWindowI D u r t z n f) (hu : 3 ≤ u) (hl : D.lo ≤ b) (hv : b ≤ D.hi) :
    Licensed 144500 63000 b u r t z n f freshSum := by
  obtain ⟨ha,hb,h₁,h₂⟩ := h
  exact Licensed.between h₁.1 h₁.sound h₂.sound (by positivity) (by positivity) hu ha hl hv

private theorem cheapMixedChain (l : ℕ) (hi : l*46266 < 15420079016980111404) : l*46266 < 15420079016980111404 := hi

def openingLight (l u r t z : ℕ) :=
  0 < l ∧ 0 < u ∧
    (if z*l ≤ 7619 ∧ z*u ≤ 3284 then occI 7619 3284 l u r t z
     else occI 7619 3284 l u 0 0 0)*46266 < 15420079016980111404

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
  if b ≤ 229 ∧ 15 ≤ u ∧ u ≤ 98 then Trace.fresh (vRate u) false else 7685000000

theorem peak_pos (b u : ℕ) : 0 < (peakFee b u:ℚ) := by
  unfold peakFee
  split
  · unfold Trace.fresh Trace.cash
    positivity
  norm_num

def firstFee (b u n : ℕ) :=
  Licensed 144500 63000 b u 0 0 0 n (117445^2) freshSum ∨
    ((occupancy 7619 3284 b u 0 0 0 7619:ℚ) < tinySum ∧
      Licensed 144500 63000 b u 0 0 0 n (peakFee b u) freshSum)

end Aster71.Tests
end

-- PrimeScan

set_option autoImplicit false
set_option maxHeartbeats 56000000
set_option maxRecDepth 24000
set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSectionVars false
noncomputable section
namespace Aster71.Tests
open Layers Raw Census Finset Contact
variable {u b l i : ℕ} {D : Window}
def price7110 (u : ℕ) := 2360*u*1000000000000
def bottom7110 (u : ℕ) : ℕ := ([51, 49, 48, 46, 43, 41, 39, 36, 32, 27, 21, 14, 7, 6, 6, 6, 7, 7, 7, 8, 8, 8, 9, 9, 9, 10, 10, 10, 11, 11, 11, 12, 12, 12, 13, 13, 13, 14, 14, 14, 15, 15, 15, 16, 16, 16, 17, 17, 17, 18, 18, 18, 19, 19, 19, 20, 20, 20, 21, 21, 21, 22, 22, 22, 23, 23, 23, 24, 24, 24, 25, 25, 25, 26, 26, 26, 27, 27, 27, 37, 47, 60, 58, 73, 94, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1] : List ℕ)[u-3]?.getD 1
def top7110 (u : ℕ) : ℕ := ([247, 247, 247, 247, 247, 247, 247, 247, 247, 247, 247, 247, 247, 247, 247, 247, 247, 247, 247, 247, 247, 247, 247, 247, 247, 247, 247, 247, 247, 247, 247, 247, 247, 247, 247, 247, 247, 247, 247, 247, 225, 223, 221, 219, 217, 215, 213, 212, 218, 216, 214, 213, 211, 210, 208, 206, 205, 203, 202, 200, 199, 197, 195, 193, 192, 190, 188, 186, 184, 182, 180, 178, 176, 174, 171, 169, 166, 163, 160, 156, 153, 148, 151, 146, 139, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] : List ℕ)[u-3]?.getD 0
def screenPrice (b u : ℕ) := price7110 (if u ≤ 64 then max u (3*b-635) else u)
def initialBound (b u : ℕ) := ∃ n, 0 < n ∧ n ≤ price7110 (max u (3*b-635)) ∧ firstFee b u n

def screenI (u : ℕ) (D : Window) :=
  if openingLight D.lo u 0 0 0 then
    (D.hi ≤ 229 ∨ 229 < D.lo) ∧
      startWindowI D u 0 0 0 (screenPrice D.lo u) (peakFee D.lo u)
  else startWindowI D u 0 0 0 (screenPrice D.lo u) (117445^2)

instance : Decidable (screenI u D) := by unfold screenI;infer_instance

theorem screenI.sound (h : screenI u D) (hu : 3≤u) (hl : D.lo≤b) (hv : b≤D.hi) :
    initialBound b u := by
  refine ⟨screenPrice D.lo u, ?_, ?_, ?_⟩
  · unfold screenPrice price7110
    split <;> positivity
  · unfold screenPrice price7110
    apply Nat.mul_le_mul_right
    apply Nat.mul_le_mul_left
    split <;> omega
  unfold screenI at h
  split at h
  · rename_i hh
    obtain ⟨hc,ht⟩ := h
    have eq : peakFee D.lo u = peakFee b u := by unfold peakFee;split_ifs <;> first | rfl | omega
    rw [eq] at ht
    exact Or.inr ⟨hh.sound hl,ht.sound hu hl hv⟩
  exact Or.inl (by simpa only [Nat.cast_pow,Nat.cast_ofNat] using h.sound hu hl hv)

def screenCover (u : ℕ) : ℕ → List Window → Bool
  | l,[] => decide (top7110 u<l)
  | l,D::L => decide (D.lo≤l ∧ screenI u D) && screenCover u (D.hi+1) L

theorem screenCover.sound {L : List Window} (hc : screenCover u l L=true)
    (hu : 3≤u) (hl : l≤b) (hb : b≤top7110 u) : initialBound b u := by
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
  | i,[] => decide (106 < i)
  | i,L::M => screenCover i (bottom7110 i) L && screenScan (i+1) M

theorem screenScan.sound {M : List (List Window)} (hc : screenScan i M=true)
    (hi : i≤u) (hu : 3≤u) (hu' : u≤106) (hh : bottom7110 u ≤ b)
    (hb : b≤top7110 u) : initialBound b u := by
  induction M generalizing i with
  | nil =>
    rw [screenScan,decide_eq_true_eq] at hc
    omega
  | cons L M ih =>
    rw [screenScan,Bool.and_eq_true] at hc
    rcases eq_or_lt_of_le hi with rfl|he
    · exact screenCover.sound hc.1 hu hh hb
    exact ih hc.2 he

def launch7110 : List (List Window) := [
  [⟨51,65,2560,2560,2007441285,1,1⟩,⟨66,198,7880,7880,3519467306,1,1⟩,⟨199,229,9120,9120,3786250781,1,1⟩,⟨230,247,9840,9840,16832193896,1,1⟩],
  [⟨49,65,2560,2560,2809356883,1,1⟩,⟨66,208,8280,8280,5046732264,1,1⟩,⟨209,229,9120,9120,5297007876,1,1⟩,⟨230,247,9840,9840,20362831475,1,1⟩],
  [⟨48,67,2640,2640,3666975804,1,1⟩,⟨68,201,8000,8000,6379451301,1,1⟩,⟨202,229,9120,9120,6813862271,1,1⟩,⟨230,247,9840,9840,23374646668,1,1⟩],
  [⟨46,58,2280,2280,4169836598,1,1⟩,⟨59,146,5800,5800,6641887204,1,1⟩,⟨147,229,9120,9120,8344453703,1,1⟩,⟨230,247,9840,9840,26052122472,1,1⟩],
  [⟨43,43,1680,1680,4244614363,1,1⟩,⟨44,53,2080,2080,4714754000,1,1⟩,⟨54,118,4680,4680,7059476970,1,1⟩,⟨119,229,9120,9120,9894236807,1,1⟩,⟨230,247,9840,9840,28494283575,1,1⟩],
  [⟨41,42,1640,1640,4848550176,1,1⟩,⟨43,58,2280,2280,5701330791,1,1⟩,⟨59,136,5400,5400,8776024456,1,1⟩,⟨137,229,9120,9120,11467850629,1,1⟩,⟨230,247,9840,9840,30762461441,1,1⟩],
  [⟨39,43,1680,1680,5571541895,1,1⟩,⟨44,74,2920,2920,7320597055,1,1⟩,⟨75,177,7040,7040,11430438235,1,1⟩,⟨178,229,9120,9120,13069513462,1,1⟩,⟨230,247,9840,9840,32898450425,1,1⟩],
  [⟨36,40,1560,1560,6019933474,1,1⟩,⟨41,68,2680,2680,7858805303,1,1⟩,⟨69,155,6160,6160,11982590240,1,1⟩,⟨156,229,9120,9120,14703161831,1,1⟩,⟨230,247,9840,9840,34932794288,1,1⟩],
  [⟨32,34,1320,1320,6152703143,1,1⟩,⟨35,52,2040,2040,7607047711,1,1⟩,⟨53,114,4520,4520,11345611086,1,1⟩,⟨115,229,9120,9120,16372505315,1,1⟩,⟨230,247,9840,9840,36889052969,1,1⟩],
  [⟨27,29,1120,1120,6247484108,1,1⟩,⟨30,45,1760,1760,7770024524,1,1⟩,⟨46,98,3880,3880,11539833179,1,1⟩,⟨99,195,7760,7760,16575404100,1,1⟩,⟨196,229,9120,9120,18081049707,1,1⟩,⟨230,247,9840,9840,38786196160,1,1⟩],
  [⟨21,24,920,920,6354981310,1,1⟩,⟨25,44,1720,1720,8375669065,1,1⟩,⟨45,99,3920,3920,12663984279,1,1⟩,⟨100,189,7520,7520,17852012698,1,1⟩,⟨190,229,9120,9120,19832107443,1,1⟩,⟨230,247,9840,9840,40640034144,1,1⟩],
  [⟨14,15,759,759,7006064005,1,1⟩,⟨16,30,1160,1160,7504473285,1,1⟩,⟨31,76,3000,3000,11977440413,1,1⟩,⟨77,153,6080,6080,17322246594,1,1⟩,⟨154,229,9120,9120,21628802945,1,1⟩,⟨230,247,9840,9840,42464115409,1,1⟩],
  [⟨7,11,990,990,8078691038,1,1⟩,⟨12,43,1680,1680,10564938727,1,1⟩,⟨44,111,4400,4400,17194624815,1,1⟩,⟨112,217,8640,8640,24767840790,1,1⟩,⟨218,229,9120,9120,28332591404,1,1⟩,⟨230,247,9840,9840,44270310940,1,1⟩],
  [⟨6,45,1760,1760,11590321643,1,1⟩,⟨46,117,4640,4640,19008814692,1,1⟩,⟨118,225,8960,8960,27293515487,1,1⟩,⟨226,229,9120,9120,43030770011,1,1⟩,⟨230,247,9840,9840,46069205481,1,1⟩],
  [⟨6,63,2480,2480,14687995206,1,1⟩,⟨64,139,5520,5520,22364652759,1,1⟩,⟨140,229,9120,9120,29665487158,1,1⟩,⟨230,247,9840,9840,47870365219,1,1⟩],
  [⟨6,75,2960,2960,17126510633,1,1⟩,⟨76,150,5960,5960,24933668278,1,1⟩,⟨151,229,9120,9120,31817519927,1,1⟩,⟨230,247,9840,9840,49682523906,1,1⟩],
  [⟨7,85,3360,3360,19439325153,1,1⟩,⟨86,170,6760,6760,28549841359,1,1⟩,⟨171,229,9120,9120,34029020578,1,1⟩,⟨230,247,9840,9840,51513713867,1,1⟩],
  [⟨7,92,3640,3640,21499254516,1,1⟩,⟨93,184,7320,7320,31826218260,1,1⟩,⟨185,229,9120,9120,36302175899,1,1⟩,⟨230,247,9840,9840,53371359148,1,1⟩],
  [⟨7,97,3840,3840,23404764223,1,1⟩,⟨98,193,7680,7680,34794498592,1,1⟩,⟨194,229,9120,9120,38639019906,1,1⟩,⟨230,247,9840,9840,55262342405,1,1⟩],
  [⟨8,103,4080,4080,25543221974,1,1⟩,⟨104,201,8000,8000,37833262140,1,1⟩,⟨202,229,9120,9120,41041439947,1,1⟩,⟨230,247,9840,9840,57193053530,1,1⟩],
  [⟨8,106,4200,4200,27355800270,1,1⟩,⟨107,205,8160,8160,40559196353,1,1⟩,⟨206,229,9120,9120,43511183163,1,1⟩,⟨230,247,9840,9840,59169425668,1,1⟩],
  [⟨8,108,4280,4280,29087857263,1,1⟩,⟨109,208,8280,8280,43280405488,1,1⟩,⟨209,229,9120,9120,46049863205,1,1⟩,⟨230,247,9840,9840,61196962657,1,1⟩],
  [⟨9,111,4400,4400,31044365529,1,1⟩,⟨112,211,8400,8400,46117996387,1,1⟩,⟨212,229,9120,9120,48658967099,1,1⟩,⟨230,247,9840,9840,63280760807,1,1⟩],
  [⟨9,112,4440,4440,32736909025,1,1⟩,⟨113,212,8440,8440,48773316235,1,1⟩,⟨213,229,9120,9120,51339862150,1,1⟩,⟨230,247,9840,9840,65425527118,1,1⟩],
  [⟨9,118,4680,4680,35386013383,1,1⟩,⟨119,213,8480,8480,51514666111,1,1⟩,⟨214,229,9120,9120,54093802814,1,1⟩,⟨230,247,9840,9840,67635595434,1,1⟩],
  [⟨10,132,5240,5240,39684477995,1,1⟩,⟨133,216,8600,8600,54689405061,1,1⟩,⟨217,229,9120,9120,56921937467,1,1⟩,⟨230,247,9840,9840,69914941594,1,1⟩],
  [⟨10,142,5640,5640,43484634738,1,1⟩,⟨143,218,8680,8680,57815066620,1,1⟩,⟨219,229,9120,9120,59825315006,1,1⟩,⟨230,247,9840,9840,72267198264,1,1⟩],
  [⟨10,158,6280,6280,52393953647,1,1⟩,⟨159,229,9120,9120,67243267027,1,1⟩,⟨230,247,9840,9840,74695669906,1,1⟩],
  [⟨11,168,6680,6680,57003742191,1,1⟩,⟨169,229,9120,9120,70467165610,1,1⟩,⟨230,247,9840,9840,77203348109,1,1⟩],
  [⟨11,175,6960,6960,61187690497,1,1⟩,⟨176,229,9120,9120,73770998275,1,1⟩,⟨230,247,9840,9840,79792927383,1,1⟩],
  [⟨11,181,7200,7200,65352587192,1,1⟩,⟨182,229,9120,9120,77155559457,1,1⟩,⟨230,247,9840,9840,82466821387,1,1⟩],
  [⟨12,187,7440,7440,69733137172,1,1⟩,⟨188,229,9120,9120,80621569894,1,1⟩,⟨230,247,9840,9840,85227179506,1,1⟩],
  [⟨12,192,7640,7640,74063241728,1,1⟩,⟨193,229,9120,9120,84169681560,1,1⟩,⟨230,247,9840,9840,88075903642,1,1⟩],
  [⟨12,197,7840,7840,78599723375,1,1⟩,⟨198,229,9120,9120,87800482320,1,1⟩,⟨230,247,9840,9840,91014665049,1,1⟩],
  [⟨13,201,8000,8000,83046344380,1,1⟩,⟨202,229,9120,9120,91514500336,1,1⟩,⟨230,247,9840,9840,94044921050,1,1⟩],
  [⟨13,205,8160,8160,87684561977,1,1⟩,⟨206,229,9120,9120,95312208195,1,1⟩,⟨230,247,9840,9840,97167931474,1,1⟩],
  [⟨13,208,8280,8280,92185773890,1,1⟩,⟨209,229,9120,9120,99194026789,1,1⟩,⟨230,247,9840,9840,100384774660,1,1⟩],
  [⟨14,211,8400,8400,96858453319,1,1⟩,⟨212,228,9080,9080,102810956398,1,1⟩,⟨229,229,9120,9120,110230837820,1,1⟩,⟨230,247,9840,9840,103696362901,1,1⟩],
  [⟨14,214,8520,8520,101707148804,1,1⟩,⟨215,226,9000,9000,106112069454,1,1⟩,⟨227,229,9120,9120,110179072909,1,1⟩,⟨230,247,9840,9840,107103457224,1,1⟩],
  [⟨14,216,8600,8600,106351577262,1,1⟩,⟨217,225,8960,8960,109811821955,1,1⟩,⟨226,229,9120,9120,111940280127,1,1⟩,⟨230,242,9640,9640,108844751236,1,1⟩,⟨243,247,9840,9840,127077743059,1,1⟩],
  [⟨15,216,8600,8600,110340366062,1,1⟩,⟨217,223,8880,8880,113157500756,1,1⟩,⟨224,224,8920,8920,113559638124,1,1⟩,⟨225,225,8960,8960,113961700346,1,1⟩],
  [⟨15,215,8560,8560,113987628715,1,1⟩,⟨216,222,8840,8840,116933780422,1,1⟩,⟨223,223,8880,8880,117354358902,1,1⟩],
  [⟨15,214,8520,8520,117676970459,1,1⟩,⟨215,220,8760,8760,120315772304,1,1⟩,⟨221,221,8800,8800,120755316997,1,1⟩],
  [⟨16,213,8480,8480,121407163590,1,1⟩,⟨214,218,8680,8680,123703031979,1,1⟩,⟨219,219,8720,8720,124161992915,1,1⟩],
  [⟨16,212,8440,8440,125176950904,1,1⟩,⟨213,216,8600,8600,127092947349,1,1⟩,⟨217,217,8640,8640,127571774633,1,1⟩],
  [⟨16,211,8400,8400,128985047748,1,1⟩,⟨212,215,8560,8560,130982021932,1,1⟩],
  [⟨17,210,8360,8360,132510606697,1,1⟩,⟨211,213,8480,8480,133640436583,1,1⟩],
  [⟨17,209,8320,8320,135447124150,1,1⟩,⟨210,212,8440,8440,136613482992,1,1⟩],
  [⟨17,214,8520,8520,146451707597,1,1⟩,⟨215,217,8640,8640,147687375305,1,1⟩,⟨218,218,8680,8680,148098424287,1,1⟩],
  [⟨18,213,8480,8480,149581509793,1,1⟩,⟨214,216,8600,8600,150855929495,1,1⟩],
  [⟨18,212,8440,8440,152718920320,1,1⟩,⟨213,214,8520,8520,153595258906,1,1⟩],
  [⟨18,211,8400,8400,155863521112,1,1⟩,⟨212,213,8480,8480,156766621760,1,1⟩],
  [⟨19,210,8360,8360,159014876001,1,1⟩,⟨211,211,8400,8400,159480259757,1,1⟩],
  [⟨19,208,8280,8280,161692851929,1,1⟩,⟨209,210,8360,8360,162651764118,1,1⟩],
  [⟨19,207,8240,8240,164842249858,1,1⟩,⟨208,208,8280,8280,165336016053,1,1⟩],
  [⟨20,206,8200,8200,167996754389,1,1⟩],
  [⟨20,204,8120,8120,170632754529,1,1⟩,⟨205,205,8160,8160,171155861143,1,1⟩],
  [⟨20,203,8080,8080,173781144617,1,1⟩],
  [⟨21,201,8000,8000,176379433393,1,1⟩,⟨202,202,8040,8040,176932843825,1,1⟩],
  [⟨21,200,7960,7960,179518613093,1,1⟩],
  [⟨21,198,7880,7880,182075064882,1,1⟩,⟨199,199,7920,7920,182659747175,1,1⟩],
  [⟨22,197,7840,7840,185201814498,1,1⟩],
  [⟨22,195,7760,7760,187712179801,1,1⟩],
  [⟨22,193,7680,7680,190189504583,1,1⟩],
  [⟨23,192,7640,7640,193283077277,1,1⟩],
  [⟨23,190,7560,7560,195707480626,1,1⟩],
  [⟨23,188,7480,7480,198094994515,1,1⟩],
  [⟨24,186,7400,7400,200444227040,1,1⟩],
  [⟨24,184,7320,7320,202753774074,1,1⟩],
  [⟨24,182,7240,7240,205022219690,1,1⟩],
  [⟨25,180,7160,7160,207248136567,1,1⟩],
  [⟨25,178,7080,7080,209430086382,1,1⟩],
  [⟨25,169,6720,6720,205986562858,1,1⟩,⟨170,176,7000,7000,211566620168,1,1⟩],
  [⟨26,149,6663,6663,203950807492,1,1⟩,⟨150,174,6920,6920,213656278668,1,1⟩],
  [⟨26,125,6628,6628,201263559755,1,1⟩,⟨126,171,6800,6800,215414022772,1,1⟩],
  [⟨26,100,6585,6585,197778019403,1,1⟩,⟨101,169,6720,6720,220143771759,1,1⟩],
  [⟨27,79,6521,6521,195144054852,1,1⟩,⟨80,166,6600,6600,224680721703,1,1⟩],
  [⟨27,53,6462,6462,190245093797,1,1⟩,⟨54,162,6440,6440,228995116404,1,1⟩,⟨163,163,6480,6480,229225641248,1,1⟩],
  [⟨27,28,6393,6393,179255338312,1,1⟩,⟨29,36,6370,6370,184260948904,1,1⟩,⟨37,67,6217,6217,199541862380,1,1⟩,⟨68,160,6360,6360,233776159257,1,1⟩],
  [⟨37,39,6296,6296,190178817611,1,1⟩,⟨40,50,6296,6296,197287520121,1,1⟩,⟨51,93,6015,6015,214105710455,1,1⟩,⟨94,156,6200,6200,238079716722,1,1⟩],
  [⟨47,47,6005,6005,197948731476,1,1⟩,⟨48,50,5988,5988,199946949442,1,1⟩,⟨51,61,5958,5958,205798492794,1,1⟩,⟨62,102,5803,5803,222744644320,1,1⟩,⟨103,153,6080,6080,242623865395,1,1⟩],
  [⟨60,61,5781,5781,210133270370,1,1⟩,⟨62,68,5753,5753,213131314725,1,1⟩,⟨69,92,5653,5653,223532481692,1,1⟩,⟨93,148,5880,5880,246625016531,1,1⟩],
  [⟨58,59,5913,5913,218472027758,1,1⟩,⟨60,66,5885,5885,221556080415,1,1⟩,⟨67,91,5787,5787,232691357835,1,1⟩,⟨92,151,6000,6000,258329525015,1,1⟩],
  [⟨73,74,5650,5650,229906799527,1,1⟩,⟨75,81,5625,5625,233175436292,1,1⟩,⟨82,104,5511,5511,244106957982,1,1⟩,⟨105,146,5800,5800,262422135720,1,1⟩],
  [⟨94,94,5577,5577,244181414657,1,1⟩,⟨95,96,5577,5577,245135544114,1,1⟩,⟨97,100,5577,5577,247043292699,1,1⟩,⟨101,109,5577,5577,251333309953,1,1⟩,⟨110,125,5577,5577,258952184845,1,1⟩,⟨126,139,5577,5577,265611061022,1,1⟩],
  [],
  [],
  [],
  [],
  [],
  [],
  [],
  [],
  [],
  [],
  [],
  [],
  [],
  [],
  [],
  [],
  [],
  [],
  []]
theorem screened : screenScan 3 launch7110 = true := by decide +kernel
end Aster71.Tests
end
end UnitHingeShift

section UnitMidPrice
set_option autoImplicit false
set_option maxHeartbeats 3000000
set_option maxRecDepth 18000
set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace Aster71.Tests
open Layers Raw Census Finset Contact
variable {a b u v i j m n l r t z s w d c A f κ h k p q ε L₀ : ℕ} {W V : Trial} {D : Window} {x : ℚ}
def Midhv (b u s : ℕ) :=
  let v := MidvRate u
  (120*b*v+18*u*s-220*u*v)*v^2

def Midmv (b u s a w : ℕ) :=
  let v := MidvRate u
  v*(20*v*(6*u*a+6*w*b)+12*u*w*s-220*u*w*v)



theorem Midhv_eq (hs : 33*MidvRate u ≤ s) (b : ℕ) : (Midhv b u s:ℚ) = MidcostH b u s := by
  have he : 220*u*MidvRate u ≤ 120*b*MidvRate u+18*u*s := by
    have hx := Nat.mul_le_mul_left u hs
    nlinarith only [hx,Nat.zero_le (u*MidvRate u),Nat.zero_le (b*MidvRate u)]
  unfold Midhv MidcostH
  dsimp only
  rw [Nat.cast_mul,Nat.cast_sub he]
  push_cast
  ring

theorem Midmv_eq (hs : 33*MidvRate u ≤ s) (b a w : ℕ) :
    (Midmv b u s a w:ℚ) = MidcostM b u s a w := by
  have he : 220*u*w*MidvRate u ≤ 20*MidvRate u*(6*u*a+6*w*b)+12*u*w*s := by
    have hx := Nat.mul_le_mul_left (u*w) hs
    have hz := Nat.zero_le (20*MidvRate u*(6*u*a+6*w*b))
    nlinarith only [hx,hz,Nat.zero_le (u*w*MidvRate u)]
  unfold Midmv MidcostM
  dsimp only
  rw [Nat.cast_mul,Nat.cast_sub he]
  push_cast
  ring
def midGateI (b u r t z n m L₀ s f κ ε p q j : ℕ) :=
  let k := Midmv b u s b u
  let c := Midmv b u s r t
  let y := Midmv b u s 144503 63003
  0 < b ∧ 0 < u ∧ z*b ≤ 144500 ∧ z*u ≤ 63000 ∧
    33*MidvRate u ≤ s ∧ 40*b ≤ s+40 ∧ k ≤ κ ∧
    0 < q ∧ 144503*20*q ≤ p*s ∧ 63003*q ≤ p*MidvRate u ∧
    117445*y*p*min (6*(720*n)+3*κ*f) (12*(720*n)+κ*f) ≤ ε^2*f*(q*6*f) ∧
    startValidI (occI 144500 63000 b u r t z) (Midhv b u s) k c (y+ε+z*c) (720*n) f κ (depthBound 144500 r z L₀) m j

instance : Decidable (midGateI b u r t z n m L₀ s f κ ε p q j) := by
  unfold midGateI;dsimp only;infer_instance

theorem midGateI.sound (hg : midGateI b u r t z n m L₀ s f κ ε p q j) :
    MidGate 144500 63000 b u r t z n m L₀ s f κ ε ((p:ℚ)/q) freshSum := by
  obtain ⟨hb,hu,ha,hw,hs,hb',hk,hq,hh,ht,he,hg'⟩ := hg
  refine ⟨by exact_mod_cast hs,by exact_mod_cast hb',?_,?_,
    horizontalI hq hh,verticalI hq ht,?_,?_,le_rfl⟩
  · rw [←Midhv_eq hs]
    exact_mod_cast hg'.1
  · rw [←Midmv_eq hs]
    exact_mod_cast hk
  · rw [←Midmv_eq hs]
    exact improvedMargin hg'.2.2.2.1 hq he
  rw [←Midhv_eq hs,←Midmv_eq hs,←Midmv_eq hs,←Midmv_eq hs,density_eq,
    ←occI_eq hb hu ha hw]
  have hh' : Valid (Midhv b u s) (Midmv b u s b u) (Midmv b u s r t)
      (↑(Midmv b u s 144503 63003+ε+z*Midmv b u s r t:ℕ)) ((↑(720*n:ℕ):ℚ)/f)
      (depthBound 144500 r z L₀) m (occI 144500 63000 b u r t z) κ freshSum := startValidI.sound hg'
  simp only [Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat] at hh' ⊢
  intro J
  exact hh'
def midWindowI (D : Window) (u r t z n f : ℕ) :=
  let κ := max (Midmv D.lo u D.left D.lo u) (Midmv D.hi u D.right D.hi u)
  let s := min D.left D.right
  let v := MidvRate u
  let p := max (144503*20*v) (63003*s)
  let q := s*v
  D.hi ≤ 247 ∧ 0 < D.eps ∧
    midGateI D.lo u r t z n D.hi D.lo D.left f κ D.eps p q D.first ∧
    midGateI D.hi u r t z n D.hi D.lo D.right f κ D.eps p q D.last

instance : Decidable (midWindowI D u r t z n f) := by
  unfold midWindowI;dsimp only;infer_instance

theorem midWindowI.sound (h : midWindowI D u r t z n f) (hu : 3 ≤ u) (hl : D.lo ≤ b) (Midhv : b ≤ D.hi) :
    MidLicensed 144500 63000 b u r t z n f freshSum := by
  obtain ⟨ha,hb,h₁,h₂⟩ := h
  exact MidLicensed.between h₁.1 h₁.sound h₂.sound (by positivity) (by positivity) hu ha hl Midhv


def midSize (b u : ℕ) := max u (3*b-635)

def midFee (b u : ℕ) :=
  ∃ n : ℕ, 0 < n ∧ n ≤ price7110 (midSize b u) ∧
    (occupancy 7619 3284 b u 0 0 0 7619:ℚ) < tinySum ∧
    MidLicensed 144500 63000 b u 0 0 0 n 4550000000 freshSum

def midI (u : ℕ) (D : Window) :=
  openingLight D.lo u 0 0 0 ∧ midWindowI D u 0 0 0 (price7110 (midSize D.lo u)) 4550000000

instance : Decidable (midI u D) := by unfold midI;infer_instance

theorem midI.sound (h : midI u D) (hu : 3≤u) (hl : D.lo ≤ b) (hh : b ≤ D.hi) :
    midFee b u := by
  refine ⟨_,?_,?_,h.1.sound hl,h.2.sound hu hl hh⟩
  · have : 0 < midSize D.lo u := by unfold midSize;omega
    unfold price7110
    positivity
  unfold price7110
  exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (by unfold midSize;omega))

def midCover (u v : ℕ) : ℕ → List Window → Bool
  | l,[] => decide (v<l)
  | l,D::L => decide (D.lo≤l ∧ midI u D) && midCover u v (D.hi+1) L

theorem midCover.sound {L : List Window} (hc : midCover u v l L=true)
    (hu : 3≤u) (hl : l≤b) (hb : b≤v) : midFee b u := by
  induction L generalizing l with
  | nil =>
    rw [midCover,decide_eq_true_eq] at hc
    omega
  | cons D L ih =>
    rw [midCover,Bool.and_eq_true,decide_eq_true_eq] at hc
    rcases le_or_gt b D.hi with he|he
    · exact hc.1.2.sound hu (hc.1.1.trans hl) he
    exact ih hc.2 he


def midScan : ℕ → List (List Window) → Bool
  | i,[] => decide (64 < i)
  | i,L::M => midCover i 247 198 L && midScan (i+1) M

theorem midScan.sound {M : List (List Window)} (hc : midScan i M=true)
    (hi : i≤u) (hu : 43≤u) (hu' : u≤64) (hl : 198 ≤ b) (hb : b≤247) : midFee b u := by
  induction M generalizing i with
  | nil =>
    rw [midScan,decide_eq_true_eq] at hc
    omega
  | cons L M ih =>
    rw [midScan,Bool.and_eq_true] at hc
    rcases eq_or_lt_of_le hi with rfl|he
    · exact midCover.sound hc.1 (by omega) hl hb
    exact ih hc.2 he

def midRows : List (List Window) := [
[⟨198,229,7880,9120,177680516624,1,1⟩,⟨230,247,9160,9840,199108214740,1,1⟩],
[⟨198,232,7880,9240,183429103047,1,1⟩,⟨233,247,9280,9840,209576232747,1,1⟩],
[⟨198,234,7880,9320,188621450905,1,1⟩,⟨235,247,9360,9840,217493577023,1,1⟩],
[⟨198,236,7880,9400,193886181087,1,1⟩,⟨237,247,9440,9840,225325659477,1,1⟩],
[⟨198,238,7880,9480,198580645904,1,1⟩,⟨239,247,9520,9840,233081914571,1,1⟩],
[⟨198,241,7880,9600,203751036082,1,1⟩,⟨242,247,9640,9840,242950728332,1,1⟩],
[⟨198,243,7880,9680,208463768602,1,1⟩,⟨244,247,9720,9840,250540735552,1,1⟩],
[⟨198,245,7880,9760,213217458629,1,1⟩,⟨246,247,9800,9840,258078993733,1,1⟩],
[⟨198,247,7880,9840,218012376775,1,1⟩],
[⟨198,247,7880,9840,221762574806,1,1⟩],
[⟨198,247,7880,9840,225516684557,1,1⟩],
[⟨198,247,7880,9840,229274798290,1,1⟩],
[⟨198,247,7880,9840,233037002112,1,1⟩],
[⟨198,247,7880,9840,236803376450,1,1⟩],
[⟨198,247,7880,9840,240573996479,1,1⟩],
[⟨198,247,7880,9840,245840579521,1,1⟩],
[⟨198,247,7880,9840,251153213208,1,1⟩],
[⟨198,247,7880,9840,256512225793,1,1⟩],
[⟨198,247,7880,9840,261917932511,1,1⟩],
[⟨198,247,7880,9840,267370635807,1,1⟩],
[⟨198,247,7880,9840,272870625565,1,1⟩],
[⟨198,247,7880,9840,278418179334,1,1⟩]]

theorem midReady : midScan 43 midRows = true := by decide +kernel
end Aster71.Tests
end
end UnitMidPrice

section UnitMidLaunch
set_option autoImplicit false
set_option maxHeartbeats 2100000
set_option maxRecDepth 24000
set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSectionVars false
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


open Tests Contact
namespace Full
variable (h : Full f y H b u T)
include h

theorem price_mid (mini : Supply f.labels y 7619 3284 7619 (brief k f.labels y 7619) tinySum) (new : Supply f.labels y 144500 63000 144500 (fun _ _ => True) freshSum) (g : Concrete k f y) (hp : Prior D f.labels y 144500 63000 0 0 0)
    (hd : ∀ x ∈ T,eval (y x) D ≠ 0)
    (ha : Accessible (Ideal.span {H})) (hR : PolyBox k m H)
    (hm : m ≤ 1100000000) (hu : 43 ≤ u) (hu' : u ≤ 64) (hb' : 198 ≤ b) (hb'' : b ≤ 247) :
    T.card ≤ price7110 (max u (3*b-635)) := by
  obtain ⟨n,h₀,hnn,hs₀,he⟩ := midScan.sound midReady hu hu hu' hb' hb''
  refine le_trans (le_of_lt ?_) hnn
  have hx := mini.auxiliary (hp.narrow (by decide) (by decide) le_rfl le_rfl le_rfl)
    h.toTypeCap h.derivative (h.coprime hd) (by decide) hs₀
  by_contra! hn
  obtain ⟨S,hS,hs⟩ := exists_subset_card_eq hn
  refine MidLicensed.deny he new hp h.toTypeCap h.active h.derivative ha
    (by positivity) (hS.trans h.inside) hs (card_pos.mp (hs.symm ▸ h₀))
    (fun x hx => hd x (hS hx)) (fun x hx => h.vanishes x (hS hx)) ?_
  intro B l s hb e ho hw
  have hj := g.jets_at (hS.trans h.inside)
  obtain ⟨F,hF,hdeg,hfw,hsf,hv⟩ := hx.subset (hS.trans h.inside)

  have hm₀ : Band B H b u (MidsRate b u) (MidvRate u) l :=
    ⟨h.toTypeCap.model hb.toRoom,h.active,hb'',hb.speed,hb.scale.trans (by decide),hb.multiple,
      by unfold MidsRate;omega,by unfold MidvRate;omega⟩
  refine hm₀.scene g.rates (by decide) hj ho hw (by positivity) ?_
  obtain ⟨κ₀,hι⟩ := g.properties.inclusion
  have hn' := g.properties.length
  have hx' := g.rates.bounds.2.2.1
  exact MidBound.proved.reduced hj hb.speed hι g.properties.deriv g.properties.char g.rates
    (by omega) g.properties.upper g.rates.ceiling hb.scale hb.multiple
    (hb.speed.vertical.trans hb.toRoom.flat.le)
    (by unfold MidsRate MidvRate;omega) (by unfold MidvRate;omega) (by unfold MidsRate MidvRate;omega)
    hm₀.law hm₀.deg hm₀.indexSpeed (by unfold MidsRate MidvRate;omega) h.active hb'' hu' h.prime hR hm
    ⟨F,hF,hdeg,hfw,hsf,hv⟩
end Full
end Aster71.Layers
end
end UnitMidLaunch

section UnitFourthPrice
set_option autoImplicit false
set_option maxHeartbeats 3000000
set_option maxRecDepth 18000
set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace Aster71.Tests
open Layers Raw Census Finset Contact
variable {a b u v i j m n l r t z s w d c A f κ h k p q ε L₀ : ℕ} {W V : Trial} {D : Window} {x : ℚ}
def fastSlopes : ℕ → List SlopeBand
  | 2 => [⟨176,0,135124035509,135124035509⟩,⟨294,28,131960719004,882578194733⟩,⟨439,17,128073592791,583805631626⟩,⟨649,11,122443961723,417329398617⟩,⟨969,7,113865476286,301519845219⟩,⟨1482,4,100113091820,207344159782⟩,⟨1870,2,79458221359,133073755340⟩]
  | _ => []
def Fasthv (b u s : ℕ) :=
  let v := FastvRate u
  (120*b*v+18*u*s-220*u*v)*v^2

def Fastmv (b u s a w : ℕ) :=
  let v := FastvRate u
  v*(20*v*(6*u*a+6*w*b)+12*u*w*s-220*u*w*v)



theorem Fasthv_eq (hs : 33*FastvRate u ≤ s) (b : ℕ) : (Fasthv b u s:ℚ) = FastcostH b u s := by
  have he : 220*u*FastvRate u ≤ 120*b*FastvRate u+18*u*s := by
    have hx := Nat.mul_le_mul_left u hs
    nlinarith only [hx,Nat.zero_le (u*FastvRate u),Nat.zero_le (b*FastvRate u)]
  unfold Fasthv FastcostH
  dsimp only
  rw [Nat.cast_mul,Nat.cast_sub he]
  push_cast
  ring

theorem Fastmv_eq (hs : 33*FastvRate u ≤ s) (b a w : ℕ) :
    (Fastmv b u s a w:ℚ) = FastcostM b u s a w := by
  have he : 220*u*w*FastvRate u ≤ 20*FastvRate u*(6*u*a+6*w*b)+12*u*w*s := by
    have hx := Nat.mul_le_mul_left (u*w) hs
    have hz := Nat.zero_le (20*FastvRate u*(6*u*a+6*w*b))
    nlinarith only [hx,hz,Nat.zero_le (u*w*FastvRate u)]
  unfold Fastmv FastcostM
  dsimp only
  rw [Nat.cast_mul,Nat.cast_sub he]
  push_cast
  ring
def fastValidI (A h k c z d f κ n l j : ℕ) :=
  0 < h ∧ 0 < k ∧ 0 < d ∧ 0 < f ∧
    (if j = 1 then startCenteredI A h k c z d f κ n
     else scanSlope startBudget A h k z d f κ n 0 (fastSlopes j) = true)
instance : Decidable (fastValidI A h k c z d f κ n l j) := by unfold fastValidI;infer_instance
theorem fastValidI.sound (Fasthv : fastValidI A h k c z d f κ n l j) :
    Valid h k c z ((d:ℚ)/f) n l A κ freshSum :=
  by
    obtain ⟨h₁,h₂,h₃,h₄,h₅⟩ := Fasthv
    split at h₅
    · exact startCenteredI.sound h₅ h₁ h₂ h₃ h₄ l
    exact scanSlope.valid h₅ h₁ h₃ h₄ startBudget_lt c l
def fastGateI (b u r t z n m L₀ s f κ ε p q j : ℕ) :=
  let k := Fastmv b u s b u
  let c := Fastmv b u s r t
  let y := Fastmv b u s 144503 63003
  0 < b ∧ 0 < u ∧ z*b ≤ 144500 ∧ z*u ≤ 63000 ∧
    33*FastvRate u ≤ s ∧ 7760 ≤ s ∧ k ≤ κ ∧
    0 < q ∧ 144503*20*q ≤ p*s ∧ 63003*q ≤ p*FastvRate u ∧
    117445*y*p*min (6*(720*n)+3*κ*f) (12*(720*n)+κ*f) ≤ ε^2*f*(q*6*f) ∧
    fastValidI (occI 144500 63000 b u r t z) (Fasthv b u s) k c (y+ε+z*c) (720*n) f κ (depthBound 144500 r z L₀) m j

instance : Decidable (fastGateI b u r t z n m L₀ s f κ ε p q j) := by
  unfold fastGateI;dsimp only;infer_instance

theorem fastGateI.sound (hg : fastGateI b u r t z n m L₀ s f κ ε p q j) :
    FastGate 144500 63000 b u r t z n m L₀ s f κ ε ((p:ℚ)/q) freshSum := by
  obtain ⟨hb,hu,ha,hw,hs,hb',hk,hq,hh,ht,he,hg'⟩ := hg
  refine ⟨by exact_mod_cast hs,by exact_mod_cast hb',?_,?_,
    horizontalI hq hh,verticalI hq ht,?_,?_,le_rfl⟩
  · rw [←Fasthv_eq hs]
    exact_mod_cast hg'.1
  · rw [←Fastmv_eq hs]
    exact_mod_cast hk
  · rw [←Fastmv_eq hs]
    exact improvedMargin hg'.2.2.2.1 hq he
  rw [←Fasthv_eq hs,←Fastmv_eq hs,←Fastmv_eq hs,←Fastmv_eq hs,density_eq,
    ←occI_eq hb hu ha hw]
  have hh' : Valid (Fasthv b u s) (Fastmv b u s b u) (Fastmv b u s r t)
      (↑(Fastmv b u s 144503 63003+ε+z*Fastmv b u s r t:ℕ)) ((↑(720*n:ℕ):ℚ)/f)
      (depthBound 144500 r z L₀) m (occI 144500 63000 b u r t z) κ freshSum := fastValidI.sound hg'
  simp only [Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat] at hh' ⊢
  intro J
  exact hh'
def fastWindowI (D : Window) (u r t z n f : ℕ) :=
  let κ := max (Fastmv D.lo u D.left D.lo u) (Fastmv D.hi u D.right D.hi u)
  let s := min D.left D.right
  let v := FastvRate u
  let p := max (144503*20*v) (63003*s)
  let q := s*v
  D.hi ≤ 247 ∧ 0 < D.eps ∧
    fastGateI D.lo u r t z n D.hi D.lo D.left f κ D.eps p q D.first ∧
    fastGateI D.hi u r t z n D.hi D.lo D.right f κ D.eps p q D.last

instance : Decidable (fastWindowI D u r t z n f) := by
  unfold fastWindowI;dsimp only;infer_instance

theorem fastWindowI.sound (h : fastWindowI D u r t z n f) (hu : 3 ≤ u) (hl : D.lo ≤ b) (Fasthv : b ≤ D.hi) :
    FastLicensed 144500 63000 b u r t z n f freshSum := by
  obtain ⟨ha,hb,h₁,h₂⟩ := h
  exact FastLicensed.between h₁.1 h₁.sound h₂.sound (by positivity) (by positivity) hu ha hl Fasthv


def enlarged (b u : ℕ) := max u (3*b-635)

def fastFee (b u : ℕ) :=
  ∃ n : ℕ, 0 < n ∧ n ≤ price7110 (enlarged b u) ∧
    (occupancy 7619 3284 b u 0 0 0 7619:ℚ) < tinySum ∧
    FastLicensed 144500 63000 b u 0 0 0 n 4120000000 freshSum

def fastI (u : ℕ) (D : Window) :=
  openingLight D.lo u 0 0 0 ∧ fastWindowI D u 0 0 0 (price7110 (enlarged D.lo u)) 4120000000

instance : Decidable (fastI u D) := by unfold fastI;infer_instance

theorem fastI.sound (h : fastI u D) (hu : 3≤u) (hl : D.lo ≤ b) (hh : b ≤ D.hi) :
    fastFee b u := by
  refine ⟨_,?_,?_,h.1.sound hl,h.2.sound hu hl hh⟩
  · have : 0 < enlarged D.lo u := by unfold enlarged;omega
    unfold price7110
    positivity
  unfold price7110
  exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (by unfold enlarged;omega))

def fastCover (u v : ℕ) : ℕ → List Window → Bool
  | l,[] => decide (v<l)
  | l,D::L => decide (D.lo≤l ∧ fastI u D) && fastCover u v (D.hi+1) L

theorem fastCover.sound {L : List Window} (hc : fastCover u v l L=true)
    (hu : 3≤u) (hl : l≤b) (hb : b≤v) : fastFee b u := by
  induction L generalizing l with
  | nil =>
    rw [fastCover,decide_eq_true_eq] at hc
    omega
  | cons D L ih =>
    rw [fastCover,Bool.and_eq_true,decide_eq_true_eq] at hc
    rcases le_or_gt b D.hi with he|he
    · exact hc.1.2.sound hu (hc.1.1.trans hl) he
    exact ih hc.2 he

def fastScan : ℕ → List (List Window) → Bool
  | i,[] => decide (106 < i)
  | i,L::M => fastCover i 247 ((i+2)/3) L && fastScan (i+1) M

theorem fastScan.sound {M : List (List Window)} (hc : fastScan i M=true)
    (hi : i≤u) (hu' : u≤106) (hh : u≤3*b) (hb : b≤247) (hl : 3≤u) : fastFee b u := by
  induction M generalizing i with
  | nil =>
    rw [fastScan,decide_eq_true_eq] at hc
    omega
  | cons L M ih =>
    rw [fastScan,Bool.and_eq_true] at hc
    rcases eq_or_lt_of_le hi with rfl|hi'
    · exact fastCover.sound hc.1 hl (by omega) hb
    exact ih hc.2 hi'

def fastRows : List (List Window) := [
  [⟨22,199,7760,7760,298323308264,1,1⟩,⟨200,228,7760,7760,310510019208,1,1⟩,⟨229,236,7760,7760,313863379102,1,2⟩,⟨237,247,7760,7760,336549619896,1,1⟩],
  [⟨22,210,7760,7760,306921661805,1,1⟩,⟨211,234,7760,7760,317059921650,1,1⟩,⟨235,247,7760,7760,329204993555,1,1⟩],
  [⟨23,226,7760,7760,317699047155,1,1⟩,⟨227,239,7760,7760,323218009350,1,1⟩,⟨240,247,7760,7760,355524478796,1,1⟩],
  [⟨23,237,7760,7760,326415968688,1,1⟩,⟨238,247,7760,7760,348582328656,1,1⟩],
  [⟨23,247,7760,7760,334758271149,1,1⟩],
  [⟨24,247,7760,7760,338835261428,1,1⟩],
  [⟨24,247,7760,7760,342914269546,1,1⟩],
  [⟨24,247,7760,7760,346995380614,1,1⟩],
  [⟨25,247,7760,7760,351078675751,1,1⟩],
  [⟨25,247,7760,7760,355164232305,1,1⟩],
  [⟨25,247,7760,7760,359252124062,1,1⟩],
  [⟨26,247,7760,7760,363342421448,1,1⟩],
  [⟨26,247,7760,7760,367435191701,1,1⟩],
  [⟨26,247,7760,7760,371530499053,1,1⟩],
  [⟨27,247,7760,7760,375628404879,1,1⟩],
  [⟨27,247,7760,7760,379728967858,1,1⟩],
  [⟨27,247,7760,7760,383832244101,1,1⟩],
  [⟨28,247,7760,7760,387938287294,1,1⟩],
  [⟨28,247,7760,7760,392047148814,1,1⟩],
  [⟨28,247,7760,7760,396158877845,1,1⟩],
  [⟨29,247,7760,7760,400273521494,1,1⟩],
  [⟨29,247,7760,7760,404391124883,1,1⟩],
  [⟨29,247,7760,7760,408511731256,1,1⟩],
  [⟨30,247,7760,7760,412635382061,1,1⟩],
  [⟨30,247,7760,7760,416762117041,1,1⟩],
  [⟨30,247,7760,7760,420891974313,1,1⟩],
  [⟨31,247,7760,7760,425024990445,1,1⟩],
  [⟨31,247,7760,7760,429161200526,1,1⟩],
  [⟨31,247,7760,7760,433300638234,1,1⟩],
  [⟨32,247,7760,7760,437443335905,1,1⟩],
  [⟨32,247,7760,7760,441589324587,1,1⟩],
  [⟨32,247,7760,7760,445738634099,1,1⟩],
  [⟨33,247,7760,7760,449891293091,1,1⟩],
  [⟨33,247,7760,7760,454047329089,1,1⟩],
  [⟨33,247,7760,7760,458206768544,1,1⟩],
  [⟨34,247,7760,7760,462369636885,1,1⟩],
  [⟨34,247,7760,7760,466535958554,1,1⟩],
  [⟨34,247,7760,7760,470705757054,1,1⟩],
  [⟨35,247,7760,7760,474879054986,1,1⟩],
  [⟨35,247,7760,7760,479055874088,1,1⟩],
  [⟨35,247,7760,7760,483236235268,1,1⟩],
  [⟨36,247,7760,7760,487420158641,1,1⟩]
]

set_option maxHeartbeats 48000000 in
theorem fastReady : fastScan 65 fastRows = true := by decide +kernel

end Aster71.Tests
end
end UnitFourthPrice

section UnitHingePulse
-- PrimeFactor
set_option autoImplicit false
set_option maxHeartbeats 2100000
set_option maxRecDepth 24000
set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSectionVars false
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


open Tests Contact
namespace Full
variable (h : Full f y H b u T)
include h

theorem price_plain (new : Supply f.labels y 144500 63000 144500 (fun _ _ => True) freshSum) (g : Setup f y) (hp : Prior D f.labels y 144500 63000 0 0 0)
    (hd : ∀ x ∈ T,eval (y x) D ≠ 0)
    (ha : Accessible (Ideal.span {H})) (h₀ : 0 < n)
    (he : Licensed 144500 63000 b u 0 0 0 n (117445^2) freshSum) : T.card < n := by
  by_contra! hn
  obtain ⟨S,hS,hs⟩ := exists_subset_card_eq hn
  refine Licensed.deny he new hp h.toTypeCap h.active h.derivative ha
    (by positivity) (hS.trans h.inside) hs (card_pos.mp (hs.symm ▸ h₀))
    (fun x hx => hd x (hS hx)) (fun x hx => h.vanishes x (hS hx)) ?_
  intro B l hb e ho hw
  have hj := g.jets.sub (hS.trans h.inside) (le_refl (3 : Coord))
  exact hb.scene g.rates (by decide) hj ho hw (by positivity)
    (hb.ordinary g.rates (by decide) hj)

theorem price_start (mini : Supply f.labels y 7619 3284 7619 (brief k f.labels y 7619) tinySum) (new : Supply f.labels y 144500 63000 144500 (fun _ _ => True) freshSum) (g : Concrete k f y) (hp : Prior D f.labels y 144500 63000 0 0 0)
    (hd : ∀ x ∈ T,eval (y x) D ≠ 0)
    (ha : Accessible (Ideal.span {H})) (hR : PolyBox k m H)
    (hm : m ≤ 1100000000) (h₀ : 0 < n) (he : firstFee b u n) (hu : 3≤u) :
    T.card < n := by
  rcases he with he|⟨hs₀,he⟩
  · exact h.price_plain new g.toSetup hp hd ha h₀ he
  have hx := mini.auxiliary (hp.narrow (by decide) (by decide) le_rfl le_rfl le_rfl)
    h.toTypeCap h.derivative (h.coprime hd) (by decide) hs₀
  by_contra! hn
  obtain ⟨S,hS,hs⟩ := exists_subset_card_eq hn
  refine Licensed.deny he new hp h.toTypeCap h.active h.derivative ha
    (peak_pos b u) (hS.trans h.inside) hs (card_pos.mp (hs.symm ▸ h₀))
    (fun x hx => hd x (hS hx)) (fun x hx => h.vanishes x (hS hx)) ?_
  intro B l hb e ho hw
  have hj := g.jets_at (hS.trans h.inside)
  obtain ⟨F,hF,hdeg,hfw,hsf,hv⟩ := hx.subset (hS.trans h.inside)
  refine hb.scene g.rates (by decide) hj ho hw (peak_pos b u).le ?_
  unfold peakFee
  split
  · rename_i hu
    obtain ⟨κ₀,hι⟩ := g.properties.inclusion
    have hn' := g.properties.length
    have hx' := g.rates.bounds.2.2.1
    obtain ⟨hcap,hu⟩ := hu
    exact hj.wide_reduced hb.speed hι g.properties.deriv g.properties.char g.rates
      (by omega) g.properties.upper g.rates.ceiling hb.scale hb.multiple
      (hb.speed.vertical.trans hb.room.flat.le)
      (by unfold sRate vRate;omega) (by unfold vRate;omega) (by unfold sRate vRate;omega)
      hb.law hb.deg hb.indexSpeed (by unfold sRate vRate;omega) hb.active hcap hu.2 hb.prime hR hm
      ⟨F,hF,hdeg.trans (by decide),hfw,by simp,hsf,hv⟩
  exact hb.solid g.rates g.properties hj hR hm ⟨F,hF,hdeg.trans (by decide),hsf,hv⟩

end Full
end Aster71.Layers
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

open Tests
variable {p q : ℕ}


structure Launch (ρ : K →+* k) (fam : Family) (F : Form k) (E : Type) [Field E]
    [Algebra (Polynomial k) E] : Prop where
  ne : F ≠ 0
  low : F.totalDegree ≤ 247
  thin : Raw.index F ≤ 106
  head : altitude 132078 F < 183*178344
  vanishes : ∀ z ∈ fam.labels,eval (fieldJet E ρ fam z) (MvPolynomial.map (algebraMap (Polynomial k) E) F) = 0

theorem launch (ρ : K →+* k) (fam : Family) (fit : Fits fam 132078) :
    ∃ F : Form k,Launch ρ fam F E := by
  obtain ⟨F,hF,hn⟩ := JointSeed.small_pick (grid ρ) (word ρ fam) IRSProfile.card_index
  obtain ⟨hp,ha⟩ := mem_vault.mp hF
  obtain ⟨hb,hh⟩ := (physical_iff (by decide)).mp hp
  obtain ⟨hd,hi⟩ := full_box.mp (box_mono le_rfl le_rfl (by decide : 29 ≤ 106) hb)
  refine ⟨F,⟨hn,hd,hi,hh,fun z hz => ?_⟩⟩
  rw [←aeval_eq_eval,←thick_one]
  exact sample_order (j:=0) (g:=46266) hz (fit z hz) (by decide)
    (by rw [mul_zero,add_zero];exact hh) ha

theorem Launch.higher (h : Launch ρ fam F E) : altitude 132078 F < 183*178344 := by
  suffices altitude 132078 F ≤ 183*178344-1 by omega
  apply altitude_iff.mpr
  intro i hi
  have he := ceiling 132078 F i hi
  have hh := h.head
  omega

def Edge (b u : ℕ) :=
  3≤u ∧ u≤15 ∧ u≤3*b ∧ broad.limit u < b ∧ b < bottom7110 u

theorem low_window {u : ℕ} (h : 3≤u) (hi : u≤64) :
    (if u ≤ 42 then 247 else 197) ≤ top7110 u ∧ (u≤15 ∨ bottom7110 u ≤ (u+2)/3) := by
  have hc : check (fun i => decide ((if i+3 ≤ 42 then 247 else 197) ≤ top7110 (i+3) ∧
      (i+3≤15 ∨ bottom7110 (i+3) ≤ (i+3+2)/3))) 62 = true := by decide +kernel
  obtain ⟨i,rfl⟩ : ∃ i, u = i+3 := ⟨u-3,by omega⟩
  exact of_decide_eq_true (checked hc (show i < 62 by omega))

end Aster71.Contact
end
end UnitHingePulse

section UnitEdgeProof
set_option autoImplicit false
set_option maxHeartbeats 6000000
noncomputable section
namespace Aster71.Contact
open Tests Raw Biv

theorem edge_options {b u : ℕ} (h : Edge b u) :
    Below b u (247+b) (106+u) (primary.price u) ∧
    (GridCertificate 132078 b u (primary.price u) ∨
     ∃ n, edgeTry1212.r ≤ b ∧ edgeTry1212.t ≤ u ∧ Ahead b u (primary.price u) edgeTry1212.z ∧
       n + 247 + edgeTry1212.price (106-u) < target ∧ GridCertificate 132078 b u n) := by
  obtain ⟨h₁,h₂,h₃,h₄,h₅⟩ := h
  interval_cases u
  · rw [show broad.limit 3 = 45 by decide +kernel] at h₄
    rw [show bottom7110 3 = 51 by decide +kernel] at h₅
    have hl : 46 ≤ b := by omega
    interval_cases b
    · exact ⟨by decide +kernel,Or.inl edge_46_3⟩
    · exact ⟨by decide +kernel,Or.inl edge_47_3⟩
    · exact ⟨by decide +kernel,Or.inl edge_48_3⟩
    · exact ⟨by decide +kernel,Or.inl edge_49_3⟩
    · exact ⟨by decide +kernel,Or.inl edge_50_3⟩
  · rw [show broad.limit 4 = 42 by decide +kernel] at h₄
    rw [show bottom7110 4 = 49 by decide +kernel] at h₅
    have hl : 43 ≤ b := by omega
    interval_cases b
    · exact ⟨by decide +kernel,Or.inl edge_43_4⟩
    · exact ⟨by decide +kernel,Or.inl edge_44_4⟩
    · exact ⟨by decide +kernel,Or.inl edge_45_4⟩
    · exact ⟨by decide +kernel,Or.inl edge_46_4⟩
    · exact ⟨by decide +kernel,Or.inl edge_47_4⟩
    · exact ⟨by decide +kernel,Or.inl edge_48_4⟩
  · rw [show broad.limit 5 = 40 by decide +kernel] at h₄
    rw [show bottom7110 5 = 48 by decide +kernel] at h₅
    have hl : 41 ≤ b := by omega
    interval_cases b
    · exact ⟨by decide +kernel,Or.inl edge_41_5⟩
    · exact ⟨by decide +kernel,Or.inl edge_42_5⟩
    · exact ⟨by decide +kernel,Or.inl edge_43_5⟩
    · exact ⟨by decide +kernel,Or.inl edge_44_5⟩
    · exact ⟨by decide +kernel,Or.inl edge_45_5⟩
    · exact ⟨by decide +kernel,Or.inl edge_46_5⟩
    · exact ⟨by decide +kernel,Or.inl edge_47_5⟩
  · rw [show broad.limit 6 = 38 by decide +kernel] at h₄
    rw [show bottom7110 6 = 46 by decide +kernel] at h₅
    have hl : 39 ≤ b := by omega
    interval_cases b
    · exact ⟨by decide +kernel,Or.inl edge_39_6⟩
    · exact ⟨by decide +kernel,Or.inl edge_40_6⟩
    · exact ⟨by decide +kernel,Or.inl edge_41_6⟩
    · exact ⟨by decide +kernel,Or.inl edge_42_6⟩
    · exact ⟨by decide +kernel,Or.inl edge_43_6⟩
    · exact ⟨by decide +kernel,Or.inl edge_44_6⟩
    · exact ⟨by decide +kernel,Or.inl edge_45_6⟩
  · rw [show broad.limit 7 = 36 by decide +kernel] at h₄
    rw [show bottom7110 7 = 43 by decide +kernel] at h₅
    have hl : 37 ≤ b := by omega
    interval_cases b
    · exact ⟨by decide +kernel,Or.inl edge_37_7⟩
    · exact ⟨by decide +kernel,Or.inl edge_38_7⟩
    · exact ⟨by decide +kernel,Or.inl edge_39_7⟩
    · exact ⟨by decide +kernel,Or.inl edge_40_7⟩
    · exact ⟨by decide +kernel,Or.inl edge_41_7⟩
    · exact ⟨by decide +kernel,Or.inl edge_42_7⟩
  · rw [show broad.limit 8 = 33 by decide +kernel] at h₄
    rw [show bottom7110 8 = 41 by decide +kernel] at h₅
    have hl : 34 ≤ b := by omega
    interval_cases b
    · exact ⟨by decide +kernel,Or.inl edge_34_8⟩
    · exact ⟨by decide +kernel,Or.inl edge_35_8⟩
    · exact ⟨by decide +kernel,Or.inl edge_36_8⟩
    · exact ⟨by decide +kernel,Or.inl edge_37_8⟩
    · exact ⟨by decide +kernel,Or.inl edge_38_8⟩
    · exact ⟨by decide +kernel,Or.inl edge_39_8⟩
    · exact ⟨by decide +kernel,Or.inl edge_40_8⟩
  · rw [show broad.limit 9 = 30 by decide +kernel] at h₄
    rw [show bottom7110 9 = 39 by decide +kernel] at h₅
    have hl : 31 ≤ b := by omega
    interval_cases b
    · exact ⟨by decide +kernel,Or.inl edge_31_9⟩
    · exact ⟨by decide +kernel,Or.inl edge_32_9⟩
    · exact ⟨by decide +kernel,Or.inl edge_33_9⟩
    · exact ⟨by decide +kernel,Or.inl edge_34_9⟩
    · exact ⟨by decide +kernel,Or.inl edge_35_9⟩
    · exact ⟨by decide +kernel,Or.inl edge_36_9⟩
    · exact ⟨by decide +kernel,Or.inl edge_37_9⟩
    · exact ⟨by decide +kernel,Or.inl edge_38_9⟩
  · rw [show broad.limit 10 = 35 by decide +kernel] at h₄
    rw [show bottom7110 10 = 36 by decide +kernel] at h₅
    omega
  · rw [show broad.limit 11 = 31 by decide +kernel] at h₄
    rw [show bottom7110 11 = 32 by decide +kernel] at h₅
    omega
  · rw [show broad.limit 12 = 26 by decide +kernel] at h₄
    rw [show bottom7110 12 = 27 by decide +kernel] at h₅
    omega
  · rw [show broad.limit 13 = 0 by decide +kernel] at h₄
    rw [show bottom7110 13 = 21 by decide +kernel] at h₅
    have hl : 5 ≤ b := by omega
    interval_cases b
    · exact ⟨by decide +kernel,Or.inl edge_5_13⟩
    · exact ⟨by decide +kernel,Or.inl edge_6_13⟩
    · exact ⟨by decide +kernel,Or.inl edge_7_13⟩
    · exact ⟨by decide +kernel,Or.inl edge_8_13⟩
    · exact ⟨by decide +kernel,Or.inl edge_9_13⟩
    · exact ⟨by decide +kernel,Or.inl edge_10_13⟩
    · exact ⟨by decide +kernel,Or.inl edge_11_13⟩
    · exact ⟨by decide +kernel,Or.inl edge_12_13⟩
    · exact ⟨by decide +kernel,Or.inl edge_13_13⟩
    · exact ⟨by decide +kernel,Or.inl edge_14_13⟩
    · exact ⟨by decide +kernel,Or.inl edge_15_13⟩
    · exact ⟨by decide +kernel,Or.inl edge_16_13⟩
    · exact ⟨by decide +kernel,Or.inl edge_17_13⟩
    · exact ⟨by decide +kernel,Or.inr ⟨31486000000000000,by decide +kernel,by decide +kernel,by decide +kernel,by decide +kernel,edge_18_13⟩⟩
    · exact ⟨by decide +kernel,Or.inr ⟨34748000000000000,by decide +kernel,by decide +kernel,by decide +kernel,by decide +kernel,edge_19_13⟩⟩
    · exact ⟨by decide +kernel,Or.inr ⟨39403000000000000,by decide +kernel,by decide +kernel,by decide +kernel,by decide +kernel,edge_20_13⟩⟩
  · rw [show broad.limit 14 = 0 by decide +kernel] at h₄
    rw [show bottom7110 14 = 14 by decide +kernel] at h₅
    have hl : 5 ≤ b := by omega
    interval_cases b
    · exact ⟨by decide +kernel,Or.inl edge_5_14⟩
    · exact ⟨by decide +kernel,Or.inl edge_6_14⟩
    · exact ⟨by decide +kernel,Or.inl edge_7_14⟩
    · exact ⟨by decide +kernel,Or.inl edge_8_14⟩
    · exact ⟨by decide +kernel,Or.inl edge_9_14⟩
    · exact ⟨by decide +kernel,Or.inl edge_10_14⟩
    · exact ⟨by decide +kernel,Or.inl edge_11_14⟩
    · exact ⟨by decide +kernel,Or.inl edge_12_14⟩
    · exact ⟨by decide +kernel,Or.inl edge_13_14⟩
  · rw [show broad.limit 15 = 0 by decide +kernel] at h₄
    rw [show bottom7110 15 = 7 by decide +kernel] at h₅
    have hl : 5 ≤ b := by omega
    interval_cases b
    · exact ⟨by decide +kernel,Or.inl edge_5_15⟩
    · exact ⟨by decide +kernel,Or.inl edge_6_15⟩

theorem edge_small {b t : ℕ} (h : possible edgeTry1212 b t) :
    graphI b t (edgeTry1212.price t) true := by
  have hh : limits edgeTry1212 (fun e v => decide (graphI e v (edgeTry1212.price v) true)) = true := by
    decide +kernel
  exact of_decide_eq_true (limits_sound hh h)

end Aster71.Contact
end
end UnitEdgeProof
