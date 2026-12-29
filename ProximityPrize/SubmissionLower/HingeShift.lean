-- PrimeSupply
import ProximityPrize.SubmissionLower.Slateord10_8
import ProximityPrize.SubmissionLower.BevelPoint
import ProximityPrize.SubmissionLower.Arc037
set_option linter.all false
set_option Elab.async false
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
    3*columns 7619 1199 1199 132078 (5684*178334) +
      3*columns 7556 1128 1128 132078 (5684*178334) +
      3*columns 7483 1047 1047 132078 (5684*178334) +
      3*columns 7399 952 952 132078 (5684*178334) +
      3*columns 7302 842 842 132078 (5684*178334) +
      3*columns 7190 713 713 132078 (5684*178334) +
      3*columns 7062 556 556 132078 (5684*178334) +
        262144*cost 7619 3284 3284 5684 + 15079601350144522604 ≤
    columns 7619 3284 3284 132078 (5684*178334) +
        3*columns 7556 1199 1199 132078 (5684*178334) +
      3*columns 7483 1128 1128 132078 (5684*178334) +
      3*columns 7399 1047 1047 132078 (5684*178334) +
      3*columns 7302 952 952 132078 (5684*178334) +
      3*columns 7190 842 842 132078 (5684*178334) +
      3*columns 7062 713 713 132078 (5684*178334) +
      3*columns 6915 556 556 132078 (5684*178334) +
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
    15079601350144522604 ≤ finrank k (vault pin msg 5684 7619 3284 3284 132078 (5684*178334)) := by
  have h := corner_bound pin msg 132078 (5684*178334)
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


def freshSum : ℚ := 40220547294782546771683368/46256

def firstHeight (m j : ℕ) := m*178334-46256*j

def firstTier (E : Type) [Field E] [Algebra (Polynomial k) E] (ρ : K →+* k)
    (fam : Family) (m a w j : ℕ) :=
  strata E (grid ρ) (word ρ fam) m a w 132078 (firstHeight m j)

theorem firstVault (hf : F ∈ vault (grid ρ) (word ρ fam) m a w w 132078 (firstHeight m j))
    (hdeg : ∀ {z}, z ∈ fam.labels → (fam.g z).natDegree ≤ 132078)
    (hz : z ∈ fam.labels) : toE F ∈ thick (fieldJet E ρ fam z) (j+1) := by
  by_cases hh : 0 < firstHeight m j
  · obtain ⟨hp,ha⟩ := mem_vault.mp hf
    have ht := ((physical_iff hh).mp hp).2
    exact sample_order (g:=46256) hz (hdeg hz) (by decide) (Nat.lt_sub_iff_add_lt.mp ht) ha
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
  two : 3*columns 144500 23527 23527 132078 (107530*178334) +
      3*columns 142598 21536 21536 132078 (107530*178334) +
      3*columns 140580 19412 19412 132078 (107530*178334) +
      3*columns 138418 17118 17118 132078 (107530*178334) +
      3*columns 136067 14592 14592 132078 (107530*178334) +
      3*columns 133453 11720 11720 132078 (107530*178334) +
      3*columns 130435 8225 8225 132078 (107530*178334) +
        262144*cost 144500 63000 63000 107530 + 40220547294782546771683368 ≤
    columns 144500 63000 63000 132078 (107530*178334) +
        3*columns 142598 23527 23527 132078 (107530*178334) +
      3*columns 140580 21536 21536 132078 (107530*178334) +
      3*columns 138418 19412 19412 132078 (107530*178334) +
      3*columns 136067 17118 17118 132078 (107530*178334) +
      3*columns 133453 14592 14592 132078 (107530*178334) +
      3*columns 130435 11720 11720 132078 (107530*178334) +
      3*columns 126643 8225 8225 132078 (107530*178334) +
        262144*29405339901726933349
theorem early_scalar {r a b n : ℕ} {s : ℚ} (he : 46256*s≤(r:ℚ))
    (hh : a+r ≤ b) (ht : b ≤ a+46256*n) : s ≤ (n:ℚ) := by
  apply le_of_mul_le_mul_left _ (by decide : (0:ℚ)<46256)
  apply he.trans
  have hx : r ≤ 46256*n := Nat.le_of_add_le_add_left (hh.trans ht)
  exact_mod_cast hx

variable [CharP k 2130706433] [CharP E 2130706433] [Infinite E]

theorem early_bill (ρ : K →+* k) (fam : Family)
    (hdeg : ∀ {z}, z ∈ fam.labels → (fam.g z).natDegree ≤ 132078) :
    columns 144500 63000 63000 132078 (107530*178334) +
        3*columns 142598 23527 23527 132078 (107530*178334) +
      3*columns 140580 21536 21536 132078 (107530*178334) +
      3*columns 138418 19412 19412 132078 (107530*178334) +
      3*columns 136067 17118 17118 132078 (107530*178334) +
      3*columns 133453 14592 14592 132078 (107530*178334) +
      3*columns 130435 11720 11720 132078 (107530*178334) +
      3*columns 126643 8225 8225 132078 (107530*178334) +
        262144*29405339901726933349 ≤
      3*columns 144500 23527 23527 132078 (107530*178334) +
      3*columns 142598 21536 21536 132078 (107530*178334) +
      3*columns 140580 19412 19412 132078 (107530*178334) +
      3*columns 138418 17118 17118 132078 (107530*178334) +
      3*columns 136067 14592 14592 132078 (107530*178334) +
      3*columns 133453 11720 11720 132078 (107530*178334) +
      3*columns 130435 8225 8225 132078 (107530*178334) +
        262144*cost 144500 63000 63000 107530 +
        46256*∑ j ∈ range 144500,finrank E (firstTier E ρ fam 107530 144500 63000 j) := by
  have h := MidCut.corner_bound (grid ρ) (word ρ fam) 132078 (107530*178334)
  rw [IRSProfile.card_index] at h
  refine h.trans (Nat.add_le_add_left ?_ _)
  apply tally (fun n => finrank k (vault (grid ρ) (word ρ fam) 107530 144500 63000 63000 132078 n))
    (fun j => finrank E (firstTier E ρ fam 107530 144500 63000 j)) (107530*178334) 46256 144500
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
    (hn : n ≤ 5684*178334) : ShortEq k (toE F) := by
  refine ⟨F,10903,5684*178334+50*7619,⟨?_,?_⟩,by decide,rfl⟩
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
    finrank k (vault (grid ρ) (word ρ fam) m a w w 132078 (m*178334)) ≤
      46256*∑ j ∈ range a,finrank E (firstTier E ρ fam m a w j) := by
  apply tally (fun n => finrank k (vault (grid ρ) (word ρ fam) m a w w 132078 n))
    (fun j => finrank E (firstTier E ρ fam m a w j)) (m*178334) 46256 a
  · rw [vault_zero,finrank_bot]
  · exact fun j i hi => strata_step hi
  obtain ⟨z,hz,_⟩ := fam.pair
  rw [(firstStage ρ fam hdeg m a w a).small (Nat.lt_succ_self _) ⟨z,hz⟩,finrank_bot]
def tinySum : ℚ := 15079601350144522604/46256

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
    apply le_of_mul_le_mul_left _ (by decide : (0:ℚ)<46256)
    unfold tinySum
    rw [mul_div_cancel₀ _ (by decide : (46256:ℚ) ≠ 0)]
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

set_option linter.all false
set_option Elab.async false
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

def startBudget := 869520652343102446636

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
  | 2 => [⟨202,0,75698593087,75698593087⟩,
      ⟨322,21,73552029931,449200582257⟩,
      ⟨451,13,71244474538,303788816454⟩,
      ⟨606,9,68471830461,229464067172⟩,
      ⟨824,6,64572240727,171900398535⟩,
      ⟨1013,5,61191403756,150631535262⟩,
      ⟨1207,4,57721126654,129273231859⟩,
      ⟨1444,3,53481664421,107145743325⟩,
      ⟨1742,2,48151032583,83927085186⟩]
  | 3 => [⟨196,0,76038302684,76038302684⟩,
      ⟨310,22,73999067686,467535646313⟩,
      ⟨439,13,71691512293,304235854209⟩,
      ⟨596,9,68883092164,229875328875⟩,
      ⟨762,7,65913679798,191129863907⟩,
      ⟨980,5,62014090064,151454221570⟩,
      ⟨1191,4,58239716515,129791821720⟩,
      ⟨1438,3,53821374018,107485452922⟩,
      ⟨1742,2,48383414023,84159466626⟩]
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
    (hh : 117485*y*p*min (6*(720*n)+3*κ*f) (12*(720*n)+κ*f) ≤ ε^2*f*(q*6*f)) :
    117485*(y:ℚ)*(p/q)*min (density f n+κ/2) (2*density f n+κ/6) ≤ (ε:ℚ)^2*f := by
  have hf' : (0:ℚ) < f := by exact_mod_cast hf
  have hq' : (0:ℚ) < q := by exact_mod_cast hq
  rcases le_total (6*(720*n)+3*κ*f) (12*(720*n)+κ*f) with ha|ha
  · rw [min_eq_left ha] at hh
    have he : 117485*(y:ℚ)*p*(6*(720*n)+3*κ*f) ≤ (ε:ℚ)^2*f*(q*6*f) := by exact_mod_cast hh
    refine le_trans (mul_le_mul_of_nonneg_left (min_le_left _ _) (by positivity)) ?_
    rw [density_eq,Nat.cast_mul,Nat.cast_ofNat]
    field_simp
    linarith only [he]
  rw [min_eq_right ha] at hh
  have he : 117485*(y:ℚ)*p*(12*(720*n)+κ*f) ≤ (ε:ℚ)^2*f*(q*6*f) := by exact_mod_cast hh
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
    117485*y*p*min (6*(720*n)+3*κ*f) (12*(720*n)+κ*f) ≤ ε^2*f*(q*6*f) ∧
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
  D.hi ≤ 251 ∧ 0 < D.eps ∧
    startGateI D.lo u r t z n D.hi D.lo D.left f κ D.eps p q D.first ∧
    startGateI D.hi u r t z n D.hi D.lo D.right f κ D.eps p q D.last

instance : Decidable (startWindowI D u r t z n f) := by
  unfold startWindowI;dsimp only;infer_instance

theorem startWindowI.sound (h : startWindowI D u r t z n f) (hu : 3 ≤ u) (hl : D.lo ≤ b) (hv : b ≤ D.hi) :
    Licensed 144500 63000 b u r t z n f freshSum := by
  obtain ⟨ha,hb,h₁,h₂⟩ := h
  exact Licensed.between h₁.1 h₁.sound h₂.sound (by positivity) (by positivity) hu ha hl hv

private theorem cheapMixedChain (l : ℕ) (hi : l*46256 < 15079601350144522604) : l*46256 < 15079601350144522604 := hi

def openingLight (l u r t z : ℕ) :=
  0 < l ∧ 0 < u ∧
    (if z*l ≤ 7619 ∧ z*u ≤ 3284 then occI 7619 3284 l u r t z
     else occI 7619 3284 l u 0 0 0)*46256 < 15079601350144522604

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
  if b ≤ 229 ∧ 15 ≤ u ∧ u ≤ 98 then Trace.fresh (vRate u) false else 7687000000

theorem peak_pos (b u : ℕ) : 0 < (peakFee b u:ℚ) := by
  unfold peakFee
  split
  · unfold Trace.fresh Trace.cash
    positivity
  norm_num

def firstFee (b u n : ℕ) :=
  Licensed 144500 63000 b u 0 0 0 n (117485^2) freshSum ∨
    ((occupancy 7619 3284 b u 0 0 0 7619:ℚ) < tinySum ∧
      Licensed 144500 63000 b u 0 0 0 n (peakFee b u) freshSum)

end Aster71.Tests
end

-- PrimeScan

set_option linter.all false
set_option Elab.async false
set_option autoImplicit false
set_option maxHeartbeats 56000000
set_option maxRecDepth 24000
set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSectionVars false
noncomputable section
namespace Aster71.Tests
open Layers Raw Census Finset Contact
variable {u b l i : ℕ} {D : Window}
def price7110 (b u : ℕ) := (1980*max u (3*b-644) + 137*b)*1000000000000
def bottom7110 (u : ℕ) : ℕ := ([51, 50, 49, 47, 45, 42, 40, 37, 34, 29, 24, 17, 11, 6, 6, 6, 7, 7, 7, 8, 8, 8, 9, 9, 9, 10, 10, 10, 11, 11, 11, 12, 12, 12, 13, 13, 13, 14, 14, 14, 15, 15, 15, 16, 16, 16, 17, 17, 17, 18, 18, 18, 19, 19, 19, 20, 20, 20, 21, 21, 21, 22, 22, 22, 23, 23, 23, 24, 24, 24, 25, 25, 25, 26, 26, 26, 27, 27, 27, 28, 28, 28, 29, 29, 29, 30, 30, 30, 31, 31, 31, 32, 32, 32, 33, 33, 33, 34, 34, 34, 35, 35, 35, 36, 36, 36, 37] : List ℕ)[u-3]?.getD 1
def top7110 (u : ℕ) : ℕ := ([251, 251, 251, 251, 251, 251, 251, 251, 251, 251, 251, 251, 251, 251, 251, 251, 251, 251, 251, 251, 251, 251, 251, 251, 251, 251, 251, 251, 251, 251, 251, 251, 251, 251, 251, 251, 251, 251, 251, 197, 197, 197, 197, 197, 197, 197, 197, 197, 197, 197, 197, 197, 197, 197, 197, 197, 197, 197, 197, 197, 197, 197, 33, 31, 28, 26, 24, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] : List ℕ)[u-3]?.getD 0
def screenPrice (b u : ℕ) := price7110 b u
def initialBound (b u : ℕ) := ∃ n, 0 < n ∧ n ≤ price7110 b u ∧ firstFee b u n

def screenI (u : ℕ) (D : Window) :=
  if openingLight D.lo u 0 0 0 then
    (D.hi ≤ 229 ∨ 229 < D.lo) ∧
      startWindowI D u 0 0 0 (screenPrice D.lo u) (peakFee D.lo u)
  else startWindowI D u 0 0 0 (screenPrice D.lo u) (117485^2)

instance : Decidable (screenI u D) := by unfold screenI;infer_instance

theorem screenI.sound (h : screenI u D) (hu : 3≤u) (hl : D.lo≤b) (hv : b≤D.hi) :
    initialBound b u := by
  refine ⟨screenPrice D.lo u, ?_, ?_, ?_⟩
  · unfold screenPrice price7110
    have : 0 < max u (3*D.lo-644) := by omega
    positivity
  · unfold screenPrice price7110
    apply Nat.mul_le_mul_right
    omega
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
  | i,[] => decide (109 < i)
  | i,L::M => screenCover i (bottom7110 i) L && screenScan (i+1) M

theorem screenScan.sound {M : List (List Window)} (hc : screenScan i M=true)
    (hi : i≤u) (hu : 3≤u) (hu' : u≤109) (hh : bottom7110 u ≤ b)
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
  [⟨51,65,2000,2560,1510522551,1,1⟩,⟨66,229,9120,9120,5506042614,1,1⟩,⟨230,251,10000,10000,16488932761,1,1⟩],
  [⟨50,93,1960,3680,2344599891,1,1⟩,⟨94,229,9120,9120,7852992319,1,1⟩,⟨230,251,10000,10000,19947602300,1,1⟩],
  [⟨49,145,1920,5760,6413808958,1,1⟩,⟨146,229,9120,9120,10815777986,1,1⟩,⟨230,251,10000,10000,22898357432,1,1⟩],
  [⟨47,102,1840,4040,6297438534,1,1⟩,⟨103,229,9120,9120,11262749160,1,1⟩,⟨230,251,10000,10000,25522110600,1,1⟩],
  [⟨45,79,1760,3120,6340875946,1,1⟩,⟨80,229,9120,9120,12076343132,1,1⟩,⟨230,251,10000,10000,27916087332,1,1⟩],
  [⟨42,44,1640,1720,5305019307,1,1⟩,⟨45,115,1760,4560,8687417909,1,1⟩,⟨116,229,9120,9120,14759994477,1,1⟩,⟨230,251,10000,10000,30140610787,1,1⟩],
  [⟨40,47,1560,1840,6098266836,1,1⟩,⟨48,191,1880,7600,12709794379,1,1⟩,⟨192,229,9120,9120,18605238539,1,1⟩,⟨230,251,10000,10000,32236883312,1,1⟩],
  [⟨37,39,1440,1520,6100030262,1,1⟩,⟨40,85,1560,3360,9100771233,1,1⟩,⟨86,229,3400,9120,16877697169,1,1⟩,⟨230,251,10000,10000,34235100260,1,1⟩],
  [⟨34,41,1320,1600,6813873904,1,1⟩,⟨42,135,1640,5360,12738032903,1,1⟩,⟨136,229,9120,9120,20151610766,1,1⟩,⟨230,251,10000,10000,36158626207,1,1⟩],
  [⟨29,29,1120,1120,6182527395,1,1⟩,⟨30,39,1160,1520,7176841317,1,1⟩,⟨40,134,1560,5320,13787266895,1,1⟩,⟨135,229,9120,9120,21753214964,1,1⟩,⟨230,251,10000,10000,38026336158,1,1⟩],
  [⟨24,29,920,1120,6782049350,1,1⟩,⟨30,74,1160,2920,10753249945,1,1⟩,⟨75,192,2960,7640,19375360894,1,1⟩,⟨193,229,9120,9120,25286762083,1,1⟩,⟨230,251,10000,10000,39854013616,1,1⟩],
  [⟨17,17,759,759,6783429878,1,1⟩,⟨18,25,960,960,6882628169,1,1⟩,⟨26,72,1000,2840,11654459390,1,1⟩,⟨73,182,2880,7240,20215207534,1,1⟩,⟨183,229,9120,9120,26694986130,1,1⟩,⟨230,251,10000,10000,41655226237,1,1⟩],
  [⟨11,16,825,825,8036254089,1,1⟩,⟨17,46,1800,1800,10395929930,1,1⟩,⟨47,167,1840,6640,21596508077,1,1⟩,⟨168,229,9120,9120,30438801063,1,1⟩,⟨230,251,10000,10000,43441894568,1,1⟩],
  [⟨6,14,891,891,8631648683,1,1⟩,⟨15,56,2200,2200,12246410460,1,1⟩,⟨57,169,2240,6720,23668477311,1,1⟩,⟨170,229,9120,9120,32442601273,1,1⟩,⟨230,251,10000,10000,45224671738,1,1⟩],
  [⟨6,46,1800,1800,11621724221,1,1⟩,⟨47,171,1840,6800,25063590805,1,1⟩,⟨172,229,9120,9120,34494229309,1,1⟩,⟨230,251,10000,10000,47013202231,1,1⟩],
  [⟨6,59,2320,2320,14049208514,1,1⟩,⟨60,182,2360,7240,28177181150,1,1⟩,⟨183,229,9120,9120,36921998619,1,1⟩,⟨230,251,10000,10000,48816300979,1,1⟩],
  [⟨7,70,2760,2760,16339007931,1,1⟩,⟨71,191,2800,7600,31214414978,1,1⟩,⟨192,229,9120,9120,39330407390,1,1⟩,⟨230,251,10000,10000,50642078778,1,1⟩],
  [⟨7,76,3000,3000,18081551120,1,1⟩,⟨77,197,3040,7840,33929817088,1,1⟩,⟨198,229,9120,9120,41687386175,1,1⟩,⟨230,251,10000,10000,52498030989,1,1⟩],
  [⟨7,81,3200,3200,19782773901,1,1⟩,⟨82,202,3240,8040,36637403281,1,1⟩,⟨203,229,9120,9120,44067463840,1,1⟩,⟨230,251,10000,10000,54391100978,1,1⟩],
  [⟨8,86,3400,3400,21600107021,1,1⟩,⟨87,206,3440,8200,39359700470,1,1⟩,⟨207,229,9120,9120,46473305165,1,1⟩,⟨230,251,10000,10000,56327726163,1,1⟩],
  [⟨8,89,3520,3520,23187994222,1,1⟩,⟨90,208,3560,8280,41878870925,1,1⟩,⟨209,229,9120,9120,48872346563,1,1⟩,⟨230,251,10000,10000,58313872250,1,1⟩],
  [⟨8,91,3600,3600,24689650520,1,1⟩,⟨92,209,3640,8320,44321417534,1,1⟩,⟨210,229,9120,9120,51302552739,1,1⟩,⟨230,251,10000,10000,60355059607,1,1⟩],
  [⟨9,94,3720,3720,26440368848,1,1⟩,⟨95,210,3760,8360,46881553466,1,1⟩,⟨211,229,9120,9120,53801281617,1,1⟩,⟨230,251,10000,10000,62456384626,1,1⟩],
  [⟨9,94,3720,3720,27719071817,1,1⟩,⟨95,210,3760,8360,49261789498,1,1⟩,⟨211,229,9120,9120,56335724486,1,1⟩,⟨230,251,10000,10000,64622538097,1,1⟩],
  [⟨9,95,3760,3760,29203276813,1,1⟩,⟨96,210,3800,8360,51745149319,1,1⟩,⟨211,229,9120,9120,58942704332,1,1⟩,⟨230,251,10000,10000,66857822010,1,1⟩],
  [⟨10,109,4320,4320,33237438706,1,1⟩,⟨110,215,4360,8560,55630531417,1,1⟩,⟨216,229,9120,9120,61795098395,1,1⟩,⟨230,251,10000,10000,69166165751,1,1⟩],
  [⟨10,119,4720,4720,36720359222,1,1⟩,⟨120,218,8680,8680,59173122442,1,1⟩,⟨219,229,9120,9120,64652518520,1,1⟩,⟨230,251,10000,10000,71551142304,1,1⟩],
  [⟨10,135,5360,5360,44770388665,1,1⟩,⟨136,229,9120,9120,69258524429,1,1⟩,⟨230,251,10000,10000,74015984811,1,1⟩],
  [⟨11,144,5720,5720,48824825622,1,1⟩,⟨145,229,9120,9120,72695034085,1,1⟩,⟨230,251,10000,10000,76563603650,1,1⟩],
  [⟨11,151,6000,6000,52622506533,1,1⟩,⟨152,229,9120,9120,76129868005,1,1⟩,⟨230,251,10000,10000,79196604031,1,1⟩],
  [⟨11,156,6200,6200,56143286364,1,1⟩,⟨157,229,9120,9120,79566867666,1,1⟩,⟨230,251,10000,10000,81917304034,1,1⟩],
  [⟨12,162,6440,6440,60141994348,1,1⟩,⟨163,229,9120,9120,83120395542,1,1⟩,⟨230,251,10000,10000,84727752947,1,1⟩],
  [⟨12,167,6640,6640,64044482638,1,1⟩,⟨168,229,9120,9120,86716836587,1,1⟩,⟨230,251,10000,10000,87629749698,1,1⟩],
  [⟨12,170,6760,6760,67566520629,1,1⟩,⟨171,229,9120,9120,90322082674,1,1⟩,⟨230,251,10000,10000,90624861219,1,1⟩],
  [⟨13,175,6960,6960,71876454125,1,1⟩,⟨176,229,9120,9120,94081887378,1,1⟩,⟨230,251,10000,10000,93714440515,1,1⟩],
  [⟨13,177,7040,7040,75406913498,1,1⟩,⟨178,229,9120,9120,97818024397,1,1⟩,⟨230,251,10000,10000,96899644294,1,1⟩],
  [⟨13,180,7160,7160,79395948854,1,1⟩,⟨181,229,9120,9120,101674020093,1,1⟩,⟨230,246,9800,9800,98652834327,1,1⟩,⟨247,251,10000,10000,119023867790,1,1⟩],
  [⟨14,183,7280,7280,83580101954,1,1⟩,⟨184,229,9120,9120,105614618739,1,1⟩,⟨230,240,9560,9560,100034275339,1,1⟩,⟨241,251,10000,10000,116056324312,1,1⟩],
  [⟨14,184,7320,7320,87160256515,1,1⟩,⟨185,229,9120,9120,109572018522,1,1⟩,⟨230,234,9320,9320,101327823544,1,1⟩,⟨235,251,10000,10000,112858916982,1,1⟩],
  [⟨14,186,7400,7400,91224705057,1,1⟩,⟨187,197,7840,7840,101261500335,1,1⟩],
  [⟨15,188,7480,7480,95460374949,1,1⟩,⟨189,197,7840,7840,104858374817,1,1⟩],
  [⟨15,188,7480,7480,98962241567,1,1⟩,⟨189,197,7840,7840,108462835835,1,1⟩],
  [⟨15,188,7480,7480,102532447706,1,1⟩,⟨189,197,7840,7840,112140365674,1,1⟩],
  [⟨16,187,7440,7440,105745804197,1,1⟩,⟨188,197,7840,7840,115859676412,1,1⟩],
  [⟨16,186,7400,7400,108955008918,1,1⟩,⟨187,197,7840,7840,119652888113,1,1⟩],
  [⟨16,184,7320,7320,111693776529,1,1⟩,⟨185,197,7840,7840,123489234110,1,1⟩],
  [⟨17,183,7280,7280,114738679482,1,1⟩,⟨184,197,7840,7840,127430701493,1,1⟩],
  [⟨17,182,7240,7240,117210128831,1,1⟩,⟨183,197,7840,7840,131446167645,1,1⟩],
  [⟨17,187,7440,7440,126970160912,1,1⟩,⟨188,197,7840,7840,140009267625,1,1⟩],
  [⟨18,186,7400,7400,129675628330,1,1⟩,⟨187,197,7840,7840,144269822055,1,1⟩],
  [⟨18,185,7360,7360,132317870016,1,1⟩,⟨186,197,7840,7840,148362207865,1,1⟩],
  [⟨18,183,7280,7280,134513775260,1,1⟩,⟨184,197,7840,7840,151456991710,1,1⟩],
  [⟨19,182,7240,7240,137212173367,1,1⟩,⟨183,197,7840,7840,154645103853,1,1⟩],
  [⟨19,180,7160,7160,139369814106,1,1⟩,⟨181,197,7840,7840,157802562089,1,1⟩],
  [⟨19,179,7120,7120,141991308662,1,1⟩,⟨180,197,7840,7840,161053736671,1,1⟩],
  [⟨20,177,7040,7040,144170709109,1,1⟩,⟨178,197,7840,7840,164274953049,1,1⟩],
  [⟨20,176,7000,7000,146777032101,1,1⟩,⟨177,197,7840,7840,167590184727,1,1⟩],
  [⟨20,174,6920,6920,148846409331,1,1⟩,⟨175,197,7840,7840,170876122638,1,1⟩],
  [⟨21,172,6840,6840,150945787207,1,1⟩,⟨173,197,7840,7840,174194800022,1,1⟩],
  [⟨21,68,3927,3927,109501905887,1,1⟩,⟨69,179,7120,7120,161025758519,1,1⟩,⟨180,197,7840,7840,178098082237,1,1⟩],
  [⟨21,63,3993,3993,110940228121,1,1⟩,⟨64,176,7000,7000,162226562902,1,1⟩,⟨177,194,7720,7720,179663128736,1,1⟩,⟨195,197,7840,7840,182517324732,1,1⟩],
  [⟨22,62,4059,4059,114056736981,1,1⟩,⟨63,174,6920,6920,164208994587,1,1⟩,⟨175,192,7640,7640,181832111410,1,1⟩,⟨193,195,7760,7760,184727991329,1,1⟩,⟨196,197,7840,7840,186114148069,2,3⟩],
  [⟨22,33,4125,4125,104811480325,1,1⟩],
  [⟨22,31,4191,4191,107116285953,1,1⟩],
  [⟨23,28,4257,4257,108990574634,1,1⟩],
  [⟨23,26,4323,4323,111297905156,1,1⟩],
  [⟨23,24,4389,4389,113612542655,1,1⟩],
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
  [],
  [],
  [],
  []
]
theorem screened : screenScan 3 launch7110 = true := by decide +kernel
end Aster71.Tests
end
