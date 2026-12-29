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
    3*columns 7619 1199 1199 132078 (5684*178324) +
      3*columns 7556 1128 1128 132078 (5684*178324) +
      3*columns 7483 1047 1047 132078 (5684*178324) +
      3*columns 7399 952 952 132078 (5684*178324) +
      3*columns 7302 842 842 132078 (5684*178324) +
      3*columns 7190 713 713 132078 (5684*178324) +
      3*columns 7062 556 556 132078 (5684*178324) +
        262144*cost 7619 3284 3284 5684 + 14739123683308933804 ≤
    columns 7619 3284 3284 132078 (5684*178324) +
        3*columns 7556 1199 1199 132078 (5684*178324) +
      3*columns 7483 1128 1128 132078 (5684*178324) +
      3*columns 7399 1047 1047 132078 (5684*178324) +
      3*columns 7302 952 952 132078 (5684*178324) +
      3*columns 7190 842 842 132078 (5684*178324) +
      3*columns 7062 713 713 132078 (5684*178324) +
      3*columns 6915 556 556 132078 (5684*178324) +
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
    14739123683308933804 ≤ finrank k (vault pin msg 5684 7619 3284 3284 132078 (5684*178324)) := by
  have h := corner_bound pin msg 132078 (5684*178324)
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


def freshSum : ℚ := 39364676948119161576678768/46246

def firstHeight (m j : ℕ) := m*178324-46246*j

def firstTier (E : Type) [Field E] [Algebra (Polynomial k) E] (ρ : K →+* k)
    (fam : Family) (m a w j : ℕ) :=
  strata E (grid ρ) (word ρ fam) m a w 132078 (firstHeight m j)

theorem firstVault (hf : F ∈ vault (grid ρ) (word ρ fam) m a w w 132078 (firstHeight m j))
    (hdeg : ∀ {z}, z ∈ fam.labels → (fam.g z).natDegree ≤ 132078)
    (hz : z ∈ fam.labels) : toE F ∈ thick (fieldJet E ρ fam z) (j+1) := by
  by_cases hh : 0 < firstHeight m j
  · obtain ⟨hp,ha⟩ := mem_vault.mp hf
    have ht := ((physical_iff hh).mp hp).2
    exact sample_order (g:=46246) hz (hdeg hz) (by decide) (Nat.lt_sub_iff_add_lt.mp ht) ha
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
  two : 3*columns 144500 23527 23527 132078 (107530*178324) +
      3*columns 142598 21536 21536 132078 (107530*178324) +
      3*columns 140580 19412 19412 132078 (107530*178324) +
      3*columns 138418 17118 17118 132078 (107530*178324) +
      3*columns 136067 14592 14592 132078 (107530*178324) +
      3*columns 133453 11720 11720 132078 (107530*178324) +
      3*columns 130435 8225 8225 132078 (107530*178324) +
        262144*cost 144500 63000 63000 107530 + 39364676948119161576678768 ≤
    columns 144500 63000 63000 132078 (107530*178324) +
        3*columns 142598 23527 23527 132078 (107530*178324) +
      3*columns 140580 21536 21536 132078 (107530*178324) +
      3*columns 138418 19412 19412 132078 (107530*178324) +
      3*columns 136067 17118 17118 132078 (107530*178324) +
      3*columns 133453 14592 14592 132078 (107530*178324) +
      3*columns 130435 11720 11720 132078 (107530*178324) +
      3*columns 126643 8225 8225 132078 (107530*178324) +
        262144*29405339901726933349
theorem early_scalar {r a b n : ℕ} {s : ℚ} (he : 46246*s≤(r:ℚ))
    (hh : a+r ≤ b) (ht : b ≤ a+46246*n) : s ≤ (n:ℚ) := by
  apply le_of_mul_le_mul_left _ (by decide : (0:ℚ)<46246)
  apply he.trans
  have hx : r ≤ 46246*n := Nat.le_of_add_le_add_left (hh.trans ht)
  exact_mod_cast hx

variable [CharP k 2130706433] [CharP E 2130706433] [Infinite E]

theorem early_bill (ρ : K →+* k) (fam : Family)
    (hdeg : ∀ {z}, z ∈ fam.labels → (fam.g z).natDegree ≤ 132078) :
    columns 144500 63000 63000 132078 (107530*178324) +
        3*columns 142598 23527 23527 132078 (107530*178324) +
      3*columns 140580 21536 21536 132078 (107530*178324) +
      3*columns 138418 19412 19412 132078 (107530*178324) +
      3*columns 136067 17118 17118 132078 (107530*178324) +
      3*columns 133453 14592 14592 132078 (107530*178324) +
      3*columns 130435 11720 11720 132078 (107530*178324) +
      3*columns 126643 8225 8225 132078 (107530*178324) +
        262144*29405339901726933349 ≤
      3*columns 144500 23527 23527 132078 (107530*178324) +
      3*columns 142598 21536 21536 132078 (107530*178324) +
      3*columns 140580 19412 19412 132078 (107530*178324) +
      3*columns 138418 17118 17118 132078 (107530*178324) +
      3*columns 136067 14592 14592 132078 (107530*178324) +
      3*columns 133453 11720 11720 132078 (107530*178324) +
      3*columns 130435 8225 8225 132078 (107530*178324) +
        262144*cost 144500 63000 63000 107530 +
        46246*∑ j ∈ range 144500,finrank E (firstTier E ρ fam 107530 144500 63000 j) := by
  have h := MidCut.corner_bound (grid ρ) (word ρ fam) 132078 (107530*178324)
  rw [IRSProfile.card_index] at h
  refine h.trans (Nat.add_le_add_left ?_ _)
  apply tally (fun n => finrank k (vault (grid ρ) (word ρ fam) 107530 144500 63000 63000 132078 n))
    (fun j => finrank E (firstTier E ρ fam 107530 144500 63000 j)) (107530*178324) 46246 144500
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
    (hn : n ≤ 5684*178324) : ShortEq k (toE F) := by
  refine ⟨F,10903,5684*178324+50*7619,⟨?_,?_⟩,by decide,rfl⟩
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
    finrank k (vault (grid ρ) (word ρ fam) m a w w 132078 (m*178324)) ≤
      46246*∑ j ∈ range a,finrank E (firstTier E ρ fam m a w j) := by
  apply tally (fun n => finrank k (vault (grid ρ) (word ρ fam) m a w w 132078 n))
    (fun j => finrank E (firstTier E ρ fam m a w j)) (m*178324) 46246 a
  · rw [vault_zero,finrank_bot]
  · exact fun j i hi => strata_step hi
  obtain ⟨z,hz,_⟩ := fam.pair
  rw [(firstStage ρ fam hdeg m a w a).small (Nat.lt_succ_self _) ⟨z,hz⟩,finrank_bot]
def tinySum : ℚ := 14739123683308933804/46246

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
    apply le_of_mul_le_mul_left _ (by decide : (0:ℚ)<46246)
    unfold tinySum
    rw [mul_div_cancel₀ _ (by decide : (46246:ℚ) ≠ 0)]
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

def startBudget := 851201767679781204355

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
  | 4 => [⟨152,0,75865639807,75865639807⟩, ⟨220,24,74423482800,583420073237⟩, ⟨282,16,73108574942,412439635234⟩, ⟨338,13,71920916231,347627402718⟩, ⟨411,10,70372718268,282454630950⟩, ⟨499,8,68506397437,238171927583⟩, ⟨583,7,66724909370,215182248248⟩, ⟨676,6,64752547582,192001695192⟩, ⟨791,5,62313605586,168354561927⟩, ⟨944,4,59068752322,143901517395⟩, ⟨1165,3,54381742052,118006315857⟩, ⟨1523,2,46789209578,89205592115⟩, ⟨1628,2,44562349495,86978732032⟩]
  | 5 => [⟨109,0,77479076511,77479076511⟩, ⟨148,34,76651957052,797730460171⟩, ⟨176,25,76058127696,606262909401⟩, ⟨199,21,75570339297,520942355930⟩, ⟨222,18,75082550898,456829993726⟩, ⟨245,16,74594762499,413925822791⟩, ⟨263,15,74213015056,392335884079⟩, ⟨281,14,73831267613,370745945368⟩, ⟨301,13,73407103788,349113590275⟩, ⟨323,12,72940523580,327438818799⟩, ⟨350,11,72367902416,305658006367⟩, ⟨382,10,71689240295,283771152977⟩, ⟨422,9,70840912644,261714634058⟩, ⟨473,8,69759294890,239424825036⟩, ⟨537,7,68401970648,216859309526⟩, ⟨621,6,66620482582,193869630192⟩, ⟨733,5,64245165160,170286121501⟩, ⟨888,4,60957895513,145790660586⟩, ⟨1114,3,56164844287,119789418092⟩, ⟨1230,3,53704694100,117329267905⟩, ⟨1543,2,47066530233,89482912770⟩, ⟨1628,2,45263833975,87680216512⟩]
  | 6 => [⟨228,0,123531500723,123531500723⟩, ⟨388,20,119185936318,662381486930⟩, ⟨576,12,114079898142,439997228510⟩, ⟨863,7,106285041991,296403484706⟩, ⟨1185,5,97539593626,233338481279⟩, ⟨1654,3,84801657964,166280990556⟩, ⟨1816,2,80401774004,134721329066⟩]
  | 7 => [⟨108,0,129909174026,129909174026⟩, ⟨156,44,128605504705,1323635716051⟩, ⟨197,31,127491953826,969445057275⟩, ⟨241,24,126296923615,778131584350⟩, ⟨289,20,124993254293,668188804905⟩, ⟨355,16,123200708976,557757149466⟩, ⟨441,13,120864968109,473942076007⟩, ⟨570,10,117361356807,388959132113⟩, ⟨733,8,112934313070,330212533315⟩, ⟨960,6,106769043570,269727708754⟩, ⟨1311,4,97235961657,205875071780⟩, ⟨1683,3,87132524416,168611857008⟩, ⟨1816,2,83520274004,137839829066⟩]
  | 8 => [⟨216,0,127945302177,127945302177⟩, ⟨364,22,123887535307,727069097043⟩, ⟨542,13,119007248126,475432716425⟩, ⟨800,8,111933573447,331272323169⟩, ⟨1166,5,101898825648,238985544225⟩, ⟨1670,3,88080484415,170332515561⟩, ⟨1838,2,83474370671,138309058102⟩]
  | 9 => [⟨68,0,135910988567,135910988567⟩, ⟨89,73,135335224349,2136801315562⟩, ⟨102,56,134978798881,1670350046935⟩, ⟨112,49,134704625443,1478154467490⟩, ⟨120,44,134485286694,1340848410165⟩, ⟨127,41,134293365288,1258404457613⟩, ⟨133,39,134128861225,1203405266120⟩, ⟨139,37,133964357163,1148406074627⟩, ⟨143,36,133854687788,1120879061537⟩, ⟨147,35,133745018413,1093352048447⟩, ⟨151,34,133635349038,1065825035357⟩, ⟨155,33,133525679664,1038298022267⟩, ⟨159,32,133416010289,1010771009177⟩, ⟨164,31,133278923570,983216578743⟩, ⟨169,30,133141836852,955662148310⟩, ⟨175,29,132977332789,928080300531⟩, ⟨181,28,132812828727,900498452754⟩, ⟨188,27,132620907321,872889187633⟩, ⟨196,26,132401568571,845252505168⟩, ⟨204,25,132182229822,817615822703⟩, ⟨214,24,131908056384,789924305550⟩, ⟨225,23,131606465604,762205371055⟩, ⟨237,22,131277457479,734459019215⟩, ⟨250,21,130921032011,706685250032⟩, ⟨266,20,130482354511,678829228816⟩, ⟨293,18,129742086231,623254273106⟩, ⟨320,17,129001817951,595096661111⟩, ⟨363,15,127822872171,539083027900⟩, ⟨426,13,126095579517,482521047816⟩, ⟨515,11,123655435926,425246216794⟩, ⟨643,9,120146015931,366902109369⟩, ⟨830,7,115018972656,306940378663⟩, ⟨1115,5,107205029697,244291748274⟩, ⟨1410,4,99116913301,208786288162⟩, ⟨1753,3,89712764407,171964795553⟩, ⟨1838,2,87382290191,142216977622⟩]
  | 10 => [⟨224,0,131164801202,131164801202⟩, ⟨386,21,126685358123,707353905398⟩, ⟨592,12,120989276183,452799874626⟩, ⟨853,8,113772395667,334979461296⟩, ⟨1223,5,103541568882,241795984900⟩, ⟨1729,3,89550221981,172502871592⟩, ⟨1845,2,86342719529,141644485937⟩]
  | 11 => [⟨126,0,136593561196,136593561196⟩, ⟨190,39,134823904671,1213208349610⟩, ⟨254,26,133054248146,851977211439⟩, ⟨332,19,130897479256,656264260124⟩, ⟨442,14,127855882104,514968246954⟩, ⟨581,11,124012409338,428172124578⟩, ⟨785,8,118371629165,339578694794⟩, ⟨1044,6,111210050415,277115349637⟩, ⟨1419,4,100840969214,211444502029⟩, ⟨1801,3,90278331830,173230981441⟩, ⟨1845,2,89061692969,144363459377⟩]
  | 12 => [⟨123,0,137341480787,137341480787⟩, ⟨185,40,135619677753,1246460345162⟩, ⟨245,27,133953416752,883770867253⟩, ⟨317,20,131953903550,687374237255⟩, ⟨416,15,129204572898,545769823177⟩, ⟨563,11,125122233446,430603416984⟩, ⟨775,8,119234777908,341402911390⟩, ⟨1042,6,111819916454,278446016566⟩, ⟨1427,4,101128075030,212212141771⟩, ⟨1819,3,90241836489,173554886545⟩, ⟨1845,2,89519790055,145061823426⟩]
  | 13 => [⟨102,0,138601964775,138601964775⟩, ⟨147,49,137351187822,1499308313518⟩, ⟨186,34,136267181131,1081298656104⟩, ⟨227,27,135127584352,885593755654⟩, ⟨274,22,133821217313,745312171707⟩, ⟨335,18,132125719667,632436500535⟩, ⟨427,14,129568575676,518699183018⟩, ⟨556,11,125983015079,431728492276⟩, ⟨758,8,120368416316,342728763369⟩, ⟨1022,6,113030524864,279800785154⟩, ⟨1410,4,102246048032,213426221559⟩, ⟨1810,3,91128030679,174513160824⟩, ⟨1849,2,90044023987,145634110751⟩]
  | 14 => [⟨81,0,139863457883,139863457883⟩, ⟨111,62,139028885781,1863811230609⟩, ⟨133,45,138416866239,1390275019743⟩, ⟨152,38,137888303908,1195012966867⟩, ⟨171,33,137359741576,1055389054146⟩, ⟨192,29,136775541105,943528573364⟩, ⟨215,26,136135702493,859431524518⟩, ⟨243,23,135356768531,775195380322⟩, ⟨280,20,134327462938,690708864496⟩, ⟨321,18,133186881065,633930142467⟩, ⟨385,15,131406460580,548692511748⟩, ⟨464,13,129208754043,490856665056⟩, ⟨597,10,125508817723,403699518502⟩, ⟨773,8,120612661389,343165222012⟩, ⟨1022,6,113685712940,280600133408⟩, ⟨1404,4,103058828170,214335108482⟩, ⟨1805,3,91903381069,175360591303⟩, ⟨1852,2,90595884775,146234024931⟩]
  | 15 => [⟨196,0,137834628768,137834628768⟩, ⟨326,25,134092711082,853692266144⟩, ⟨481,15,129631193840,561390926877⟩, ⟨688,10,123672909524,411512731549⟩, ⟨1025,6,113972707522,286676600737⟩, ⟨1445,4,101883434997,217019363807⟩, ⟨1847,3,90312274152,176664220760⟩]
  | 16 => [⟨98,0,143374432464,143374432464⟩, ⟨139,51,142194289193,1610177381518⟩, ⟨174,36,141186849816,1177410209105⟩, ⟨212,28,140093058493,946044560162⟩, ⟨255,23,138855347258,800886937915⟩, ⟨309,19,137301012219,684196674066⟩, ⟨376,16,135372485411,595916200651⟩, ⟨469,13,132695575067,506887343699⟩, ⟨611,10,128608249594,416448071619⟩, ⟨847,7,121815229794,323303105212⟩, ⟨1170,5,112518003543,256437914556⟩, ⟨1682,3,97780604655,184132551263⟩, ⟨1847,2,93031247592,150599211997⟩]
  | 17 => [⟨232,0,134345847315,134345847315⟩, ⟨402,21,129605495457,715178371987⟩, ⟨618,12,123582460156,458195532459⟩, ⟨943,7,114520022781,309710981625⟩, ⟨1423,4,101135499889,212673190657⟩, ⟨1852,3,89173082554,172826350630⟩, ⟨1859,2,88977891595,144746736979⟩]
  | 18 => [⟨133,0,139942332521,139942332521⟩, ⟨203,38,137990422933,1197598485225⟩, ⟨280,24,135843322386,805069466992⟩, ⟨370,18,133333724344,635253332798⟩, ⟨501,13,129680864971,492178359966⟩, ⟨706,9,123964558319,374924362546⟩, ⟨1017,6,115292502862,282599039014⟩, ⟨1432,4,103720467445,215258158213⟩, ⟨1837,3,92427276255,176080544331⟩, ⟨1859,2,91813818955,147582664339⟩]
  | 19 => [⟨130,0,140719350277,140719350277⟩, ⟨198,39,138815040457,1230992731225⟩, ⟨271,25,136770707856,836884612195⟩, ⟨363,18,134194288689,638276299813⟩, ⟨495,13,130497687274,494556917530⟩, ⟨702,9,124700744146,376741749708⟩, ⟨1018,6,115851304395,283878641437⟩, ⟨1441,4,104005377133,216023601828⟩, ⟨1856,3,92383486321,176397154842⟩, ⟨1860,2,92271468097,148280580445⟩]
  | 20 => [⟨108,0,142041837470,142041837470⟩, ⟨158,47,140640408326,1457983803210⟩, ⟨205,32,139323064931,1036237716767⟩, ⟨260,24,137781492873,810467481750⟩, ⟨328,19,135875549238,668418623766⟩, ⟨420,15,133296919614,553725662662⟩, ⟨567,11,129176717932,437491129501⟩, ⟨785,8,123066486867,347295149826⟩, ⟨1062,6,115302569412,283474066632⟩, ⟨1460,4,104147193430,216261524910⟩, ⟨1863,3,92851674533,176937423143⟩]
  | 21 => [⟨87,0,143337329227,143337329227⟩, ⟨121,59,142383540502,1797487504907⟩, ⟨149,42,141598067434,1319807669214⟩, ⟨176,34,140840646976,1094629372227⟩, ⟨204,29,140055173908,953580851328⟩, ⟨236,25,139157490402,840472729557⟩, ⟨279,21,137951228191,727056029081⟩, ⟨332,18,136464439884,641411412076⟩, ⟨406,15,134388546776,555177690269⟩, ⟨516,12,131302759723,467934074518⟩, ⟨690,9,126421605659,378895091755⟩, ⟨916,7,120081715897,316449982861⟩, ⟨1234,5,111160986055,251424033886⟩, ⟨1748,3,96741944738,180899773437⟩, ⟨1867,2,93403684199,149508903332⟩]
  | 22 => [⟨65,0,144661906742,144661906742⟩, ⟨86,79,144072297381,2362126562120⟩, ⟨99,60,143707301110,1828305476861⟩, ⟨109,52,143426534747,1603411620398⟩, ⟨117,47,143201921657,1462803825996⟩, ⟨124,44,143005385203,1378377380754⟩, ⟨129,42,142865002022,1322083725048⟩, ⟨135,40,142696542204,1265761992705⟩, ⟨141,38,142528082386,1209440260362⟩, ⟨147,36,142359622569,1153118528020⟩, ⟨152,35,142219239388,1124901508576⟩, ⟨157,34,142078856206,1096684489132⟩, ⟨162,33,141938473025,1068467469688⟩, ⟨167,32,141798089844,1040250450245⟩, ⟨172,31,141657706662,1012033430800⟩, ⟨178,30,141489246845,983788334721⟩, ⟨185,29,141292710391,955515162004⟩, ⟨192,28,141096173937,927241989288⟩, ⟨200,27,140871560847,898940739935⟩, ⟨209,26,140618871121,870611413947⟩, ⟨224,24,140197721577,814036991878⟩, ⟨239,23,139776572033,785539206071⟩, ⟨262,21,139130809399,728740170912⟩, ⟨293,19,138260433675,671716522663⟩, ⟨335,17,137081214952,614384031415⟩, ⟨391,15,135508923321,556658467259⟩, ⟨466,13,133403175601,498399447014⟩, ⟨602,10,129584753069,410351115695⟩, ⟨785,8,124446728633,349059818734⟩, ⟨1043,6,117202956478,285662774054⟩, ⟨1439,4,106084608518,218391153569⟩, ⟨1851,3,94517034378,178746943166⟩, ⟨1870,2,93983578289,150136850815⟩]
  | 23 => [⟨219,0,138806494916,138806494916⟩, ⟨377,23,134360060673,781625804834⟩, ⟨582,13,128590952953,494436808348⟩, ⟨875,8,120345350213,345481261226⟩, ⟨1278,5,109004128695,249714073078⟩, ⟨1811,3,94004448624,178430415254⟩, ⟨1877,2,92147077358,148431055112⟩]
  | 24 => [⟨118,0,144605023312,144605023312⟩, ⟨177,44,142944645968,1381192156536⟩, ⟨236,29,141284268625,957401946045⟩, ⟨311,21,139173619459,730155385867⟩, ⟨409,16,136415704549,586687526574⟩, ⟨550,12,132447684117,470151550636⟩, ⟨745,9,126959996286,380237896175⟩, ⟨1057,6,118179695757,287031629017⟩, ⟨1477,4,106360060429,218928015936⟩, ⟨1877,3,95103264878,179529231508⟩]
  | 25 => [⟨115,0,145414680808,145414680808⟩, ⟨171,45,143832001956,1415627508074⟩, ⟨227,30,142249323104,990112993850⟩, ⟨296,22,140299236661,762065928541⟩, ⟨385,17,137783907772,618239987861⟩, ⟨510,13,134251142477,501658733134⟩, ⟨718,9,128372621026,382731722250⟩, ⟨1042,6,119215693382,288788427532⟩, ⟨1477,4,106921670156,219970159589⟩, ⟨1877,3,95616821213,180403188288⟩]
  | 26 => [⟨93,0,146773259897,146773259897⟩, ⟨132,56,145670100084,1729694447137⟩, ⟨166,39,144708371016,1247868184142⟩, ⟨201,31,143718355800,1020588976490⟩, ⟨239,26,142643482135,878083357553⟩, ⟨291,21,141172602385,735181732530⟩, ⟨364,17,139107713504,619972247431⟩, ⟨459,14,136420529343,532426616107⟩, ⟨596,11,132545326923,443692966523⟩, ⟨813,8,126407232578,352696425015⟩, ⟨1094,6,118458824694,288175719022⟩, ⟨1501,4,106946362029,220090958248⟩, ⟨1881,3,96197625388,181056072552⟩]
  | 27 => [⟨71,0,148132896161,148132896161⟩, ⟨95,74,147453451943,2242406457505⟩, ⟨112,55,146972178955,1704031845251⟩, ⟨126,47,146575836495,1477154096785⟩, ⟨140,41,146179494034,1306896699819⟩, ⟨153,37,145811461750,1193287964531⟩, ⟨166,34,145443429465,1107989404994⟩, ⟨181,31,145018776829,1022634225105⟩, ⟨196,29,144594124192,965589220967⟩, ⟨216,26,144027920677,880092490199⟩, ⟨239,24,143376786635,822821004656⟩, ⟨265,22,142640722066,765464588585⟩, ⟨307,19,141451694684,679345033950⟩, ⟨357,17,140036185896,621309173661⟩, ⟨437,14,137771371836,534113832348⟩, ⟨565,11,134147669340,445559602600⟩, ⟨730,9,129476490341,384268072099⟩, ⟨1030,6,120983437616,290844492122⟩, ⟨1459,4,108838372219,222079075223⟩, ⟨1884,3,96806547525,181737074778⟩]
  | 28 => [⟨227,0,141927467561,141927467561⟩, ⟨398,22,137075252210,761336876237⟩, ⟨632,12,130435378573,470941718952⟩, ⟨984,7,120447192588,319075891142⟩, ⟨1493,4,106004048651,219506162111⟩, ⟨1890,3,94738963890,179865548985⟩]
  | 29 => [⟨125,0,147901571454,147901571454⟩, ⟨191,42,146028786582,1337800977906⟩, ⟨261,27,144042499596,910181765447⟩, ⟨346,20,141630579685,709141146982⟩, ⟨462,15,138339018395,563971943868⟩, ⟨631,11,133543554101,445674366115⟩, ⟨928,7,125116022177,323744720731⟩, ⟨1294,5,114730578795,256608220620⟩, ⟨1827,3,99606422177,184733007272⟩, ⟨1890,2,97818763890,154569820620⟩]
  | 30 => [⟨122,0,148741991754,148741991754⟩, ⟨185,43,146946765058,1372260224458⟩, ⟨251,28,145066051376,942944583078⟩, ⟨337,20,142615424457,712528661387⟩, ⟨454,15,139281432021,566716359719⟩, ⟨625,11,134408673845,447860954157⟩, ⟨866,8,127541219340,355506514112⟩, ⟨1261,5,116285432911,258763742144⟩, ⟨1822,3,100299366615,185786352155⟩, ⟨1891,2,98333165948,155324489641⟩]
  | 31 => [⟨100,0,150136443645,150136443645⟩, ⟨144,53,148881577349,1660425070119⟩, ⟨186,36,147683750431,1174392537973⟩, ⟨231,28,146400364446,944951643646⟩, ⟨290,22,144717702822,772150850765⟩, ⟨364,18,142607245870,655961639641⟩, ⟨473,14,139498599819,538774239419⟩, ⟨656,10,134279496815,419476382244⟩, ⟨936,7,126293984023,325931803823⟩, ⟨1297,5,115998376459,258596819174⟩, ⟨1839,3,100540705269,186099770898⟩, ⟨1895,2,98943602711,155982979797⟩]
  | 32 => [⟨77,0,151560496426,151560496426⟩, ⟨106,69,150732728684,2120249080186⟩, ⟨128,50,150104766949,1577290528907⟩, ⟨148,41,149533892644,1319826217450⟩, ⟨167,36,148991562055,1176565310665⟩, ⟨187,32,148420687750,1061819575403⟩, ⟨212,28,147707094869,946931121566⟩, ⟨241,25,146879327127,860472208106⟩, ⟨277,22,145851753378,773813488640⟩, ⟨326,19,144453111332,686783700876⟩, ⟨396,16,142455051265,599154495092⟩, ⟨500,13,139486504880,510554802990⟩, ⟨662,10,134862423011,420299575403⟩, ⟨929,7,127241251042,327047257717⟩, ⟨1285,5,117079688417,259798264613⟩, ⟨1831,3,101494819897,187125965615⟩, ⟨1898,2,99582390976,156669821455⟩]
  | 33 => [⟨213,0,146417719820,146417719820⟩, ⟨371,24,141893690882,829087960070⟩, ⟨572,14,136138438877,537001762570⟩, ⟨895,8,126889949338,355954705734⟩, ⟨1330,5,114434553209,257600025957⟩, ⟨1889,3,98428653355,184327937004⟩, ⟨1907,2,97913257654,155179446753⟩]
  | 34 => [⟨110,0,152573739439,152573739439⟩, ⟨164,48,151027552333,1525416090709⟩, ⟨218,32,149481365228,1065740390812⟩, ⟨283,24,147620214082,834814483270⟩, ⟨374,18,145014602478,660410304369⟩, ⟨496,14,141521364943,542384688636⟩, ⟨691,10,135937911506,422268857001⟩, ⟨980,7,127662947181,328094609028⟩, ⟨1342,5,117297766954,260463239702⟩, ⟨1878,3,101950428276,187849711925⟩, ⟨1907,2,101120068534,158386257633⟩]
  | 35 => [⟨106,0,153477240388,153477240388⟩, ⟨157,50,152010825759,1589672227317⟩, ⟨206,34,150601917585,1128211670644⟩, ⟨262,26,148991736815,896575665625⟩, ⟨337,20,146835244713,721899805336⟩, ⟨450,15,143586129945,574884550413⟩, ⟨623,11,138611821496,454897329839⟩, ⟨872,8,131452267716,361478091966⟩, ⟨1281,5,119692197452,263458337608⟩, ⟨1858,3,103101584878,189361268972⟩, ⟨1908,2,101663923476,159170379539⟩]
  | 36 => [⟨83,0,154938273137,154938273137⟩, ⟨116,65,153988623731,2024510181017⟩, ⟨144,46,153182860599,1476936578063⟩, ⟨171,37,152405874721,1217164299638⟩, ⟨201,31,151542557079,1043637453631⟩, ⟨234,27,150592907673,927578785315⟩, ⟨276,23,149384262975,811261121707⟩, ⟨337,19,147628850436,694396690259⟩, ⟨432,15,144895011237,576553832150⟩, ⟨566,12,141038859104,486365915834⟩, ⟨769,9,135197076394,394192368942⟩, ⟨1103,6,125585473315,298249001680⟩, ⟨1555,4,112578154178,227687173088⟩, ⟨1912,3,102304674241,188636438424⟩]
  | 37 => [⟨61,0,156371609833,156371609833⟩, ⟨80,89,155824385486,2719138432205⟩, ⟨92,68,155478770109,2113965906928⟩, ⟨101,59,155219558576,1854495162581⟩, ⟨108,54,155017949606,1710287146492⟩, ⟨114,50,154845141917,1594909213108⟩, ⟨119,48,154701135510,1537162643853⟩, ⟨123,46,154585930384,1479444875879⟩, ⟨128,44,154441923977,1421698306625⟩, ⟨133,42,154297917570,1363951737370⟩, ⟨137,41,154182712444,1335035250820⟩, ⟨141,40,154067507319,1306118764272⟩, ⟨146,38,153923500912,1248372195017⟩, ⟨151,37,153779494505,1219426907186⟩, ⟨156,36,153635488097,1190481619354⟩, ⟨161,35,153491481690,1161536331524⟩, ⟨166,34,153347475283,1132591043693⟩, ⟨171,33,153203468876,1103645755862⟩, ⟨177,32,153030661187,1074671666749⟩, ⟨187,30,152742648373,1016781091088⟩, ⟨197,29,152454635559,987691796850⟩, ⟨211,27,152051417619,929686016062⟩, ⟨230,25,151504193272,871536228868⟩, ⟨254,23,150812962518,813242435266⟩, ⟨285,21,149920122794,754747032694⟩, ⟨324,19,148796872818,696021219871⟩, ⟨390,16,146895988244,607716491025⟩, ⟨494,13,143900654976,518317313486⟩, ⟨660,10,139119642260,427132456499⟩, ⟨937,7,131141687305,332750657272⟩, ⟨1308,5,120456411897,264462819017⟩, ⟨1870,3,104270091737,190673936009⟩, ⟨1916,2,102945232791,160547795639⟩]
  | 38 => [⟨220,0,149485034371,149485034371⟩, ⟨385,24,144722039755,837521256663⟩, ⟨615,13,138082713926,513348956418⟩, ⟨943,8,128614457962,359547530265⟩, ⟨1382,5,115942005619,260275175809⟩, ⟨1920,3,100411756507,187011658621⟩]
  | 39 => [⟨116,0,155824430551,155824430551⟩, ⟨175,47,154121299143,1510853098921⟩, ⟨236,31,152360434467,1047226089640⟩, ⟨311,23,150195436914,814128019784⟩, ⟨417,17,147135573706,637868352349⟩, ⟨587,12,142228245919,488627854373⟩, ⟨865,8,134203321657,365136393960⟩, ⟨1297,5,121732935752,266066105942⟩, ⟨1883,3,104817088206,191416990320⟩, ⟨1920,2,103749022747,161482290823⟩]
  | 40 => [⟨112,0,156760758697,156760758697⟩, ⟨168,48,155137499716,1546502340651⟩, ⟨225,32,153485253968,1081061814591⟩, ⟨294,24,151485167009,847167587477⟩, ⟨390,18,148702437327,670464252678⟩, ⟨541,13,144325435431,521153413185⟩, ⟨782,9,137339624459,398220532135⟩, ⟨1143,6,126875401385,300796006502⟩, ⟨1608,4,113396554488,229343624566⟩, ⟨1921,3,104323696255,191283998814⟩]
  | 41 => [⟨89,0,158259632534,158259632534⟩, ⟨127,61,157157222354,1926815669518⟩, ⟨160,43,156199866145,1403664017425⟩, ⟨195,34,155184488347,1141551491685⟩, ⟨235,28,154024056579,966326294622⟩, ⟨287,23,152515495280,819763762244⟩, ⟨356,19,150513750479,701718840580⟩, ⟨459,15,147525638674,582687551911⟩, ⟨630,11,142564792864,461683529238⟩, ⟨884,8,135196051133,367282404860⟩, ⟨1306,5,122953495974,268007467053⟩, ⟨1898,3,105779105798,192811488446⟩, ⟨1925,2,104995814354,163017402786⟩]
  | 42 => [⟨66,0,159759611599,159759611599⟩, ⟨88,84,159120845539,2598045802158⟩, ⟨103,63,158685323226,1987879040690⟩, ⟨116,53,158307870554,1697153378897⟩, ⟨128,47,157959452703,1522596035573⟩, ⟨139,43,157640069673,1406137368895⟩, ⟨151,39,157291651822,1289649667395⟩, ⟨163,36,156943233971,1202196786808⟩, ⟨175,34,156594816120,1143778727133⟩, ⟨191,31,156130258985,1056209707261⟩, ⟨208,29,155636667030,997646473482⟩, ⟨232,26,154939831328,909845175044⟩, ⟨265,23,153981682238,821782563217⟩, ⟨312,20,152617045655,733313463898⟩, ⟨379,17,150671712654,644263668161⟩, ⟨478,14,147797265384,554284758154⟩, ⟨629,11,143413007426,462796037460⟩, ⟨871,8,136386580765,368665148062⟩, ⟨1289,5,124250025624,269424130185⟩, ⟨1886,3,106916237539,194020700276⟩, ⟨1929,2,105667740240,163737382065⟩]
  | 43 => [⟨226,0,152512575743,152512575743⟩, ⟨404,23,147332744855,816636735957⟩, ⟨642,13,140406903556,518709159396⟩, ⟨979,8,130600145077,363401533287⟩, ⟨1424,5,117650567858,263151435489⟩, ⟨1932,3,102867679707,190168200286⟩]
  | 44 => [⟨122,0,159010205949,159010205949⟩, ⟨188,45,157089594497,1466597403174⟩, ⟨259,29,155023482176,998928514435⟩, ⟨351,21,152346266212,763449910261⟩, ⟨488,15,148359542439,584862145332⟩, ⟨718,10,141666502528,432668237790⟩, ⟨1039,7,132325346826,336026561509⟩, ⟨1566,4,116989555378,233390249483⟩, ⟨1932,3,106338891867,193639412446⟩]
  | 45 => [⟨117,0,160009454240,160009454240⟩, ⟨179,47,158197795205,1531552224571⟩, ⟨246,30,156240034636,1032849244870⟩, ⟨330,22,153785528847,796632283019⟩, ⟨454,16,150162210778,617687122903⟩, ⟨657,11,144230488455,465653865541⟩, ⟨997,7,134295584073,338837733128⟩, ⟨1405,5,122373698814,268475233853⟩, ⟨1933,3,106945376713,194606297737⟩]
  | 46 => [⟨95,0,161517821498,161517821498⟩, ⟨138,58,160260315148,1856431669987⟩, ⟨177,40,159119786134,1328893134299⟩, ⟨221,31,157833035451,1064407380279⟩, ⟨275,25,156253841431,887362184034⟩, ⟨348,20,154119005070,739005679153⟩, ⟨466,15,150668173693,589333179255⟩, ⟨651,11,145257971958,466945642704⟩, ⟨918,8,137449734859,371404404492⟩, ⟨1351,5,124786938365,271008606886⟩, ⟨1937,3,107649758815,195382759928⟩]
  | 47 => [⟨72,0,163056514291,163056514291⟩, ⟨98,78,162295536920,2445227648155⟩, ⟨117,57,161739438073,1830035980899⟩, ⟨134,48,161241875946,1566123175168⟩, ⟨152,41,160715045459,1360717821878⟩, ⟨171,36,160156468111,1213817442528⟩, ⟨193,32,159515042682,1096102575497⟩, ⟨217,29,158812602033,1007595053646⟩, ⟨252,25,157788209419,889497219431⟩, ⟨295,22,156529669921,800433598731⟩, ⟨365,18,154480884693,681311371902⟩, ⟨461,15,151671122095,590696528102⟩, ⟨632,11,146666232466,468618196871⟩, ⟨893,8,139027190402,373174073606⟩, ⟨1327,5,126324721988,272666523991⟩, ⟨1934,3,108558827225,196363908427⟩, ⟨1941,2,108353948702,166890669503⟩]
  | 48 => [⟨231,0,155494062953,155494062953⟩, ⟨416,23,150067326045,824742725378⟩, ⟨687,12,142117889819,494122445993⟩, ⟨1086,7,130413738326,335749729428⟩, ⟨1641,4,114133527603,231468379661⟩, ⟨1943,3,105274746272,193275885316⟩]
  | 49 => [⟨127,0,162153463827,162153463827⟩, ⟨199,43,160041436490,1421391096112⟩, ⟨282,27,157606738309,949616989700⟩, ⟨395,19,154292028739,711632576014⟩, ⟨573,13,149070627822,530408897010⟩, ⟨839,9,141267860160,405271277291⟩, ⟨1220,6,130091715502,306093993589⟩, ⟨1691,4,116275536672,233610388730⟩, ⟨1943,2,99206617414,157874043443⟩]
  | 50 => [⟨122,0,163187649787,163187649787⟩, ⟨190,45,161184788225,1486607880550⟩, ⟨264,29,159005203585,1013166751973⟩, ⟨360,21,156177634321,774708410740⟩, ⟨504,15,151936280425,593743977867⟩, ⟨745,10,144837903420,439376368382⟩, ⟨1078,7,135029772537,341206698010⟩, ⟨1619,4,119095241582,236910627567⟩, ⟨1944,3,109522741471,197884280960⟩]
  | 51 => [⟨99,0,164764883293,164764883293⟩, ⟨146,56,163379423253,1814140322030⟩, ⟨192,38,162023441087,1282182622400⟩, ⟨245,29,160461113807,1015319436388⟩, ⟨319,22,158279751191,806792961425⟩, ⟨425,17,155155096633,656278940905⟩, ⟨604,12,149878557331,503613035641⟩, ⟨902,8,141094151120,376917136660⟩, ⟨1363,5,127504851578,274894217541⟩, ⟨1949,3,110230817887,198664437465⟩]
  | 52 => [⟨76,0,166343222028,166343222028⟩, ⟨106,74,165458165031,2348598756800⟩, ⟨130,53,164750119434,1728350813539⟩, ⟨153,43,164071575737,1432653270954⟩, ⟨176,37,163393032039,1254963327924⟩, ⟨203,32,162596480742,1106657277183⟩, ⟨240,27,161504910446,958056207443⟩, ⟨289,23,160059317352,838603014794⟩, ⟨359,19,157994184359,718530282246⟩, ⟨469,15,154748975372,597277473704⟩, ⟨653,11,149320625792,473841524569⟩, ⟨926,8,141266607123,377281806234⟩, ⟨1372,5,128108759772,275618259216⟩, ⟨1953,3,110968155937,199473855604⟩]
  | 53 => [⟨214,0,159976266251,159976266251⟩, ⟨377,26,155152887741,924526146918⟩, ⟨610,14,148258119688,562536028476⟩, ⟨978,8,137368528943,374098762536⟩, ⟨1458,5,123164714927,271121110923⟩, ⟨1958,3,108369075328,197142912926⟩]
  | 54 => [⟨108,0,166862701846,166862701846⟩, ⟨163,52,165235181490,1703981699844⟩, ⟨221,34,163518887296,1169622380066⟩, ⟨295,25,161329132636,901111112614⟩, ⟨395,19,158370004716,720604309500⟩, ⟨547,14,153872130278,568150039066⟩, ⟨779,10,147006953503,442919745495⟩, ⟨1191,6,134815346473,312363021668⟩, ⟨1695,4,119901341757,238266458554⟩, ⟨1958,3,112118835328,200892672926⟩]
  | 55 => [⟨103,0,167935724493,167935724493⟩, ⟨154,55,166420442447,1800548139889⟩, ⟨204,37,164934871813,1264257141001⟩, ⟨269,27,163003629988,965211772369⟩, ⟨353,21,160507871323,784447537619⟩, ⟨492,15,156377984961,602049175173⟩, ⟨699,11,150227722536,477053262025⟩, ⟨1054,7,139680171034,347660059800⟩, ⟨1623,4,122774377219,241620027943⟩, ⟨1960,3,112761631145,201895869188⟩]
  | 56 => [⟨80,0,169554604849,169554604849⟩, ⟨113,71,168573335350,2279789531124⟩, ⟨141,50,167740743047,1654512711902⟩, ⟨169,40,166908150745,1356325725829⟩, ⟨199,34,166016087563,1177021026384⟩, ⟨240,28,164796934549,997389237108⟩, ⟨297,23,163102014505,847017120178⟩, ⟨374,19,160812385672,725785733837⟩, ⟨491,15,157333339265,603364929922⟩, ⟨684,11,151594399466,478684232614⟩, ⟨1032,7,141246466562,349394542202⟩, ⟨1458,5,128579169388,277256366274⟩, ⟨1964,3,113533037063,202739355195⟩]
  | 57 => [⟨57,0,171174590433,171174590433⟩, ⟨74,101,170668679510,3176374752925⟩, ⟨85,78,170341325383,2491579679110⟩, ⟨93,68,170103249655,2193746942648⟩, ⟨100,62,169894933392,2014981829944⟩, ⟨105,58,169746136062,1895795168321⟩, ⟨110,55,169597338731,1806367972769⟩, ⟨115,52,169448541401,1716940777219⟩, ⟨119,50,169329503537,1657302807208⟩, ⟨124,48,169180706206,1597635077730⟩, ⟨129,46,169031908876,1537967348254⟩, ⟨134,44,168883111546,1478299618777⟩, ⟨138,43,168764073681,1448421114838⟩, ⟨142,42,168645035817,1418542610901⟩, ⟨148,40,168466479021,1358845121958⟩, ⟨153,39,168317681690,1328936858554⟩, ⟨160,37,168109365428,1269209610145⟩, ⟨167,36,167901049165,1239241827808⟩, ⟨177,34,167603454505,1179425301002⟩, ⟨189,32,167246340912,1119549255262⟩, ⟨204,30,166799948921,1059583931124⟩, ⟨222,28,166264278531,999529328587⟩, ⟨245,26,165579810812,939325928721⟩, ⟨280,23,164538229499,849005949188⟩, ⟨332,20,162990737263,758180058732⟩, ⟨408,17,160729017842,666639941091⟩, ⟨544,13,156681730456,543554789411⟩, ⟨748,10,150610799377,448205460112⟩, ⟨1068,7,141087770233,349404032747⟩, ⟨1624,4,124541507096,243579371390⟩, ⟨1969,3,114274491301,203552889522⟩]
  | 58 => [⟨217,0,162887170524,162887170524⟩, ⟨390,25,157727476891,903347944077⟩, ⟨629,14,150599345225,568146806850⟩, ⟨1006,8,139355388580,377953938080⟩, ⟨1493,5,124830701879,273954795317⟩, ⟨1969,3,110634088184,200108544247⟩]
  | 59 => [⟨111,0,169943055385,169943055385⟩, ⟨170,51,168183391083,1689249144142⟩, ⟨234,33,166274602687,1150493619373⟩, ⟨316,24,163828967554,879624616053⟩, ⟨444,17,160011390762,667033308449⟩, ⟨645,12,154016602206,511914426456⟩, ⟨964,8,144502485045,383101034545⟩, ⟨1439,5,130335696168,279459789606⟩, ⟨1969,3,114528542264,204002998327⟩]
  | 60 => [⟨106,0,171053058850,171053058850⟩, ⟨160,54,169436031432,1786463448563⟩, ⟨215,36,167789059063,1245807337150⟩, ⟨287,26,165633022507,944201778903⟩, ⟨394,19,162428912625,731383003838⟩, ⟨554,14,157637720278,576867050646⟩, ⟨841,9,149043519005,418548088527⟩, ⟨1254,6,136676253759,316345966774⟩, ⟨1757,4,121613942818,241393751495⟩, ⟨1970,2,105226561922,165116466261⟩]
  | 61 => [⟨83,0,172713412054,172713412054⟩, ⟨118,70,171664497793,2269493018372⟩, ⟨149,49,170735459449,1639215423854⟩, ⟨180,39,169806421104,1338596596855⟩, ⟨218,32,168667599907,1127674923600⟩, ⟨269,26,167139181985,946332632486⟩, ⟨341,21,164981415506,794329971680⟩, ⟨458,16,161475044979,640978706826⟩, ⟨638,12,156080628783,515708375168⟩, ⟨948,8,146790245335,386542076259⟩, ⟨1427,5,132435104459,282279998787⟩, ⟨1975,3,116012104040,205919040637⟩]
  | 62 => [⟨60,0,174374870486,174374870486⟩, ⟨79,97,173805003380,3083126542869⟩, ⟨92,74,173415094308,2392897505877⟩, ⟨102,63,173115164252,2062674514642⟩, ⟨111,57,172845227202,1882446544221⟩, ⟨119,52,172605283158,1732241572369⟩, ⟨127,49,172365339113,1642022611639⟩, ⟨134,46,172155388074,1551833643914⟩, ⟨143,43,171885451024,1461584690179⟩, ⟨151,41,171645506980,1401358735012⟩, ⟨162,38,171315583918,1311049795264⟩, ⟨173,36,170985660857,1250733861080⟩, ⟨189,33,170505772768,1160274956306⟩, ⟨210,30,169875919652,1069666086505⟩, ⟨237,27,169066108501,978877258668⟩, ⟨274,24,167956367296,887788500778⟩, ⟨325,21,166426724012,796279840809⟩, ⟨412,17,163817332528,673698427078⟩, ⟨559,13,159408360710,549317433013⟩, ⟨773,10,152989857520,452919913138⟩, ⟨1103,7,143092165685,353043204618⟩, ⟨1667,4,126176110548,246148132795⟩, ⟨1979,3,116818292813,206797309499⟩]
  | 63 => [⟨219,0,165733164279,165733164279⟩, ⟨396,25,160412834882,911871789276⟩, ⟨641,14,153048537129,573865551590⟩, ⟨1026,8,141476069231,381942934638⟩, ⟨1520,5,126627240292,276919031171⟩, ⟨1978,3,112860512248,203035586776⟩]
  | 64 => [⟨113,0,172962173286,172962173286⟩, ⟨174,51,171128613437,1704104880401⟩, ⟨240,33,169144761797,1161070581597⟩, ⟨326,24,166559742994,887960339213⟩, ⟨459,17,162561981357,673554070345⟩, ⟨667,12,156309842856,517010140966⟩, ⟨994,8,146480759733,386947625140⟩, ⟨1476,5,131992631092,282284421971⟩, ⟨1978,3,116903335288,207078409816⟩]
  | 65 => [⟨108,0,174110196421,174110196421⟩, ⟨165,53,172390022396,1771850080239⟩, ⟨224,35,170609491388,1226856699397⟩, ⟨304,25,168195212056,922657503491⟩, ⟨425,18,164543614565,707756464399⟩, ⟨610,13,158960593608,551280985155⟩, ⟨896,9,150329544994,421935969911⟩, ⟨1416,5,134636729333,285529187620⟩, ⟨1980,3,117616060038,208151535011⟩]
  | 66 => [⟨85,0,175812965219,175812965219⟩, ⟨122,69,174695472040,2258669238448⟩, ⟨155,48,173698788935,1623419669914⟩, ⟨192,37,172581295756,1290074474844⟩, ⟨237,30,171222182430,1077297733042⟩, ⟨300,24,169319423773,894179864263⟩, ⟨392,19,166540792085,740388640806⟩, ⟨545,14,161919806777,584755063730⟩, ⟨788,10,154580594817,456605778355⟩, ⟨1226,6,141351891778,322567001901⟩, ⟨1760,4,125223746977,246033820392⟩, ⟨1985,3,118428180347,209035735409⟩]
  | 67 => [⟨61,0,177547065791,177547065791⟩, ⟨82,96,176912308345,3078660633151⟩, ⟨96,72,176489136715,2352800380320⟩, ⟨108,61,176126418174,2019945666228⟩, ⟨119,54,175793926179,1808027358883⟩, ⟨130,49,175461434183,1656562141636⟩, ⟨141,45,175128942187,1535323469440⟩, ⟨153,41,174739656934,1414028003987⟩, ⟨167,38,174343052016,1322951763919⟩, ⟨183,35,173859427295,1231788504047⟩, ⟨202,32,173285122939,1140534564541⟩, ⟨227,29,172529459313,1049099265765⟩, ⟨266,25,171350624056,927014250308⟩, ⟨317,22,169809070259,834793061361⟩, ⟨399,18,167330493565,711408304467⟩, ⟨534,14,163249909983,586421540684⟩, ⟨766,10,156237351531,458502802032⟩, ⟨1114,7,145718513854,357304329205⟩, ⟨1693,4,128217344270,249123524471⟩, ⟨1990,3,119240060390,209919695541⟩]
  | 68 => [⟨218,0,168567924409,168567924409⟩, ⟨393,26,163266842318,950856181584⟩, ⟨645,14,155633284106,579719851403⟩, ⟨1040,8,143667984529,386003165842⟩, ⟨1542,5,128461451902,279920940223⟩, ⟨1987,3,114981557441,205857250434⟩]
  | 69 => [⟨113,0,175943486623,175943486623⟩, ⟨175,51,174065388968,1718952169836⟩, ⟨243,33,172005539927,1171638162842⟩, ⟨339,23,169097517751,865811164025⟩, ⟨475,17,164977819669,679940079959⟩, ⟨720,11,157556304741,490767179046⟩, ⟨1113,7,145651588959,357694872608⟩, ⟨1710,4,127567326054,248734916711⟩, ⟨1987,3,119176470401,210052163394⟩]
  | 70 => [⟨108,0,177130699936,177130699936⟩, ⟨165,54,175397214160,1817646896029⟩, ⟨227,35,173511668229,1237932758330⟩, ⟨310,25,170987469644,931288248287⟩, ⟨435,18,167185965751,714602526374⟩, ⟨626,13,161377267802,556733672697⟩, ⟨976,8,150733056901,394029306067⟩, ⟨1484,5,135283745079,287343900808⟩, ⟨1989,3,119925669351,211161762789⟩]
  | 71 => [⟨85,0,178876862623,178876862623⟩, ⟨123,69,177720292425,2277808283527⟩, ⟨157,48,176685466458,1637616242877⟩, ⟨195,37,175528896260,1301663036416⟩, ⟨242,30,174098401542,1087180136804⟩, ⟨307,24,172120057782,902585445992⟩, ⟨402,19,169228632287,747513731286⟩, ⟨560,14,164419735148,590524544937⟩, ⟨810,10,156810720687,461171299108⟩, ⟨1256,6,143236238890,325852585943⟩, ⟨1794,4,126861639771,248605871140⟩, ⟨1994,3,120774428202,212082601729⟩]
  | 72 => [⟨62,0,180624130538,180624130538⟩, ⟨83,96,179984468763,3104152584448⟩, ⟨98,72,179527567495,2372653654259⟩, ⟨110,61,179162046480,2037227203321⟩, ⟨121,54,178826985550,1823671550623⟩, ⟨132,49,178491924620,1671036067001⟩, ⟨144,45,178126403606,1548830207833⟩, ⟨157,41,177730422507,1426593888581⟩, ⟨171,38,177303981323,1334787193782⟩, ⟨191,34,176694779633,1212337653938⟩, ⟨214,31,175994197688,1120256818378⟩, ⟨249,27,174928094729,997350377266⟩, ⟨300,23,173374630418,873956574801⟩, ⟨378,19,170998743824,749740350054⟩, ⟨503,15,167191233257,624092501333⟩, ⟨712,11,160825075588,495886005511⟩, ⟨1089,7,149341623717,362562215486⟩, ⟨1696,4,130852352402,252692690556⟩, ⟨1999,3,121622946787,213003200403⟩]
  | 73 => [⟨216,0,171324735015,171324735015⟩, ⟨392,26,165952258076,959613624039⟩, ⟨648,14,158137746165,585493866299⟩, ⟨1050,8,145866520429,390070017649⟩, ⟨1559,5,130329072919,282956258681⟩, ⟨1996,3,116989456883,208565768341⟩]
  | 74 => [⟨112,0,178850150398,178850150398⟩, ⟨173,52,176988098732,1764310830657⟩, ⟨239,34,174973419880,1212838283062⟩, ⟨331,24,172165079662,904775571320⟩, ⟨473,17,167830467586,686762899177⟩, ⟨693,12,161114871413,527420117242⟩, ⟨1035,8,150675171907,394878669127⟩, ⟨1531,5,135534555079,288161740841⟩, ⟨1996,3,121340226803,212916538261⟩]
  | 75 => [⟨107,0,180077615782,180077615782⟩, ⟨163,55,178361463826,1863867848699⟩, ⟨223,36,176522729588,1279763272414⟩, ⟨303,26,174071083937,970855920422⟩, ⟨421,19,170454906603,752720748650⟩, ⟨621,13,164325792476,562718210719⟩, ⟨925,9,155009539003,430819674710⟩, ⟨1465,5,138460930861,291688784032⟩, ⟨1998,3,122126841713,214063553616⟩]
  | 76 => [⟨84,0,181868138144,181868138144⟩, ⟨121,71,180733363043,2358274773500⟩, ⟨154,49,179721266331,1682531535519⟩, ⟨192,38,178555821632,1344000520186⟩, ⟨237,31,177175689752,1127933206994⟩, ⟨299,25,175274174718,942014107978⟩, ⟨400,19,172176545387,754898894664⟩, ⟨564,14,167146731425,596521094051⟩, ⟨822,10,159233975314,465929948618⟩, ⟨1278,6,145248638931,329266222914⟩, ⟨1822,4,128564377984,251242767306⟩, ⟨2003,3,123013180867,215021972859⟩]
  | 77 => [⟨61,0,183659765734,183659765734⟩, ⟨81,98,183045893253,3191021047870⟩, ⟨95,74,182616182517,2453944360493⟩, ⟨107,63,182247859029,2115946172711⟩, ⟨118,56,181910229164,1900753174659⟩, ⟨128,51,181603292924,1746978118286⟩, ⟨139,47,181265663060,1623865992315⟩, ⟨151,43,180897339571,1500723172719⟩, ⟨166,39,180436935211,1377488272253⟩, ⟨183,36,179915143603,1284885608565⟩, ⟨206,32,179209190250,1161405159105⟩, ⟨235,29,178319075153,1068434171928⟩, ⟨278,25,176999249320,944339849988⟩, ⟨343,21,175004163758,819570268319⟩, ⟨444,17,171904107732,693695716186⟩, ⟨609,13,166839659767,565856772115⟩, ⟨893,9,158122670544,434365286785⟩, ⟨1319,6,145047186708,329208930869⟩, ⟨1842,4,128994421342,251768917449⟩, ⟨2008,2,113075310914,174462558968⟩]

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
    (hh : 117540*y*p*min (6*(720*n)+3*κ*f) (12*(720*n)+κ*f) ≤ ε^2*f*(q*6*f)) :
    117540*(y:ℚ)*(p/q)*min (density f n+κ/2) (2*density f n+κ/6) ≤ (ε:ℚ)^2*f := by
  have hf' : (0:ℚ) < f := by exact_mod_cast hf
  have hq' : (0:ℚ) < q := by exact_mod_cast hq
  rcases le_total (6*(720*n)+3*κ*f) (12*(720*n)+κ*f) with ha|ha
  · rw [min_eq_left ha] at hh
    have he : 117540*(y:ℚ)*p*(6*(720*n)+3*κ*f) ≤ (ε:ℚ)^2*f*(q*6*f) := by exact_mod_cast hh
    refine le_trans (mul_le_mul_of_nonneg_left (min_le_left _ _) (by positivity)) ?_
    rw [density_eq,Nat.cast_mul,Nat.cast_ofNat]
    field_simp
    linarith only [he]
  rw [min_eq_right ha] at hh
  have he : 117540*(y:ℚ)*p*(12*(720*n)+κ*f) ≤ (ε:ℚ)^2*f*(q*6*f) := by exact_mod_cast hh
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
    117540*y*p*min (6*(720*n)+3*κ*f) (12*(720*n)+κ*f) ≤ ε^2*f*(q*6*f) ∧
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
  D.hi ≤ 256 ∧ 0 < D.eps ∧
    startGateI D.lo u r t z n D.hi D.lo D.left f κ D.eps p q D.first ∧
    startGateI D.hi u r t z n D.hi D.lo D.right f κ D.eps p q D.last

instance : Decidable (startWindowI D u r t z n f) := by
  unfold startWindowI;dsimp only;infer_instance

theorem startWindowI.sound (h : startWindowI D u r t z n f) (hu : 3 ≤ u) (hl : D.lo ≤ b) (hv : b ≤ D.hi) :
    Licensed 144500 63000 b u r t z n f freshSum := by
  obtain ⟨ha,hb,h₁,h₂⟩ := h
  exact Licensed.between h₁.1 h₁.sound h₂.sound (by positivity) (by positivity) hu ha hl hv

private theorem cheapMixedChain (l : ℕ) (hi : l*46246 < 14739123683308933804) : l*46246 < 14739123683308933804 := hi

def openingLight (l u r t z : ℕ) :=
  0 < l ∧ 0 < u ∧
    (if z*l ≤ 7619 ∧ z*u ≤ 3284 then occI 7619 3284 l u r t z
     else occI 7619 3284 l u 0 0 0)*46246 < 14739123683308933804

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
  if b ≤ 229 ∧ 15 ≤ u ∧ u ≤ 98 then Trace.fresh (vRate u) false else 7696000000

theorem peak_pos (b u : ℕ) : 0 < (peakFee b u:ℚ) := by
  unfold peakFee
  split
  · unfold Trace.fresh Trace.cash
    positivity
  norm_num

def firstFee (b u n : ℕ) :=
  Licensed 144500 63000 b u 0 0 0 n (117540^2) freshSum ∨
    ((occupancy 7619 3284 b u 0 0 0 7619:ℚ) < tinySum ∧
      Licensed 144500 63000 b u 0 0 0 n (peakFee b u) freshSum)

end Aster71.Tests
end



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
def price7110 (b u : ℕ) := (1908*max u (3*b-657) + 150*b)*1000000000000
def screenPrice (b u : ℕ) := price7110 b u
def initialBound (b u : ℕ) := ∃ n, 0 < n ∧ n ≤ price7110 b u ∧ firstFee b u n

def screenI (u : ℕ) (D : Window) :=
  if openingLight D.lo u 0 0 0 then
    (D.hi ≤ 229 ∨ 229 < D.lo) ∧
      startWindowI D u 0 0 0 (screenPrice D.lo u) (peakFee D.lo u)
  else startWindowI D u 0 0 0 (screenPrice D.lo u) (117540^2)

instance : Decidable (screenI u D) := by unfold screenI;infer_instance

theorem screenI.sound (h : screenI u D) (hu : 3≤u) (hl : D.lo≤b) (hv : b≤D.hi) :
    initialBound b u := by
  refine ⟨screenPrice D.lo u, ?_, ?_, ?_⟩
  · unfold screenPrice price7110
    have : 0 < max u (3*D.lo-657) := by omega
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

end Aster71.Tests
end
