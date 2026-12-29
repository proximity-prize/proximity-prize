import ProximityPrize.SubmissionLower.TowerReserve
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
theorem firstRank : ∀ {K₀ I : Type} [Field K₀] [Fintype I] (pin msg : I → K₀),
    Fintype.card I = 262144 →
      15149809123518020590 ≤ finrank K₀ (vault pin msg 5656 7619 3284 3284 132078 (5656*178324)) :=
  @Aster71.Bevel.Tilt.Mix.towerSmall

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


def freshSum : ℚ := 40066869804529232197931174/46246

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
  two : ∀ {K₀ I : Type} [Field K₀] [Fintype I] (pin msg : I → K₀),
    Fintype.card I = 262144 →
      40066869804529232197931174 ≤ finrank K₀ (vault pin msg 107381 144500 63000 63000 132078 (107381*178324))

theorem firstRow (hf : F ∈ physical k 7619 3284 3284 132078 n)
    (hn : n ≤ 5656*178324) : ShortEq k (toE F) := by
  refine ⟨F,10903,5656*178324+50*7619,⟨?_,?_⟩,by decide,rfl⟩
  · intro x hx
    obtain ⟨he,ht⟩ := phys_mem.mp hf x hx
    have hd := (entry.mp he).1
    omega
  intro x hx
  obtain ⟨hd,hw,_⟩ := entry.mp (phys_mem.mp hf x hx).1
  exact Nat.add_le_add hd hw
theorem firstShort (ρ : K →+* k) (fam : Family)
    (hdeg : ∀ {z}, z ∈ fam.labels → (fam.g z).natDegree ≤ 132078) (j : ℕ) :
    firstTier E ρ fam 5656 7619 3284 j ≤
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
def tinySum : ℚ := 15149809123518020590/46246

def early_supply (h : OpeningSurplus) (ρ : K →+* k) (fam : Family)
    (hdeg : ∀ {z}, z ∈ fam.labels → (fam.g z).natDegree ≤ 132078) :
    Supply fam.labels (fieldJet E ρ fam) 144500 63000 144500 (fun _ _ => True) freshSum where
  spaces := firstTier E ρ fam 107381 144500 63000
  proper := fun j _ => firstStage ρ fam hdeg 107381 144500 63000 j
  rows := fun _ _ _ _ => Submodule.subset_span trivial
  lower := by
    have hr := (h.two (grid ρ) (word ρ fam) IRSProfile.card_index).trans
      (firstBill (E:=E) ρ fam hdeg 107381 144500 63000)
    apply le_of_mul_le_mul_left _ (by decide : (0:ℚ)<46246)
    unfold freshSum
    rw [mul_div_cancel₀ _ (by decide : (46246:ℚ) ≠ 0)]
    exact_mod_cast hr

def tiny_supply (ρ : K →+* k) (fam : Family)
    (hdeg : ∀ {z}, z ∈ fam.labels → (fam.g z).natDegree ≤ 132078) :
    Supply fam.labels (fieldJet E ρ fam) 7619 3284 7619
      (brief k fam.labels (fieldJet E ρ fam) 7619) tinySum where
  spaces := firstTier E ρ fam 5656 7619 3284
  proper := fun j _ => firstStage ρ fam hdeg 5656 7619 3284 j
  rows := fun j _ => firstShort ρ fam hdeg j
  lower := by
    have hr := (ShortCut.firstRank (grid ρ) (word ρ fam) IRSProfile.card_index).trans
      (firstBill (E:=E) ρ fam hdeg 5656 7619 3284)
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
theorem launch_surplus : Contact.OpeningSurplus :=
  ⟨@Aster71.Bevel.Tilt.Stair.towerLarge⟩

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

def startBudget := 866385629125313155687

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
  | 2 => [⟨229,0,71962819875,71962819875⟩,
      ⟨370,18,69472202091,387423408539⟩,
      ⟨520,11,66822608704,261126123756⟩,
      ⟨719,7,63307481478,186955172875⟩,
      ⟨947,5,59280099529,147599879098⟩,
      ⟨1156,4,55588332743,126244156398⟩,
      ⟨1394,3,51384311236,104376178978⟩,
      ⟨1718,2,45661189520,80989101348⟩]
  | 3 => [⟨220,0,74666173051,74666173051⟩,
      ⟨356,19,72236864255,411625593087⟩,
      ⟨497,12,69718242636,284069018740⟩,
      ⟨674,8,66556568688,209457086091⟩,
      ⟨867,6,63109093706,170284481758⟩,
      ⟨1136,4,58304063808,129754322510⟩,
      ⟨1409,3,53427583652,107015277678⟩,
      ⟨1743,2,47461487050,83186616401⟩]
  | 4 => [⟨171,0,76489857280,76489857280⟩,
      ⟨264,25,74828638765,521392755649⟩,
      ⟨358,16,73149557686,358950592492⟩,
      ⟨460,12,71327576089,285678352193⟩,
      ⟨588,9,69041167810,229804249888⟩,
      ⟨738,7,66361783109,191399735837⟩,
      ⟨949,5,62592781963,151905605340⟩,
      ⟨1159,4,58841643381,130291902083⟩,
      ⟨1407,3,54411727341,107999421367⟩,
      ⟨1743,2,48409905610,84135034961⟩]
  | 5 => [⟨229,0,76562706158,76562706158⟩,
      ⟨373,19,73964193873,416823453650⟩,
      ⟨540,11,70950641432,269448107619⟩,
      ⟨717,8,67756636749,212118430339⟩,
      ⟨911,6,64255863254,172527208447⟩,
      ⟨1183,4,59347562272,131528459067⟩,
      ⟨1456,3,54421216066,108556888663⟩,
      ⟨1769,2,48773060892,84863509290⟩]
  | 6 => [⟨105,0,81286563959,81286563959⟩,
      ⟨147,43,80528664542,856473305089⟩,
      ⟨179,31,79951217368,639353167530⟩,
      ⟨210,25,79391815418,530522420387⟩,
      ⟨242,21,78814368243,457764076417⟩,
      ⟨279,18,78146694948,402960730526⟩,
      ⟨317,16,77460976428,366184563608⟩,
      ⟨362,14,76648941340,329282080123⟩,
      ⟨421,12,75584273112,292126963497⟩,
      ⟨501,10,74140655176,254592897164⟩,
      ⟨616,8,72065454393,216427247983⟩,
      ⟨731,7,69990253610,196306823002⟩,
      ⟨856,6,67734600585,176005945778⟩,
      ⟨1002,5,65099997852,155326118846⟩,
      ⟨1185,4,61797721824,133978618619⟩,
      ⟨1429,3,57394687119,111530359716⟩,
      ⟨1769,2,51259310892,87349759290⟩]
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
    (hh : 117532*y*p*min (6*(720*n)+3*κ*f) (12*(720*n)+κ*f) ≤ ε^2*f*(q*6*f)) :
    117532*(y:ℚ)*(p/q)*min (density f n+κ/2) (2*density f n+κ/6) ≤ (ε:ℚ)^2*f := by
  have hf' : (0:ℚ) < f := by exact_mod_cast hf
  have hq' : (0:ℚ) < q := by exact_mod_cast hq
  rcases le_total (6*(720*n)+3*κ*f) (12*(720*n)+κ*f) with ha|ha
  · rw [min_eq_left ha] at hh
    have he : 117532*(y:ℚ)*p*(6*(720*n)+3*κ*f) ≤ (ε:ℚ)^2*f*(q*6*f) := by exact_mod_cast hh
    refine le_trans (mul_le_mul_of_nonneg_left (min_le_left _ _) (by positivity)) ?_
    rw [density_eq,Nat.cast_mul,Nat.cast_ofNat]
    field_simp
    linarith only [he]
  rw [min_eq_right ha] at hh
  have he : 117532*(y:ℚ)*p*(12*(720*n)+κ*f) ≤ (ε:ℚ)^2*f*(q*6*f) := by exact_mod_cast hh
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
    117532*y*p*min (6*(720*n)+3*κ*f) (12*(720*n)+κ*f) ≤ ε^2*f*(q*6*f) ∧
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

private theorem cheapMixedChain (l : ℕ) (hi : l*46246 < 15149809123518020590) : l*46246 < 15149809123518020590 := hi

def openingLight (l u r t z : ℕ) :=
  0 < l ∧ 0 < u ∧
    (if z*l ≤ 7619 ∧ z*u ≤ 3284 then occI 7619 3284 l u r t z
     else occI 7619 3284 l u 0 0 0)*46246 < 15149809123518020590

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
  if b ≤ 229 ∧ 15 ≤ u ∧ u ≤ 98 then Trace.fresh (vRate u) false else 7695000000

theorem peak_pos (b u : ℕ) : 0 < (peakFee b u:ℚ) := by
  unfold peakFee
  split
  · unfold Trace.fresh Trace.cash
    positivity
  norm_num

def firstFee (b u n : ℕ) :=
  Licensed 144500 63000 b u 0 0 0 n (117532^2) freshSum ∨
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
def top7110 (u : ℕ) : ℕ := ([251, 251, 251, 251, 251, 251, 251, 251, 251, 251, 251, 251, 251, 251, 251, 251, 251, 251, 251, 251, 251, 251, 251, 251, 251, 251, 251, 251, 251, 251, 251, 251, 251, 251, 251, 251, 251, 251, 251, 197, 197, 197, 197, 197, 197, 197, 197, 197, 197, 197, 197, 197, 197, 197, 197, 197, 197, 197, 197, 197, 197, 197, 197, 35, 33, 30, 28, 26, 24, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] : List ℕ)[u-3]?.getD 0
def screenPrice (b u : ℕ) := price7110 b u
def initialBound (b u : ℕ) := ∃ n, 0 < n ∧ n ≤ price7110 b u ∧ firstFee b u n

def screenI (u : ℕ) (D : Window) :=
  if openingLight D.lo u 0 0 0 then
    (D.hi ≤ 229 ∨ 229 < D.lo) ∧
      startWindowI D u 0 0 0 (screenPrice D.lo u) (peakFee D.lo u)
  else startWindowI D u 0 0 0 (screenPrice D.lo u) (117532^2)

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

def retryBottom (u : ℕ) :=
  if u = 8 then 43 else if u = 12 then 30 else if u = 14 then 18 else if u = 10 then 38 else bottom7110 u

def screenScan : ℕ → List (List Window) → Bool
  | i,[] => decide (109 < i)
  | i,L::M => screenCover i (retryBottom i) L && screenScan (i+1) M

theorem screenScan.sound {M : List (List Window)} (hc : screenScan i M=true)
    (hi : i≤u) (hu : 3≤u) (hu' : u≤109) (hh : retryBottom u ≤ b)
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
  [⟨51,55,2000,2160,1387011875,1,1⟩,⟨56,199,2200,7920,4886956576,1,1⟩,⟨200,229,7960,9120,8205853006,1,1⟩,⟨230,251,9160,10000,16475085190,1,1⟩],
  [⟨50,124,1960,4920,4859613748,1,1⟩,⟨125,229,4960,9120,8608994406,1,1⟩,⟨230,251,9160,10000,19930853101,1,1⟩],
  [⟨49,134,1920,5320,6158993036,1,1⟩,⟨135,229,5360,9120,10531891968,1,1⟩,⟨230,251,9160,10000,22879138106,1,1⟩],
  [⟨47,94,1840,3720,6038655640,1,1⟩,⟨95,229,3760,9120,11015659933,1,1⟩,⟨230,251,9160,10000,25500703574,1,1⟩],
  [⟨45,71,1760,2800,6004125547,1,1⟩,⟨72,229,2840,9120,11801416881,1,1⟩,⟨230,251,9160,10000,27892696604,1,1⟩],
  [⟨43,62,1680,2440,6315685564,1,1⟩,⟨63,229,2480,9120,12991645175,1,1⟩,⟨230,251,9160,10000,30115393230,1,1⟩],
  [⟨40,42,1560,1640,5759740005,1,1⟩,⟨43,98,1680,3880,8901136689,1,1⟩,⟨99,229,3920,9120,15751362434,1,1⟩,⟨230,251,9160,10000,32209964977,1,1⟩],
  [⟨38,50,1480,1960,6919920537,1,1⟩,⟨51,187,2000,7440,14025016775,1,1⟩,⟨188,229,7480,9120,20111647944,1,1⟩,⟨230,251,9160,10000,34206585825,1,1⟩],
  [⟨34,37,1320,1440,6468823929,1,1⟩,⟨38,86,1480,3400,9993567413,1,1⟩,⟨87,229,3440,9120,18476996885,1,1⟩,⟨230,251,9160,10000,36128604853,1,1⟩],
  [⟨30,36,1160,1400,6891069371,1,1⟩,⟨37,103,1440,4080,11931445850,1,1⟩,⟨104,229,4120,9120,20686138760,1,1⟩,⟨230,251,9160,10000,37994885438,1,1⟩],
  [⟨24,26,920,1000,6423364428,1,1⟩,⟨27,48,1040,1880,8566463191,1,1⟩,⟨49,165,1920,6560,17009505849,1,1⟩,⟨166,229,6600,9120,24415388239,1,1⟩,⟨230,251,9160,10000,39821202089,1,1⟩],
  [⟨18,22,840,840,6910304905,1,1⟩,⟨23,49,880,1920,10137049004,1,1⟩,⟨50,162,1960,6440,18223908093,1,1⟩,⟨163,229,6480,9120,26030190775,1,1⟩,⟨230,251,9160,10000,41621115314,1,1⟩],
  [⟨11,13,825,825,7861281906,1,1⟩,⟨14,34,1320,1320,8882796911,1,1⟩,⟨35,152,1360,6040,20082089907,1,1⟩,⟨153,229,6080,9120,29886319730,1,1⟩,⟨230,251,9160,10000,43406539825,1,1⟩],
  [⟨6,12,891,891,8508107475,1,1⟩,⟨13,50,1960,1960,11511049507,1,1⟩,⟨51,165,2000,6560,23132358505,1,1⟩,⟨166,229,6600,9120,32288121688,1,1⟩,⟨230,251,9160,10000,45188123858,1,1⟩],
  [⟨6,45,1760,1760,11489545431,1,1⟩,⟨46,170,1800,6760,24936329365,1,1⟩,⟨171,229,6800,9120,34447658147,1,1⟩,⟨230,251,9160,10000,46975507681,1,1⟩],
  [⟨6,58,2280,2280,13920855345,1,1⟩,⟨59,180,2320,7160,27954011196,1,1⟩,⟨181,229,7200,9120,36839130616,1,1⟩,⟨230,251,9160,10000,48777502482,1,1⟩],
  [⟨7,69,2720,2720,16209850972,1,1⟩,⟨70,190,2760,7560,31072608111,1,1⟩,⟨191,229,7600,9120,39283165314,1,1⟩,⟨230,251,9160,10000,50602215645,1,1⟩],
  [⟨7,75,2960,2960,17947499125,1,1⟩,⟨76,196,3000,7800,33780435088,1,1⟩,⟨197,229,7840,9120,41639775163,1,1⟩,⟨230,251,9160,10000,52457139336,1,1⟩],
  [⟨7,80,3160,3160,19642779219,1,1⟩,⟨81,201,3200,8000,36480133562,1,1⟩,⟨202,229,8040,9120,44019505758,1,1⟩,⟨230,251,9160,10000,54349213860,1,1⟩],
  [⟨8,85,3360,3360,21453573283,1,1⟩,⟨86,204,3400,8120,39076767831,1,1⟩,⟨205,229,8160,9120,46389703280,1,1⟩,⟨230,251,9160,10000,56284873654,1,1⟩],
  [⟨8,88,3480,3480,23033727490,1,1⟩,⟨89,206,3520,8200,41578987663,1,1⟩,⟨207,229,8240,9120,48788560309,1,1⟩,⟨230,251,9160,10000,58270081473,1,1⟩],
  [⟨8,90,3560,3560,24526852167,1,1⟩,⟨91,208,3600,8280,44138305564,1,1⟩,⟨209,229,8320,9120,51253679732,1,1⟩,⟨230,251,9160,10000,60310354745,1,1⟩],
  [⟨9,93,3680,3680,26268983989,1,1⟩,⟨94,209,3720,8320,46689043732,1,1⟩,⟨210,229,8360,9120,53752164893,1,1⟩,⟨230,251,9160,10000,62410786910,1,1⟩],
  [⟨9,94,3720,3720,27711164970,1,1⟩,⟨95,209,3760,8320,49095972200,1,1⟩,⟨210,229,8360,9120,56286390450,1,1⟩,⟨230,251,9160,10000,64576065795,1,1⟩],
  [⟨9,94,3720,3720,29011810939,1,1⟩,⟨95,209,3760,8320,51532808270,1,1⟩,⟨210,229,8360,9120,58893185486,1,1⟩,⟨230,251,9160,10000,66810490417,1,1⟩],
  [⟨10,107,4240,4240,32851540798,1,1⟩,⟨108,213,4280,8480,55197484348,1,1⟩,⟨214,229,8520,9120,61711229568,1,1⟩,⟨230,251,9160,10000,69117987187,1,1⟩],
  [⟨10,117,4640,4640,36318567512,1,1⟩,⟨118,216,4680,8600,58718205343,1,1⟩,⟨217,229,8640,9120,64568811587,1,1⟩,⟨230,251,9160,10000,71502126123,1,1⟩],
  [⟨10,134,5320,5320,44543961761,1,1⟩,⟨135,229,5360,9120,69203271378,1,1⟩,⟨230,251,9160,10000,73966137433,1,1⟩],
  [⟨11,143,5680,5680,48587604966,1,1⟩,⟨144,229,5720,9120,72639782452,1,1⟩,⟨230,251,9160,10000,76512928599,1,1⟩],
  [⟨11,149,5920,5920,52136979162,1,1⟩,⟨150,229,5960,9120,76036745489,1,1⟩,⟨230,251,9160,10000,79145101999,1,1⟩],
  [⟨11,155,6160,6160,55881590619,1,1⟩,⟨156,229,6200,9120,79511583441,1,1⟩,⟨230,251,9160,10000,81864972959,1,1⟩],
  [⟨12,161,6400,6400,59867111567,1,1⟩,⟨162,229,6440,9120,83065091443,1,1⟩,⟨230,251,9160,10000,84674588105,1,1⟩],
  [⟨12,165,6560,6560,63481204857,1,1⟩,⟨166,229,6600,9120,86625007568,1,1⟩,⟨230,251,9160,10000,87575743812,1,1⟩],
  [⟨12,169,6720,6720,67263270507,1,1⟩,⟨170,229,6760,9120,90266736313,1,1⟩,⟨230,251,9160,10000,90570004573,1,1⟩],
  [⟨13,173,6880,6880,71255191115,1,1⟩,⟨174,229,6920,9120,93990856843,1,1⟩,⟨230,251,9160,10000,93658721085,1,1⟩],
  [⟨13,176,7000,7000,75073069116,1,1⟩,⟨177,229,7040,9120,97762635189,1,1⟩,⟨230,251,9160,10000,96843047880,1,1⟩],
  [⟨13,179,7120,7120,79046037865,1,1⟩,⟨180,229,7160,9120,101618608925,1,1⟩,⟨230,245,9160,9760,98290113626,1,1⟩,⟨246,251,9800,10000,117922332679,1,1⟩],
  [⟨14,182,7240,7240,83213568102,1,1⟩,⟨183,229,7280,9120,105559183394,1,1⟩,⟨230,239,9160,9520,99656338358,1,1⟩,⟨240,251,9560,10000,114905661740,1,1⟩],
  [⟨14,183,7280,7280,86776530735,1,1⟩,⟨184,229,7320,9120,109516566806,1,1⟩,⟨230,234,9160,9320,101270662235,1,1⟩,⟨235,251,9360,10000,112793120181,1,1⟩],
  [⟨14,185,7360,7360,90823373719,1,1⟩,⟨186,197,7400,7840,101208322070,1,1⟩],
  [⟨15,186,7400,7400,94639170814,1,1⟩,⟨187,197,7440,7840,104772805332,1,1⟩],
  [⟨15,187,7440,7440,98524106440,1,1⟩,⟨188,197,7480,7840,108409562513,1,1⟩],
  [⟨15,187,7440,7440,102075186563,1,1⟩,⟨188,197,7480,7840,112087049052,1,1⟩],
  [⟨16,186,7400,7400,105268875135,1,1⟩,⟨187,197,7440,7840,115806321630,1,1⟩],
  [⟨16,185,7360,7360,108458003027,1,1⟩,⟨186,197,7400,7840,119599493951,1,1⟩],
  [⟨16,184,7320,7320,111674318453,1,1⟩,⟨185,197,7360,7840,123466627517,1,1⟩],
  [⟨17,183,7280,7280,114706690931,1,1⟩,⟨184,197,7320,7840,127407754046,1,1⟩],
  [⟨17,181,7200,7200,116790713419,1,1⟩,⟨182,197,7240,7840,131392648926,1,1⟩],
  [⟨17,186,7400,7400,126525632786,1,1⟩,⟨187,197,7440,7840,139952805033,1,1⟩],
  [⟨18,185,7360,7360,129217540493,1,1⟩,⟨186,197,7400,7840,144213300125,1,1⟩],
  [⟨18,184,7320,7320,131846150755,1,1⟩,⟨185,197,7360,7840,148258688190,1,1⟩],
  [⟨18,182,7240,7240,134027787434,1,1⟩,⟨183,197,7280,7840,151352941292,1,1⟩],
  [⟨19,181,7200,7200,136711946739,1,1⟩,⟨182,197,7240,7840,154540535187,1,1⟩],
  [⟨19,180,7160,7160,139332257173,1,1⟩,⟨181,197,7200,7840,157759490010,1,1⟩],
  [⟨19,178,7080,7080,141461794601,1,1⟩,⟨179,197,7120,7840,160948161270,1,1⟩],
  [⟨20,177,7040,7040,144132182620,1,1⟩,⟨178,197,7080,7840,164230702902,1,1⟩],
  [⟨20,175,6960,6960,146217148803,1,1⟩,⟨176,197,7000,7840,167483641147,1,1⟩],
  [⟨20,173,6880,6880,148270842190,1,1⟩,⟨174,197,6920,7840,170769109488,1,1⟩],
  [⟨21,172,6840,6840,150905907100,1,1⟩,⟨173,197,6880,7840,174148815581,1,1⟩],
  [⟨21,66,3927,3927,108681146559,1,1⟩,⟨67,178,7080,7080,160291964245,1,1⟩,⟨179,196,7120,7800,177419392026,1,1⟩,⟨197,197,7840,7840,179088286521,1,1⟩],
  [⟨21,61,3993,3993,110091107683,1,1⟩,⟨62,175,3993,6960,190382862674,1,1⟩,⟨176,193,7000,7680,178968668132,1,1⟩,⟨194,196,7720,7800,181821877405,1,1⟩,⟨197,197,7840,7840,182590966510,2,2⟩],
  [⟨22,60,4059,4059,113178609437,1,1⟩,⟨61,173,6880,6880,163444259062,1,1⟩,⟨174,191,6920,7600,181121824370,1,1⟩,⟨192,193,7640,7680,183413506299,1,1⟩,⟨194,194,7720,7720,184137349974,1,1⟩,⟨195,197,7760,7840,186005207784,3,4⟩],
  [⟨22,53,4125,4125,113632315730,1,1⟩,⟨54,170,6760,6760,164396379369,1,1⟩,⟨171,188,6800,7480,182566319451,1,1⟩,⟨189,191,7520,7600,185503473199,1,1⟩,⟨192,197,7640,7840,189392327122,5,6⟩],
  [⟨22,35,4191,4191,108923072540,1,1⟩],
  [⟨23,33,4257,4257,111332981254,1,1⟩],
  [⟨23,30,4323,4323,113230848464,1,1⟩],
  [⟨23,24,4389,4389,113586970908,1,1⟩,⟨25,28,4389,4389,115677343899,1,1⟩],
  [⟨24,26,4600,4600,118845115965,1,1⟩],
  [⟨24,24,4900,4900,122719529923,1,1⟩],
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
