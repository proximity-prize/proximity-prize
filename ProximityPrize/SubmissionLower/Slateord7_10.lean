import ProximityPrize.SubmissionLower.Slateord9_23
import ProximityPrize.SubmissionLower.BevelRetries
import ProximityPrize.SubmissionLower.BevelSelectD
import ProximityPrize.SubmissionLower.Slateord9_17
import ProximityPrize.SubmissionLower.Slateord9_24

import ProximityPrize.SubmissionLower.Slateord9_21

import ProximityPrize.SubmissionLower.Reduction7101

import ProximityPrize.SubmissionLower.Slateord9_25

import ProximityPrize.SubmissionLower.Slateord8_17



import ProximityPrize.SubmissionLower.Slateord8_12
import ProximityPrize.SubmissionLower.Arc177

import ProximityPrize.SubmissionLower.AffineSelect



import ProximityPrize.SubmissionLower.Slateord9_16
import ProximityPrize.SubmissionLower.Slateord6_3


import ProximityPrize.SubmissionLower.Slateord7_13
set_option Elab.async false

set_option linter.all false
section
set_option linter.all false
set_option Elab.async false
set_option autoImplicit false

section QuadraticContact
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxRecDepth 16000
set_option backward.isDefEq.respectTransparency false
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

namespace Triple
local notation "pd" => MvPolynomial.pderiv


theorem second_identity :
    36 * (lineX α * tube α β (pd 3 (pd 3 H))) =
    lineX α * pd 2 (pd 2 (tube α β H)) -
    2 * pd 2 (pd 3 (tube α β H)) +
    lineX α^7 * tube α β (pd 0 (pd 0 H)) := by
  simp only [jet2,jet3,map_add,pderiv_mul,numeral,lp,zero_mul,zero_add,pderiv_comm]
  ring1

variable [CharP k 2130706433]

theorem second_drop (h : lineX α^m ∣ tube α β H) :
    lineX α^(min m 7 - 1) ∣ tube α β (pd 3 (pd 3 H)) := by
  apply cancel_line (m:=min m 7) (w:=1)
  rw [pow_one]
  apply strip_unit (small_unit (n:=36) (by decide) (by decide))
  rw [Nat.cast_ofNat,second_identity]
  have h' := dvd_trans (pow_dvd_pow (lineX α) (min_le_left m 7)) h
  exact dvd_add (dvd_sub (dvd_mul_of_dvd_right (partial_local 2 (partial_local 2 h')) _)
    (dvd_mul_of_dvd_right (partial_local 2 (partial_local 3 h')) _))
    (dvd_trans (pow_dvd_pow (lineX α) (min_le_right m 7)) (dvd_mul_right ..))

theorem second_ne (ht : Clipped.endWeight H=2) :
    pd 3 (pd 3 H) ≠ 0 := by
  rw [Clipped.endWeight_eq] at ht
  have hx : ∃ x ∈ H.support, 1 < x 3 := by
    by_contra! h
    have := (degreeOf_le_iff.mpr h : H.degreeOf 3 ≤ 1)
    omega
  obtain ⟨x,hx,h⟩ := hx
  have h₂ := (le_degreeOf_of_mem_support 3 hx).trans ht.le
  obtain ⟨y,rfl⟩ := lower_term (show 0<x 3 by omega)
  simp only [Finsupp.add_apply,Finsupp.single_eq_same] at h h₂
  obtain ⟨z,rfl⟩ := lower_term (show 0<y 3 by omega)
  simp only [Finsupp.add_apply,Finsupp.single_eq_same] at h₂
  have hz : z 3=0 := by omega
  intro he
  have hzero := congrArg (fun f : Form k => f.coeff z) he
  have hunit : (1:Polynomial k)+1 ≠ 0 := by
    have h₀ : (2:k)≠0 := by
      exact_mod_cast (CharP.cast_eq_zero_iff k 2130706433 2).not.mpr (by decide)
    rw [one_add_one_eq_two,←map_ofNat (Polynomial.C (R:=k))]
    exact Polynomial.C_ne_zero.mpr h₀
  simp only [coeff_pderiv,Finsupp.add_apply,Finsupp.single_eq_same,hz,zero_add,Nat.cast_one,
    Nat.cast_zero,mul_one] at hzero
  exact mul_ne_zero (mem_support_iff.mp hx) hunit hzero

theorem second_height (hn : pd 3 (pd 3 H) ≠ 0) (d : ℕ) :
    altitude d (pd 3 (pd 3 H))+2*d ≤ altitude d H := by
  have hn' : pd 3 H≠0 := fun he => hn (by rw [he,map_zero])
  have := partial_height 3 hn d
  have := partial_height 3 hn' d
  omega

end Triple
end Aster71.Contact
end
end QuadraticContact

section TripleReserve
set_option autoImplicit false
set_option maxHeartbeats 2100000
set_option maxRecDepth 24000
set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSectionVars false
noncomputable section
namespace Aster71.Swell

open Finset
open scoped Classical
variable {a b c d e h i j l m n p q r s t u v w : ℕ}

open MvPolynomial Module Koala73.Geometry Koala73.Loom
open Layers Raw Census Contact Banner Tests
open ProximityPrize.Benchmark Koala73.Protocol
open scoped Pointwise
local notation "Coord" => Fin 4
variable {k : Type} [Field k] {fam : Family} {ρ : K →+* k} {z : K}
  {R H : Form k} {D : Polynomial k} {S : Axis k} {δ γ : ℕ}
  {μ : I → ℕ} {J : Finset I} {P : Polynomial k}

variable {E Φ : Type} [Field E] [Field Φ] [Algebra E Φ]
  [Algebra (Polynomial k) E] [IsFractionRing (Polynomial k) E]
  [CharP k 2130706433] [CharP E 2130706433] [Infinite E]
  {φ : MvPolynomial Coord E →ₐ[E] Φ}
  {y : Polynomial Φ}

local notation "toE" => MvPolynomial.map (σ:=Coord) (algebraMap (Polynomial k) E)
local notation "jets" => fieldJet E ρ fam

open Aster71.Contact.Triple

local notation "pd" => MvPolynomial.pderiv

theorem Trace.second_reserve (τ : Trace ρ fam D S) (g : Inlet ρ fam R E)
    (hh : PrimeCase fam jets R H) (hu : Raw.index H=6)
    (ht : Clipped.endWeight H=2)
    (hp : ∀ i,Precision (grid ρ i) (word ρ fam i) H (μ i)) :
    ∀ M, M≤7 → (M-1)*178344+2*(131071+D.natDegree) ≤
      (∑ i,(M-μ i)) + altitude (131071+D.natDegree) H := by
  intro M hM
  let F := pd 3 (pd 3 H)
  have hn : F ≠ 0 := second_ne ht
  have hw : Raw.index F ≤ 0 := index_lo 3 (index_lo 3 hu.le)
  have drop (i : Coord) (F : Form k) : (pd i F).totalDegree ≤ F.totalDegree := by
    apply Finset.sup_le
    intro x hx
    have he := mem_support_iff.mp hx
    rw [coeff_pderiv] at he
    have hl : (x+Finsupp.single i 1).degree ≤ F.totalDegree :=
      le_totalDegree (mem_support_iff.mpr (left_ne_zero_of_mul he))
    rw [map_add Finsupp.degree] at hl
    exact (Nat.le_add_right _ _).trans hl
  have hb : F.totalDegree ≤ 247 :=
    (drop 3 _).trans ((drop 3 _).trans (hh.toAtom.degree g.seed))
  have hd : ¬ H ∣ F := by
    intro h
    have := Raw.index_factor hn h
    omega
  obtain ⟨table⟩ := g.table
  have hex : ∃ z∈fam.labels, eval (state ((fam.g z).map ρ)) F ≠ 0 := by
    by_contra! he
    exact hh.high.not_ge (regular_section hh.toRich table.toSetup
      (full_box.mpr ⟨hb,hw.trans (by decide : 0≤106)⟩) hd (fun z hz _ _ => he z hz)).le
  obtain ⟨z,hz,hne⟩ := hex
  obtain ⟨J,hc,hs⟩ := chosen ρ fam hz
  have hdeg := read_degree (P:=(fam.g z).map ρ) ((Polynomial.natDegree_map_le ..).trans (τ.fits z hz)) F
  have hr := roots_bound (J:=J) (μ:=fun i => min (μ i) 7-1) (grid_inj ρ) hne
    (fun i hi => read_order (hs i hi) (second_drop (hp i).divides))
  have hsum : (M-1)*178344 ≤ (∑ i∈J,(M-μ i)) + ∑ i∈J,(min (μ i) 7-1) := by
    rw [←hc,mul_comm (M-1),←smul_eq_mul,←sum_const,←sum_add_distrib]
    exact sum_le_sum (fun i _ => by omega)
  have hfull := sum_le_univ_sum_of_nonneg (s:=J) (f:=fun i => M-μ i) (fun _ => Nat.zero_le _)
  refine (Nat.add_le_add_right hsum _).trans ?_
  rw [Nat.add_assoc]
  exact Nat.add_le_add hfull ((Nat.add_le_add_right (hr.trans hdeg) _).trans (second_height hn _))

end Aster71.Swell
end
end TripleReserve
end

section
-- TripleCost



set_option linter.all false
set_option Elab.async false
set_option autoImplicit false

section TripleCost
set_option autoImplicit false
set_option maxHeartbeats 420000
set_option maxRecDepth 24000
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

namespace Triple
local notation "pd" => MvPolynomial.pderiv

theorem flat_crest (hu : Raw.index H ≤ 6) (hd : H.totalDegree ≤ 247) :
    (crest H).totalDegree ≤ 247 ∧ Raw.index (crest H) ≤ 0 := by
  have drop (i : Coord) (F : Form k) : (pd i F).totalDegree ≤ F.totalDegree := by
    apply Finset.sup_le
    intro x hx
    have he := mem_support_iff.mp hx
    rw [coeff_pderiv] at he
    have hl : (x+Finsupp.single i 1).degree ≤ F.totalDegree :=
      le_totalDegree (mem_support_iff.mpr (left_ne_zero_of_mul he))
    rw [map_add Finsupp.degree] at hl
    exact (Nat.le_add_right _ _).trans hl
  have hd' (i j q : Coord) : (pd i (pd j (pd q H))).totalDegree ≤ 247 :=
    (drop i _).trans ((drop j _).trans ((drop q H).trans hd))
  have hb (i j q : Coord) (hv : i.val+j.val+q.val=6) :
      pd i (pd j (pd q H)) ∈ box k 247 0 0 := by
    have ht := index_lo i (index_lo j (index_lo q hu))
    exact full_box.mpr ⟨hd' _ _ _,by omega⟩
  apply full_box.mp
  unfold crest
  have step (i j q : Coord) (hv : i.val+j.val+q.val=6) (t : ℕ) :
      (t:Form k)* pd i (pd j (pd q H)) ∈ box k 247 0 0 := by
    induction t with
    | zero => rw [Nat.cast_zero,zero_mul];exact Submodule.zero_mem _
    | succ t ih => rw [Nat.cast_succ,add_mul,one_mul];exact Submodule.add_mem _ ih (hb i j q hv)
  exact Submodule.neg_mem _ (Submodule.add_mem _ (Submodule.add_mem _
    (by simpa only [Nat.cast_ofNat] using step 2 2 2 (by decide) 8)
    (by simpa only [Nat.cast_ofNat] using step 1 2 3 (by decide) 72))
    (by simpa only [Nat.cast_ofNat] using step 0 3 3 (by decide) 108))

theorem crest_height {P : Polynomial k} (hp : P.natDegree≤d)
    (hn : eval (state P) (crest H) ≠ 0) :
    (eval (state P) (crest H)).natDegree+3*d ≤ altitude d H := by
  have term (i j q : Coord) (n : ℕ) :
      (eval (state P) ((n:Form k)*pd i (pd j (pd q H)))).natDegree ≤ altitude d H-3*d := by
    by_cases he : pd i (pd j (pd q H))=0
    · simp [he]
    have he' : pd j (pd q H)≠0 := fun h => he (by rw [h,map_zero])
    have he'' : pd q H≠0 := fun h => he' (by rw [h,map_zero])
    have h₀ := partial_height i he d
    have h₁ := partial_height j he' d
    have h₂ := partial_height q he'' d
    have h₃ := read_degree hp (pd i (pd j (pd q H)))
    rw [map_mul,map_natCast]
    refine Polynomial.natDegree_mul_le.trans ?_
    rw [←map_natCast (Polynomial.C (R:=k)),Polynomial.natDegree_C]
    omega
  have hm : 3*d ≤ altitude d H := by
    by_contra! he
    have hz (i j q : Coord) : pd i (pd j (pd q H))=0 := by
      by_contra hv
      have h₁ : pd j (pd q H)≠0 := fun h => hv (by rw [h,map_zero])
      have h₂ : pd q H≠0 := fun h => h₁ (by rw [h,map_zero])
      have := partial_height i hv d
      have ha := partial_height j h₁ d
      have hb := partial_height q h₂ d
      omega
    exact hn (by simp only [crest,hz,mul_zero,add_zero,neg_zero,map_zero])
  apply (Nat.le_sub_iff_add_le hm).mp
  rw [crest,map_neg,Polynomial.natDegree_neg,map_add,map_add]
  exact (Polynomial.natDegree_add_le ..).trans (max_le
    ((Polynomial.natDegree_add_le ..).trans (max_le
      (by simpa only [Nat.cast_ofNat] using term 2 2 2 8)
      (by simpa only [Nat.cast_ofNat] using term 1 2 3 72)))
    (by simpa only [Nat.cast_ofNat] using term 0 3 3 108))

end Triple
end Aster71.Contact
end
end TripleCost

section TripleReserve
set_option autoImplicit false
set_option maxHeartbeats 2100000
set_option maxRecDepth 24000
set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSectionVars false
noncomputable section
namespace Aster71.Swell

open Finset
open scoped Classical
variable {a b c d e h i j l m n p q r s t u v w : ℕ}

open MvPolynomial Module Koala73.Geometry Koala73.Loom
open Layers Raw Census Contact Banner Tests
open ProximityPrize.Benchmark Koala73.Protocol
open scoped Pointwise
local notation "Coord" => Fin 4
variable {k : Type} [Field k] {fam : Family} {ρ : K →+* k} {z : K}
  {R H : Form k} {D : Polynomial k} {S : Axis k} {δ γ : ℕ}
  {μ : I → ℕ} {J : Finset I} {P : Polynomial k}

variable {E Φ : Type} [Field E] [Field Φ] [Algebra E Φ]
  [Algebra (Polynomial k) E] [IsFractionRing (Polynomial k) E]
  [CharP k 2130706433] [CharP E 2130706433] [Infinite E]
  {φ : MvPolynomial Coord E →ₐ[E] Φ}
  {y : Polynomial Φ}

local notation "toE" => MvPolynomial.map (σ:=Coord) (algebraMap (Polynomial k) E)
local notation "jets" => fieldJet E ρ fam

open Aster71.Contact.Triple

theorem Trace.crest_reserve (τ : Trace ρ fam D S) (g : Inlet ρ fam R E)
    (hh : PrimeCase fam jets R H) (hu : Raw.index H=6) (hn : crest H≠0)
    (hp : ∀ i,Precision (grid ρ i) (word ρ fam i) H (μ i)) (M : ℕ) (hM : M≤8) :
    (M-2)*178344+3*(131071+D.natDegree) ≤
      (∑ i,(M-μ i)) + altitude (131071+D.natDegree) H := by
  obtain ⟨hb,hw⟩ := flat_crest hu.le (hh.toAtom.degree g.seed)
  have hd : ¬ H ∣ crest H := by
    intro h
    have := Raw.index_factor hn h
    omega
  obtain ⟨table⟩ := g.table
  have hex : ∃ z∈fam.labels, eval (state ((fam.g z).map ρ)) (crest H) ≠ 0 := by
    by_contra! he
    exact hh.high.not_ge (regular_section hh.toRich table.toSetup
      (full_box.mpr ⟨hb,hw.trans (by decide : 0≤106)⟩) hd (fun z hz _ _ => he z hz)).le
  obtain ⟨z,hz,hne⟩ := hex
  obtain ⟨J,hc,hs⟩ := chosen ρ fam hz
  have hdeg := crest_height ((Polynomial.natDegree_map_le ..).trans (τ.fits z hz)) hne
  have hr := roots_bound (J:=J) (μ:=fun i => min (μ i) 8-2) (grid_inj ρ) hne
    (fun i hi => read_order (hs i hi) (crest_drop hu.le (hp i).divides))
  have hsum : (M-2)*178344 ≤ (∑ i∈J,(M-μ i)) + ∑ i∈J,(min (μ i) 8-2) := by
    rw [←hc,mul_comm (M-2),←smul_eq_mul,←sum_const,←sum_add_distrib]
    exact sum_le_sum (fun i _ => by omega)
  have hfull := sum_le_univ_sum_of_nonneg (s:=J) (f:=fun i => M-μ i) (fun _ => Nat.zero_le _)
  refine (Nat.add_le_add_right hsum _).trans ?_
  rw [Nat.add_assoc]
  exact Nat.add_le_add hfull ((Nat.add_le_add_right hr _).trans hdeg)

end Aster71.Swell
end
end TripleReserve
end

section
-- TripleHigh



set_option linter.all false
set_option Elab.async false
set_option autoImplicit false
set_option maxHeartbeats 420000
set_option maxRecDepth 24000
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

namespace Triple
local notation "pd" => MvPolynomial.pderiv


variable [CharP k 2130706433]

theorem twice_ne (ht : Clipped.endWeight H=2) :
    pd 3 (pd 3 H) ≠ 0 := by
  rw [Clipped.endWeight_eq] at ht
  have hx : ∃ x ∈ H.support, 1 < x 3 := by
    by_contra! h
    have := (degreeOf_le_iff.mpr h : H.degreeOf 3 ≤ 1)
    omega
  obtain ⟨x,hx,h⟩ := hx
  have h₂ := (le_degreeOf_of_mem_support 3 hx).trans ht.le
  obtain ⟨y,rfl⟩ := lower_term (show 0<x 3 by omega)
  simp only [Finsupp.add_apply,Finsupp.single_eq_same] at h h₂
  obtain ⟨z,rfl⟩ := lower_term (show 0<y 3 by omega)
  simp only [Finsupp.add_apply,Finsupp.single_eq_same] at h₂
  have hz : z 3=0 := by omega
  intro he
  have hzero := congrArg (fun f : Form k => f.coeff z) he
  have hunit : (1:Polynomial k)+1 ≠ 0 := by
    have h₀ : (2:k)≠0 := by
      exact_mod_cast (CharP.cast_eq_zero_iff k 2130706433 2).not.mpr (by decide)
    rw [one_add_one_eq_two,←map_ofNat (Polynomial.C (R:=k))]
    exact Polynomial.C_ne_zero.mpr h₀
  simp only [coeff_pderiv,Finsupp.add_apply,Finsupp.single_eq_same,hz,zero_add,Nat.cast_one,
    Nat.cast_zero,mul_one] at hzero
  exact mul_ne_zero (mem_support_iff.mp hx) hunit hzero

theorem twice_height (hn : pd 3 (pd 3 H) ≠ 0) (d : ℕ) :
    altitude d (pd 3 (pd 3 H))+2*d ≤ altitude d H := by
  have hn' : pd 3 H≠0 := fun he => hn (by rw [he,map_zero])
  have := partial_height 3 hn d
  have := partial_height 3 hn' d
  omega

variable {ι : Type} [Fintype ι] {pin msg : ι → k} {μ : ι → ℕ}

theorem twice_high (hi : Function.Injective pin) (hc : Fintype.card ι=262144)
    (hp : ∀ i,Precision (pin i) (msg i) H (μ i))
    (hu : Raw.index H=6) (ht : Clipped.endWeight H=2) (hz : crest H=0)
    (hd : (pd 3 (pd 3 H)).totalDegree=n) (hl : 8≤n) (hr : n≤9) (d : ℕ) :
    262144 + d*(n+2) ≤ (∑ i,(n-μ i)) + altitude d H := by
  have hn := twice_ne ht
  obtain ⟨x,hx,he⟩ := (pd 3 (pd 3 H)).support.exists_mem_eq_sup (support_nonempty.mpr hn)
    (fun y => y.degree)
  have hx' : x.degree=n := he.symm.trans hd
  let v := fun i => if n ≤ μ i then 1 else (0:ℕ)
  have hv : 262144 ≤ (∑ i,(n-μ i)) + ∑ i,v i := by
    have he : 262144 = ∑ _i : ι,(1:ℕ) := by simp [hc]
    rw [←sum_add_distrib,he]
    exact sum_le_sum (fun i _ => by unfold v;split <;> omega)
  have bound := roots_bound (J:=univ) (μ:=v) hi (mem_support_iff.mp hx) (fun i _ => by
    unfold v
    split
    next hii =>
      apply line_coeff.mp _ x
      rw [pow_one]
      exact crest_flat (hp i).divides hii (by omega) (by omega) hu.le hz hd.le
    rw [pow_zero];exact one_dvd _)
  have he' := Raw.ceiling d _ x hx
  rw [hx'] at he'
  have hs := twice_height hn d
  rw [mul_add,mul_comm d 2]
  omega

end Triple
end Aster71.Contact
end
end

section
-- QuadLow



set_option linter.all false
set_option Elab.async false
set_option autoImplicit false
set_option maxHeartbeats 420000
set_option maxRecDepth 24000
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

namespace Triple
local notation "pd" => MvPolynomial.pderiv


variable [CharP k 2130706433]

variable {ι : Type} [Fintype ι] {pin msg : ι → k} {μ : ι → ℕ}

theorem fourth_high (hi : Function.Injective pin) (hc : Fintype.card ι=262144)
    (hp : ∀ i,Precision (pin i) (msg i) H (μ i))
    (hu : Raw.index H=6) (ht : Clipped.endWeight H=2) (hz : fourth H=0)
    (hd : (pd 3 (pd 3 H)).totalDegree=n) (hl : 8≤n) (hr : n≤9) (d : ℕ) :
    262144 + d*(n+2) ≤ (∑ i,(n-μ i)) + altitude d H := by
  have hn := twice_ne ht
  obtain ⟨x,hx,he⟩ := (pd 3 (pd 3 H)).support.exists_mem_eq_sup (support_nonempty.mpr hn)
    (fun y => y.degree)
  have hx' : x.degree=n := he.symm.trans hd
  let v := fun i => if n ≤ μ i then 1 else (0:ℕ)
  have hv : 262144 ≤ (∑ i,(n-μ i)) + ∑ i,v i := by
    have he : 262144 = ∑ _i : ι,(1:ℕ) := by simp [hc]
    rw [←sum_add_distrib,he]
    exact sum_le_sum (fun i _ => by unfold v;split <;> omega)
  have bound := roots_bound (J:=univ) (μ:=v) hi (mem_support_iff.mp hx) (fun i _ => by
    unfold v
    split
    next hii =>
      apply line_coeff.mp _ x
      rw [pow_one]
      exact fourth_flat (hp i).divides hii (by omega) (by omega) hu.le hz hd.le
    rw [pow_zero];exact one_dvd _)
  have he' := Raw.ceiling d _ x hx
  rw [hx'] at he'
  have hs := twice_height hn d
  rw [mul_add,mul_comm d 2]
  omega

end Triple
end Aster71.Contact
end

set_option autoImplicit false
set_option maxHeartbeats 2100000
set_option maxRecDepth 24000
set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSectionVars false
noncomputable section
namespace Aster71.Swell

open Finset
open scoped Classical
variable {a b c d e h i j l m n p q r s t u v w : ℕ}

open MvPolynomial Module Koala73.Geometry Koala73.Loom
open Layers Raw Census Contact Banner Tests
open ProximityPrize.Benchmark Koala73.Protocol
open scoped Pointwise
local notation "Coord" => Fin 4
variable {k : Type} [Field k] {fam : Family} {ρ : K →+* k} {z : K}
  {R H : Form k} {D : Polynomial k} {S : Axis k} {δ γ : ℕ}
  {μ : I → ℕ} {J : Finset I} {P : Polynomial k}

variable {E Φ : Type} [Field E] [Field Φ] [Algebra E Φ]
  [Algebra (Polynomial k) E] [IsFractionRing (Polynomial k) E]
  [CharP k 2130706433] [CharP E 2130706433] [Infinite E]
  {φ : MvPolynomial Coord E →ₐ[E] Φ}
  {y : Polynomial Φ}

local notation "toE" => MvPolynomial.map (σ:=Coord) (algebraMap (Polynomial k) E)
local notation "jets" => fieldJet E ρ fam

open Aster71.Contact.Triple


local notation "pd" => MvPolynomial.pderiv

theorem Trace.fourth_low_reserve (τ : Trace ρ fam D S) (g : Inlet ρ fam R E)
    (hh : PrimeCase fam jets R H) (hu : Raw.index H=6)
    (ht : Clipped.endWeight H=2) (hz : fourth H=0)
    (hl : (pd 3 (pd 3 H)).totalDegree ≤ 7)
    (hp : ∀ i,Precision (grid ρ i) (word ρ fam i) H (μ i)) :
    2*262144+5*178344+2*(131071+D.natDegree) ≤
      (∑ i,(9-μ i)) + altitude (131071+D.natDegree) H := by
  let F := pd 3 (pd 3 H)
  have hn : F ≠ 0 := twice_ne ht
  have hw : Raw.index F ≤ 0 := index_lo 3 (index_lo 3 hu.le)
  have hd : ¬ H ∣ F := by
    intro h
    have := Raw.index_factor hn h
    omega
  obtain ⟨table⟩ := g.table
  have hex : ∃ z∈fam.labels, eval (state ((fam.g z).map ρ)) F ≠ 0 := by
    by_contra! he
    exact hh.high.not_ge (regular_section hh.toRich table.toSetup
      (full_box.mpr ⟨hl.trans (by decide : 7≤247),hw.trans (by decide : 0≤106)⟩)
      hd (fun z hz _ _ => he z hz)).le
  obtain ⟨z,hz',hne⟩ := hex
  obtain ⟨J,hc,hs⟩ := chosen ρ fam hz'
  have hdeg := read_degree (P:=(fam.g z).map ρ) ((Polynomial.natDegree_map_le ..).trans (τ.fits z hz')) F
  let v := fun i => if i ∈ J then μ i-2 else min (μ i-7) 2
  have hroot (i : I) : localX (grid ρ i)^v i ∣ eval (state ((fam.g z).map ρ)) F := by
    unfold v
    split
    next hi =>
      apply read_order (hs i hi)
      simpa only [Nat.sub_sub] using partial_drop (partial_drop (hp i).divides)
    have hdiv : lineX (grid ρ i)^min (μ i-7) 2 ∣ F := by
      by_cases h9 : 9 ≤ μ i
      · rw [min_eq_right (by omega : 2≤μ i-7)]
        exact twice_fourth (hp i).divides h9 hu.le hz hl
      by_cases h8 : 8 ≤ μ i
      · rw [show min (μ i-7) 2 = 1 by omega,pow_one]
        exact fourth_flat (hp i).divides (by omega : 7≤μ i) (by omega) (by decide) hu.le hz hl
      rw [show min (μ i-7) 2 = 0 by omega,pow_zero]
      exact one_dvd _
    obtain ⟨G,hG⟩ := hdiv
    rw [hG,map_mul,map_pow,lineX,eval_C]
    exact dvd_mul_right _ _
  have hr := (roots_bound (J:=univ) (μ:=v) (grid_inj ρ) hne (fun i _ => hroot i)).trans hdeg
  have hsum : 2*262144+5*178344 ≤ (∑ i,(9-μ i)) + ∑ i,v i := by
    have hu' : (∑ _ : I,(2:ℕ)) = 2*262144 := by simp [IRSProfile.card_index]
    have hj : (∑ i : I, if i∈J then 5 else (0:ℕ)) = 5*178344 := by
      rw [←sum_filter,filter_mem_eq_inter,univ_inter,sum_const,hc];decide
    rw [←hu',←hj,←sum_add_distrib,←sum_add_distrib]
    exact sum_le_sum (fun i _ => by unfold v;split <;> omega)
  have he : altitude (131071+D.natDegree) F + 2*(131071+D.natDegree) ≤
      altitude (131071+D.natDegree) H := twice_height hn _
  omega

end Aster71.Swell
end
end

section
-- TripleFloor

set_option linter.all false
set_option Elab.async false
set_option autoImplicit false
set_option maxHeartbeats 1400000
set_option maxRecDepth 16000
set_option backward.isDefEq.respectTransparency false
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

namespace Triple
local notation "pd" => MvPolynomial.pderiv


variable [CharP k 2130706433]

theorem floor6w (ho : Raw.index H ≤ 6) (h : lineX α^m ∣ tube α β H)
    (hm : 7 ≤ m)  :
    lineX α^2 ∣ tube α β (iter 0 4 (pd 3 (pd 3 H))) := by
  obtain ⟨b22,e22⟩ := row22 (n:=4) ho h (by omega)
  obtain ⟨b23,e23⟩ := row23 (n:=4) ho h (by omega)
  simp only [pair,term,Nat.reduceSub,iter_pd 1 0,←iter_next 0,Nat.reduceAdd,iter_zero,
    iter_one 1,Nat.cast_zero,zero_mul,show Nat.choose 4 0=1 by decide,
    show Nat.choose 4 2=6 by decide,
    show Nat.choose 4 3=4 by decide,
    show Nat.choose 4 5=0 by decide,
    show Nat.choose 4 6=0 by decide,Nat.choose_zero_right,Nat.cast_ofNat,Nat.cast_one] at e22 e23
  apply strip_unit (small_unit (n:=36) (by decide) (by decide))
  rw [Nat.cast_ofNat]
  refine ⟨1 * b22 + (-2) * b23,?_⟩
  linear_combination 1 * e22 + (-2) * e23

theorem floor7t (ho : Raw.index H ≤ 6) (h : lineX α^m ∣ tube α β H)
    (hm : 7 ≤ m) (hz : crest H = 0) :
    lineX α^2 ∣ tube α β (iter 0 5 (pd 3 (pd 3 H))) := by
  obtain ⟨b,e⟩ := rowbase (n:=7) ho h (by omega)
  obtain ⟨b1,e1⟩ := row1 (n:=6) ho h (by omega)
  obtain ⟨b2,e2⟩ := row2 (n:=6) ho h (by omega)
  obtain ⟨b111,e111⟩ := row111 (n:=4) ho h (by omega)
  obtain ⟨b12,e12⟩ := row12 (n:=5) ho h (by omega)
  obtain ⟨b3,e3⟩ := row3 (n:=6) ho h (by omega)
  obtain ⟨b112,e112⟩ := row112 (n:=4) ho h (by omega)
  obtain ⟨b22,e22⟩ := row22 (n:=5) ho h (by omega)
  obtain ⟨b13,e13⟩ := row13 (n:=5) ho h (by omega)

  rw [crest,neg_eq_zero] at hz
  have ecrest := congrArg (fun P : Form k => tube α β (iter 0 4 P)) hz
  simp only [iter_plus,iter_scalar,iter_null,map_zero,map_add,map_mul,map_ofNat,←iter_next 0,
    Nat.reduceAdd] at ecrest
  simp only [pair,term,Nat.reduceSub,iter_pd 1 0,←iter_next 0,Nat.reduceAdd,iter_zero,
    iter_one 1,Nat.cast_zero,zero_mul,show Nat.choose 4 1=4 by decide,
    show Nat.choose 4 2=6 by decide,
    show Nat.choose 4 3=4 by decide,
    show Nat.choose 4 4=1 by decide,
    show Nat.choose 4 5=0 by decide,
    show Nat.choose 4 6=0 by decide,
    show Nat.choose 5 1=5 by decide,
    show Nat.choose 5 2=10 by decide,
    show Nat.choose 5 3=10 by decide,
    show Nat.choose 5 4=5 by decide,
    show Nat.choose 5 5=1 by decide,
    show Nat.choose 5 6=0 by decide,
    show Nat.choose 6 2=15 by decide,
    show Nat.choose 6 3=20 by decide,
    show Nat.choose 6 4=15 by decide,
    show Nat.choose 6 5=6 by decide,
    show Nat.choose 6 6=1 by decide,
    show Nat.choose 7 5=21 by decide,
    show Nat.choose 7 6=7 by decide,Nat.choose_zero_right,Nat.cast_ofNat,Nat.cast_one] at e e1 e2 e111 e12 e3 e112 e22 e13
  apply strip_unit (small_unit (n:=2268) (by decide) (by decide))
  rw [Nat.cast_ofNat]
  refine ⟨2 * b + (-21) * b1 + (-42) * b2 + 35 * b111 + 210 * b12 + 49 * b3 + (-105) * b112 + (-42) * b22 + (-126) * b13,?_⟩
  linear_combination 2 * e + (-21) * e1 + (-42) * e2 + 35 * e111 + 210 * e12 + 49 * e3 + (-105) * e112 + (-42) * e22 + (-126) * e13 + 35 * ecrest

theorem floor7w (ho : Raw.index H ≤ 6) (h : lineX α^m ∣ tube α β H)
    (hm : 8 ≤ m)  :
    lineX α^2 ∣ tube α β (iter 0 5 (pd 3 (pd 3 H))) := by
  obtain ⟨b,e⟩ := rowbase (n:=7) ho h (by omega)
  obtain ⟨b3,e3⟩ := row3 (n:=6) ho h (by omega)
  obtain ⟨b22,e22⟩ := row22 (n:=5) ho h (by omega)
  obtain ⟨b23,e23⟩ := row23 (n:=5) ho h (by omega)
  simp only [pair,term,Nat.reduceSub,iter_pd 1 0,←iter_next 0,Nat.reduceAdd,iter_zero,
    iter_one 1,Nat.cast_zero,zero_mul,show Nat.choose 5 0=1 by decide,
    show Nat.choose 5 2=10 by decide,
    show Nat.choose 5 3=10 by decide,
    show Nat.choose 5 5=1 by decide,
    show Nat.choose 5 6=0 by decide,
    show Nat.choose 6 5=6 by decide,
    show Nat.choose 6 6=1 by decide,
    show Nat.choose 7 5=21 by decide,
    show Nat.choose 7 6=7 by decide,Nat.choose_zero_right,Nat.cast_ofNat,Nat.cast_one] at e e3 e22 e23
  apply strip_unit (small_unit (n:=756) (by decide) (by decide))
  rw [Nat.cast_ofNat]
  refine ⟨(-1) * b + 7 * b3 + 21 * b22 + (-42) * b23,?_⟩
  linear_combination (-1) * e + 7 * e3 + 21 * e22 + (-42) * e23

theorem floor8t (ho : Raw.index H ≤ 6) (h : lineX α^m ∣ tube α β H)
    (hm : 8 ≤ m) (hz : crest H = 0) :
    lineX α^2 ∣ tube α β (iter 0 6 (pd 3 (pd 3 H))) := by
  obtain ⟨b,e⟩ := rowbase (n:=8) ho h (by omega)
  obtain ⟨b1,e1⟩ := row1 (n:=7) ho h (by omega)
  obtain ⟨b2,e2⟩ := row2 (n:=7) ho h (by omega)
  obtain ⟨b111,e111⟩ := row111 (n:=5) ho h (by omega)
  obtain ⟨b12,e12⟩ := row12 (n:=6) ho h (by omega)
  obtain ⟨b3,e3⟩ := row3 (n:=7) ho h (by omega)
  obtain ⟨b112,e112⟩ := row112 (n:=5) ho h (by omega)
  obtain ⟨b22,e22⟩ := row22 (n:=6) ho h (by omega)
  obtain ⟨b13,e13⟩ := row13 (n:=6) ho h (by omega)

  rw [crest,neg_eq_zero] at hz
  have ecrest := congrArg (fun P : Form k => tube α β (iter 0 5 P)) hz
  simp only [iter_plus,iter_scalar,iter_null,map_zero,map_add,map_mul,map_ofNat,←iter_next 0,
    Nat.reduceAdd] at ecrest
  simp only [pair,term,Nat.reduceSub,iter_pd 1 0,←iter_next 0,Nat.reduceAdd,iter_zero,
    iter_one 1,Nat.cast_zero,zero_mul,show Nat.choose 5 1=5 by decide,
    show Nat.choose 5 2=10 by decide,
    show Nat.choose 5 3=10 by decide,
    show Nat.choose 5 4=5 by decide,
    show Nat.choose 5 5=1 by decide,
    show Nat.choose 5 6=0 by decide,
    show Nat.choose 6 1=6 by decide,
    show Nat.choose 6 2=15 by decide,
    show Nat.choose 6 3=20 by decide,
    show Nat.choose 6 4=15 by decide,
    show Nat.choose 6 5=6 by decide,
    show Nat.choose 6 6=1 by decide,
    show Nat.choose 7 2=21 by decide,
    show Nat.choose 7 3=35 by decide,
    show Nat.choose 7 4=35 by decide,
    show Nat.choose 7 5=21 by decide,
    show Nat.choose 7 6=7 by decide,
    show Nat.choose 8 5=56 by decide,
    show Nat.choose 8 6=28 by decide,Nat.choose_zero_right,Nat.cast_ofNat,Nat.cast_one] at e e1 e2 e111 e12 e3 e112 e22 e13
  apply strip_unit (small_unit (n:=504) (by decide) (by decide))
  rw [Nat.cast_ofNat]
  refine ⟨1 * b + (-6) * b1 + (-10) * b2 + 7 * b111 + 42 * b12 + 10 * b3 + (-21) * b112 + (-7) * b22 + (-21) * b13,?_⟩
  linear_combination 1 * e + (-6) * e1 + (-10) * e2 + 7 * e111 + 42 * e12 + 10 * e3 + (-21) * e112 + (-7) * e22 + (-21) * e13 + 7 * ecrest

theorem crest_twice7 (h : lineX α^m ∣ tube α β H) (hm : 7 ≤ m)
    (ho : Raw.index H ≤ 6) (hz : crest H = 0)
    (hd : (pd 3 (pd 3 H)).totalDegree ≤ 5) :
    lineX α^2 ∣ pd 3 (pd 3 H) := by
  have hr : Raw.index (pd 3 (pd 3 H)) ≤ 0 := index_lo 3 (index_lo 3 ho)
  refine lift_dvd (β:=β) hr hd (by decide) ?_
  intro j hj
  by_cases hj₁ : j=5
  · rw [hj₁]
    exact floor7t ho h hm hz
  by_cases hj₂ : j=4
  · rw [hj₂]
    exact floor6w ho h hm
  exact twice_low hr (partial_drop (partial_drop h)) (by omega)


theorem crest_twice8 (h : lineX α^m ∣ tube α β H) (hm : 8 ≤ m)
    (ho : Raw.index H ≤ 6) (hz : crest H = 0)
    (hd : (pd 3 (pd 3 H)).totalDegree ≤ 6) :
    lineX α^2 ∣ pd 3 (pd 3 H) := by
  have hr : Raw.index (pd 3 (pd 3 H)) ≤ 0 := index_lo 3 (index_lo 3 ho)
  refine lift_dvd (β:=β) hr hd (by decide) ?_
  intro j hj
  by_cases hj₁ : j=6
  · rw [hj₁]
    exact floor8t ho h hm hz
  by_cases hj₂ : j=5
  · rw [hj₂]
    exact floor7w ho h hm
  exact twice_low hr (partial_drop (partial_drop h)) (by omega)


end Triple
end Aster71.Contact
end
end

section
-- TripleBudget




set_option linter.all false
set_option Elab.async false
set_option autoImplicit false
set_option maxHeartbeats 420000
set_option maxRecDepth 24000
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

namespace Triple
local notation "pd" => MvPolynomial.pderiv


variable [CharP k 2130706433]

variable {ι : Type} [Fintype ι] {pin msg : ι → k} {μ : ι → ℕ}

theorem high_floor (hi : Function.Injective pin) (hc : Fintype.card ι=262144)
    (hp : ∀ i,Precision (pin i) (msg i) H (μ i))
    (hu : Raw.index H=6) (ht : Clipped.endWeight H=2) (hz : crest H=0)
    (hd : (pd 3 (pd 3 H)).totalDegree=n) (hl : 3≤n) (hr : n≤9) (d : ℕ) :
    262144 + d*(n+2) ≤ (∑ i,(n-μ i)) + altitude d H := by
  have hn := twice_ne ht
  obtain ⟨x,hx,he⟩ := (pd 3 (pd 3 H)).support.exists_mem_eq_sup (support_nonempty.mpr hn)
    (fun y => y.degree)
  have hx' : x.degree=n := he.symm.trans hd
  let v := fun i => if n ≤ μ i then 1 else (0:ℕ)
  have hv : 262144 ≤ (∑ i,(n-μ i)) + ∑ i,v i := by
    have he : 262144 = ∑ _i : ι,(1:ℕ) := by simp [hc]
    rw [←sum_add_distrib,he]
    exact sum_le_sum (fun i _ => by unfold v;split <;> omega)
  have bound := roots_bound (J:=univ) (μ:=v) hi (mem_support_iff.mp hx) (fun i _ => by
    unfold v
    split
    next hii =>
      apply line_coeff.mp _ x
      rw [pow_one]
      exact crest_flat (hp i).divides hii (by omega) (by omega) hu.le hz hd.le
    rw [pow_zero];exact one_dvd _)
  have he' := Raw.ceiling d _ x hx
  rw [hx'] at he'
  have hs := twice_height hn d
  rw [mul_add,mul_comm d 2]
  omega

end Triple
end Aster71.Contact
end

set_option autoImplicit false
set_option maxHeartbeats 2100000
set_option maxRecDepth 24000
set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSectionVars false
noncomputable section
namespace Aster71.Swell

open Finset
open scoped Classical
variable {a b c d e h i j l m n p q r s t u v w : ℕ}

open MvPolynomial Module Koala73.Geometry Koala73.Loom
open Layers Raw Census Contact Banner Tests
open ProximityPrize.Benchmark Koala73.Protocol
open scoped Pointwise
local notation "Coord" => Fin 4
variable {k : Type} [Field k] {fam : Family} {ρ : K →+* k} {z : K}
  {R H : Form k} {D : Polynomial k} {S : Axis k} {δ γ : ℕ}
  {μ : I → ℕ} {J : Finset I} {P : Polynomial k}

variable {E Φ : Type} [Field E] [Field Φ] [Algebra E Φ]
  [Algebra (Polynomial k) E] [IsFractionRing (Polynomial k) E]
  [CharP k 2130706433] [CharP E 2130706433] [Infinite E]
  {φ : MvPolynomial Coord E →ₐ[E] Φ}
  {y : Polynomial Φ}

local notation "toE" => MvPolynomial.map (σ:=Coord) (algebraMap (Polynomial k) E)
local notation "jets" => fieldJet E ρ fam

open Aster71.Contact.Triple


local notation "pd" => MvPolynomial.pderiv


theorem Trace.floor_reserve (τ : Trace ρ fam D S) (g : Inlet ρ fam R E)
    (hh : PrimeCase fam jets R H) (hu : Raw.index H=6)
    (ht : Clipped.endWeight H=2)
    (hp : ∀ i,Precision (grid ρ i) (word ρ fam i) H (μ i))
    (M : ℕ) (hm : 7≤M) (hu' : M≤8) (hb : H.totalDegree ≤ M+2) :
    (if M=7 then 1284933+3*D.natDegree else 1441783+9*D.natDegree) ≤
      (∑ i,(M-μ i)) + altitude (131071+D.natDegree) H := by
  have short := τ.short
  by_cases hz : crest H = 0
  case neg =>
    have := τ.crest_reserve g hh hu hz hp M hu'
    split <;> omega
  let F := pd 3 (pd 3 H)
  have hd : F.totalDegree ≤ M := (degree_step 3 (degree_step 3 hb)).trans (by omega)
  by_cases hhigh : M-1≤F.totalDegree
  · have hh' := high_floor (grid_inj ρ) IRSProfile.card_index hp hu ht hz
      (show (pd 3 (pd 3 H)).totalDegree=F.totalDegree by rfl) (by omega) (by omega)
      (131071+D.natDegree)
    have ha := sum_le_sum (s:=univ) (fun i _ => Nat.sub_le_sub_right hd (μ i))
    refine le_trans ?_ (hh'.trans (Nat.add_le_add_right ha _))
    have hv := Nat.mul_le_mul (le_refl (131071+D.natDegree))
      (show M+1≤F.totalDegree+2 by omega)
    rw [Nat.mul_add, mul_comm _ M] at hv
    interval_cases M <;> split <;> omega
  have hl : F.totalDegree ≤ M-2 := by omega
  have hn : F ≠ 0 := twice_ne ht
  have hw : Raw.index F ≤ 0 := index_lo 3 (index_lo 3 hu.le)
  have hd : ¬ H ∣ F := by
    intro h
    have := Raw.index_factor hn h
    omega
  obtain ⟨table⟩ := g.table
  have hex : ∃ z∈fam.labels, eval (state ((fam.g z).map ρ)) F ≠ 0 := by
    by_contra! he
    exact hh.high.not_ge (regular_section hh.toRich table.toSetup
      (full_box.mpr ⟨hl.trans (by omega : M-2≤247),hw.trans (by decide : 0≤106)⟩)
      hd (fun z hz _ _ => he z hz)).le
  obtain ⟨z,hz',hne⟩ := hex
  obtain ⟨J,hc,hs⟩ := chosen ρ fam hz'
  have hdeg := read_degree (P:=(fam.g z).map ρ) ((Polynomial.natDegree_map_le ..).trans (τ.fits z hz')) F
  let v := fun i => if i ∈ J then μ i-2 else min (μ i-(M-2)) 2
  have hroot (i : I) : localX (grid ρ i)^v i ∣ eval (state ((fam.g z).map ρ)) F := by
    unfold v
    split
    next hi =>
      apply read_order (hs i hi)
      simpa only [Nat.sub_sub] using partial_drop (partial_drop (hp i).divides)
    have hdiv : lineX (grid ρ i)^min (μ i-(M-2)) 2 ∣ F := by
      by_cases h9 : M ≤ μ i
      · rw [min_eq_right (by omega : 2≤μ i-(M-2))]
        interval_cases M
        · exact crest_twice7 (hp i).divides h9 hu.le hz hl
        exact crest_twice8 (hp i).divides h9 hu.le hz hl
      by_cases h8 : M-1 ≤ μ i
      · rw [show min (μ i-(M-2)) 2 = 1 by omega,pow_one]
        exact crest_flat (hp i).divides (by omega : M-2≤μ i) (by omega) (by omega) hu.le hz hl
      rw [show min (μ i-(M-2)) 2 = 0 by omega,pow_zero]
      exact one_dvd _
    obtain ⟨G,hG⟩ := hdiv
    rw [hG,map_mul,map_pow,lineX,eval_C]
    exact dvd_mul_right _ _
  have hr := (roots_bound (J:=univ) (μ:=v) (grid_inj ρ) hne (fun i _ => hroot i)).trans hdeg
  have hsum : 2*262144+(M-4)*178344 ≤ (∑ i,(M-μ i)) + ∑ i,v i := by
    have hu' : (∑ _ : I,(2:ℕ)) = 2*262144 := by simp [IRSProfile.card_index]
    have hj : (∑ i : I, if i∈J then M-4 else (0:ℕ)) = (M-4)*178344 := by
      rw [←sum_filter,filter_mem_eq_inter,univ_inter,sum_const,hc,smul_eq_mul,mul_comm]
    rw [←hu',←hj,←sum_add_distrib,←sum_add_distrib]
    exact sum_le_sum (fun i _ => by unfold v;split <;> omega)
  have he : altitude (131071+D.natDegree) F + 2*(131071+D.natDegree) ≤
      altitude (131071+D.natDegree) H := twice_height hn _
  split <;> omega

end Aster71.Swell
end
end

section
-- QuadCost


set_option linter.all false
set_option Elab.async false
set_option autoImplicit false

section QuadCost
set_option autoImplicit false
set_option maxHeartbeats 420000
set_option maxRecDepth 24000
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

namespace Triple
local notation "pd" => MvPolynomial.pderiv

theorem flat_fourth {hmax : ℕ} (hu : Raw.index H ≤ 6) (hd : H.totalDegree ≤ hmax) :
    (fourth H).totalDegree ≤ hmax ∧ Raw.index (fourth H) ≤ 0 := by
  have drop (i : Coord) (F : Form k) : (pd i F).totalDegree ≤ F.totalDegree := by
    apply Finset.sup_le
    intro x hx
    have he := mem_support_iff.mp hx
    rw [coeff_pderiv] at he
    have hl : (x+Finsupp.single i 1).degree ≤ F.totalDegree :=
      le_totalDegree (mem_support_iff.mpr (left_ne_zero_of_mul he))
    rw [map_add Finsupp.degree] at hl
    exact (Nat.le_add_right _ _).trans hl

  have hd' (i j q o : Coord) : (pd i (pd j (pd q (pd o H)))).totalDegree ≤ hmax :=
    (drop i _).trans ((drop j _).trans ((drop q _).trans ((drop o _).trans hd)))
  have hb (i j q o : Coord) (hv : i.val+j.val+q.val+o.val=6) :
      pd i (pd j (pd q (pd o H))) ∈ box k hmax 0 0 := by
    have ht := index_lo i (index_lo j (index_lo q (index_lo o hu)))
    exact full_box.mpr ⟨hd' _ _ _ _,by omega⟩
  apply full_box.mp
  unfold fourth
  have step (i j q o : Coord) (hv : i.val+j.val+q.val+o.val=6) (t : ℕ) :
      (t:Form k)* pd i (pd j (pd q (pd o H))) ∈ box k hmax 0 0 := by
    induction t with
    | zero => rw [Nat.cast_zero,zero_mul];exact Submodule.zero_mem _
    | succ t ih => rw [Nat.cast_succ,add_mul,one_mul];exact Submodule.add_mem _ ih (hb i j q o hv)
  exact (Submodule.add_mem _
    (Submodule.add_mem _
    (Submodule.add_mem _
    (Submodule.add_mem _
    (by simpa only [Nat.cast_ofNat] using step 1 1 2 2 (by decide) 24)
    (by simpa only [Nat.cast_ofNat] using step 0 2 2 2 (by decide) 32))
    (by simpa only [Nat.cast_ofNat] using step 1 1 1 3 (by decide) 24))
    (by simpa only [Nat.cast_ofNat] using step 0 1 2 3 (by decide) 288))
    (by simpa only [Nat.cast_ofNat] using step 0 0 3 3 (by decide) 216))

theorem fourth_height {P : Polynomial k} (hp : P.natDegree≤d)
    (hn : eval (state P) (fourth H) ≠ 0) :
    (eval (state P) (fourth H)).natDegree+4*d ≤ altitude d H := by
  have drop (i j q o : Coord) (hh : pd i (pd j (pd q (pd o H))) ≠ 0) :
      altitude d (pd i (pd j (pd q (pd o H)))) + 4*d ≤ altitude d H := by
    have he : pd j (pd q (pd o H)) ≠ 0 := fun h => hh (by rw [h,map_zero])
    have he' : pd q (pd o H)≠0 := fun h => he (by rw [h,map_zero])
    have he'' : pd o H≠0 := fun h => he' (by rw [h,map_zero])
    have h₀ := partial_height i hh d
    have h₁ := partial_height j he d
    have h₂ := partial_height q he' d
    have h₃ := partial_height o he'' d
    omega
  have term (i j q o : Coord) (n : ℕ) :
      (eval (state P) ((n:Form k)*pd i (pd j (pd q (pd o H))))).natDegree ≤ altitude d H-4*d := by
    by_cases he : pd i (pd j (pd q (pd o H)))=0
    · simp [he]
    have ht := drop i j q o he
    have h₃ := read_degree hp (pd i (pd j (pd q (pd o H))))
    rw [map_mul,map_natCast]
    refine Polynomial.natDegree_mul_le.trans ?_
    rw [←map_natCast (Polynomial.C (R:=k)),Polynomial.natDegree_C]
    omega
  have hm : 4*d ≤ altitude d H := by
    by_contra! he
    have hz (i j q o : Coord) : pd i (pd j (pd q (pd o H)))=0 := by
      by_contra hv
      have := drop i j q o hv
      omega
    exact hn (by simp only [fourth,hz,mul_zero,add_zero,map_zero])
  apply (Nat.le_sub_iff_add_le hm).mp
  rw [fourth,map_add,map_add,map_add,map_add]
  exact ((Polynomial.natDegree_add_le ..).trans <| max_le
    ((Polynomial.natDegree_add_le ..).trans <| max_le
    ((Polynomial.natDegree_add_le ..).trans <| max_le
    ((Polynomial.natDegree_add_le ..).trans <| max_le
    (by simpa only [Nat.cast_ofNat] using term 1 1 2 2 24)
    (by simpa only [Nat.cast_ofNat] using term 0 2 2 2 32))
    (by simpa only [Nat.cast_ofNat] using term 1 1 1 3 24))
    (by simpa only [Nat.cast_ofNat] using term 0 1 2 3 288))
    (by simpa only [Nat.cast_ofNat] using term 0 0 3 3 216))
end Triple
end Aster71.Contact
end
end QuadCost

section QuadReserve
set_option autoImplicit false
set_option maxHeartbeats 2100000
set_option maxRecDepth 24000
set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSectionVars false
noncomputable section
namespace Aster71.Swell

open Finset
open scoped Classical
variable {a b c d e h i j l m n p q r s t u v w : ℕ}

open MvPolynomial Module Koala73.Geometry Koala73.Loom
open Layers Raw Census Contact Banner Tests
open ProximityPrize.Benchmark Koala73.Protocol
open scoped Pointwise
local notation "Coord" => Fin 4
variable {k : Type} [Field k] {fam : Family} {ρ : K →+* k} {z : K}
  {R H : Form k} {D : Polynomial k} {S : Axis k} {δ γ : ℕ}
  {μ : I → ℕ} {J : Finset I} {P : Polynomial k}

variable {E Φ : Type} [Field E] [Field Φ] [Algebra E Φ]
  [Algebra (Polynomial k) E] [IsFractionRing (Polynomial k) E]
  [CharP k 2130706433] [CharP E 2130706433] [Infinite E]
  {φ : MvPolynomial Coord E →ₐ[E] Φ}
  {y : Polynomial Φ}

local notation "toE" => MvPolynomial.map (σ:=Coord) (algebraMap (Polynomial k) E)
local notation "jets" => fieldJet E ρ fam

open Aster71.Contact.Triple

theorem Trace.fourth_reserve (τ : Trace ρ fam D S) (g : Inlet ρ fam R E)
    (hh : PrimeCase fam jets R H) (hu : Raw.index H=6) (hn : fourth H≠0)
    (hp : ∀ i,Precision (grid ρ i) (word ρ fam i) H (μ i)) (M : ℕ) (hM : M≤9) :
    (M-3)*178344+4*(131071+D.natDegree) ≤
      (∑ i,(M-μ i)) + altitude (131071+D.natDegree) H := by
  obtain ⟨hb,hw⟩ := flat_fourth hu.le (hh.toAtom.degree g.seed)
  have hd : ¬ H ∣ fourth H := by
    intro h
    have := Raw.index_factor hn h
    omega
  obtain ⟨table⟩ := g.table
  have hex : ∃ z∈fam.labels, eval (state ((fam.g z).map ρ)) (fourth H) ≠ 0 := by
    by_contra! he
    exact hh.high.not_ge (regular_section hh.toRich table.toSetup
      (full_box.mpr ⟨hb,hw.trans (by decide : 0≤106)⟩) hd (fun z hz _ _ => he z hz)).le
  obtain ⟨z,hz,hne⟩ := hex
  obtain ⟨J,hc,hs⟩ := chosen ρ fam hz
  have hdeg := fourth_height ((Polynomial.natDegree_map_le ..).trans (τ.fits z hz)) hne
  have hr := roots_bound (J:=J) (μ:=fun i => min (μ i) 9-3) (grid_inj ρ) hne
    (fun i hi => read_order (hs i hi) (fourth_drop hu.le (hp i).divides))
  have hsum : (M-3)*178344 ≤ (∑ i∈J,(M-μ i)) + ∑ i∈J,(min (μ i) 9-3) := by
    rw [←hc,mul_comm (M-3),←smul_eq_mul,←sum_const,←sum_add_distrib]
    exact sum_le_sum (fun i _ => by omega)
  have hfull := sum_le_univ_sum_of_nonneg (s:=J) (f:=fun i => M-μ i) (fun _ => Nat.zero_le _)
  refine (Nat.add_le_add_right hsum _).trans ?_
  rw [Nat.add_assoc]
  exact Nat.add_le_add hfull ((Nat.add_le_add_right hr _).trans hdeg)

end Aster71.Swell
end
end QuadReserve
end

section
set_option linter.all false
set_option Elab.async false
set_option autoImplicit false
section
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1982000
set_option maxRecDepth 22000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Swell

open Finset
open scoped Classical
variable {a b c d e h i j l m n p q r s t u v w : ℕ}

open MvPolynomial Module Koala73.Geometry Koala73.Loom
open Layers Raw Census Contact Banner Tests
open ProximityPrize.Benchmark Koala73.Protocol
open scoped Pointwise
local notation "Coord" => Fin 4
variable {k : Type} [Field k] {fam : Family} {ρ : K →+* k} {z : K}
  {R H : Form k} {D : Polynomial k} {S : Axis k} {δ γ : ℕ}
  {μ : I → ℕ} {J : Finset I} {P : Polynomial k}

variable {E Φ : Type} [Field E] [Field Φ] [Algebra E Φ]
  [Algebra (Polynomial k) E] [IsFractionRing (Polynomial k) E]
  [CharP k 2130706433] [CharP E 2130706433] [Infinite E]
  {φ : MvPolynomial Coord E →ₐ[E] Φ}
  {y : Polynomial Φ}

local notation "toE" => MvPolynomial.map (σ:=Coord) (algebraMap (Polynomial k) E)
local notation "jets" => fieldJet E ρ fam


open Clipped Bevel Aster71.Contact.Triple
local notation "pd" => MvPolynomial.pderiv


theorem Trace.strong_low (τ : Trace ρ fam D S) (g : Inlet ρ fam R E)
    (hh : PrimeCase fam jets R H) (hu : Raw.index H=6)
    (ht : Clipped.endWeight H=2) (hz : crest H = 0)
    (hp : ∀ i,Precision (grid ρ i) (word ρ fam i) H (μ i))
    (hdeg : (pd 3 (pd 3 H)).totalDegree≤6) :
    1463331 ≤ (∑ i,(8-μ i)) + altitude (131071+D.natDegree) H := by
  let F := pd 3 (pd 3 H)
  suffices ∀ M : ℕ, 7≤M → M≤8 → F.totalDegree≤M-2 →
      2*262144+(M-4)*178344+2*131071 ≤
        (∑ i,(M-μ i)) + altitude (131071+D.natDegree) H from
    le_trans (by decide) (this 8 (by decide) (by decide) hdeg)
  intro M hm hu' hl
  have hn : F ≠ 0 := twice_ne ht
  have hw : Raw.index F ≤ 0 := index_lo 3 (index_lo 3 hu.le)
  have hd : ¬ H ∣ F := by
    intro h
    have := Raw.index_factor hn h
    omega
  obtain ⟨table⟩ := g.table
  have hex : ∃ z∈fam.labels, eval (state ((fam.g z).map ρ)) F ≠ 0 := by
    by_contra! he
    exact hh.high.not_ge (regular_section hh.toRich table.toSetup
      (full_box.mpr ⟨hl.trans (by omega : M-2≤247),hw.trans (by decide : 0≤106)⟩)
      hd (fun z hz _ _ => he z hz)).le
  obtain ⟨z,hz',hne⟩ := hex
  obtain ⟨J,hc,hs⟩ := chosen ρ fam hz'
  have hdeg := read_degree (P:=(fam.g z).map ρ) ((Polynomial.natDegree_map_le ..).trans (τ.fits z hz')) F
  let v := fun i => if i ∈ J then μ i-2 else min (μ i-(M-2)) 2
  have hroot (i : I) : localX (grid ρ i)^v i ∣ eval (state ((fam.g z).map ρ)) F := by
    unfold v
    split
    next hi =>
      apply read_order (hs i hi)
      simpa only [Nat.sub_sub] using partial_drop (partial_drop (hp i).divides)
    have hdiv : lineX (grid ρ i)^min (μ i-(M-2)) 2 ∣ F := by
      by_cases h9 : M ≤ μ i
      · rw [min_eq_right (by omega : 2≤μ i-(M-2))]
        interval_cases M
        · exact crest_twice7 (hp i).divides h9 hu.le hz hl
        exact crest_twice8 (hp i).divides h9 hu.le hz hl
      by_cases h8 : M-1 ≤ μ i
      · rw [show min (μ i-(M-2)) 2 = 1 by omega,pow_one]
        exact crest_flat (hp i).divides (by omega : M-2≤μ i) (by omega) (by omega) hu.le hz hl
      rw [show min (μ i-(M-2)) 2 = 0 by omega,pow_zero]
      exact one_dvd _
    obtain ⟨G,hG⟩ := hdiv
    rw [hG,map_mul,map_pow,lineX,eval_C]
    exact dvd_mul_right _ _
  have hr := (roots_bound (J:=univ) (μ:=v) (grid_inj ρ) hne (fun i _ => hroot i)).trans hdeg
  have hsum : 2*262144+(M-4)*178344 ≤ (∑ i,(M-μ i)) + ∑ i,v i := by
    have hu' : (∑ _ : I,(2:ℕ)) = 2*262144 := by simp [IRSProfile.card_index]
    have hj : (∑ i : I, if i∈J then M-4 else (0:ℕ)) = (M-4)*178344 := by
      rw [←sum_filter,filter_mem_eq_inter,univ_inter,sum_const,hc,smul_eq_mul,mul_comm]
    rw [←hu',←hj,←sum_add_distrib,←sum_add_distrib]
    exact sum_le_sum (fun i _ => by unfold v;split <;> omega)
  have he : altitude (131071+D.natDegree) F + 2*(131071+D.natDegree) ≤
      altitude (131071+D.natDegree) H := twice_height hn _
  omega

theorem Trace.nine_quota (τ : Trace ρ fam D S) (g : Inlet ρ fam R E)
    (hh : PrimeCase fam jets R H) (hu : Raw.index H = 6)
    (ht : Clipped.endWeight H=2) (hb : H.totalDegree = 9) :
    ∃ χ : ℕ, (χ=0 ∨ χ=3 ∨ χ=5) ∧ (χ=0 → fourth H≠0) ∧
      ∀ μ : I → ℕ, (∀ i,Precision (grid ρ i) (word ρ fam i) H (μ i)) →
      ∀ M, quota χ H.totalDegree M ≤ (∑ i,(M-μ i)) + altitude (131071+D.natDegree) H := by
  let F := pd 3 (pd 3 H)
  have hdeg : F.totalDegree ≤ 7 := degree_step 3 (degree_step 3 hb.le)
  let χ : ℕ := if fourth H ≠ 0 then 0 else if crest H=0 ∧ F.totalDegree=7 then 5 else 3
  have hc : χ=0 ∨ χ=3 ∨ χ=5 := by unfold χ; split_ifs <;> simp
  have live : χ=0 → fourth H≠0 := by unfold χ; split_ifs <;> simp_all
  refine ⟨χ,hc,live,?_⟩
  intro μ hp M
  unfold quota
  split
  next h =>
    split
    next ht' =>
      obtain ⟨hχ,rfl⟩ := ht'
      have hn : crest H = 0 ∧ F.totalDegree = 7 := by
        unfold χ at hχ
        split_ifs at hχ <;> simp_all
      exact le_trans (by omega) (high_floor (grid_inj ρ) IRSProfile.card_index hp hu ht hn.1
        hn.2 (by decide) (by decide) (131071+D.natDegree))
    exact (Nat.add_le_add (le_refl _) (Nat.mul_le_mul_left 2 (Nat.le_add_right _ _))).trans
      (τ.second_reserve g hh hu ht hp M h.2)
  split
  next h =>
    subst M
    split
    · omega
    split
    next h3 =>
      by_cases hz : crest H=0
      · have hd : F.totalDegree≤6 := by
          unfold χ at h3
          split_ifs at h3 <;> simp_all <;> omega
        exact le_trans (by decide) (τ.strong_low g hh hu ht hz hp hd)
      exact le_trans (by omega) (τ.crest_reserve g hh hu hz hp 8 le_rfl)
    split
    · have hq := τ.floor_reserve g hh hu ht hp 8 (by decide) le_rfl (by omega)
      norm_num at hq
      omega
    exact Nat.zero_le _
  split
  next h =>
    subst M
    split
    next hχ =>
      have hz : fourth H=0 := by
        by_contra hn
        have he : χ=0 := by simp [χ,hn]
        omega
      exact le_trans (by omega) (τ.fourth_low_reserve g hh hu ht hz hdeg hp)
    split
    next hχ =>
      exact le_trans (by omega) (τ.fourth_reserve g hh hu (live hχ) hp 9 le_rfl)
    exact Nat.zero_le _
  exact Nat.zero_le _

end Aster71.Swell
end
end
end

section
-- TiltSelect

set_option linter.all false
set_option Elab.async false
set_option autoImplicit false
set_option linter.unusedSectionVars false

section
/-! Every interpolated polynomial must exhaust the regular_tilt sample budget. -/
set_option maxHeartbeats 950000
set_option maxRecDepth 14000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Swell.Tilt
open Deck
open Gauge
open Pool
open Finset Module
open scoped Classical Pointwise

variable {E Φ : Type} [Field E] [Field Φ] [Algebra E Φ]
  {S T U V W A B : Submodule E Φ} {f g h : Polynomial Φ}
  {a b c d e i j k l m n p q r s t : ℕ}
  {x y z : Φ}

variable {v : Scale Φ} {q₀ q₁ μ η α β γ ω τ κ r₀ : ℚ} {δ : Derivation ℤ Φ Φ}

open MvPolynomial Koala73.Geometry
local notation "Coord" => Fin 4
variable {φ : MvPolynomial Coord E →ₐ[E] Φ} {u : Coord → E}
  {P Q H : MvPolynomial Coord E}
  {D : Derivation ℤ (MvPolynomial Coord E) (MvPolynomial Coord E)}

variable {w₁ w₂ : Coord → ℕ} {w w' : ℕ} {B₀ : Box Coord}

open Koala73.Protocol
open Layers Census

variable {ι : Coord} {ν : Coord →₀ ℕ}

variable {d₀ : Derivation ℤ E E} {D₀ δ₀ η₀ : Derivation ℤ Φ Φ}

variable {family : Family} {J : K → Coord → E} {I₀ : Finset K} {ξ : K →+* E}
    {B₁ : Box Coord} {u₀ : E} {b₀ u₁ : ℕ} {r₁ : Rate} {basis : family.Basis}

open Tests
variable {k₀ : Type} [Field k₀] [Algebra (Polynomial k₀) E]
  [IsFractionRing (Polynomial k₀) E] [Infinite E] [CharP E 2130706433]
local notation "toE" => MvPolynomial.map (σ:=Coord) (algebraMap (Polynomial k₀) E)

theorem fuel_le (hx : floorCash u₁≤fuel b u₁) :
    1000000*((fuel b u₁:ℚ)+18)+Layers.discard b u₁ ≤ budget b u₁ := by
  have h : 720*(1000000*(fuel b u₁+18))+Tests.fee b u₁ b u₁≤720*budget b u₁ := by
    unfold fuel at *
    unfold floorCash at hx
    split at hx <;> omega
  have h' : 720*(1000000*((fuel b u₁:ℚ)+18))+(Tests.fee b u₁ b u₁:ℚ)≤720*(budget b u₁:ℚ) := by
    exact_mod_cast h
  rw [fee_eq] at h'
  unfold Layers.discard
  linarith only [h']
theorem fuel_price (h : Full family J H b u₁ I₀) (g : Concrete k₀ family J)
    (hn : budget b u₁<I₀.card) (hx : floorCash u₁≤fuel b u₁) :
    1000000*((fuel b u₁:ℚ)+18) < (clearSet H J I₀).card ∧
    60000000000000000 ≤ (clearSet H J I₀).card ∧
      (vertical u₁ ≤ 7 ∨ 90000000000000000 ≤ (clearSet H J I₀).card) := by
  have hs := h.singular g.toSetup
  have hc : ((I₀.filter (fun z => eval (J z) (pderiv 3 H)=0)).card:ℚ) +
      (clearSet H J I₀).card = I₀.card := by
    exact_mod_cast card_filter_add_card_filter_not (s:=I₀)
      (fun z => eval (J z) (pderiv 3 H)=0)
  have ht : 1000000*((fuel b u₁:ℚ)+18) < (clearSet H J I₀).card := by
    linarith only [hs,hc,fuel_le hx,(Nat.cast_lt.mpr hn : (budget b u₁:ℚ)<I₀.card)]
  refine ⟨ht,?_⟩
  have h₁ : 1000000*(fuel b u₁+18) < (clearSet H J I₀).card := by exact_mod_cast ht
  unfold floorCash at hx
  split at hx
  next he => exact ⟨by omega,Or.inl (by rw [he];decide)⟩
  exact ⟨by omega,Or.inr (by omega)⟩

theorem regular_tilt (h : Full family J H b u₁ I₀) (g : Concrete k₀ family J)
    (hn : budget b u₁<I₀.card) (hx : floorCash u₁≤fuel b u₁)
    (hp : core b u₁) (hr : ShortEq k₀ H) (hu6 : u₁=6)
    (hφ : Banner.principal φ H) (hf : Fractions φ.toRingHom) :
    ∃ (B₁ : Box Coord) (v₀ : K → Scale Φ),Tile B₁ (horizontal b u₁) (vertical u₁) ∧
      Setting B₁ H φ b u₁ 6 (clearSet H J I₀) J v₀ ((rate b u₁:ℚ)^2) (117445/6) := by
  have hs : clearSet H J I₀⊆I₀ := filter_subset _ _
  have ht := (fuel_price h g hn hx).2
  have hh := h.restrict hs (card_pos.mp (by have := ht.1;omega))
  have he : ∀ z∈clearSet H J I₀,eval (J z) (pderiv 3 H)≠0 := fun z hz => (mem_filter.mp hz).2
  obtain ⟨_,_,_,_,hv,hs',_⟩ := bounds hp
  obtain ⟨B,hB⟩ := tile hv hs'
  have hT := tile_rates hh g hp hB (by have := ht.1;omega) (by rw [hu6];have := ht.1;have := (bounds hp).2.1;norm_num [vertical];omega) hr he
  obtain ⟨v,hv⟩ := has_setting (A₀:=((rate b u₁:ℚ)^2)) (l₀:=6) hφ hf
    (h.model hB.toRoom) (by decide) (by simpa only [Nat.cast_ofNat] using hT) he
  exact ⟨B,v,hB,hv⟩

theorem selectD {z₀ p₀ r₂ : ℕ} (hh : Full family J H b u₁ I₀) (g : Concrete k₀ family J)
    (hn : budget b u₁<I₀.card) (hx : floorCash u₁≤fuel b u₁)
    (hp : core b u₁) (hr : ShortEq k₀ H)
    (hφ : Banner.principal φ H) (hf : Fractions φ.toRingHom)
    (ρ : K→+*k₀) (h₀ : h≠0) (hroof : h∈DoubleCut.roofC φ l a w z₀ p₀ r₂ (n+1))
    (hM : r₂=2 ∨ r₂=3) (hW : DoubleCut.spanIndex r₂ H = 2*r₂) (h₆ : u₁=6)
    (hsmall : b*a<2130706433) (hl : l<18000000)
    (hμ : 0<μ) (hk : (k:ℚ)<τ) (hτ : τ≤l)
    (hu : u₁*n<6*radius u₁*(k+1))
    (hslant : ∀z∈clearSet H J I₀,slanted φ (J z) μ τ (algebraMap E Φ (lifted E (ρ z))) h) :
    1000000*((fuel b u₁:ℚ)+18) < shared l k μ τ (price b u₁ a w)
      (price b u₁ (b-1) (u₁-2)) := by
  let _ : CharP Φ 2130706433 := charP_of_injective_ringHom (algebraMap E Φ).injective _
  have hsep : φ (pderiv 3 H)≠0 := fun he =>
    partial_out hh.derivative (Ideal.mem_span_singleton.mpr ((hφ _).mp he))
  obtain ⟨δ,hd⟩ := has_shift hφ hf g.d
  obtain ⟨B,v,hB,hSet⟩ := regular_tilt hh g hn hx hp hr h₆ hφ hf
  have hv : Plane.Multiplicity φ δ (radius u₁) := by
    rw [h₆]
    exact Plane.single φ δ
  have hb : H.totalDegree<2130706433 := hh.degree.le.trans_lt (hh.small.trans_lt (by decide))
  rw [←hh.degree] at hsmall
  have hu' : 6*n < 6*radius u₁*(k+1) := by simpa only [h₆] using hu
  have hguard := Plane.pair_guarded hφ hf hsep hd hb hsmall hv hu' h₀ hroof hM hW
  have hfull : h∈Banner.roof φ l a w (w+1) := by
    refine (Banner.palette_mono le_rfl (Submodule.map_mono ?_)) hroof
    intro F hF
    refine Banner.tail_mem.mpr fun x hx => ?_
    obtain ⟨h1,h2,_,_,_⟩ := DoubleCut.strip_memC.mp (DoubleCut.tail_memC.mp hF x hx)
    refine Banner.strip_mem.mpr ⟨h1,h2,?_⟩
    rw [Banner.tail_eq]
    rw [Contact.ord_eq] at h2
    omega
  obtain ⟨_,_,hu₀,_,_,_,hs,ht,_⟩ := bounds hp
  let ζ : K →+* E := (lifted E).comp ρ
  have hz : ∀ z,g.d (ζ z)=0 := fun _ => g.properties.deriv.constant _
  have hsum := hSet.combined hf hd ζ.injective hz
    (fun z he => g.jets.aligned z (hh.inside (mem_filter.mp he).1))
    le_rfl (show u₁-3+1 ≤ u₁-2 by omega) h₀ hfull (hl.trans (by decide)) hμ hk hτ hguard
    hslant
  rw [hB.price_eq,hB.price_eq] at hsum
  exact lt_of_lt_of_le (fuel_price hh g hn hx).1 hsum

theorem selectDF {z₀ p₀ r₂ : ℕ} (hh : Full family J H b u₁ I₀) (g : Concrete k₀ family J)
    (hn : budget b u₁<I₀.card) (hx : floorCash u₁≤fuel b u₁)
    (hp : core b u₁) (hr : ShortEq k₀ H)
    (hφ : Banner.principal φ H) (hf : Fractions φ.toRingHom)
    (ρ : K→+*k₀) (h₀ : h≠0) (hroof : h∈DoubleCut.roofC φ l a w z₀ p₀ r₂ (n+1))
    (hM : r₂=2 ∨ r₂=3) (hW : DoubleCut.spanIndex r₂ H = 2*r₂) (h₆ : u₁=6)
    (hsmall : b*a<2130706433) (hl : l<18000000)
    (hμ : 0<μ) (hk₀ : 0<k) (hk : (k:ℚ)<τ) (hτ : τ≤l)
    (hu : u₁*n<6*radius u₁*(k+1))
    (hslant : ∀z∈clearSet H J I₀,slanted φ (J z) μ τ (algebraMap E Φ (lifted E (ρ z))) h) :
    1000000*((fuel b u₁:ℚ)+18) < sharpened l k μ τ (price b u₁ a w)
      (price b u₁ (b-1) (u₁-2)) := by
  let _ : CharP Φ 2130706433 := charP_of_injective_ringHom (algebraMap E Φ).injective _
  have hsep : φ (pderiv 3 H)≠0 := fun he =>
    partial_out hh.derivative (Ideal.mem_span_singleton.mpr ((hφ _).mp he))
  obtain ⟨δ,hd⟩ := has_shift hφ hf g.d
  obtain ⟨B,v,hB,hSet⟩ := regular_tilt hh g hn hx hp hr h₆ hφ hf
  have hv : Plane.Multiplicity φ δ (radius u₁) := by
    rw [h₆]
    exact Plane.single φ δ
  have hb : H.totalDegree<2130706433 := hh.degree.le.trans_lt (hh.small.trans_lt (by decide))
  rw [←hh.degree] at hsmall
  have hu' : 6*n < 6*radius u₁*(k+1) := by simpa only [h₆] using hu
  have hguard := Plane.pair_guarded hφ hf hsep hd hb hsmall hv hu' h₀ hroof hM hW
  have hfull : h∈Banner.roof φ l a w (w+1) := by
    refine (Banner.palette_mono le_rfl (Submodule.map_mono ?_)) hroof
    intro F hF
    refine Banner.tail_mem.mpr fun x hx => ?_
    obtain ⟨h1,h2,_,_,_⟩ := DoubleCut.strip_memC.mp (DoubleCut.tail_memC.mp hF x hx)
    refine Banner.strip_mem.mpr ⟨h1,h2,?_⟩
    rw [Banner.tail_eq]
    rw [Contact.ord_eq] at h2
    omega
  obtain ⟨_,_,hu₀,_,_,_,hs,ht,_⟩ := bounds hp
  let ζ : K →+* E := (lifted E).comp ρ
  have hz : ∀ z,g.d (ζ z)=0 := fun _ => g.properties.deriv.constant _
  have hsum := hSet.facet hf hd ζ.injective hz
    (fun z he => g.jets.aligned z (hh.inside (mem_filter.mp he).1))
    le_rfl (show u₁-3+1 ≤ u₁-2 by omega) h₀ hfull (hl.trans (by decide)) hμ hk₀ hk hτ hguard
    hslant
  rw [hB.price_eq,hB.price_eq] at hsum
  exact lt_of_lt_of_le (fuel_price hh g hn hx).1 hsum

theorem rejectD {z₀ p₀ r₂ : ℕ} (hh : Full family J H b u₁ I₀) (g : Concrete k₀ family J)
    (hn : budget b u₁<I₀.card) (hp : core b u₁) (hr : ShortEq k₀ H)
    (hφ : Banner.principal φ H) (hf : Fractions φ.toRingHom)
    (ρ : K→+*k₀) (h₀ : h≠0) (hroof : h∈DoubleCut.roofC φ l a w z₀ p₀ r₂ (n+1))
    (hW : DoubleCut.spanIndex r₂ H = 2*r₂) (h₆ : u₁=6)
    (page : CardD b u₁ a w z₀ p₀ r₂ l e c)
    (hs : Mixed b u₁ a w l e u₁ n r)
    (hd : d≤1007) (he : e≤m)
    (ht : ∀z∈clearSet H J I₀,∀ i j : ℕ,47273*j+d*i≤r → hazard u₁*j≤m →
      h∈Sprig.touch φ (J z) (algebraMap E Φ (lifted E (ρ z))) i (j+1)) :
    False := by
  rcases hs with hs | hs
  · obtain ⟨k,y,hu,hy,ho⟩ := hs
    obtain ⟨κ,μ,τ,hκ,hμ,hk,hτ,ha,hb,hc,hcost⟩ := ho.slope page.positive
    refine (hcost.toll hp page.bound hμ hk).not_gt
      (selectD hh g hn page.floor hp hr hφ hf ρ h₀ hroof page.rule hW h₆ page.small page.bound
        hμ hk hτ hu ?_)
    intro z hz i j hij
    have h₁ : 0<κ := lt_of_lt_of_le (by norm_num) hκ
    have h₂ : (d:ℚ)≤κ*μ := by rw [←ha];exact_mod_cast hd
    have h₃ : κ*(μ*τ)<r+1 := hb.trans_lt hy
    have h₄ : hazard u₁*(μ*τ)≤m := hc.trans (Nat.cast_le.mpr he)
    obtain ⟨h₅,h₆⟩ := Gauge.slant_index h₁ (by exact_mod_cast hκ : (47273:ℕ)≤κ)
      h₂ hμ.le h₃ h₄ hij
    exact ht z hz i j h₅ h₆
  · obtain ⟨k,y,hu,hy,ho⟩ := hs
    obtain ⟨κ,μ,τ,hκ,hμ,hk,hτ,ha,hb,hc,hcost⟩ := ho.slope page.positive
    have hk₀ : 0<k := by exact_mod_cast ho.step
    refine (hcost.toll hp page.bound hμ hk₀ hk).not_gt
      (selectDF hh g hn page.floor hp hr hφ hf ρ h₀ hroof page.rule hW h₆ page.small page.bound
        hμ hk₀ hk hτ hu ?_)
    intro z hz i j hij
    have h₁ : 0<κ := lt_of_lt_of_le (by norm_num) hκ
    have h₂ : (d:ℚ)≤κ*μ := by rw [←ha];exact_mod_cast hd
    have h₃ : κ*(μ*τ)<r+1 := hb.trans_lt hy
    have h₄ : hazard u₁*(μ*τ)≤m := hc.trans (Nat.cast_le.mpr he)
    obtain ⟨h₅,h₆⟩ := Gauge.slant_index h₁ (by exact_mod_cast hκ : (47273:ℕ)≤κ)
      h₂ hμ.le h₃ h₄ hij
    exact ht z hz i j h₅ h₆


end Aster71.Swell.Tilt
end
end
end

section
-- TiltContact




set_option linter.all false
set_option Elab.async false
set_option autoImplicit false

section TiltContact
set_option autoImplicit false
set_option maxHeartbeats 2100000
set_option maxRecDepth 24000
set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSectionVars false
noncomputable section
namespace Aster71.Swell
open Finset
open scoped Classical
variable {a b c d e h i j l m n p q r s t u v w : ℕ}

open MvPolynomial Module Koala73.Geometry Koala73.Loom
open Layers Raw Census Contact Banner Tests
open ProximityPrize.Benchmark Koala73.Protocol
open scoped Pointwise
local notation "Coord" => Fin 4
variable {k : Type} [Field k] {fam : Family} {ρ : K →+* k} {z : K}
  {R H : Form k} {D : Polynomial k} {S : Axis k} {δ γ : ℕ}
  {μ : I → ℕ} {J : Finset I} {P : Polynomial k}

variable {E Φ : Type} [Field E] [Field Φ] [Algebra E Φ]
  [Algebra (Polynomial k) E] [IsFractionRing (Polynomial k) E]
  [CharP k 2130706433] [CharP E 2130706433] [Infinite E]
  {φ : MvPolynomial Coord E →ₐ[E] Φ}
  {y : Polynomial Φ}

local notation "toE" => MvPolynomial.map (σ:=Coord) (algebraMap (Polynomial k) E)
local notation "jets" => fieldJet E ρ fam
open Aster71.Contact.Triple Bevel Sprig
variable {ξ : ℕ}

theorem paid_points (hs : (∑ i∈J,μ i)+δ = n+γ)
    (hr : ξ≠0 → 36449 ≤ (∑ i∈J,(μ i-9))+δ)
    (hb : b+e*(n+γ)=m*J.card+h*a)
    (hc : J.card=178344) (hξe : 5*ξ≤e) :
    b+(e-5*ξ)*δ ≤ h*a+∑ i∈J, payAt m e ξ (μ i) := by
  have hh : 5*ξ*36449 ≤ 5*ξ*((∑ i∈J,(μ i-9))+δ) := by
    by_cases he : ξ=0
    · simp [he]
    exact Nat.mul_le_mul_left _ (hr he)
  have hsum : (∑ _i∈J,(m-ξ))+(∑ i∈J,5*ξ*(μ i-9)) ≤
      (∑ i∈J,payAt m e ξ (μ i))+∑ i∈J,e*μ i := by
    rw [←sum_add_distrib,←sum_add_distrib]
    exact sum_le_sum (fun i _ => by unfold payAt supplement;omega)
  rw [sum_const,smul_eq_mul,hc,Nat.mul_sub,←mul_sum,←mul_sum] at hsum
  rw [mul_add] at hh
  rw [←hs,mul_add,hc] at hb
  rw [Nat.sub_mul]
  have := Nat.mul_le_mul_right δ hξe
  omega

theorem Trace.further_paid (τ : Trace ρ fam D S)
    (hh : PrimeCase fam jets R H) (hu : Raw.index H = 6)
    (hμ : ∀ i,Precision (grid ρ i) (word ρ fam i) H (μ i))
    (hφ : principal φ (toE H))
    (ha : Biv.allowed (131071+D.natDegree) (altitude (131071+D.natDegree) H) m e)
    (hy : y ∈ towerSpace φ (grid ρ) (word ρ fam) (fun i => payAt m e ξ (μ i)) H D
      (S.swap l) l a w (131071+D.natDegree)
      (limitAt (131071+D.natDegree) (altitude (131071+D.natDegree) H) m e+D.natDegree*a) r)
    (hz : z ∈ clearSet (toE H) jets (hits fam jets H))
    (hn : ξ≠0 → eval (jets z) (toE (fourth H))≠0) (hξe : 5*ξ≤e)
    (h₁ : 47273*j+D.natDegree*i≤r) (h₂ : hazard (Raw.index H)*j≤e-5*ξ) :
    y ∈ Sprig.touch φ (jets z) (algebraMap E Φ (lifted E (ρ z))) i (j+1) := by
  obtain ⟨hz',hr⟩ := mem_filter.mp hz
  obtain ⟨hl,hv⟩ := mem_filter.mp hz'
  rw [pderiv_map] at hr
  obtain ⟨J,δ,hc,ctx⟩ := τ.hit hl hμ (read_zero.mp hv) (mt read_zero.mpr hr)
  have hε : hazard (Raw.index H)=1 ∧ Raw.index H≤5 ∨ hazard (Raw.index H)=2 := by
    unfold hazard
    split <;> omega
  have hzero : φ (toE H)=0 := (hφ _).mpr dvd_rfl
  have hne := mul_ne_zero (locator_ne (grid ρ) J) τ.nonzero
  have hh8 : Raw.index H ≤ 8 := by omega
  have hf (hξ : ξ≠0) : 36449 ≤ (∑ i∈J,(μ i-9))+δ := by
    have hn' := mt read_zero.mpr (hn hξ)
    have hd := fourth_height ctx.degree hn'
    have hroot := roots_bound (J:=J) (μ:=fun i => min (μ i) 9-3) (grid_inj ρ) hn'
      (fun i hi => read_order (ctx.hits i hi) (fourth_drop hu.le (hμ i).divides))
    have he := τ.short
    exact excess_count ctx.mass ((Nat.add_le_add_right hroot _).trans hd) hc (by omega) (by omega)
  have hb := paid_points ctx.mass hf (τ.cost_eq ha hc a) hc hξe
  exact ctx.triangle_paid (v:=5*ξ) (σ:=fun i => payAt m e ξ (μ i)) hne hzero hh8 hε τ.nonzero
    (dvd_mul_left ..) (fun i _ => τ.sites i) τ.clean (τ.residue z hl)
    hb h₁ h₂ hy

end Aster71.Swell
end
end TiltContact

section TiltSample
set_option autoImplicit false
set_option maxHeartbeats 2100000
set_option maxRecDepth 24000
set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSectionVars false
noncomputable section
namespace Aster71.Swell
open Finset
open scoped Classical
variable {a b c d e h i j l m n p q r s t u v w : ℕ}

open MvPolynomial Module Koala73.Geometry Koala73.Loom
open Layers Raw Census Contact Banner Tests
open ProximityPrize.Benchmark Koala73.Protocol
open scoped Pointwise
local notation "Coord" => Fin 4
variable {k : Type} [Field k] {fam : Family} {ρ : K →+* k} {z : K}
  {R H : Form k} {D : Polynomial k} {S : Axis k} {δ γ : ℕ}
  {μ : I → ℕ} {J : Finset I} {P : Polynomial k}

variable {E Φ : Type} [Field E] [Field Φ] [Algebra E Φ]
  [Algebra (Polynomial k) E] [IsFractionRing (Polynomial k) E]
  [CharP k 2130706433] [CharP E 2130706433] [Infinite E]
  {φ : MvPolynomial Coord E →ₐ[E] Φ}
  {y : Polynomial Φ}

local notation "toE" => MvPolynomial.map (σ:=Coord) (algebraMap (Polynomial k) E)
local notation "jets" => fieldJet E ρ fam
open Aster71.Contact.Triple Bevel
variable {ξ : ℕ}

theorem Trace.select_sample (τ : Trace ρ fam D S) (g : Inlet ρ fam R E)
    (hh : PrimeCase fam jets R H) (hu : Raw.index H=6)
    (ht : ξ≠0 → 9≤H.totalDegree ∧ H.totalDegree≤14 ∧ fourth H≠0) :
    ∃ A : Finset K, A ⊆ hits fam jets H ∧
      Tilt.budget H.totalDegree (Raw.index H)<A.card ∧
      ∀ z ∈ A, ξ≠0 → eval (jets z) (toE (fourth H))≠0 := by
  by_cases he : ξ=0
  · exact ⟨_,Finset.Subset.refl _,lt_of_le_of_lt (Nat.sub_le ..) hh.large,
      fun z _ hz => (hz he).elim⟩
  obtain ⟨hl,hr,hn⟩ := ht he
  obtain ⟨table⟩ := g.table
  let bad := fun z : K => eval (jets z) (toE (fourth H))=0
  let A := hits fam jets H
  let B := A.filter bad
  have hbad : B.card ≤ 160000000000000 := by
    by_cases hnB : B.Nonempty
    case neg =>
      rw [not_nonempty_iff_eq_empty.mp hnB,card_empty]
      exact Nat.zero_le _
    have hv : toE (fourth H) ∈ flat.frame E 15 0 := by
      rw [flat_mem,base_degree,base_index]
      exact flat_fourth hu.le (hr.trans (by decide : 14≤15))
    have hd : ¬toE H ∣ toE (fourth H) := by
      intro hd
      have h := (local_dvd hh.prime hh.degree_pos).mp hd
      have hx := Raw.index_factor hn h
      have := (flat_fourth hu.le (hh.toAtom.degree g.seed)).2
      omega
    have hh' := hh.full.restrict (show B ⊆ A from filter_subset ..) hnB
    have hroot := hh'.intersection table.toSetup hv hd (fun z hz => (mem_filter.mp hz).2)
    rw [hu] at hroot
    have Hpay : Below H.totalDegree 6 15 0 160000000000000 := by
      generalize H.totalDegree = b at hl hr ⊢
      interval_cases b <;> decide
    exact Nat.cast_le.mp (hroot.trans (Below.sound Hpay).le)
  refine ⟨A.filter (fun z => ¬bad z),filter_subset ..,?_,fun z hz _ => (mem_filter.mp hz).2⟩
  have hsum : B.card+(A.filter (fun z => ¬bad z)).card=A.card :=
    card_filter_add_card_filter_not bad
  have hlo : income H.totalDegree (Raw.index H) < A.card := hh.large
  rw [Tilt.budget,hu,if_pos ⟨hl,hr,rfl⟩]
  rw [hu] at hlo
  have hc : 160000000000000 ≤ income H.totalDegree 6 := by
    generalize H.totalDegree = b at hl hr ⊢
    interval_cases b <;> decide
  omega

end Aster71.Swell
end
end TiltSample
end

section
set_option linter.all false
set_option Elab.async false
set_option autoImplicit false
section
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1982000
set_option maxRecDepth 22000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Swell

open Finset
open scoped Classical
variable {a b c d e h i j l m n p q r s t u v w : ℕ}

open MvPolynomial Module Koala73.Geometry Koala73.Loom
open Layers Raw Census Contact Banner Tests
open ProximityPrize.Benchmark Koala73.Protocol
open scoped Pointwise
local notation "Coord" => Fin 4
variable {k : Type} [Field k] {fam : Family} {ρ : K →+* k} {z : K}
  {R H : Form k} {D : Polynomial k} {S : Axis k} {δ γ : ℕ}
  {μ : I → ℕ} {J : Finset I} {P : Polynomial k}

variable {E Φ : Type} [Field E] [Field Φ] [Algebra E Φ]
  [Algebra (Polynomial k) E] [IsFractionRing (Polynomial k) E]
  [CharP k 2130706433] [CharP E 2130706433] [Infinite E]
  {φ : MvPolynomial Coord E →ₐ[E] Φ}
  {y : Polynomial Φ}

local notation "toE" => MvPolynomial.map (σ:=Coord) (algebraMap (Polynomial k) E)
local notation "jets" => fieldJet E ρ fam


open Clipped Bevel Aster71.Contact.Triple
local notation "pd" => MvPolynomial.pderiv

variable {χ ξ : ℕ} {fast cut : Bool} {rm : ℕ}

theorem Trace.affine_sample (τ : Trace ρ fam D S) (g : Inlet ρ fam R E)
    (hh : PrimeCase fam jets R H) (hu : Raw.index H=6) (htop : Clipped.endWeight H = 2)
    (hl : 8 ≤ H.totalDegree) (hr : H.totalDegree ≤ 15)
    (hξ : ξ≠0 → 9≤H.totalDegree ∧ H.totalDegree≤14)
    (ht : ξ≠0 → fourth H≠0)
    (hχ : χ<30) (hplus : χ<20 ∨ 250219999999999999 < (hits fam jets H).card) :
    ∃ B : Finset K, B ⊆ hits fam jets H ∧
      Affine.budget ((χ,rm,cut),fast) H.totalDegree (Raw.index H)<B.card ∧
      (∀ z ∈ B, ξ≠0 → eval (jets z) (toE (fourth H))≠0) ∧
      (∀ z ∈ B,eval (jets z) (pd 3 (pd 3 (toE H)))≠0) := by
  obtain ⟨A,hA,hlo,hvalid⟩ : ∃ A : Finset K, A ⊆ hits fam jets H ∧
      Affine.amount ((χ,rm,cut),fast) H.totalDegree (Raw.index H)<A.card+160000000000000 ∧
      (∀ z ∈ A, ξ≠0 → eval (jets z) (toE (fourth H))≠0) := by
    have hbase : Affine.amount ((χ,rm,cut),fast) H.totalDegree (Raw.index H) < (hits fam jets H).card := by
      unfold Affine.amount
      split
      · exact hh.large
      next h => exact hplus.resolve_left h
    by_cases hz : ξ=0
    · exact ⟨_,Finset.Subset.refl _,hbase.trans_le (Nat.le_add_right ..),fun _ _ h => (h hz).elim⟩
    obtain ⟨hl',hr'⟩ := hξ hz
    have hn := ht hz
    obtain ⟨table⟩ := g.table
    let bad := fun z : K => eval (jets z) (toE (fourth H))=0
    let A := hits fam jets H
    let B := A.filter bad
    have hbad : B.card ≤ 160000000000000 := by
      by_cases hnB : B.Nonempty
      case neg =>
        rw [not_nonempty_iff_eq_empty.mp hnB,card_empty]
        exact Nat.zero_le _
      have hv : toE (fourth H) ∈ flat.frame E 15 0 := by
        rw [flat_mem,base_degree,base_index]
        exact flat_fourth hu.le hr
      have hd : ¬toE H ∣ toE (fourth H) := by
        intro hd
        have h := (local_dvd hh.prime hh.degree_pos).mp hd
        have hx := Raw.index_factor hn h
        have := (flat_fourth hu.le (hh.toAtom.degree g.seed)).2
        omega
      have hh' := hh.full.restrict (show B ⊆ A from filter_subset ..) hnB
      have hroot := hh'.intersection table.toSetup hv hd (fun z hz => (mem_filter.mp hz).2)
      rw [hu] at hroot
      have Hpay : Below H.totalDegree 6 15 0 160000000000000 := by
        generalize H.totalDegree = b at hl' hr' ⊢
        interval_cases b <;> decide
      exact Nat.cast_le.mp (hroot.trans (Below.sound Hpay).le)
    refine ⟨A.filter (fun z => ¬bad z),filter_subset ..,?_,fun z hz _ => (mem_filter.mp hz).2⟩
    have hsum : B.card+(A.filter (fun z => ¬bad z)).card=A.card :=
      card_filter_add_card_filter_not bad
    unfold A at hsum ⊢
    omega
  obtain ⟨table⟩ := g.table
  let F := pd 3 (pd 3 H)
  have hn : F≠0 := second_ne htop
  have hw : Raw.index F ≤ 0 := index_lo 3 (index_lo 3 hu.le)
  let bad := fun z : K => eval (jets z) (toE F)=0
  let B := A.filter bad
  have hbad : B.card ≤ 10000000000000 := by
    by_cases hnB : B.Nonempty
    case neg =>
      rw [not_nonempty_iff_eq_empty.mp hnB,card_empty]
      exact Nat.zero_le _
    have hv : toE F ∈ flat.frame E 14 0 := by
      rw [flat_mem,base_degree,base_index]
      exact ⟨(degree_step 3 (degree_step 3 hr)).trans (by decide),hw⟩
    have hd : ¬toE H ∣ toE F := by
      intro hd
      have h := (local_dvd hh.prime hh.degree_pos).mp hd
      have hx := Raw.index_factor hn h
      omega
    have hh' := hh.full.restrict ((show B ⊆ A from filter_subset ..).trans hA) hnB
    have hroot := hh'.intersection table.toSetup hv hd (fun z hz => (mem_filter.mp hz).2)
    rw [hu] at hroot
    have Hpay : Below H.totalDegree 6 14 0 10000000000000 := by
      generalize H.totalDegree = b at hl hr ⊢
      interval_cases b <;> decide
    exact Nat.cast_le.mp (hroot.trans (Below.sound Hpay).le)
  refine ⟨A.filter (fun z => ¬bad z),(filter_subset ..).trans hA,?_,
    fun z hz => hvalid z (mem_filter.mp hz).1,fun z hz => ?_⟩
  · have hsum : B.card+(A.filter (fun z => ¬bad z)).card=A.card :=
      card_filter_add_card_filter_not bad
    have hn' : 170000000000000≤Affine.amount ((χ,rm,cut),fast) H.totalDegree (Raw.index H) := by
      unfold Affine.amount
      rw [hu]
      split
      · generalize H.totalDegree = b at hl hr ⊢
        interval_cases b <;> decide
      decide
    rw [Affine.budget,if_neg (show ¬30≤χ by omega)]
    omega
  rw [pderiv_map,pderiv_map]
  exact (mem_filter.mp hz).2

theorem Trace.affine {r₂ χ : ℕ} (τ : Trace ρ fam D S) (g : Inlet ρ fam R E)
    (hh : PrimeCase fam jets R H) (hu : Raw.index H ≤ 12)
    (hu₆ : Raw.index H = 6) (htop : Clipped.endWeight H = 2)
    (hpair : DoubleCut.topPair H=r₂)
    (hbl : 8 ≤ H.totalDegree) (hbr : H.totalDegree ≤ 15)
    (hact : (χ=10 ∨ χ=20) → fourth H≠0)
    (hχ : χ<30) (h14 : (χ=14 ∨ χ=16) → H.totalDegree+3 ≤ topSlope H)
    (hlow : r₂=2 → (χ=14 ∨ χ=15) → H.totalDegree=12 → topSlope H≤15) (hplus : χ<20 ∨ 250219999999999999 < (hits fam jets H).card)
    (hreserve : ∀ μ : I → ℕ, (∀ i,Precision (grid ρ i) (word ρ fam i) H (μ i)) →
      ∀ L₀ L₁ y, (topSlope H=L₁ ∨ y≤L₀-L₁) →
      Savings χ H.totalDegree (Raw.index H) (altitude (131071+D.natDegree) H)
        D.natDegree L₁ (L₀-L₁) y μ)
    (hp : Affine.Plan H.totalDegree (Raw.index H) r₂ χ) : False := by
  have hsz := τ.tight
  let d := 131071+D.natDegree
  have hd : d≤132078 := (Nat.add_le_add_left τ.tight 131071).trans (by decide)
  have hL : altitude d H ≤ (H.totalDegree+Raw.index H)*178344 := by
    by_contra! he
    exact hh.high.not_ge (Inlet.tall_cost hh.toRich g he.le hd τ.fits).le
  have hdeg := altitude_degree d hh.prime.ne_zero
  obtain ⟨a,w,z₀,p₀,l,d₀,c,p,hfund⟩ := hp (altitude d H)
    ((Nat.mul_le_mul_right _ (Nat.le_add_right ..)).trans hdeg) (Nat.lt_succ_of_le hL)
  obtain ⟨L₀,L₁,m,e,δ,ξ,hS,hS',he,hopt,hallow,hF⟩ := Bevel.Tilt.choose_funds_at hfund
    hsz (altitude_degree d hh.prime.ne_zero) hL H rfl rfl h14
  have hq := DoubleCut.span_width (E:=E) htop hu₆ hpair
  obtain ⟨L,hL',hAL,φ,hφ,hf⟩ := field hh.full.prime
  obtain ⟨table⟩ := g.table
  have hc : (toE H).degreeOf 3=2 := (Clipped.endWeight_eq _).symm.trans
    ((DoubleCut.base_top H).trans htop)
  have hn : pd 3 (pd 3 (toE H)) ≠ 0 := by
    rw [pderiv_map,pderiv_map]
    exact base_ne (second_ne htop)
  have hfull := hh.full
  rw [hu₆] at hfull
  have hLowE : r₂=2 → (χ=14 ∨ χ=15) → H.totalDegree=12 → WeightCap Bevel.slope 15 (toE H) := by
    intro h₁ h₂ h₃
    apply Finset.sup_le_iff.mp
    rw [base_support]
    exact hlow h₁ h₂ h₃
  obtain ⟨fast,cut,δ',hpath⟩ := Affine.choice χ hχ ((DoubleCut.base_pair H).trans hpair) hfull table hφ hf hc hn hbl hbr hLowE
  specialize p fast cut
  have ho : OrderedD H.totalDegree a w z₀ p₀ r₂ := by
    intro t
    have hv := (DoubleCut.view_incrementC hφ (base_ne hh.prime.ne_zero)
      ((base_degree _).le.trans hF.meter.size) ((base_index _).le.trans hF.meter.width)
      ((DoubleCut.base_top H).trans htop) hF.meter.cap ((DoubleCut.base_pair H).trans hpair) hF.meter.joint t).2
    simpa only [base_degree,base_index,hu₆,hq] using hv
  obtain ⟨r,hr,hs⟩ := p.supply ho
  have hr' : ∑ t ∈ range (w+1), DoubleCut.incrementC a w z₀ p₀ r₂ H.totalDegree (Raw.index H) (DoubleCut.spanIndex r₂ (toE H)) t*r t ≤ c := by
    rw [hq];exact hr
  choose μ hμ using fun i => precision_exists hh.toAtom (grid ρ i) (word ρ fam i)
  have funded : Savings χ H.totalDegree (Raw.index H) (altitude (131071+D.natDegree) H)
      D.natDegree L₁ (L₀-L₁) (a-H.totalDegree+(w-Raw.index H)) μ := hreserve μ hμ _ _ _ hS'
  obtain ⟨n,hn,y,hy,hroof,h₀⟩ := Bevel.interpolateSliding hh.toAtom τ.positive htop hpair hS hS'
    (bdr:=r) (π:=S.swap l) (fun P hv => Bevel.stable_axis S P hv) hμ IRSProfile.card_index funded hφ hF hr'
  obtain ⟨A,hA,hcard,hvalid,hsecond⟩ := τ.affine_sample (ξ:=ξ) (fast:=fast) (rm:=r₂) (cut:=if fast=true ∧ r₂=2 then cut else false) g hh hu₆ htop
    hbl hbr (fun hn => ⟨(hopt.resolve_left hn).1,(hopt.resolve_left hn).2.1⟩) (fun hn => hact (by have := (hopt.resolve_left hn).2.2;omega)) hχ hplus
  have hh' := hh.full.restrict hA (card_pos.mp (lt_of_le_of_lt (Nat.zero_le _) hcard))
  apply Affine.rejectD (m:=e-5*ξ) hh' table hcard hh.band (hh.toAtom.short g.seed) hpath hsecond hφ hf
    ρ h₀ hroof hq hu₆ p (hs n hn) hsz (by omega)
  intro z hz i j h₁ h₂
  obtain ⟨hz',hr⟩ := mem_filter.mp hz
  exact τ.further_paid hh hu₆ hμ hφ hallow hy (mem_filter.mpr ⟨hA hz',hr⟩)
    (hvalid z hz') (by omega) h₁ h₂

end Aster71.Swell

end
end
end

section
-- SlopeEuler

set_option linter.all false
set_option Elab.async false
set_option autoImplicit false

section SlopeEuler
set_option autoImplicit false
set_option maxHeartbeats 2100000
set_option maxRecDepth 24000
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

namespace Triple
local notation "pd" => MvPolynomial.pderiv

variable [CharP k 2130706433]
open Aster71.Bevel

def residual (P : Polynomial k) (F : Form k) : Form k :=
  cc 12 * F - (xx 0 * pd 0 F + xx 1 * pd 1 F + xx 2 * pd 2 F + xx 3 * pd 3 F)
    + cc P * pd 0 F

theorem residual_order (h : lineX α^m ∣ tube α β H) :
    lineX α^m ∣ tube α β (residual (Polynomial.C β) H) := by
  have he : tube α β (residual (Polynomial.C β) H) =
      cc 12 * tube α β H - (xx 0 * pd 0 (tube α β H) + xx 1 * pd 1 (tube α β H) +
        xx 2 * pd 2 (tube α β H) + xx 3 * pd 3 (tube α β H)) := by
    simp [residual,tube_X,jet0,jet1,jet2,jet3,lead]
    ring
  rw [he]
  exact dvd_sub (dvd_mul_of_dvd_right h _)
    (dvd_add (dvd_add (dvd_add (dvd_mul_of_dvd_right (partial_local 0 h) _)
    (dvd_mul_of_dvd_right (partial_local 1 h) _)) (dvd_mul_of_dvd_right (partial_local 2 h) _))
    (dvd_mul_of_dvd_right (partial_local 3 h) _))

theorem scale_coeff (i : Coord) (F : Form k) (x : Shape) :
    (xx i * pd i F).coeff x = (x i : Polynomial k)*F.coeff x := by
  simp only [coeff_X_mul',Finsupp.mem_support_iff]
  by_cases hx : x i = 0
  · simp [hx]
  have hv : Finsupp.single i 1 ≤ x := Finsupp.single_le_iff.mpr (by omega)
  rw [if_pos hx,coeff_pderiv,tsub_add_cancel_of_le hv,Finsupp.tsub_apply,
    Finsupp.single_eq_same,←Nat.cast_add_one,show x i-1+1=x i by omega,mul_comm]

theorem residual_coeff (P : Polynomial k) (F : Form k) (x : Shape) :
    (residual P F).coeff x =
      (12-(x.degree:Polynomial k))*F.coeff x+P*(pd 0 F).coeff x := by
  simp only [residual,MvPolynomial.coeff_add,MvPolynomial.coeff_sub,MvPolynomial.coeff_C_mul,scale_coeff,deg_eq,Nat.cast_add]
  ring

theorem residual_lower (hs : topSlope H=15)
    (ht : ∀ x∈H.support,Finsupp.weight Bevel.slope x=15 → x.degree=12)
    (P : Polynomial k) : topSlope (residual P H) ≤ 14 := by
  apply Finset.sup_le
  intro x hx
  have hm := mem_support_iff.mp hx
  rw [residual_coeff] at hm
  by_contra! he
  have hd := (weightedTotalDegree_pderiv_le_sub slope 0 H).trans (Nat.sub_le_sub_right hs.le _)
  rw [show slope 0=1 by decide] at hd
  have hz : (pd 0 H).coeff x = 0 := by
    apply MvPolynomial.notMem_support_iff.mp
    intro hh
    exact he.not_ge ((Finset.le_sup (f:=Finsupp.weight Bevel.slope) hh).trans hd)
  rw [hz,mul_zero,add_zero] at hm
  have hv := mem_support_iff.mpr (right_ne_zero_of_mul hm)
  have hw : Finsupp.weight Bevel.slope x ≤ 15 :=
    (Finset.le_sup (f:=Finsupp.weight Bevel.slope) hv).trans hs.le
  rw [ht x hv (by omega),Nat.cast_ofNat,sub_self,zero_mul] at hm
  exact hm rfl

theorem residual_root {P : Polynomial k} (hs : topSlope H=15)
    (ht : ∀ x∈H.support,Finsupp.weight Bevel.slope x=15 → x.degree=12)
    (hy : y.degree=11) (hw : Finsupp.weight Bevel.slope y=14)
    (hp : P.eval α=β) (hm : 9≤m) (h : lineX α^m ∣ tube α β H) :
    localX α ∣ H.coeff y+P*(pd 0 H).coeff y := by
  have hv : localX α ∣ (residual (Polynomial.C β) H).coeff y := by
    by_cases hx : y∈(residual (Polynomial.C β) H).support
    · apply peak_zero (residual_order h) hx
      · exact le_antisymm (Finset.le_sup (f:=Finsupp.weight Bevel.slope) hx)
          ((residual_lower hs ht _).trans hw.ge)
      rw [slope_eq,deg_eq] at hw
      rw [deg_eq] at hy
      omega
    rw [MvPolynomial.notMem_support_iff.mp hx]
    exact dvd_zero _
  rw [residual_coeff,hy,Nat.cast_ofNat,show (12:Polynomial k)-11=1 by ring,one_mul] at hv
  rw [localX,Polynomial.dvd_iff_isRoot,Polynomial.IsRoot.def] at hv ⊢
  simpa only [Polynomial.eval_add,Polynomial.eval_mul,Polynomial.eval_C,hp] using hv

end Triple
end Aster71.Contact
end
end SlopeEuler

section ElevenEuler
set_option autoImplicit false
set_option maxHeartbeats 2100000
set_option maxRecDepth 24000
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

namespace Triple.Eleven
local notation "pd" => MvPolynomial.pderiv

variable [CharP k 2130706433]
open Aster71.Bevel

def residual (P : Polynomial k) (F : Form k) : Form k :=
  cc 11 * F - (xx 0 * pd 0 F + xx 1 * pd 1 F + xx 2 * pd 2 F + xx 3 * pd 3 F)
    + cc P * pd 0 F

theorem residual_order (h : lineX α^m ∣ tube α β H) :
    lineX α^m ∣ tube α β (residual (Polynomial.C β) H) := by
  have he : tube α β (residual (Polynomial.C β) H) =
      cc 11 * tube α β H - (xx 0 * pd 0 (tube α β H) + xx 1 * pd 1 (tube α β H) +
        xx 2 * pd 2 (tube α β H) + xx 3 * pd 3 (tube α β H)) := by
    simp [residual,tube_X,jet0,jet1,jet2,jet3,lead]
    ring
  rw [he]
  exact dvd_sub (dvd_mul_of_dvd_right h _)
    (dvd_add (dvd_add (dvd_add (dvd_mul_of_dvd_right (partial_local 0 h) _)
    (dvd_mul_of_dvd_right (partial_local 1 h) _)) (dvd_mul_of_dvd_right (partial_local 2 h) _))
    (dvd_mul_of_dvd_right (partial_local 3 h) _))

theorem residual_coeff (P : Polynomial k) (F : Form k) (x : Shape) :
    (residual P F).coeff x =
      (11-(x.degree:Polynomial k))*F.coeff x+P*(pd 0 F).coeff x := by
  simp only [residual,MvPolynomial.coeff_add,MvPolynomial.coeff_sub,MvPolynomial.coeff_C_mul,scale_coeff,deg_eq,Nat.cast_add]
  ring

theorem residual_lower (hs : topSlope H=14)
    (ht : ∀ x∈H.support,Finsupp.weight Bevel.slope x=14 → x.degree=11)
    (P : Polynomial k) : topSlope (residual P H) ≤ 13 := by
  apply Finset.sup_le
  intro x hx
  have hm := mem_support_iff.mp hx
  rw [residual_coeff] at hm
  by_contra! he
  have hd := (weightedTotalDegree_pderiv_le_sub slope 0 H).trans (Nat.sub_le_sub_right hs.le _)
  rw [show slope 0=1 by decide] at hd
  have hz : (pd 0 H).coeff x = 0 := by
    apply MvPolynomial.notMem_support_iff.mp
    intro hh
    exact he.not_ge ((Finset.le_sup (f:=Finsupp.weight Bevel.slope) hh).trans hd)
  rw [hz,mul_zero,add_zero] at hm
  have hv := mem_support_iff.mpr (right_ne_zero_of_mul hm)
  have hw : Finsupp.weight Bevel.slope x ≤ 14 :=
    (Finset.le_sup (f:=Finsupp.weight Bevel.slope) hv).trans hs.le
  rw [ht x hv (by omega),Nat.cast_ofNat,sub_self,zero_mul] at hm
  exact hm rfl

theorem residual_root {P : Polynomial k} (hs : topSlope H=14)
    (ht : ∀ x∈H.support,Finsupp.weight Bevel.slope x=14 → x.degree=11)
    (hy : y.degree=10) (hw : Finsupp.weight Bevel.slope y=13)
    (hp : P.eval α=β) (hm : 8≤m) (h : lineX α^m ∣ tube α β H) :
    localX α ∣ H.coeff y+P*(pd 0 H).coeff y := by
  have hv : localX α ∣ (residual (Polynomial.C β) H).coeff y := by
    by_cases hx : y∈(residual (Polynomial.C β) H).support
    · apply peak_zero (residual_order h) hx
      · exact le_antisymm (Finset.le_sup (f:=Finsupp.weight Bevel.slope) hx)
          ((residual_lower hs ht _).trans hw.ge)
      rw [slope_eq,deg_eq] at hw
      rw [deg_eq] at hy
      omega
    rw [MvPolynomial.notMem_support_iff.mp hx]
    exact dvd_zero _
  rw [residual_coeff,hy,Nat.cast_ofNat,show (11:Polynomial k)-10=1 by ring,one_mul] at hv
  rw [localX,Polynomial.dvd_iff_isRoot,Polynomial.IsRoot.def] at hv ⊢
  simpa only [Polynomial.eval_add,Polynomial.eval_mul,Polynomial.eval_C,hp] using hv

end Triple.Eleven
end Aster71.Contact
end
end ElevenEuler
end

section
-- TripleLow



set_option linter.all false
set_option Elab.async false
set_option autoImplicit false
set_option maxHeartbeats 2100000
set_option maxRecDepth 24000
set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSectionVars false
noncomputable section
namespace Aster71.Swell

open Finset
open scoped Classical
variable {a b c d e h i j l m n p q r s t u v w : ℕ}

open MvPolynomial Module Koala73.Geometry Koala73.Loom
open Layers Raw Census Contact Banner Tests
open ProximityPrize.Benchmark Koala73.Protocol
open scoped Pointwise
local notation "Coord" => Fin 4
variable {k : Type} [Field k] {fam : Family} {ρ : K →+* k} {z : K}
  {R H : Form k} {D : Polynomial k} {S : Axis k} {δ γ : ℕ}
  {μ : I → ℕ} {J : Finset I} {P : Polynomial k}

variable {E Φ : Type} [Field E] [Field Φ] [Algebra E Φ]
  [Algebra (Polynomial k) E] [IsFractionRing (Polynomial k) E]
  [CharP k 2130706433] [CharP E 2130706433] [Infinite E]
  {φ : MvPolynomial Coord E →ₐ[E] Φ}
  {y : Polynomial Φ}

local notation "toE" => MvPolynomial.map (σ:=Coord) (algebraMap (Polynomial k) E)
local notation "jets" => fieldJet E ρ fam

open Aster71.Contact.Triple


local notation "pd" => MvPolynomial.pderiv

theorem Trace.twice_low_reserve (τ : Trace ρ fam D S) (g : Inlet ρ fam R E)
    (hh : PrimeCase fam jets R H) (hu : Raw.index H=6)
    (ht : Clipped.endWeight H=2) (hz : crest H=0)
    (hl : (pd 3 (pd 3 H)).totalDegree ≤ 7)
    (hp : ∀ i,Precision (grid ρ i) (word ρ fam i) H (μ i)) :
    2*262144+5*178344+2*(131071+D.natDegree) ≤
      (∑ i,(9-μ i)) + altitude (131071+D.natDegree) H := by
  let F := pd 3 (pd 3 H)
  have hn : F ≠ 0 := twice_ne ht
  have hw : Raw.index F ≤ 0 := index_lo 3 (index_lo 3 hu.le)
  have hd : ¬ H ∣ F := by
    intro h
    have := Raw.index_factor hn h
    omega
  obtain ⟨table⟩ := g.table
  have hex : ∃ z∈fam.labels, eval (state ((fam.g z).map ρ)) F ≠ 0 := by
    by_contra! he
    exact hh.high.not_ge (regular_section hh.toRich table.toSetup
      (full_box.mpr ⟨hl.trans (by decide : 7≤247),hw.trans (by decide : 0≤106)⟩)
      hd (fun z hz _ _ => he z hz)).le
  obtain ⟨z,hz',hne⟩ := hex
  obtain ⟨J,hc,hs⟩ := chosen ρ fam hz'
  have hdeg := read_degree (P:=(fam.g z).map ρ) ((Polynomial.natDegree_map_le ..).trans (τ.fits z hz')) F
  let v := fun i => if i ∈ J then μ i-2 else min (μ i-7) 2
  have hroot (i : I) : localX (grid ρ i)^v i ∣ eval (state ((fam.g z).map ρ)) F := by
    unfold v
    split
    next hi =>
      apply read_order (hs i hi)
      simpa only [Nat.sub_sub] using partial_drop (partial_drop (hp i).divides)
    have hdiv : lineX (grid ρ i)^min (μ i-7) 2 ∣ F := by
      by_cases h9 : 9 ≤ μ i
      · rw [min_eq_right (by omega : 2≤μ i-7)]
        exact crest_twice (hp i).divides h9 hu.le hz hl
      by_cases h8 : 8 ≤ μ i
      · rw [show min (μ i-7) 2 = 1 by omega,pow_one]
        exact crest_flat (hp i).divides (by omega : 7≤μ i) (by omega) (by decide) hu.le hz hl
      rw [show min (μ i-7) 2 = 0 by omega,pow_zero]
      exact one_dvd _
    obtain ⟨G,hG⟩ := hdiv
    rw [hG,map_mul,map_pow,lineX,eval_C]
    exact dvd_mul_right _ _
  have hr := (roots_bound (J:=univ) (μ:=v) (grid_inj ρ) hne (fun i _ => hroot i)).trans hdeg
  have hsum : 2*262144+5*178344 ≤ (∑ i,(9-μ i)) + ∑ i,v i := by
    have hu' : (∑ _ : I,(2:ℕ)) = 2*262144 := by simp [IRSProfile.card_index]
    have hj : (∑ i : I, if i∈J then 5 else (0:ℕ)) = 5*178344 := by
      rw [←sum_filter,filter_mem_eq_inter,univ_inter,sum_const,hc];decide
    rw [←hu',←hj,←sum_add_distrib,←sum_add_distrib]
    exact sum_le_sum (fun i _ => by unfold v;split <;> omega)
  have he : altitude (131071+D.natDegree) F + 2*(131071+D.natDegree) ≤
      altitude (131071+D.natDegree) H := twice_height hn _
  omega

end Aster71.Swell
end
end

section
-- SlopePay



set_option linter.all false
set_option Elab.async false
set_option autoImplicit false

section SlopePay
set_option autoImplicit false
set_option maxHeartbeats 2100000
set_option maxRecDepth 24000
set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSectionVars false
noncomputable section
namespace Aster71.Swell

open Finset
open scoped Classical
variable {a b c d e h i j l m n p q r s t u v w : ℕ}

open MvPolynomial Module Koala73.Geometry Koala73.Loom
open Layers Raw Census Contact Banner Tests
open ProximityPrize.Benchmark Koala73.Protocol
open scoped Pointwise
local notation "Coord" => Fin 4
variable {k : Type} [Field k] {fam : Family} {ρ : K →+* k} {z : K}
  {R H : Form k} {D : Polynomial k} {S : Axis k} {δ γ : ℕ}
  {μ : I → ℕ} {J : Finset I} {P : Polynomial k}

variable {E Φ : Type} [Field E] [Field Φ] [Algebra E Φ]
  [Algebra (Polynomial k) E] [IsFractionRing (Polynomial k) E]
  [CharP k 2130706433] [CharP E 2130706433] [Infinite E]
  {φ : MvPolynomial Coord E →ₐ[E] Φ}
  {y : Polynomial Φ}

local notation "toE" => MvPolynomial.map (σ:=Coord) (algebraMap (Polynomial k) E)
local notation "jets" => fieldJet E ρ fam

open Aster71.Contact.Triple


local notation "pd" => MvPolynomial.pderiv

open Bevel
variable {x : Shape} {F : Form k}

theorem Trace.linear_reserve (τ : Trace ρ fam D S) (g : Inlet ρ fam R E)
    (hh : PrimeCase fam jets R H) (hu : Raw.index H=6)
    (hp : ∀ i,Precision (grid ρ i) (word ρ fam i) H (μ i))
    (hn : F≠0) (hl : topSlope F ≤ 1)
    (hcost : altitude (131071+D.natDegree) F+9*(131071+D.natDegree) ≤ altitude (131071+D.natDegree) H)
    (h8 : ∀ {α β : k} {m : ℕ},lineX α^m ∣ tube α β H → 8≤m →
      ∀ j≤1,lineX α ∣ tube α β (iter 0 j F))
    (h9 : ∀ {α β : k} {m : ℕ},lineX α^m ∣ tube α β H → 9≤m →
      lineX α^2 ∣ tube α β F) :
    min (262144+178344+9*(131071+D.natDegree)) (178344+11*(131071+D.natDegree)) ≤ (∑ i,(9-μ i)) + altitude (131071+D.natDegree) H := by
  obtain ⟨hw,hb⟩ := linear_shape hl
  have hd : ¬ H ∣ F := by
    intro h
    have := Raw.index_factor hn h
    omega
  obtain ⟨table⟩ := g.table
  have hex : ∃ z∈fam.labels, eval (state ((fam.g z).map ρ)) F ≠ 0 := by
    by_contra! he
    exact hh.high.not_ge (regular_section hh.toRich table.toSetup
      (full_box.mpr ⟨hb.trans (by decide : 1≤247),hw.trans (by decide : 0≤106)⟩)
      hd (fun z hz _ _ => he z hz)).le
  obtain ⟨z,hz,hne⟩ := hex
  obtain ⟨J,hc,hs⟩ := chosen ρ fam hz
  have hdeg := read_degree (P:=(fam.g z).map ρ) ((Polynomial.natDegree_map_le ..).trans (τ.fits z hz)) F
  let v := fun i => if i∈J ∧ 9≤μ i then 2 else if 8≤μ i then 1 else (0:ℕ)
  have hroot (i : I) : localX (grid ρ i)^v i ∣ eval (state ((fam.g z).map ρ)) F := by
    unfold v
    split
    next hi => exact read_order (hs i hi.1) (h9 (hp i).divides hi.2)
    split
    next hi =>
      have hdiv : lineX (grid ρ i)^1 ∣ F := by
        apply lift_dvd (β:=word ρ fam i) hw hb (by decide)
        intro j hj
        rw [pow_one]
        exact h8 (hp i).divides hi j hj
      obtain ⟨G,hG⟩ := hdiv
      rw [hG,map_mul,map_pow,lineX,eval_C]
      exact dvd_mul_right _ _
    rw [pow_zero]
    exact one_dvd _
  have hr := (roots_bound (J:=univ) (μ:=v) (grid_inj ρ) hne (fun i _ => hroot i)).trans hdeg
  have hsum : 262144+178344 ≤ (∑ i,(9-μ i)) + ∑ i,v i := by
    have hu' : (∑ _ : I,(1:ℕ)) = 262144 := by simp [IRSProfile.card_index]
    have hj : (∑ i : I, if i∈J then 1 else (0:ℕ)) = 178344 := by
      rw [←sum_filter,filter_mem_eq_inter,univ_inter,sum_const,hc];decide
    rw [←hu',←hj,←sum_add_distrib,←sum_add_distrib]
    exact sum_le_sum (fun i _ => by unfold v;by_cases hi : i∈J <;> simp only [hi,true_and,false_and,if_true,if_false] <;> split_ifs <;> omega)
  omega

theorem Trace.residual_reserve (τ : Trace ρ fam D S)
    (hp : ∀ i,Precision (grid ρ i) (word ρ fam i) H (μ i))
    (hs : topSlope H=15)
    (ht : ∀ x∈H.support,Finsupp.weight Bevel.slope x=15 → x.degree=12)
    (hx : x∈H.support) (hw : Finsupp.weight Bevel.slope x=15) :
    min (262144+178344+9*(131071+D.natDegree)) (178344+11*(131071+D.natDegree)) ≤ (∑ i,(9-μ i)) + altitude (131071+D.natDegree) H := by
  have hdeg := ht x hx hw
  have h₀ : x 0=9 := by rw [slope_eq,deg_eq] at hw;rw [deg_eq] at hdeg;omega
  obtain ⟨x,rfl⟩ := lower_term (by omega : 0<x 0)
  have hy : x.degree=11 := by rw [map_add Finsupp.degree,Finsupp.degree_single] at hdeg;omega
  have hs' : Finsupp.weight Bevel.slope x=14 := by
    rw [map_add (Finsupp.weight Bevel.slope),Finsupp.weight_single,show Bevel.slope 0=1 by decide] at hw
    simp at hw;omega
  simp only [Finsupp.add_apply,Finsupp.single_eq_same] at h₀
  have hn := nonzero_after 0 (by omega) (mem_support_iff.mp hx)
  rw [iter_one] at hn
  have he : ∃ z∈fam.labels,H.coeff x+((fam.g z).map ρ)*(pd 0 H).coeff x ≠ 0 := by
    obtain ⟨z,hz,z',hz',hne⟩ := Finset.one_lt_card.mp fam.many
    by_contra! hh
    exact fam.distinct hz hz' hne (Polynomial.map_injective _ ρ.injective
      (mul_right_cancel₀ hn (add_left_cancel ((hh z hz).trans (hh z' hz').symm))))
  obtain ⟨z,hz,hne⟩ := he
  obtain ⟨J,hc,hJ⟩ := chosen ρ fam hz
  let d := 131071+D.natDegree
  have hL := Raw.ceiling d H _ hx
  rw [hdeg] at hL
  have h₁ : (H.coeff x).natDegree + d*11 ≤ altitude d H := by
    by_cases h : x∈H.support
    · simpa only [hy] using Raw.ceiling d H x h
    rw [MvPolynomial.notMem_support_iff.mp h,Polynomial.natDegree_zero]
    omega
  have h₂ := Raw.ceiling d (pd 0 H) x (mem_support_iff.mpr hn)
  rw [hy] at h₂
  have h₃ := partial_height (F:=H) 0 (by intro h;exact hn (by simp [h])) d
  have h₄ : ((fam.g z).map ρ).natDegree ≤ d := (Polynomial.natDegree_map_le ..).trans (τ.fits z hz)
  have h₅ := Polynomial.natDegree_mul_le (p:=((fam.g z).map ρ)) (q:=(pd 0 H).coeff x)
  have h₆ := Polynomial.natDegree_add_le (H.coeff x) (((fam.g z).map ρ)*(pd 0 H).coeff x)
  let v := fun i => if 9≤μ i then 1 else (0:ℕ)
  have hr := roots_bound (J:=J) (μ:=v) (grid_inj ρ) hne (fun i hi => by
    unfold v
    split
    · rw [pow_one]
      exact residual_root hs ht hy hs' (hJ i hi) ‹_› (hp i).divides
    rw [pow_zero];exact one_dvd _)
  have hsum : 178344 ≤ (∑ i∈J,(9-μ i)) + ∑ i∈J,v i := by
    have hv : 178344 = ∑ _i∈J,(1:ℕ) := by simp [hc]
    rw [hv,←sum_add_distrib]
    exact sum_le_sum (fun i _ => by unfold v;split <;> omega)
  have hfull := sum_le_univ_sum_of_nonneg (s:=J) (f:=fun i => 9-μ i) (fun _ => Nat.zero_le _)
  have hd : 131071≤d := by unfold d;omega
  change min (262144+178344+9*(131071+D.natDegree)) (178344+11*(131071+D.natDegree)) ≤ _ + altitude d H
  omega

end Aster71.Swell
end
end SlopePay

section SlopeThree
set_option autoImplicit false
set_option maxHeartbeats 2100000
set_option maxRecDepth 24000
set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSectionVars false
noncomputable section
namespace Aster71.Swell

open Finset
open scoped Classical
variable {a b c d e h i j l m n p q r s t u v w : ℕ}

open MvPolynomial Module Koala73.Geometry Koala73.Loom
open Layers Raw Census Contact Banner Tests
open ProximityPrize.Benchmark Koala73.Protocol
open scoped Pointwise
local notation "Coord" => Fin 4
variable {k : Type} [Field k] {fam : Family} {ρ : K →+* k} {z : K}
  {R H : Form k} {D : Polynomial k} {S : Axis k} {δ γ : ℕ}
  {μ : I → ℕ} {J : Finset I} {P : Polynomial k}

variable {E Φ : Type} [Field E] [Field Φ] [Algebra E Φ]
  [Algebra (Polynomial k) E] [IsFractionRing (Polynomial k) E]
  [CharP k 2130706433] [CharP E 2130706433] [Infinite E]
  {φ : MvPolynomial Coord E →ₐ[E] Φ}
  {y : Polynomial Φ}

local notation "toE" => MvPolynomial.map (σ:=Coord) (algebraMap (Polynomial k) E)
local notation "jets" => fieldJet E ρ fam

open Aster71.Contact.Triple


local notation "pd" => MvPolynomial.pderiv

open Bevel
variable {x : Shape} {F : Form k}

theorem Trace.slope_three (τ : Trace ρ fam D S) (g : Inlet ρ fam R E)
    (hh : PrimeCase fam jets R H) (hu : Raw.index H=6) (hb : H.totalDegree=12)
    (hp : ∀ i,Precision (grid ρ i) (word ρ fam i) H (μ i)) (hs : 15≤topSlope H) :
    min (262144+178344+9*(131071+D.natDegree)) (178344+11*(131071+D.natDegree)) ≤ (∑ i,(9-μ i)) + altitude (131071+D.natDegree) H := by
  let d := 131071+D.natDegree
  have hd : d ≤ 262144 := by unfold d;have := τ.short;omega
  have he : 131071 ≤ d := by unfold d;omega
  change min (262144+178344+9*(131071+D.natDegree)) (178344+11*(131071+D.natDegree)) ≤ _ + altitude d H
  by_cases h4 : 16≤topSlope H
  · have hv := slope_four (m:=9) (grid_inj ρ) IRSProfile.card_index hp hb hu h4
      (by decide) (by decide) (by decide) d hd
    exact le_trans (by omega) hv
  have hs' : topSlope H=15 := by omega
  by_cases hn : iter 0 3 (iter 1 6 H) = 0
  case neg =>
    have hdiv {α β : k} {m : ℕ} (h : lineX α^m ∣ tube α β H) (hm : 8≤m) :
        lineX α^2 ∣ iter 0 3 (iter 1 6 H) :=
      iter_clean 0 3 (six_coord (n:=3) hu.le hs'.le (by decide) h hm)
    apply τ.linear_reserve g hh hu hp hn
    · have ha := iter_slope 0 3 (iter 1 6 H)
      have hc := iter_slope 1 6 H
      rw [show Bevel.slope 0=1 by decide] at ha
      rw [show Bevel.slope 1=2 by decide] at hc
      omega
    · have ha := iter_cost 0 hn d
      have hc := iter_cost 1 (iter_source 0 hn) d
      change altitude d _ + 9*d ≤ altitude d H
      omega
    · intro α β m h hm j _
      have hv := carries (tube α β) (iter_clean 0 j (hdiv h hm))
      exact dvd_trans (dvd_pow_self _ (by decide : 2 ≠ 0)) hv
    · intro α β m h hm
      exact carries (tube α β) (hdiv h (by omega))
  by_cases hn' : iter 0 4 (iter 1 5 H) = 0
  case neg =>
    apply τ.linear_reserve g hh hu hp hn'
    · have ha := iter_slope 0 4 (iter 1 5 H)
      have hc := iter_slope 1 5 H
      rw [show Bevel.slope 0=1 by decide] at ha
      rw [show Bevel.slope 1=2 by decide] at hc
      omega
    · have ha := iter_cost 0 hn' d
      have hc := iter_cost 1 (iter_source 0 hn') d
      change altitude d _ + 9*d ≤ altitude d H
      omega
    · exact fun h hm j hj => five_single hu.le h hm hn hj
    · exact fun h hm => five_double hu.le h hm hn
  by_cases hm : iter 0 4 (iter 1 4 (pd 2 H)) = 0
  case neg =>
    apply τ.linear_reserve g hh hu hp hm
    · have ha := iter_slope 0 4 (iter 1 4 (pd 2 H))
      have hc := iter_slope 1 4 (pd 2 H)
      have hf : topSlope (pd 2 H) ≤ topSlope H-2 :=
        weightedTotalDegree_pderiv_le_sub Bevel.slope 2 H
      rw [show Bevel.slope 0=1 by decide] at ha
      rw [show Bevel.slope 1=2 by decide] at hc
      omega
    · have ha := iter_cost 0 hm d
      have hc := iter_cost 1 (iter_source 0 hm) d
      have hf := partial_height 2 (iter_source 1 (iter_source 0 hm)) d
      change altitude d _ + 9*d ≤ altitude d H
      omega
    · exact fun h hx j hj => mixed_single hu.le h hx hn hj
    · exact fun h hx => mixed_double hu.le h hx hn
  by_cases hel : ∃ x∈H.support,Finsupp.weight Bevel.slope x=15 ∧ x.degree=11
  · obtain ⟨x,hx,hx',hdeg⟩ := hel
    have ha : x 0<9 := by
      rw [slope_eq,deg_eq] at hx'
      rw [deg_eq] at hdeg
      omega
    have hc := crest_bound (grid_inj ρ) IRSProfile.card_index hp hx (hx'.trans hs'.symm) ha d
    rw [hdeg] at hc
    exact le_trans (by omega) hc
  have ht (x : Shape) (hx : x∈H.support) (hx' : Finsupp.weight Bevel.slope x=15) :
      x.degree=12 := by
    have hl : x.degree ≠ 11 := fun h => hel ⟨x,hx,hx',h⟩
    have hdeg : x.degree≤12 := (le_totalDegree hx).trans hb.le
    have hw : ord x ≤ Raw.index H := Finset.le_sup (f:=fun x : Shape => ord x) hx
    rw [ord_eq] at hw
    rw [slope_eq] at hx'
    have he' := deg_eq x
    by_contra hc
    by_cases hx₁ : x 1=6
    · exact six_left hx (by omega) hx₁ (by omega) (by omega) hn
    by_cases hx₂ : x 1=5
    · exact five_left hx (by omega) hx₂ (by omega) (by omega) hn'
    exact mixed_left hx (by omega) (by omega) (by omega) (by omega) hm
  obtain ⟨x,hx,hx'⟩ := H.support.exists_mem_eq_sup (support_nonempty.mpr hh.prime.ne_zero)
    (fun y => Finsupp.weight Bevel.slope y)
  exact τ.residual_reserve hp hs' ht hx (hx'.symm.trans hs')



end Aster71.Swell
end
end SlopeThree
end

section
-- SpotPlans

set_option linter.all false
set_option Elab.async false
namespace Aster71.Bevel.Spot
def PlanD (b u r : ℕ) := ∃ a w z p l d c, Swell.CardD b u a w z p r l d c ∧
  MapReady b u a w z p 2 r l d c
end Aster71.Bevel.Spot
end

section
set_option linter.all false
set_option Elab.async false
set_option autoImplicit false

section SpotBalance
set_option autoImplicit false
set_option maxHeartbeats 2100000
set_option maxRecDepth 24000
set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSectionVars false
noncomputable section
namespace Aster71.Swell

open Finset
open scoped Classical
variable {a b c d e h i j l m n p q r s t u v w : ℕ}

open MvPolynomial Module Koala73.Geometry Koala73.Loom
open Layers Raw Census Contact Banner Tests
open ProximityPrize.Benchmark Koala73.Protocol
open scoped Pointwise
local notation "Coord" => Fin 4
variable {k : Type} [Field k] {fam : Family} {ρ : K →+* k} {z : K}
  {R H : Form k} {D : Polynomial k} {S : Axis k} {δ γ : ℕ}
  {μ : I → ℕ} {J : Finset I} {P : Polynomial k}

variable {E Φ : Type} [Field E] [Field Φ] [Algebra E Φ]
  [Algebra (Polynomial k) E] [IsFractionRing (Polynomial k) E]
  [CharP k 2130706433] [CharP E 2130706433] [Infinite E]
  {φ : MvPolynomial Coord E →ₐ[E] Φ}
  {y : Polynomial Φ}

local notation "toE" => MvPolynomial.map (σ:=Coord) (algebraMap (Polynomial k) E)
local notation "jets" => fieldJet E ρ fam

open Aster71.Contact.Triple


local notation "pd" => MvPolynomial.pderiv



theorem flat_jet_iter {F : Form k} {α β : k} (hr : Raw.index F ≤ 0)
    (h : lineX α^m ∣ tube α β F) (j : ℕ) :
    lineX α^(m-j) ∣ tube α β (iter 0 j F) := by
  induction j generalizing F m with
  | zero => simpa only [iter_zero,Nat.sub_zero] using h
  | succ j ih =>
    have step := partial_local 0 h
    rw [jet0,gone (i:=1) (lt_of_le_of_lt hr (by decide)),map_zero,add_zero] at step
    have hh := ih (index_lo 0 hr) (cancel_line step)
    rw [Nat.sub_sub,Nat.add_comm 1] at hh
    rw [iter_next]
    exact hh

theorem Trace.all_spot (τ : Trace ρ fam D S) (g : Inlet ρ fam R E)
    (hh : PrimeCase fam jets R H) (hu : Raw.index H=6)
    (ht : Clipped.endWeight H=2)
    (hp : ∀ i,Precision (grid ρ i) (word ρ fam i) H (μ i))
    (hb₀ : H.totalDegree≤7) (M : ℕ) :
    let v := M-(if M≤7 then 1 else 2)
    v*178344+(v-(H.totalDegree-2))*83800+2*131071 ≤
      (∑ i,(M-μ i)) + altitude (131071+D.natDegree) H := by
  let κ := if M≤7 then 1 else 2
  let n := H.totalDegree-2
  let F := pd 3 (pd 3 H)
  have hn : F ≠ 0 := second_ne ht
  have hw : Raw.index F ≤ 0 := index_lo 3 (index_lo 3 hu.le)

  have hdn : F.totalDegree≤n := by
    have hh₁ := degree_step 3 (degree_step 3 (le_refl H.totalDegree))
    unfold F n
    rwa [Nat.sub_sub] at hh₁
  have hb : F.totalDegree≤247 := hdn.trans (by unfold n;omega)
  have hd : ¬ H ∣ F := by
    intro h
    have := Raw.index_factor hn h
    omega
  obtain ⟨table⟩ := g.table
  have hex : ∃ z∈fam.labels, eval (state ((fam.g z).map ρ)) F ≠ 0 := by
    by_contra! he
    exact hh.high.not_ge (regular_section hh.toRich table.toSetup
      (full_box.mpr ⟨hb,hw.trans (by decide : 0≤106)⟩) hd (fun z hz _ _ => he z hz)).le
  obtain ⟨z,hz,hne⟩ := hex
  obtain ⟨J,hc,hs⟩ := chosen ρ fam hz
  have hdeg := read_degree (P:=(fam.g z).map ρ) ((Polynomial.natDegree_map_le ..).trans (τ.fits z hz)) F

  let val := fun i => min (μ i) M - κ
  let v := fun i => if i∈J then val i else val i-n
  have drop (i : I) : lineX (grid ρ i)^(val i) ∣ tube (grid ρ i) (word ρ fam i) F := by
    unfold val κ
    split
    · exact dvd_trans (pow_dvd_pow _ (by omega)) (second_drop (hp i).divides)
    exact dvd_trans (pow_dvd_pow _ (by omega)) (partial_drop (partial_drop (hp i).divides))
  have hroot (i : I) : localX (grid ρ i)^v i ∣ eval (state ((fam.g z).map ρ)) F := by
    unfold v
    split
    next hi => exact read_order (hs i hi) (drop i)
    have hdiv : lineX (grid ρ i)^(val i-n) ∣ F := by
      refine lift_dvd (β:=word ρ fam i) hw hdn (by unfold n;omega) ?_
      intro j hj
      exact dvd_trans (pow_dvd_pow _ (by omega)) (flat_jet_iter hw (drop i) j)
    obtain ⟨G,hG⟩ := hdiv
    rw [hG,map_mul,map_pow,lineX,eval_C]
    exact dvd_mul_right _ _
  have hr := (roots_bound (J:=univ) (μ:=v) (grid_inj ρ) hne (fun i _ => hroot i)).trans hdeg
  have hsum : (M-κ)*178344+(M-κ-n)*83800 ≤ (∑ i,(M-μ i)) + ∑ i,v i := by
    have hi : (∑ _ : I,(M-κ-n)) = (M-κ-n)*262144 := by simp [IRSProfile.card_index,mul_comm]
    have hj : (∑ i : I, if i∈J then min (M-κ) n else (0:ℕ)) = min (M-κ) n *178344 := by
      rw [←sum_filter,filter_mem_eq_inter,univ_inter,sum_const,hc,smul_eq_mul,mul_comm]
    rw [show (M-κ)*178344+(M-κ-n)*83800=(M-κ-n)*262144+min (M-κ) n*178344 by omega,
      ←hi,←hj,←sum_add_distrib,←sum_add_distrib]
    exact sum_le_sum (fun i _ => by unfold v val;split <;> omega)
  have he := second_height (H:=H) hn (131071+D.natDegree)
  change (M-κ)*178344+(M-κ-n)*83800+2*131071 ≤ _
  refine (Nat.add_le_add hsum (Nat.mul_le_mul_left 2 (Nat.le_add_right _ D.natDegree))).trans ?_
  rw [Nat.add_assoc]
  exact Nat.add_le_add_left ((Nat.add_le_add_right hr _).trans he) _

theorem Trace.spot_balance (τ : Trace ρ fam D S) (g : Inlet ρ fam R E)
    (hh : PrimeCase fam jets R H) (hu : Raw.index H=6)
    (ht : Clipped.endWeight H=2)
    (hp : ∀ i,Precision (grid ρ i) (word ρ fam i) H (μ i)) :
    ∀ s≤Bevel.topSlope H, Bevel.Spot.Balance H.totalDegree s (altitude (131071+D.natDegree) H) μ := by
  intro s hs M
  unfold Bevel.Spot.quota
  split
  next hb => exact τ.all_spot g hh hu ht hp hb M
  split
  next hl =>
    exact (Nat.add_le_add (le_refl _) (Nat.mul_le_mul_left 2 (Nat.le_add_right _ _))).trans
      (τ.second_reserve g hh hu ht hp M hl)
  split
  next hM =>
    obtain ⟨rfl,hb⟩ := hM
    have := τ.floor_reserve g hh hu ht hp 8 (by decide) (by decide) hb
    norm_num at this
    omega
  exact Nat.zero_le _

end Aster71.Swell
end
end SpotBalance

section SpotHalt
section
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1982000
set_option maxRecDepth 22000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Swell

open Finset
open scoped Classical
variable {a b c d e h i j l m n p q r s t u v w : ℕ}

open MvPolynomial Module Koala73.Geometry Koala73.Loom
open Layers Raw Census Contact Banner Tests
open ProximityPrize.Benchmark Koala73.Protocol
open scoped Pointwise
local notation "Coord" => Fin 4
variable {k : Type} [Field k] {fam : Family} {ρ : K →+* k} {z : K}
  {R H : Form k} {D : Polynomial k} {S : Axis k} {δ γ : ℕ}
  {μ : I → ℕ} {J : Finset I} {P : Polynomial k}

variable {E Φ : Type} [Field E] [Field Φ] [Algebra E Φ]
  [Algebra (Polynomial k) E] [IsFractionRing (Polynomial k) E]
  [CharP k 2130706433] [CharP E 2130706433] [Infinite E]
  {φ : MvPolynomial Coord E →ₐ[E] Φ}
  {y : Polynomial Φ}

local notation "toE" => MvPolynomial.map (σ:=Coord) (algebraMap (Polynomial k) E)
local notation "jets" => fieldJet E ρ fam


open Clipped Bevel

theorem Trace.spotD {r₂ : ℕ} (τ : Trace ρ fam D S) (g : Inlet ρ fam R E)
    (hh : PrimeCase fam jets R H) (hu : Raw.index H ≤ 12)
    (hu₆ : Raw.index H = 6) (htop : Clipped.endWeight H = 2)
    (hpair : DoubleCut.topPair H=r₂)
    (hp : Bevel.Spot.PlanD H.totalDegree (Raw.index H) r₂) : False := by
  let d := 131071+D.natDegree
  have hd : d≤132078 := (Nat.add_le_add_left τ.short 131071).trans (by decide)
  have hL : altitude d H ≤ (H.totalDegree+Raw.index H)*178344 := by
    by_contra! he
    exact hh.high.not_ge (Inlet.tall_cost hh.toRich g he.le hd τ.fits).le
  obtain ⟨a,w,z₀,p₀,l,d₀,c,p,hfund⟩ := hp
  obtain ⟨L₀,L₁,m,e,δ,hS,hS',he,hallow,hF⟩ := Bevel.Spot.choose_funds hfund
    τ.short (altitude_degree d hh.prime.ne_zero) hL H rfl rfl
  have hq := DoubleCut.span_width (E:=E) htop hu₆ hpair
  obtain ⟨L,hL',hAL,φ,hφ,hf⟩ := field hh.full.prime
  have ho : OrderedD H.totalDegree a w z₀ p₀ r₂ := by
    intro t
    have hv := (DoubleCut.view_incrementC hφ (base_ne hh.prime.ne_zero)
      ((base_degree _).le.trans hF.meter.size) ((base_index _).le.trans hF.meter.width)
      ((DoubleCut.base_top H).trans htop) hF.meter.cap ((DoubleCut.base_pair H).trans hpair) hF.meter.joint t).2
    simpa only [base_degree,base_index,hu₆,hq] using hv
  obtain ⟨r,hr,hs⟩ := p.supply ho
  have hr' : ∑ t ∈ range (w+1), DoubleCut.incrementC a w z₀ p₀ r₂ H.totalDegree (Raw.index H) (DoubleCut.spanIndex r₂ (toE H)) t*r t ≤ c := by
    rw [hq];exact hr
  choose μ hμ using fun i => precision_exists hh.toAtom (grid ρ i) (word ρ fam i)
  obtain ⟨n,hn,y,hy,hroof,h₀⟩ := Bevel.Spot.interpolateSliding hh.toAtom τ.positive htop hpair hS hS'
    (bdr:=r) (π:=S.swap l) (fun P hv => Bevel.stable_axis S P hv) hμ IRSProfile.card_index (τ.spot_balance g hh hu₆ htop hμ) hφ hF hr'
  obtain ⟨table⟩ := g.table
  exact rejectD hh.full table hh.large hh.band (hh.toAtom.short g.seed) hφ hf
    ρ h₀ hroof hq hu₆ p (hs n hn) τ.short he
    (fun z hz i j h₁ h₂ => τ.further hh hu hμ hφ hallow hy hz h₁ h₂)



end Aster71.Swell
end
end
end SpotHalt
end
