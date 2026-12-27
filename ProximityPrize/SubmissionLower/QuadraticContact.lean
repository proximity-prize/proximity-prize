import ProximityPrize.SubmissionLower.Slateord9_23
import ProximityPrize.SubmissionLower.LinearComplete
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
set_option Elab.async false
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
    ∀ M, M≤7 → (M-1)*178363+2*(131071+D.natDegree) ≤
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
  have hb : F.totalDegree ≤ 229 :=
    (drop 3 _).trans ((drop 3 _).trans (hh.toAtom.degree g.seed))
  have hd : ¬ H ∣ F := by
    intro h
    have := Raw.index_factor hn h
    omega
  obtain ⟨table⟩ := g.table
  have hex : ∃ z∈fam.labels, eval (state ((fam.g z).map ρ)) F ≠ 0 := by
    by_contra! he
    exact hh.high.not_ge (regular_section hh.toRich table.toSetup
      (full_box.mpr ⟨hb,hw.trans (by decide : 0≤98)⟩) hd (fun z hz _ _ => he z hz)).le
  obtain ⟨z,hz,hne⟩ := hex
  obtain ⟨J,hc,hs⟩ := chosen ρ fam hz
  have hdeg := read_degree (P:=(fam.g z).map ρ) ((Polynomial.natDegree_map_le ..).trans (τ.fits z hz)) F
  have hr := roots_bound (J:=J) (μ:=fun i => min (μ i) 7-1) (grid_inj ρ) hne
    (fun i hi => read_order (hs i hi) (second_drop (hp i).divides))
  have hsum : (M-1)*178363 ≤ (∑ i∈J,(M-μ i)) + ∑ i∈J,(min (μ i) 7-1) := by
    rw [←hc,mul_comm (M-1),←smul_eq_mul,←sum_const,←sum_add_distrib]
    exact sum_le_sum (fun i _ => by omega)
  have hfull := sum_le_univ_sum_of_nonneg (s:=J) (f:=fun i => M-μ i) (fun _ => Nat.zero_le _)
  refine (Nat.add_le_add_right hsum _).trans ?_
  rw [Nat.add_assoc]
  exact Nat.add_le_add hfull ((Nat.add_le_add_right (hr.trans hdeg) _).trans (second_height hn _))

end Aster71.Swell
end
end TripleReserve
