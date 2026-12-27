-- QuadCost
import ProximityPrize.SubmissionLower.Slateord9_24
import ProximityPrize.SubmissionLower.QuadraticContact
set_option linter.all false
set_option Elab.async false

set_option autoImplicit false

section QuadCost
set_option autoImplicit false
set_option Elab.async false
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

theorem flat_fourth (hu : Raw.index H ≤ 6) (hd : H.totalDegree ≤ 229) :
    (fourth H).totalDegree ≤ 229 ∧ Raw.index (fourth H) ≤ 0 := by
  have drop (i : Coord) (F : Form k) : (pd i F).totalDegree ≤ F.totalDegree := by
    apply Finset.sup_le
    intro x hx
    have he := mem_support_iff.mp hx
    rw [coeff_pderiv] at he
    have hl : (x+Finsupp.single i 1).degree ≤ F.totalDegree :=
      le_totalDegree (mem_support_iff.mpr (left_ne_zero_of_mul he))
    rw [map_add Finsupp.degree] at hl
    exact (Nat.le_add_right _ _).trans hl

  have hd' (i j q o : Coord) : (pd i (pd j (pd q (pd o H)))).totalDegree ≤ 229 :=
    (drop i _).trans ((drop j _).trans ((drop q _).trans ((drop o _).trans hd)))
  have hb (i j q o : Coord) (hv : i.val+j.val+q.val+o.val=6) :
      pd i (pd j (pd q (pd o H))) ∈ box k 229 0 0 := by
    have ht := index_lo i (index_lo j (index_lo q (index_lo o hu)))
    exact full_box.mpr ⟨hd' _ _ _ _,by omega⟩
  apply full_box.mp
  unfold fourth
  have step (i j q o : Coord) (hv : i.val+j.val+q.val+o.val=6) (t : ℕ) :
      (t:Form k)* pd i (pd j (pd q (pd o H))) ∈ box k 229 0 0 := by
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

theorem Trace.fourth_reserve (τ : Trace ρ fam D S) (g : Inlet ρ fam R E)
    (hh : PrimeCase fam jets R H) (hu : Raw.index H=6) (hn : fourth H≠0)
    (hp : ∀ i,Precision (grid ρ i) (word ρ fam i) H (μ i)) (M : ℕ) (hM : M≤9) :
    (M-3)*178363+4*(131071+D.natDegree) ≤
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
      (full_box.mpr ⟨hb,hw.trans (by decide : 0≤98)⟩) hd (fun z hz _ _ => he z hz)).le
  obtain ⟨z,hz,hne⟩ := hex
  obtain ⟨J,hc,hs⟩ := chosen ρ fam hz
  have hdeg := fourth_height ((Polynomial.natDegree_map_le ..).trans (τ.fits z hz)) hne
  have hr := roots_bound (J:=J) (μ:=fun i => min (μ i) 9-3) (grid_inj ρ) hne
    (fun i hi => read_order (hs i hi) (fourth_drop hu.le (hp i).divides))
  have hsum : (M-3)*178363 ≤ (∑ i∈J,(M-μ i)) + ∑ i∈J,(min (μ i) 9-3) := by
    rw [←hc,mul_comm (M-3),←smul_eq_mul,←sum_const,←sum_add_distrib]
    exact sum_le_sum (fun i _ => by omega)
  have hfull := sum_le_univ_sum_of_nonneg (s:=J) (f:=fun i => M-μ i) (fun _ => Nat.zero_le _)
  refine (Nat.add_le_add_right hsum _).trans ?_
  rw [Nat.add_assoc]
  exact Nat.add_le_add hfull ((Nat.add_le_add_right hr _).trans hdeg)

end Aster71.Swell
end
end QuadReserve
