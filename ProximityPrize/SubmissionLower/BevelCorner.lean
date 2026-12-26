-- ElevenShape
import ProximityPrize.SubmissionLower.Slateord6_3
import ProximityPrize.SubmissionLower.Slateord6_20
import ProximityPrize.SubmissionLower.Slateord6_2
import ProximityPrize.SubmissionLower.Slateord9_22
set_option linter.all false

set_option autoImplicit false

section ElevenShape
set_option autoImplicit false
set_option Elab.async false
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

theorem six_left (hx : x∈H.support) (h₀ : x 0=2) (h₁ : x 1=6) (h₂ : x 2=0) (h₃ : x 3=0) :
    iter 0 2 (iter 1 6 H) ≠ 0 := by
  have he : x = (0:Shape) + Finsupp.single 0 2 + Finsupp.single 1 6 := by
    ext i;fin_cases i <;> simp [h₀,h₁,h₂,h₃]
  have hn := mem_support_iff.mp hx
  rw [he] at hn
  have hh := nonzero_after 0 (by simp) (nonzero_after 1 (by simp) hn)
  intro hz
  exact hh (by simp [hz])

theorem five_left (hx : x∈H.support) (h₀ : x 0=4) (h₁ : x 1=5) (h₂ : x 2=0) (h₃ : x 3=0) :
    iter 0 3 (iter 1 5 H) ≠ 0 := by
  have he : x = Finsupp.single 0 1 + Finsupp.single 0 3 + Finsupp.single 1 5 := by
    ext i;fin_cases i <;> simp [h₀,h₁,h₂,h₃]
  have hn := mem_support_iff.mp hx
  rw [he] at hn
  have hh := nonzero_after 0 (by simp) (nonzero_after 1 (by simp) hn)
  intro hz
  exact hh (by simp [hz])

theorem mixed_left (hx : x∈H.support) (h₀ : x 0=4) (h₁ : x 1=4) (h₂ : x 2=1) (h₃ : x 3=0) :
    iter 0 3 (iter 1 4 (pd 2 H)) ≠ 0 := by
  have he : x = Finsupp.single 0 1 + Finsupp.single 0 3 +
      Finsupp.single 1 4 + Finsupp.single 2 1 := by
    ext i;fin_cases i <;> simp [h₀,h₁,h₂,h₃]
  have hn := mem_support_iff.mp hx
  rw [he] at hn
  have hh := nonzero_after 0 (by simp) (nonzero_after 1 (by simp) (nonzero_after 2 (by simp) hn))
  rw [iter_one] at hh
  intro hz
  exact hh (by simp [hz])

end Triple.Eleven
end Aster71.Contact
end
end ElevenShape

section ElevenPay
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

open Bevel
variable {x : Shape} {F : Form k}

theorem Trace.linear_eleven (τ : Trace ρ fam D S) (g : Inlet ρ fam R E)
    (hh : PrimeCase fam jets R H) (hu : Raw.index H=6)
    (hp : ∀ i,Precision (grid ρ i) (word ρ fam i) H (μ i))
    (hn : F≠0) (hl : topSlope F ≤ 1)
    (hcost : altitude (131071+D.natDegree) F+8*(131071+D.natDegree) ≤ altitude (131071+D.natDegree) H)
    (h7 : ∀ {α β : k} {m : ℕ},lineX α^m ∣ tube α β H → 7≤m →
      ∀ j≤1,lineX α ∣ tube α β (iter 0 j F))
    (h8 : ∀ {α β : k} {m : ℕ},lineX α^m ∣ tube α β H → 8≤m →
      lineX α^2 ∣ tube α β F) :
    1489083 ≤ (∑ i,(8-μ i)) + altitude (131071+D.natDegree) H := by
  obtain ⟨hw,hb⟩ := linear_shape hl
  have hd : ¬ H ∣ F := by
    intro h
    have := Raw.index_factor hn h
    omega
  obtain ⟨table⟩ := g.table
  have hex : ∃ z∈fam.labels, eval (state ((fam.g z).map ρ)) F ≠ 0 := by
    by_contra! he
    exact hh.high.not_ge (regular_section hh.toRich table.toSetup
      (full_box.mpr ⟨hb.trans (by decide : 1≤220),hw.trans (by decide : 0≤95)⟩)
      hd (fun z hz _ _ => he z hz)).le
  obtain ⟨z,hz,hne⟩ := hex
  obtain ⟨J,hc,hs⟩ := chosen ρ fam hz
  have hdeg := read_degree (P:=(fam.g z).map ρ) ((Polynomial.natDegree_map_le ..).trans (τ.fits z hz)) F
  let v := fun i => if i∈J ∧ 8≤μ i then 2 else if 7≤μ i then 1 else (0:ℕ)
  have hroot (i : I) : localX (grid ρ i)^v i ∣ eval (state ((fam.g z).map ρ)) F := by
    unfold v
    split
    next hi => exact read_order (hs i hi.1) (h8 (hp i).divides hi.2)
    split
    next hi =>
      have hdiv : lineX (grid ρ i)^1 ∣ F := by
        apply lift_dvd (β:=word ρ fam i) hw hb (by decide)
        intro j hj
        rw [pow_one]
        exact h7 (hp i).divides hi j hj
      obtain ⟨G,hG⟩ := hdiv
      rw [hG,map_mul,map_pow,lineX,eval_C]
      exact dvd_mul_right _ _
    rw [pow_zero]
    exact one_dvd _
  have hr := (roots_bound (J:=univ) (μ:=v) (grid_inj ρ) hne (fun i _ => hroot i)).trans hdeg
  have hsum : 262144+178373 ≤ (∑ i,(8-μ i)) + ∑ i,v i := by
    have hu' : (∑ _ : I,(1:ℕ)) = 262144 := by simp [IRSProfile.card_index]
    have hj : (∑ i : I, if i∈J then 1 else (0:ℕ)) = 178373 := by
      rw [←sum_filter,filter_mem_eq_inter,univ_inter,sum_const,hc];decide
    rw [←hu',←hj,←sum_add_distrib,←sum_add_distrib]
    exact sum_le_sum (fun i _ => by unfold v;by_cases hi : i∈J <;> simp only [hi,true_and,false_and,if_true,if_false] <;> split_ifs <;> omega)
  omega

theorem Trace.residual_eleven (τ : Trace ρ fam D S)
    (hp : ∀ i,Precision (grid ρ i) (word ρ fam i) H (μ i))
    (hs : topSlope H=14)
    (ht : ∀ x∈H.support,Finsupp.weight Bevel.slope x=14 → x.degree=11)
    (hx : x∈H.support) (hw : Finsupp.weight Bevel.slope x=14) :
    1489083 ≤ (∑ i,(8-μ i)) + altitude (131071+D.natDegree) H := by
  have hdeg := ht x hx hw
  have h₀ : x 0=8 := by rw [slope_eq,deg_eq] at hw;rw [deg_eq] at hdeg;omega
  obtain ⟨x,rfl⟩ := lower_term (by omega : 0<x 0)
  have hy : x.degree=10 := by rw [map_add Finsupp.degree,Finsupp.degree_single] at hdeg;omega
  have hs' : Finsupp.weight Bevel.slope x=13 := by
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
  have h₁ : (H.coeff x).natDegree + d*10 ≤ altitude d H := by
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
  let v := fun i => if 8≤μ i then 1 else (0:ℕ)
  have hr := roots_bound (J:=J) (μ:=v) (grid_inj ρ) hne (fun i hi => by
    unfold v
    split
    · rw [pow_one]
      exact Eleven.residual_root hs ht hy hs' (hJ i hi) ‹_› (hp i).divides
    rw [pow_zero];exact one_dvd _)
  have hsum : 178373 ≤ (∑ i∈J,(8-μ i)) + ∑ i∈J,v i := by
    have hv : 178373 = ∑ _i∈J,(1:ℕ) := by simp [hc]
    rw [hv,←sum_add_distrib]
    exact sum_le_sum (fun i _ => by unfold v;split <;> omega)
  have hfull := sum_le_univ_sum_of_nonneg (s:=J) (f:=fun i => 8-μ i) (fun _ => Nat.zero_le _)
  have hd : 131071≤d := by unfold d;omega
  change 1489083 ≤ _ + altitude d H
  omega

end Aster71.Swell
end
end ElevenPay
