-- TripleHigh
import ProximityPrize.SubmissionLower.Slateord9_21
import ProximityPrize.SubmissionLower.Slateord9_18
import ProximityPrize.SubmissionLower.QuadraticContact
set_option linter.all false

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
