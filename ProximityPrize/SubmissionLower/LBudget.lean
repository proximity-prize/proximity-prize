import ProximityPrize.SubmissionLower.Slateord6_3
import ProximityPrize.SubmissionLower.Slateord9_21
import ProximityPrize.SubmissionLower.CroppedRank
set_option Elab.async false

set_option linter.all false
section SlopeRows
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
namespace LineEight
theorem to_flat_dvd {α β : k} (hs : topSlope F≤0)
    (h : lineX α^m ∣ tube α β F) : lineX α^m ∣ F := by
  have hi := (linear_shape (show topSlope F≤1 by omega)).1
  have hd := (slope_range F).1.trans hs
  refine lift_dvd (β:=β) hi hd (by decide) ?_
  intro j hj
  rw [show j=0 by omega,iter_zero]
  exact h

def cut (x : Shape) (H : Form k) :=
  iter 0 (x 0) (iter 1 (x 1) (iter 2 (x 2) (iter 3 (x 3) H)))

theorem cut_cost (hn : cut x H ≠ 0) (d : ℕ) :
    altitude d (cut x H) + x.degree*d ≤ altitude d H := by
  unfold cut at *
  have h₁ := iter_source 0 hn
  have h₂ := iter_source 1 h₁
  have h₃ := iter_source 2 h₂
  have v₀ := iter_cost 0 hn d
  have v₁ := iter_cost 1 h₁ d
  have v₂ := iter_cost 2 h₂ d
  have v₃ := iter_cost 3 h₃ d
  simp only [deg_eq,add_mul]
  omega

theorem step_mem (i : Coord) (n : ℕ) (h : x∈(iter i n H).support) :
    x+Finsupp.single i n ∈ H.support := by
  induction n generalizing H with
  | zero => simpa using h
  | succ n ih =>
    rw [iter_next] at h
    have hh := mem_support_iff.mp (ih h)
    rw [coeff_pderiv,add_assoc,←Finsupp.single_add] at hh
    exact mem_support_iff.mpr (left_ne_zero_of_mul hh)

theorem cut_flat (hu : ord x=6) (hm : ∀ y∈H.support, ord y=6 → y.degree≤x.degree)
    (hi : Raw.index H=6) : topSlope (cut x H)≤0 := by
  apply Finset.sup_le
  intro y hy
  unfold cut at hy
  have h := step_mem 3 _ (step_mem 2 _ (step_mem 1 _ (step_mem 0 _ hy)))
  rw [show y + Finsupp.single 0 (x 0) + Finsupp.single 1 (x 1) + Finsupp.single 2 (x 2)
      + Finsupp.single 3 (x 3) = y+x by ext i;fin_cases i <;> simp] at h
  have hl : ord (y+x) ≤ 6 := (Finset.le_sup (f:=fun z : Shape => ord z) h).trans hi.le
  have he : ord (y+x)=6 := by
    rw [ord_eq] at hu hl ⊢
    simp only [Finsupp.add_apply] at hl ⊢
    omega
  have hd := hm _ h he
  rw [map_add Finsupp.degree,deg_eq] at hd
  rw [slope_eq,deg_eq]
  omega

theorem cut_ne (hx : x∈H.support) (hd : x.degree≤16) : cut x H ≠ 0 := by
  have hu : x = (0:Shape) + Finsupp.single 0 (x 0) + Finsupp.single 1 (x 1) +
      Finsupp.single 2 (x 2) + Finsupp.single 3 (x 3) := by ext i;fin_cases i <;> simp
  have hn := mem_support_iff.mp hx
  rw [hu] at hn
  rw [deg_eq] at hd
  have he := nonzero_after 0 (by simp;omega) (nonzero_after 1 (by simp;omega)
    (nonzero_after 2 (by simp;omega) (nonzero_after 3 (by simp;omega) hn)))
  intro h
  unfold cut at h
  rw [h] at he
  exact he rfl

theorem two_zero (ht : Clipped.endWeight H≤1) : pd 3 (pd 3 H)=0 := by
  by_contra hz
  obtain ⟨x,hx⟩ := support_nonempty.mpr hz
  have h := step_mem 3 2 (H:=H) (x:=x) hx
  have hl := (Finset.le_sup (f:=Finsupp.weight Clipped.tag) h).trans ht
  rw [Clipped.tag_eq,Finsupp.add_apply,Finsupp.single_eq_same] at hl
  omega

variable {ι : Type} [Fintype ι] {pin msg : ι → k} {μ : ι → ℕ}

theorem budget (hi : Function.Injective pin) (hc : Fintype.card ι=262144)
    (hp : ∀ i,Precision (pin i) (msg i) H (μ i))
    (hu : Raw.index H=6) (ht : Clipped.endWeight H≤1) (hb : H.totalDegree≤16)
    (hd : 131071≤d)
    (drop : ∀ (x : Shape), ord x=6 → x 3 ≤ 1 → x.degree≤10 →
      ∀ i, lineX (pin i)^(min (μ i) 8-(8-(12-x.degree)/2)) ∣ tube (pin i) (msg i) (cut x H)) :
    1441781 ≤ (∑ i,(8-μ i)) + altitude d H := by
  have hn : H ≠ 0 := by intro hz;rw [hz] at hu; simp [Raw.index,weightedTotalDegree] at hu
  obtain ⟨x,hx,he⟩ := H.support.exists_mem_eq_sup (support_nonempty.mpr hn) (fun y => ord y)
  have hs : (H.support.filter fun x => ord x=6).Nonempty :=
    ⟨x,mem_filter.mpr ⟨hx,he.symm.trans hu⟩⟩
  obtain ⟨v,hv,hmax⟩ := exists_max_image _ (fun x => x.degree) hs
  obtain ⟨hv,hq⟩ := mem_filter.mp hv
  have hn := cut_ne hv ((le_totalDegree hv).trans hb)
  have hcost := cut_cost hn d
  have hs := cut_flat hq (fun y hy hy' => hmax y (mem_filter.mpr ⟨hy,hy'⟩)) hu
  have hh := Nat.mul_le_mul_left v.degree hd
  by_cases hl : 11≤v.degree
  · omega
  have ht' : v 3≤1 := by
    rw [←Clipped.tag_eq]
    exact (Finset.le_sup (f:=Finsupp.weight Clipped.tag) hv).trans ht
  obtain ⟨y,hy⟩ := support_nonempty.mpr hn
  let R := (12-v.degree)/2
  let val := fun i => min (μ i) 8-(8-R)
  have hr := roots_bound (J:=univ) (μ:=val) hi (mem_support_iff.mp hy) (fun i _ =>
    line_coeff.mp (to_flat_dvd hs (drop v hq ht' (by omega) i)) y)
  have hv : R*262144 ≤ (∑ i,(8-μ i)) + ∑ i,val i := by
    have he : R*262144 = ∑ _i : ι,R := by simp [hc,Nat.mul_comm]
    rw [←sum_add_distrib,he]
    exact sum_le_sum (fun i _ => by unfold val R;omega)
  have he := Raw.ceiling d _ y hy
  unfold R at hv
  omega
end LineEight
end Triple
end Aster71.Contact
end
end SlopeRows
