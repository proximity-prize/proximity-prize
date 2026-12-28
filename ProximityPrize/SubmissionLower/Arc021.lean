import ProximityPrize.SubmissionLower.RayTailB
import ProximityPrize.SubmissionLower.Arc020
import Mathlib.Algebra.Polynomial.Homogenize
import ProximityPrize.SubmissionLower.Arc009

set_option linter.all false
set_option Elab.async false

section UnitArc021
-- Adapted from the Koala 71.00 proof for Koala 71.01. This file incorporates selected, revised and regrouped proofs.
section
set_option autoImplicit false
set_option linter.unusedSectionVars false

/- AsterAltitude71 -/
section
/-! Exact physical heights, with the sharp lower bound supplied by a highest jet monomial. -/
set_option maxHeartbeats 900000
set_option maxRecDepth 14000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Raw
open MvPolynomial Finset Koala73.Geometry Koala73.Loom Census
open scoped Classical

local notation "Coord" => Fin 4
variable {k E : Type} [Field k] [Field E] [Algebra (Polynomial k) E]
  [IsFractionRing (Polynomial k) E] {b u a w m n i j d : ℕ}
  {R S H F G Q : MvPolynomial Coord (Polynomial k)}
  {x : Coord → E}
local notation "ν" => algebraMap (Polynomial k) E
local notation "toE" => MvPolynomial.map (σ:=Coord) (algebraMap (Polynomial k) E)

def altitude (d : ℕ) (F : MvPolynomial Coord (Polynomial k)) :=
  weightedTotalDegree (weight d) (wide F)

theorem altitude_iff :
    altitude d F ≤ m ↔ Height d m F := by
  rw [altitude,cap_equiv]
  constructor
  · intro h a ha
    have hp : F.coeff a ≠ 0 := mem_support_iff.mp ha
    have hi : a.optionElim (F.coeff a).natDegree ∈ (wide F).support := by
      rw [mem_support_iff,wide_coeff,Polynomial.coeff_natDegree]
      exact Polynomial.leadingCoeff_ne_zero.mpr hp
    simpa only [weight_eq] using h _ hi
  intro h a ha
  have hx := mem_support_iff.mp ha
  conv at hx => lhs;rw [←Finsupp.optionElim_some a,wide_coeff]
  have hn : F.coeff a.some ≠ 0 := by
    intro hz
    exact hx (by rw [hz,Polynomial.coeff_zero])
  have hn' := h _ (mem_support_iff.mpr hn)
  rw [←Finsupp.optionElim_some a,weight_eq]
  exact (Nat.add_le_add_right (Polynomial.le_natDegree_of_ne_zero hx) _).trans hn'

theorem ceiling (d : ℕ) (F : MvPolynomial Coord (Polynomial k)) :
    Height d (altitude d F) F :=
  altitude_iff.mp le_rfl

theorem altitude_mul (hF : F ≠ 0) (hG : G ≠ 0) (d : ℕ) :
    altitude d (F*G) = altitude d F + altitude d G := by
  unfold altitude
  rw [map_mul,weight_mul _ (wide_ne hF) (wide_ne hG)]

theorem altitude_mono (hd : d ≤ n) (F : MvPolynomial Coord (Polynomial k)) :
    altitude d F ≤ altitude n F := by
  apply altitude_iff.mpr
  intro i hi
  exact (Nat.add_le_add_left (Nat.mul_le_mul_right _ hd) _).trans (ceiling n F i hi)

theorem altitude_degree (d : ℕ) (hF : F ≠ 0) :
    d*F.totalDegree ≤ altitude d F := by
  obtain ⟨i,hi,he⟩ := F.support.exists_mem_eq_sup (support_nonempty.mpr hF)
    (fun x => x.sum fun _ a => a)
  rw [totalDegree,he]
  have h₀ := ceiling d F i hi
  exact (Nat.le_add_left _ _).trans h₀

theorem altitude_factors (d : ℕ) (hF : F ≠ 0) (hH : H ∣ F) :
    altitude d H ≤ altitude d F := by
  obtain ⟨G,rfl⟩ := hH
  rw [altitude_mul (left_ne_zero_of_mul hF) (right_ne_zero_of_mul hF)]
  exact Nat.le_add_right ..

end Aster71.Raw
end
end

/- AsterSeed71 -/
section
/-! A short physical polynomial and its factors over the polynomial ring, with both jet degrees and exact physical heights. -/
set_option maxHeartbeats 900000
set_option maxRecDepth 14000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Raw
open MvPolynomial Finset Koala73.Geometry Koala73.Loom Census
open scoped Classical

local notation "Coord" => Fin 4
variable {k E : Type} [Field k] [Field E] [Algebra (Polynomial k) E]
  [IsFractionRing (Polynomial k) E] {b u a w m n i j d : ℕ}
  {R S H F G Q : MvPolynomial Coord (Polynomial k)}
  {x : Coord → E}
local notation "ν" => algebraMap (Polynomial k) E
local notation "toE" => MvPolynomial.map (σ:=Coord) (algebraMap (Polynomial k) E)

open Layers Koala73.Protocol
variable {f : Family} {y : K → Coord → E} {T S₀ : Finset K}
  {W : Trial} {D : MvPolynomial Coord (Polynomial k)}
  [CharP E 2130706433] [Infinite E]

theorem index_mul (hf : F ≠ 0) (hg : G ≠ 0) : index (F*G) = index F+index G := by
  let L := FractionRing (Polynomial k)
  rw [←base_index (E:=L),map_mul,idx,weight_mul _ (base_ne hf) (base_ne hg)]
  exact congrArg₂ Nat.add (base_index F) (base_index G)

theorem index_le_degree (F : MvPolynomial Coord (Polynomial k)) :
    index F ≤ 3*F.totalDegree := by
  let L := FractionRing (Polynomial k)
  rw [←base_index (E:=L),←base_degree (E:=L) F]
  exact idx_le _

theorem degree_factor (hr : R ≠ 0) (h : H ∣ R) : H.totalDegree ≤ R.totalDegree := by
  obtain ⟨G,rfl⟩ := h
  rw [totalDegree_mul_of_isDomain (left_ne_zero_of_mul hr) (right_ne_zero_of_mul hr)]
  exact Nat.le_add_right ..

theorem index_factor (hr : R ≠ 0) (h : H ∣ R) : index H ≤ index R := by
  obtain ⟨G,rfl⟩ := h
  rw [index_mul (left_ne_zero_of_mul hr) (right_ne_zero_of_mul hr)]
  exact Nat.le_add_right ..

structure Seed (f : Family) (y : K → Coord → E)
    (R : MvPolynomial Coord (Polynomial k)) : Prop where
  ne : R ≠ 0
  degree : R.totalDegree ≤ 247
  order : index R ≤ 106
  height : altitude 132078 R < 183*178344
  vanishes : ∀ z ∈ f.labels,eval (y z) (toE R) = 0
  count : 250220000000000000 = f.labels.card

structure Atom (R H : MvPolynomial Coord (Polynomial k)) : Prop where
  prime : Prime H
  divides : H ∣ R
  positive : 0 < index H

namespace Atom
variable (h : Atom R H)
include h

theorem degree_pos : 0 < H.totalDegree := by
  have := index_le_degree H
  have := h.positive
  omega

theorem typeCap : TypeCap (toE H) H.totalDegree (index H) :=
  ⟨local_prime h.prime h.degree_pos,base_degree _,base_index _⟩

theorem short_height (hr : Seed f y R) : altitude 132078 H < 183*178344 :=
  (altitude_factors _ hr.ne h.divides).trans_lt hr.height

theorem box (hr : Seed f y R) : PolyBox k (183*178344) (toE H) :=
  polyBox_map (altitude_iff.mp (h.short_height hr).le)

theorem degree (hr : Seed f y R) : H.totalDegree ≤ 247 :=
  (degree_factor hr.ne h.divides).trans hr.degree

theorem bound (hr : Seed f y R) : index H ≤ 106 :=
  (index_factor hr.ne h.divides).trans hr.order

theorem short (hr : Seed f y R) : ShortEq k (toE H) :=
  (h.box hr).short (by decide) ((base_degree H).le.trans (h.degree hr))

end Atom
end Aster71.Raw
end
end

/- AsterContactBox71 -/
section
/-! Physical polynomials in ordinary jet coordinates, with an optional cap on the third exponent. -/
set_option maxHeartbeats 1000000
set_option maxRecDepth 16000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Contact
open MvPolynomial Finset Module Koala73.Geometry Koala73.Loom Koala73.Pivot7101
open Layers Raw Census
open scoped Classical Pointwise
local notation "Coord" => Fin 4

abbrev Shape := Coord →₀ ℕ
abbrev Form (k : Type) [Field k] := MvPolynomial Coord (Polynomial k)

variable {k : Type} [Field k] {a b c d e f h i j l m n p q r s t u v w : ℕ}
  {F G H Q R : Form k} {x y : Shape} {α β : k}
local notation "cc" => MvPolynomial.C (σ:=Coord) (R:=Polynomial k)
local notation "xx" => MvPolynomial.X (R:=Polynomial k) (σ:=Coord)

def ord (x : Shape) := Finsupp.weight Fin.val x

theorem ord_eq (x : Shape) : ord x = x 1 + 2*x 2 + 3*x 3 := by
  rw [ord,Finsupp.weight_eq_sum]
  simp [Fin.sum_univ_succ,smul_eq_mul]
  omega

theorem deg_eq (x : Shape) : x.degree = x 0+x 1+x 2+x 3 := by
  rw [Finsupp.degree_eq_weight_one,Finsupp.weight_eq_sum]
  simp [Fin.sum_univ_succ,smul_eq_mul,add_assoc]

def entries (a w l : ℕ) : Finset Shape :=
  (flat.region a w).toFinset.filter (fun x => x 3 ≤ l)

theorem entry : x ∈ entries a w l ↔ x.degree ≤ a ∧ ord x ≤ w ∧ x 3 ≤ l := by
  rw [entries,mem_filter,Set.mem_toFinset]
  unfold Box.region
  rw [Set.mem_ofPred_eq,flat_standard.first,flat_standard.second,←Finsupp.degree_eq_weight_one]
  unfold ord
  tauto

def box (k : Type) [Field k] (a w l : ℕ) : Submodule k (Form k) :=
  (restrictSupport (Polynomial k) (↑(entries a w l) : Set Shape)).restrictScalars k

theorem mem_box : F ∈ box k a w l ↔ ∀ x ∈ F.support,x ∈ entries a w l :=
  mem_restrictSupport_iff (Polynomial k)

theorem box_mono {a' w' l' : ℕ} (ha : a ≤ a') (hw : w ≤ w') (hl : l ≤ l') :
    box k a w l ≤ box k a' w' l' := by
  intro F hF
  refine mem_box.mpr fun x hx => ?_
  obtain ⟨hb,hi,hj⟩ := entry.mp (mem_box.mp hF x hx)
  exact entry.mpr ⟨hb.trans ha,hi.trans hw,hj.trans hl⟩

theorem full_box : F ∈ box k a w w ↔ F.totalDegree ≤ a ∧ Raw.index F ≤ w := by
  rw [mem_box,totalDegree,Raw.index,weightedTotalDegree,Finset.sup_le_iff,Finset.sup_le_iff]
  constructor
  · intro h
    exact ⟨fun x hx => (entry.mp (h x hx)).1,fun x hx => (entry.mp (h x hx)).2.1⟩
  rintro ⟨ha,hw⟩ x hx
  have hi : ord x ≤ w := hw _ hx
  exact entry.mpr ⟨ha _ hx,hi,by rw [ord_eq] at hi;omega⟩

end Aster71.Contact
end
end

/- AsterContactTube71 -/
section
/-! Local contact in ordinary derivative coordinates. The four output variables encode V, −W/2, R/6 and the remainder. -/
set_option maxHeartbeats 1000000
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

def localX (α : k) := Polynomial.X - Polynomial.C α
def lineX (α : k) : Form k := cc (localX α)

theorem lineX_ne (α : k) : lineX α ≠ 0 :=
  (map_ne_zero_iff _ (C_injective _ _)).mpr (Polynomial.X_sub_C_ne_zero α)

def lead (α : k) : Form k :=
  lineX α*xx 0 + lineX α^2*xx 1 + lineX α^3*xx 2 + lineX α^4*xx 3

def unitJet (α : k) : Jet (Form k) :=
  ⟨lineX α,lead α,xx 0,-xx 1,xx 2⟩

theorem contact (α : k) : (unitJet α).Hit := by
  constructor
  · refine ⟨xx 0 + lineX α*xx 1 + lineX α^2*xx 2 + lineX α^3*xx 3,?_⟩
    simp only [unitJet,lead]
    ring
  · refine ⟨xx 1 + lineX α*xx 2 + lineX α^2*xx 3,?_⟩
    simp only [Jet.L,unitJet,lead]
    ring
  · refine ⟨xx 2 + lineX α*xx 3,?_⟩
    simp only [Jet.M,Jet.L,unitJet,lead]
    ring
  · refine ⟨xx 3,?_⟩
    simp only [Jet.N,Jet.M,Jet.L,unitJet,lead]
    ring

def tube (α β : k) : Form k →ₐ[Polynomial k] Form k :=
  aeval ![cc (Polynomial.C β)+lead α,xx 0,-2*xx 1,6*xx 2]

theorem tube_C (α β : k) (P : Polynomial k) : tube α β (cc P) = cc P :=
  algHom_C _ _

theorem tube_X (α β : k) (i : Coord) : tube α β (xx i) =
    ![cc (Polynomial.C β)+lead α,xx 0,-2*xx 1,6*xx 2] i :=
  aeval_X _ _

def transfer (α β : k) : Form k →ₗ[k] Form k :=
  (tube α β).toLinearMap.restrictScalars k

theorem transfer_eq (α β : k) (F : Form k) : transfer α β F = tube α β F := rfl

def closed (α : k) (m : ℕ) : Ideal (Form k) :=
  Ideal.span {lineX α^m}

def channel (α β : k) (m : ℕ) : Form k →ₗ[k] (Form k ⧸ closed α m) :=
  (Ideal.Quotient.mkₐ k (closed α m)).toLinearMap.comp (transfer α β)

theorem channel_ker :
    F ∈ LinearMap.ker (channel α β m) ↔ lineX α^m ∣ tube α β F := by
  rw [LinearMap.mem_ker]
  change Ideal.Quotient.mk (closed α m) (tube α β F) = 0 ↔ _
  rw [Ideal.Quotient.eq_zero_iff_mem,closed,Ideal.mem_span_singleton]

end Aster71.Contact
end
end

/- AsterColumns71 -/
section
/-! Count the selected low contact columns; the later-column elimination will show they span. -/
set_option maxHeartbeats 1000000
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

def loss (w l m : ℕ) (x : Shape) :=
  Tickets.fee w l m (x 0) (x 1) (x 2) (x 3)

def shifted (a w l m : ℕ) :=
  (entries a w l).sigma (fun x => range (loss w l m x))

def cost (a w l m : ℕ) :=
  ∑ x ∈ entries a w l,loss w l m x

theorem card_shifted (a w l m : ℕ) : (shifted a w l m).card = cost a w l m := by
  simp [shifted,card_sigma,cost]

abbrev Image (α : k) (m : ℕ) := Form k ⧸ closed α m

def project (α : k) (m : ℕ) : Form k →ₗ[k] Image α m :=
  (Ideal.Quotient.mkₐ k (closed α m)).toLinearMap

theorem project_zero : project α m F = 0 ↔ lineX α^m ∣ F := by
  change Ideal.Quotient.mk (closed α m) F = 0 ↔ _
  rw [Ideal.Quotient.eq_zero_iff_mem,closed,Ideal.mem_span_singleton]

def col (α : k) (m : ℕ) (x : Shape) (i : ℕ) : Image α m :=
  project α m ((unitJet α).raw i (x 0) (x 1) (x 2) (x 3))

def selected (α : k) (a w l m : ℕ) : Submodule k (Image α m) :=
  Submodule.span k (Set.range fun j : ↥(shifted a w l m) => col α m j.val.1 j.val.2)

instance finite_selected : Module.Finite k (selected α a w l m) :=
  Module.Finite.span_of_finite _ (Set.finite_range _)

theorem selected_bound (α : k) (a w l m : ℕ) :
    finrank k (selected α a w l m) ≤ cost a w l m := by
  rw [selected,←card_shifted,←Fintype.card_coe]
  refine (finrank_span_le_card _).trans ?_
  rw [Set.toFinset_card]
  exact Fintype.card_range_le _

theorem col_mem (hx : x ∈ entries a w l) (hi : i < loss w l m x) (α : k) :
    col α m x i ∈ selected α a w l m :=
  Submodule.subset_span (Set.mem_range.mpr
    ⟨⟨⟨x,i⟩,mem_sigma.mpr ⟨hx,mem_range.mpr hi⟩⟩,rfl⟩)

end Aster71.Contact
end
end

/- AsterColumnSpan71 -/
section
/-! Projection onto the required homogeneous part enforces the first cap throughout ticket elimination. -/
set_option maxHeartbeats 1000000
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

open Koala73.Geometry.Halyard71

theorem line_hom (α : k) (n : ℕ) : IsHomogeneous (lineX α^n) 0 := by
  simpa only [zero_mul,lineX] using (isHomogeneous_C (σ:=Coord) (localX α)).pow n

theorem lead_hom (α : k) : IsHomogeneous (lead α) 1 := by
  have h₀ : IsHomogeneous (lineX α) 0 := isHomogeneous_C Coord _
  unfold lead
  exact (((h₀.mul (isHomogeneous_X (Polynomial k) _)).add
    ((line_hom α 2).mul (isHomogeneous_X (Polynomial k) _))).add
      ((line_hom α 3).mul (isHomogeneous_X (Polynomial k) _))).add ((line_hom α 4).mul (isHomogeneous_X (Polynomial k) _))

theorem raw_hom (α : k) (h a b c d : ℕ) :
    IsHomogeneous ((unitJet α).raw h a b c d) (a+b+c+d) := by
  have hv : IsHomogeneous ((unitJet α).v) 1 := isHomogeneous_X (Polynomial k) _
  have hw : IsHomogeneous ((unitJet α).w) 1 := (isHomogeneous_X (Polynomial k) _).neg
  have hz : IsHomogeneous ((unitJet α).z) 1 := isHomogeneous_X (Polynomial k) _
  simpa only [Jet.raw,unitJet,one_mul,zero_add] using
    ((((line_hom α h).mul ((lead_hom α).pow a)).mul (hv.pow b)).mul (hw.pow c)).mul (hz.pow d)

theorem raw_mem (α : k) (h m : ℕ) (ha : a+b+c+d ≤ n) (hw : b+2*c+3*d ≤ w)
    (hd : d ≤ l) : project α m ((unitJet α).raw h a b c d) ∈ selected α n w l m := by
  let q := a+b+c+d
  let U := (selected α n w l m).comap (project α m)
  let V := U.comap ((homogeneousComponent q).restrictScalars k)
  have hz : ∀ v, (unitJet α).t^m ∣ v → v ∈ V := by
    intro v hv
    change project α m (homogeneousComponent q v) ∈ selected α n w l m
    have hh : project α m (homogeneousComponent q v) = 0 := by
      rw [project_zero]
      change lineX α^m ∣ v at hv
      rw [lineX,←map_pow,C_dvd_iff_dvd_coeff] at hv ⊢
      intro i
      rw [coeff_homogeneousComponent]
      split
      · exact hv i
      exact dvd_zero _
    rw [hh]
    exact Submodule.zero_mem _
  have hs : ∀ h a b c d,b+2*c+3*d ≤ w → d ≤ l → h < Tickets.fee w l m a b c d →
      (unitJet α).raw h a b c d ∈ V := by
    intro h a b c d hw hd hh
    change project α m (homogeneousComponent q ((unitJet α).raw h a b c d)) ∈ selected α n w l m
    rw [homogeneousComponent_of_mem (raw_hom ..)]
    split
    · rename_i he
      exact col_mem (x:=vec a b c d) (entry.mpr
        ⟨by rw [deg_eq];exact he ▸ ha,by rw [ord_eq];exact hw,hd⟩) hh α
    rw [map_zero]
    exact Submodule.zero_mem _
  have hh := Tickets.reduce (h:=h) (a:=a) (contact α) hz hs hw hd
  change project α m (homogeneousComponent q ((unitJet α).raw h a b c d)) ∈ selected α n w l m at hh
  rwa [homogeneousComponent_eq_self (raw_hom ..)] at hh

end Aster71.Contact
end
end

/- AsterColumnLift71 -/
section
/-! Scalar multiples, translation in the zeroth jet, and arbitrary physical polynomial coefficients. -/
set_option maxHeartbeats 1000000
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

theorem inner_smul (β : k) (F : Form k) :
    β • F = cc (Polynomial.C β)*F := by
  rw [Algebra.smul_def]
  rfl

theorem raw_succ (α : k) (h a b c d : ℕ) :
    (unitJet α).raw (h+1) a b c d = lineX α*(unitJet α).raw h a b c d := by
  simp only [unitJet,Jet.raw,pow_succ]
  ring

theorem raw_multiple (α : k) (h m : ℕ) (ha : a+b+c+d ≤ n) (hw : b+2*c+3*d ≤ w)
    (hd : d ≤ l) (P : Polynomial k) :
    project α m (cc P*(unitJet α).raw h a b c d) ∈ selected α n w l m := by
  induction P using Polynomial.induction_on generalizing h with
  | C x =>
    rw [←inner_smul,map_smul]
    exact Submodule.smul_mem _ _ (raw_mem α h m ha hw hd)
  | add P Q ih ih' =>
    rw [map_add,add_mul,map_add]
    exact Submodule.add_mem _ (ih h) (ih' h)
  | monomial i x ih =>
    rw [pow_succ,←mul_assoc,map_mul cc]
    have he (Q : Form k) : Q*cc Polynomial.X*(unitJet α).raw h a b c d =
        Q*(unitJet α).raw (h+1) a b c d + α • (Q*(unitJet α).raw h a b c d) := by
      rw [raw_succ,inner_smul,lineX,localX,map_sub]
      ring
    rw [he,map_add,map_smul]
    exact Submodule.add_mem _ (ih _) (Submodule.smul_mem _ _ (ih _))

theorem shifted_multiple (α β : k) (m : ℕ) (ha : a+b+c+d ≤ n) (hw : b+2*c+3*d ≤ w)
    (hd : d ≤ l) (P : Polynomial k) :
    project α m (cc P*(cc (Polynomial.C β)+lead α)^a*(xx 0)^b*(-xx 1)^c*(xx 2)^d) ∈
      selected α n w l m := by
  rw [add_comm _ (lead α),add_pow,mul_sum,sum_mul,sum_mul,sum_mul,map_sum]
  refine Submodule.sum_mem _ fun i hi => ?_
  have hi' : i ≤ a := Nat.le_of_lt_succ (mem_range.mp hi)
  have ht := raw_multiple α 0 m (a:=i) (by omega : i+b+c+d ≤ n) hw hd
    (P*Polynomial.C β^(a-i)*(a.choose i:Polynomial k))
  rw [map_mul cc,map_mul cc,map_pow cc,map_natCast cc] at ht
  simp only [unitJet,Jet.raw,pow_zero,one_mul] at ht
  convert ht using 2
  ring

end Aster71.Contact
end
end

/- AsterLocalUpper71 -/
section
/-! The local map on the full polynomial box has rank at most the ticket fee. -/
set_option maxHeartbeats 1000000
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

theorem mono_eq (x : Shape) (P : Polynomial k) : monomial x P =
    cc P * xx 0^(x 0) * xx 1^(x 1) * xx 2^(x 2) * xx 3^(x 3) := by
  rw [monomial_eq,x.prod_fintype _ (fun _ => pow_zero _)]
  simp [Fin.prod_univ_succ,mul_assoc]

theorem mono_mem (α β : k) (m : ℕ) (hx : x ∈ entries a w l) (P : Polynomial k) :
    channel α β m (monomial x P) ∈ selected α a w l m := by
  obtain ⟨ha,hw,hl⟩ := entry.mp hx
  rw [deg_eq] at ha
  rw [ord_eq] at hw
  change project α m (tube α β (monomial x P)) ∈ _
  rw [mono_eq]
  simp only [map_mul (tube α β),map_pow (tube α β),tube_C,tube_X,Matrix.cons_val,
    Matrix.head_cons,Matrix.tail_cons]
  have ht := shifted_multiple α β m ha hw hl (P*2^(x 2)*6^(x 3))
  rw [map_mul cc,map_mul cc,map_pow cc,map_pow cc,map_ofNat cc,map_ofNat cc] at ht
  change project α m (cc P * (cc (Polynomial.C β)+lead α)^(x 0) * xx 0^(x 1) *
    (-2*xx 1)^(x 2)*(6*xx 2)^(x 3)) ∈ _
  rw [show -2*xx 1=2*(-xx 1) by ring,mul_pow,mul_pow]
  convert ht using 2
  ring

def rangeAt (α β : k) (a w l m : ℕ) : Submodule k (Image α m) :=
  (box k a w l).map (channel α β m)

theorem upper (α β : k) (a w l m : ℕ) :
    rangeAt α β a w l m ≤ selected α a w l m := by
  rintro _ ⟨F,hF,rfl⟩
  rw [F.as_sum,map_sum]
  exact Submodule.sum_mem _ fun x hx => mono_mem α β m (mem_box.mp hF x hx) _

instance finite_rangeAt : Module.Finite k (rangeAt α β a w l m) :=
  Module.Finite.of_injective (Submodule.inclusion (upper ..))
    (Submodule.inclusion_injective _)

theorem upper_dim (α β : k) (a w l m : ℕ) :
    finrank k (rangeAt α β a w l m) ≤ cost a w l m :=
  (Submodule.finrank_mono (upper ..)).trans (selected_bound ..)

end Aster71.Contact
end
end

/- AsterTape71 -/
section
/-! A polynomial coefficient space with independent finite lengths in the physical variable. -/
set_option maxHeartbeats 1000000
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

variable {S : Finset Shape} {g : Shape → ℕ}

abbrev Tape (k : Type) [Field k] (S : Finset Shape) (g : Shape → ℕ) :=
  (x : S) → Polynomial.degreeLT k (g x.val)

def pack (k : Type) [Field k] (S : Finset Shape) (g : Shape → ℕ) :
    Tape k S g →ₗ[k] Form k where
  toFun v := ∑ x : S,monomial x.val (v x).val
  map_add' v w := by
    simp only [Pi.add_apply,Submodule.coe_add,map_add,sum_add_distrib]
  map_smul' c v := by
    simp only [Pi.smul_apply,SetLike.mk_smul_mk,Submodule.coe_smul_of_tower,
      RingHom.id_apply,Finset.smul_sum,smul_monomial]

theorem pack_coeff (v : Tape k S g) (x : S) :
    (pack k S g v).coeff x.val = (v x).val := by
  simp only [pack,LinearMap.coe_mk,AddHom.coe_mk,coeff_sum,coeff_monomial,Subtype.val_inj]
  simp

theorem pack_out (v : Tape k S g) (hx : x ∉ S) :
    (pack k S g v).coeff x = 0 := by
  simp only [pack,LinearMap.coe_mk,AddHom.coe_mk,coeff_sum,coeff_monomial]
  refine sum_eq_zero fun y _ => ?_
  split
  · next he => exact False.elim (hx (he ▸ y.property))
  rfl

theorem pack_inj (k : Type) [Field k] (S : Finset Shape) (g : Shape → ℕ) :
    Function.Injective (pack k S g) := by
  intro x y he
  ext i : 1
  exact Subtype.ext (by rw [←pack_coeff,he,pack_coeff])

def seriesSpace (k : Type) [Field k] (S : Finset Shape) (g : Shape → ℕ) :=
  LinearMap.range (pack k S g)

instance tape_finite : Module.Finite k (Tape k S g) := by
  have (x : S) : Module.Finite k (Polynomial.degreeLT k (g x.val)) :=
    Module.Finite.of_injective (Polynomial.degreeLTEquiv k (g x.val)).toLinearMap
      (Polynomial.degreeLTEquiv k (g x.val)).injective
  unfold Tape
  infer_instance

instance space_finite : Module.Finite k (seriesSpace k S g) := by
  unfold seriesSpace
  infer_instance

theorem tape_dim (k : Type) [Field k] (S : Finset Shape) (g : Shape → ℕ) :
    finrank k (Tape k S g) = ∑ x ∈ S,g x := by
  unfold Tape
  rw [Module.finrank_pi_fintype]
  simp only [(Polynomial.degreeLTEquiv k _).finrank_eq,Module.finrank_pi,Fintype.card_fin]
  exact Finset.sum_attach _ _

theorem series_dim (k : Type) [Field k] (S : Finset Shape) (g : Shape → ℕ) :
    finrank k (seriesSpace k S g) = ∑ x ∈ S,g x := by
  rw [seriesSpace,LinearMap.finrank_range_of_inj (pack_inj ..),tape_dim]

end Aster71.Contact
end
end

/- AsterPhysicalSpace71 -/
section
/-! An exact support description and dimension formula for a physical height cutoff. -/
set_option maxHeartbeats 1000000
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

variable {S : Finset Shape} {g : Shape → ℕ}

theorem series_mem : F ∈ seriesSpace k S g ↔
    ∀ x ∈ F.support,x ∈ S ∧ (F.coeff x).natDegree < g x := by
  constructor
  · rintro ⟨v,rfl⟩ x hx
    have he := mem_support_iff.mp hx
    have hs : x ∈ S := by
      by_contra hh
      exact he (pack_out v hh)
    refine ⟨hs,?_⟩
    rw [Polynomial.natDegree_lt_iff_degree_lt he,←Polynomial.mem_degreeLT]
    have ht := pack_coeff v ⟨x,hs⟩
    exact ht.symm ▸ (v ⟨x,hs⟩).property
  intro h
  have hc (x : S) : F.coeff x ∈ Polynomial.degreeLT k (g x) := by
    by_cases hx : x.val ∈ F.support
    · rw [Polynomial.mem_degreeLT,←Polynomial.natDegree_lt_iff_degree_lt (mem_support_iff.mp hx)]
      exact (h _ hx).2
    rw [notMem_support_iff.mp hx]
    exact Submodule.zero_mem _
  let v : Tape k S g := fun x => ⟨_,hc x⟩
  refine ⟨v,?_⟩
  ext x : 1
  by_cases hx : x ∈ S
  · exact pack_coeff v ⟨x,hx⟩
  rw [pack_out v hx]
  exact (notMem_support_iff.mp (fun he => hx (h _ he).1)).symm

def physical (k : Type) [Field k] (a w l d n : ℕ) :=
  seriesSpace k (entries a w l) (fun x => n-d*x.degree)

def columns (a w l d n : ℕ) :=
  ∑ x ∈ entries a w l,(n-d*x.degree)

instance physical_finite : Module.Finite k (physical k a w l d n) := space_finite

theorem physical_dim (k : Type) [Field k] (a w l d n : ℕ) :
    finrank k (physical k a w l d n) = columns a w l d n := series_dim ..

theorem phys_mem : F ∈ physical k a w l d n ↔
    ∀ x ∈ F.support,x ∈ entries a w l ∧ (F.coeff x).natDegree + d*x.degree < n := by
  rw [physical,series_mem]
  exact forall_congr' fun x => forall_congr' fun _ => and_congr_right' (by omega)

theorem phys_le : physical k a w l d n ≤ box k a w l :=
  fun _ hF => mem_box.mpr fun x hx => (phys_mem.mp hF x hx).1

theorem physical_iff (hn : 0 < n) :
    F ∈ physical k a w l d n ↔ F ∈ box k a w l ∧ altitude d F < n := by
  constructor
  · intro h
    refine ⟨phys_le h,?_⟩
    have he : altitude d F ≤ n-1 := by
      refine altitude_iff.mpr fun x hx => ?_
      have := (phys_mem.mp h _ hx).2
      omega
    omega
  rintro ⟨h₁,h₂⟩
  exact phys_mem.mpr fun x hx => ⟨mem_box.mp h₁ x hx,(ceiling d F x hx).trans_lt h₂⟩

end Aster71.Contact
end
end

/- AsterConstraint71 -/
section
/-! Rank inequalities for a simultaneous collection of constraints with varying codomains. -/
set_option maxHeartbeats 1000000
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

variable {M N I : Type} [AddCommGroup M] [Module k M] [AddCommGroup N] [Module k N]
  {V W : Submodule k M} [Module.Finite k V] [Module.Finite k W]
  {P : I → Type} [∀ i,AddCommGroup (P i)] [∀ i,Module k (P i)] [Fintype I]

theorem cut_dim (g : M →ₗ[k] N) (h : ∀ x ∈ V,g x=0 → x ∈ W) :
    finrank k V ≤ finrank k (V.map g) + finrank k W := by
  let f := g.domRestrict V
  let b := V.subtype.comp (LinearMap.ker f).subtype
  have hb : Function.Injective b :=
    (Submodule.injective_subtype _).comp (Submodule.injective_subtype _)
  have hf : LinearMap.range b ≤ W := by
    rintro _ ⟨x,rfl⟩
    exact h x.val x.val.property (LinearMap.mem_ker.mp x.property)
  have hr := Submodule.finrank_mono hf
  rw [LinearMap.finrank_range_of_inj hb] at hr
  rw [←LinearMap.range_domRestrict,←f.finrank_range_add_finrank_ker]
  exact Nat.add_le_add_left hr _

theorem pi_dim (g : ∀ i,M →ₗ[k] P i) (V : Submodule k M) [Module.Finite k V] :
    finrank k (V.map (LinearMap.pi g)) ≤ ∑ i,finrank k (V.map (g i)) := by
  let f (i : I) := (g i).domRestrict V
  let F := LinearMap.pi fun i => (f i).rangeRestrict
  let G : (∀ i,LinearMap.range (f i)) →ₗ[k] (∀ i,P i) :=
    LinearMap.pi fun i => (LinearMap.range (f i)).subtype.comp (LinearMap.proj i)
  have hh : V.map (LinearMap.pi g) ≤ LinearMap.range G := by
    rintro _ ⟨x,hx,rfl⟩
    exact ⟨F ⟨x,hx⟩,rfl⟩
  have hr := (Submodule.finrank_mono hh).trans G.finrank_range_le
  rw [Module.finrank_pi_fintype] at hr
  refine hr.trans_eq (sum_congr rfl fun i _ => ?_)
  rw [←LinearMap.range_domRestrict]

theorem simultaneous (g : ∀ i,M →ₗ[k] P i) (h : ∀ x ∈ V,(∀ i,g i x=0) → x ∈ W) :
    finrank k V ≤ (∑ i,finrank k (V.map (g i))) + finrank k W :=
  (cut_dim (LinearMap.pi g) (fun x hx he => h x hx (fun i => congrFun he i))).trans
    (Nat.add_le_add_right (pi_dim g V) _)

end Aster71.Contact
end
end

/- AsterVault71 -/
section
/-! Filter the simultaneous physical kernel by height. -/
set_option maxHeartbeats 1000000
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

variable {ι : Type} {pin msg : ι → k}

def accepts (pin msg : ι → k) (m : ℕ) (F : Form k) :=
  ∀ i, lineX (pin i)^m ∣ tube (pin i) (msg i) F

def vault (pin msg : ι → k) (m a w l d n : ℕ) :=
  physical k a w l d n ⊓ LinearMap.ker (LinearMap.pi fun i => channel (pin i) (msg i) m)

theorem mem_vault :
    F ∈ vault pin msg m a w l d n ↔ F ∈ physical k a w l d n ∧ accepts pin msg m F := by
  rw [vault,Submodule.mem_inf,LinearMap.mem_ker]
  exact and_congr_right' (show _ ↔ _ from
    ⟨fun he i => channel_ker.mp (LinearMap.mem_ker.mpr (congrFun he i)),
      fun hx => funext fun i => LinearMap.mem_ker.mp (channel_ker.mpr (hx i))⟩)

instance vault_finite : Module.Finite k (vault pin msg m a w l d n) := by
  let h : IsNoetherian k (physical k a w l d n) := isNoetherian_of_isNoetherianRing_of_finite k (physical k a w l d n)
  exact Module.Finite.of_injective (Submodule.inclusion (inf_le_left :
    vault pin msg m a w l d n ≤ physical k a w l d n))
    (Submodule.inclusion_injective _)

theorem vault_zero (pin msg : ι → k) (m a w l d : ℕ) :
    vault pin msg m a w l d 0 = ⊥ := by
  apply eq_bot_iff.mpr
  intro F hF
  obtain ⟨hp,_⟩ := mem_vault.mp hF
  rw [Submodule.mem_bot]
  by_contra he
  obtain ⟨x,hx⟩ := support_nonempty.mpr he
  exact Nat.not_lt_zero _ (phys_mem.mp hp _ hx).2

theorem vault_bound [Fintype ι] (pin msg : ι → k) (m a w l d n : ℕ) :
    columns a w l d n ≤ Fintype.card ι * cost a w l m + finrank k (vault pin msg m a w l d n) := by
  rw [←physical_dim k]
  refine (simultaneous (P:=fun i => Image (pin i) m) (V:=physical k a w l d n)
    (W:=vault pin msg m a w l d n) (fun i => channel (pin i) (msg i) m)
    (fun G hG he => mem_vault.mpr
      ⟨hG,fun i => channel_ker.mp (LinearMap.mem_ker.mpr (he i))⟩)).trans ?_
  apply Nat.add_le_add_right
  rw [←card_univ,←smul_eq_mul,←sum_const]
  exact sum_le_sum fun i _ =>
    (Submodule.finrank_mono (show _ ≤ rangeAt (pin i) (msg i) a w l m from Submodule.map_mono phys_le)).trans (upper_dim ..)

theorem pick [Fintype ι] (pin msg : ι → k)
    (hh : Fintype.card ι * cost a w l m < columns a w l d n) :
    ∃ F ∈ vault pin msg m a w l d n,F ≠ 0 := by
  by_contra! he
  have hz : vault pin msg m a w l d n = ⊥ :=
    eq_bot_iff.mpr fun F hF => (Submodule.mem_bot _).mpr (he F hF)
  have ht := vault_bound pin msg m a w l d n
  rw [hz,finrank_bot,Nat.add_zero] at ht
  exact hh.not_ge ht

end Aster71.Contact
end
end

/- AsterRowLoop71 -/
section
/-! A common row order for the physical source, local fee and auxiliary moments. -/
set_option maxHeartbeats 1000000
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

open Koala73.Geometry.Halyard71

def loop (f : ℕ → ℕ) : ℕ → ℕ
  | 0 => 0
  | n+1 => loop f n + f n

theorem loop_eq (f : ℕ → ℕ) (n : ℕ) : loop f n = ∑ x ∈ range n, f x := by
  induction n with
  | zero => simp [loop]
  | succ n ih => rw [loop,ih,sum_range_succ]

def rows (w l : ℕ) (g : ℕ → ℕ → ℕ → ℕ) :=
  loop (fun d => if d ≤ l then
    loop (fun c => loop (fun b => g b c d) (w-3*d-2*c+1)) ((w-3*d)/2+1) else 0)
    (w/3+1)

theorem rows_eq {g : ℕ → ℕ → ℕ → ℕ} {f : Shape → ℕ}
    (he : ∀ b c d,b+2*c+3*d ≤ w → d ≤ l →
      g b c d = ∑ i ∈ range (a+1-(b+c+d)),f (vec i b c d)) :
    rows w l g = ∑ x ∈ entries a w l,f x := by
  rw [entries,sum_filter,sum_subtype _ (p:=fun x => x ∈ flat.region a w)
    (fun _ => Set.mem_toFinset)]
  rw [region_sum (standardS flat_standard) (standardT flat_standard) (by decide) a w (fun x => if x 3 ≤ l then f x else 0)]
  simp only [rows,loop_eq,weights,one_mul]
  refine sum_congr rfl fun d hd => ?_
  rw [mem_range] at hd
  split
  · rename_i hh
    refine sum_congr rfl fun c hc => sum_congr rfl fun b hb => ?_
    rw [mem_range] at hc hb
    rw [he _ _ _ (by omega) hh,show b+c+d=d+c+b by omega]
    refine sum_congr rfl fun i _ => ?_
    rw [ite_eq_left (show vec i b c d 3 ≤ l from hh)]
  rename_i hh
  symm
  refine sum_eq_zero fun c _ => sum_eq_zero fun b _ => sum_eq_zero fun i _ => ?_
  exact ite_eq_right (show ¬vec i b c d 3 ≤ l from hh)

end Aster71.Contact
end
end

/- AsterSheetRows71 -/
section
/-! Identify the generated width faces with the physical row loops. -/
set_option maxHeartbeats 1000000
set_option maxRecDepth 16000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Biv
open Finset
open scoped Classical
variable {a b c d e f g h i j l m n p q r s t u v w : ℕ}

open Contact Koala73.Pivot7101

def stack (w : ℕ) := (range (w/3+1)).sigma fun d =>
  (range ((w-3*d)/2+1)).sigma fun c => range (w-3*d-2*c+1)

theorem rows_eq_stack (w : ℕ) (f : ℕ → ℕ → ℕ → ℕ) :
    Contact.rows w w f =
      ∑ x ∈ stack w,f x.2.2 x.2.1 x.1 := by
  simp only [stack,sum_sigma,Contact.rows,loop_eq]
  refine sum_congr rfl fun d hd => ?_
  rw [mem_range] at hd
  rw [ite_eq_left (by omega)]

theorem to_sheet (w : ℕ) (f : ℕ → ℕ → ℕ → ℕ) (F : Cell → ℤ)
    (h : ∀ b c d s,b+2*c+3*d+s=w → (f b c d:ℤ)=F (b,c,d,s)) :
    (Contact.rows w w f:ℤ) = ∑ x ∈ sheets w,F x := by
  rw [rows_eq_stack,Nat.cast_sum]
  symm
  refine sum_nbij' (fun x => ⟨x.2.2.1,x.2.1,x.1⟩)
    (fun x => (x.2.2,x.2.1,x.1,w-(x.2.2+2*x.2.1+3*x.1))) ?_ ?_ ?_ ?_ ?_
  · rintro ⟨b,c,d,s⟩ hx
    rw [sheet_mem] at hx
    simp only [stack,mem_sigma,mem_range]
    omega
  · rintro ⟨d,c,b⟩ hx
    simp only [stack,mem_sigma,mem_range] at hx
    rw [sheet_mem]
    change b+2*c+3*d+(w-(b+2*c+3*d))=w
    omega
  · rintro ⟨b,c,d,s⟩ hx
    rw [sheet_mem] at hx
    simp only [Prod.mk.injEq,true_and]
    omega
  · rintro ⟨d,c,b⟩ _
    rfl
  rintro ⟨b,c,d,s⟩ hx
  exact (h b c d s (sheet_mem.mp hx)).symm

theorem cost_series (ha : w ≤ a) (m : ℕ) :
    (cost a w w m:ℤ) = pick w m mainCap - pick w (w+m-a) tailCap := by
  rw [←fee_eq ha]
  let f b c d := ∑ i ∈ range (a+1-(b+c+d)),Tickets.fee w w m i b c d
  have he : Contact.rows w w f = cost a w w m := by
    refine rows_eq fun _ _ _ _ _ => rfl
  rw [←he]
  refine to_sheet _ _ _ fun b c d s hx => ?_
  simp only [f,charge,Nat.cast_sum,Tickets.fee,Tickets.unbounded (by omega : b+2*c+3*d≤w),
    discount,gap,show w-(b+2*c+3*d)=s by omega]

end Aster71.Biv
end
end

/- AsterCostFast71 -/
section
/-! Closed constant-size rank formula for every box with total degree at least its width. -/
set_option maxHeartbeats 1000000
set_option maxRecDepth 16000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Biv
open Finset
open scoped Classical
variable {a b c d e f g h i j l m n p q r s t u v w : ℕ}

def asNat (x : Note) := x.1-x.2

theorem asNat_eq {x : Note} (h : tone x=(n:ℤ)) : asNat x=n := by
  unfold asNat
  unfold tone at h
  omega

def costFast (a w m : ℕ) :=
  let m1 := evalMain m w
  let t1 := evalTail w (Nat.sub (Nat.add w m) a)
  Nat.sub (Nat.add m1.1 t1.2) (Nat.add m1.2 t1.1)

theorem cost_fast (ha : w ≤ a) (m : ℕ) :
    Contact.cost a w w m = costFast a w m := by
  have hg : pick w m mainCap = tone (report 4 mainNet m w) :=
    Frame.read main_valid main_passed m w
  have hy : pick w (w+m-a) tailCap = tone (report 6 tailNet w (w+m-a)) :=
    Frame.read tail_valid tail_passed w (w+m-a)
  have hdef : costFast a w m = asNat (blend (evalMain m w) (invert (evalTail w (w+m-a)))) := rfl
  rw [hdef]
  symm
  apply asNat_eq
  rw [tone_blend,tone_invert,evalMain_eq,evalTail_eq,cost_series ha,hg,hy,sub_eq_add_neg]

theorem primary_cost : Contact.cost 7619 3284 3284 5684 = 9479105921458166 := by
  rewrite [cost_fast (by decide)]
  decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 30000 in
theorem reserve_cost : Contact.cost 144500 63000 63000 107530 = 23712371000258606425945 := by
  rewrite [cost_fast (by decide)]
  decide +kernel

end Aster71.Biv
end
end

/- AsterTotals71 -/
section
/-! Transfer physical box counts and degree weights to the width sheets. -/
set_option maxHeartbeats 1000000
set_option maxRecDepth 16000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Biv
open Finset
open scoped Classical
variable {a b c d e f g h i j l m n p q r s t u v w : ℕ}

open Contact Koala73.Geometry.Halyard71

theorem prefix_le {x : Cell} (hx : x ∈ sheets w) : prefixDegree x≤w := by
  rcases x with ⟨b,c,d,s⟩
  rw [sheet_mem] at hx
  change b+c+d≤w
  omega

theorem sheet_transfer (a w : ℕ) (f : Shape → ℕ) (F : Cell → ℕ)
    (h : ∀ b c d s,b+2*c+3*d+s=w →
      ∑ i ∈ range (a+1-(b+c+d)),f (vec i b c d)=F (b,c,d,s)) :
    ∑ x ∈ Contact.entries a w w,f x = ∑ x ∈ sheets w,F x := by
  let g b c d := ∑ i ∈ range (a+1-(b+c+d)),f (vec i b c d)
  have he : Contact.rows w w g = ∑ x ∈ Contact.entries a w w,f x := rows_eq fun _ _ _ _ _ => rfl
  rw [←he]
  apply Nat.cast_injective (R:=ℤ)
  rw [Nat.cast_sum]
  exact to_sheet _ _ (fun x => (F x:ℤ)) fun b c d s hx => congrArg Nat.cast (h b c d s hx)

def sizeBox (a w : ℕ) := (Contact.entries a w w).card
def degBox (a w : ℕ) := ∑ x ∈ Contact.entries a w w,x.degree
def derBox (a w : ℕ) := ∑ x ∈ Contact.entries a w w,(x 1+x 2+x 3)
def poleBox (a w : ℕ) := ∑ x ∈ sheets w,(a-prefixDegree x+2).choose 3

theorem size_sheet (a w : ℕ) :
    sizeBox a w = ∑ x ∈ sheets w,(a+1-prefixDegree x) := by
  have hh : sizeBox a w=∑ _ ∈ Contact.entries a w w,(1:ℕ) := by simp [sizeBox]
  rw [hh]
  refine sheet_transfer _ _ _ _ fun b c d s _ => ?_
  rw [sum_const,card_range,smul_eq_mul,mul_one]
  rfl

theorem deg_sheet (a w : ℕ) :
    degBox a w = ∑ x ∈ sheets w,∑ i ∈ range (a+1-prefixDegree x),(i+prefixDegree x) := by
  refine sheet_transfer _ _ _ _ fun b c d s _ => ?_
  refine sum_congr rfl fun i _ => ?_
  rw [deg_eq]
  change i+b+c+d=i+(b+c+d)
  omega

theorem der_sheet (a w : ℕ) :
    derBox a w = ∑ x ∈ sheets w,(a+1-prefixDegree x)*prefixDegree x := by
  refine sheet_transfer _ _ _ _ fun b c d s _ => ?_
  change ∑ _ ∈ range (a+1-(b+c+d)),(b+c+d)=(a+1-(b+c+d))*(b+c+d)
  rw [sum_const,card_range,smul_eq_mul]

end Aster71.Biv
end
end

/- AsterRowTotals71 -/
section
/-! Telescoping first and cubic sums on the pure-variable fiber. -/
set_option maxHeartbeats 1000000
set_option maxRecDepth 16000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Biv
open Finset
open scoped Classical
variable {a b c d e f g h i j l m n p q r s t u v w : ℕ}

theorem deg_tally (hp : p≤a) :
    2*(∑ i ∈ range (a+1-p),(i+p))+p^2=a*(a+1)+p := by
  obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le hp
  rw [show p+k+1-p=k+1 by omega,sum_add_distrib,sum_const,card_range,smul_eq_mul,
    Nat.mul_add 2,mul_comm 2 (∑ i ∈ range (k+1),i),sum_range_id_mul_two,Nat.add_sub_cancel]
  ring

theorem choose_tally (k : ℕ) : 6*(k+2).choose 3=k*(k+1)*(k+2) := by
  have hh := Nat.descFactorial_eq_factorial_mul_choose (k+2) 3
  rw [show Nat.factorial 3=6 from rfl] at hh
  rw [←hh,Nat.descFactorial_succ,Nat.descFactorial_succ,Nat.descFactorial_succ,
    Nat.descFactorial_zero,show k+2-2=k by omega,show k+2-1=k+1 by omega,Nat.sub_zero]
  ring

theorem pole_tally (hp : p≤a) :
    6*(a-p+2).choose 3+(3*a^2+6*a+2)*p+p^3=a*(a+1)*(a+2)+(3*a+3)*p^2 := by
  obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le hp
  rw [Nat.add_sub_cancel_left,choose_tally]
  ring

def massFast (a w : ℕ) := (a+1)*momentN 0 w-momentN 1 w
def degFast (a w : ℕ) := (a*(a+1)*momentN 0 w+momentN 1 w-momentN 2 w)/2
def derFast (a w : ℕ) := (a+1)*momentN 1 w-momentN 2 w
def poleFast (a w : ℕ) :=
  (a*(a+1)*(a+2)*momentN 0 w + (3*a+3)*momentN 2 w -
    ((3*a^2+6*a+2)*momentN 1 w+momentN 3 w))/6

theorem mass_fast (ha : w≤a) : sizeBox a w=massFast a w := by
  have he : sizeBox a w+momentN 1 w=(a+1)*momentN 0 w := by
    rw [size_sheet,←moment_eq (by decide),←moment_eq (by decide),mul_sum,←sum_add_distrib]
    refine sum_congr rfl fun x hx => ?_
    have := (prefix_le hx).trans ha
    rw [pow_one,pow_zero,mul_one]
    omega
  rw [massFast,←he,Nat.add_sub_cancel]

theorem deg_fast (ha : w≤a) : degBox a w=degFast a w := by
  have he : 2*degBox a w+momentN 2 w=a*(a+1)*momentN 0 w+momentN 1 w := by
    rw [deg_sheet,←moment_eq (by decide),←moment_eq (by decide),←moment_eq (by decide),
      mul_sum,mul_sum,←sum_add_distrib,←sum_add_distrib]
    refine sum_congr rfl fun x hx => ?_
    rw [pow_zero,mul_one,pow_one]
    exact deg_tally ((prefix_le hx).trans ha)
  rw [degFast,←he,Nat.add_sub_cancel,Nat.mul_div_cancel_left _ (by decide)]

end Aster71.Biv
end
end

/- AsterGeneralTotals71 -/
section
/-! Physical source costs, pole weights and the linear bound for positive-part columns. -/
set_option maxHeartbeats 1000000
set_option maxRecDepth 16000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Biv
open Finset
open scoped Classical
variable {a b c d e f g h i j l m n p q r s t u v w : ℕ}

theorem der_fast (ha : w≤a) : derBox a w=derFast a w := by
  have he : derBox a w+momentN 2 w=(a+1)*momentN 1 w := by
    rw [der_sheet,←moment_eq (by decide),←moment_eq (by decide),mul_sum,←sum_add_distrib]
    refine sum_congr rfl fun x hx => ?_
    have := (prefix_le hx).trans ha
    rw [pow_one,sq,←add_mul,Nat.sub_add_cancel (by omega)]
  rw [derFast,←he,Nat.add_sub_cancel]

theorem pole_fast (ha : w≤a) : poleBox a w=poleFast a w := by
  have he : 6*poleBox a w+((3*a^2+6*a+2)*momentN 1 w+momentN 3 w)=
      a*(a+1)*(a+2)*momentN 0 w+(3*a+3)*momentN 2 w := by
    simp only [poleBox,←moment_eq (by decide : 0≤3),←moment_eq (by decide : 1≤3),
      ←moment_eq (by decide : 2≤3),←moment_eq (by decide : 3≤3),mul_sum,←sum_add_distrib,
      pow_zero,mul_one,pow_one]
    refine sum_congr rfl fun x hx => ?_
    rw [←add_assoc,pole_tally ((prefix_le hx).trans ha)]
  rw [poleFast,←he,Nat.add_sub_cancel,Nat.mul_div_cancel_left _ (by decide)]

theorem linear_lower (a w d n : ℕ) :
    n*sizeBox a w ≤ Contact.columns a w w d n+d*degBox a w := by
  rw [sizeBox,mul_comm,←smul_eq_mul,←sum_const,Contact.columns,degBox,mul_sum,←sum_add_distrib]
  exact sum_le_sum fun x _ => by omega

theorem linear_exact (hn : d*a≤n) (w : ℕ) :
    n*sizeBox a w = Contact.columns a w w d n+d*degBox a w := by
  rw [sizeBox,mul_comm,←smul_eq_mul,←sum_const,Contact.columns,degBox,mul_sum,←sum_add_distrib]
  exact sum_congr rfl fun x hx =>
    (Nat.sub_add_cancel ((Nat.mul_le_mul_left d (Contact.entry.mp hx).1).trans hn)).symm

theorem linear_fast (ha : w≤a) (hn : d*a≤n) :
    Contact.columns a w w d n=n*massFast a w-d*degFast a w := by
  rw [←mass_fast ha,←deg_fast ha,linear_exact hn,Nat.add_sub_cancel]

end Aster71.Biv
end
end

/- AsterBannerBase71 -/
section
/-! Adjoin a label variable of prescribed degree to any linear coefficient space. -/
set_option maxHeartbeats 1000000
set_option maxRecDepth 16000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Banner
open Finset Module
open scoped Classical
variable {k : Type} [Field k] {a b c d e f g h i j l m n p q r s t u v w : ℕ}
variable {R : Type} [CommRing R] [Algebra k R] {V W : Submodule k R} {P Q : Polynomial R}

def collect (l : ℕ) (V : Submodule k R) : (Fin (l+1) → V) →ₗ[k] Polynomial R where
  toFun f := Polynomial.ofFn (l+1) fun i => (f i).val
  map_add' f g := by
    change Polynomial.ofFn (l+1) ((fun i => (f i).val)+(fun i => (g i).val))=_
    rw [map_add]
  map_smul' c f := by
    change Polynomial.ofFn (l+1) (c • (fun i => (f i).val))=_
    rw [LinearMap.map_smul_of_tower]
    rfl

theorem collect_inj (l : ℕ) (V : Submodule k R) : Function.Injective (collect l V) := by
  intro f g he
  have hh := Polynomial.injective_ofFn (R:=R) (l+1) he
  exact funext fun i => Subtype.ext (congrFun hh i)

def palette (l : ℕ) (V : Submodule k R) : Submodule k (Polynomial R) :=
  LinearMap.range (collect l V)

theorem mem_palette :
    P ∈ palette l V ↔ P.natDegree≤l ∧ ∀ i,P.coeff i ∈ V := by
  constructor
  · rintro ⟨x,rfl⟩
    change (Polynomial.ofFn (l+1) (fun i => (x i).val)).natDegree≤l ∧ _
    refine ⟨Nat.le_of_lt_succ (Polynomial.ofFn_natDegree_lt (by omega) _),fun i => ?_⟩
    change (Polynomial.ofFn (l+1) (fun i => (x i).val)).coeff i ∈ V
    rcases lt_or_ge i (l+1) with hi|hi
    · rw [Polynomial.ofFn_coeff_eq_val_of_lt _ hi]
      exact (x _).property
    rw [Polynomial.ofFn_coeff_eq_zero_of_ge _ hi]
    exact V.zero_mem
  rintro ⟨hd,h⟩
  refine ⟨fun i => ⟨P.coeff i.val,h _⟩,?_⟩
  exact Polynomial.ofFn_comp_toFn_eq_id_of_natDegree_lt (n:=l+1) (Nat.lt_succ_of_le hd)

theorem palette_mono (hl : l≤m) (hv : V≤W) : palette l V ≤ palette m W := by
  intro P hP
  obtain ⟨hd,h⟩ := mem_palette.mp hP
  exact mem_palette.mpr ⟨hd.trans hl,fun i => hv (h i)⟩

instance palette_finite [Module.Finite k V] : Module.Finite k (palette l V) := by
  unfold palette
  infer_instance

theorem palette_dim (l : ℕ) (V : Submodule k R) [Module.Finite k V] :
    finrank k (palette l V)=(l+1)*finrank k V := by
  rw [palette,LinearMap.finrank_range_of_inj (collect_inj ..),Module.finrank_pi_fintype]
  simp [smul_eq_mul]

end Aster71.Banner
end
end

/- AsterBannerSpace71 -/
section
/-! A finite physical slice and its unrestricted label box. -/
set_option maxHeartbeats 1000000
set_option maxRecDepth 16000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Banner
open Finset Module
open scoped Classical
variable {k : Type} [Field k] {a b c d e f g h i j l m n p q r s t u v w : ℕ}
open Contact Biv
local notation "Coord" => Fin 4
abbrev Labels (k : Type) [Field k] := Polynomial (Form k)
variable {F G H R : Form k} {P Q S : Labels k} {D : Polynomial k}
local notation "cc" => MvPolynomial.C (σ:=Coord) (R:=Polynomial k)
local notation "xx" => MvPolynomial.X (R:=Polynomial k) (σ:=Coord)
local notation "LC" => Polynomial.C (R:=Form k)
local notation "LV" => (Polynomial.X : Labels k)

def rack (k : Type) [Field k] (l a w : ℕ) :=
  palette l (box k a w w)

def slab (k : Type) [Field k] (l a w h : ℕ) :=
  palette l (physical k a w w 0 h)

def physically (k : Type) [Field k] (l a w d n : ℕ) :=
  palette l (physical k a w w d n)

theorem in_rack : P ∈ rack k l a w ↔ P.natDegree≤l ∧ ∀ i,P.coeff i ∈ box k a w w :=
  mem_palette

theorem in_slab :
    P ∈ slab k l a w h ↔ P.natDegree≤l ∧ ∀ i,P.coeff i ∈ physical k a w w 0 h :=
  mem_palette

theorem slab_le : slab k l a w h ≤ rack k l a w := palette_mono le_rfl phys_le
theorem physically_le : physically k l a w d n ≤ rack k l a w :=
  palette_mono le_rfl phys_le

instance finite_phys : Module.Finite k (physically k l a w d n) := by
  unfold physically
  infer_instance

instance finite_slab : Module.Finite k (slab k l a w h) := finite_phys

theorem physically_dim (k : Type) [Field k] (l a w d n : ℕ) :
    finrank k (physically k l a w d n)=(l+1)*columns a w w d n := by
  rw [physically,palette_dim,physical_dim]

theorem slab_dim (k : Type) [Field k] (l a w h : ℕ) :
    finrank k (slab k l a w h)=(l+1)*(h*sizeBox a w) := by
  rw [slab,palette_dim,physical_dim,columns]
  simp [sizeBox,smul_eq_mul,mul_comm]

theorem zero_slab (k : Type) [Field k] (l a w : ℕ) : slab k l a w 0=⊥ := by
  apply eq_bot_iff.mpr
  intro P h
  rw [Submodule.mem_bot]
  apply Polynomial.ext
  intro i
  rw [Polynomial.coeff_zero]
  by_contra hi
  obtain ⟨x,hx⟩ := MvPolynomial.support_nonempty.mpr hi
  exact Nat.not_lt_zero _ (phys_mem.mp ((in_slab.mp h).2 i) _ hx).2

theorem thin_column (hh : 0<h) :
    F ∈ physical k a w w 0 h ↔ F ∈ box k a w w ∧ ∀ x,(F.coeff x).natDegree<h := by
  constructor
  · intro hF
    refine ⟨phys_le hF,fun x => ?_⟩
    by_cases hx : x ∈ F.support
    · simpa only [zero_mul,add_zero] using (phys_mem.mp hF _ hx).2
    rw [MvPolynomial.notMem_support_iff.mp hx,Polynomial.natDegree_zero]
    exact hh
  rintro ⟨hF,hg⟩
  exact phys_mem.mpr fun x hx => ⟨mem_box.mp hF x hx,by simpa using hg x⟩

end Aster71.Banner
end
end

/- AsterBannerPolar71 -/
section
/-! Homogeneous substitution on one label variable without dividing at the pole. -/
set_option maxHeartbeats 1000000
set_option maxRecDepth 16000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Banner
open Finset Module
open scoped Classical
variable {k : Type} [Field k] {a b c d e f g h i j l m n p q r s t u v w : ℕ}

variable {R : Type} [CommRing R] {P Q x y u v : Polynomial R}
local notation "CV" => Polynomial.C (R:=R)
local notation "XV" => (Polynomial.X : Polynomial R)

def polar (l : ℕ) (x y : Polynomial R) : Polynomial R →ₗ[R] Polynomial R :=
  (MvPolynomial.aeval ![x,y]).toLinearMap.comp (Polynomial.homogenizeLM l)

theorem polar_eq (P : Polynomial R) (l : ℕ) (x y : Polynomial R) :
    polar l x y P = MvPolynomial.aeval ![x,y] (P.homogenize l) := rfl

theorem polar_C_mul (l : ℕ) (x y : Polynomial R) (a : R) (P : Polynomial R) :
    polar l x y (CV a*P)=CV a*polar l x y P := by
  rw [polar_eq,Polynomial.homogenize_C_mul,map_mul,MvPolynomial.aeval_C,polar_eq]
  rfl

theorem polar_C (l : ℕ) (x y : Polynomial R) (a : R) :
    polar l x y (CV a)=CV a*y^l := by
  rw [polar_eq,Polynomial.homogenize_C,map_mul,MvPolynomial.aeval_C,map_pow,MvPolynomial.aeval_X]
  rfl

theorem polar_Xpow (hi : i≤l) (x y : Polynomial R) :
    polar l x y (XV^i)=x^i*y^(l-i) := by
  rw [polar_eq,Polynomial.homogenize_X_pow hi,map_mul,map_pow,map_pow,
    MvPolynomial.aeval_X,MvPolynomial.aeval_X]
  rfl

theorem polar_X (x y : Polynomial R) : polar 1 x y XV=x := by
  simpa using polar_Xpow (le_rfl : 1≤1) x y

theorem polar_mul (hp : P.natDegree≤l) (hq : Q.natDegree≤m) (x y : Polynomial R) :
    polar (l+m) x y (P*Q)=polar l x y P * polar m x y Q := by
  rw [polar_eq,Polynomial.homogenize_mul P Q hp hq,map_mul]
  rfl

theorem polar_sum (hp : P.natDegree≤l) (x y : Polynomial R) :
    polar l x y P=∑ i ∈ range (l+1),CV (P.coeff i)*x^i*y^(l-i) := by
  conv_lhs => rw [P.as_sum_range_C_mul_X_pow' (Nat.lt_succ_of_le hp),map_sum]
  refine sum_congr rfl fun i hi => ?_
  rw [polar_C_mul,polar_Xpow (Nat.le_of_lt_succ (mem_range.mp hi)),mul_assoc]

theorem line_pow (hx : x.natDegree≤1) (i : ℕ) : (x^i).natDegree≤ i := by
  simpa only [mul_one] using Polynomial.natDegree_pow_le_of_le i hx

theorem polar_pow (hu : u.natDegree≤1) (x y : Polynomial R) (i : ℕ) :
    polar i x y (u^i)=polar 1 x y u ^ i := by
  induction i with
  | zero => rw [pow_zero,pow_zero,←map_one CV,polar_C,pow_zero,map_one,mul_one]
  | succ i ih => rw [pow_succ,polar_mul (line_pow hu i) hu,ih,pow_succ]

end Aster71.Banner
end
end

/- AsterBannerCompose71 -/
section
/-! Composition law for homogeneous substitutions and translation of the label center. -/
set_option maxHeartbeats 1000000
set_option maxRecDepth 16000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Banner
open Finset Module
open scoped Classical
variable {k : Type} [Field k] {a b c d e f g h i j l m n p q r s t u v w : ℕ}

variable {R : Type} [CommRing R] {P Q x y u v : Polynomial R}
local notation "CV" => Polynomial.C (R:=R)
local notation "XV" => (Polynomial.X : Polynomial R)

theorem polar_min (hu : u.natDegree≤1) (hv : v.natDegree≤1) (x y : Polynomial R) (hi : i≤l) :
    polar l x y (u^i*v^(l-i))=(polar 1 x y u)^i*(polar 1 x y v)^(l-i) := by
  have hg := polar_mul (line_pow hu i) (line_pow hv (l-i)) x y
  rw [Nat.add_sub_of_le hi,polar_pow hu,polar_pow hv] at hg
  exact hg

theorem polar_comp (hp : P.natDegree≤l) (hu : u.natDegree≤1)
    (hv : v.natDegree≤1) (x y : Polynomial R) :
    polar l x y (polar l u v P) = polar l (polar 1 x y u) (polar 1 x y v) P := by
  rw [polar_sum hp,polar_sum hp,map_sum]
  refine sum_congr rfl fun i hi => ?_
  rw [mul_assoc,polar_C_mul,polar_min hu hv x y (Nat.le_of_lt_succ (mem_range.mp hi)),mul_assoc]

theorem polar_scaled (hp : P.natDegree≤l) (c : R) :
    polar l (CV c*XV) (CV c) P = CV c^l * P := by
  rw [polar_sum hp]
  conv_rhs => rw [P.as_sum_range_C_mul_X_pow' (Nat.lt_succ_of_le hp),mul_sum]
  refine sum_congr rfl fun i hi => ?_
  have he : CV c^l = CV c^i*CV c^(l-i) := by
    rw [←pow_add,Nat.add_sub_of_le (Nat.le_of_lt_succ (mem_range.mp hi))]
  rw [he,mul_pow]
  ring

theorem polar_taylor (hp : P.natDegree≤l) (U : R) :
    Polynomial.taylor U P = polar l (XV+CV U) 1 P := by
  rw [polar_sum hp]
  conv_lhs => rw [P.as_sum_range_C_mul_X_pow' (Nat.lt_succ_of_le hp),map_sum]
  refine sum_congr rfl fun i _ => ?_
  rw [Polynomial.taylor_mul,Polynomial.taylor_C,Polynomial.taylor_pow,
    Polynomial.taylor_X,one_pow,mul_one]

theorem translated (hp : P.natDegree≤l) (U : R) (x y : Polynomial R) :
    polar l (x-CV U*y) y (Polynomial.taylor U P)=polar l x y P := by
  have hu : (XV+CV U).natDegree≤1 := Polynomial.natDegree_add_le_of_degree_le
    Polynomial.natDegree_X_le (by simp)
  rw [polar_taylor hp,polar_comp hp hu (by simp),map_add,polar_X,polar_C,pow_one,
    sub_add_cancel,←map_one CV,polar_C,pow_one,map_one,one_mul]

end Aster71.Banner
end
end

/- AsterBoxMoves71 -/
section
/-! The full physical boxes are stable under triangular affine changes of variables. -/
set_option maxHeartbeats 1000000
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

def Stable (f : Form k →ₐ[Polynomial k] Form k) :=
  ∀ i : Coord,f (xx i) ∈ box k 1 i.val i.val

theorem box_caps : F ∈ box k a w w ↔
    WeightCap (fun _ => 1) a F ∧ WeightCap Fin.val w F := by
  rw [mem_box]
  constructor
  · intro h
    refine ⟨fun x hx => ?_,fun x hx => (entry.mp (h _ hx)).2.1⟩
    rw [←Finsupp.degree_eq_weight_one]
    exact (entry.mp (h _ hx)).1
  intro h x hx
  have hi : ord x ≤ w := h.2 x hx
  exact entry.mpr ⟨by rw [Finsupp.degree_eq_weight_one];exact h.1 x hx,hi,
    by rw [ord_eq] at hi;omega⟩

theorem var_box (i : Coord) : (xx i : Form k) ∈ box k 1 i.val i.val :=
  box_caps.mpr ⟨WeightCap.var _,WeightCap.var _⟩

theorem const_box (P : Polynomial k) : cc P ∈ box k a w w :=
  box_caps.mpr ⟨(WeightCap.const _).mono (Nat.zero_le _),(WeightCap.const _).mono (Nat.zero_le _)⟩

theorem mul_box (hf : F ∈ box k a w w) (hg : G ∈ box k b u u) :
    F*G ∈ box k (a+b) (w+u) (w+u) := by
  rw [box_caps] at hf hg ⊢
  exact ⟨hf.1.mul hg.1,hf.2.mul hg.2⟩

theorem coeff_box (P : Polynomial k) (hf : F ∈ box k a w w) :
    cc P * F ∈ box k a w w := by
  rw [box_caps] at hf ⊢
  exact ⟨hf.1.scal _,hf.2.scal _⟩

theorem Stable.in_box {f : Form k →ₐ[Polynomial k] Form k}
    (hf : Stable f) (hF : F ∈ box k a w w) : f F ∈ box k a w w := by
  rw [box_caps] at hF ⊢
  constructor
  · refine hF.1.substitute f.toRingHom (fun c => ?_) (fun i => (box_caps.mp (hf i)).1)
    exact (show f (cc c) = cc c from algHom_C ..).symm ▸ WeightCap.const c
  refine hF.2.substitute f.toRingHom (fun c => ?_) (fun i => (box_caps.mp (hf i)).2)
  exact (show f (cc c) = cc c from algHom_C ..).symm ▸ WeightCap.const c

end Aster71.Contact
end
end

end
end UnitArc021

section UnitCroppedRows
set_option autoImplicit false

section
set_option linter.unusedSectionVars false
set_option maxHeartbeats 950000
set_option maxRecDepth 12000
/-! Control the error term from truncating the last jet. -/
namespace Aster71.Trim
open Finset
open scoped Classical

variable {N a b c d i j k m n p r s t v w x y z : ℕ}

def series (p N : ℕ) (f : ℕ → ℕ) (x : ℕ) : ℕ :=
  ∑ i ∈ range N, f (x-p*i)

theorem series_zero {f : ℕ → ℕ} (h : f 0 = 0) (p N : ℕ) :
    series p N f 0 = 0 := by
  simp [series,h]

theorem series_est {f : ℕ → ℕ} (hz : f 0 = 0)
    (hb : ∀ x, c*f x ≤ (x+s)^n)
    (hd : ∀ t, t^(n+1) + ((n+1)*p)*t^n ≤ (t+p)^(n+1)) (N x : ℕ) :
    (((n+1)*p)*c)*series p N f x ≤ (x+s+p)^(n+1) := by
  induction N generalizing x with
  | zero => simp [series]
  | succ N ih =>
    have hh : series p (N+1) f x = series p N f (x-p) + f x := by
      unfold series
      rw [sum_range_succ']
      simp only [Nat.mul_succ,Nat.mul_zero,Nat.sub_zero]
      refine congrArg (· + f x) (sum_congr rfl fun i _ => ?_)
      rw [Nat.add_comm (p*i),Nat.sub_sub]
    have he : (((n+1)*p)*c)*series p N f (x-p) ≤ (x+s)^(n+1) := by
      by_cases h : p ≤ x
      · simpa only [show x-p+s+p=x+s by omega] using ih (x-p)
      · rw [Nat.sub_eq_zero_of_le (by omega : x ≤ p),series_zero hz,mul_zero]
        exact Nat.zero_le _
    rw [hh,Nat.mul_add,Nat.mul_assoc _ c (f x)]
    exact (Nat.add_le_add he (Nat.mul_le_mul_left _ (hb x))).trans (hd (x+s))

def correction (R k x : ℕ) : ℕ :=
  ∑ e ∈ range (k+1), ∑ r ∈ range (R+1), ∑ y ∈ range (R+1),
    ∑ z ∈ range (R+1),
      let u := R-(3*r+2*y+2*z)
      let h := x-(2*e+4*r+3*y+z)
      if 3*r+2*y+2*z ≤ R then h+(if 0 < u then h-2*u else 0) else 0

theorem series_four (n k x : ℕ) :
    2880*series 2 k (series 4 n (series 3 n (series 1 n id))) x ≤ (x+10)^5 := by
  have h₁ (x : ℕ) : 2 * series 1 n id x ≤ (x+1)^2 := by
    simpa using series_est (p:=1) (n:=1) (s:=0) (c:=1) (f:=id) rfl
      (fun _ => by simp) (fun t => by ring_nf; omega) n x
  have h₂ (x : ℕ) : 18 * series 3 n (series 1 n id) x ≤ (x+4)^3 := by
    simpa only [Nat.add_assoc] using series_est (p:=3) (series_zero rfl 1 n) h₁
      (fun t => by ring_nf; omega) n x
  have h₃ (x : ℕ) : 288 * series 4 n (series 3 n (series 1 n id)) x ≤ (x+8)^4 := by
    simpa only [Nat.add_assoc] using series_est (p:=4) (series_zero (series_zero rfl 1 n) 3 n) h₂
      (fun t => by ring_nf; omega) n x
  simpa only [Nat.add_assoc] using series_est (p:=2)
    (series_zero (series_zero (series_zero rfl 1 n) 3 n) 4 n) h₃
    (fun t => by ring_nf; omega) k x

def error (x : ℕ) := (x+10)^5/1440

theorem correction_le (R k x : ℕ) : correction R k x ≤ error x := by
  have h : correction R k x ≤
      2 * series 2 (k+1) (series 4 (R+1) (series 3 (R+1) (series 1 (R+1) id))) x := by
    simp only [series,correction,mul_sum,id_eq,one_mul]
    refine sum_le_sum fun e _ => sum_le_sum fun r _ =>
      sum_le_sum fun y _ => sum_le_sum fun z _ => ?_
    split_ifs <;> omega
  rw [error,Nat.le_div_iff_mul_le (by decide),Nat.mul_comm]
  have := series_four (R+1) (k+1) x
  omega

end Aster71.Trim
end

section
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1500000
set_option maxRecDepth 12000
/-! Exact extra rank for one row of the restricted box. -/
namespace Aster71.Trim
open Finset Tickets Biv
open scoped Classical
variable {a b c d e h i j k l m n p q r s t u v w x y z : ℕ}

def cut (b c s e : ℕ) := Tickets.limit b c s e
def raw (b c s : ℕ) := min (3*s) (min (s+b+c) ((6*s+3*b)/4))

def first (v u m a n j : ℕ) :=
  if v < j ∧ j ≤ u then m+1-j-(j+2)/3 - (m+n-j-a) else 0

def extra (v e w : ℕ) : ℕ :=
  ∑ i ∈ range (w+1), ∑ j ∈ range (w+1),
    if j ≤ v ∧ 2*i+e < j ∧ j ≤ 3*i then 1 else 0

theorem card_interval {N A B : ℕ} (hb : B ≤ N) :
    (∑ i ∈ range N, if A ≤ i ∧ i < B then 1 else 0) = B-A := by
  rw [←sum_filter]
  have h : (range N).filter (fun i => A ≤ i ∧ i < B) = Ico A B := by
    ext i
    rw [mem_filter,mem_range,mem_Ico]
    omega
  rw [h]
  simp

theorem each_unit (hu : u ≤ w) (hv : v ≤ u) (e i m : ℕ) :
    m - (i+min (min (3*i) (2*i+e)) v) =
    m - (i+min (3*i) u) +
      (∑ j ∈ range (w+1), if v < j ∧ j ≤ u ∧ j ≤ 3*i ∧ j+i ≤ m then 1 else 0) +
      (∑ j ∈ range (w+1), if j ≤ v ∧ 2*i+e < j ∧ j ≤ 3*i ∧ j+i ≤ m then 1 else 0) := by
  have h₁ := card_interval (N:=w+1) (A:=v+1)
    (B:=min u (min (3*i) (m-i))+1) (by omega)
  have h₂ := card_interval (N:=w+1) (A:=2*i+e+1)
    (B:=min v (min (3*i) (m-i))+1) (by omega)
  have t₁ (j : ℕ) : (v < j ∧ j ≤ u ∧ j ≤ 3*i ∧ j+i ≤ m) ↔
      v+1 ≤ j ∧ j < min u (min (3*i) (m-i))+1 := by omega
  have t₂ (j : ℕ) : (j ≤ v ∧ 2*i+e < j ∧ j ≤ 3*i ∧ j+i ≤ m) ↔
      2*i+e+1 ≤ j ∧ j < min v (min (3*i) (m-i))+1 := by omega
  simp only [t₁,t₂,h₁,h₂]
  omega

theorem first_sum (hn : n ≤ w) (ha : 2*w ≤ a) (hm : 4*w ≤ 3*m)
    (hu : u ≤ w) (v j : ℕ) :
    (∑ i ∈ range (a+1-n), if v < j ∧ j ≤ u ∧ j ≤ 3*i ∧ j+i ≤ m then 1 else 0) =
    first v u m a n j := by
  by_cases h : v < j ∧ j ≤ u
  · have hu' := card_interval (N:=a+1-n) (A:=(j+2)/3) (B:=min (a+1-n) (m+1-j))
      (by omega)
    have hi : (∑ i ∈ range (a+1-n), if v < j ∧ j ≤ u ∧ j ≤ 3*i ∧ j+i ≤ m then 1 else 0) =
        min (a+1-n) (m+1-j) - (j+2)/3 := by
      rw [←hu']
      refine sum_congr rfl fun i ih => ?_
      rw [mem_range] at ih
      split_ifs <;> omega
    rw [hi, first, ite_eq_left h]
    omega
  · rw [first, ite_eq_right h]
    refine sum_eq_zero fun i _ => ?_
    split <;> omega

theorem last_sum (hn : n ≤ w) (ha : 2*w ≤ a) (hm : 3*v ≤ 2*m+e)
    (hv : v ≤ w) :
    (∑ i ∈ range (a+1-n), ∑ j ∈ range (w+1),
      if j ≤ v ∧ 2*i+e < j ∧ j ≤ 3*i ∧ j+i ≤ m then 1 else 0) = extra v e w := by
  unfold extra
  have hx : range (w+1) ⊆ range (a+1-n) := range_mono (by omega)
  rw [←sum_subset hx]
  · refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
    split_ifs <;> omega
  · intro i _ hi
    rw [mem_range] at hi
    refine sum_eq_zero fun j _ => ?_
    split <;> omega

theorem row (hW : b+2*c+3*d+s=w) (ha : 2*w ≤ a)
    (hm : 4*w ≤ 3*m) (ht : 3*w ≤ 2*m+k) (hk : d ≤ k) :
    (∑ i ∈ range (a+1-(b+c+d)), Tickets.fee w k m i b c d) =
    (∑ i ∈ range (a+1-(b+c+d)), Tickets.fee w w m i b c d) +
    (∑ j ∈ range (w+1), first (cut b c s (k-d)) (raw b c s) m a (b+c+d) j) +
    extra (cut b c s (k-d)) (k-d) w := by
  have hu : raw b c s ≤ w := by unfold raw; omega
  have hv : cut b c s (k-d) ≤ raw b c s := by unfold cut raw Tickets.limit; omega
  have hw : 3*cut b c s (k-d) ≤ 2*m+(k-d) := by unfold cut Tickets.limit; omega
  have hn : b+c+d ≤ w := by omega
  have h (i : ℕ) : Tickets.fee w k m i b c d =
      Tickets.fee w w m i b c d +
      (∑ j ∈ range (w+1), if cut b c s (k-d)<j ∧ j≤raw b c s ∧ j≤3*i ∧ j+i≤m then 1 else 0) +
      (∑ j ∈ range (w+1), if j≤cut b c s (k-d) ∧ 2*i+(k-d)<j ∧ j≤3*i ∧ j+i≤m then 1 else 0) := by
    rw [Tickets.fee,Tickets.fee,Tickets.unbounded (show b+2*c+3*d≤w by omega)]
    unfold Tickets.saved Tickets.gain
    simp only [Koala73.Pivot7101.gap,show w-(b+2*c+3*d)=s by omega]
    exact each_unit hu hv (k-d) i m
  simp_rw [h]
  rw [sum_add_distrib,sum_add_distrib,last_sum hn ha hw (hv.trans hu)]
  congr 1
  congr 1
  rw [sum_comm]
  exact sum_congr rfl fun _ _ => first_sum hn ha hm hu _ _

end Aster71.Trim
end

section
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 450000
set_option maxRecDepth 12000
/-! Parameterize the losses imposed by the upper bound on the last exponent. -/
namespace Aster71.Trim
open Finset Tickets Biv
open scoped Classical
variable {a b c d e h i j k l m n p q r s t u v w x y z : ℕ}

def cells (R : ℕ) := face R 0 3 2 2 1

theorem cells_mem {R : ℕ} : (r,y,z,u) ∈ cells R ↔ 3*r+2*y+2*z+u=R := by
  rw [cells,mem_face (by decide) (by decide) (by decide) (by decide)]
  simp [high]

def hit (W e : ℕ) := (cube W).filter fun x => x.1+2*x.2.1+x.2.2.1=W ∧
  cut x.1 x.2.1 x.2.2.1 e < x.2.2.2 ∧ x.2.2.2 ≤ raw x.1 x.2.1 x.2.2.1

theorem hit_mem : (b,c,s,j) ∈ hit w e ↔
    b+2*c+s=w ∧ cut b c s e < j ∧ j ≤ raw b c s := by
  simp only [hit,mem_filter,cube,mem_product,mem_range]
  unfold raw
  omega

def pos (R : ℕ) := (cells R).filter fun x => 0<x.2.2.2
def front (W e : ℕ) := (hit W e).filter fun x => x.2.2.2≤x.2.2.1+x.1
def back (W e : ℕ) := (hit W e).filter fun x => x.2.2.2>x.2.2.1+x.1

def left (e : ℕ) : Cell → Cell
 | (r,y,z,u) =>
    let n := e+1+r
    (2*n+y+u,z,n+y,3*n+2*y)
def peel (e : ℕ) : Cell → Cell
 | (b,c,s,j) => (j-2*s-1-e,3*s-j,c,b+s-j)
def right (e : ℕ) : Cell → Cell
 | (r,y,z,u) =>
    let n := e+1+r
    (2*(n-u)+y,min n u+z,n+u+y,3*n+2*y+(u-n))
def strip (e : ℕ) : Cell → Cell
 | (b,c,s,j) =>
    let q := j-s-b
    let n := max q (3*j-4*s-2*b)
    (n-1-e,b-2*(n-q),c-q,max q (2*s-j))

theorem front_iff : (b,c,s,j) ∈ front w e ↔ b+2*c+s=w ∧
    j≤s+b ∧ 2*s+e<j ∧ j≤3*s := by
  rw [front,mem_filter,hit_mem]
  unfold raw cut Tickets.limit
  dsimp only
  omega

theorem back_iff : (b,c,s,j) ∈ back w e ↔ b+2*c+s=w ∧ s+b<j ∧
    j≤s+b+c ∧ 4*j≤6*s+3*b ∧ (s+b+e<j ∨ 4*s+2*b+e<3*j) := by
  rw [back,mem_filter,hit_mem]
  unfold raw cut Tickets.limit
  dsimp only
  omega

theorem valid_left (hx : (r,y,z,u) ∈ cells w) (e : ℕ) :
    left e (r,y,z,u) ∈ front (3*e+w+3) e := by
  rw [cells_mem] at hx
  simp only [left,front_iff]
  omega

theorem valid_peel (hx : (b,c,s,j) ∈ front (3*e+w+3) e) :
    peel e (b,c,s,j) ∈ cells w ∧ left e (peel e (b,c,s,j))=(b,c,s,j) := by
  rw [front_iff] at hx
  simp only [left,peel,cells_mem,Prod.mk.injEq,true_and]
  omega

theorem right_hi (hu : e+1+r ≤ u) :
    right e (r,y,z,u)=(y,e+1+r+z,e+1+r+u+y,2*(e+1+r)+2*y+u) := by
  simp only [right,Prod.mk.injEq,true_and]; omega

theorem right_lo (hu : u ≤ e+1+r) :
    right e (r,y,z,u)=(2*(e+1+r-u)+y,u+z,e+1+r+u+y,3*(e+1+r)+2*y) := by
  simp only [right,Prod.mk.injEq,true_and]; omega

theorem valid_right (hx : (r,y,z,u) ∈ pos w) (e : ℕ) :
    right e (r,y,z,u) ∈ back (3*e+w+3) e := by
  simp only [pos,mem_filter,cells_mem] at hx
  rcases le_total (e+1+r) u with h|h
  · rw [right_hi h,back_iff]; omega
  · rw [right_lo h,back_iff]; omega

theorem valid_strip (hx : (b,c,s,j) ∈ back (3*e+w+3) e) :
    strip e (b,c,s,j) ∈ pos w ∧ right e (strip e (b,c,s,j))=(b,c,s,j) := by
  rw [back_iff] at hx
  by_cases ht : 2*j ≤ 3*s+b
  · have hr : strip e (b,c,s,j)=(j-s-b-1-e,b,c-(j-s-b),2*s-j) := by
      simp only [strip,Prod.mk.injEq,true_and]
      rw [max_eq_left (show 3*j-4*s-2*b≤j-s-b by omega)]
      omega
    rw [hr,right_hi (by omega)]
    simp only [pos,mem_filter,cells_mem,Prod.mk.injEq,true_and]
    omega
  · have hr : strip e (b,c,s,j)=(3*j-4*s-2*b-1-e,6*s+3*b-4*j,c-(j-s-b),j-s-b) := by
      simp only [strip,Prod.mk.injEq,true_and]
      rw [max_eq_right (show j-s-b≤3*j-4*s-2*b by omega)]
      omega
    rw [hr,right_lo (by omega)]
    simp only [pos,mem_filter,cells_mem,Prod.mk.injEq]
    omega

theorem retract (e r y z u : ℕ) : strip e (right e (r,y,z,u))=(r,y,z,u) := by
  rcases le_total (e+1+r) u with h|h
  · rw [right_hi h]
    simp only [strip,Prod.mk.injEq]
    omega
  · rw [right_lo h]
    simp only [strip,Prod.mk.injEq]
    omega

theorem split_hit (w e : ℕ) (f : Cell → ℤ) :
    ∑ x ∈ hit (3*e+w+3) e, f x =
      (∑ x ∈ cells w, f (left e x)) + ∑ x ∈ pos w, f (right e x) := by
  let A := hit (3*e+w+3) e
  have he : (∑ x ∈ front (3*e+w+3) e, f x) + ∑ x ∈ back (3*e+w+3) e, f x =
      ∑ x ∈ A, f x := by
    simpa only [front,back,not_le] using
      sum_filter_add_sum_filter_not A (fun x => x.2.2.2≤x.2.2.1+x.1) f
  rw [←he]
  apply congrArg₂ (· + ·)
  · symm
    refine sum_nbij' (left e) (peel e) ?_ ?_ ?_ ?_ (fun _ _ => rfl)
    · rintro ⟨i,j,h,l⟩ hi
      exact valid_left hi _
    · rintro ⟨i,j,h,l⟩ hi
      exact (valid_peel hi).1
    · rintro ⟨i,j,h,l⟩ _
      simp only [left,peel,Prod.mk.injEq,true_and]
      omega
    · rintro ⟨i,j,h,l⟩ hi
      exact (valid_peel hi).2
  · symm
    refine sum_nbij' (right e) (strip e) ?_ ?_ ?_ ?_ (fun _ _ => rfl)
    · rintro ⟨i,j,h,l⟩ hi
      exact valid_right hi _
    · rintro ⟨i,j,h,l⟩ hi
      exact (valid_strip hi).1
    · rintro ⟨i,j,h,l⟩ _
      exact retract e i j h l
    · rintro ⟨i,j,h,l⟩ hi
      exact (valid_strip hi).2

end Aster71.Trim
end

section
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 550000
set_option maxRecDepth 10000

/-! Split the contribution from the second cutoff into two prisms. -/
namespace Aster71.Trim
open Finset Biv
open scoped Classical
variable {b c d e i j k m n r s t u w x y z : ℕ}

abbrev Line := ℕ × ℕ × ℕ
abbrev Tick := Line × ℕ × ℕ
abbrev Dot := Cell × ℕ

def lines (w : ℕ) : Finset Line :=
  let a := range (w+1)
  (a ×ˢ a ×ˢ a).filter fun x => x.1+2*x.2.1+x.2.2=w

theorem lines_mem : (b,c,s) ∈ lines w ↔ b+2*c+s=w := by
  simp only [lines,mem_filter,mem_product,mem_range]; omega

def ticks (w e : ℕ) : Finset Tick :=
  let a := range (w+1)
  (lines w ×ˢ a ×ˢ a).filter fun t =>
    t.2.2 ≤ cut t.1.1 t.1.2.1 t.1.2.2 e ∧ 2*t.2.1+e < t.2.2 ∧ t.2.2 ≤ 3*t.2.1

theorem ticks_mem : ((b,c,s),i,j) ∈ ticks w e ↔
    b+2*c+s=w ∧ j ≤ cut b c s e ∧ 2*i+e<j ∧ j≤3*i := by
  rw [ticks,mem_filter,mem_product,mem_product,mem_range,mem_range,lines_mem]
  simp only [cut,Tickets.limit]
  omega

def W (e w : ℕ) := 3*e+w+3
def J (e r y : ℕ) := 3*e+3+3*r+2*y
def I (e r y : ℕ) := e+1+r+y
def base (e r y : ℕ) := e+(4+3*r)/2+y
def size (e r y : ℕ) := 2*e+(3+3*r)/2+y+1

theorem tick_shape :
    ((b,c,s),I e r y,J e r y) ∈ ticks (W e w) e ↔
    b+2*c+s=W e w ∧ 3*r+2*y+c ≤ w ∧ 3*r+2*y+2*c ≤ w+e ∧
      base e r y ≤ s ∧ base e r y+3*r+2*y+2*c ≤ s+w := by
  rw [ticks_mem]
  unfold I J W base cut Tickets.limit
  omega

theorem tick_sum (w e : ℕ) :
    (∑ x ∈ lines w, extra (cut x.1 x.2.1 x.2.2 e) e w) = (ticks w e).card := by
  have h : (ticks w e).card = ∑ _ ∈ ticks w e,(1:ℕ) := by simp
  rw [h,ticks,sum_filter,sum_product]
  simp only [sum_product,extra]

def sideA (w e : ℕ) := (ticks (W e w) e).filter fun x => 2*x.1.2.1+x.2.2 ≤ W e w
def sideB (w e : ℕ) := (ticks (W e w) e).filter fun x => W e w < 2*x.1.2.1+x.2.2
def countA (e : ℕ) (x : Cell) := size e x.1 x.2.1 + x.2.2.2
def countB (e : ℕ) (x : Cell) := if x.2.2.2 ≤ e then size e x.1 x.2.1 - 2*x.2.2.2 else 0
def prism (a : Finset Cell) (f : Cell → ℕ) : Finset Dot :=
  a.biUnion fun x => ({x} ×ˢ range (f x))

theorem prism_mem {a : Finset Cell} {x : Cell} {f : Cell → ℕ} :
    (x,t) ∈ prism a f ↔ x ∈ a ∧ t < f x := by
  simp [prism]

theorem prism_card (a : Finset Cell) (f : Cell → ℕ) :
    (prism a f).card = ∑ x ∈ a, f x := by
  rw [prism,card_biUnion]
  · simp
  · intro x _ y _ he
    refine disjoint_left.mpr fun t hx hy => ?_
    simp only [mem_product,mem_singleton] at hx hy
    exact he (hx.1.symm.trans hy.1)

def paintA (e : ℕ) : Dot → Tick
 | ((r,y,z,u),t) => ((size e r y+u-1-t,z,base e r y+t),I e r y,J e r y)
def paintB (e : ℕ) : Dot → Tick
 | ((r,y,z,u),t) => ((size e r y-2*u-1-t,z+u,base e r y+u+t),I e r y,J e r y)

def readA (w e : ℕ) : Tick → Dot
 | ((_,c,s),i,j) =>
    let r := j-2*i-e-1
    let y := 3*i-j
    ((r,y,c,W e w-j-2*c),s-base e r y)
def readB (w e : ℕ) : Tick → Dot
 | ((_,c,s),i,j) =>
    let r := j-2*i-e-1
    let y := 3*i-j
    let u := 2*c+j-W e w
    ((r,y,c-u,u),s-base e r y-u)

theorem sideA_mem :
    ((b,c,s),I e r y,J e r y) ∈ sideA w e ↔
      b+2*c+s=W e w ∧ 3*r+2*y+2*c≤w ∧ base e r y≤s := by
  simp only [sideA,mem_filter,tick_shape]
  unfold J W
  omega
theorem sideB_mem :
    ((b,c,s),I e r y,J e r y) ∈ sideB w e ↔
      b+2*c+s=W e w ∧ 3*r+2*y+c≤w ∧ w<3*r+2*y+2*c ∧
      3*r+2*y+2*c ≤ w+e ∧ base e r y+3*r+2*y+2*c ≤ s+w := by
  simp only [sideB,mem_filter,tick_shape]
  unfold J W
  omega

theorem tick_param (h : ((b,c,s),i,j) ∈ ticks (W e w) e) :
    ∃ r y, i=I e r y ∧ j=J e r y := by
  rw [ticks_mem] at h
  refine ⟨j-2*i-e-1,3*i-j,?_⟩
  unfold I J; omega

end Aster71.Trim
end

section
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 600000
set_option maxRecDepth 10000
namespace Aster71.Trim
open Finset Biv
open scoped Classical
variable {b c d e i j k m n r s t u w x y z : ℕ}

theorem paintA_good (h : ((r,y,z,u),t) ∈ prism (cells w) (countA e)) :
    paintA e ((r,y,z,u),t) ∈ sideA w e ∧ readA w e (paintA e ((r,y,z,u),t))=((r,y,z,u),t) := by
  simp only [prism_mem,cells_mem,countA] at h
  rw [paintA]
  constructor
  · rw [sideA_mem]
    unfold W base size at *
    omega
  · simp only [readA,I,J,Prod.mk.injEq]
    have hr : (3*e+3+3*r+2*y)-2*(e+1+r+y)-e-1=r := by omega
    have hy : 3*(e+1+r+y)-(3*e+3+3*r+2*y)=y := by omega
    rw [hr,hy]
    unfold W
    simp only [true_and]
    omega

theorem paintB_good (h : ((r,y,z,u),t) ∈ prism (pos w) (countB e)) :
    paintB e ((r,y,z,u),t) ∈ sideB w e ∧ readB w e (paintB e ((r,y,z,u),t))=((r,y,z,u),t) := by
  simp only [prism_mem,pos,mem_filter,cells_mem,countB] at h
  split at h
  · rw [paintB]
    constructor
    · rw [sideB_mem]
      unfold W base size at *
      omega
    · simp only [readB,I,J,Prod.mk.injEq]
      have hr : (3*e+3+3*r+2*y)-2*(e+1+r+y)-e-1=r := by omega
      have hy : 3*(e+1+r+y)-(3*e+3+3*r+2*y)=y := by omega
      rw [hr,hy]
      unfold W
      simp only [true_and]
      omega
  · omega

theorem readA_good (h : ((b,c,s),i,j) ∈ sideA w e) :
    readA w e ((b,c,s),i,j) ∈ prism (cells w) (countA e) ∧
      paintA e (readA w e ((b,c,s),i,j))=((b,c,s),i,j) := by
  obtain ⟨r,y,rfl,rfl⟩ := tick_param (mem_filter.mp h).1
  rw [sideA_mem] at h
  have hr : J e r y-2*I e r y-e-1=r := by unfold I J; omega
  have hy : 3*I e r y-J e r y=y := by unfold I J; omega
  simp only [readA,hr,hy,prism_mem,cells_mem,countA,paintA,Prod.mk.injEq,and_true,true_and]
  unfold W J base size at *
  omega

theorem readB_good (h : ((b,c,s),i,j) ∈ sideB w e) :
    readB w e ((b,c,s),i,j) ∈ prism (pos w) (countB e) ∧
      paintB e (readB w e ((b,c,s),i,j))=((b,c,s),i,j) := by
  obtain ⟨r,y,rfl,rfl⟩ := tick_param (mem_filter.mp h).1
  rw [sideB_mem] at h
  have hr : J e r y-2*I e r y-e-1=r := by unfold I J; omega
  have hy : 3*I e r y-J e r y=y := by unfold I J; omega
  simp only [readB,hr,hy,prism_mem,pos,mem_filter,cells_mem,countB,paintB,Prod.mk.injEq,and_true]
  unfold W J base size at *
  split <;> omega

theorem extra_split (w e : ℕ) :
    (∑ x ∈ lines (W e w), extra (cut x.1 x.2.1 x.2.2 e) e (W e w)) =
    (∑ x ∈ cells w,countA e x) + ∑ x ∈ pos w,countB e x := by
  rw [tick_sum,←prism_card,←prism_card]
  have hd : (sideA w e).card + (sideB w e).card = (ticks (W e w) e).card := by
    simpa only [sideA,sideB,not_le] using
      card_filter_add_card_filter_not (s:=ticks (W e w) e)
        (fun x => 2*x.1.2.1+x.2.2 ≤ W e w)
  rw [←hd]
  symm
  apply congrArg₂ (·+·)
  · refine card_nbij' (paintA e) (readA w e) ?_ ?_ ?_ ?_
    · rintro ⟨⟨r,y,z,u⟩,t⟩ hx
      exact (paintA_good hx).1
    · rintro ⟨⟨b,c,s⟩,i,j⟩ hx
      exact (readA_good hx).1
    · rintro ⟨⟨r,y,z,u⟩,t⟩ hx
      exact (paintA_good hx).2
    · rintro ⟨⟨b,c,s⟩,i,j⟩ hx
      exact (readA_good hx).2
  · refine card_nbij' (paintB e) (readB w e) ?_ ?_ ?_ ?_
    · rintro ⟨⟨r,y,z,u⟩,t⟩ hx
      exact (paintB_good hx).1
    · rintro ⟨⟨b,c,s⟩,i,j⟩ hx
      exact (readB_good hx).1
    · rintro ⟨⟨r,y,z,u⟩,t⟩ hx
      exact (paintB_good hx).2
    · rintro ⟨⟨b,c,s⟩,i,j⟩ hx
      exact (readB_good hx).2

end Aster71.Trim
end
end UnitCroppedRows

section UnitCroppedMoments
set_option autoImplicit false

section
set_option linter.unusedSectionVars false
set_option maxHeartbeats 900000
set_option maxRecDepth 10000
/-! First moments on an integer slice, encoded using the inherited coefficient operations. -/
noncomputable section
namespace Aster71.Trim
open Finset Biv
open scoped Classical
variable {a b c d e i j k l m n r s t u w x y z : ℕ}
abbrev SeqZ := ℕ → ℤ
def part (w i : ℕ) (f : SeqZ) :=
  ∑ u ∈ range (w+1), (f u:Series)*rune (i*u) 0

theorem agree_moment (hi : 0 < i) (w : ℕ) (f : SeqZ) :
    Agree w (strand i 0 f) (part w i f) := by
  intro n hn m
  have hp : Past i 0 n m (w+1) :=
    Or.inl (lt_of_lt_of_le (by omega) (Nat.le_mul_of_pos_left (w+1) hi))
  simp only [part,Biv.picked hp,zero_mul,map_sum,pick_int]

theorem marks (hi : 0 < i) (hj : 0 < j) (hk : 0 < k) (hl : 0 < l)
    (w a : ℕ) (f g h p : SeqZ) :
    pick w 0 (strand i 0 f * strand j 0 g * strand k 0 h * strand l 0 p * rune a 0) =
      ∑ x ∈ face w a i j k l, f x.1 * g x.2.1 * h x.2.2.1 * p x.2.2.2 := by
  have hh := ((((agree_moment hi w f).mul (agree_moment hj w g)).mul
    (agree_moment hk w h)).mul (agree_moment hl w p)).mul (Agree.self w (rune a 0))
  rw [hh w le_rfl,face,sum_filter]
  have rev (a b c d : Series) : a*b*c*d=d*c*b*a := by ring
  rw [rev (part w i f) (part w j g) (part w k h) (part w l p)]
  simp only [part,sum_mul,mul_sum,map_sum,cube,sum_product,high]
  refine sum_congr rfl fun b _ => sum_congr rfl fun c _ => sum_congr rfl fun d _ =>
    sum_congr rfl fun e _ => ?_
  have regroup (v u t s : ℤ) (A B C D : Series) :
      (s*D)*(t*C)*(u*B)*(v*A)*rune a 0 = v*(u*(t*(s*(rune a 0*(A*B*C*D))))) := by ring
  rw [regroup,pick_int,pick_int,pick_int,pick_int]
  simp only [rune_mul,Nat.zero_add,pick_rune,and_true,Nat.add_assoc]
  split <;> ring

def unitZ : SeqZ := fun _ => 1
def natZ : SeqZ := fun n => n
def G (i : ℕ) := geo i 0
def R (i : ℕ) := rune i 0
def M (i : ℕ) := R i * (G i)^2
theorem seq_one (i : ℕ) : strand i 0 unitZ = G i := rfl

theorem seq_nat (hi : 0 < i) : strand i 0 natZ = M i := by
  have h := strand_step (i:=i) (j:=0) (by omega) natZ
  have he : (fun x => natZ (x+1))=(fun x => natZ x+unitZ x) := by
    funext x; simp [natZ,unitZ]
  rw [he,strand_plus,seq_one,show natZ 0=0 by rfl,Int.cast_zero,zero_add] at h
  have hg : G i*(1-R i)=1 := geo_inv (by omega)
  change _ = (_ + _) * R i at h
  have hn : strand i 0 natZ*(1-R i)=G i*R i := by
    rw [mul_sub,mul_one,sub_eq_iff_eq_add]
    rw [add_mul] at h
    exact h.trans (add_comm _ _)
  rw [M,←mul_one (strand i 0 natZ),←hg,mul_comm (G i),←mul_assoc,hn]
  ring

end Aster71.Trim
end
end

section
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 800000
set_option maxRecDepth 10000
noncomputable section
namespace Aster71.Trim
open Finset Biv
open scoped Classical
variable {i j n k : ℕ}

theorem R_add (i j : ℕ) : R (i+j) = R i * R j := by
  rw [R,R,R,rune_mul,Nat.zero_add]
theorem R_pow (i n : ℕ) : R (i*n) = R i ^ n := by
  rw [R,R,rune_pow,Nat.zero_mul]
theorem G_inv (h : 0 < i) : G i * (1-R i) = 1 := geo_inv (by omega)
theorem solve_seq {F A : Series} (hk : 0 < k) (h : F=A+F*R k) : F=A*G k := by
  have hf : F*(1-R k)=A := by rw [mul_sub,mul_one,sub_eq_iff_eq_add]; exact h
  calc
    _ = F*(G k*(1-R k)) := by rw [G_inv hk,mul_one]
    _ = _ := by rw [←hf]; ring

theorem seq_two (hi : 0 < i) (f : SeqZ) (c : ℤ) (hf : ∀ x,f (x+2)=f x+c) :
    strand i 0 f = (f 0 + f 1 * R i + c*G i*R (i*2))*G (i*2) := by
  apply solve_seq (by omega)
  have a := strand_step (j:=0) (i:=i) (by omega) f
  have b := strand_step (j:=0) (i:=i) (by omega) (fun t => f (t+1))
  have hl : (fun t => f (t+1+1)) = fun t => f t+c*unitZ t := by
    funext t
    simp only [unitZ,mul_one]; exact hf t
  rw [hl,strand_plus,strand_scale,seq_one] at b
  rw [b] at a
  rw [R_pow]
  unfold R
  linear_combination a

theorem seq_three (hi : 0 < i) (f : SeqZ) (c : ℤ) (hf : ∀ x,f (x+3)=f x+c) :
    strand i 0 f = (f 0 + f 1 * R i + f 2 * R (i*2) + c*G i*R (i*3))*G (i*3) := by
  apply solve_seq (by omega)
  have a := strand_step (j:=0) (i:=i) (by omega) f
  have b := strand_step (j:=0) (i:=i) (by omega) (fun t => f (t+1))
  have d := strand_step (j:=0) (i:=i) (by omega) (fun t => f (t+1+1))
  have hl : (fun t => f (t+1+1+1)) = fun t => f t+c*unitZ t := by
    funext t
    simp only [unitZ,mul_one]; exact hf t
  rw [hl,strand_plus,strand_scale,seq_one] at d
  rw [d] at b
  rw [b] at a
  rw [R_pow,R_pow]
  unfold R
  linear_combination a

def leftWeight : SeqZ := fun r => ((1+3*r)/2:ℕ)
def hWeight : SeqZ := fun r => ((5*r)/2:ℕ)
def yWeight : SeqZ := fun y => ((5*y+2)/3:ℕ)
def f0 : SeqZ := fun t => ((t+3)/3:ℕ)
def f1 : SeqZ := fun t => ((t+2)/3:ℕ)
def f2 : SeqZ := fun t => ((t+1)/3:ℕ)
def oneMod (u : ℕ) : SeqZ := fun t => if t%3=u then 1 else 0

theorem weights (y t : ℕ) :
    (((2*y+t+3)/3:ℕ):ℤ) - ((2*y+2)/3:ℕ) =
      oneMod 0 y*f0 t+oneMod 1 y*f1 t+oneMod 2 y*f2 t := by
  unfold oneMod f0 f1 f2
  split_ifs <;> simp only [one_mul,zero_mul] <;> omega

end Aster71.Trim
end
end

section
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 800000
set_option maxRecDepth 10000
noncomputable section
namespace Aster71.Trim
open Finset Biv
open scoped Classical
variable {i j n k : ℕ}

theorem seq_leftWeight :
    strand 3 0 leftWeight = (2*R 3+3*G 3*R 6)*G 6 := by
  rw [seq_two (by decide) leftWeight 3 (fun x => by unfold leftWeight; omega)]
  norm_num [leftWeight]

theorem seq_hWeight :
    strand 3 0 hWeight = (2*R 3+5*G 3*R 6)*G 6 := by
  rw [seq_two (by decide) hWeight 5 (fun x => by unfold hWeight; omega)]
  norm_num [hWeight]

theorem seq_yWeight :
    strand 2 0 yWeight = (2*R 2+4*R 4+5*G 2*R 6)*G 6 := by
  rw [seq_three (by decide) yWeight 5 (fun x => by unfold yWeight; omega)]
  norm_num [yWeight]

theorem seq_f0 :
    strand 1 0 f0 = (1+R 1+R 2+G 1*R 3)*G 3 := by
  rw [seq_three (by decide) f0 1 (fun x => by unfold f0; omega)]
  norm_num [f0]

theorem seq_f1 :
    strand 1 0 f1 = (R 1+R 2+G 1*R 3)*G 3 := by
  rw [seq_three (by decide) f1 1 (fun x => by unfold f1; omega)]
  norm_num [f1]

theorem seq_f2 :
    strand 1 0 f2 = (R 2+G 1*R 3)*G 3 := by
  rw [seq_three (by decide) f2 1 (fun x => by unfold f2; omega)]
  norm_num [f2]

theorem seq_oneMod0 :
    strand 2 0 (oneMod 0) = (1)*G 6 := by
  rw [seq_three (by decide) (oneMod 0) 0 (fun x => by unfold oneMod; simp)]
  norm_num [oneMod]

theorem seq_oneMod1 :
    strand 2 0 (oneMod 1) = (R 2)*G 6 := by
  rw [seq_three (by decide) (oneMod 1) 0 (fun x => by unfold oneMod; simp)]
  norm_num [oneMod]

theorem seq_oneMod2 :
    strand 2 0 (oneMod 2) = (R 4)*G 6 := by
  rw [seq_three (by decide) (oneMod 2) 0 (fun x => by unfold oneMod; simp)]
  norm_num [oneMod]

end Aster71.Trim
end
end

section
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1800000
set_option maxRecDepth 10000
noncomputable section
namespace Aster71.Trim
open Finset Biv
open scoped Classical

def NX : Series := G 1 * G 2 * G 3 * G 1
def YX : Series :=
  M 1 * G 2 * G 3 * G 1 + G 1 * M 2 * G 3 * G 1 + 2 * (G 1 * G 2 * M 3 * G 1)

def AX : Series :=
  strand 3 0 hWeight * G 2 * G 2 * G 1 +
  G 3 * strand 2 0 yWeight * G 2 * G 1

def BX : Series := (G 3 * G 2 * G 2 * M 1)
def CX : Series :=
  strand 3 0 leftWeight * G 2 * G 2 * G 1 + G 3 * M 2 * G 2 * G 1 -
    2*(G 3 * G 2 * G 2 * M 1)
def DX : Series :=
  G 4 * G 2 * G 2 * M 1 + G 4 * G 2 * G 2 * G 1 +
  G 4 * strand 2 0 (oneMod 0) * G 2 * strand 1 0 f0 +
  G 4 * strand 2 0 (oneMod 1) * G 2 * strand 1 0 f1 +
  G 4 * strand 2 0 (oneMod 2) * G 2 * strand 1 0 f2

theorem invOfG (i : ℕ) (hi : 0 < i) :
    G i * (1-R 1 ^ i)=1 := by
  rw [←R_pow,one_mul,G_inv hi]

theorem generated {i n : ℕ} {q : Series} (hn : 0 < n) (h : 0 < i) (he : (1-R 1 ^ i)*q=1-R 1^n) :
    G i = q*G n := by
  rw [←mul_one (G i),←invOfG n hn,←he]
  calc
    _ = (G i*(1-R 1 ^ i))*(q*G n) := by ring
    _ = _ := by rw [invOfG i h,one_mul]

theorem R_eq (j : ℕ) : R j = R 1 ^ j := by rw [←R_pow,one_mul]
theorem oneTwo : G 1 = (1+R 1)*G 2 := generated (by decide) (by decide) (by ring)
theorem twoSix : G 2 = (1+R 1^2+R 1^4)*G 6 := generated (by decide) (by decide) (by ring)
theorem threeSix : G 3 = (1+R 1^3)*G 6 := generated (by decide) (by decide) (by ring)

theorem width_total : G 3 * G 2 * G 2 * G 1 * (1+R 1) = NX := by
  unfold NX
  rw [oneTwo]
  ring

theorem hw : strand 3 0 hWeight = (2*R 1^3+3*R 1^6)*G 3*G 6 := by
  rw [seq_hWeight,R_eq 3,R_eq 6]
  linear_combination -2*R 1^3*G 6 * invOfG 3 (by decide)
theorem yw : strand 2 0 yWeight = (2*R 1^2+2*R 1^4+R 1^6)*G 2*G 6 := by
  rw [seq_yWeight,R_eq 2,R_eq 4,R_eq 6]
  linear_combination -(2*R 1^2+4*R 1^4)*G 6 * invOfG 2 (by decide)

def meanY : Series :=
    (2*R 1^3+4*R 1^6+2*R 1^2+2*R 1^4)*G 6 + R 1*G 2
theorem moment_total : AX*(1+R 1) + BX = YX := by
  calc
    _ = NX*meanY := by
      unfold AX BX NX meanY M
      rw [hw,yw,oneTwo]
      ring
    _ = NX*(R 1*G 1+R 1^2*G 2+2*R 1^3*G 3) := by
      unfold meanY
      rw [oneTwo,twoSix,threeSix]
      ring
    _ = YX := by
      unfold NX YX M
      rw [R_eq 2,R_eq 3]
      ring

theorem lw : strand 3 0 leftWeight = (2*R 1^3+R 1^6)*G 3*G 6 := by
  rw [seq_leftWeight,R_eq 3,R_eq 6]
  linear_combination -2*R 1^3*G 6 * invOfG 3 (by decide)
theorem fz : strand 1 0 f0 = G 1*G 3 := by
  rw [seq_f0,R_eq 2,R_eq 3]
  linear_combination -(1+R 1+R 1^2)*G 3 * invOfG 1 (by decide)
theorem fo : strand 1 0 f1 = R 1*G 1*G 3 := by
  rw [seq_f1,R_eq 2,R_eq 3]
  linear_combination -(R 1+R 1^2)*G 3 * invOfG 1 (by decide)
theorem ft : strand 1 0 f2 = R 1^2*G 1*G 3 := by
  rw [seq_f2,R_eq 2,R_eq 3]
  linear_combination -R 1^2*G 3 * invOfG 1 (by decide)

def meanC : Series := (2*R 1^3+R 1^6)*G 6 + R 1^2*G 2 - 2*R 1*G 1

theorem cx_expr : CX = G 3*G 2^2*G 1*meanC := by
  unfold CX M meanC
  rw [lw,R_eq 2]
  ring
theorem dx_expr : DX = G 4*G 2^2*G 1^2 + G 4*G 2*G 6*G 1*G 3*(1+R 1^3+R 1^6) := by
  unfold DX M
  rw [seq_oneMod0,seq_oneMod1,seq_oneMod2,fz,fo,ft,R_eq 2,R_eq 4]
  linear_combination -G 4*G 2^2*G 1 * invOfG 1 (by decide)

theorem cancel_mean :
    meanC*(1-R 1^4) + R 1*((1-R 1^3)*G 1 + (1-R 1^2)*G 6*(1+R 1^3+R 1^6))=0 := by
  unfold meanC
  rw [oneTwo,twoSix]
  ring

theorem cancel_total : CX + DX * R 1 = 0 := by
  rw [cx_expr,dx_expr]
  linear_combination G 3*G 2^2*G 1*G 4 * cancel_mean -
    G 3*G 2^2*G 1*meanC * invOfG 4 (by decide) -
    R 1*G 2^2*G 1^2*G 4 * invOfG 3 (by decide) -
    R 1*G 3*G 2*G 1*G 4*G 6*(1+R 1^3+R 1^6) * invOfG 2 (by decide)
end Aster71.Trim
end
end

section
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option maxHeartbeats 650000
set_option maxRecDepth 12000
noncomputable section
namespace Aster71.Trim
open Finset Biv
open scoped Classical

def gC (x : Cell) : ℤ := leftWeight x.1 + x.2.1 - 2*x.2.2.2
def gD (x : Cell) : ℤ :=
  (x.2.2.2:ℤ)+1 + (((2*x.2.1+x.2.2.2+3)/3:ℕ):ℤ) - ((2*x.2.1+2)/3:ℕ)
def weight (x : Cell) : ℤ := hWeight x.1 + yWeight x.2.1
def bias (x : Cell) : ℤ := x.2.2.2
def degMark (x : Cell) : ℤ := (x.1:ℤ)+x.2.1+2*x.2.2.1
def count (w : ℕ) : ℕ := (sheets w).card
def slope (w : ℕ) : ℤ := ∑ x ∈ sheets w,degMark x

theorem atC (w a : ℕ) :
    pick w 0 (CX * R a) =
      ∑ x ∈ face w a 3 2 2 1, gC x := by
  have atC0 := marks (by decide : 0 < 3) (by decide : 0 < 2) (by decide : 0 < 2) (by decide : 0 < 1) w a leftWeight unitZ unitZ unitZ
  have atC1 := marks (by decide : 0 < 3) (by decide : 0 < 2) (by decide : 0 < 2) (by decide : 0 < 1) w a unitZ natZ unitZ unitZ
  have atC2 := marks (by decide : 0 < 3) (by decide : 0 < 2) (by decide : 0 < 2) (by decide : 0 < 1) w a unitZ unitZ unitZ natZ
  simp only [seq_one,seq_nat (by decide : 0 < 1),seq_nat (by decide : 0 < 2),
    seq_nat (by decide : 0 < 3),natZ,unitZ,one_mul,mul_one] at atC0 atC1 atC2
  unfold CX R
  simp only [add_mul,sub_mul,
    map_add,map_sub,show (2:Series)=1+1 by norm_num,one_mul,atC0,atC1,atC2]
  simp only [←sum_add_distrib,←sum_sub_distrib]
  refine sum_congr rfl fun x _ => ?_
  unfold gC
  ring

theorem atD (w a : ℕ) :
    pick w 0 (DX * R a) =
      ∑ x ∈ face w a 4 2 2 1, gD x := by
  have atD0 := marks (by decide : 0 < 4) (by decide : 0 < 2) (by decide : 0 < 2) (by decide : 0 < 1) w a unitZ unitZ unitZ natZ
  have atD1 := marks (by decide : 0 < 4) (by decide : 0 < 2) (by decide : 0 < 2) (by decide : 0 < 1) w a unitZ unitZ unitZ unitZ
  have atD2 := marks (by decide : 0 < 4) (by decide : 0 < 2) (by decide : 0 < 2) (by decide : 0 < 1) w a unitZ (oneMod 0) unitZ f0
  have atD3 := marks (by decide : 0 < 4) (by decide : 0 < 2) (by decide : 0 < 2) (by decide : 0 < 1) w a unitZ (oneMod 1) unitZ f1
  have atD4 := marks (by decide : 0 < 4) (by decide : 0 < 2) (by decide : 0 < 2) (by decide : 0 < 1) w a unitZ (oneMod 2) unitZ f2
  simp only [seq_one,seq_nat (by decide : 0 < 1),seq_nat (by decide : 0 < 2),
    seq_nat (by decide : 0 < 3),natZ,unitZ,one_mul,mul_one] at atD0 atD1 atD2 atD3 atD4
  unfold DX R
  simp only [add_mul,sub_mul,
    map_add,map_sub,show (2:Series)=1+1 by norm_num,one_mul,atD0,atD1,atD2,atD3,atD4]
  simp only [←sum_add_distrib,←sum_sub_distrib]
  refine sum_congr rfl fun x _ => ?_
  unfold gD
  have h := weights x.2.1 x.2.2.2
  linear_combination -h

theorem atA (w a : ℕ) :
    pick w 0 (AX * R a) =
      ∑ x ∈ face w a 3 2 2 1, weight x := by
  have atA0 := marks (by decide : 0 < 3) (by decide : 0 < 2) (by decide : 0 < 2) (by decide : 0 < 1) w a hWeight unitZ unitZ unitZ
  have atA1 := marks (by decide : 0 < 3) (by decide : 0 < 2) (by decide : 0 < 2) (by decide : 0 < 1) w a unitZ yWeight unitZ unitZ
  simp only [seq_one,seq_nat (by decide : 0 < 1),seq_nat (by decide : 0 < 2),
    seq_nat (by decide : 0 < 3),natZ,unitZ,one_mul,mul_one] at atA0 atA1
  unfold AX R
  simp only [add_mul,sub_mul,
    map_add,map_sub,show (2:Series)=1+1 by norm_num,one_mul,atA0,atA1]
  simp only [←sum_add_distrib,←sum_sub_distrib]
  refine sum_congr rfl fun x _ => ?_
  unfold weight
  ring

theorem atB (w a : ℕ) :
    pick w 0 (BX * R a) =
      ∑ x ∈ face w a 3 2 2 1, bias x := by
  have atB0 := marks (by decide : 0 < 3) (by decide : 0 < 2) (by decide : 0 < 2) (by decide : 0 < 1) w a unitZ unitZ unitZ natZ
  simp only [seq_one,seq_nat (by decide : 0 < 1),seq_nat (by decide : 0 < 2),
    seq_nat (by decide : 0 < 3),natZ,unitZ,one_mul,mul_one] at atB0
  unfold BX R
  simp only [add_mul,sub_mul,
    map_add,map_sub,show (2:Series)=1+1 by norm_num,one_mul,atB0]
  refine sum_congr rfl fun x _ => ?_
  unfold bias
  ring

theorem atY (w a : ℕ) :
    pick w 0 (YX * R a) =
      ∑ x ∈ face w a 1 2 3 1, degMark x := by
  have atY0 := marks (by decide : 0 < 1) (by decide : 0 < 2) (by decide : 0 < 3) (by decide : 0 < 1) w a natZ unitZ unitZ unitZ
  have atY1 := marks (by decide : 0 < 1) (by decide : 0 < 2) (by decide : 0 < 3) (by decide : 0 < 1) w a unitZ natZ unitZ unitZ
  have atY2 := marks (by decide : 0 < 1) (by decide : 0 < 2) (by decide : 0 < 3) (by decide : 0 < 1) w a unitZ unitZ natZ unitZ
  simp only [seq_one,seq_nat (by decide : 0 < 1),seq_nat (by decide : 0 < 2),
    seq_nat (by decide : 0 < 3),natZ,unitZ,one_mul,mul_one] at atY0 atY1 atY2
  unfold YX R
  simp only [add_mul,sub_mul,
    map_add,map_sub,show (2:Series)=1+1 by norm_num,one_mul,atY0,atY1,atY2]
  simp only [←sum_add_distrib,←sum_sub_distrib]
  refine sum_congr rfl fun x _ => ?_
  unfold degMark
  ring

theorem atN (w a : ℕ) :
    pick w 0 (NX * R a) =
      ∑ x ∈ face w a 1 2 3 1, (1:ℤ) := by
  have atN0 := marks (by decide : 0 < 1) (by decide : 0 < 2) (by decide : 0 < 3) (by decide : 0 < 1) w a unitZ unitZ unitZ unitZ
  simp only [seq_one,seq_nat (by decide : 0 < 1),seq_nat (by decide : 0 < 2),
    seq_nat (by decide : 0 < 3),natZ,unitZ,one_mul,mul_one] at atN0
  unfold NX R
  simp only [add_mul,sub_mul,
    map_add,map_sub,show (2:Series)=1+1 by norm_num,one_mul,atN0]

end Aster71.Trim
end
end

section
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 800000
set_option maxRecDepth 10000
noncomputable section
namespace Aster71.Trim
open Finset Biv
open scoped Classical
variable {a b c d e i j k l m n r s t u w x y z : ℕ}

def liftT (a b : ℕ) : Cell → Cell
 | (r,y,z,t) => (r,y,z,t+(a+b*r))
def dropT (a b : ℕ) : Cell → Cell
 | (r,y,z,t) => (r,y,z,t-(a+b*r))
def rest (w a b : ℕ) := (cells w).filter fun x => a+b*x.1 ≤ x.2.2.2

theorem mapT (w a b : ℕ) (f : Cell → ℤ) :
    ∑ x ∈ face w a (3+b) 2 2 1, f x =
      ∑ x ∈ rest w a b, f (dropT a b x) := by
  have he (r y z t : ℕ) :
      (r,y,z,t) ∈ face w a (3+b) 2 2 1 ↔ a+(3+b)*r+2*y+2*z+t=w := by
    rw [mem_face (by omega) (by decide) (by decide) (by decide)]
    simp only [high,one_mul,Nat.add_assoc]
  refine sum_nbij' (liftT a b) (dropT a b) ?_ ?_ ?_ ?_ ?_
  · rintro ⟨r,y,z,t⟩ h
    rw [he,Nat.add_mul] at h
    simp only [liftT,rest,mem_filter,cells_mem]
    omega
  · rintro ⟨r,y,z,t⟩ h
    simp only [rest,mem_filter,cells_mem] at h
    rw [dropT,he,Nat.add_mul]
    omega
  · rintro ⟨r,y,z,t⟩ _
    simp [dropT,liftT]
  · rintro ⟨r,y,z,t⟩ h
    simp only [rest,mem_filter,cells_mem] at h
    simp [dropT,liftT,h.2]
  · rintro ⟨r,y,z,t⟩ _
    simp [dropT,liftT]

theorem pos_iff (w : ℕ) : rest w 1 0 = pos w := by
  ext x
  simp only [rest,pos,mem_filter,zero_mul,add_zero]
  exact and_congr_right fun _ => by omega

theorem count_sum (w : ℕ) :
    (∑ _ ∈ cells w, (1:ℤ)) + ∑ _ ∈ pos w,(1:ℤ) = count w := by
  have h0 : R 0 = 1 := rune_zero
  have h := congrArg (pick w 0) width_total
  have hx : pick w 0 NX = (count w:ℤ) := by
    have ha := atN w 0
    rw [h0,mul_one] at ha
    rw [ha]
    simp [count,sheets]
  have hc (a : ℕ) : pick w 0 (G 3 * G 2 * G 2 * G 1 * R a) =
      ∑ _ ∈ face w a 3 2 2 1,(1:ℤ) := by
    simpa only [seq_one,unitZ,one_mul,R] using
      marks (by decide : 0<3) (by decide : 0<2) (by decide : 0<2) (by decide : 0<1)
        w a unitZ unitZ unitZ unitZ
  have ht := hc 0
  rw [h0,mul_one] at ht
  rw [mul_add,mul_one,map_add,ht,hc,hx] at h
  have hd := mapT w 1 0 (fun _ => 1)
  rw [pos_iff] at hd
  exact (congrArg (fun j => (∑ _ ∈ cells w,(1:ℤ)) + j) hd.symm).trans h

theorem slope_sum (w : ℕ) :
    (∑ x ∈ cells w, weight x) + (∑ x ∈ pos w, weight x) + ∑ x ∈ cells w,bias x =
      slope w := by
  have h0 : R 0 = 1 := rune_zero
  have h := congrArg (pick w 0) moment_total
  have hy := atY w 0
  have ha := atA w 0
  have hb := atB w 0
  rw [h0,mul_one] at hy ha hb
  rw [mul_add,mul_one,map_add,map_add,ha,atA,hb,hy] at h
  have hd := mapT w 1 0 weight
  rw [pos_iff] at hd
  have hx : (fun x => weight (dropT 1 0 x)) = weight := by
    funext x
    rcases x with ⟨r,y,z,t⟩
    rfl
  change (∑ x ∈ face w 1 3 2 2 1,weight x)=∑ x ∈ pos w,weight (dropT 1 0 x) at hd
  rw [hd,hx] at h
  exact h

theorem bias_shift (w : ℕ) : (∑ x ∈ pos w,bias x)=∑ x ∈ cells w,bias x := by
  apply sum_subset (filter_subset ..)
  intro x hx hn
  simp only [mem_filter,hx,true_and,not_lt] at hn
  unfold bias
  omega

theorem canceled (w e : ℕ) :
    (∑ x ∈ rest w (e+1) 0, gC (dropT (e+1) 0 x)) +
      ∑ x ∈ rest w (e+2) 1, gD (dropT (e+2) 1 x) = 0 := by
  rw [←mapT,←mapT,←atC,←atD,←map_add]
  have h : R (e+2) = R 1*R (e+1) := by
    rw [←R_add];congr 1;omega
  rw [h,←mul_assoc,←add_mul,cancel_total,zero_mul,map_zero]

end Aster71.Trim
end
end
end UnitCroppedMoments

section UnitCroppedFee
set_option autoImplicit false

section
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1000000
set_option maxRecDepth 10000
namespace Aster71.Trim
open Finset Biv
open scoped Classical
variable {a b c d e i j k l m n r s t u w x y z : ℕ}

def firstVal (m a d : ℕ) (p : Cell) : ℤ :=
  let j := p.2.2.2
  ((m+1-j-(j+2)/3-(m+(p.1+p.2.1+d)-j-a):ℕ):ℤ)

theorem firstVal_eq (ha : 2*w ≤ a) (hm : 4*w ≤ 3*m)
    (hn : b+c+d≤w) (hj : j≤w) :
    firstVal m a d (b,c,s,j) =
      (m:ℤ)+1-j-((j+2)/3:ℕ) - ((m+b+c+d-j-a:ℕ):ℤ) := by
  unfold firstVal
  dsimp only
  omega

theorem firstVal_at (ha : 2*w ≤ a) (hm : 4*w ≤ 3*m)
    (hw : W e z+3*d=w) (h : (b,c,s,j) ∈ hit (W e z) e) :
    firstVal m a d (b,c,s,j) =
      (m:ℤ)+1-j-((j+2)/3:ℕ) - ((m+b+c+d-j-a:ℕ):ℤ) := by
  rw [hit_mem] at h
  unfold raw at h
  exact firstVal_eq ha hm (by omega) (by omega)

def origin (m e : ℕ) : ℤ := (m:ℤ)-1-2*e
def tailA (x e : ℕ) (p : Cell) : ℤ :=
  ((x-(2*e+4*p.1+3*p.2.1+p.2.2.1):ℕ):ℤ)
def tailB (x e : ℕ) (p : Cell) : ℤ :=
  ((x-(2*e+4*p.1+3*p.2.1+p.2.2.1)-2*p.2.2.2:ℕ):ℤ)
def arg (w m a k : ℕ) := w+m-a-2*k-4

def subC (e : ℕ) (p : Cell) : ℤ :=
  if e+1+0*p.1 ≤ p.2.2.2 then gC (dropT (e+1) 0 p) else 0
def subD (e : ℕ) (p : Cell) : ℤ :=
  if e+2+1*p.1 ≤ p.2.2.2 then gD (dropT (e+2) 1 p) else 0

theorem incomeA (ha : 2*w ≤ a) (hm : 4*w ≤ 3*m)
    (hw : W e n+3*d=w) (hp : (r,y,z,u) ∈ cells n) :
    firstVal m a d (left e (r,y,z,u)) + countA e (r,y,z,u) =
      origin m e - weight (r,y,z,u) + bias (r,y,z,u) -
        tailA (arg w m a (d+e)) e (r,y,z,u) := by
  have hh := firstVal_at ha hm hw (mem_filter.mp (valid_left hp e)).1
  rw [cells_mem] at hp
  rw [left,hh]
  simp only [origin,weight,bias,countA,size,hWeight,yWeight,tailA,arg]
  have hr : (3+3*r)/2 + (5*r)/2 = 1+4*r := by omega
  have hr' : (3+3*r)/2 = (1+3*r)/2 + 1 := by omega
  have hy : (5*y+2)/3 = y+(2*y+2)/3 := by omega
  have hj (t : ℕ) : (3*(e+1+r)+2*y+t+2)/3=e+1+r+(2*y+t+2)/3 := by omega
  have h₀ : (3*(e+1+r)+2*y+2)/3=e+1+r+(2*y+2)/3 := by simpa using hj 0
  unfold W at hw
  omega

theorem incomeB' (e m r y u : ℕ) :
    (m:ℤ)+1-(3*(e+1+r)+2*y+(u-(e+1+r)):ℕ) -
      ((3*(e+1+r)+2*y+(u-(e+1+r))+2)/3:ℕ) + ↑(countB e (r,y,z,u)) =
      origin m e - weight (r,y,z,u) - 2*bias (r,y,z,u) - subC e (r,y,z,u) - subD e (r,y,z,u) := by
  simp only [origin,weight,bias,countB,size,hWeight,yWeight,subC,subD,dropT,gC,gD,leftWeight,
    Nat.zero_mul,one_mul,add_zero]
  have hr : (3+3*r)/2 + (5*r)/2 = 1+4*r := by omega
  have hr' : (3+3*r)/2 = (1+3*r)/2 + 1 := by omega
  have hy : (5*y+2)/3 = y+(2*y+2)/3 := by omega
  have hj (t : ℕ) : (3*(e+1+r)+2*y+t+2)/3=e+1+r+(2*y+t+2)/3 := by omega
  rw [hj]
  split_ifs <;> omega

theorem incomeB (ha : 2*w ≤ a) (hm : 4*w ≤ 3*m)
    (hw : W e n+3*d=w) (hp : (r,y,z,u) ∈ pos n) :
    firstVal m a d (right e (r,y,z,u)) + countB e (r,y,z,u) =
      origin m e - weight (r,y,z,u) - 2*bias (r,y,z,u) - subC e (r,y,z,u) - subD e (r,y,z,u) -
        tailB (arg w m a (d+e)) e (r,y,z,u) := by
  have hh := firstVal_at ha hm hw (mem_filter.mp (valid_right hp e)).1
  simp only [pos,mem_filter,cells_mem] at hp
  rw [right,hh,sub_add_eq_add_sub, incomeB']
  unfold W at hw
  simp only [tailB,arg]
  omega

end Aster71.Trim
end

section
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 800000
set_option maxRecDepth 14000
namespace Aster71.Trim
open Finset Biv
open scoped Classical
variable {a b c d e i j k l m n r s t u w x y z : ℕ}

theorem rem_sum (n e : ℕ) :
    (∑ x ∈ pos n, subC e x) + (∑ x ∈ pos n, subD e x) = 0 := by
  have he (a b : ℕ) (ha : 0<a) :
      rest n a b = (pos n).filter fun x => a+b*x.1 ≤ x.2.2.2 := by
    ext x
    simp only [rest,pos,mem_filter]
    constructor
    · rintro ⟨h,g⟩
      exact ⟨⟨h,by omega⟩,g⟩
    · exact fun h => ⟨h.1.1,h.2⟩
  have h := canceled n e
  rw [he _ _ (by omega),he _ _ (by omega),sum_filter,sum_filter] at h
  exact h

def tails (n e v : ℕ) :=
  (∑ x ∈ cells n,tailA v e x) + ∑ x ∈ pos n,tailB v e x

theorem incomes (ha : 2*w ≤ a) (hm : 4*w ≤ 3*m) (hw : W e n+3*d=w) :
    (∑ x ∈ hit (W e n) e, firstVal m a d x) +
      ↑(∑ x ∈ lines (W e n), extra (cut x.1 x.2.1 x.2.2 e) e (W e n)) =
        origin m e * count n - slope n - tails n e (arg w m a (d+e)) := by
  rw [extra_split,W, split_hit,Nat.cast_add,Nat.cast_sum,Nat.cast_sum,add_add_add_comm,
    ←sum_add_distrib,←sum_add_distrib]
  have h₁ (p : Cell) (hp : p ∈ cells n) :
      firstVal m a d (left e p)+countA e p =
        origin m e - weight p + bias p - tailA (arg w m a (d+e)) e p := by
    rcases p with ⟨r,y,z,u⟩
    exact incomeA ha hm hw hp
  have h₂ (p : Cell) (hp : p ∈ pos n) :
      firstVal m a d (right e p)+countB e p =
        origin m e - weight p - 2*bias p - subC e p - subD e p -
          tailB (arg w m a (d+e)) e p := by
    rcases p with ⟨r,y,z,u⟩
    exact incomeB ha hm hw hp
  rw [sum_congr rfl h₁,sum_congr rfl h₂,←count_sum,←slope_sum,tails,mul_add]
  simp only [sum_add_distrib,sum_sub_distrib,←mul_sum,bias_shift]
  simp only [sum_const,nsmul_eq_mul,mul_one]
  linear_combination -rem_sum n e

def ink (A : Line) (e m a d j : ℕ) := first (cut A.1 A.2.1 A.2.2 e)
  (raw A.1 A.2.1 A.2.2) m a (A.1+A.2.1+d) j

theorem hit_sum (w m a d e : ℕ) :
    ((∑ p ∈ lines w, ∑ j ∈ range (w+1), ink p e m a d j : ℕ) : ℤ) =
      ∑ p ∈ hit w e, firstVal m a d p := by
  let S := ((lines w) ×ˢ (range (w+1))).filter fun x =>
    cut x.1.1 x.1.2.1 x.1.2.2 e < x.2 ∧ x.2 ≤ raw x.1.1 x.1.2.1 x.1.2.2
  have h : (∑ p ∈ hit w e,firstVal m a d p) =
      ∑ x ∈ S,firstVal m a d (x.1.1,x.1.2.1,x.1.2.2,x.2) := by
    refine sum_nbij' (fun x => ((x.1,x.2.1,x.2.2.1),x.2.2.2))
      (fun x => (x.1.1,x.1.2.1,x.1.2.2,x.2)) ?_ ?_ (fun _ _=>rfl) (fun _ _=>rfl) (fun _ _=>rfl)
    · rintro ⟨b,c,s,j⟩ h
      rw [hit_mem] at h
      simp only [S,mem_filter,mem_product,lines_mem,mem_range]
      exact ⟨⟨h.1,by have hx := h.2.2;unfold raw at hx;omega⟩,h.2⟩
    · rintro ⟨⟨b,c,s⟩,j⟩ h
      simp only [S,mem_filter,mem_product,lines_mem,mem_range] at h
      exact hit_mem.mpr ⟨h.1.1,h.2⟩
  rw [h]
  simp only [S,sum_filter,sum_product,Nat.cast_sum,ink,first,firstVal]
  refine sum_congr rfl fun p _ => sum_congr rfl fun j _ => ?_
  split <;> simp

end Aster71.Trim
end

section
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 900000
set_option maxRecDepth 12000
namespace Aster71.Trim
open Finset Biv Contact
open scoped Classical
variable {a b c d e i j k l m n r s t u w x y z : ℕ}

/-! Move between the row count in Contact and the cells of a single face. -/
theorem lines_eq (w : ℕ) (f : ℕ → ℕ → ℕ) :
    ∑ p ∈ lines w, f p.1 p.2.1 =
    ∑ c ∈ range (w/2+1), ∑ b ∈ range (w-2*c+1), f b c := by
  rw [sum_sigma']
  refine sum_nbij' (fun x => ⟨x.2.1,x.1⟩)
    (fun x => (x.2,x.1,w-2*x.1-x.2)) ?_ ?_ ?_ ?_ (fun _ _ => rfl)
  · rintro ⟨b,c,s⟩ h
    rw [lines_mem] at h
    simp only [mem_sigma,mem_range]
    omega
  · rintro ⟨c,b⟩ h
    simp only [mem_sigma,mem_range] at h
    simp only [lines_mem]; omega
  · rintro ⟨b,c,s⟩ h
    rw [lines_mem] at h
    simp only [Prod.mk.injEq,true_and]; omega
  · rintro ⟨c,b⟩ _
    rfl

def layerCost (a w k m d : ℕ) :=
  ∑ p ∈ lines (w-3*d), ∑ i ∈ range (a+1-(p.1+p.2.1+d)), Tickets.fee w k m i p.1 p.2.1 d

theorem sum_layers (hk : k ≤ w/3) (a m : ℕ) :
    cost a w k m = ∑ d ∈ range (k+1),layerCost a w k m d := by
  let f := fun b c d => ∑ i ∈ range (a+1-(b+c+d)),Tickets.fee w k m i b c d
  have hf : Contact.rows w k f = cost a w k m := Contact.rows_eq fun _ _ _ _ _ => rfl
  rw [←hf]
  simp only [Contact.rows,loop_eq,←sum_filter]
  have hh : (range (w/3+1)).filter (fun d => d≤k)=range (k+1) := by
    ext x
    rw [mem_filter,mem_range,mem_range];omega
  rw [hh]
  refine sum_congr rfl fun d _ => ?_
  exact (lines_eq (w-3*d) (fun b c => f b c d)).symm

theorem full_layers (a w m : ℕ) :
    cost a w w m = ∑ d ∈ range (w/3+1),layerCost a w w m d := by
  let f := fun b c d => ∑ i ∈ range (a+1-(b+c+d)),Tickets.fee w w m i b c d
  have hf : Contact.rows w w f = cost a w w m := Contact.rows_eq fun _ _ _ _ _ => rfl
  rw [←hf]
  simp only [Contact.rows,loop_eq]
  refine sum_congr rfl fun d hd => ?_
  rw [mem_range] at hd
  rw [ite_eq_left (by omega)]
  exact (lines_eq (w-3*d) (fun b c => f b c d)).symm

theorem layer_step (ha : 2*w ≤ a) (hm : 4*w ≤ 3*m) (ht : 3*w ≤ 2*m+k)
    (hw : 3*k+n+3=w) (hd : d≤k) :
    (layerCost a w k m d:ℤ) = layerCost a w w m d +
      (origin m (k-d) * count n - slope n - tails n (k-d) (arg w m a k)) := by
  have he : W (k-d) n = w-3*d := by unfold W; omega
  have hp : layerCost a w k m d = layerCost a w w m d +
      (∑ p ∈ lines (W (k-d) n),∑ j ∈ range (w+1),ink p (k-d) m a d j) +
      (∑ p ∈ lines (W (k-d) n),extra (cut p.1 p.2.1 p.2.2 (k-d)) (k-d) w) := by
    unfold layerCost
    rw [he,←sum_add_distrib,←sum_add_distrib]
    refine sum_congr rfl ?_
    rintro ⟨b,c,s⟩ h
    rw [lines_mem] at h
    exact row (by omega : b+2*c+3*d+s=w) ha hm ht hd
  rw [hp,Nat.cast_add,Nat.cast_add,add_assoc]
  have h := incomes ha hm (show W (k-d) n + 3*d=w by omega)
  rw [Nat.add_sub_of_le hd] at h
  rw [←h,←hit_sum]
  have hg : W (k-d) n ≤ w := by omega
  have eqi (p : Line) (hx : p ∈ lines (W (k-d) n)) :
      (∑ j ∈ range (w+1),ink p (k-d) m a d j) =
      ∑ j ∈ range (W (k-d) n+1),ink p (k-d) m a d j := by
    rcases p with ⟨b,c,s⟩
    rw [lines_mem] at hx
    symm
    apply sum_subset (range_mono (by omega))
    intro j _ hj
    rw [mem_range] at hj
    simp only [ink,first,raw]
    exact ite_eq_right (by omega)
  have eqx (p : Line) (hx : p ∈ lines (W (k-d) n)) :
      extra (cut p.1 p.2.1 p.2.2 (k-d)) (k-d) w =
      extra (cut p.1 p.2.1 p.2.2 (k-d)) (k-d) (W (k-d) n) := by
    rcases p with ⟨b,c,s⟩
    rw [lines_mem] at hx
    have hu : cut b c s (k-d) ≤ W (k-d) n := by unfold cut Tickets.limit;omega
    simp only [extra]
    symm
    refine sum_subset_zero_on_sdiff (range_mono (by omega)) ?_ ?_
    · intro i hi
      have hi' := (mem_sdiff.mp hi).2
      rw [mem_range] at hi'
      refine sum_eq_zero fun j _ => ?_
      split <;> omega
    · intro i _
      apply sum_subset (range_mono (by omega))
      intro j _ hj
      rw [mem_range] at hj
      split <;> omega
  rw [sum_congr rfl eqi,sum_congr rfl eqx]

end Aster71.Trim
end

section
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 800000
set_option maxRecDepth 12000
namespace Aster71.Trim
open Finset Biv Contact
open scoped Classical
variable {a b c d e i j k l m n r s t u w x y z : ℕ}

theorem rest_layer (hw : 3*k+n+3=w) (ha : k<a) (hd : d≤n/3) (m : ℕ) :
    layerCost a w w m (k+1+d) = layerCost (a-k-1) n n m d := by
  unfold layerCost
  rw [show w-3*(k+1+d)=n-3*d by omega]
  refine sum_congr rfl ?_
  rintro ⟨b,c,s⟩ h
  rw [lines_mem] at h
  dsimp only
  rw [show a+1-(b+c+(k+1+d))=a-k-1+1-(b+c+d) by omega]
  refine sum_congr rfl fun i _ => ?_
  rw [Tickets.fee,Tickets.fee,Tickets.unbounded (show b+2*c+3*(k+1+d)≤w by omega),
    Tickets.unbounded (show b+2*c+3*d≤n by omega)]
  unfold Koala73.Pivot7101.gap
  rw [show w-(b+2*c+3*(k+1+d))=n-(b+2*c+3*d) by omega]

theorem full_split (hw : 3*k+n+3=w) (ha : k<a) (m : ℕ) :
    cost a w w m = (∑ d ∈ range (k+1),layerCost a w w m d) + cost (a-k-1) n n m := by
  rw [full_layers,full_layers,show w/3+1=(k+1)+(n/3+1) by omega,sum_range_add]
  exact congrArg (_ + ·) (sum_congr rfl fun d h => rest_layer hw ha
    (Nat.le_of_lt_succ (mem_range.mp h)) m)

def triangle (n : ℕ) : Finset Line :=
  let a := range (n+1)
  (a ×ˢ a ×ˢ a).filter fun p => 3*p.1+2*p.2.1+2*p.2.2≤n

theorem triangle_mem : (r,y,z) ∈ triangle n ↔ 3*r+2*y+2*z≤n := by
  simp only [triangle,mem_filter,mem_product,mem_range]
  omega

theorem cells_eq (w : ℕ) (f : Cell → ℤ) :
    ∑ p ∈ cells w,f p =
    ∑ p ∈ triangle w,f (p.1,p.2.1,p.2.2,w-(3*p.1+2*p.2.1+2*p.2.2)) := by
  refine sum_nbij' (fun x => (x.1,x.2.1,x.2.2.1))
    (fun x => (x.1,x.2.1,x.2.2,w-(3*x.1+2*x.2.1+2*x.2.2))) ?_ ?_ ?_ ?_ ?_
  · rintro ⟨r,y,z,u⟩ h
    rw [cells_mem] at h
    simp only [triangle_mem]; omega
  · rintro ⟨r,y,z⟩ h
    rw [triangle_mem] at h
    simp only [cells_mem]; omega
  · rintro ⟨r,y,z,u⟩ h
    rw [cells_mem] at h
    simp only [Prod.mk.injEq,true_and]; omega
  · rintro ⟨r,y,z⟩ _; rfl
  · rintro ⟨r,y,z,u⟩ h
    rw [cells_mem] at h
    simp only [show w-(3*r+2*y+2*z)=u by omega]

theorem tails_eq (n k x : ℕ) :
    ∑ e ∈ range (k+1),tails n e x = (correction n k x:ℤ) := by
  rw [correction,Nat.cast_sum]
  refine sum_congr rfl fun e _ => ?_
  rw [tails,pos,sum_filter,←sum_add_distrib,cells_eq]
  simp only [triangle,sum_filter,sum_product,Nat.cast_sum]
  refine sum_congr rfl fun r _ => sum_congr rfl fun y _ => sum_congr rfl fun z _ => ?_
  simp only [tailA,tailB]
  split_ifs <;> omega

theorem origin_sum (m k : ℕ) :
    (∑ e ∈ range (k+1),origin m e) = (k+1:ℤ)*((m:ℤ)-(k+1)) := by
  induction k with
  | zero => simp [origin]
  | succ k ih =>
    rw [sum_range_succ,ih,origin]
    push_cast
    ring

theorem gains (m k n x : ℕ) :
    (∑ d ∈ range (k+1), (origin m (k-d)*count n-slope n-tails n (k-d) x)) =
    (k+1:ℤ)*(((m:ℤ)-(k+1))*count n-slope n)-correction n k x := by
  have hh := sum_range_reflect (fun e => origin m e*count n-slope n-tails n e x) (k+1)
  simp only [Nat.add_sub_cancel] at hh
  rw [hh,sum_sub_distrib,sum_sub_distrib,←sum_mul,origin_sum,sum_const,nsmul_eq_mul,
      card_range,tails_eq]
  push_cast
  ring

noncomputable def middle (a w k m n : ℕ) : ℤ :=
  (cost a w w m:ℤ)-cost (a-k-1) n n m+(k+1:ℤ)*(((m:ℤ)-(k+1))*count n-slope n)

theorem cost_formula (ha : 2*w ≤ a) (hm : 4*w ≤ 3*m) (ht : 3*w ≤ 2*m+k)
    (hw : 3*k+n+3=w) :
    (cost a w k m:ℤ) = middle a w k m n - correction n k (arg w m a k) := by
  rw [sum_layers (by omega : k≤w/3),Nat.cast_sum]
  have hh (d : ℕ) (hd : d ∈ range (k+1)) := layer_step ha hm ht hw
    (Nat.le_of_lt_succ (mem_range.mp hd))
  rw [sum_congr rfl hh,sum_add_distrib,gains,middle,full_split hw (by omega : k<a),
    Nat.cast_add,Nat.cast_sum]
  ring

end Aster71.Trim
end

set_option autoImplicit false

section
set_option linter.unusedSectionVars false
set_option maxHeartbeats 800000
set_option maxRecDepth 12000
namespace Aster71.Trim
open Finset Biv Contact
open scoped Classical
variable {a b c d e i j k l m n r s t u w x y z : ℕ}

theorem count_eq (w : ℕ) : count w = momentN 0 w := by
  rw [←moment_eq (by decide)]
  simp [count]

theorem total_deg (w : ℕ) :
    (∑ x ∈ sheets w,(prefixDegree x:ℤ)) = momentN 1 w := by
  rw [←moment_eq (by decide)]
  simp only [pow_one,Nat.cast_sum]

theorem slope_eq (w : ℕ) :
    slope w = (w:ℤ)*count w - momentN 1 w := by
  have hh : (∑ x ∈ sheets w,(x.1:ℤ)) = ∑ x ∈ sheets w,(x.2.2.2:ℤ) := by
    let sw : Cell → Cell := fun (b,c,d,s) => (s,c,d,b)
    have h : ∀ x ∈ sheets w, sw x ∈ sheets w := by
      rintro ⟨b,c,d,s⟩ hx
      rw [sheet_mem] at hx
      rw [show sw (b,c,d,s)=(s,c,d,b) by rfl,sheet_mem]
      omega
    refine sum_nbij' sw sw h h ?_ ?_ ?_ <;> rintro ⟨b,c,d,s⟩ _ <;> rfl
  have hm : (w:ℤ)*count w = ∑ _ ∈ sheets w,(w:ℤ) := by
    rw [sum_const,nsmul_eq_mul,mul_comm]; rfl
  rw [eq_sub_iff_add_eq,←total_deg,hm,slope]
  have hz := sub_eq_zero.mpr hh
  rw [←sum_sub_distrib] at hz
  conv_rhs => rw [←add_zero (∑ _ ∈ sheets w,(w:ℤ)),←hz]
  rw [←sum_add_distrib,←sum_add_distrib]
  refine sum_congr rfl ?_
  rintro ⟨b,c,d,s⟩ hx
  rw [sheet_mem] at hx
  simp only [degMark,prefixDegree]
  omega

theorem r_eq (w : ℕ) :
    (∑ x ∈ cells w,(x.1:ℤ)) + ∑ x ∈ pos w,(x.1:ℤ) =
      slope w - momentN 1 w := by
  have hm : M 3*G 2*G 2*G 1*(1+R 1) = G 1*G 2*M 3*G 1 := by
    rw [oneTwo]; ring
  have h0 : R 0 = 1 := rune_zero
  have hc (a : ℕ) : pick w 0 (M 3 * G 2 * G 2 * G 1 * R a) =
      ∑ x ∈ face w a 3 2 2 1, (x.1:ℤ) := by
    simpa only [seq_one,seq_nat (by decide : 0<3),natZ,unitZ,mul_one,R] using
      marks (by decide : 0<3) (by decide : 0<2) (by decide : 0<2) (by decide : 0<1)
        w a natZ unitZ unitZ unitZ
  have hd : pick w 0 (G 1*G 2*M 3*G 1*R 0) = ∑ x ∈ sheets w,(x.2.2.1:ℤ) := by
    simpa only [seq_one,seq_nat (by decide : 0<3),natZ,unitZ,one_mul,mul_one,R,sheets] using
      marks (by decide : 0<1) (by decide : 0<2) (by decide : 0<3) (by decide : 0<1)
        w 0 unitZ unitZ natZ unitZ
  have h := congrArg (pick w 0) hm
  have ht := hc 0
  rw [h0,mul_one] at ht hd
  rw [mul_add,mul_one,map_add,ht,hc,hd] at h
  have hx := mapT w 1 0 (fun x => (x.1:ℤ))
  rw [pos_iff] at hx
  rw [hx] at h
  refine h.trans ?_
  rw [slope,←total_deg,←sum_sub_distrib]
  refine sum_congr rfl fun x _ => ?_
  simp only [prefixDegree,degMark]
  omega

end Aster71.Trim
end

section
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 800000
set_option maxRecDepth 12000
namespace Aster71.Trim
open Finset Biv Contact
open scoped Classical
variable {a b c d e i j k l m n r s t u w x y z : ℕ}

def skew (x : Cell) : ℤ := (x.2.2.1:ℤ)-x.2.1
def flipYZ : Cell → Cell := fun (r,y,z,u) => (r,z,y,u)

theorem skew_sum {S : Finset Cell} (h : ∀ x ∈ S, flipYZ x ∈ S) :
    ∑ x ∈ S,skew x = 0 := by
  have hh : (∑ x ∈ S,(x.2.2.1:ℤ)) = ∑ x ∈ S,(x.2.1:ℤ) := by
    refine sum_nbij' flipYZ flipYZ h h ?_ ?_ ?_ <;> rintro ⟨r,y,z,u⟩ _ <;> rfl
  unfold skew
  rw [sum_sub_distrib,hh,sub_self]

theorem flip_cell (n : ℕ) : ∀ x ∈ cells n,flipYZ x ∈ cells n := by
  rintro ⟨r,y,z,u⟩ hx
  rw [cells_mem] at hx
  rw [flipYZ,cells_mem]
  omega

theorem flip_pos (n : ℕ) : ∀ x ∈ pos n,flipYZ x ∈ pos n := by
  rintro ⟨r,y,z,u⟩ hx
  rw [pos,mem_filter] at hx ⊢
  exact ⟨flip_cell n _ hx.1,hx.2⟩

theorem tails_high (hh : 2*e+2*n≤x) :
    tails n e x = ((x:ℤ)-2*e-n)*count n - (slope n - momentN 1 n) := by
  let L := (x:ℤ)-2*e-n
  have ha : (∑ p ∈ cells n,tailA x e p) =
      L*(∑ _ ∈ cells n,(1:ℤ)) - ∑ p ∈ cells n,(p.1:ℤ) +
      (∑ p ∈ cells n,skew p) + ∑ p ∈ cells n,bias p := by
    rw [mul_sum,←sum_sub_distrib,←sum_add_distrib,←sum_add_distrib]
    refine sum_congr rfl ?_
    rintro ⟨r,y,z,u⟩ hp
    rw [cells_mem] at hp
    simp only [mul_one,L,tailA,skew,bias]
    omega
  have hb : (∑ p ∈ pos n,tailB x e p) =
      L*(∑ _ ∈ pos n,(1:ℤ)) - ∑ p ∈ pos n,(p.1:ℤ) +
      (∑ p ∈ pos n,skew p) - ∑ p ∈ pos n,bias p := by
    rw [mul_sum,←sum_sub_distrib,←sum_add_distrib,←sum_sub_distrib]
    refine sum_congr rfl ?_
    rintro ⟨r,y,z,u⟩ hp
    rw [pos,mem_filter,cells_mem] at hp
    simp only [mul_one,L,tailB,skew,bias]
    omega
  rw [tails,ha,hb,bias_shift,skew_sum (flip_cell _),skew_sum (flip_pos _),←r_eq,←count_sum]
  unfold L
  ring

theorem correction_high (hh : 2*k+2*n≤x) :
    (correction n k x:ℤ) =
      (k+1:ℤ)*(((x:ℤ)-k-n)*count n - (slope n - momentN 1 n)) := by
  rw [←tails_eq]
  have he (e : ℕ) (he : e ∈ range (k+1)) :
      tails n e x = origin (x+1) e*count n-((n:ℤ)*count n+slope n-momentN 1 n) := by
    rw [tails_high (by rw [mem_range] at he;omega),origin]
    push_cast
    ring
  rw [sum_congr rfl he,sum_sub_distrib,←sum_mul,origin_sum,sum_const,card_range,nsmul_eq_mul]
  push_cast
  ring

end Aster71.Trim
end

section
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 800000
set_option maxRecDepth 12000
namespace Aster71.Trim
open Finset Biv Contact
open scoped Classical
variable {a b c d e i j k l m n r s t u w x y z : ℕ}

noncomputable def add3 (k : ℕ) (p : Shape) : Shape := p + Finsupp.single 3 k
noncomputable def sub3 (k : ℕ) (p : Shape) : Shape := p - Finsupp.single 3 k

theorem slot3 (p : Shape) (k : ℕ) : add3 k p 3 = p 3 + k := by
  simp [add3]

theorem add3_degree (p : Shape) (k : ℕ) : (add3 k p).degree = p.degree + k := by
  simp [add3,Finsupp.degree_single]

theorem add3_order (p : Shape) (k : ℕ) : ord (add3 k p) = ord p + 3*k := by
  rw [ord_eq,ord_eq,slot3]
  simp only [add3,Finsupp.add_apply,Finsupp.single_apply]
  norm_num
  omega

theorem sub3_add3 (p : Shape) (k : ℕ) : sub3 k (add3 k p) = p := by
  exact add_tsub_cancel_right _ _

theorem add3_sub3 (p : Shape) (h : k ≤ p 3) : add3 k (sub3 k p) = p := by
  apply tsub_add_cancel_of_le
  intro j
  by_cases hj : j=3
  · subst j
    simpa using h
  · simp [Ne.symm hj]

theorem entries_split (hw : 3*k+n+3=w) (ha : k<a) {M : Type} [AddCommMonoid M]
    (f : Shape → M) :
    ∑ p ∈ Contact.entries a w w,f p = ∑ p ∈ Contact.entries a w k,f p +
      ∑ p ∈ Contact.entries (a-k-1) n n,f (add3 (k+1) p) := by
  have he : (Contact.entries a w w).filter (fun p => p 3 ≤ k) = Contact.entries a w k := by
    ext p
    simp only [mem_filter,entry]
    omega
  rw [←sum_filter_add_sum_filter_not (Contact.entries a w w) (fun p => p 3 ≤ k),he]
  congr 1
  symm
  have hd (p : Shape) (hp : p ∈ (Contact.entries a w w).filter fun p => ¬ p 3 ≤ k) :
      add3 (k+1) (sub3 (k+1) p)=p := add3_sub3 p (by have := (mem_filter.mp hp).2;omega)
  refine sum_nbij' (add3 (k+1)) (sub3 (k+1)) ?_ ?_ (fun _ _ => sub3_add3 ..) hd ?_
  · intro p hp
    simp only [mem_filter,entry,slot3,add3_degree,add3_order] at hp ⊢
    omega
  · intro p hp
    have h := hd p hp
    have ho := add3_order (sub3 (k+1) p) (k+1)
    have he := add3_degree (sub3 (k+1) p) (k+1)
    rw [h] at ho he
    rw [entry]
    rw [mem_filter,entry] at hp
    have hv := ord_eq (sub3 (k+1) p)
    omega
  · intro p _
    rfl

end Aster71.Trim
end

section
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 800000
set_option maxRecDepth 12000
namespace Aster71.Trim
open Finset Biv Contact
open scoped Classical
variable {a b c d e i j k l m n r s t u w x y z : ℕ}

theorem size_int (ha : w≤a) :
    (sizeBox a w:ℤ) = ((a:ℤ)+1)*count w - momentN 1 w := by
  have hh : sizeBox a w+momentN 1 w=(a+1)*count w := by
    rw [size_sheet,←moment_eq (by decide)]
    have he : (a+1)*count w = ∑ _ ∈ sheets w,(a+1) := by
      rw [sum_const,smul_eq_mul,mul_comm]; rfl
    rw [he,←sum_add_distrib]
    refine sum_congr rfl fun p hp => ?_
    have := (prefix_le hp).trans ha
    rw [pow_one]
    omega
  rw [eq_sub_iff_add_eq]
  exact_mod_cast hh

theorem cost_high (ha : 2*w≤a) (hw : 3*k+n+3=w) (hm : m=a+2*w) :
    (cost a w k m:ℤ) = (cost a w w m:ℤ)-cost (a-k-1) n n m +
      (k+1:ℤ)*sizeBox (a-k-1) n := by
  have he : (arg w m a k:ℤ)-k-n = (m:ℤ)-a-1 := by
    unfold arg;omega
  rw [cost_formula ha (by omega) (by omega) hw,middle,
    correction_high (by unfold arg;omega),he,size_int (by omega : n≤a-k-1)]
  rw [show ((a-k-1:ℕ):ℤ)=(a:ℤ)-k-1 by omega]
  ring

theorem columns_high (ha : 2*w≤a) (hw : 3*k+n+3=w) (hd : d*a≤m) :
    (columns a w k d m:ℤ) = (columns a w w d m:ℤ) - columns (a-k-1) n n d m +
      d*(k+1:ℤ)*sizeBox (a-k-1) n := by
  have ht : columns a w w d m + d*(k+1)*sizeBox (a-k-1) n =
      columns a w k d m + columns (a-k-1) n n d m := by
    have hs : d*(k+1)*sizeBox (a-k-1) n =
        ∑ _ ∈ Contact.entries (a-k-1) n n,d*(k+1) := by
      rw [sum_const,smul_eq_mul,mul_comm];rfl
    unfold columns
    rw [entries_split hw (by omega),hs,add_assoc,←sum_add_distrib]
    congr 1
    refine sum_congr rfl fun p hp => ?_
    have hb := (entry.mp hp).1
    have hc := (Nat.mul_le_mul_left d (show p.degree + (k+1)≤a by omega)).trans hd
    rw [add3_degree,Nat.mul_add]
    rw [Nat.mul_add] at hc
    omega
  have ht' := congrArg (Nat.cast : ℕ → ℤ) ht
  push_cast at ht'
  omega

theorem balance (ha : 2*w≤a) (hw : 3*k+n+3=w) (hm : m=a+2*w)
    (hf : costFast a w m = m*massFast a w-1*degFast a w)
    (ht : costFast (a-k-1) n m = m*massFast (a-k-1) n-1*degFast (a-k-1) n) :
    cost a w k m ≤ columns a w k 1 m := by
  apply Int.ofNat_le.mp
  rw [cost_high ha hw hm,columns_high ha hw (by omega),
    cost_fast (by omega : w≤a),cost_fast (by omega : n≤a-k-1),hf,ht,
    linear_fast (by omega : w≤a) (by omega),linear_fast (by omega : n≤a-k-1) (by omega)]
  simp only [Nat.cast_one,one_mul]
  exact le_rfl

end Aster71.Trim
end

section
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 800000
set_option maxRecDepth 12000
namespace Aster71.Trim
open Finset Biv Contact
open scoped Classical
variable {a b c d e i j k l m n r s t u w x y z : ℕ}


def price (a w k m : ℕ) : ℤ :=
  let K := k+1
  let n := w-3*K
  (costFast a w m:ℤ) - costFast (a-K) n m +
    K*(((m:ℤ)-K)*momentN 0 n-((n:ℤ)*momentN 0 n-momentN 1 n))

noncomputable def errorFix (a w k m : ℕ) := correction (w-3*(k+1)) k (arg w m a k)

theorem price_eq (ha : 2*w≤a) (hw : 3*(k+1)≤w) (hm : 4*w≤3*m) (ht : 3*w≤2*m+k) :
    (cost a w k m:ℤ) = price a w k m - errorFix a w k m := by
  rw [cost_formula ha hm ht (n:=w-3*(k+1)) (by omega),middle,price,errorFix,
    cost_fast (by omega : w≤a),cost_fast (by omega : w-3*(k+1)≤a-k-1),slope_eq,count_eq]
  simp only [Nat.sub_sub,Nat.cast_add,Nat.cast_one]

def charge (a w k m : ℕ) := error (arg w m a k)

theorem bracket (ha : 2*w≤a) (hw : 3*(k+1)≤w) (hm : 4*w≤3*m) (ht : 3*w≤2*m+k) :
    price a w k m - charge a w k m ≤ (cost a w k m:ℤ) ∧
    (cost a w k m:ℤ) ≤ price a w k m := by
  rw [price_eq ha hw hm ht,charge,errorFix]
  have := correction_le (w-3*(k+1)) k (arg w m a k)
  omega

def pass (a w k m : ℕ) : Bool := decide (2*w≤a ∧ 3*(k+1)≤w ∧ 4*w≤3*m ∧ 3*w≤2*m+k)

def testFee (a w k b m e δ j : ℕ) : Bool :=
  let v := m-e*j
  let z := m-(e+1)*j
  pass a w k v && pass (a-b) (w-6) (k-2) z &&
    decide (price a w k v + charge (a-b) (w-6) (k-2) z ≤
      (δ:ℤ) + price (a-b) (w-6) (k-2) z)

theorem checked_price (h : pass a w k m = true) :
    price a w k m - charge a w k m ≤ (cost a w k m:ℤ) ∧
    (cost a w k m:ℤ) ≤ price a w k m := by
  rw [pass,decide_eq_true_eq] at h
  exact bracket h.1 h.2.1 h.2.2.1 h.2.2.2

theorem checked_fee {δ : ℕ} (h : testFee a w k b m e δ j = true) :
    cost a w k (m-e*j) ≤ δ + cost (a-b) (w-6) (k-2) (m-(e+1)*j) := by
  simp only [testFee,Bool.and_eq_true,decide_eq_true_eq] at h
  have := (checked_price h.1.1).2
  have := (checked_price h.1.2).1
  omega

end Aster71.Trim
end
end UnitCroppedFee

section UnitCroppedDifference
/-! Compare two correction terms before taking an upper bound. -/
set_option autoImplicit false
set_option maxHeartbeats 1500000

namespace Aster71.Trim
open Finset Biv Contact
variable {n k x y r R K a b w v z j d : ℕ}

def pulse (x : ℕ) := if x=0 then 0 else 1

theorem series_pulse (n k x : ℕ) :
    576*series 2 k (series 4 n (series 3 n (series 1 n pulse))) x ≤ (x+10)^4 := by
  have h₀ : pulse 0 = 0 := rfl
  have h₁ (x : ℕ) : 1 * series 1 n pulse x ≤ (x+1)^1 := by
    simpa using series_est (p:=1) (n:=0) (s:=0) (c:=1) (f:=pulse) h₀
      (fun i => by simp [pulse]; split <;> decide) (fun t => by simp) n x
  have h₂ (x : ℕ) : 6 * series 3 n (series 1 n pulse) x ≤ (x+4)^2 := by
    simpa only [Nat.add_assoc] using series_est (p:=3) (series_zero h₀ 1 n) h₁
      (fun t => by ring_nf; omega) n x
  have h₃ (x : ℕ) : 72 * series 4 n (series 3 n (series 1 n pulse)) x ≤ (x+8)^3 := by
    simpa only [Nat.add_assoc] using series_est (p:=4) (series_zero (series_zero h₀ 1 n) 3 n) h₂
      (fun t => by ring_nf; omega) n x
  simpa only [Nat.add_assoc] using series_est (p:=2)
    (series_zero (series_zero (series_zero h₀ 1 n) 3 n) 4 n) h₃
    (fun t => by ring_nf; omega) k x

def cellLoss (R x e p q z : ℕ) :=
  let u := R-(3*p+2*q+2*z)
  let h := x-(2*e+4*p+3*q+z)
  if 3*p+2*q+2*z ≤ R then h+(if 0 < u then h-2*u else 0) else 0

theorem one_cell (hr : r ≤ R) (hd : y+2*(R-r) ≤ x+d) (e p q z : ℕ) :
    cellLoss r y e p q z ≤ cellLoss R x e p q z +
      2*d*pulse (y-2*e-4*p-3*q-1*z) := by
  by_cases hh : y-2*e-4*p-3*q-1*z = 0
  · rw [hh,show pulse 0=0 from rfl]
    simp only [cellLoss,mul_zero,add_zero]
    split_ifs <;> omega
  rw [show pulse (y-2*e-4*p-3*q-1*z) = 1 by simp only [pulse,if_neg hh],mul_one]
  simp only [cellLoss]
  split_ifs <;> omega

private theorem sum_extend {f g : ℕ → ℕ} (hr : r ≤ R)
    (h : ∀ i, f i ≤ g i) : ∑ i ∈ range (r+1), f i ≤ ∑ i ∈ range (R+1), g i := by
  refine (sum_le_sum (s:=range (r+1)) (fun i _ => h i)).trans ?_
  exact sum_le_sum_of_subset_of_nonneg (range_mono (by omega)) (by intros; omega)

theorem compare_loss (hr : r ≤ R) (hk : k ≤ K) (hd : y+2*(R-r) ≤ x+d) :
    correction r k y ≤ correction R K x + d*(y+10)^4/288 := by
  have h : correction r k y ≤ correction R K x +
      2*d*series 2 (K+1) (series 4 (R+1) (series 3 (R+1) (series 1 (R+1) pulse))) y := by
    change (∑ e ∈ range (k+1), ∑ p ∈ range (r+1), ∑ q ∈ range (r+1),
      ∑ z ∈ range (r+1), cellLoss r y e p q z) ≤
      (∑ e ∈ range (K+1), ∑ p ∈ range (R+1), ∑ q ∈ range (R+1),
      ∑ z ∈ range (R+1), cellLoss R x e p q z) + _
    simp only [series,mul_sum,← sum_add_distrib]
    exact sum_extend hk fun e => sum_extend hr fun p =>
      sum_extend hr fun q => sum_extend hr fun z => one_cell hr hd e p q z
  apply h.trans
  apply Nat.add_le_add_left
  rw [Nat.le_div_iff_mul_le (by decide)]
  apply le_trans _ (Nat.mul_le_mul_left d (series_pulse (R+1) (K+1) y))
  exact le_of_eq (by ring)

def changeFee (R r x y : ℕ) :=
  if y = 0 then 0 else min (error y) ((y + 2*(R-r)-x)*(y+10)^4/288)

theorem change_bound (hr : r ≤ R) (hk : k ≤ K) :
    correction r k y ≤ correction R K x + changeFee R r x y := by
  unfold changeFee
  split
  · subst y
    simp [correction]
  have h := compare_loss (x:=x) (y:=y) (d:=y+2*(R-r)-x) hr hk (by omega)
  have := correction_le r k y
  omega

def testStep (a w k b u m e δ j : ℕ) : Bool :=
  let v := m-e*j
  let z := m-(e+1)*j
  pass a w k v && pass (a-b) (w-u) (k-2) z && decide (
    w-u-3*(k-2+1) ≤ w-3*(k+1) ∧
    price a w k v + (changeFee (w-3*(k+1)) (w-u-3*(k-2+1))
      (arg w v a k) (arg (w-u) z (a-b) (k-2)) : ℤ) ≤ (δ:ℤ) + price (a-b) (w-u) (k-2) z)

theorem checked_step {m e δ u : ℕ} (h : testStep a w k b u m e δ j = true) :
    cost a w k (m-e*j) ≤ δ + cost (a-b) (w-u) (k-2) (m-(e+1)*j) := by
  simp only [testStep,pass,Bool.and_eq_true,decide_eq_true_eq] at h
  obtain ⟨⟨⟨ha,hb,hc,hd⟩,⟨hi,hj,hl,hn⟩⟩,hr,hp⟩ := h
  have h₁ := price_eq ha hb hc hd
  have h₂ := price_eq hi hj hl hn
  have h₃ := change_bound (x:=arg w (m-e*j) a k)
    (y:=arg (w-u) (m-(e+1)*j) (a-b) (k-2)) hr (Nat.sub_le k 2)
  unfold errorFix at h₁ h₂
  omega

def testStepAt (t a w k b u m e δ j : ℕ) : Bool :=
  let v := m-e*j
  let z := m-(e+1)*j
  pass a w k v && pass (a-b) (w-u) (k-t) z && decide (
    w-u-3*(k-t+1) ≤ w-3*(k+1) ∧
    price a w k v + (changeFee (w-3*(k+1)) (w-u-3*(k-t+1))
      (arg w v a k) (arg (w-u) z (a-b) (k-t)) : ℤ) ≤ (δ:ℤ) + price (a-b) (w-u) (k-t) z)

theorem checked_stepAt {m e δ u t : ℕ} (h : testStepAt t a w k b u m e δ j = true) :
    cost a w k (m-e*j) ≤ δ + cost (a-b) (w-u) (k-t) (m-(e+1)*j) := by
  simp only [testStepAt,pass,Bool.and_eq_true,decide_eq_true_eq] at h
  obtain ⟨⟨⟨ha,hb,hc,hd⟩,⟨hi,hj,hl,hn⟩⟩,hr,hp⟩ := h
  have h₁ := price_eq ha hb hc hd
  have h₂ := price_eq hi hj hl hn
  have h₃ := change_bound (x:=arg w (m-e*j) a k)
    (y:=arg (w-u) (m-(e+1)*j) (a-b) (k-t)) hr (Nat.sub_le k t)
  unfold errorFix at h₁ h₂
  omega

end Aster71.Trim
end UnitCroppedDifference

section UnitHingeFaces
set_option autoImplicit false
set_option maxHeartbeats 800000
set_option maxRecDepth 12000
namespace Aster71.Hinge
open Finset Contact
open scoped Classical
variable {a w k p m d c b i s f e j C R P : ℕ}

/-- Outside the removed triangle the additional cap follows from the weight. -/
theorem redundant (hs : s+b≤2*f+1) (h : Tickets.Fits i b c s e j) :
    Tickets.Fits i b c s (min e f) j ∧ j ≤ i+f+min e f ∧
    j ≤ s+f+min e f ∧ 2*j ≤ 2*s+b+f+min e f := by
  rcases h with ⟨h₁,h₂,h₃,h₄,h₅,h₆,h₇,h₈⟩
  have hx : j≤3*f+1 := by omega
  have hy : 2*j≤2*s+b+2*f := by omega
  have hz : 2*j≤2*s+b+f+e := by
    by_cases h : b+e≤f
    · omega
    omega
  refine ⟨⟨h₁,?_,h₃,?_,h₅,?_,h₇,?_⟩,?_,?_,?_⟩ <;> omega

theorem saturation (hs : s+b≤2*f+1) (i c e : ℕ) :
    Tickets.pairedGain i b c s e f = Tickets.gain i b c s e := by
  obtain ⟨⟨h₁,h₂,h₃,h₄,h₅,h₆,h₇,h₈⟩,h₉,h₁₀,h₁₁⟩ :=
    redundant hs (Tickets.gain_fits i b c s e)
  apply le_antisymm
  · refine le_trans (min_le_left _ _) ?_
    unfold Tickets.gain Tickets.limit
    gcongr <;> exact min_le_left _ _
  · simp only [Tickets.pairedGain,le_min_iff]
    refine ⟨?_,⟨h₉,h₁₀⟩,Nat.le_div_iff_mul_le (by decide : 0<2) |>.mpr (by omega)⟩
    generalize Tickets.gain i b c s e = y at *
    simp only [Tickets.gain,Tickets.limit,le_min_iff]
    exact ⟨⟨h₁,h₂⟩,⟨⟨h₃,h₄⟩,⟨h₅,h₆⟩⟩,
      (Nat.le_div_iff_mul_le (by decide : 0<4)).mpr (by omega),
      (Nat.le_div_iff_mul_le (by decide : 0<3)).mpr (by omega)⟩

def face (a w k p m d : ℕ) :=
  ∑ c ∈ range ((w-3*d)/2+1), if c+d≤p then
    ∑ b ∈ range (w-3*d-2*c+1), ∑ i ∈ range (a+1-(b+c+d)),
      Tickets.Joint.fee w k p m i b c d else 0

def bill (a w k p m : ℕ) := ∑ d ∈ range (k+1),face a w k p m d

theorem unrestricted (hd : 3*d≤w) (h : w<2*(p+1)+d) (a k m : ℕ) :
    face a w k p m d = Trim.layerCost a w k m d := by
  let g := fun b c => ∑ i ∈ range (a+1-(b+c+d)), Tickets.fee w k m i b c d
  unfold face Trim.layerCost
  rw [Trim.lines_eq (w-3*d) g]
  refine sum_congr rfl fun c hc => ?_
  rw [mem_range] at hc
  rw [if_pos (show c+d≤p by omega)]
  refine sum_congr rfl fun b hb => sum_congr rfl fun i _ => ?_
  rw [mem_range] at hb
  change Tickets.Joint.fee _ _ _ _ _ _ _ _ = Tickets.fee _ _ _ _ _ _ _
  unfold Tickets.Joint.fee Tickets.Joint.saved Tickets.fee Tickets.saved
  rw [saturation (by omega : w-(b+2*c+3*d)+b ≤ 2*(p-(c+d))+1)]

theorem last_bill (hk : 3*k≤w) (a m : ℕ) :
    bill a w k (w/2) m = cost a w k m := by
  rw [bill,Trim.sum_layers (by omega : k≤w/3)]
  refine sum_congr rfl fun d hd => ?_
  rw [mem_range] at hd
  exact unrestricted (by omega) (by omega) _ _ _

theorem face_eq (hw : w=2*C+R+3*d) (ha : w≤a) (k m : ℕ) :
    face a w k (C+d) m d = total a m C R (k-d) d := by
  rw [face,←sum_filter]
  have hf : (range ((w-3*d)/2+1)).filter (fun c => c+d≤C+d) = range (C+1) := by
    ext c
    rw [mem_filter,mem_range,mem_range];omega
  rw [hf,total]
  refine sum_nbij' (fun c => C-c) (fun f => C-f) ?_ ?_ ?_ ?_ ?_
  · intro c _;rw [mem_range];omega
  · intro f _;rw [mem_range];omega
  · intro c hc;rw [mem_range] at hc;omega
  · intro f hf';rw [mem_range] at hf';omega
  · intro c hc
    rw [mem_range] at hc
    rw [slice,show w-3*d-2*c=R+2*(C-c) by omega, show C-(C-c)=c by omega]
    refine sum_congr rfl fun b hb => ?_
    rw [mem_range] at hb
    rw [show a+1-(b+c+d)=a-b-c-d+1 by omega]
    refine sum_congr rfl fun i _ => ?_
    rw [active_eq,show C-(C-c)=c by omega]
    unfold Tickets.Joint.fee Tickets.Joint.saved
    rw [show w-(b+2*c+3*d)=R+2*(C-c)-b by omega,
      show C+d-(c+d)=C-c by omega,Nat.sub_add_eq]

end Aster71.Hinge
end UnitHingeFaces

section UnitHingeStack
set_option autoImplicit false

section HingeStack
set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option maxRecDepth 10000
namespace Aster71.Hinge
open Finset Contact
variable {a w k p m d n R P : ℕ}

def tail (a m P R : ℕ) := ∑ d ∈ range (R+1), tailLoss a m P (R-d)

theorem change_d (hw : w = 2*P+R) (hk : (3*k≤w ∧ k+2≤P ∧ 2*R≤P ∧ R+2≤P)) (hr : R≤k)
    (ha : 2*w≤a) (hm : 3*w≤2*m) (hm' : m≤a) (hd : d≤R) :
    6*((face a w k P m d:ℤ) - face a w k (P-1) m d + tailLoss a m P (R-d)) =
      sumPoly m (P-d:ℕ) (R-d:ℕ) ((R-d:ℕ)+1:ℤ) := by
  have h := low_change (C:=P-d) (R:=R-d) (E:=k-d) (a:=a) (m:=m) (d:=d)
    (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
  rw [Nat.sub_add_cancel (by omega : d≤P)] at h
  have hx := signed_layer (C:=P-d) (R:=R-d) (m:=m) (by omega) (by omega)
  have hf := face_eq (C:=P-d) (R:=R-d) (d:=d) (w:=w) (a:=a) (by omega) (by omega) k m
  have hg := face_eq (C:=P-d-1) (R:=R-d+2) (d:=d) (w:=w) (a:=a) (by omega) (by omega) k m
  rw [Nat.sub_add_cancel (by omega : d≤P)] at hf
  rw [show P-d-1+d=P-1 by omega] at hg
  rw [hf,hg,←hx]
  omega

theorem series_step (hp : R≤P) (hn : n≤R+1) (m : ℕ) :
    2*(∑ d ∈ range n, sumPoly m (P-d:ℕ) (R-d:ℕ) ((R-d:ℕ)+1:ℤ)) =
    partialPoly m P R n := by
  induction n with
  | zero => simp [partialPoly]
  | succ n ih =>
    rw [sum_range_succ,mul_add,ih (by omega),Nat.cast_sub (show n≤P by omega),
      Nat.cast_sub (show n≤R by omega),Nat.cast_succ]
    unfold partialPoly stepPoly sumPoly
    ring

theorem series_full (hp : R≤P) (m : ℕ) :
    2*(∑ d ∈ range (R+1),sumPoly m (P-d:ℕ) (R-d:ℕ) ((R-d:ℕ)+1:ℤ)) =
    stepPoly m P R := by
  rw [series_step hp le_rfl,partialPoly,Nat.cast_add,Nat.cast_one]
  unfold stepPoly
  ring

theorem change_p (hw : w = 2*P+R) (hk : (3*k≤w ∧ k+2≤P ∧ 2*R≤P ∧ R+2≤P)) (hr : R≤k)
    (ha : 2*w≤a) (hm : 3*w≤2*m) (hm' : m≤a) :
    12*((bill a w k P m:ℤ)-bill a w k (P-1) m+tail a m P R) = stepPoly m P R := by
  let g := fun d => (face a w k P m d:ℤ) - face a w k (P-1) m d
  have hs : (∑ d ∈ range (R+1),g d) = ∑ d ∈ range (k+1),g d := by
    refine sum_subset (range_mono (by omega)) ?_
    intro d hd he
    simp only [mem_range] at hd he
    unfold g
    rw [unrestricted (by omega) (by omega),unrestricted (by omega) (by omega),sub_self]
  have hu : (bill a w k P m:ℤ)-bill a w k (P-1) m = ∑ d ∈ range (R+1),g d := by
    rw [hs,bill,bill,Nat.cast_sum,Nat.cast_sum,←sum_sub_distrib]
  rw [hu,tail,Nat.cast_sum,←sum_add_distrib,←series_full (by omega : R≤P) m,show (12:ℤ)=2*6 by rfl,
    mul_assoc,mul_sum (range (R+1)) _ (6:ℤ)]
  exact congrArg ((2:ℤ)*·) (sum_congr rfl fun d hd => change_d hw hk hr ha hm hm'
    (Nat.le_of_lt_succ (mem_range.mp hd)))

def correction (a w p m : ℕ) :=
  ∑ i ∈ range (w/2-p), tail a m (p+1+i) (w-2*(p+1+i))

def refund (w p m : ℕ) :=
  ∑ i ∈ range (w/2-p), stepPoly m (p+1+i:ℕ) (w-2*(p+1+i):ℕ)

structure Scope (a w k p m : ℕ) : Prop where
  size : 2*w≤a
  lo : 3*w≤2*m
  hi : m≤a
  room : (3*(k+1)≤w ∧ k+2≤p ∧ 2*w≤5*p+4)
  cut : 2*p≤w
  depth : w≤2*p+k

theorem bill_run (h : Scope a w k p m) (hn : n≤w/2-p) :
    12*((bill a w k (p+n) m:ℤ)-bill a w k p m+
        ∑ i ∈ range n,(tail a m (p+1+i) (w-2*(p+1+i)):ℤ)) =
      ∑ i ∈ range n,stepPoly m (p+1+i:ℕ) (w-2*(p+1+i):ℕ) := by
  rcases h with ⟨ha,hm,hm',hk,hp,hr⟩
  induction n with
  | zero => simp
  | succ n ih =>
    specialize ih (by omega)
    have h := change_p (P:=p+1+n) (R:=w-2*(p+1+n)) (k:=k)
      (by omega : w=_) (by exact ⟨by omega,by omega,by omega,by omega⟩) (by omega) ha hm hm'
    rw [show p+1+n-1=p+n by omega] at h
    rw [sum_range_succ,sum_range_succ,show p+n.succ=p+1+n by omega]
    omega

theorem bill_closed (h : Scope a w k p m) :
    12*(bill a w k p m:ℤ) = 12*cost a w k m - refund w p m + 12*correction a w p m := by
  have he := bill_run h (n:=w/2-p) le_rfl
  rcases h with ⟨ha,hm,hm',hk,hp,hr⟩
  rw [show p+(w/2-p)=w/2 by omega,last_bill (by omega)] at he
  unfold refund correction
  rw [Nat.cast_sum]
  omega

end Aster71.Hinge
end HingeStack

section HingeFast
set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Aster71.Hinge
open Finset
variable {a w p n m k P R : ℕ}

def atEnd (w p : ℕ) (g : ℤ → ℤ) : ℤ :=
  g ((w:ℤ)-2*p-2) - g ((w:ℤ)-2*(w/2:ℕ)-2)

theorem boundary (f : ℕ → ℕ → ℤ) (g : ℤ → ℤ) (s : ℤ)
    (hf : ∀ P R : ℕ, w=2*P+R → s*f P R = g R - g ((R:ℤ)-2)) (hp : 2*p≤w) :
    s*(∑ i ∈ range (w/2-p),f (p+1+i) (w-2*(p+1+i))) = atEnd w p g := by
  have h : ∀ n≤w/2-p, s*(∑ i ∈ range n,f (p+1+i) (w-2*(p+1+i))) =
      g ((w:ℤ)-2*p-2)-g ((w:ℤ)-2*(p+n:ℕ)-2) := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      intro hn
      rw [sum_range_succ,mul_add,ih (by omega),hf _ _ (by omega),
        show ((w-2*(p+1+n):ℕ):ℤ)=(w:ℤ)-2*(p+n:ℕ)-2 by omega,
        show (w:ℤ)-2*(p+n:ℕ)-2-2=(w:ℤ)-2*(p+(n+1):ℕ)-2 by omega]
      omega
  specialize h (w/2-p) le_rfl
  rw [show p+(w/2-p)=w/2 by omega] at h
  exact h

def antiderivative (w m r : ℤ) : ℤ :=
  (r+2)*(r+4)*(40*m^2*r+60*m^2+10*m*r^2-40*m*r*w+60*m*r-60*m*w+60*m+
    28*r^3-30*r^2*w+97*r^2+20*r*w^2-60*r*w+54*r+30*w^2)

/-- The polynomial at the lower endpoint vanishes at -2. At -1 the
remaining term is quadratic. Both cases use a single final subtraction. -/
def residualFee (w p m : ℕ) : ℤ :=
  if 2*(p+1)≤w then
    let r := w-2*(p+1)
    let a := (r+2)*(r+4)
    let u := w%2
    let positive := a*(40*m*m*r+60*m*m+10*m*r*r+60*m*r+60*m+28*r*r*r+
      97*r*r+20*r*w*w+54*r+30*w*w) + u*60*m*w
    let negative := a*(40*m*r*w+60*m*w+30*r*r*w+60*r*w) +
      u*15*(4*m*m+2*m+2*w*w+6*w+3)
    (positive:ℤ)-negative
  else 0

theorem residualFee_eq (hp : 2*p≤w) (m : ℕ) :
    residualFee w p m = atEnd w p (antiderivative w m) := by
  unfold residualFee atEnd
  split
  next hk =>
    dsimp only
    rw [show (w:ℤ)-2*(p:ℤ)-2 = ↑(w-2*(p+1)) by omega,
      show (w:ℤ)-2*↑(w/2:ℕ)-2=↑(w%2)-2 by omega]
    unfold antiderivative
    rcases (show w%2=0 ∨ w%2=1 by omega) with h|h <;> rw [h] <;> push_cast <;> ring
  next hk =>
    rw [show p=w/2 by omega,sub_self]

def rebate (w p m : ℕ) := residualFee w p m / 80

theorem rebate_eq (hp : 2*p≤w) (m : ℕ) : rebate w p m = refund w p m := by
  have h : 80*refund w p m=atEnd w p (antiderivative w m) := by
    exact boundary (fun P R => stepPoly m P R) _ _ (by
      intro P R he
      rw [he]
      push_cast
      unfold stepPoly antiderivative
      ring) hp
  rw [rebate,residualFee_eq hp,←h]
  omega

def tower (w p : ℕ) := ∑ i ∈ range (w/2-p),triangle (w-2*(p+1+i)+1)
def rowPoly (r : ℤ) := (r+2)*(r+4)*(2*r+3)
def rowTotal (w p : ℕ) : ℤ :=
  if 2*(p+1)≤w then
    let r := w-2*(p+1)
    (↑((r+2)*(r+4)*(2*r+3)):ℤ) - ↑(3*(w%2))
  else 0

theorem rowTotal_eq (hp : 2*p≤w) : rowTotal w p = atEnd w p rowPoly := by
  unfold rowTotal atEnd
  split
  next hk =>
    dsimp only
    rw [show (w:ℤ)-2*(p:ℤ)-2 = ↑(w-2*(p+1)) by omega,
      show (w:ℤ)-2*↑(w/2:ℕ)-2=↑(w%2)-2 by omega]
    unfold rowPoly
    rcases (show w%2=0 ∨ w%2=1 by omega) with h|h <;> rw [h] <;> push_cast <;> ring
  next hk =>
    rw [show p=w/2 by omega,sub_self]

def rows (w p : ℕ) := (rowTotal w p / 24).toNat
def tri (n : ℕ) := n*(n+1)/2

theorem tri_eq (n : ℕ) : tri n = triangle n := by
  unfold tri
  have := triangle_twice n
  omega

theorem rows_eq (hp : 2*p≤w) : rows w p = tower w p := by
  have h : 24*(tower w p:ℤ) = atEnd w p rowPoly := by
    rw [tower,Nat.cast_sum]
    refine boundary (fun _ R => (triangle (R+1):ℤ)) _ _ ?_ hp
    intro P R _
    have hu : 2*(triangle (R+1):ℤ) = ((R:ℤ)+1)*(R+1+1) := by
      exact_mod_cast triangle_twice (R+1)
    rw [show (24:ℤ)=12*2 by rfl,mul_assoc,hu]
    unfold rowPoly
    ring
  rw [rows,rowTotal_eq hp,←h]
  omega
end Aster71.Hinge
end HingeFast

section HingeShift
set_option autoImplicit false
set_option maxHeartbeats 600000
namespace Aster71.Hinge
open Finset
variable {a w p n m k P R v r j b t x z : ℕ}

theorem tail_mono {f g : ℕ → ℕ → ℕ} (C : ℕ)
    (h : ∀ d t, d≤R → t≤R-d → f d t ≤ g d t + C) :
    (∑ d ∈ range (R+1),∑ t ∈ range (R-d+1), f d t) ≤
      (∑ d ∈ range (R+1),∑ t ∈ range (R-d+1),g d t) + triangle (R+1)*C := by
  rw [triangle,sum_mul,←sum_add_distrib]
  refine sum_le_sum fun d hd => ?_
  rw [mem_range] at hd
  have he : (R+1-d)*C=∑ _ ∈ range (R-d+1), C := by
    rw [sum_const,card_range,smul_eq_mul,show R+1-d=R-d+1 by omega]
  rw [he,←sum_add_distrib]
  exact sum_le_sum fun t ht => h d t (by omega) (Nat.le_of_lt_succ (mem_range.mp ht))

theorem tail_max (hv : m+P+R≤a+v) :
    tail a m P R ≤ triangle (R+1)*triangle (v-1) := by
  have h : tail a m P R ≤ (∑ d ∈ range (R+1), ∑ _t ∈ range (R-d+1),(0:ℕ)) +
      triangle (R+1)*triangle (v-1) := by
    unfold tail tailLoss
    refine tail_mono _ fun d t _ _ => ?_
    rw [zero_add]
    exact (loss_mono _ (by omega : m+P+(R-d)-(a+2*t) ≤ v)).trans (budget_loss ..)
  simpa only [sum_const_zero,zero_add] using h

theorem tail_shift (hv : m+P+R≤a+v) (hp : 3≤P) (hb : b≤a) (hj : j≤m) :
    tail a m P R ≤ tail (a-b) (m-j) (P-3) R + triangle (R+1)*(v*(j+3-b)) := by
  unfold tail tailLoss
  refine tail_mono _ fun d t _ _ => ?_
  refine (loss_lip _ _ _).trans (Nat.add_le_add_left ?_ _)
  exact Nat.mul_le_mul (by omega) (by omega)

def peak (a w p m : ℕ) := m+w-(a+p+1)

theorem three_shift (hp : 3≤p) (hw : 2*p≤w) (hb : b≤a) (hj : j≤m) :
    correction a w p m ≤ correction (a-b) (w-6) (p-3) (m-j) +
      tower w p * (peak a w p m*(j+3-b)) := by
  rw [correction,correction,tower,show (w-6)/2-(p-3)=w/2-p by omega,sum_mul,
    ←sum_add_distrib]
  refine sum_le_sum fun i hi => ?_
  rw [mem_range] at hi
  rw [show w-6-2*(p-3+1+i)=w-2*(p+1+i) by omega,
    show p-3+1+i=p+1+i-3 by omega]
  exact tail_shift (by unfold peak;omega) (by omega) hb hj

theorem two_shift (hp : 2≤p) (hw : 2*(p+1)≤w) (hb : b≤a) (hj : j≤m) :
    correction a w p m ≤ correction (a-b) (w-6) (p-2) (m-j) +
      tower w p * (peak a w p m*(j+3-b)) +
      triangle (w-2*(p+1)+1) * triangle (peak a w p m-1) := by
  have h := three_shift (p:=p+1) (by omega) hw hb hj
  rw [show p+1-3=p-2 by omega] at h
  have h₁ : correction a w p m = correction a w (p+1) m + tail a m (p+1) (w-2*(p+1)) := by
    unfold correction
    rw [show w/2-p=w/2-(p+1)+1 by omega,sum_range_succ']
    simp only [Nat.add_zero, Nat.add_assoc, Nat.add_comm 1, Nat.add_left_comm 1]
  have h₂ : tower w (p+1)≤tower w p := by
    unfold tower
    rw [show w/2-p=w/2-(p+1)+1 by omega,sum_range_succ']
    refine le_trans ?_ (Nat.le_add_right _ _)
    refine sum_le_sum fun i _ => ?_
    rw [show p+1+(i+1)=p+1+1+i by omega]
  rw [h₁]
  refine Nat.add_le_add (h.trans (Nat.add_le_add_left ?_ _)) (tail_max (by unfold peak;omega))
  exact Nat.mul_le_mul h₂ (Nat.mul_le_mul_right _ (by unfold peak;omega))

end Aster71.Hinge
end HingeShift

section HingePay
set_option autoImplicit false
set_option maxHeartbeats 750000
namespace Aster71.Hinge
open Finset Contact
variable {a w p n m k e b r j δ : ℕ}

def budgetTail (a w p m b r j : ℕ) :=
  let v := peak a w p m
  rows w p * (v*(j+3-b)) +
    (if r=2 then tri (w-2*(p+1)+1)*tri (v-1) else 0)

theorem both (hp : 3≤p) (hw : 2*(p+1)≤w) (hb : b≤a) (hj : j≤m) (hr : r=2 ∨ r=3) :
    correction a w p m ≤ correction (a-b) (w-6) (p-r) (m-j) + budgetTail a w p m b r j := by
  simp only [budgetTail,rows_eq (by omega : 2*p≤w),tri_eq]
  rcases hr with rfl | rfl
  · rw [if_pos rfl,←Nat.add_assoc]
    exact two_shift (by omega) hw hb hj
  · rw [if_neg (by decide : ¬ (3:ℕ)=2),Nat.add_zero]
    exact three_shift hp (by omega) hb hj

def allowed (a w k p m : ℕ) : Bool :=
  decide (2*w≤a ∧ 3*w≤2*m ∧ m≤a ∧ (3*(k+1)≤w ∧ k+2≤p ∧ 2*w≤5*p+4) ∧ 2*p≤w ∧ w≤2*p+k)

theorem allowed_scope (h : allowed a w k p m=true) : Scope a w k p m := by
  simp only [allowed,decide_eq_true_eq] at h
  obtain ⟨ha,hm,hu,hk,hp,hr⟩ := h
  exact ⟨ha,hm,hu,hk,hp,hr⟩

def value (a w k p m : ℕ) := 12*Trim.price a w k m - rebate w p m

theorem bill_value (h : Scope a w k p m) :
    12*(bill a w k p m:ℤ) =
    value a w k p m + 12*correction a w p m - 12*Trim.errorFix a w k m := by
  rw [bill_closed h,value,rebate_eq h.cut]
  rcases h with ⟨ha,hm,hu,hk,hp,hr⟩
  rw [Trim.price_eq ha (by omega) (by omega) (by omega)]
  ring

def penalty (a w k m b j : ℕ) :=
  Trim.changeFee (w-3*(k+1)) (w-6-3*(k-2+1)) (Trim.arg w m a k)
    (Trim.arg (w-6) (m-j) (a-b) (k-2))

theorem error_shift (b j : ℕ) (hw : 6≤w) (hk : 2≤k) (a m : ℕ) :
    Trim.errorFix (a-b) (w-6) (k-2) (m-j) ≤ Trim.errorFix a w k m + penalty a w k m b j := by
  unfold Trim.errorFix penalty
  exact Trim.change_bound (by omega) (by omega)

def approved (a w k p b r m δ j : ℕ) : Bool :=
  allowed a w k p m && allowed (a-b) (w-6) (k-2) (p-r) (m-j) &&
    decide (b≤a ∧ j≤m ∧ 2≤k ∧ 3≤p ∧ 2*(p+1)≤w ∧ (r=2 ∨ r=3) ∧
      value a w k p m + 12*(penalty a w k m b j + budgetTail a w p m b r j : ℕ) ≤
      12*(δ:ℤ) + value (a-b) (w-6) (k-2) (p-r) (m-j))

theorem approved_le (h : approved a w k p b r m δ j = true) :
    bill a w k p m ≤ δ + bill (a-b) (w-6) (k-2) (p-r) (m-j) := by
  simp only [approved,Bool.and_eq_true,decide_eq_true_eq] at h
  obtain ⟨⟨h₁,h₂⟩,hb,hj,hk,hp,hw,hr,hg⟩ := h
  have x := bill_value (allowed_scope h₁)
  have y := bill_value (allowed_scope h₂)
  have u := both hp hw hb hj hr
  have v := error_shift b j (by omega : 6≤w) hk a m
  omega

def test (a w k p b r m e δ j : ℕ) := approved a w k p b r (m-e*j) δ j

theorem checked {e : ℕ} (h : test a w k p b r m e δ j = true) :
    bill a w k p (m-e*j) ≤ δ + bill (a-b) (w-6) (k-2) (p-r) (m-(e+1)*j) := by
  rw [Nat.add_mul,one_mul,Nat.sub_add_eq]
  exact approved_le h
end Aster71.Hinge
end HingePay
end UnitHingeStack

section UnitHingeCrest
set_option autoImplicit false

section HingeCrest
set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Aster71.Hinge
open Finset
variable {a w p m k P R C d t n : ℕ}

def units (a m P b : ℕ) :=
  ∑ i ∈ range (a-b-P+1), (m-(i+b+P))

def ridge (a m P R : ℕ) :=
  ∑ b ∈ range (R+1),units a m P b

theorem ridge_eq (a m P R : ℕ) :
    ridge a m P R = ∑ t ∈ range (R+1),units a m P (R-t) := by
  unfold ridge
  refine sum_nbij' (fun b => R-b) (fun t => R-t) ?_ ?_ ?_ ?_ ?_
  · intro b _;rw [mem_range];omega
  · intro t _;rw [mem_range];omega
  · intro b hb;rw [mem_range] at hb;omega
  · intro t ht;rw [mem_range] at ht;omega
  · intro b hb;rw [mem_range] at hb;rw [show R-(R-b)=b by omega]

theorem high_head (hp : R≤P) (ha : P+2*R≤a) (hm : a+2*R≤m) (ht : t≤R) :
    head a m P R t = units a m P (R-t) +
      (a-(R-t)-P+1)*(P+R-2*t) + triangle t := by
  have hz : 2*t≤P+R := by omega
  have h₁ := sum_triangle t (a-(R-t)-P+1)
  rw [show t-(a-(R-t)-P+1)=0 by omega, show triangle 0=0 by simp [triangle],Nat.add_zero] at h₁
  rw [←h₁]
  have h₂ : (a-(R-t)-P+1)*(P+R-2*t) =
      ∑ _i ∈ range (a-(R-t)-P+1),(P+R-2*t) := by simp
  rw [h₂,head,units,←sum_add_distrib,←sum_add_distrib]
  refine sum_congr rfl fun i hi => ?_
  rw [mem_range] at hi;omega

def spread (a P R d t : ℤ) :=
  2*(a+1-P-R+t)*(P+R-2*t)+t*(t+1)-2*(P-d+R-t)*(a+1-P-t)

theorem high_row (hc : R≤C) (ha : 2*(2*C+R+3*d)≤a)
    (hm : a+2*(2*C+R+3*d)≤m) (ht : t≤R) :
    2*((head a m (C+d) R t:ℤ) - units a m (C+d) (R-t) -
      (∑ i ∈ range (C+R-t), payout a m (C+d) R (i+1) t : ℕ)) =
      spread a (C+d:ℕ) R d t := by
  have hb : (∑ i ∈ range (C+R-t), payout a m (C+d) R (i+1) t) =
      (C+R-t)*(a+1-(C+d)-t) := by
    have h := sum_congr (s₁:=range (C+R-t)) (s₂:=range (C+R-t)) rfl
      (f:=fun i => payout a m (C+d) R (i+1) t)
      (g:=fun _ => a+1-(C+d)-t) (by
        intro i hi;rw [mem_range] at hi;unfold payout;omega)
    rw [h,sum_const,card_range,smul_eq_mul]
  have hu : 2*(triangle t:ℤ) = (t:ℤ)*(t+1) := by exact_mod_cast triangle_twice t
  rw [hb,high_head (by omega) (by omega) (by omega) ht,spread]
  push_cast [Nat.cast_sub (show R≥t by omega),Nat.cast_sub (show t≤C+R by omega),
    Nat.cast_sub (show C+d≤a+1 by omega),Nat.cast_sub (show R-t≤a by omega),
    Nat.cast_sub (show C+d≤a-(R-t) by omega),Nat.cast_sub (show 2*t≤C+d+R by omega),
    Nat.cast_sub (show t≤a+1-(C+d) by omega)]
  linear_combination hu

def piece (a P R d n : ℤ) :=
  n*(-6*P*R-6*P*d+9*P*n-9*P-6*R^2+12*R*n-12*R+6*a*d-3*a*n+3*a-3*d*n+9*d-5*n^2+6*n-1)

def strip (a P R d : ℤ) :=
  (R+1)*(3*P*R-6*P*d+R^2-3*R*a-3*R*d-4*R+6*a*d+6*d)

theorem spread_sum (a P R d n : ℕ) :
    3*(∑ t ∈ range n, spread a P R d t) = piece a P R d n := by
  induction n with
  | zero => simp [piece]
  | succ n ih =>
    rw [sum_range_succ,mul_add,ih,Nat.cast_succ]
    unfold spread piece;ring

theorem high_change (hc : 2≤C) (hr : R≤k) (he : k≤C)
    (ha : 2*(2*C+R+3*d)≤a) (hm : a+2*(2*C+R+3*d)≤m) :
    6*((total a m C R k d:ℤ)-total a m (C-1) (R+2) k d - ridge a m (C+d) R) =
      strip a (C+d:ℕ) R d := by
  have h := total_step hc hr he ha (by omega : 3*(2*C+R+3*d)≤2*m)
  rw [before_formula hr he,origin_total] at h
  have hs := spread_sum a (C+d) R d (R+1)
  have hs' : piece a (C+d:ℕ) R d (R+1:ℕ)=strip a (C+d:ℕ) R d := by
    rw [Nat.cast_add (m:=R),Nat.cast_one];unfold piece strip;ring
  rw [hs'] at hs
  have ht : 2*((∑ t ∈ range (R+1),head a m (C+d) R t : ℕ) -
      (ridge a m (C+d) R:ℤ) - (countAt a m C R d:ℤ)) =
      ∑ t ∈ range (R+1),spread a (C+d:ℕ) R d t := by
    rw [ridge_eq,countAt]
    simp only [Nat.cast_sum,←sum_sub_distrib,mul_sum]
    refine sum_congr rfl fun t th => ?_
    rw [mem_range] at th
    simpa only [Nat.cast_sum] using high_row (hr.trans he) ha hm (t:=t) (by omega)
  unfold countAt at ht
  omega
end Aster71.Hinge
end HingeCrest

section HingePool
set_option autoImplicit false
set_option maxHeartbeats 700000
namespace Aster71.Hinge
open Finset Contact Koala73.Geometry Koala73.Geometry.Halyard71 Koala73.Loom Koala73.Pivot7101
open scoped Classical
variable {a w k p m d c b i R P : ℕ} {x : Shape}

noncomputable def pool (a w k p : ℕ) := (Contact.entries a w k).filter fun x => x 2+x 3≤p

theorem inside : x ∈ pool a w k p ↔ x.degree≤a ∧ ord x≤w ∧ x 3≤k ∧ x 2+x 3≤p := by
  rw [pool,mem_filter,entry];tauto

theorem pool_full (a w k : ℕ) : pool a w k (w/2) = Contact.entries a w k := by
  ext x; rw [inside,entry,ord_eq];omega

noncomputable def charge (w k p m : ℕ) (x : Shape) :=
  Tickets.Joint.fee w k p m (x 0) (x 1) (x 2) (x 3)

theorem bill_eq (hk : 3*k≤w) (a p m : ℕ) :
    bill a w k p m = ∑ x ∈ pool a w k p, charge w k p m x := by
  let g := fun b c d => if c+d≤p then
    ∑ i ∈ range (a+1-(b+c+d)),Tickets.Joint.fee w k p m i b c d else 0
  have h : Contact.rows w k g = ∑ x ∈ pool a w k p, charge w k p m x := by
    rw [pool,sum_filter]
    refine Contact.rows_eq fun b c d _ _ => ?_
    have he : ∀ i, vec i b c d 2+vec i b c d 3=c+d := fun _ => rfl
    simp only [g,he]
    by_cases ht : c+d≤p
    · simp only [ht,ite_true]; rfl
    · simp only [ht,ite_false,sum_const_zero]
  rw [←h]
  simp only [Contact.rows,loop_eq,←sum_filter]
  have hf : (range (w/3+1)).filter (fun d => d≤k)=range (k+1) := by
    ext d;rw [mem_filter,mem_range,mem_range];omega
  rw [hf,bill]
  refine sum_congr rfl fun d _ => sum_congr rfl fun c _ => ?_
  simp only [g]
  split <;> simp_all only [ite_true,ite_false,sum_const_zero]

noncomputable def band (a P R : ℕ) (f : Shape → ℕ) :=
  ∑ d ∈ range (R+1), ∑ b ∈ range (R-d+1), ∑ i ∈ range (a-b-P+1),
    f (vec i b (P-d) d)

theorem pool_step (hw : w=2*P+R) (ha : w≤a) (hr : R≤k) (hk : 3*k≤w ∧ k<P) (f : Shape → ℕ) :
    (∑ x ∈ pool a w k P,f x) =
      (∑ x ∈ pool a w k (P-1), f x) + band a P R f := by
  let s := (Contact.entries a w k).filter fun x => x 2+x 3=P
  have hs : pool a w k P=pool a w k (P-1) ∪ s := by
    ext x
    by_cases hx : x ∈ Contact.entries a w k <;> simp only [s,mem_filter,mem_union,pool,hx,true_and,false_and,or_self] <;> omega
  have hd : Disjoint (pool a w k (P-1)) s := by
    rw [disjoint_left]
    intro x hx hy
    have hx' := (inside.mp hx).2.2.2
    have hy' := (mem_filter.mp hy).2
    omega
  rw [hs,sum_union hd]
  congr 1
  let g := fun b c d => if c+d=P then ∑ i ∈ range (a+1-(b+c+d)), f (vec i b c d) else 0
  have h : Contact.rows w k g = ∑ x ∈ s,f x := by
    rw [show s=(Contact.entries a w k).filter (fun x => x 2+x 3=P) from rfl,sum_filter]
    refine Contact.rows_eq fun b c d _ _ => ?_
    have he : ∀ i, vec i b c d 2+vec i b c d 3=c+d := fun _ => rfl
    simp only [g,he]
    split <;> simp_all only [ite_true,ite_false,sum_const_zero]
  rw [←h]
  simp only [Contact.rows,loop_eq,←sum_filter]
  have hf : (range (w/3+1)).filter (fun d => d≤k)=range (k+1) := by
    ext d;rw [mem_filter,mem_range,mem_range];omega
  rw [hf,band]
  let F := fun d => ∑ c ∈ range ((w-3*d)/2+1),∑ b ∈ range (w-3*d-2*c+1),g b c d
  have hh : (∑ d ∈ range (R+1),F d) = ∑ d ∈ range (k+1),F d := by
    refine sum_subset (range_mono (by omega)) ?_
    intro d hd' he
    rw [mem_range] at hd'
    simp only [mem_range] at he
    refine sum_eq_zero fun c hc => sum_eq_zero fun b _ => ?_
    rw [mem_range] at hc
    exact if_neg (by omega : ¬ c+d=P)
  rw [←hh]
  refine sum_congr rfl fun d hd' => ?_
  rw [mem_range] at hd'
  unfold F
  rw [sum_eq_single_of_mem (P-d) (mem_range.mpr (by omega)) (by
    intro c _ hc
    exact sum_eq_zero fun b _ => if_neg (by omega : ¬ c+d=P))]
  rw [show w-3*d-2*(P-d)=R-d by omega]
  refine sum_congr rfl fun b hb => ?_
  rw [mem_range] at hb
  simp only [g,if_pos (by omega : P-d+d=P),show a+1-(b+(P-d)+d)=a-b-P+1 by omega]

noncomputable def space (a w k p e n : ℕ) := ∑ x ∈ pool a w k p, (n-e*x.degree)

theorem space_step (hw : w=2*P+R) (ha : w≤a) (hr : R≤k) (hk : 3*k≤w ∧ k<P) (m : ℕ) :
    space a w k P 1 m = space a w k (P-1) 1 m +
      ∑ d ∈ range (R+1),ridge a m P (R-d) := by
  rw [space,space,pool_step hw ha hr hk,band]
  refine congrArg (_+·) (sum_congr rfl fun d hd =>
    sum_congr rfl fun b _ => sum_congr rfl fun i _ => ?_)
  rw [mem_range] at hd
  rw [one_mul,deg_eq]
  change m-(i+b+(P-d)+d) = m-(i+b+P)
  omega
end Aster71.Hinge
end HingePool

section HingeBalance
set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Aster71.Hinge
open Finset Contact
variable {a w p m k P R C d t n : ℕ}

def primitive (a P R n : ℤ) :=
  n*(-n+R+1)*(-n+R+2)*(3*P-3*a-n+R-3)

theorem strip_sum (hn : n≤R+1) (a P : ℕ) :
    ∑ d ∈ range n, strip a P (R-d:ℕ) d = primitive a P R n := by
  induction n with
  | zero => simp [primitive]
  | succ n ih =>
    rw [sum_range_succ,ih (by omega),Nat.cast_sub (by omega : n≤R),Nat.cast_succ]
    unfold primitive strip;ring

theorem strip_zero (R a P : ℕ) :
    ∑ d ∈ range (R+1), strip a P (R-d:ℕ) d = 0 := by
  rw [strip_sum le_rfl,Nat.cast_add,Nat.cast_one]
  unfold primitive;ring

theorem high_d (hw : w=2*P+R) (ha : 2*w≤a) (hm : a+2*w≤m) (hr : R≤k) (hk : (3*k≤w ∧ k+2≤P ∧ 2*R≤P ∧ R+2≤P))
    (hd : d≤R) :
    6*((face a w k P m d:ℤ)-face a w k (P-1) m d - ridge a m P (R-d)) =
      strip a P (R-d:ℕ) d := by
  have h := high_change (C:=P-d) (R:=R-d) (k:=k-d) (d:=d) (a:=a) (m:=m)
    (by omega) (by omega) (by omega) (by omega) (by omega)
  have hf := face_eq (C:=P-d) (R:=R-d) (d:=d) (w:=w) (a:=a) (by omega) (by omega) k m
  have hg := face_eq (C:=P-d-1) (R:=R-d+2) (d:=d) (w:=w) (a:=a) (by omega) (by omega) k m
  rw [Nat.sub_add_cancel (by omega : d≤P)] at h hf
  rw [show P-d-1+d=P-1 by omega] at hg
  rw [hf,hg,h]

theorem high_p (hw : w=2*P+R) (ha : 2*w≤a) (hm : a+2*w≤m) (hr : R≤k) (hk : (3*k≤w ∧ k+2≤P ∧ 2*R≤P ∧ R+2≤P)) :
    bill a w k P m = bill a w k (P-1) m + ∑ d ∈ range (R+1),ridge a m P (R-d) := by
  let g := fun d => (face a w k P m d:ℤ) - face a w k (P-1) m d
  have hs : (∑ d ∈ range (R+1),g d) = ∑ d ∈ range (k+1),g d := by
    refine sum_subset (range_mono (by omega)) ?_
    intro d hd he
    simp only [mem_range] at hd he
    unfold g
    rw [unrestricted (by omega) (by omega),unrestricted (by omega) (by omega),sub_self]
  have hu : (bill a w k P m:ℤ)-bill a w k (P-1) m = ∑ d ∈ range (R+1),g d := by
    rw [hs,bill,bill,Nat.cast_sum,Nat.cast_sum,←sum_sub_distrib]
  have hv : 6*((bill a w k P m:ℤ)-bill a w k (P-1) m -
      (∑ d ∈ range (R+1),ridge a m P (R-d) : ℕ))=0 := by
    rw [hu,Nat.cast_sum,←sum_sub_distrib,mul_sum,←strip_zero R a P]
    exact sum_congr rfl fun d hd => high_d hw ha hm hr hk (Nat.le_of_lt_succ (mem_range.mp hd))
  omega

theorem balanced (ha : 2*w≤a) (hm : a+2*w≤m) (hk : (3*k≤w ∧ k+2≤p ∧ 2*w≤5*p+4))
    (hp : 2*p≤w) (hr : w≤2*p+k) (h : cost a w k m ≤ columns a w k 1 m) :
    bill a w k p m ≤ space a w k p 1 m := by
  have aux : ∀ n, p≤n → 2*n≤w →
      (bill a w k n m≤space a w k n 1 m ↔ bill a w k p m≤space a w k p 1 m) := by
    intro n hn
    induction n,hn using Nat.le_induction with
    | base => exact fun _ => Iff.rfl
    | succ n hn ih =>
      intro he
      have hw : w=2*(n+1)+(w-2*(n+1)) := by omega
      have h₁ := high_p (k:=k) hw ha hm (by omega) (by exact ⟨by omega,by omega,by omega,by omega⟩)
      have h₂ := space_step (a:=a) (k:=k) hw (by omega) (by omega) (by omega) m
      rw [h₁,h₂,Nat.add_le_add_iff_right,Nat.add_sub_cancel]
      exact ih (by omega)
  apply (aux (w/2) (by omega) (by omega)).mp
  rw [last_bill (by omega),space,pool_full]
  exact h

end Aster71.Hinge
end HingeBalance
end UnitHingeCrest

section UnitUpperCut
set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option maxRecDepth 16000
noncomputable section
namespace Aster71.Contact.UpperCut
open MvPolynomial Finset Module Koala73.Geometry Koala73.Loom Koala73.Pivot7101
open Koala73.Geometry.Halyard71
open scoped Classical Pointwise
local notation "Coord" => Fin 4
variable {k : Type} [Field k] {a b c d h i j l m n p q r t u v w : ℕ}
  {F G H Q R : Form k} {x y : Shape} {α β : k}
local notation "cc" => MvPolynomial.C (σ:=Coord) (R:=Polynomial k)
local notation "xx" => MvPolynomial.X (R:=Polynomial k) (σ:=Coord)

/-- Above degree t, keep only terms with at most q factors in the last three coordinates. -/
def supportSet (a w t q : ℕ) := (entries a w w).filter fun x =>
  x.degree ≤ t ∨ x 1+x 2+x 3 ≤ q

def skipped (a w t q : ℕ) := entries a w w \ supportSet a w t q

theorem skipped_iff : x ∈ skipped a w t q ↔
    x.degree ≤ a ∧ ord x ≤ w ∧ t < x.degree ∧ q < x 1+x 2+x 3 := by
  simp only [skipped,mem_sdiff,supportSet,mem_filter,entry,ord_eq]
  omega

/-- Compress the unused index into the third coordinate, keeping the remainder separately.
The weight of the new vector is strictly below the drop in the cap. -/
def pack (w : ℕ) (x : Shape) : ℕ × Shape :=
  let s := w - ord x
  (s%3,vec (x.degree-(x 2+x 3+s/3)) (x 2) (x 3) (s/3))

theorem pack_degree (hx : x ∈ skipped a w t q) (hw : w ≤ t) :
    (pack w x).2.degree = x.degree := by
  obtain ⟨_,_,ht,_⟩ := skipped_iff.mp hx
  have hs : x 2+x 3+(w-ord x)/3 ≤ x.degree := by rw [deg_eq,ord_eq] at *;omega
  rw [deg_eq]
  change x.degree-(x 2+x 3+(w-ord x)/3)+x 2+x 3+(w-ord x)/3=x.degree
  omega

theorem pack_injective (hw : w ≤ t) :
    Set.InjOn (pack w) ↑(skipped a w t q) := by
  intro x hx y hy he
  have hd : x.degree=y.degree := (pack_degree hx hw).symm.trans
    ((congrArg (fun p : ℕ × Shape => p.2.degree) he).trans (pack_degree hy hw))
  have h₀ : (w-ord x)%3=(w-ord y)%3 := congrArg Prod.fst he
  have h₁ : x 2=y 2 := congrArg (fun p : ℕ × Shape => p.2 1) he
  have h₂ : x 3=y 3 := congrArg (fun p : ℕ × Shape => p.2 2) he
  have h₃ : (w-ord x)/3=(w-ord y)/3 := congrArg (fun p : ℕ × Shape => p.2 3) he
  have h₄ := (skipped_iff.mp hx).2.1
  have h₅ := (skipped_iff.mp hy).2.1
  simp only [deg_eq,ord_eq] at h₀ h₃ h₄ h₅ hd
  ext j
  fin_cases j
  · change x 0=y 0
    omega
  · change x 1=y 1
    omega
  · exact h₁
  · exact h₂

theorem pack_subset (hw : w ≤ t) (hv : q+v+1=w) :
    (skipped a w t q).image (pack w) ⊆ range 3 ×ˢ (entries a v v \ entries t v v) := by
  intro z hz
  obtain ⟨x,hx,rfl⟩ := mem_image.mp hz
  rw [mem_product,mem_range,mem_sdiff,entry,entry,pack_degree hx hw,ord_eq]
  obtain ⟨ha,ho,ht,hq⟩ := skipped_iff.mp hx
  change (w-ord x)%3 < 3 ∧ (x.degree ≤ a ∧ x 2+2*x 3+3*((w-ord x)/3) ≤ v ∧
    (w-ord x)/3 ≤ v) ∧ ¬(x.degree ≤ t ∧ _)
  rw [ord_eq] at *
  omega

theorem lost_bound (hw : w ≤ t) (ht : t ≤ a) (hv : q+v+1=w) (d n : ℕ) :
    (∑ x ∈ skipped a w t q, (n-d*x.degree)) + 3*columns t v v d n ≤
      3*columns a v v d n := by
  let fee : ℕ × Shape → ℕ := fun z => n-d*z.2.degree
  have h := sum_le_sum_of_subset_of_nonneg (f:=fee)
    (pack_subset (a:=a) hw hv) (fun _ _ _ => Nat.zero_le _)
  rw [sum_image (pack_injective hw),sum_product] at h
  have he : (∑ x ∈ skipped a w t q, fee (pack w x)) =
      ∑ x ∈ skipped a w t q, (n-d*x.degree) :=
    sum_congr rfl fun x hx => by simp only [fee,pack_degree hx hw]
  rw [he] at h
  simp only [fee,sum_const,card_range,smul_eq_mul] at h
  refine (Nat.add_le_add_right h _).trans_eq ?_
  have hi : entries t v v ⊆ entries a v v := fun x hx =>
    entry.mpr ⟨(entry.mp hx).1.trans ht,(entry.mp hx).2⟩
  rw [columns,columns,←Nat.mul_add,sum_sdiff hi]

end Aster71.Contact.UpperCut
end
end UnitUpperCut

section UnitScalarLongReserve
-- MidSum
set_option autoImplicit false
set_option maxHeartbeats 1700000
set_option maxRecDepth 16000
noncomputable section
namespace Aster71.Contact.ScalarLongCut
open Finset
open scoped Classical
variable {i j m n r s t y : ℕ}

/-- The integral and its upper endpoint differ by at most one initial height. -/
theorem wedge_sum (h : r ≤ 4*n) :
    (r:ℤ)^2 ≤ 8 * ∑ s ∈ range n, ((r-4*s:ℕ):ℤ) ∧
    8 * ∑ s ∈ range n, ((r-4*s:ℕ):ℤ) ≤ (r:ℤ)^2+8*r := by
  induction n generalizing r with
  | zero =>
    have : r=0 := by omega
    simp [this]
  | succ n ih =>
    rw [sum_range_succ']
    have hp (s : ℕ) : r-4*(s+1)=r-4-4*s := by omega
    simp only [hp,mul_zero,tsub_zero]
    obtain ⟨h₁,h₂⟩ := ih (r:=r-4) (by omega)
    by_cases hr : 4 ≤ r
    · rw [Nat.cast_sub hr] at h₁ h₂
      push_cast at h₁ h₂
      constructor <;> linarith
    have hz : r-4=0 := by omega
    simp only [hz,zero_tsub,Nat.cast_zero,sum_const_zero,zero_add]
    interval_cases r <;> norm_num

def release (r j s : ℕ) := r-j-4*s
def reserve (y r j s : ℕ) := if y ≤ s+j then r-y-4*(s+j-y) else 0

theorem reserve_sum (hy : y ≤ 23600) (hj : j < y) :
    (∑ s ∈ range (30000-j), (reserve y r j s:ℤ)) =
      ∑ s ∈ range ((30000-j)-(y-j)), ((r-y-4*s:ℕ):ℤ) := by
  conv_lhs => rw [show (30000-j)=y-j+((30000-j)-(y-j)) by omega,sum_range_add]
  rw [sum_eq_zero (f:=fun s => (reserve y r j s:ℤ)) (s:=range (y-j)) ?_,zero_add]
  · refine sum_congr rfl fun s hs => ?_
    rw [reserve,ite_eq_left (by omega),show y-j+s+j-y=s by omega]
  intro s hs
  rw [mem_range] at hs
  rw [reserve,ite_eq_right (by omega),Nat.cast_zero]

/-- A lower bound for one row, with parity rounded in opposite directions. -/
def income (y r j : ℤ) := j*(r-j)^2-(j+2)*((r-y)^2+8*(r-y))
theorem row_lower (hy : y ≤ 23600) (hr : 24847 ≤ r) (hr' : r ≤ 45000) (hj : j < y) :
    income y r j ≤ 16 * ∑ _d ∈ range (j/2+1), ∑ s ∈ range (30000-j),
      ((release r j s:ℤ)-(reserve y r j s:ℤ)) := by
  rw [sum_const,card_range,nsmul_eq_mul,sum_sub_distrib,reserve_sum hy hj]
  obtain ⟨h₁,_⟩ := wedge_sum (r:=r-j) (n:=(30000-j)) (by omega)
  obtain ⟨_,h₂⟩ := wedge_sum (r:=r-y) (n:=(30000-j)-(y-j)) (by omega)
  unfold income release
  have hh : (j:ℤ) ≤ 2*((j/2+1:ℕ):ℤ) := by omega
  have hv : 2*((j/2+1:ℕ):ℤ) ≤ (j:ℤ)+2 := by omega
  have h₃ := mul_le_mul_of_nonneg_left h₁ (show (0:ℤ) ≤ 2*((j/2+1:ℕ):ℤ) by omega)
  have h₄ := mul_le_mul_of_nonneg_left h₂ (show (0:ℤ) ≤ 2*((j/2+1:ℕ):ℤ) by omega)
  have h₅ := mul_le_mul_of_nonneg_right hh (sq_nonneg ((r:ℤ)-j))
  have h₆ := mul_le_mul_of_nonneg_right hv
    (show 0 ≤ ((r:ℤ)-y)^2+8*((r:ℤ)-y) by
      have : (0:ℤ) ≤ (r:ℤ)-y := by omega
      positivity)
  rw [Nat.cast_sub (show j ≤ r by omega)] at h₃
  rw [Nat.cast_sub (show y ≤ r by omega)] at h₄
  linarith only [h₃,h₄,h₅,h₆]

/-- Summing the cubic in the pair weight and then the quadratic in height. -/
def prefixIncome (y r l : ℤ) :=
  6*l*(l-1)*r^2-4*r*l*(l-1)*(2*l-1)+3*l^2*(l-1)^2-
    (6*l*(l-1)+24*l)*((r-y)^2+8*(r-y))

theorem row_sum (y r : ℤ) (l : ℕ) :
    12*(∑ j ∈ range l, income y r j) = prefixIncome y r l := by
  induction l with
  | zero => simp [prefixIncome]
  | succ l ih =>
    rw [sum_range_succ,mul_add,ih,Nat.cast_succ]
    unfold prefixIncome income
    ring


def allIncome (y r n : ℤ) : ℤ :=
  let f := fun i => prefixIncome y (r+i) y
  6*n*f 0 + 3*n*(n-1)*(f 1-f 0) + n*(n-1)*(n-2)*(f 2-2*f 1+f 0)

theorem total_sum (r y n : ℕ) :
    72*(∑ i ∈ range n, ∑ j ∈ range y, income y ((r+i:ℕ):ℤ) j) = allIncome y r n := by
  induction n with
  | zero => simp [allIncome]
  | succ i ih =>
    rw [sum_range_succ,mul_add,ih,show (72:ℤ)=6*12 by norm_num,mul_assoc,row_sum]
    unfold allIncome prefixIncome
    push_cast
    ring

def notch (i : ℕ) :=
  if i < 1902 then 20814 else
  if i < 3920 then 18852 else
  if i < 6082 then 16758 else
  if i < 8433 then 14496 else
  if i < 11047 then 12004 else
  if i < 14065 then 9165 else 5674

theorem notch_hi (i : ℕ) : notch i ≤ 23600 := by
  unfold notch
  split_ifs <;> decide

theorem notch_mono : Antitone notch := by
  intro i j hij
  unfold notch
  split_ifs <;> omega

def gainRow (i : ℕ) := ∑ j ∈ range (notch i), income (notch i) ((24847+i:ℕ):ℤ) j

theorem add_band (a n y : ℕ) (ok : ∀ i < n, notch (a+i) = y) :
    72*(∑ i ∈ range (a+n), gainRow i) =
      72*(∑ i ∈ range a, gainRow i) + allIncome y (24847+a:ℕ) n := by
  rw [sum_range_add, mul_add, ← total_sum]
  refine congrArg (_ + ·) (congrArg (72 * ·) (sum_congr rfl fun i hi => ?_))
  rw [gainRow,ok i (mem_range.mp hi), ← Nat.add_assoc]

theorem credit : 16*18698897990438665334 ≤ ∑ i ∈ range 17857,gainRow i := by
  have step0 := add_band 0 1902 20814 (by intro i h; unfold notch; split_ifs <;> omega)
  have step1 := add_band 1902 2018 18852 (by intro i h; unfold notch; split_ifs <;> omega)
  have step2 := add_band 3920 2162 16758 (by intro i h; unfold notch; split_ifs <;> omega)
  have step3 := add_band 6082 2351 14496 (by intro i h; unfold notch; split_ifs <;> omega)
  have step4 := add_band 8433 2614 12004 (by intro i h; unfold notch; split_ifs <;> omega)
  have step5 := add_band 11047 3018 9165 (by intro i h; unfold notch; split_ifs <;> omega)
  have step6 := add_band 14065 3792 5674 (by intro i h; unfold notch; split_ifs <;> omega)
  refine le_of_mul_le_mul_left ?_ (by decide : (0:ℤ)<72)
  rw [show 17857 = 14065+3792 by decide, step6,
      show 14065 = 11047+3018 by decide, step5,
      show 11047 = 8433+2614 by decide, step4,
      show 8433 = 6082+2351 by decide, step3,
      show 6082 = 3920+2162 by decide, step2,
      show 3920 = 1902+2018 by decide, step1,
      show 1902 = 0+1902 by decide, step0]
  rw [sum_range_zero]
  decide +kernel

theorem total_bound :
    (18698897990438665334:ℤ) ≤
      ∑ i ∈ range 17857, ∑ j ∈ range (notch i), ∑ _d ∈ range (j/2+1), ∑ s ∈ range (30000-j),
        ((release (24847+i) j s:ℤ)-(reserve (notch i) (24847+i) j s:ℤ)) := by
  have hh := credit
  unfold gainRow at hh
  have h := sum_le_sum (s:=range 17857) (fun i hi =>
    sum_le_sum (s:=range (notch i)) (fun j hj => row_lower (r:=24847+i) (notch_hi i)
      (by omega) (by rw [mem_range] at hi;omega) (mem_range.mp hj)))
  simp only [←Finset.mul_sum] at h
  exact le_of_mul_le_mul_left (hh.trans h) (by decide : (0:ℤ)<16)

end Aster71.Contact.ScalarLongCut
end
end UnitScalarLongReserve

section UnitScalarLongPoint
-- MidCost
set_option autoImplicit false

section MidCost
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1500000
set_option maxRecDepth 16000
noncomputable section
namespace Aster71.Contact.ScalarLongCut
open MvPolynomial Finset Module Koala73.Geometry Koala73.Loom Koala73.Pivot7101
open Koala73.Geometry.Halyard71
open scoped Classical Pointwise
local notation "Coord" => Fin 4
variable {k : Type} [Field k] {a b c d h i j l m n p q r s t u v w : ℕ}
  {F G H Q R : Form k} {x y : Shape} {α β : k}
local notation "cc" => MvPolynomial.C (σ:=Coord) (R:=Polynomial k)
local notation "xx" => MvPolynomial.X (R:=Polynomial k) (σ:=Coord)

@[irreducible] def allBox := entries 148213 63000 63000
def headroom (n g : ℕ) := n ≤ 130356 ∨ g ≤ 63000-notch (148213-n)
@[irreducible] def kept := allBox.filter fun x => headroom x.degree (x 1+x 2+x 3)
def old (x : Shape) := loss 63000 63000 110060 x
def newFee (x : Shape) :=
  if x.degree ≤ 130356 then old x else
  max (old x) (110060-(x 0+3*(63000-notch (148213-x.degree)-(x 1+x 2+x 3))))
def paid (x : Shape) := if x ∈ kept then newFee x else 0
def diff (x : Shape) : ℤ := (old x:ℤ)-(paid x:ℤ)

theorem full_cost (x : Shape) : 110060-(x 0+3*(63000-ord x)) ≤ old x := by
  rw [ord_eq,old,loss,Tickets.fee,Tickets.saved,Tickets.gain,Tickets.limit]
  exact Nat.sub_le_sub_left (Nat.add_le_add_left
    (le_trans (min_le_right _ _) (le_trans (min_le_left _ _) (le_trans (min_le_left _ _) (min_le_left _ _)))) _) _

abbrev Tag := Σ _i : ℕ, Σ _j : ℕ, ℕ × ℕ
@[irreducible] def gridSet : Finset Tag :=
  (range 17857).sigma fun i => (range (notch i)).sigma fun j =>
    range (j/2+1) ×ˢ range (30000-j)

def point (i j d s : ℕ) : Shape :=
  vec (85213-i+s+j) (63000-s-2*j+d) (j-2*d) d
def toPoint (z : Tag) := point z.1 z.2.1 z.2.2.1 z.2.2.2
def fromPoint (x : Shape) : Tag :=
  ⟨148213-x.degree,x 2+2*x 3,x 3,63000-ord x⟩

theorem box_iff : ⟨i,j,d,s⟩ ∈ gridSet ↔
    i < 17857 ∧ j < (notch i) ∧ d < j/2+1 ∧ s < (30000-j) := by
  unfold gridSet
  simp only [mem_sigma,mem_product,mem_range]

theorem point_props (hi : i < 17857) (hj : j < (notch i)) (hd : d < j/2+1)
    (hs : s < (30000-j)) :
    (point i j d s).degree = 148213-i ∧ ord (point i j d s)=63000-s ∧
    point i j d s 1+point i j d s 2+point i j d s 3=63000-s-j := by
  have hn := notch_hi i
  rw [deg_eq,ord_eq]
  change 85213-i+s+j+(63000-s-2*j+d)+(j-2*d)+d=148213-i ∧
    63000-s-2*j+d+2*(j-2*d)+3*d=63000-s ∧
    63000-s-2*j+d+(j-2*d)+d=63000-s-j
  omega

theorem grid_inverse {z : Tag} (hz : z ∈ gridSet) : fromPoint (toPoint z) = z := by
  rcases z with ⟨i,j,d,s⟩
  obtain ⟨hi,hj,hd,hs⟩ := box_iff.mp hz
  obtain ⟨ha,hw,_⟩ := point_props hi hj hd hs
  change fromPoint (point i j d s) = _
  have hn := notch_hi i
  rw [fromPoint,ha,hw]
  change (⟨148213-(148213-i),j-2*d+2*d,d,63000-(63000-s)⟩ : Tag) = _
  rw [show 148213-(148213-i)=i by omega,show j-2*d+2*d=j by omega,
    show 63000-(63000-s)=s by omega]

theorem mapped : gridSet.image toPoint ⊆ allBox := by
  intro x hx
  obtain ⟨⟨i,j,d,s⟩,hz,rfl⟩ := mem_image.mp hx
  obtain ⟨hi,hj,hd,hs⟩ := box_iff.mp hz
  obtain ⟨ha,hw,_⟩ := point_props hi hj hd hs
  rw [allBox]
  refine entry.mpr ⟨ha.trans_le (Nat.sub_le ..),hw.trans_le (Nat.sub_le ..),?_⟩
  have hn := notch_hi i
  change d ≤ 63000
  omega

theorem covered (hx : x ∈ allBox) (ht : 130356 < x.degree)
    (hj : x 2+2*x 3 < notch (148213-x.degree)) (hs : 63000-ord x < 30000-(x 2+2*x 3)) :
    x ∈ gridSet.image toPoint := by
  have hn := notch_hi (148213-x.degree)
  rw [allBox] at hx
  obtain ⟨ha,hw,_⟩ := entry.mp hx
  refine mem_image.mpr ⟨fromPoint x,box_iff.mpr (by omega),?_⟩
  simp only [fromPoint,toPoint,point]
  rw [deg_eq,ord_eq]
  rw [deg_eq] at ht ha
  rw [ord_eq] at hs hw

  have he : vec (x 0) (x 1) (x 2) (x 3) = x := by
    ext j
    fin_cases j <;> rfl
  refine Eq.trans ?_ he
  congr 1 <;> omega

theorem off_grid (hx : x ∈ allBox) (hz : x ∉ gridSet.image toPoint) :
    0 ≤ diff x := by
  have ho := full_cost x
  have hw := (entry.mp (show x ∈ entries 148213 63000 63000 by rwa [allBox] at hx)).2.1
  rw [diff,paid]
  split
  · rename_i hk
    rw [kept] at hk
    obtain ⟨_,hg⟩ := mem_filter.mp hk
    rw [newFee]
    split
    · omega
    rename_i ht
    have h := fun h₁ h₂ => hz (covered hx (by omega) h₁ h₂)
    have hn := notch_hi (148213-x.degree)
    unfold headroom at hg
    have he := deg_eq x
    simp only [ord_eq] at h ho hw
    by_cases hj : x 2+2*x 3 < notch (148213-x.degree)
    · have hs : 30000-(x 2+2*x 3) ≤ 63000-(x 1+2*x 2+3*x 3) := le_of_not_gt (h hj)
      omega
    omega
  omega

theorem on_grid (hi : i < 17857) (hj : j < (notch i)) (hd : d < j/2+1)
    (hs : s < (30000-j)) :
    (release (24847+i) j s:ℤ)-(reserve (notch i) (24847+i) j s:ℤ) ≤ diff (point i j d s) := by
  obtain ⟨ha,hw,hg⟩ := point_props hi hj hd hs
  have ho := full_cost (point i j d s)
  rw [hw] at ho
  have hj₀ : point i j d s 0=85213-i+s+j := rfl
  rw [hj₀] at ho
  have h₀ : point i j d s ∈ allBox := mapped
    (mem_image.mpr ⟨⟨i,j,d,s⟩,box_iff.mpr ⟨hi,hj,hd,hs⟩,rfl⟩)
  have hn := notch_hi i
  have hi₀ : 148213-(148213-i) = i := by omega
  have hk : point i j d s ∈ kept ↔ (notch i) ≤ s+j := by
    rw [kept,mem_filter,headroom,ha,hg,hi₀]
    exact ⟨fun h => by omega,fun h => ⟨h₀,by omega⟩⟩
  rw [diff,paid,release,reserve,newFee,hj₀,hg,ha,hi₀,ite_eq_right (by omega : ¬148213-i ≤ 130356)]
  by_cases h : (notch i) ≤ s+j
  · rw [ite_eq_left h,ite_eq_left (hk.mpr h)]
    omega
  rw [ite_eq_right h,ite_eq_right (mt hk.mp h)]
  omega

theorem cost_drop :
    (18698897990438665334:ℤ) ≤ ∑ x ∈ allBox, diff x := by
  have hh : Set.InjOn toPoint ↑gridSet := fun x hx y hy h =>
    (grid_inverse hx).symm.trans ((congrArg fromPoint h).trans (grid_inverse hy))
  refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg (f:=diff)
    mapped (fun _ hx hn => off_grid hx hn))
  rw [sum_image hh]
  refine le_trans ?_ (show (∑ i ∈ range 17857, ∑ j ∈ range (notch i), ∑ d ∈ range (j/2+1), ∑ s ∈ range (30000-j), diff (point i j d s)) ≤ ∑ z ∈ gridSet, diff (toPoint z) from ?_)
  swap
  · unfold gridSet
    simp only [Finset.sum_sigma,Finset.sum_product,toPoint,le_refl]
  refine total_bound.trans (sum_le_sum fun i hi => sum_le_sum fun j hj =>
    sum_le_sum fun d hd => sum_le_sum fun s hs => ?_)
  exact on_grid (mem_range.mp hi) (mem_range.mp hj) (mem_range.mp hd) (mem_range.mp hs)

theorem charge_drop :
    18698897990438665334 + ∑ x ∈ kept, newFee x ≤ cost 148213 63000 63000 110060 := by
  have h := cost_drop
  have hp : ∑ x ∈ allBox, paid x = ∑ x ∈ kept, newFee x := by
    have hk : kept ⊆ allBox := by rw [kept];exact filter_subset _ _
    rw [←sum_subset hk (f:=paid) (fun x _ hx => by rw [paid,ite_eq_right hx])]
    exact sum_congr rfl fun x hx => by rw [paid,ite_eq_left hx]
  rw [show cost 148213 63000 63000 110060 = ∑ x ∈ allBox, old x from by rw [allBox];rfl,←hp]
  unfold diff at h
  rw [sum_sub_distrib,←Nat.cast_sum,←Nat.cast_sum] at h
  omega
end Aster71.Contact.ScalarLongCut
end
end MidCost

section MidBridge
set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option maxRecDepth 16000
noncomputable section
namespace Aster71.Contact.ScalarLongCut
open Aster71.Contact.UpperCut (lost_bound skipped skipped_iff)
open MvPolynomial Finset Module Koala73.Geometry Koala73.Loom Koala73.Pivot7101
open Koala73.Geometry.Halyard71
open scoped Classical Pointwise
local notation "Coord" => Fin 4
variable {k : Type} [Field k] {a b c d h i j l m n p q r t u v w : ℕ}
  {F G H Q R : Form k} {x y : Shape} {α β : k}
local notation "cc" => MvPolynomial.C (σ:=Coord) (R:=Polynomial k)
local notation "xx" => MvPolynomial.X (R:=Polynomial k) (σ:=Coord)


def offset (n : ℕ) := if n ≤ 130356 then 0 else n-(63000-notch (148213-n))
def tiles := kept

theorem tile : x ∈ tiles ↔ x.degree ≤ 148213 ∧ ord x ≤ 63000 ∧
    x 3 ≤ 63000 ∧ headroom x.degree (x 1+x 2+x 3) := by
  rw [tiles,kept,allBox,mem_filter,entry,headroom]
  tauto

def charge (m : ℕ) (x : Shape) :=
  let i := offset x.degree
  Tickets.fee 63000 63000 (m-i) (x 0-i) (x 1) (x 2) (x 3)

def bill (m : ℕ) := ∑ x ∈ tiles,charge m x
def keys (m : ℕ) := tiles.sigma (fun x => range (charge m x))
theorem keys_card (m : ℕ) : (keys m).card = bill m := by
  simp [keys,card_sigma,bill]

def targets (α : k) (m : ℕ) : Submodule k (Image α m) :=
  Submodule.span k (Set.range fun j : ↥(keys m) => col α m j.val.1 j.val.2)

instance finite_targets : Module.Finite k (targets α m) :=
  Module.Finite.span_of_finite _ (Set.finite_range _)

theorem targets_bound (α : k) (m : ℕ) :
    finrank k (targets α m) ≤ bill m := by
  rw [targets,←keys_card,←Fintype.card_coe]
  refine (finrank_span_le_card _).trans ?_
  rw [Set.toFinset_card]
  exact Fintype.card_range_le _

theorem key_mem (hx : x ∈ tiles) (hi : i < charge m x) (α : k) :
    col α m x i ∈ targets α m :=
  Submodule.subset_span (Set.mem_range.mpr
    ⟨⟨⟨x,i⟩,mem_sigma.mpr ⟨hx,mem_range.mpr hi⟩⟩,rfl⟩)

theorem raw_tile (α : k) (h m : ℕ) (ha : a+b+c+d ≤ 148213) (hw : b+2*c+3*d ≤ 63000)
    (hd : d ≤ 63000) (htop : headroom (a+b+c+d) (b+c+d)) : project α m ((unitJet α).raw h a b c d) ∈ targets α m := by

  let q := a+b+c+d
  let i := offset q
  have hi : i ≤ a := by
    unfold i offset q
    unfold headroom at htop
    split <;> omega
  let J := unitJet α
  let U := (targets α m).comap (project α m)
  let V := U.comap ((homogeneousComponent q).restrictScalars k)
  let coveredSubspace := V.comap (LinearMap.mulLeft k (J.u^i))
  have raw (h a b c d : ℕ) : J.u^i * J.raw h a b c d = J.raw h (i+a) b c d := by
    simp only [Jet.raw,pow_add]
    ring
  have hz : ∀ v, J.t^(m-i) ∣ v → v ∈ coveredSubspace := by
    intro v hv
    change project α m (homogeneousComponent q (J.u^i * v)) ∈ targets α m
    have hh : project α m (homogeneousComponent q (J.u^i * v)) = 0 := by
      rw [project_zero]
      have hh : J.t^m ∣ J.u^i * v := by
        refine (pow_dvd_pow _ (show m ≤ i+(m-i) by omega)).trans ?_
        rw [pow_add]
        exact mul_dvd_mul (pow_dvd_pow_of_dvd (contact α).first _) hv
      change lineX α^m ∣ _ at hh
      rw [lineX,←map_pow,C_dvd_iff_dvd_coeff] at hh ⊢
      intro x
      rw [coeff_homogeneousComponent]
      split
      · exact hh x
      exact dvd_zero _
    rw [hh]
    exact Submodule.zero_mem _
  have hs : ∀ h a b c d,b+2*c+3*d ≤ 63000 → d ≤ 63000 →
      h < Tickets.fee 63000 63000 (m-i) a b c d →
      J.raw h a b c d ∈ coveredSubspace := by
    intro h a b c d hw hd hh
    change project α m (homogeneousComponent q (J.u^i * J.raw h a b c d)) ∈ targets α m
    rw [raw,homogeneousComponent_of_mem (raw_hom ..)]
    split
    · rename_i he
      have heq : i+a+b+c+d = q := by omega
      refine key_mem (x:=vec (i+a) b c d) (tile.mpr ?_) ?_ α
      · have he' : headroom (i+a+b+c+d) (b+c+d) := by
          have : q ≤ 130356 ∨ i = q-(63000-notch (148213-q)) := by unfold i offset;split <;> omega
          unfold headroom
          rw [heq]
          omega
        have hq : q ≤ 148213 := ha
        rw [deg_eq,ord_eq]
        exact ⟨show i+a+b+c+d ≤ 148213 by omega,hw,hd,he'⟩
      rw [charge,deg_eq]
      change h < Tickets.fee 63000 63000 (m-offset (i+a+b+c+d)) (i+a-offset (i+a+b+c+d)) b c d
      rw [heq,show offset q = i by rfl,Nat.add_sub_cancel_left]
      exact hh
    rw [map_zero]
    exact Submodule.zero_mem _
  have hh := Tickets.reduce (h:=h) (a:=a-i) (contact α) hz hs hw hd
  change project α m (homogeneousComponent q (J.u^i * J.raw h (a-i) b c d)) ∈ targets α m at hh
  rw [raw,Nat.add_sub_of_le hi] at hh
  rwa [homogeneousComponent_eq_self (raw_hom ..)] at hh

theorem raw_times (α : k) (h m : ℕ) (ha : a+b+c+d ≤ 148213) (hw : b+2*c+3*d ≤ 63000)
    (hd : d ≤ 63000) (htop : headroom (a+b+c+d) (b+c+d)) (P : Polynomial k) :
    project α m (cc P*(unitJet α).raw h a b c d) ∈ targets α m := by
  induction P using Polynomial.induction_on generalizing h with
  | C x =>
    rw [←inner_smul,map_smul]
    exact Submodule.smul_mem _ _ (raw_tile α h m ha hw hd htop)
  | add P Q ih ih' =>
    rw [map_add,add_mul,map_add]
    exact Submodule.add_mem _ (ih h) (ih' h)
  | monomial i x ih =>
    rw [pow_succ,←mul_assoc,map_mul cc]
    have he (Q : Form k) : Q*cc Polynomial.X*(unitJet α).raw h a b c d =
        Q*(unitJet α).raw (h+1) a b c d + α • (Q*(unitJet α).raw h a b c d) := by
      rw [raw_succ,inner_smul,lineX,localX,map_sub]
      ring
    rw [he,map_add,map_smul]
    exact Submodule.add_mem _ (ih _) (Submodule.smul_mem _ _ (ih _))

theorem shifted_times (α β : k) (m : ℕ) (ha : a+b+c+d ≤ 148213) (hw : b+2*c+3*d ≤ 63000)
    (hd : d ≤ 63000) (htop : headroom (a+b+c+d) (b+c+d)) (P : Polynomial k) :
    project α m (cc P*(cc (Polynomial.C β)+lead α)^a*(xx 0)^b*(-xx 1)^c*(xx 2)^d) ∈
      targets α m := by
  rw [add_comm _ (lead α),add_pow,mul_sum,sum_mul,sum_mul,sum_mul,map_sum]
  refine Submodule.sum_mem _ fun i hi => ?_
  have hi' : i ≤ a := Nat.le_of_lt_succ (mem_range.mp hi)
  have ht := raw_times α 0 m (a:=i) (by omega : i+b+c+d ≤ 148213) hw hd
    (by
      rcases htop with hl|hg
      · exact Or.inl (by omega)
      exact Or.inr (hg.trans (Nat.sub_le_sub_left (notch_mono
        (show 148213-(a+b+c+d) ≤ 148213-(i+b+c+d) by omega)) 63000)))
    (P*Polynomial.C β^(a-i)*(a.choose i:Polynomial k))
  rw [map_mul cc,map_mul cc,map_pow cc,map_natCast cc] at ht
  simp only [unitJet,Jet.raw,pow_zero,one_mul] at ht
  convert ht using 2
  ring

theorem mono_tile (α β : k) (m : ℕ) (hx : x ∈ tiles) (P : Polynomial k) :
    channel α β m (monomial x P) ∈ targets α m := by
  obtain ⟨ha,hw,hl,htop⟩ := tile.mp hx
  rw [deg_eq] at ha
  rw [ord_eq] at hw
  rw [deg_eq] at htop
  change project α m (tube α β (monomial x P)) ∈ _
  rw [mono_eq]
  simp only [map_mul (tube α β),map_pow (tube α β),tube_C,tube_X,Matrix.cons_val]
  have ht := shifted_times α β m ha hw hl htop (P*2^(x 2)*6^(x 3))
  rw [map_mul cc,map_mul cc,map_pow cc,map_pow cc,map_ofNat cc,map_ofNat cc] at ht
  change project α m (cc P * (cc (Polynomial.C β)+lead α)^(x 0) * xx 0^(x 1) *
    (-2*xx 1)^(x 2)*(6*xx 2)^(x 3)) ∈ _
  rw [show -2*xx 1=2*(-xx 1) by ring,mul_pow,mul_pow]
  convert ht using 2
  ring

variable {ι : Type} {pin msg : ι → k}
def collect (k : Type) [Field k] (d n : ℕ) :=
  seriesSpace k tiles (fun x => n-d*x.degree)

def heightSum (d n : ℕ) := ∑ x ∈ tiles,(n-d*x.degree)
instance collect_finite : Module.Finite k (collect k d n) := space_finite

theorem collect_physical : collect k d n ≤ physical k 148213 63000 63000 d n := by
  intro F hF
  apply series_mem.mpr
  intro x hx
  obtain ⟨ha,hb⟩ := series_mem.mp hF x hx
  rw [tiles,kept,allBox] at ha
  exact ⟨(mem_filter.mp ha).1,hb⟩

theorem collected (α β : k) (m d n : ℕ) :
    (collect k d n).map (channel α β m) ≤ targets α m := by
  rintro _ ⟨F,hF,rfl⟩
  rw [F.as_sum,map_sum]
  exact Submodule.sum_mem _ fun x hx => mono_tile α β m (series_mem.mp hF x hx).1 _

theorem estimate [Fintype ι] (pin msg : ι → k) (m d n : ℕ) :
    heightSum d n ≤ Fintype.card ι * bill m + finrank k (vault pin msg m 148213 63000 63000 d n) := by
  rw [show heightSum d n = finrank k (collect k d n) from (series_dim ..).symm]
  refine (simultaneous (P:=fun i => Image (pin i) m) (V:=collect k d n)
    (W:=vault pin msg m 148213 63000 63000 d n) (fun i => channel (pin i) (msg i) m)
    (fun G hG he => mem_vault.mpr
      ⟨collect_physical hG,fun i => channel_ker.mp (LinearMap.mem_ker.mpr (he i))⟩)).trans ?_
  apply Nat.add_le_add_right
  rw [←card_univ,←smul_eq_mul,←sum_const]
  exact sum_le_sum fun i _ =>
    (Submodule.finrank_mono (collected ..)).trans (targets_bound ..)


/-- After factoring out the shared first power, only the bound on single
slots can increase the local charge. -/
theorem fee_lift (hx : x ∈ tiles) : charge 110060 x ≤ newFee x := by
  have h := tile.mp hx
  unfold headroom at h
  rw [charge,newFee,old,loss]
  simp only [Tickets.fee,Tickets.saved,Tickets.gain,offset]
  rw [deg_eq] at h ⊢
  split
  · simp
  omega

theorem saving : bill 110060 + 18698897990438665334 ≤ cost 148213 63000 63000 110060 := by
  rw [add_comm]
  refine le_trans (Nat.add_le_add_left (sum_le_sum (s:=tiles) (fun x hx => fee_lift hx)) _) ?_
  exact charge_drop

theorem corner_bound [Fintype ι] (pin msg : ι → k) (d n : ℕ) :
    columns 148213 63000 63000 d n + 3*columns 146311 20813 20813 d n +
      3*columns 144293 18851 18851 d n +
      3*columns 142131 16757 16757 d n +
      3*columns 139780 14495 14495 d n +
      3*columns 137166 12003 12003 d n +
      3*columns 134148 9164 9164 d n +
      3*columns 130356 5673 5673 d n +
      Fintype.card ι * 18698897990438665334 ≤
    3*columns 148213 20813 20813 d n +
      3*columns 146311 18851 18851 d n +
      3*columns 144293 16757 16757 d n +
      3*columns 142131 14495 14495 d n +
      3*columns 139780 12003 12003 d n +
      3*columns 137166 9164 9164 d n +
      3*columns 134148 5673 5673 d n +
      Fintype.card ι * cost 148213 63000 63000 110060 +
      finrank k (vault pin msg 110060 148213 63000 63000 d n) := by
  have he := estimate pin msg 110060 d n
  have hs := Nat.mul_le_mul_left (Fintype.card ι) saving
  rw [Nat.mul_add] at hs
  have hl0 := lost_bound (by decide : 63000 ≤ 146311) (by decide : 146311 ≤ 148213)
    (by decide : 42186+20813+1=63000) d n
  have hl1 := lost_bound (by decide : 63000 ≤ 144293) (by decide : 144293 ≤ 146311)
    (by decide : 44148+18851+1=63000) d n
  have hl2 := lost_bound (by decide : 63000 ≤ 142131) (by decide : 142131 ≤ 144293)
    (by decide : 46242+16757+1=63000) d n
  have hl3 := lost_bound (by decide : 63000 ≤ 139780) (by decide : 139780 ≤ 142131)
    (by decide : 48504+14495+1=63000) d n
  have hl4 := lost_bound (by decide : 63000 ≤ 137166) (by decide : 137166 ≤ 139780)
    (by decide : 50996+12003+1=63000) d n
  have hl5 := lost_bound (by decide : 63000 ≤ 134148) (by decide : 134148 ≤ 137166)
    (by decide : 53835+9164+1=63000) d n
  have hl6 := lost_bound (by decide : 63000 ≤ 130356) (by decide : 130356 ≤ 134148)
    (by decide : 57326+5673+1=63000) d n
  have hx : (∑ x ∈ allBox \ kept, (n-d*x.degree)) +
      heightSum d n = columns 148213 63000 63000 d n := by
    have hk : kept ⊆ allBox := by rw [kept];exact filter_subset ..
    rw [heightSum,tiles,sum_sdiff hk,columns,allBox]
  have hu : allBox \ kept ⊆ skipped 148213 63000 146311 42186 ∪
      skipped 146311 63000 144293 44148 ∪
      skipped 144293 63000 142131 46242 ∪
      skipped 142131 63000 139780 48504 ∪
      skipped 139780 63000 137166 50996 ∪
      skipped 137166 63000 134148 53835 ∪
      skipped 134148 63000 130356 57326 := by
    intro x h
    rw [kept,mem_sdiff,mem_filter] at h
    obtain ⟨h,h'⟩ := h
    have hn : ¬headroom x.degree (x 1+x 2+x 3) := fun g => h' ⟨h,g⟩
    rw [allBox,entry] at h
    simp only [mem_union,skipped_iff]
    unfold headroom notch at hn
    split_ifs at hn <;> omega
  have hh := sum_le_sum_of_subset_of_nonneg (f:=fun x => n-d*x.degree)
    hu (fun _ _ _ => Nat.zero_le _)
  have sum_union_le (A B : Finset Shape) (f : Shape → ℕ) :
      ∑ x ∈ A ∪ B, f x ≤ ∑ x ∈ A, f x + ∑ x ∈ B, f x := by
    rw [← Finset.sum_union_inter (f:=f) (s₁:=A) (s₂:=B)]
    exact Nat.le_add_right ..
  have hm1 := sum_union_le (skipped 148213 63000 146311 42186)
    (skipped 146311 63000 144293 44148) (fun x => n-d*x.degree)
  have hm2 := sum_union_le (skipped 148213 63000 146311 42186 ∪ skipped 146311 63000 144293 44148)
    (skipped 144293 63000 142131 46242) (fun x => n-d*x.degree)
  have hm3 := sum_union_le (skipped 148213 63000 146311 42186 ∪ skipped 146311 63000 144293 44148 ∪ skipped 144293 63000 142131 46242)
    (skipped 142131 63000 139780 48504) (fun x => n-d*x.degree)
  have hm4 := sum_union_le (skipped 148213 63000 146311 42186 ∪ skipped 146311 63000 144293 44148 ∪ skipped 144293 63000 142131 46242 ∪ skipped 142131 63000 139780 48504)
    (skipped 139780 63000 137166 50996) (fun x => n-d*x.degree)
  have hm5 := sum_union_le (skipped 148213 63000 146311 42186 ∪ skipped 146311 63000 144293 44148 ∪ skipped 144293 63000 142131 46242 ∪ skipped 142131 63000 139780 48504 ∪ skipped 139780 63000 137166 50996)
    (skipped 137166 63000 134148 53835) (fun x => n-d*x.degree)
  have hm6 := sum_union_le (skipped 148213 63000 146311 42186 ∪ skipped 146311 63000 144293 44148 ∪ skipped 144293 63000 142131 46242 ∪ skipped 142131 63000 139780 48504 ∪ skipped 139780 63000 137166 50996 ∪ skipped 137166 63000 134148 53835)
    (skipped 134148 63000 130356 57326) (fun x => n-d*x.degree)
  omega

end Aster71.Contact.ScalarLongCut
end
end MidBridge
end UnitScalarLongPoint

section UnitSliceSum
set_option autoImplicit false
set_option maxHeartbeats 1700000
set_option maxRecDepth 16000
noncomputable section
namespace Aster71.Contact.UpperCut
open Finset
open scoped Classical
variable {i j m n r s t y : ℕ}

/-- The integral and its upper endpoint differ by at most one initial height. -/
theorem wedge_sum (h : r ≤ 4*n) :
    (r:ℤ)^2 ≤ 8 * ∑ s ∈ range n, ((r-4*s:ℕ):ℤ) ∧
    8 * ∑ s ∈ range n, ((r-4*s:ℕ):ℤ) ≤ (r:ℤ)^2+8*r := by
  induction n generalizing r with
  | zero =>
    have : r=0 := by omega
    simp [this]
  | succ n ih =>
    rw [sum_range_succ']
    have hp (s : ℕ) : r-4*(s+1)=r-4-4*s := by omega
    simp only [hp,mul_zero,tsub_zero]
    obtain ⟨h₁,h₂⟩ := ih (r:=r-4) (by omega)
    by_cases hr : 4 ≤ r
    · rw [Nat.cast_sub hr] at h₁ h₂
      push_cast at h₁ h₂
      constructor <;> linarith
    have hz : r-4=0 := by omega
    simp only [hz,zero_tsub,Nat.cast_zero,sum_const_zero,zero_add]
    interval_cases r <;> norm_num

def release (r j s : ℕ) := r-j-4*s
def reserve (y r j s : ℕ) := if y ≤ s+j then r-y-4*(s+j-y) else 0

theorem reserve_sum (hy : y ≤ 23000) (hj : j < y) :
    (∑ s ∈ range (30000-j), (reserve y r j s:ℤ)) =
      ∑ s ∈ range ((30000-j)-(y-j)), ((r-y-4*s:ℕ):ℤ) := by
  conv_lhs => rw [show (30000-j)=y-j+((30000-j)-(y-j)) by omega,sum_range_add]
  rw [sum_eq_zero (f:=fun s => (reserve y r j s:ℤ)) (s:=range (y-j)) ?_,zero_add]
  · refine sum_congr rfl fun s hs => ?_
    rw [reserve,ite_eq_left (by omega),show y-j+s+j-y=s by omega]
  intro s hs
  rw [mem_range] at hs
  rw [reserve,ite_eq_right (by omega),Nat.cast_zero]

/-- A lower bound for one row, with parity rounded in opposite directions. -/
def income (y r j : ℤ) := j*(r-j)^2-(j+2)*((r-y)^2+8*(r-y))
theorem row_lower (hy : y ≤ 23000) (hr : 26030 ≤ r) (hr' : r ≤ 41000) (hj : j < y) :
    income y r j ≤ 16 * ∑ _d ∈ range (j/2+1), ∑ s ∈ range (30000-j),
      ((release r j s:ℤ)-(reserve y r j s:ℤ)) := by
  rw [sum_const,card_range,nsmul_eq_mul,sum_sub_distrib,reserve_sum hy hj]
  obtain ⟨h₁,_⟩ := wedge_sum (r:=r-j) (n:=(30000-j)) (by omega)
  obtain ⟨_,h₂⟩ := wedge_sum (r:=r-y) (n:=(30000-j)-(y-j)) (by omega)
  unfold income release
  have hh : (j:ℤ) ≤ 2*((j/2+1:ℕ):ℤ) := by omega
  have hv : 2*((j/2+1:ℕ):ℤ) ≤ (j:ℤ)+2 := by omega
  have h₃ := mul_le_mul_of_nonneg_left h₁ (show (0:ℤ) ≤ 2*((j/2+1:ℕ):ℤ) by omega)
  have h₄ := mul_le_mul_of_nonneg_left h₂ (show (0:ℤ) ≤ 2*((j/2+1:ℕ):ℤ) by omega)
  have h₅ := mul_le_mul_of_nonneg_right hh (sq_nonneg ((r:ℤ)-j))
  have h₆ := mul_le_mul_of_nonneg_right hv
    (show 0 ≤ ((r:ℤ)-y)^2+8*((r:ℤ)-y) by
      have : (0:ℤ) ≤ (r:ℤ)-y := by omega
      positivity)
  rw [Nat.cast_sub (show j ≤ r by omega)] at h₃
  rw [Nat.cast_sub (show y ≤ r by omega)] at h₄
  linarith only [h₃,h₄,h₅,h₆]

/-- Summing the cubic in the pair weight and then the quadratic in height. -/
def prefixIncome (y r l : ℤ) :=
  6*l*(l-1)*r^2-4*r*l*(l-1)*(2*l-1)+3*l^2*(l-1)^2-
    (6*l*(l-1)+24*l)*((r-y)^2+8*(r-y))

theorem row_sum (y r : ℤ) (l : ℕ) :
    12*(∑ j ∈ range l, income y r j) = prefixIncome y r l := by
  induction l with
  | zero => simp [prefixIncome]
  | succ l ih =>
    rw [sum_range_succ,mul_add,ih,Nat.cast_succ]
    unfold prefixIncome income
    ring


def allIncome (y r n : ℤ) : ℤ :=
  let f := fun i => prefixIncome y (r+i) y
  6*n*f 0 + 3*n*(n-1)*(f 1-f 0) + n*(n-1)*(n-2)*(f 2-2*f 1+f 0)

theorem total_sum (r y n : ℕ) :
    72*(∑ i ∈ range n, ∑ j ∈ range y, income y ((r+i:ℕ):ℤ) j) = allIncome y r n := by
  induction n with
  | zero => simp [allIncome]
  | succ i ih =>
    rw [sum_range_succ,mul_add,ih,show (72:ℤ)=6*12 by norm_num,mul_assoc,row_sum]
    unfold allIncome prefixIncome
    push_cast
    ring

def notch (i : ℕ) := if i < 4085 then 22368 else if i < 8823 then 17886 else 12415

theorem notch_hi (i : ℕ) : notch i ≤ 23000 := by
  unfold notch
  split_ifs <;> decide

theorem notch_mono : Antitone notch := by
  intro i j hij
  unfold notch
  split_ifs <;> omega

def gainRow (i : ℕ) := ∑ j ∈ range (notch i), income (notch i) ((26030+i:ℕ):ℤ) j

theorem credit : 16*28345171074405416078 ≤ ∑ i ∈ range 14833,gainRow i := by
  rw [show 14833=4085+(4738+6010) by decide,sum_range_add,sum_range_add]
  have h₀ := total_sum 26030 22368 4085
  have h₁ := total_sum 30115 17886 4738
  have h₂ := total_sum 34853 12415 6010
  have g₀ : ∑ i ∈ range 4085, gainRow i =
      ∑ i ∈ range 4085, ∑ j ∈ range 22368, income 22368 ((26030+i:ℕ):ℤ) j := by
    refine sum_congr rfl fun i hi => ?_
    have hh : notch i = 22368 := ite_eq_left (mem_range.mp hi)
    rw [gainRow,hh]
    rfl
  have g₁ : ∑ i ∈ range 4738, gainRow (4085+i) =
      ∑ i ∈ range 4738, ∑ j ∈ range 17886, income 17886 ((30115+i:ℕ):ℤ) j := by
    refine sum_congr rfl fun i hi => ?_
    have hh : notch (4085+i) = 17886 := by
      rw [mem_range] at hi
      unfold notch
      split_ifs <;> omega
    rw [gainRow,hh,show 26030+(4085+i)=30115+i by omega]
    rfl
  have g₂ : ∑ i ∈ range 6010, gainRow (4085+(4738+i)) =
      ∑ i ∈ range 6010, ∑ j ∈ range 12415, income 12415 ((34853+i:ℕ):ℤ) j := by
    refine sum_congr rfl fun i hi => ?_
    have hh : notch (4085+(4738+i)) = 12415 := by unfold notch;split_ifs <;> omega
    rw [gainRow,hh,show 26030+(4085+(4738+i))=34853+i by omega]
    rfl
  rw [g₀,g₁,g₂]
  have ht : 72*(16*28345171074405416078:ℤ) ≤
      allIncome 22368 26030 4085 + allIncome 17886 30115 4738 + allIncome 12415 34853 6010 := by
    decide +kernel
  refine le_of_mul_le_mul_left ?_ (by decide : (0:ℤ)<72)
  norm_num only [Nat.cast_ofNat] at h₀ h₁ h₂
  rw [mul_add,mul_add,h₀,h₁,h₂,← add_assoc]
  exact ht

theorem total_bound :
    (28345171074405416078:ℤ) ≤
      ∑ i ∈ range 14833, ∑ j ∈ range (notch i), ∑ _d ∈ range (j/2+1), ∑ s ∈ range (30000-j),
        ((release (26030+i) j s:ℤ)-(reserve (notch i) (26030+i) j s:ℤ)) := by
  have hh := credit
  unfold gainRow at hh
  have h := sum_le_sum (s:=range 14833) (fun i hi =>
    sum_le_sum (s:=range (notch i)) (fun j hj => row_lower (r:=26030+i) (notch_hi i)
      (by omega) (by rw [mem_range] at hi;omega) (mem_range.mp hj)))
  simp only [←Finset.mul_sum] at h
  exact le_of_mul_le_mul_left (hh.trans h) (by decide : (0:ℤ)<16)

end Aster71.Contact.UpperCut
end
end UnitSliceSum

section UnitJointBridge
set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option maxRecDepth 16000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Contact.JointSeed
open MvPolynomial Finset Module Koala73.Geometry Koala73.Loom Koala73.Pivot7101
open Layers Raw Census Koala73.Geometry.Halyard71
open scoped Classical Pointwise
local notation "Coord" => Fin 4
variable {k : Type} [Field k] {a b c d e f h i j l m n p q r t u v w : ℕ}
  {F G H Q R : Form k} {x y : Shape} {α β : k}
local notation "cc" => MvPolynomial.C (σ:=Coord) (R:=Polynomial k)
local notation "xx" => MvPolynomial.X (R:=Polynomial k) (σ:=Coord)

/-- Retain the exponents with n + b + c + d ≤ 309. Decreasing the first
exponent preserves this inequality, as required by translation. -/
def topCap (n : ℕ) := 309-n

theorem top_anti : Antitone topCap := by
  intro i j hij
  unfold topCap
  omega

def offset (n : ℕ) := if n ≤ 203 then 0 else n-topCap n

def headroom (n g : ℕ) : Prop := n ≤ 203 ∨ g ≤ topCap n
instance : Decidable (headroom n m) := by unfold headroom; infer_instance

def tiles := (entries 247 106 29).filter
  (fun x => x 2 + x 3 ≤ 46 ∧ headroom x.degree (x 1+x 2+x 3))

theorem tile : x ∈ tiles ↔ x.degree ≤ 247 ∧ ord x ≤ 106 ∧
    x 3 ≤ 29 ∧ x 2 + x 3 ≤ 46 ∧ headroom x.degree (x 1+x 2+x 3) := by
  rw [tiles,mem_filter,entry]
  tauto

def charge (m : ℕ) (x : Shape) :=
  let i := offset x.degree
  Tickets.Joint.fee 106 29 46 (m-i) (x 0-i) (x 1) (x 2) (x 3)

def bill (m : ℕ) := ∑ x ∈ tiles,charge m x
def keys (m : ℕ) := tiles.sigma (fun x => range (charge m x))
theorem keys_card (m : ℕ) : (keys m).card = bill m := by
  simp [keys,card_sigma,bill]

def targets (α : k) (m : ℕ) : Submodule k (Image α m) :=
  Submodule.span k (Set.range fun j : ↥(keys m) => col α m j.val.1 j.val.2)

instance finite_targets : Module.Finite k (targets α m) :=
  Module.Finite.span_of_finite _ (Set.finite_range _)

theorem targets_bound (α : k) (m : ℕ) :
    finrank k (targets α m) ≤ bill m := by
  rw [targets,←keys_card,←Fintype.card_coe]
  refine (finrank_span_le_card _).trans ?_
  rw [Set.toFinset_card]
  exact Fintype.card_range_le _

theorem key_mem (hx : x ∈ tiles) (hi : i < charge m x) (α : k) :
    col α m x i ∈ targets α m :=
  Submodule.subset_span (Set.mem_range.mpr
    ⟨⟨⟨x,i⟩,mem_sigma.mpr ⟨hx,mem_range.mpr hi⟩⟩,rfl⟩)

theorem raw_tile (α : k) (h m : ℕ) (ha : a+b+c+d ≤ 247) (hw : b+2*c+3*d ≤ 106)
    (hd : d ≤ 29) (hc : c+d ≤ 46) (htop : headroom (a+b+c+d) (b+c+d)) : project α m ((unitJet α).raw h a b c d) ∈ targets α m := by

  let q := a+b+c+d
  let i := offset q
  have hi : i ≤ a := by
    unfold i offset q
    unfold headroom at htop
    split <;> omega
  let J := unitJet α
  let U := (targets α m).comap (project α m)
  let V := U.comap ((homogeneousComponent q).restrictScalars k)
  let coveredSubspace := V.comap (LinearMap.mulLeft k (J.u^i))
  have raw (h a b c d : ℕ) : J.u^i * J.raw h a b c d = J.raw h (i+a) b c d := by
    simp only [Jet.raw,pow_add]
    ring
  have hz : ∀ v, J.t^(m-i) ∣ v → v ∈ coveredSubspace := by
    intro v hv
    change project α m (homogeneousComponent q (J.u^i * v)) ∈ targets α m
    have hh : project α m (homogeneousComponent q (J.u^i * v)) = 0 := by
      rw [project_zero]
      have hh : J.t^m ∣ J.u^i * v := by
        refine (pow_dvd_pow _ (show m ≤ i+(m-i) by omega)).trans ?_
        rw [pow_add]
        exact mul_dvd_mul (pow_dvd_pow_of_dvd (contact α).first _) hv
      change lineX α^m ∣ _ at hh
      rw [lineX,←map_pow,C_dvd_iff_dvd_coeff] at hh ⊢
      intro x
      rw [coeff_homogeneousComponent]
      split
      · exact hh x
      exact dvd_zero _
    rw [hh]
    exact Submodule.zero_mem _
  have hs : ∀ h a b c d,b+2*c+3*d ≤ 106 → d ≤ 29 → c+d ≤ 46 →
      h < Tickets.Joint.fee 106 29 46 (m-i) a b c d →
      J.raw h a b c d ∈ coveredSubspace := by
    intro h a b c d hw hd hc hh
    change project α m (homogeneousComponent q (J.u^i * J.raw h a b c d)) ∈ targets α m
    rw [raw,homogeneousComponent_of_mem (raw_hom ..)]
    split
    · rename_i he
      have heq : i+a+b+c+d = q := by omega
      refine key_mem (x:=vec (i+a) b c d) (tile.mpr ?_) ?_ α
      · have he' : headroom (i+a+b+c+d) (b+c+d) := by
          have : q ≤ 203 ∨ i = q-topCap q := by unfold i offset;split <;> omega
          unfold headroom
          rw [heq]
          omega
        have hq : q ≤ 247 := ha
        rw [deg_eq,ord_eq]
        exact ⟨show i+a+b+c+d ≤ 247 by omega,hw,hd,hc,he'⟩
      rw [charge,deg_eq]
      change h < Tickets.Joint.fee 106 29 46 (m-offset (i+a+b+c+d)) (i+a-offset (i+a+b+c+d)) b c d
      rw [heq,show offset q = i by rfl,Nat.add_sub_cancel_left]
      exact hh
    rw [map_zero]
    exact Submodule.zero_mem _
  have hh := Tickets.Joint.reduce (h:=h) (a:=a-i) (contact α) hz hs hw hd hc
  change project α m (homogeneousComponent q (J.u^i * J.raw h (a-i) b c d)) ∈ targets α m at hh
  rw [raw,Nat.add_sub_of_le hi] at hh
  rwa [homogeneousComponent_eq_self (raw_hom ..)] at hh

theorem raw_times (α : k) (h m : ℕ) (ha : a+b+c+d ≤ 247) (hw : b+2*c+3*d ≤ 106)
    (hd : d ≤ 29) (hc : c+d ≤ 46) (htop : headroom (a+b+c+d) (b+c+d)) (P : Polynomial k) :
    project α m (cc P*(unitJet α).raw h a b c d) ∈ targets α m := by
  induction P using Polynomial.induction_on generalizing h with
  | C x =>
    rw [←inner_smul,map_smul]
    exact Submodule.smul_mem _ _ (raw_tile α h m ha hw hd hc htop)
  | add P Q ih ih' =>
    rw [map_add,add_mul,map_add]
    exact Submodule.add_mem _ (ih h) (ih' h)
  | monomial i x ih =>
    rw [pow_succ,←mul_assoc,map_mul cc]
    have he (Q : Form k) : Q*cc Polynomial.X*(unitJet α).raw h a b c d =
        Q*(unitJet α).raw (h+1) a b c d + α • (Q*(unitJet α).raw h a b c d) := by
      rw [raw_succ,inner_smul,lineX,localX,map_sub]
      ring
    rw [he,map_add,map_smul]
    exact Submodule.add_mem _ (ih _) (Submodule.smul_mem _ _ (ih _))

theorem shifted_times (α β : k) (m : ℕ) (ha : a+b+c+d ≤ 247) (hw : b+2*c+3*d ≤ 106)
    (hd : d ≤ 29) (hc : c+d ≤ 46) (htop : headroom (a+b+c+d) (b+c+d)) (P : Polynomial k) :
    project α m (cc P*(cc (Polynomial.C β)+lead α)^a*(xx 0)^b*(-xx 1)^c*(xx 2)^d) ∈
      targets α m := by
  rw [add_comm _ (lead α),add_pow,mul_sum,sum_mul,sum_mul,sum_mul,map_sum]
  refine Submodule.sum_mem _ fun i hi => ?_
  have hi' : i ≤ a := Nat.le_of_lt_succ (mem_range.mp hi)
  have ht := raw_times α 0 m (a:=i) (by omega : i+b+c+d ≤ 247) hw hd hc
    (by
      rcases htop with hl|hg
      · exact Or.inl (by omega)
      exact Or.inr (hg.trans (top_anti (by omega))))
    (P*Polynomial.C β^(a-i)*(a.choose i:Polynomial k))
  rw [map_mul cc,map_mul cc,map_pow cc,map_natCast cc] at ht
  simp only [unitJet,Jet.raw,pow_zero,one_mul] at ht
  convert ht using 2
  ring

theorem mono_tile (α β : k) (m : ℕ) (hx : x ∈ tiles) (P : Polynomial k) :
    channel α β m (monomial x P) ∈ targets α m := by
  obtain ⟨ha,hw,hl,hc,htop⟩ := tile.mp hx
  rw [deg_eq] at ha
  rw [ord_eq] at hw
  rw [deg_eq] at htop
  change project α m (tube α β (monomial x P)) ∈ _
  rw [mono_eq]
  simp only [map_mul (tube α β),map_pow (tube α β),tube_C,tube_X,Matrix.cons_val]
  have ht := shifted_times α β m ha hw hl hc htop (P*2^(x 2)*6^(x 3))
  rw [map_mul cc,map_mul cc,map_pow cc,map_pow cc,map_ofNat cc,map_ofNat cc] at ht
  change project α m (cc P * (cc (Polynomial.C β)+lead α)^(x 0) * xx 0^(x 1) *
    (-2*xx 1)^(x 2)*(6*xx 2)^(x 3)) ∈ _
  rw [show -2*xx 1=2*(-xx 1) by ring,mul_pow,mul_pow]
  convert ht using 2
  ring

variable {ι : Type} {pin msg : ι → k}
def collect (k : Type) [Field k] (d n : ℕ) :=
  seriesSpace k tiles (fun x => n-d*x.degree)

def heightSum (d n : ℕ) := ∑ x ∈ tiles,(n-d*x.degree)
instance collect_finite : Module.Finite k (collect k d n) := space_finite

theorem collect_physical : collect k d n ≤ physical k 247 106 29 d n := by
  intro F hF
  apply series_mem.mpr
  intro x hx
  obtain ⟨ha,hb⟩ := series_mem.mp hF x hx
  exact ⟨(mem_filter.mp ha).1,hb⟩

theorem collected (α β : k) (m d n : ℕ) :
    (collect k d n).map (channel α β m) ≤ targets α m := by
  rintro _ ⟨F,hF,rfl⟩
  rw [F.as_sum,map_sum]
  exact Submodule.sum_mem _ fun x hx => mono_tile α β m (series_mem.mp hF x hx).1 _

theorem estimate [Fintype ι] (pin msg : ι → k) (m d n : ℕ) :
    heightSum d n ≤ Fintype.card ι * bill m + finrank k (vault pin msg m 247 106 29 d n) := by
  rw [show heightSum d n = finrank k (collect k d n) from (series_dim ..).symm]
  refine (simultaneous (P:=fun i => Image (pin i) m) (V:=collect k d n)
    (W:=vault pin msg m 247 106 29 d n) (fun i => channel (pin i) (msg i) m)
    (fun G hG he => mem_vault.mpr
      ⟨collect_physical hG,fun i => channel_ker.mp (LinearMap.mem_ker.mpr (he i))⟩)).trans ?_
  apply Nat.add_le_add_right
  rw [←card_univ,←smul_eq_mul,←sum_const]
  exact sum_le_sum fun i _ =>
    (Submodule.finrank_mono (collected ..)).trans (targets_bound ..)

theorem pick_tile [Fintype ι] (pin msg : ι → k) (hh : Fintype.card ι * bill m < heightSum d n) :
    ∃ F ∈ vault pin msg m 247 106 29 d n,F ≠ 0 := by
  by_contra! he
  have hz : vault pin msg m 247 106 29 d n = ⊥ :=
    eq_bot_iff.mpr fun F hF => (Submodule.mem_bot _).mpr (he F hF)
  have ht := estimate pin msg m d n
  rw [hz,finrank_bot,Nat.add_zero] at ht
  exact hh.not_ge ht

end Aster71.Contact.JointSeed
end
end UnitJointBridge

section UnitPairShift
set_option autoImplicit false
set_option maxHeartbeats 1600000
namespace Aster71.Hinge
open Finset
variable {a w p P R b m k v r t j u δ : ℕ}

theorem odd_tail (hR : 0<R) (hv : m+P+R≤a+v) :
    tail a m P R ≤ tail a m P (R-1) + (R+1)*triangle (v-1) := by
  unfold tail
  rw [sum_range_succ']
  rw [Nat.sub_zero,show R-1+1=R by omega]
  refine Nat.add_le_add (sum_le_sum fun i hi => ?_) ?_
  · rw [show R-(i+1)=R-1-i by omega]
  unfold tailLoss
  rw [show (R+1)*triangle (v-1) = ∑ _ ∈ range (R+1), triangle (v-1) by rw [sum_const,card_range,smul_eq_mul]]
  exact sum_le_sum fun i _ => (loss_mono _ (by omega : m+P+R-(a+2*i)≤v)).trans (budget_loss ..)

def spare (w p : ℕ) := 2*tri (w/2-p)
theorem odd_correction (hw : w%2=1) (hp : 2*p≤w) :
    correction a w p m ≤ correction a (w-1) p m +
      spare w p * triangle (peak a w p m-1) := by
  rw [correction,correction,spare,tri_eq,triangle,show (w-1)/2=w/2 by omega,
    mul_sum,sum_mul,←sum_add_distrib]
  refine sum_le_sum fun i hi => ?_
  rw [mem_range] at hi
  rw [show w-1-2*(p+1+i)=w-2*(p+1+i)-1 by omega,
      show 2*(w/2-p-i)=w-2*(p+1+i)+1 by omega]
  exact odd_tail (by omega) (by unfold peak;omega)

def budgetPair (a w p m b u r j : ℕ) :=
  if u=6 then budgetTail a w p m b r j else
    budgetTail a (w-1) p m b r j + spare w p * tri (peak a w p m-1)

theorem pair_correction (hp : 3≤p) (hw : 2*(p+1)+1≤w) (hb : b≤a) (hj : j≤m)
    (hu : u=6 ∨ u=7 ∧ w%2=1) (hr : r=2 ∨ r=3) :
    correction a w p m ≤ correction (a-b) (w-u) (p-r) (m-j) + budgetPair a w p m b u r j := by
  unfold budgetPair
  rcases hu with rfl|⟨rfl,ho⟩
  · rw [if_pos rfl]
    exact both hp (by omega) hb hj hr
  rw [if_neg (by decide : ¬ (7:ℕ)=6),tri_eq,←Nat.add_assoc,show w-7=w-1-6 by omega]
  exact (odd_correction ho (by omega)).trans
    (Nat.add_le_add_right (both hp (by omega) hb hj hr) _)

def pairFee (a w k m b u t j : ℕ) :=
  Trim.changeFee (w-3*(k+1)) (w-u-3*(k-t+1)) (Trim.arg w m a k)
    (Trim.arg (w-u) (m-j) (a-b) (k-t))

def pairApproved (a w k p b u t r m δ j : ℕ) : Bool :=
  allowed a w k p m && allowed (a-b) (w-u) (k-t) (p-r) (m-j) &&
    decide (b≤a ∧ j≤m ∧ w-u-3*(k-t+1)≤w-3*(k+1) ∧ 3≤p ∧ 2*(p+1)+1≤w ∧
      (u=6 ∨ u=7 ∧ w%2=1) ∧ (r=2 ∨ r=3) ∧
      value a w k p m + 12*(pairFee a w k m b u t j + budgetPair a w p m b u r j : ℕ) ≤
      12*(δ:ℤ) + value (a-b) (w-u) (k-t) (p-r) (m-j))

theorem pairApproved_le (h : pairApproved a w k p b u t r m δ j=true) :
    bill a w k p m ≤ δ + bill (a-b) (w-u) (k-t) (p-r) (m-j) := by
  simp only [pairApproved,Bool.and_eq_true,decide_eq_true_eq] at h
  obtain ⟨⟨h₁,h₂⟩,hb,hj,hk,hp,hw,hu,hr,hg⟩ := h
  have x := bill_value (allowed_scope h₁)
  have y := bill_value (allowed_scope h₂)
  have he := pair_correction hp hw hb hj hu hr
  have hf : Trim.errorFix (a-b) (w-u) (k-t) (m-j) ≤ Trim.errorFix a w k m + pairFee a w k m b u t j := by
    unfold Trim.errorFix pairFee
    exact Trim.change_bound hk (Nat.sub_le k t)
  omega
end Aster71.Hinge
end UnitPairShift
