import ProximityPrize.SubmissionLower.RayReport
-- Adapted from the Koala 71.00 proof for Koala 71.01. This file incorporates selected, revised and regrouped proofs.
import ProximityPrize.SubmissionLower.Arc020
import Mathlib.Algebra.Polynomial.Homogenize
set_option linter.all false
set_option Elab.async false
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
  degree : R.totalDegree ≤ 251
  order : index R ≤ 109
  height : altitude 132078 R < 186*178334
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

theorem short_height (hr : Seed f y R) : altitude 132078 H < 186*178334 :=
  (altitude_factors _ hr.ne h.divides).trans_lt hr.height

theorem box (hr : Seed f y R) : PolyBox k (186*178334) (toE H) :=
  polyBox_map (altitude_iff.mp (h.short_height hr).le)

theorem degree (hr : Seed f y R) : H.totalDegree ≤ 251 :=
  (degree_factor hr.ne h.divides).trans hr.degree

theorem bound (hr : Seed f y R) : index H ≤ 109 :=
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
