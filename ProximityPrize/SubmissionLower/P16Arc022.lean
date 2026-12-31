import ProximityPrize.SubmissionLower.P16RayReport
import ProximityPrize.SubmissionLower.P16Arc020
import Mathlib.Algebra.Polynomial.Homogenize
import Mathlib.LinearAlgebra.Dimension.OrzechProperty

section PackP16Arc021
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
namespace Pine71.Raw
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

end Pine71.Raw
end
end

/- AsterSeed71 -/
section
/-! A short physical polynomial and its factors over the polynomial ring, with both jet degrees and exact physical heights. -/
set_option maxHeartbeats 900000
set_option maxRecDepth 14000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Pine71.Raw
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
  degree : R.totalDegree ≤ 275
  order : index R ≤ 120
  height : altitude 132102 R < 204*178305
  vanishes : ∀ z ∈ f.labels,eval (y z) (toE R) = 0
  count : 250150000000000000 = f.labels.card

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

theorem short_height (hr : Seed f y R) : altitude 132102 H < 204*178305 :=
  (altitude_factors _ hr.ne h.divides).trans_lt hr.height

theorem box (hr : Seed f y R) : PolyBox k (204*178305) (toE H) :=
  polyBox_map (altitude_iff.mp (h.short_height hr).le)

theorem degree (hr : Seed f y R) : H.totalDegree ≤ 275 :=
  (degree_factor hr.ne h.divides).trans hr.degree

theorem bound (hr : Seed f y R) : index H ≤ 120 :=
  (index_factor hr.ne h.divides).trans hr.order

theorem short (hr : Seed f y R) : ShortEq k (toE H) :=
  (h.box hr).short (by decide) ((base_degree H).le.trans (h.degree hr))

end Atom
end Pine71.Raw
end
end

/- AsterContactBox71 -/
section
/-! Physical polynomials in ordinary jet coordinates, with an optional cap on the third exponent. -/
set_option maxHeartbeats 1000000
set_option maxRecDepth 16000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Pine71.Contact
open MvPolynomial Finset Module Koala73.Geometry Koala73.Loom Koala73.PinePivot16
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

end Pine71.Contact
end
end

/- AsterContactTube71 -/
section
/-! Local contact in ordinary derivative coordinates. The four output variables encode V, −W/2, R/6 and the remainder. -/
set_option maxHeartbeats 1000000
set_option maxRecDepth 16000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Pine71.Contact
open MvPolynomial Finset Module Koala73.Geometry Koala73.Loom Koala73.PinePivot16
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

end Pine71.Contact
end
end

/- AsterColumns71 -/
section
/-! Count the selected low contact columns; the later-column elimination will show they span. -/
set_option maxHeartbeats 1000000
set_option maxRecDepth 16000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Pine71.Contact
open MvPolynomial Finset Module Koala73.Geometry Koala73.Loom Koala73.PinePivot16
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

end Pine71.Contact
end
end

/- AsterColumnSpan71 -/
section
/-! Projection onto the required homogeneous part enforces the first cap throughout ticket elimination. -/
set_option maxHeartbeats 1000000
set_option maxRecDepth 16000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Pine71.Contact
open MvPolynomial Finset Module Koala73.Geometry Koala73.Loom Koala73.PinePivot16
open Layers Raw Census
open scoped Classical Pointwise
local notation "Coord" => Fin 4

variable {k : Type} [Field k] {a b c d e f h i j l m n p q r s t u v w : ℕ}
  {F G H Q R : Form k} {x y : Shape} {α β : k}
local notation "cc" => MvPolynomial.C (σ:=Coord) (R:=Polynomial k)
local notation "xx" => MvPolynomial.X (R:=Polynomial k) (σ:=Coord)

open Koala73.Geometry.HalyardP16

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

end Pine71.Contact
end
end

/- AsterColumnLift71 -/
section
/-! Scalar multiples, translation in the zeroth jet, and arbitrary physical polynomial coefficients. -/
set_option maxHeartbeats 1000000
set_option maxRecDepth 16000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Pine71.Contact
open MvPolynomial Finset Module Koala73.Geometry Koala73.Loom Koala73.PinePivot16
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

end Pine71.Contact
end
end

/- AsterLocalUpper71 -/
section
/-! The local map on the full polynomial box has rank at most the ticket fee. -/
set_option maxHeartbeats 1000000
set_option maxRecDepth 16000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Pine71.Contact
open MvPolynomial Finset Module Koala73.Geometry Koala73.Loom Koala73.PinePivot16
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

end Pine71.Contact
end
end

/- AsterTape71 -/
section
/-! A polynomial coefficient space with independent finite lengths in the physical variable. -/
set_option maxHeartbeats 1000000
set_option maxRecDepth 16000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Pine71.Contact
open MvPolynomial Finset Module Koala73.Geometry Koala73.Loom Koala73.PinePivot16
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

end Pine71.Contact
end
end

/- AsterPhysicalSpace71 -/
section
/-! An exact support description and dimension formula for a physical height cutoff. -/
set_option maxHeartbeats 1000000
set_option maxRecDepth 16000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Pine71.Contact
open MvPolynomial Finset Module Koala73.Geometry Koala73.Loom Koala73.PinePivot16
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

end Pine71.Contact
end
end

/- AsterConstraint71 -/
section
/-! Rank inequalities for a simultaneous collection of constraints with varying codomains. -/
set_option maxHeartbeats 1000000
set_option maxRecDepth 16000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Pine71.Contact
open MvPolynomial Finset Module Koala73.Geometry Koala73.Loom Koala73.PinePivot16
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

end Pine71.Contact
end
end

/- AsterVault71 -/
section
/-! Filter the simultaneous physical kernel by height. -/
set_option maxHeartbeats 1000000
set_option maxRecDepth 16000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Pine71.Contact
open MvPolynomial Finset Module Koala73.Geometry Koala73.Loom Koala73.PinePivot16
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

end Pine71.Contact
end
end

/- AsterRowLoop71 -/
section
/-! A common row order for the physical source, local fee and auxiliary moments. -/
set_option maxHeartbeats 1000000
set_option maxRecDepth 16000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Pine71.Contact
open MvPolynomial Finset Module Koala73.Geometry Koala73.Loom Koala73.PinePivot16
open Layers Raw Census
open scoped Classical Pointwise
local notation "Coord" => Fin 4

variable {k : Type} [Field k] {a b c d e f h i j l m n p q r s t u v w : ℕ}
  {F G H Q R : Form k} {x y : Shape} {α β : k}
local notation "cc" => MvPolynomial.C (σ:=Coord) (R:=Polynomial k)
local notation "xx" => MvPolynomial.X (R:=Polynomial k) (σ:=Coord)

open Koala73.Geometry.HalyardP16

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

end Pine71.Contact
end
end

/- AsterSheetRows71 -/
section
/-! Identify the generated width faces with the physical row loops. -/
set_option maxHeartbeats 1000000
set_option maxRecDepth 16000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Pine71.Biv
open Finset
open scoped Classical
variable {a b c d e f g h i j l m n p q r s t u v w : ℕ}

open Contact Koala73.PinePivot16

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

end Pine71.Biv
end
end

/- AsterCostFast71 -/
section
/-! Closed constant-size rank formula for every box with total degree at least its width. -/
set_option maxHeartbeats 1000000
set_option maxRecDepth 16000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Pine71.Biv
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

end Pine71.Biv
end
end

/- AsterTotals71 -/
section
/-! Transfer physical box counts and degree weights to the width sheets. -/
set_option maxHeartbeats 1000000
set_option maxRecDepth 16000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Pine71.Biv
open Finset
open scoped Classical
variable {a b c d e f g h i j l m n p q r s t u v w : ℕ}

open Contact Koala73.Geometry.HalyardP16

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

end Pine71.Biv
end
end

/- AsterRowTotals71 -/
section
/-! Telescoping first and cubic sums on the pure-variable fiber. -/
set_option maxHeartbeats 1000000
set_option maxRecDepth 16000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Pine71.Biv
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

end Pine71.Biv
end
end

/- AsterGeneralTotals71 -/
section
/-! Physical source costs, pole weights and the linear bound for positive-part columns. -/
set_option maxHeartbeats 1000000
set_option maxRecDepth 16000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Pine71.Biv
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

end Pine71.Biv
end
end

/- AsterBannerBase71 -/
section
/-! Adjoin a label variable of prescribed degree to any linear coefficient space. -/
set_option maxHeartbeats 1000000
set_option maxRecDepth 16000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Pine71.Banner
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

end Pine71.Banner
end
end

/- AsterBannerSpace71 -/
section
/-! A finite physical slice and its unrestricted label box. -/
set_option maxHeartbeats 1000000
set_option maxRecDepth 16000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Pine71.Banner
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

end Pine71.Banner
end
end

/- AsterBannerPolar71 -/
section
/-! Homogeneous substitution on one label variable without dividing at the pole. -/
set_option maxHeartbeats 1000000
set_option maxRecDepth 16000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Pine71.Banner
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

end Pine71.Banner
end
end

/- AsterBannerCompose71 -/
section
/-! Composition law for homogeneous substitutions and translation of the label center. -/
set_option maxHeartbeats 1000000
set_option maxRecDepth 16000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Pine71.Banner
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

end Pine71.Banner
end
end

/- AsterBoxMoves71 -/
section
/-! The full physical boxes are stable under triangular affine changes of variables. -/
set_option maxHeartbeats 1000000
set_option maxRecDepth 16000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Pine71.Contact
open MvPolynomial Finset Module Koala73.Geometry Koala73.Loom Koala73.PinePivot16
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

end Pine71.Contact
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
namespace Pine71.Trim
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

end Pine71.Trim
end

section
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1500000
set_option maxRecDepth 12000
/-! Exact extra rank for one row of the restricted box. -/
namespace Pine71.Trim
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
    simp only [Koala73.PinePivot16.gap,show w-(b+2*c+3*d)=s by omega]
    exact each_unit hu hv (k-d) i m
  simp_rw [h]
  rw [sum_add_distrib,sum_add_distrib,last_sum hn ha hw (hv.trans hu)]
  congr 1
  congr 1
  rw [sum_comm]
  exact sum_congr rfl fun _ _ => first_sum hn ha hm hu _ _

end Pine71.Trim
end

section
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 450000
set_option maxRecDepth 12000
/-! Parameterize the losses imposed by the upper bound on the last exponent. -/
namespace Pine71.Trim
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

end Pine71.Trim
end

section
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 550000
set_option maxRecDepth 10000

/-! Split the contribution from the second cutoff into two prisms. -/
namespace Pine71.Trim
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

end Pine71.Trim
end

section
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 600000
set_option maxRecDepth 10000
namespace Pine71.Trim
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

end Pine71.Trim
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
namespace Pine71.Trim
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

end Pine71.Trim
end
end

section
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 800000
set_option maxRecDepth 10000
noncomputable section
namespace Pine71.Trim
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

end Pine71.Trim
end
end

section
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 800000
set_option maxRecDepth 10000
noncomputable section
namespace Pine71.Trim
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

end Pine71.Trim
end
end

section
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1800000
set_option maxRecDepth 10000
noncomputable section
namespace Pine71.Trim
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
end Pine71.Trim
end
end

section
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option maxHeartbeats 650000
set_option maxRecDepth 12000
noncomputable section
namespace Pine71.Trim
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

end Pine71.Trim
end
end

section
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 800000
set_option maxRecDepth 10000
noncomputable section
namespace Pine71.Trim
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

end Pine71.Trim
end
end
end UnitCroppedMoments

section UnitCroppedFee
set_option autoImplicit false

section
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1000000
set_option maxRecDepth 10000
namespace Pine71.Trim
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

end Pine71.Trim
end

section
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 800000
set_option maxRecDepth 14000
namespace Pine71.Trim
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

end Pine71.Trim
end

section
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 900000
set_option maxRecDepth 12000
namespace Pine71.Trim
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

end Pine71.Trim
end

section
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 800000
set_option maxRecDepth 12000
namespace Pine71.Trim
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
  unfold Koala73.PinePivot16.gap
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

end Pine71.Trim
end

set_option autoImplicit false

section
set_option linter.unusedSectionVars false
set_option maxHeartbeats 800000
set_option maxRecDepth 12000
namespace Pine71.Trim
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

end Pine71.Trim
end

section
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 800000
set_option maxRecDepth 12000
namespace Pine71.Trim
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

end Pine71.Trim
end

section
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 800000
set_option maxRecDepth 12000
namespace Pine71.Trim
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

end Pine71.Trim
end

section
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 800000
set_option maxRecDepth 12000
namespace Pine71.Trim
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

end Pine71.Trim
end

section
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 800000
set_option maxRecDepth 12000
namespace Pine71.Trim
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

end Pine71.Trim
end
end UnitCroppedFee

section UnitCroppedDifference
/-! Compare two correction terms before taking an upper bound. -/
set_option autoImplicit false
set_option maxHeartbeats 1500000

namespace Pine71.Trim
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

end Pine71.Trim
end UnitCroppedDifference

section UnitHingeFaces
set_option autoImplicit false
set_option maxHeartbeats 800000
set_option maxRecDepth 12000
namespace Pine71.Hinge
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

end Pine71.Hinge
end UnitHingeFaces

section UnitUpperCut
set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option maxRecDepth 16000
noncomputable section
namespace Pine71.Contact.UpperCut
open MvPolynomial Finset Module Koala73.Geometry Koala73.Loom Koala73.PinePivot16
open Koala73.Geometry.HalyardP16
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

end Pine71.Contact.UpperCut
end
end UnitUpperCut
end PackP16Arc021

section PackP16Arc022
set_option linter.all false
set_option Elab.async false

section UnitArc022
-- Adapted from the Koala 71.00 proof for Koala 71.01. This file incorporates selected, revised and regrouped proofs.

section
set_option autoImplicit false
set_option linter.unusedSectionVars false

/- AsterDilation71 -/
section
/-! Diagonal dilations reveal the exact powers of the local variable carried by each jet monomial. -/
set_option maxHeartbeats 1000000
set_option maxRecDepth 16000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Pine71.Contact
open MvPolynomial Finset Module Koala73.Geometry Koala73.Loom Koala73.PinePivot16
open Layers Raw Census
open scoped Classical Pointwise
local notation "Coord" => Fin 4

variable {k : Type} [Field k] {a b c d e f h i j l m n p q r s t u v w : ℕ}
  {F G H Q R : Form k} {x y : Shape} {α β : k}
local notation "cc" => MvPolynomial.C (σ:=Coord) (R:=Polynomial k)
local notation "xx" => MvPolynomial.X (R:=Polynomial k) (σ:=Coord)

def dilation (α : k) (r : ℕ) : Form k →ₐ[Polynomial k] Form k :=
  aeval fun i : Coord => lineX α^(i.val+r)*xx i

theorem dilated (α : k) (r : ℕ) (i : Coord) :
    dilation α r (xx i) = lineX α^(i.val+r)*xx i := aeval_X _ _

theorem dilation_stable (α : k) (r : ℕ) : Stable (dilation α r) := by
  intro i
  rw [dilated,lineX,←map_pow]
  exact coeff_box _ (var_box i)

theorem ord_sum (x : Shape) (r : ℕ) :
    ∑ i : Coord,(i.val+r)*x i = ord x + r*x.degree := by
  rw [ord_eq,deg_eq]
  simp [Fin.sum_univ_succ]
  ring

theorem dilation_mono (α : k) (r : ℕ) (x : Shape) (P : Polynomial k) :
    dilation α r (monomial x P) = monomial x (localX α^(ord x+r*x.degree)*P) := by
  rw [←C_mul_monomial,monomial_eq,Finsupp.prod_fintype _ _ (by simp),map_mul,
    algHom_C,algebraMap_eq,map_prod]
  simp_rw [map_pow (dilation α r),dilated,mul_pow,←pow_mul]
  rw [prod_mul_distrib,Finset.prod_pow_eq_pow_sum,ord_sum,lineX,map_pow]
  ring

theorem dilation_coeff (α : k) (r : ℕ) (F : Form k) (x : Shape) :
    (dilation α r F).coeff x = localX α^(ord x+r*x.degree)*F.coeff x := by
  conv => lhs;rw [F.as_sum,map_sum,MvPolynomial.coeff_sum]
  simp_rw [dilation_mono,MvPolynomial.coeff_monomial]
  rw [Finset.sum_ite_eq']
  split
  · rfl
  next h => rw [notMem_support_iff.mp h,mul_zero]

end Pine71.Contact
end
end

/- AsterRowChange71 -/
section
/-! Successive differences convert ordinary jet coordinates to a triangular basis over the coefficient ring. -/
set_option maxHeartbeats 1000000
set_option maxRecDepth 16000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Pine71.Contact
open MvPolynomial Finset Module Koala73.Geometry Koala73.Loom Koala73.PinePivot16
open Layers Raw Census
open scoped Classical Pointwise
local notation "Coord" => Fin 4

variable {k : Type} [Field k] {a b c d e f h i j l m n p q r s t u v w : ℕ}
  {F G H Q R : Form k} {x y : Shape} {α β : k}
local notation "cc" => MvPolynomial.C (σ:=Coord) (R:=Polynomial k)
local notation "xx" => MvPolynomial.X (R:=Polynomial k) (σ:=Coord)

variable {A B : Polynomial k}

def delta (β : k) : Form k →ₐ[Polynomial k] Form k :=
  aeval ![xx 0+cc (Polynomial.C β),xx 0-xx 1,cc 2*(xx 2-xx 1),cc 6*(xx 2-xx 3)]

def recover (β : k) (A B : Polynomial k) : Form k →ₐ[Polynomial k] Form k :=
  let T := xx 0-cc (Polynomial.C β)
  aeval ![T,T-xx 1,T-xx 1+cc A*xx 2,T-xx 1+cc A*xx 2-cc B*xx 3]

theorem var_down (i : Coord) (h : i.val ≤ w) : (xx i : Form k) ∈ box k 1 w w :=
  box_mono le_rfl h h (var_box i)

theorem delta_stable (β : k) : Stable (delta β) := by
  intro i
  rw [delta,aeval_X]
  fin_cases i
  · exact Submodule.add_mem _ (var_box 0) (const_box _)
  · exact Submodule.sub_mem _ (var_down 0 (by decide)) (var_box 1)
  · exact coeff_box 2 (Submodule.sub_mem _ (var_box 2) (var_down 1 (by decide)))
  exact coeff_box 6 (Submodule.sub_mem _ (var_down 2 (by decide)) (var_box 3))

theorem recover_stable (β : k) (A B : Polynomial k) : Stable (recover β A B) := by
  have ht (w : ℕ) : xx 0-cc (Polynomial.C β) ∈ box k 1 w w :=
    Submodule.sub_mem _ (var_down 0 (Nat.zero_le _)) (const_box _)
  have h₁ (w : ℕ) (h : 1 ≤ w) : xx 0-cc (Polynomial.C β)-xx 1 ∈ box k 1 w w :=
    Submodule.sub_mem _ (ht w) (var_down 1 h)
  have h₂ (w : ℕ) (h : 2 ≤ w) :
      xx 0-cc (Polynomial.C β)-xx 1+cc A*xx 2 ∈ box k 1 w w :=
    Submodule.add_mem _ (h₁ w (by omega)) (coeff_box _ (var_down 2 h))
  intro i
  unfold recover
  rw [aeval_X]
  fin_cases i
  · exact ht 0
  · exact h₁ 1 le_rfl
  · exact h₂ 2 le_rfl
  exact Submodule.sub_mem _ (h₂ 3 (by decide)) (coeff_box _ (var_box 3))

end Pine71.Contact
end
end

/- AsterPerturb71 -/
section
/-! The diagonal perturbation is obtained by shifting the locator jets. Clearing the factorials gives integral identities. -/
set_option maxHeartbeats 1000000
set_option maxRecDepth 16000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Pine71.Contact
open MvPolynomial Finset Module Koala73.Geometry Koala73.Loom Koala73.PinePivot16
open Layers Raw Census
open scoped Classical Pointwise
local notation "Coord" => Fin 4

variable {k : Type} [Field k] {a b c d e f h i j l m n p q r s t u v w : ℕ}
  {F G H Q R : Form k} {x y : Shape} {α β : k}
local notation "cc" => MvPolynomial.C (σ:=Coord) (R:=Polynomial k)
local notation "xx" => MvPolynomial.X (R:=Polynomial k) (σ:=Coord)

variable {M N : Type} [CommRing M] [CommRing N] {T B C₀ : M} {v₁ v₂ : Coord → M}

def defect (T B : M) (v : Coord → M) : M :=
  6*(v 0-B-T*v 1)+3*T^2*v 2-T^3*v 3

def moves (T B : M) (v : Coord → M) := T^4 ∣ defect T B v

def tick (v : Coord → M) : Coord → M := ![0,v 0,2*v 1,3*v 2]

theorem moves.add (h₁ : moves T B v₁) (h₂ : moves T C₀ v₂) :
    moves T (B+C₀) (v₁+v₂) := by
  have he : defect T (B+C₀) (v₁+v₂) = defect T B v₁ + defect T C₀ v₂ := by
    simp only [defect,Pi.add_apply]
    ring
  rw [moves,he]
  exact dvd_add h₁ h₂

theorem moves.scale (h₁ : moves T B v₁) (a : M) :
    moves T (a*B) (fun i => a*v₁ i) := by
  have he : defect T (a*B) (fun i => a*v₁ i) = a*defect T B v₁ := by
    unfold defect;ring
  rw [moves,he]
  exact dvd_mul_of_dvd_right h₁ a

theorem moves.map (h₁ : moves T B v₁) (φ : M →+* N) :
    moves (φ T) (φ B) (fun i => φ (v₁ i)) := by
  simpa only [moves,defect,map_mul,map_pow,map_sub,map_add,map_ofNat] using
    (map_dvd φ (show T^4 ∣ defect T B v₁ from h₁))

theorem moves.shift (h : moves T 0 v₁) : moves T 0 (tick v₁) := by
  have he : defect T 0 (tick v₁) = -T*defect T 0 v₁-T^4*v₁ 3 := by
    simp only [defect,tick,Matrix.cons_val]
    ring
  rw [moves,he]
  exact dvd_sub (dvd_mul_of_dvd_right h _) (dvd_mul_right ..)

def state (P : Polynomial k) : Coord → Polynomial k :=
  ![P,Polynomial.derivative P,Polynomial.derivative (Polynomial.derivative P),
      Polynomial.derivative (Polynomial.derivative (Polynomial.derivative P))]

theorem state_add (P Q : Polynomial k) : state (P+Q) = state P + state Q := by
  ext i : 1
  fin_cases i <;> simp [state]

theorem state_mul (P : Polynomial k) : state (P*Polynomial.X) =
    (fun i => Polynomial.X*state P i) + tick (state P) := by
  ext i : 1
  fin_cases i <;> simp [state,tick,Polynomial.derivative_mul] <;> ring

theorem state_moves (α : k) (P : Polynomial k) :
    moves (localX α) (Polynomial.C (P.eval α)) (state P) := by
  induction P using Polynomial.induction_on with
  | C x => simp [moves,defect,state]
  | add P Q hp hq =>
    rw [Polynomial.eval_add,state_add,map_add]
    exact hp.add hq
  | monomial n x hp =>
    generalize he : Polynomial.C x*Polynomial.X^n = P at hp
    rw [pow_succ,←mul_assoc,he,Polynomial.eval_mul,Polynomial.eval_X,state_mul]
    have h : defect (localX α) (Polynomial.C (P.eval α * α)) ((fun i => Polynomial.X*state P i) + tick (state P)) =
        Polynomial.C α*defect (localX α) (Polynomial.C (P.eval α)) (state P) - localX α^4*state P 3 := by
      simp only [defect,tick,Matrix.cons_val,Pi.add_apply,localX,map_mul]
      ring
    rw [moves,h]
    exact dvd_sub (dvd_mul_of_dvd_right hp _) (dvd_mul_right ..)

end Pine71.Contact
end
end

/- AsterFollow71 -/
section
/-! Every trajectory satisfying the fourth-order identity factors through the local substitution. -/
set_option maxHeartbeats 1000000
set_option maxRecDepth 16000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Pine71.Contact
open MvPolynomial Finset Module Koala73.Geometry Koala73.Loom Koala73.PinePivot16
open Layers Raw Census
open scoped Classical Pointwise
local notation "Coord" => Fin 4

variable {k : Type} [Field k] {a b c d e f h i j l m n p q r s t u v w : ℕ}
  {F G H Q R : Form k} {x y : Shape} {α β : k}
local notation "cc" => MvPolynomial.C (σ:=Coord) (R:=Polynomial k)
local notation "xx" => MvPolynomial.X (R:=Polynomial k) (σ:=Coord)

variable {M : Type} [CommRing M] {T B : M} {v₁ : Coord → M}

theorem moves.output (h : moves T B v₁) (hu : IsUnit (6:M)) :
    ∃ y : Coord → M,v₁ 0 = B+(T*y 0 + T^2*y 1 + T^3*y 2 + T^4*y 3) ∧
      v₁ 1=y 0 ∧ v₁ 2= -2*y 1 ∧ v₁ 3 = 6*y 2 := by
  obtain ⟨q,hq⟩ := h
  obtain ⟨u,he⟩ := isUnit_iff_exists_inv.mp hu
  unfold defect at hq
  refine ⟨![v₁ 1,-3*u*v₁ 2,u*v₁ 3,u*q],?_,rfl,?_,?_⟩
  · simp only [Matrix.cons_val]
    linear_combination u*hq - (v₁ 0-B-T*v₁ 1)*he
  · simp only [Matrix.cons_val]
    linear_combination -(v₁ 2)*he
  simp only [Matrix.cons_val]
  linear_combination -(v₁ 3)*he

theorem six_unit [CharP k 2130706433] (φ : Polynomial k →+* M) : IsUnit (6:M) := by
  have hh : (6:k) ≠ 0 := by
    simpa using (CharP.cast_eq_zero_iff k 2130706433 6).not.mpr (by decide)
  simpa only [map_ofNat] using (isUnit_iff_ne_zero.mpr hh).map (φ.comp Polynomial.C)

theorem moves.follow [CharP k 2130706433] (φ : Polynomial k →+* M)
    (h : moves (φ (localX α)) (φ (Polynomial.C β)) v₁) :
    ∃ y : Coord → M,∀ F : Form k,eval₂Hom φ v₁ F = eval₂Hom φ y (tube α β F) := by
  obtain ⟨y,h₁,h₂,h₃,h₄⟩ := h.output (six_unit φ)
  refine ⟨y,fun F => ?_⟩
  induction F using MvPolynomial.induction_on with
  | C p => rw [tube_C,eval₂Hom_C,eval₂Hom_C]
  | add P Q hp hq => rw [map_add,map_add,map_add,hp,hq]
  | mul_X P i ih =>
    rw [map_mul,map_mul,map_mul,ih,tube_X,eval₂Hom_X']
    congr 1
    fin_cases i <;> simp [lead,lineX,eval₂Hom_C,eval₂Hom_X',h₁,h₂,h₃,h₄]

theorem moves.passes [CharP k 2130706433] (φ : Polynomial k →+* M)
    (h : moves (φ (localX α)) (φ (Polynomial.C β)) v₁)
    (he : lineX α^m ∣ tube α β F) :
    φ (localX α)^m ∣ eval₂Hom φ v₁ F := by
  obtain ⟨y,hy⟩ := h.follow φ
  rw [hy]
  simpa only [lineX,map_pow,eval₂Hom_C] using map_dvd (eval₂Hom φ y) he

end Pine71.Contact
end
end

/- AsterRowInverse71 -/
section
/-! The change of basis is invertible whenever 6 is invertible. -/
set_option maxHeartbeats 1000000
set_option maxRecDepth 16000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Pine71.Contact
open MvPolynomial Finset Module Koala73.Geometry Koala73.Loom Koala73.PinePivot16
open Layers Raw Census
open scoped Classical Pointwise
local notation "Coord" => Fin 4

variable {k : Type} [Field k] {a b c d e f h i j l m n p q r s t u v w : ℕ}
  {F G H Q R : Form k} {x y : Shape} {α β : k}
local notation "cc" => MvPolynomial.C (σ:=Coord) (R:=Polynomial k)
local notation "xx" => MvPolynomial.X (R:=Polynomial k) (σ:=Coord)

structure Scales (k : Type) [Field k] where
  A : Polynomial k
  B : Polynomial k
  left : 2*A=1
  right : 6*B=1

theorem scales_exist (k : Type) [Field k] [CharP k 2130706433] : Nonempty (Scales k) := by
  obtain ⟨B,hB⟩ := (six_unit (RingHom.id (Polynomial k))).exists_right_inv
  refine ⟨⟨3*B,B,?_,hB⟩⟩
  linear_combination hB

variable (s₀ : Scales k)

theorem Scales.two : 2*cc s₀.A=1 := by
  simpa only [map_mul,map_one,map_ofNat] using congrArg cc s₀.left
theorem Scales.six : 6*cc s₀.B=1 := by
  simpa only [map_mul,map_one,map_ofNat] using congrArg cc s₀.right

theorem delta_recover (β : k) (F : Form k) :
    delta β (recover β s₀.A s₀.B F) = F := by
  have he : (delta β).comp (recover β s₀.A s₀.B) = AlgHom.id _ _ := by
    ext i : 1
    fin_cases i <;> simp [delta,recover,map_ofNat]
    all_goals first | ring1 | linear_combination (xx 2-xx 1)*s₀.two | linear_combination (xx 2-xx 1)*s₀.two-(xx 2-xx 3)*s₀.six
  exact DFunLike.congr_fun he F

theorem recover_delta (β : k) (F : Form k) :
    recover β s₀.A s₀.B (delta β F) = F := by
  have he : (recover β s₀.A s₀.B).comp (delta β) = AlgHom.id _ _ := by
    ext i : 1
    fin_cases i <;> simp [delta,recover,map_ofNat]
    all_goals first | linear_combination xx 2*s₀.two | linear_combination xx 3*s₀.six
  exact DFunLike.congr_fun he F

end Pine71.Contact
end
end

/- AsterShear71 -/
section
/-! Output shearing turns contact of a scaled input into coefficientwise divisibility. -/
set_option maxHeartbeats 1000000
set_option maxRecDepth 16000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Pine71.Contact
open MvPolynomial Finset Module Koala73.Geometry Koala73.Loom Koala73.PinePivot16
open Layers Raw Census
open scoped Classical Pointwise
local notation "Coord" => Fin 4

variable {k : Type} [Field k] {a b c d e f h i j l m n p q r s t u v w : ℕ}
  {F G H Q R : Form k} {x y : Shape} {α β : k}
local notation "cc" => MvPolynomial.C (σ:=Coord) (R:=Polynomial k)
local notation "xx" => MvPolynomial.X (R:=Polynomial k) (σ:=Coord)

def shear (α : k) : Form k →ₐ[Polynomial k] Form k :=
  aeval ![xx 0-lineX α*xx 1,xx 1-lineX α*xx 2,xx 2-lineX α*xx 3,xx 3]

theorem carries (f : Form k →ₐ[Polynomial k] Form k) (h : lineX α^m ∣ F) :
    lineX α^m ∣ f F := by
  obtain ⟨G,rfl⟩ := h
  refine ⟨f G,?_⟩
  rw [map_mul,map_pow,lineX,algHom_C,algebraMap_eq]

theorem shear_dilation (α β : k) (F : Form k) :
    shear α (tube α β (dilation α 0 F)) = dilation α 1 (delta β F) := by
  have he : (shear α).comp ((tube α β).comp (dilation α 0)) =
      (dilation α 1).comp (delta β) := by
    ext i : 1
    fin_cases i <;> simp [shear,dilation,tube,delta,lead,lineX,map_ofNat] <;> ring
  exact DFunLike.congr_fun he F

theorem scaled_dvd (h : lineX α^m ∣ tube α β (dilation α 0 F)) :
    lineX α^m ∣ dilation α 1 (delta β F) := by
  rw [←shear_dilation]
  exact carries _ h

theorem line_coeff : lineX α^m ∣ F ↔ ∀ x,localX α^m ∣ F.coeff x := by
  rw [lineX,←map_pow,C_dvd_iff_dvd_coeff]

theorem scaled_coeff (h : lineX α^m ∣ dilation α 1 F) (x : Shape) :
    localX α^(m-x.degree-ord x) ∣ F.coeff x := by
  have hh := line_coeff.mp h x
  rw [dilation_coeff,one_mul] at hh
  by_cases h₁ : m ≤ ord x+x.degree
  · rw [show m-x.degree-ord x=0 by omega,pow_zero]
    exact one_dvd _
  have he : m=(ord x+x.degree)+(m-x.degree-ord x) := by omega
  rw [he,pow_add] at hh
  exact (mul_dvd_mul_iff_left (pow_ne_zero _ (Polynomial.X_sub_C_ne_zero α))).mp hh

end Pine71.Contact
end
end

/- AsterScaleClear71 -/
section
/-! Clear the negative index powers in a general input. The resulting scaled input remains inside both caps. -/
set_option maxHeartbeats 1000000
set_option maxRecDepth 16000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Pine71.Contact
open MvPolynomial Finset Module Koala73.Geometry Koala73.Loom Koala73.PinePivot16
open Layers Raw Census
open scoped Classical Pointwise
local notation "Coord" => Fin 4

variable {k : Type} [Field k] {a b c d e f h i j l m n p q r s t u v w : ℕ}
  {F G H Q R : Form k} {x y : Shape} {α β : k}
local notation "cc" => MvPolynomial.C (σ:=Coord) (R:=Polynomial k)
local notation "xx" => MvPolynomial.X (R:=Polynomial k) (σ:=Coord)

theorem clear_index (α : k) (hF : F ∈ box k a w w) :
    ∃ G ∈ box k a w w,dilation α 0 G = lineX α^w*F := by
  let g (x : Shape) := localX α^(w-ord x)*F.coeff x
  let G := ∑ x ∈ F.support,monomial x (g x)
  have he (x : Shape) : G.coeff x = g x := by
    simp only [G,MvPolynomial.coeff_sum,MvPolynomial.coeff_monomial]
    rw [Finset.sum_ite_eq']
    split
    · rfl
    next h => dsimp only [g];rw [notMem_support_iff.mp h,mul_zero]
  have hz (x : Shape) (hx : x ∉ F.support) : G.coeff x = 0 := by
    rw [he];dsimp only [g];rw [notMem_support_iff.mp hx,mul_zero]
  refine ⟨G,mem_box.mpr (fun x hx => mem_box.mp hF x (by
    by_contra hh;exact mem_support_iff.mp hx (hz _ hh))),?_⟩
  ext x : 1
  rw [dilation_coeff,zero_mul,add_zero,lineX,←map_pow,MvPolynomial.coeff_C_mul]
  by_cases hx : x ∈ F.support
  · have hi := (entry.mp (mem_box.mp hF x hx)).2.1
    rw [he];dsimp only [g];rw [←mul_assoc,←pow_add,Nat.add_sub_of_le hi]
  rw [hz _ hx,notMem_support_iff.mp hx,mul_zero,mul_zero]

theorem drop_scaled (hF : F ∈ box k a w w) (h : lineX α^(m+w) ∣ dilation α 1 F) :
    lineX α^(m-a) ∣ F := by
  rw [line_coeff]
  intro x
  by_cases hx : x ∈ F.support
  · obtain ⟨hd,hi,_⟩ := entry.mp (mem_box.mp hF x hx)
    exact (pow_dvd_pow _ (by omega)).trans (scaled_coeff h x)
  rw [notMem_support_iff.mp hx]
  exact dvd_zero _

theorem cancel_line (h : lineX α^m ∣ lineX α^w*F) : lineX α^(m-w) ∣ F := by
  by_cases hw : w ≤ m
  · have hh : lineX α^w*lineX α^(m-w) ∣ lineX α^w*F := by
      rw [←pow_add,Nat.add_sub_of_le hw]
      exact h
    exact (mul_dvd_mul_iff_left (pow_ne_zero _ (lineX_ne _))).mp hh
  rw [Nat.sub_eq_zero_of_le (le_of_not_ge hw),pow_zero]
  exact one_dvd _

end Pine71.Contact
end
end

/- AsterContactCeiling71 -/
section
/-! No primitive polynomial can have local contact exceeding the sum of its two jet caps. -/
set_option maxHeartbeats 1000000
set_option maxRecDepth 16000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Pine71.Contact
open MvPolynomial Finset Module Koala73.Geometry Koala73.Loom Koala73.PinePivot16
open Layers Raw Census
open scoped Classical Pointwise
local notation "Coord" => Fin 4

variable {k : Type} [Field k] {a b c d e f h i j l m n p q r s t u v w : ℕ}
  {F G H Q R : Form k} {x y : Shape} {α β : k}
local notation "cc" => MvPolynomial.C (σ:=Coord) (R:=Polynomial k)
local notation "xx" => MvPolynomial.X (R:=Polynomial k) (σ:=Coord)

theorem line_prime (α : k) : Prime (lineX α) :=
  (MvPolynomial.prime_C_iff Coord).mpr (Polynomial.prime_X_sub_C _)

theorem misses_line (hH : Atom R H) (α : k) : ¬lineX α ∣ H := by
  intro he
  have hh := ((line_prime α).associated_of_dvd hH.prime he).symm.dvd
  have hd := degree_factor (lineX_ne _) hh
  rw [lineX,totalDegree_C] at hd
  exact hH.degree_pos.not_ge hd

variable [CharP k 2130706433]

theorem contact_clear (hF : F ∈ box k a w w) (hf : lineX α^m ∣ tube α β F) :
    lineX α^(m-a-w) ∣ F := by
  obtain ⟨s₀⟩ := scales_exist k
  obtain ⟨G,hG,he⟩ := clear_index α hF
  have hh : lineX α^(m+w) ∣ tube α β (dilation α 0 G) := by
    rw [he,map_mul,map_pow,lineX,tube_C,add_comm,pow_add]
    exact mul_dvd_mul dvd_rfl hf
  have hd := drop_scaled ((delta_stable β).in_box hG) (scaled_dvd hh)
  have hx := carries (recover β s₀.A s₀.B) hd
  rw [recover_delta] at hx
  have hg := carries (dilation α 0) hx
  rw [he] at hg
  exact cancel_line hg

theorem contact_bound (hH : Atom R H) (hh : lineX α^m ∣ tube α β H) :
    m ≤ H.totalDegree+Raw.index H := by
  have hb := contact_clear (full_box.mpr ⟨le_rfl,le_rfl⟩) hh
  by_contra hn
  exact misses_line hH α ((dvd_pow_self _ (by omega)).trans hb)

end Pine71.Contact
end
end

/- AsterInputPair71 -/
section
/-! At large precision a short coefficient vector and a second scaled vector give independent columns. -/
set_option maxHeartbeats 1000000
set_option maxRecDepth 16000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Pine71.Contact
open MvPolynomial Finset Module Koala73.Geometry Koala73.Loom Koala73.PinePivot16
open Layers Raw Census
open scoped Classical Pointwise
local notation "Coord" => Fin 4

variable {k : Type} [Field k] {a b c d e f h i j l m n p q r s t u v w : ℕ}
  {F G H Q R : Form k} {x y : Shape} {α β : k}
local notation "cc" => MvPolynomial.C (σ:=Coord) (R:=Polynomial k)
local notation "xx" => MvPolynomial.X (R:=Polynomial k) (σ:=Coord)

def rest (m : ℕ) (x : Shape) := m-x.degree-ord x

theorem series_box {g : Shape → ℕ} (hf : F ∈ seriesSpace k (entries a w w) g) :
    F ∈ box k a w w :=
  mem_box.mpr fun x hx => (series_mem.mp hf x hx).1

theorem series_zero {g : Shape → ℕ} (hf : F ∈ seriesSpace k (entries a w w) g)
    (hh : ∀ x ∈ F.support,localX α^(g x) ∣ F.coeff x) : F = 0 := by
  by_contra hn
  obtain ⟨x,hx⟩ := support_nonempty.mpr hn
  have hd := Polynomial.natDegree_le_of_dvd (hh x hx) (mem_support_iff.mp hx)
  rw [Polynomial.natDegree_pow,localX,Polynomial.natDegree_X_sub_C,mul_one] at hd
  exact (series_mem.mp hf x hx).2.not_ge hd

def normalized (α β : k) (s₀ : Scales k) : Form k →ₐ[Polynomial k] Form k :=
  (dilation α 0).comp (recover β s₀.A s₀.B)

theorem normal_box (α β : k) (s₀ : Scales k) (hF : F ∈ box k a w w) :
    normalized α β s₀ F ∈ box k a w w :=
  (dilation_stable α 0).in_box ((recover_stable β s₀.A s₀.B).in_box hF)

theorem normal_dvd (α β : k) (s₀ : Scales k) (F : Form k) (x : Shape) :
    localX α^(ord x) ∣ (normalized α β s₀ F).coeff x := by
  rw [normalized,AlgHom.comp_apply,dilation_coeff,zero_mul,add_zero]
  exact dvd_mul_right ..

variable [CharP k 2130706433]

theorem pair_unique (s₀ : Scales k) (hm : a+2*w ≤ m)
    (hf : F ∈ seriesSpace k (entries a w w) ord)
    (hg : G ∈ seriesSpace k (entries a w w) (rest m))
    (hh : lineX α^m ∣ tube α β (F+normalized α β s₀ G)) : F=0 ∧ G=0 := by
  have hb := contact_clear (Submodule.add_mem _ (series_box hf)
    (normal_box α β s₀ (series_box hg))) hh
  have he : F=0 := by
    refine series_zero (α:=α) hf fun x hx => ?_
    have hw := (entry.mp (series_mem.mp hf _ hx).1).2.1
    have hd : localX α^(ord x) ∣ (F+normalized α β s₀ G).coeff x :=
      (pow_dvd_pow _ (by omega)).trans (line_coeff.mp hb x)
    rw [AddMonoidAlgebra.coeff_add,Finsupp.add_apply] at hd
    exact (dvd_add_left (normal_dvd _ _ _ _ _)).mp hd
  rw [he,zero_add,normalized,AlgHom.comp_apply] at hh
  have hx := scaled_dvd hh
  rw [delta_recover] at hx
  exact ⟨he,series_zero hg (fun x _ => scaled_coeff hx x)⟩

end Pine71.Contact
end
end

/- AsterHighPrecision71 -/
section
/-! An injective linear map at high precision gives the required lower bound with one unit of loss per ordinary jet degree. -/
set_option maxHeartbeats 1000000
set_option maxRecDepth 16000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Pine71.Contact
open MvPolynomial Finset Module Koala73.Geometry Koala73.Loom Koala73.PinePivot16
open Layers Raw Census
open scoped Classical Pointwise
local notation "Coord" => Fin 4

variable {k : Type} [Field k] {a b c d e f h i j l m n p q r s t u v w : ℕ}
  {F G H Q R : Form k} {x y : Shape} {α β : k}
local notation "cc" => MvPolynomial.C (σ:=Coord) (R:=Polynomial k)
local notation "xx" => MvPolynomial.X (R:=Polynomial k) (σ:=Coord)

abbrev Paired (k : Type) [Field k] (a w m : ℕ) :=
  seriesSpace k (entries a w w) ord × seriesSpace k (entries a w w) (rest m)

def register (α β : k) (s₀ : Scales k) (a w m : ℕ) :
    Paired k a w m →ₗ[k] Form k where
  toFun v := v.1.val+normalized α β s₀ v.2.val
  map_add' x y := by
    simp only [Prod.fst_add,Prod.snd_add,Submodule.coe_add,map_add,add_add_add_comm]
  map_smul' c x := by
    simp only [Prod.smul_fst,Prod.smul_snd,Submodule.coe_smul_of_tower,inner_smul,
      map_mul,algHom_C,algebraMap_eq,RingHom.id_apply,mul_add]

theorem register_apply (α β : k) (s₀ : Scales k) (v : Paired k a w m) :
    register α β s₀ a w m v = v.1.val+normalized α β s₀ v.2.val := rfl

theorem paired_dim (k : Type) [Field k] (hm : a+2*w ≤ m) :
    finrank k (Paired k a w m) = columns a w w 1 m := by
  letI : Module.Free k (seriesSpace k (entries a w w) ord) := Module.Free.of_divisionRing k (seriesSpace k (entries a w w) ord)
  letI : Module.Free k (seriesSpace k (entries a w w) (rest m)) := Module.Free.of_divisionRing k (seriesSpace k (entries a w w) (rest m))
  unfold Paired
  rw [Module.finrank_prod,series_dim,series_dim,←sum_add_distrib,columns]
  refine sum_congr rfl fun x hx => ?_
  obtain ⟨hd,hi,_⟩ := entry.mp hx
  rw [rest,one_mul]
  omega

theorem high_lower [CharP k 2130706433] (α β : k) (hm : a+2*w ≤ m) :
    columns a w w 1 m ≤ finrank k (rangeAt α β a w w m) := by
  obtain ⟨s₀⟩ := scales_exist k
  let f := (channel α β m).comp (register α β s₀ a w m)
  have hf : Function.Injective f := by
    apply (injective_iff_map_eq_zero _).mpr
    intro v h
    have h₁ : register α β s₀ a w m v ∈ LinearMap.ker (channel α β m) :=
      LinearMap.mem_ker.mpr h
    obtain ⟨he,hg⟩ := pair_unique s₀ hm v.1.property v.2.property (channel_ker.mp h₁)
    exact Prod.ext (Subtype.ext he) (Subtype.ext hg)
  have hs : LinearMap.range f ≤ rangeAt α β a w w m := by
    rintro _ ⟨v,rfl⟩
    exact ⟨register α β s₀ a w m v,Submodule.add_mem _ (series_box v.1.property)
      (normal_box _ _ _ (series_box v.2.property)),rfl⟩
  have h := Submodule.finrank_mono hs
  rw [LinearMap.finrank_range_of_inj hf,paired_dim k hm] at h
  exact h

end Pine71.Contact
end
end

/- AsterHighColumns71 -/
section
/-! A numerical first moment certificate at high precision makes the selected columns a basis. -/
set_option maxHeartbeats 1000000
set_option maxRecDepth 16000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Pine71.Contact
open MvPolynomial Finset Module Koala73.Geometry Koala73.Loom Koala73.PinePivot16
open Layers Raw Census
open scoped Classical Pointwise
local notation "Coord" => Fin 4

variable {k : Type} [Field k] {a b c d e f h i j l m n p q r s t u v w : ℕ}
  {F G H Q R : Form k} {x y : Shape} {α β : k}
local notation "cc" => MvPolynomial.C (σ:=Coord) (R:=Polynomial k)
local notation "xx" => MvPolynomial.X (R:=Polynomial k) (σ:=Coord)

def Balanced (a w n : ℕ) :=
  a+2*w ≤ n ∧ cost a w w n ≤ columns a w w 1 n

def columnList (α : k) (a w m : ℕ) (j : ↥(shifted a w w m)) :=
  col α m j.val.1 j.val.2

theorem project_smaller (hm : m ≤ n) (h : project α n F = project α n G) :
    project α m F = project α m G := by
  rw [←sub_eq_zero,←map_sub,project_zero] at h ⊢
  exact (pow_dvd_pow _ hm).trans h

theorem loss_inc (hm : m ≤ n) (w : ℕ) (x : Shape) : loss w w m x ≤ loss w w n x :=
  Nat.sub_le_sub_right hm _

variable [CharP k 2130706433]

theorem Balanced.full (h : Balanced a w n) (α β : k) :
    rangeAt α β a w w n = selected α a w w n :=
  Submodule.eq_of_le_of_finrank_le (upper ..)
    ((selected_bound ..).trans (h.2.trans (high_lower α β h.1)))

theorem Balanced.free (h : Balanced a w n) (α : k) :
    LinearIndependent k (columnList α a w n) := by
  apply linearIndependent_iff_card_le_finrank_span.mpr
  change Fintype.card ↥(shifted a w w n) ≤ finrank k (selected α a w w n)
  rw [Fintype.card_coe,card_shifted,←h.full α α]
  exact h.2.trans (high_lower α α h.1)

theorem Balanced.smaller (h : Balanced a w n) (hm : m ≤ n) (α β : k) :
    rangeAt α β a w w m = selected α a w w m := by
  apply le_antisymm (upper ..)
  apply Submodule.span_le.mpr
  rintro _ ⟨j,rfl⟩
  obtain ⟨hx,hi⟩ := mem_sigma.mp j.property
  have hc := col_mem hx ((mem_range.mp hi).trans_le (loss_inc hm _ _)) α
  rw [←h.full α β] at hc
  obtain ⟨F,hF,he⟩ := hc
  exact ⟨F,hF,project_smaller hm he⟩

end Pine71.Contact
end
end

/- AsterCarryColumns71 -/
section
/-! Lift a relation at small precision by multiplying every term by the identical local power. -/
set_option maxHeartbeats 350000
set_option maxRecDepth 16000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Pine71.Contact
open MvPolynomial Finset Module Koala73.Geometry Koala73.Loom Koala73.PinePivot16
open Layers Raw Census
open scoped Classical Pointwise
local notation "Coord" => Fin 4

variable {k : Type} [Field k] {a b c d e f h i j l m n p q r s t u v w : ℕ}
  {F G H Q R : Form k} {x y : Shape} {α β : k}
local notation "cc" => MvPolynomial.C (σ:=Coord) (R:=Polynomial k)
local notation "xx" => MvPolynomial.X (R:=Polynomial k) (σ:=Coord)

def liftColumn (a w : ℕ) (hm : m ≤ n) (j : ↥(shifted a w w m)) :
    ↥(shifted a w w n) :=
  ⟨⟨j.val.1,n-m+j.val.2⟩,by
    obtain ⟨hx,hi⟩ := mem_sigma.mp j.property
    refine mem_sigma.mpr ⟨hx,mem_range.mpr ?_⟩
    have hh := mem_range.mp hi
    change n-m+j.val.2 < loss w w n j.val.1
    unfold loss Tickets.fee at hh ⊢
    omega⟩

theorem column_inj (a w : ℕ) (hm : m ≤ n) :
    Function.Injective (liftColumn a w hm) := by
  rintro ⟨⟨x,i⟩,hi⟩ ⟨⟨y,j⟩,hj⟩ he
  have hx : x=y := congrArg (fun j => j.val.1) he
  have hy : n-m+i=n-m+j := congrArg (fun j => j.val.2) he
  subst y
  obtain rfl := Nat.add_left_cancel hy
  rfl

def colForm (α : k) (x : Shape) (i : ℕ) :=
  (unitJet α).raw i (x 0) (x 1) (x 2) (x 3)

theorem colForm_add (α : k) (x : Shape) (i j : ℕ) :
    colForm α x (i+j) = lineX α^i*colForm α x j := by
  simp only [colForm,unitJet,Jet.raw,pow_add,mul_assoc]

theorem project_rows {ι : Type} [Fintype ι] (α : k) (n : ℕ) (c : ι → k) (u : ι → Form k) :
    (∑ i,c i • project α n (u i)) = 0 ↔ lineX α^n ∣ ∑ i,c i • u i := by
  rw [←project_zero,map_sum]
  simp only [map_smul]

theorem carry_eq (α : k) (hm : m ≤ n) (j : ↥(shifted a w w m)) :
    columnList α a w n (liftColumn a w hm j) =
      project α n (lineX α^(n-m)*colForm α j.val.1 j.val.2) := by
  rw [←colForm_add]
  rfl

theorem lift_relation (hm : m ≤ n) (c : ↥(shifted a w w m) → k)
    (hc : ∑ j, c j • columnList α a w m j = 0) :
    ∑ j, c j • columnList α a w n (liftColumn a w hm j) = 0 := by
  let u (j : ↥(shifted a w w m)) := colForm α j.val.1 j.val.2
  have h₀ := (project_rows α m c u).mp hc
  simp_rw [carry_eq]
  apply (project_rows α n c (fun j => lineX α^(n-m)*u j)).mpr
  simp_rw [←mul_smul_comm,←mul_sum]
  have hh := mul_dvd_mul (dvd_rfl (a:=lineX α^(n-m))) h₀
  rw [←pow_add,Nat.sub_add_cancel hm] at hh
  exact hh

end Pine71.Contact
end
end

/- AsterBalancedRank71 -/
section
/-! Exact local rank at every precision below the balancing certificate. -/
set_option maxHeartbeats 1000000
set_option maxRecDepth 16000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Pine71.Contact
open MvPolynomial Finset Module Koala73.Geometry Koala73.Loom Koala73.PinePivot16
open Layers Raw Census
open scoped Classical Pointwise
local notation "Coord" => Fin 4

variable {k : Type} [Field k] {a b c d e f h i j l m n p q r s t u v w : ℕ}
  {F G H Q R : Form k} {x y : Shape} {α β : k}
local notation "cc" => MvPolynomial.C (σ:=Coord) (R:=Polynomial k)
local notation "xx" => MvPolynomial.X (R:=Polynomial k) (σ:=Coord)

variable [CharP k 2130706433]

theorem Balanced.independent (h : Balanced a w n) (hm : m ≤ n) (α : k) :
    LinearIndependent k (columnList α a w m) := by
  rw [Fintype.linearIndependent_iff]
  intro c hc
  exact Fintype.linearIndependent_iff.mp
    ((h.free α).comp _ (column_inj a w hm)) c (lift_relation hm c hc)

theorem Balanced.rank (h : Balanced a w n) (hm : m ≤ n) (α β : k) :
    finrank k (rangeAt α β a w w m) = cost a w w m := by
  rw [h.smaller hm]
  have he := finrank_span_eq_card (h.independent hm α)
  rw [Fintype.card_coe,card_shifted] at he
  exact he

end Pine71.Contact
end
end

/- AsterPrecision71 -/
section
/-! Exact local contact orders of a primitive equation and cancellation in products. -/
set_option maxHeartbeats 1000000
set_option maxRecDepth 16000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Pine71.Contact
open MvPolynomial Finset Module Koala73.Geometry Koala73.Loom Koala73.PinePivot16
open Layers Raw Census
open scoped Classical Pointwise
local notation "Coord" => Fin 4

variable {k : Type} [Field k] {a b c d e f h i j l m n p q r s t u v w : ℕ}
  {F G H Q R : Form k} {x y : Shape} {α β : k}
local notation "cc" => MvPolynomial.C (σ:=Coord) (R:=Polynomial k)
local notation "xx" => MvPolynomial.X (R:=Polynomial k) (σ:=Coord)

structure Precision (α β : k) (H : Form k) (j : ℕ) : Prop where
  divides : lineX α^j ∣ tube α β H
  next : ¬lineX α^(j+1) ∣ tube α β H

theorem precision_exists [CharP k 2130706433] (hH : Atom R H) (α β : k) :
    ∃ j,Precision α β H j := by
  have h : ∃ j : ℕ,¬lineX α^(j+1) ∣ tube α β H :=
    ⟨H.totalDegree+Raw.index H,fun hh => (Nat.lt_succ_self _).not_ge (contact_bound hH hh)⟩
  refine ⟨Nat.find h,?_,Nat.find_spec h⟩
  generalize he : Nat.find h = j
  cases j with
  | zero => rw [pow_zero];exact one_dvd _
  | succ j =>
    by_contra hn
    have ht := Nat.find_min' h hn
    omega

theorem Precision.cancel (h : Precision α β H j) :
    lineX α^m ∣ tube α β (H*G) ↔ lineX α^(m-j) ∣ tube α β G := by
  rw [map_mul]
  constructor
  · intro hx
    obtain ⟨Q,hQ⟩ := h.divides
    have hn : ¬lineX α ∣ Q := by
      intro hv
      exact h.next (by rw [hQ,pow_succ];exact mul_dvd_mul dvd_rfl hv)
    rw [hQ,mul_assoc] at hx
    exact (line_prime α).pow_dvd_of_dvd_mul_left _ hn (cancel_line hx)
  intro hx
  have hh : m ≤ j+(m-j) := by omega
  exact (pow_dvd_pow _ hh).trans (by rw [pow_add];exact mul_dvd_mul h.divides hx)

theorem Precision.cancel_power (h : Precision α β H j) (e : ℕ) :
    lineX α^m ∣ tube α β (H^e*G) ↔ lineX α^(m-e*j) ∣ tube α β G := by
  induction e generalizing m with
  | zero => rw [pow_zero,one_mul,zero_mul,Nat.sub_zero]
  | succ e ih =>
    rw [pow_succ',mul_assoc,h.cancel,ih,Nat.succ_mul,add_comm (e*j),Nat.sub_sub]

end Pine71.Contact
end
end

/- AsterQuotientRank71 -/
section
/-! Elementary dimension identities for local subquotients, allowing an infinite-dimensional polynomial domain. -/
set_option maxHeartbeats 1000000
set_option maxRecDepth 16000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Pine71.Contact
open MvPolynomial Finset Module Koala73.Geometry Koala73.Loom Koala73.PinePivot16
open Layers Raw Census
open scoped Classical Pointwise
local notation "Coord" => Fin 4

variable {k : Type} [Field k] {a b c d e f h i j l m n p q r s t u v w : ℕ}
  {F G H Q R : Form k} {x y : Shape} {α β : k}
local notation "cc" => MvPolynomial.C (σ:=Coord) (R:=Polynomial k)
local notation "xx" => MvPolynomial.X (R:=Polynomial k) (σ:=Coord)

variable {M N L : Type} [AddCommGroup M] [Module k M]
  [AddCommGroup N] [Module k N] [AddCommGroup L] [Module k L]

theorem same_rank (V : Submodule k M) (f : M →ₗ[k] N) (g : M →ₗ[k] L)
    (h : ∀ x,f x = 0 ↔ g x = 0) :
    finrank k (V.map f) = finrank k (V.map g) := by
  have he : LinearMap.ker f = LinearMap.ker g := by
    ext x
    rw [LinearMap.mem_ker,LinearMap.mem_ker]
    exact h x
  rw [←LinearMap.range_domRestrict,←LinearMap.range_domRestrict,
    ←(f.domRestrict V).quotKerEquivRange.finrank_eq,
    ←(g.domRestrict V).quotKerEquivRange.finrank_eq,LinearMap.ker_domRestrict,
    LinearMap.ker_domRestrict,he]

theorem cut_by {V W : Submodule k M} [Module.Finite k V] (h : W ≤ V) :
    finrank k (V.map W.mkQ)+finrank k W = finrank k V := by
  have ht := (W.mkQ.domRestrict V).finrank_range_add_finrank_ker
  rw [LinearMap.range_domRestrict,LinearMap.ker_domRestrict,Submodule.ker_mkQ,
    ←Submodule.finrank_map_subtype_eq,Submodule.map_comap_eq,Submodule.range_subtype,
    inf_eq_right.mpr h] at ht
  exact ht

theorem cut_domain (V : Submodule k M) (f : M →ₗ[k] N) (W : Submodule k N)
    [Module.Finite k (V.map f)] (h : W ≤ V.map f) :
    finrank k (V.map (W.mkQ.comp f))+finrank k W = finrank k (V.map f) := by
  rw [Submodule.map_comp]
  exact cut_by h

end Pine71.Contact
end
end

/- AsterLocalQuotient71 -/
section
/-! Factor the local contact test by all multiples of the fixed equation with the residual jet caps. -/
set_option maxHeartbeats 1000000
set_option maxRecDepth 16000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Pine71.Contact
open MvPolynomial Finset Module Koala73.Geometry Koala73.Loom Koala73.PinePivot16
open Layers Raw Census
open scoped Classical Pointwise
local notation "Coord" => Fin 4

variable {k : Type} [Field k] {a b c d e f h i j l m n p q r s t u v w : ℕ}
  {F G H Q R : Form k} {x y : Shape} {α β : k}
local notation "cc" => MvPolynomial.C (σ:=Coord) (R:=Polynomial k)
local notation "xx" => MvPolynomial.X (R:=Polynomial k) (σ:=Coord)

def shadow (H : Form k) (α β : k) (a w m : ℕ) : Submodule k (Image α m) :=
  (box k a w w).map ((channel α β m).comp (LinearMap.mulLeft k H))

def modTest (H : Form k) (α β : k) (a w m : ℕ) :=
  (shadow H α β a w m).mkQ.comp (channel α β m)

theorem shadow_le (hb : H ∈ box k b u u) (ha : b ≤ a) (hw : u ≤ w) :
    shadow H α β (a-b) (w-u) m ≤ rangeAt α β a w w m := by
  rintro _ ⟨F,hF,rfl⟩
  refine ⟨H*F,?_,rfl⟩
  have hg := mul_box hb hF
  rwa [Nat.add_sub_of_le ha,Nat.add_sub_of_le hw] at hg

theorem channel_zero : channel α β m F = 0 ↔ lineX α^m ∣ tube α β F := by
  rw [←channel_ker,LinearMap.mem_ker]

theorem modTest_zero : modTest H α β a w m F = 0 ↔
    ∃ G ∈ box k a w w,lineX α^m ∣ tube α β (F-H*G) := by
  rw [modTest,LinearMap.comp_apply,←LinearMap.mem_ker,Submodule.ker_mkQ]
  constructor
  · rintro ⟨G,hG,he⟩
    refine ⟨G,hG,?_⟩
    rw [←channel_zero,map_sub,sub_eq_zero]
    exact he.symm
  rintro ⟨G,hG,he⟩
  rw [←channel_zero,map_sub,sub_eq_zero] at he
  exact ⟨G,hG,he.symm⟩

theorem shadow_dim (hp : Precision α β H j) (a w m : ℕ) :
    finrank k (shadow H α β a w m) = finrank k (rangeAt α β a w w (m-j)) := by
  apply same_rank
  intro F
  change channel α β m (H*F) = 0 ↔ channel α β (m-j) F = 0
  rw [channel_zero,channel_zero,hp.cancel]

theorem modTest_bound [CharP k 2130706433] (hb : H ∈ box k b u u) (ha : b ≤ a)
    (hw : u ≤ w) (hp : Precision α β H j) (hB : Balanced (a-b) (w-u) n) (hm : m-j ≤ n)
    (P : Submodule k (Form k)) (hP : P ≤ box k a w w) :
    finrank k (P.map (modTest H α β (a-b) (w-u) m)) + cost (a-b) (w-u) (w-u) (m-j)
      ≤ cost a w w m := by
  let f := channel α β m
  let V := shadow H α β (a-b) (w-u) m
  have hl : V ≤ (box k a w w).map f := shadow_le hb ha hw
  have h₁ : Module.Finite k ((box k a w w).map f) := finite_rangeAt
  have hg := cut_domain _ f _ hl
  rw [show finrank k V = cost (a-b) (w-u) (w-u) (m-j) from
    (shadow_dim hp _ _ m).trans (hB.rank hm α β)] at hg
  have h₂ : Module.Finite k ((box k a w w).map (V.mkQ.comp f)) := by
    rw [Submodule.map_comp]
    infer_instance
  change finrank k (P.map (V.mkQ.comp f)) + _ ≤ _
  refine (Nat.add_le_add_right (Submodule.finrank_mono (Submodule.map_mono hP)) _).trans ?_
  exact hg.le.trans (upper_dim ..)

end Pine71.Contact
end
end

/- AsterBannerSplit71 -/
section
/-! Take the residue and quotient of each scalar coefficient without changing either jet cap. -/
set_option maxHeartbeats 1000000
set_option maxRecDepth 16000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Pine71.Banner
open Finset Module
open scoped Classical
variable {k : Type} [Field k] {a b c d e f g h i j l m n p q r s t u v w : ℕ}
open Contact Biv
local notation "Coord" => Fin 4
variable {F G H R : Form k} {P Q S : Labels k} {D : Polynomial k}
local notation "cc" => MvPolynomial.C (σ:=Coord) (R:=Polynomial k)
local notation "xx" => MvPolynomial.X (R:=Polynomial k) (σ:=Coord)
local notation "LC" => Polynomial.C (R:=Form k)
local notation "LV" => (Polynomial.X : Labels k)

open MvPolynomial
def repaint (f : Polynomial k → Polynomial k) (F : Form k) :=
  ∑ x ∈ F.support,monomial x (f (F.coeff x))

theorem repaint_coeff (f : Polynomial k → Polynomial k) (hf : f 0=0) (F : Form k) (x : Shape) :
    (repaint f F).coeff x=f (F.coeff x) := by
  rw [repaint,coeff_sum]
  by_cases hx : x ∈ F.support
  · simp [coeff_monomial,hx]
  rw [notMem_support_iff.mp hx,hf]
  refine sum_eq_zero fun y hy => ?_
  rw [coeff_monomial,ite_eq_right (by intro h;subst y;contradiction)]

theorem repaint_box (f : Polynomial k → Polynomial k) (hf : f 0=0)
    (hF : F ∈ box k a w w) : repaint f F ∈ box k a w w := by
  refine mem_box.mpr fun x hx => mem_box.mp hF x ?_
  by_contra he
  exact mem_support_iff.mp hx (by rw [repaint_coeff f hf,notMem_support_iff.mp he,hf])

theorem divide_form (hD : 0<D.natDegree) (hF : F ∈ box k a w w) :
    ∃ G ∈ physical k a w w 0 D.natDegree,∃ R ∈ box k a w w,F=G+cc D*R := by
  have hd : (0:Polynomial k)%D=0 := by simp
  have hq : (0:Polynomial k)/D=0 := by simp
  refine ⟨repaint (· % D) F,(thin_column hD).mpr ⟨repaint_box _ hd hF,fun x => ?_⟩,
    repaint (· / D) F,repaint_box _ hq hF,?_⟩
  · rw [repaint_coeff _ hd]
    exact Polynomial.natDegree_mod_lt _ hD.ne'
  ext x : 1
  rw [AddMonoidAlgebra.coeff_add,Finsupp.add_apply,MvPolynomial.coeff_C_mul,repaint_coeff _ hd,repaint_coeff _ hq]
  exact (EuclideanDomain.mod_add_div _ _).symm

end Pine71.Banner
end
end

/- AsterBannerDivide71 -/
section
/-! Split every allowed label polynomial into a low residue and a multiple with the same caps. -/
set_option maxHeartbeats 1000000
set_option maxRecDepth 16000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Pine71.Banner
open Finset Module
open scoped Classical
variable {k : Type} [Field k] {a b c d e f g h i j l m n p q r s t u v w : ℕ}
open Contact Biv
local notation "Coord" => Fin 4
variable {F G H R : Form k} {P Q S : Labels k} {D : Polynomial k}
local notation "cc" => MvPolynomial.C (σ:=Coord) (R:=Polynomial k)
local notation "xx" => MvPolynomial.X (R:=Polynomial k) (σ:=Coord)
local notation "LC" => Polynomial.C (R:=Form k)
local notation "LV" => (Polynomial.X : Labels k)

theorem collect_low {R : Type} [CommRing R] [Algebra k R] {V : Submodule k R}
    (v : Fin (l+1) → V) (hi : i < l+1) :
    (collect l V v).coeff i=(v ⟨i,hi⟩).val :=
  Polynomial.ofFn_coeff_eq_val_of_lt _ hi

theorem collect_high {R : Type} [CommRing R] [Algebra k R] {V : Submodule k R}
    (v : Fin (l+1) → V) (hi : l+1 ≤ i) :
    (collect l V v).coeff i=0 := Polynomial.ofFn_coeff_eq_zero_of_ge _ hi

theorem divide_labels (hD : 0<D.natDegree) (hP : P ∈ rack k l a w) :
    ∃ Q ∈ slab k l a w D.natDegree,∃ S ∈ rack k l a w,P=Q+LC (cc D)*S := by
  obtain ⟨hd,h⟩ := in_rack.mp hP
  have hp (i : Fin (l+1)) := divide_form hD (h i.val)
  choose G hG R hR he using hp
  let v (i : Fin (l+1)) : physical k a w w 0 D.natDegree := ⟨G i,hG i⟩
  let z (i : Fin (l+1)) : box k a w w := ⟨R i,hR i⟩
  refine ⟨collect l _ v,⟨v,rfl⟩,collect l _ z,⟨z,rfl⟩,?_⟩
  apply Polynomial.ext
  intro i
  rw [Polynomial.coeff_add,Polynomial.coeff_C_mul]
  rcases lt_or_ge i (l+1) with hi|hi
  · rw [collect_low v hi,collect_low z hi]
    exact he ⟨i,hi⟩
  rw [collect_high v hi,collect_high z hi,mul_zero,add_zero]
  exact Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)

theorem rack_product (hF : F ∈ box k b u u) (hP : P ∈ rack k l a w) :
    LC F * P ∈ rack k l (b+a) (u+w) := by
  obtain ⟨hd,h⟩ := in_rack.mp hP
  refine in_rack.mpr ⟨(Polynomial.natDegree_C_mul_le ..).trans hd,fun i => ?_⟩
  rw [Polynomial.coeff_C_mul]
  exact mul_box hF (h i)

theorem rack_const (D : Polynomial k) (hP : P ∈ rack k l a w) :
    LC (cc D) * P ∈ rack k l a w := by
  have hc : cc D ∈ box k 0 0 0 := by
    rw [full_box,Raw.index]
    simp
  simpa only [zero_add] using rack_product hc hP

end Pine71.Banner
end
end

/- AsterBannerLines71 -/
section
/-! The homogeneous fractional-linear transformation preserves each rack. -/
set_option maxHeartbeats 150000
set_option maxRecDepth 16000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Pine71.Banner
open Finset Module
open scoped Classical
variable {k : Type} [Field k] {a b c d e f g h i j l m n p q r s t u v w : ℕ}
open Contact Biv
local notation "Coord" => Fin 4
variable {F G H R : Form k} {P Q S : Labels k} {D : Polynomial k}
local notation "cc" => MvPolynomial.C (σ:=Coord) (R:=Polynomial k)
local notation "xx" => MvPolynomial.X (R:=Polynomial k) (σ:=Coord)
local notation "LC" => Polynomial.C (R:=Form k)
local notation "LV" => (Polynomial.X : Labels k)

variable {A B : Polynomial k}

def line (A B : Polynomial k) := LC (cc A)*LV+LC (cc B)

theorem line_deg (A B : Polynomial k) : (line A B).natDegree≤1 :=
  Polynomial.natDegree_add_le_of_degree_le
    ((Polynomial.natDegree_C_mul_le ..).trans Polynomial.natDegree_X_le) (by simp)

theorem rack_c (hF : F ∈ box k a w w) : LC F ∈ rack k 0 a w := by
  refine in_rack.mpr ⟨by simp,fun i => ?_⟩
  cases i with
  | zero => rw [Polynomial.coeff_C_zero];exact hF
  | succ i => rw [Polynomial.coeff_C_succ];exact zero_mem _

theorem rack_x (hP : P ∈ rack k l a w) : P*LV ∈ rack k (l+1) a w := by
  obtain ⟨hd,hf⟩ := in_rack.mp hP
  refine in_rack.mpr ⟨(Polynomial.natDegree_mul_le).trans
    (Nat.add_le_add hd Polynomial.natDegree_X_le),fun i => ?_⟩
  cases i with
  | zero => rw [Polynomial.coeff_mul_X_zero];exact zero_mem _
  | succ i => rw [Polynomial.coeff_mul_X];exact hf i

theorem rack_line (hP : P ∈ rack k l a w) (A B : Polynomial k) :
    P*line A B ∈ rack k (l+1) a w := by
  have h₁ := rack_const A (rack_x hP)
  have h₂ := rack_const B hP
  rw [line,mul_add,mul_left_comm P (LC (cc A)) LV,mul_comm P (LC (cc B))]
  have h₃ : rack k l a w ≤ rack k (l+1) a w := palette_mono (Nat.le_succ l) le_rfl
  exact Submodule.add_mem _ h₁ (h₃ h₂)

theorem rack_line_pow (hP : P ∈ rack k l a w) (A B : Polynomial k) (i : ℕ) :
    P*line A B^i ∈ rack k (l+i) a w := by
  induction i with
  | zero => rwa [pow_zero,mul_one,add_zero]
  | succ i ih =>
    rw [pow_succ,←mul_assoc,←Nat.add_assoc]
    exact rack_line ih A B

theorem polar_rack (hP : P ∈ rack k l a w) (A B C D : Polynomial k) :
    polar l (line A B) (line C D) P ∈ rack k l a w := by
  obtain ⟨hd,hf⟩ := in_rack.mp hP
  rw [polar_sum hd]
  refine Submodule.sum_mem _ fun i hi => ?_
  have hx := rack_line_pow (rack_line_pow (rack_c (hf i)) A B i) C D (l-i)
  rwa [zero_add,Nat.add_sub_of_le (Nat.le_of_lt_succ (mem_range.mp hi))] at hx

theorem polar_line (x y : Labels k) (A B : Polynomial k) :
    polar 1 x y (line A B)=LC (cc A)*x+LC (cc B)*y := by
  rw [line,map_add,polar_C_mul,polar_X,polar_C,pow_one]

end Pine71.Banner
end
end

/- AsterBannerAxis71 -/
section
/-! The inverse pole transformation and its homogeneous determinant identity. -/
set_option maxHeartbeats 1000000
set_option maxRecDepth 16000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Pine71.Banner
open Finset Module
open scoped Classical
variable {k : Type} [Field k] {a b c d e f g h i j l m n p q r s t u v w : ℕ}
open Contact Biv
local notation "Coord" => Fin 4
variable {F G H R : Form k} {P Q S : Labels k} {D : Polynomial k}
local notation "cc" => MvPolynomial.C (σ:=Coord) (R:=Polynomial k)
local notation "xx" => MvPolynomial.X (R:=Polynomial k) (σ:=Coord)
local notation "LC" => Polynomial.C (R:=Form k)
local notation "LV" => (Polynomial.X : Labels k)

structure Axis (k : Type) [Field k] where
  base : Polynomial k
  grad : Polynomial k
  unit : Polynomial k
  anchor : k

namespace Axis
variable (A : Axis k)

def numerator := line (-A.unit) (Polynomial.C A.anchor*A.unit)
def denominator := line A.grad A.base
def inverseNum := line (-A.base) (Polynomial.C A.anchor*A.unit)
def inverseDen := line A.grad A.unit

def determinant := A.unit*(A.base+Polynomial.C A.anchor*A.grad)

def swap (l : ℕ) : Labels k →ₗ[k] Labels k :=
  (polar l A.inverseNum A.inverseDen).restrictScalars k

theorem stable (P : Labels k) (hp : P∈rack k l a w) : A.swap l P ∈ rack k l a w :=
  polar_rack hp _ _ _ _

theorem back_num :
    polar 1 A.numerator A.denominator A.inverseNum = LC (cc A.determinant)*LV := by
  rw [inverseNum,polar_line,numerator,denominator,line,line,determinant]
  simp only [map_mul,map_neg,map_add]
  ring

theorem back_den :
    polar 1 A.numerator A.denominator A.inverseDen = LC (cc A.determinant) := by
  rw [inverseDen,polar_line,numerator,denominator,line,line,determinant]
  simp only [map_mul,map_neg,map_add]
  ring

theorem back (hp : P.natDegree≤l) :
    polar l A.numerator A.denominator (A.swap l P) = LC (cc A.determinant)^l*P := by
  change polar l A.numerator A.denominator (polar l A.inverseNum A.inverseDen P)=_
  have hu : A.inverseNum.natDegree≤1 := line_deg ..
  have hv : A.inverseDen.natDegree≤1 := line_deg ..
  rw [polar_comp hp hu hv,A.back_num,A.back_den,polar_scaled hp]

theorem back_sub (hp : P.natDegree≤l) (Q : Labels k) (H : Form k) :
    polar l A.numerator A.denominator (A.swap l P-LC H*Q) =
      LC (cc A.determinant)^l*P-LC H*polar l A.numerator A.denominator Q := by
  rw [map_sub,A.back hp,polar_C_mul]

end Axis
end Pine71.Banner
end
end

/- AsterBannerBadge71 -/
section
/-! Coefficient orders in one label parameter over an arbitrary commutative ring. -/
set_option maxHeartbeats 1000000
set_option maxRecDepth 16000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Pine71.Banner
open Finset Module
open scoped Classical
variable {k : Type} [Field k] {a b c d e f g h i j l m n p q r s t u v w : ℕ}

variable {R : Type} [CommRing R] {P Q x y u v : Polynomial R}
local notation "CV" => Polynomial.C (R:=R)
local notation "XV" => (Polynomial.X : Polynomial R)

variable {D : R}

def Badge (D : R) (n : ℕ) (P : Polynomial R) :=
  ∀ i,D^(n-i) ∣ P.coeff i

namespace Badge

theorem zero (P : Polynomial R) : Badge D 0 P := by
  intro i
  rw [Nat.zero_sub,pow_zero]
  exact one_dvd _

theorem weaken (h : Badge D m P) (hn : n≤m) : Badge D n P :=
  fun i => (pow_dvd_pow D (Nat.sub_le_sub_right hn i)).trans (h i)

theorem one (h : D ∣ P.coeff 0) : Badge D 1 P := by
  intro i
  cases i with
  | zero => rwa [Nat.sub_zero,pow_one]
  | succ i => rw [show 1-(i+1)=0 by omega,pow_zero];exact one_dvd _

theorem mul (h : Badge D m P) (g : Badge D n Q) : Badge D (m+n) (P*Q) := by
  intro i
  rw [Polynomial.coeff_mul]
  refine Finset.dvd_sum fun x hx => ?_
  have he := mem_antidiagonal.mp hx
  have hh := mul_dvd_mul (h x.1) (g x.2)
  rw [←pow_add] at hh
  exact (pow_dvd_pow D (by omega)).trans hh

theorem pow (h : Badge D 1 P) (i : ℕ) : Badge D i (P^i) := by
  induction i with
  | zero => exact zero _
  | succ i ih => rw [pow_succ];exact ih.mul h

theorem right (h : Badge D n P) (Q : Polynomial R) : Badge D n (P*Q) :=
  h.mul (zero Q)

theorem of_dvd (h : CV D^n ∣ P) : Badge D n P := by
  intro i
  rw [←map_pow,Polynomial.C_dvd_iff_dvd_coeff] at h
  exact (pow_dvd_pow D (Nat.sub_le n i)).trans (h i)

theorem sum {ι : Type} {s : Finset ι} {p : ι → Polynomial R}
    (h : ∀ i∈s,Badge D n (p i)) : Badge D n (∑ i∈s,p i) := by
  intro j
  rw [Polynomial.finsetSum_coeff]
  exact Finset.dvd_sum fun i hi => h i hi j

end Badge
end Pine71.Banner
end
end

/- AsterBannerContact71 -/
section
/-! Contact in the translated label, with powers of one common pole polynomial. -/
set_option maxHeartbeats 1000000
set_option maxRecDepth 16000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Pine71.Banner
open Finset Module
open scoped Classical
variable {k : Type} [Field k] {a b c d e f g h i j l m n p q r s t u v w : ℕ}
open Contact Biv
local notation "Coord" => Fin 4
variable {F G H R : Form k} {P Q S : Labels k} {D : Polynomial k}
local notation "cc" => MvPolynomial.C (σ:=Coord) (R:=Polynomial k)
local notation "xx" => MvPolynomial.X (R:=Polynomial k) (σ:=Coord)
local notation "LC" => Polynomial.C (R:=Form k)
local notation "LV" => (Polynomial.X : Labels k)

def conditions (D : Polynomial k) (b : ℕ) (P : Labels k) :=
  ∀ i < b,cc D^(b-i) ∣ (Polynomial.taylor (xx 0) P).coeff i

def atPole (D : Polynomial k) (b : ℕ) : Submodule k (Labels k) where
  carrier := {P | conditions D b P}
  zero_mem' := by
    intro i hi
    rw [map_zero,Polynomial.coeff_zero]
    exact dvd_zero _
  add_mem' := by
    intro P Q hP hQ i hi
    rw [map_add,Polynomial.coeff_add]
    exact dvd_add (hP i hi) (hQ i hi)
  smul_mem' := by
    intro c P hP i hi
    rw [LinearMap.map_smul_of_tower,Polynomial.coeff_smul,Algebra.smul_def]
    exact dvd_mul_of_dvd_right (hP i hi) _

theorem at_iff : P ∈ atPole D b ↔
    ∀ i < b,cc D^(b-i) ∣ (Polynomial.taylor (xx 0) P).coeff i := Iff.rfl

theorem pole_zero (D : Polynomial k) : atPole D 0=⊤ := by
  apply top_unique
  exact fun _ _ i hi => (Nat.not_lt_zero _ hi).elim

theorem pole_mul (hP : P ∈ atPole D b) (F : Form k) : LC F*P ∈ atPole D b := by
  intro i hi
  rw [Polynomial.taylor_mul,Polynomial.taylor_C,Polynomial.coeff_C_mul]
  exact dvd_mul_of_dvd_right (hP i hi) _

theorem pole_shift (hD : D≠0) :
    LC (cc D)*P ∈ atPole D (b+1) ↔ P ∈ atPole D b := by
  have hd : cc D ≠ 0 := MvPolynomial.C_ne_zero.mpr hD
  constructor
  · intro h i hi
    have he := h i (by omega)
    rw [Polynomial.taylor_mul,Polynomial.taylor_C,Polynomial.coeff_C_mul,
      show b+1-i=b-i+1 by omega,pow_succ'] at he
    exact (mul_dvd_mul_iff_left hd).mp he
  intro h i hi
  rw [Polynomial.taylor_mul,Polynomial.taylor_C,Polynomial.coeff_C_mul]
  rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ hi) with rfl|he
  · rw [show i+1-i=1 by omega,pow_one]
    exact dvd_mul_right _ _
  rw [show b+1-i=b-i+1 by omega,pow_succ']
  exact mul_dvd_mul_left _ (h i he)

def tangent (k : Type) [Field k] : Labels k :=
  Polynomial.X - Polynomial.C (MvPolynomial.X (σ:=Fin 4) (R:=Polynomial k) 0)

theorem tangent_mem (D : Polynomial k) (b : ℕ) (P : Labels k) :
    tangent k ^ b * P ∈ atPole D b := by
  intro i hi
  rw [tangent,Polynomial.taylor_mul,Polynomial.taylor_pow,Polynomial.taylor_X_sub_C,
    Polynomial.X_pow_dvd_iff.mp (dvd_mul_right _ _) i hi]
  exact dvd_zero _

end Pine71.Banner
end
end

/- AsterBannerBadgeLift71 -/
section
/-! Pulling the translated contact back through any trial substitution. -/
set_option maxHeartbeats 1000000
set_option maxRecDepth 16000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Pine71.Banner
open Finset Module
open scoped Classical
variable {k : Type} [Field k] {a b c d e f g h i j l m n p q r s t u v w : ℕ}
open Contact Biv
local notation "Coord" => Fin 4
variable {F G H R : Form k} {P Q S : Labels k} {D : Polynomial k}
local notation "cc" => MvPolynomial.C (σ:=Coord) (R:=Polynomial k)
local notation "xx" => MvPolynomial.X (R:=Polynomial k) (σ:=Coord)
local notation "LC" => Polynomial.C (R:=Form k)
local notation "LV" => (Polynomial.X : Labels k)

variable {T : Type} [CommRing T] {f₀ : Labels k →+* Polynomial T} {δ : T}

theorem pole_badge (hD : f₀ (LC (cc D))=Polynomial.C δ)
    (hp : P ∈ atPole D a) (hl : P.natDegree≤l) (x y : Labels k)
    (hx : δ ∣ (f₀ (x-LC (xx 0)*y)).coeff 0) :
    Badge δ a (f₀ (polar l x y P)) := by
  have ht : (Polynomial.taylor (xx 0) P).natDegree≤l := by
    rw [Polynomial.natDegree_taylor]
    exact hl
  rw [←translated hl (xx 0),polar_sum ht,map_sum]
  refine Badge.sum fun i hi => ?_
  rw [map_mul,map_mul,map_pow,map_pow]
  have hu := (Badge.one hx).pow i
  have hc : Badge δ (a-i) (f₀ (LC ((Polynomial.taylor (xx 0) P).coeff i))) := by
    by_cases he : i<a
    · have hg := map_dvd f₀ (map_dvd LC (hp i he))
      rw [map_pow,map_pow,hD] at hg
      exact Badge.of_dvd hg
    rw [Nat.sub_eq_zero_of_le (le_of_not_gt he)]
    exact Badge.zero _
  exact ((hc.mul hu).weaken (by omega)).right _

namespace Axis
variable (A : Axis k)

def gapLine := A.numerator-LC (xx 0)*A.denominator

theorem lift (hD : f₀ (LC (cc D))=Polynomial.C δ)
    (hp : P ∈ rack k l a w) (hq : Q.natDegree≤l)
    (hc : A.swap l P-LC H*Q ∈ atPole D a) (hx : δ ∣ (f₀ A.gapLine).coeff 0) :
    Badge δ a (f₀ (LC (cc A.determinant)^l*P-LC H*polar l A.numerator A.denominator Q)) := by
  have hl : (A.swap l P-LC H*Q).natDegree≤l :=
    (Polynomial.natDegree_sub_le ..).trans
      (max_le (in_rack.mp (A.stable P hp)).1 ((Polynomial.natDegree_C_mul_le ..).trans hq))
  have he := pole_badge hD hc hl A.numerator A.denominator hx
  rw [A.back_sub (in_rack.mp hp).1 Q H] at he
  exact he

end Axis
end Pine71.Banner
end
end

/- AsterBannerLabel71 -/
section
/-! The Taylor coefficient at a physical label and its substitution law. -/
set_option maxHeartbeats 1000000
set_option maxRecDepth 16000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Pine71.Banner
open Finset Module
open scoped Classical
variable {k : Type} [Field k] {a b c d e f g h i j l m n p q r s t u v w : ℕ}
open Contact Biv
local notation "Coord" => Fin 4
variable {F G H R : Form k} {P Q S : Labels k} {D : Polynomial k}
local notation "cc" => MvPolynomial.C (σ:=Coord) (R:=Polynomial k)
local notation "xx" => MvPolynomial.X (R:=Polynomial k) (σ:=Coord)
local notation "LC" => Polynomial.C (R:=Form k)
local notation "LV" => (Polynomial.X : Labels k)

variable {T : Type} [CommRing T]

def atLabel (z : k) (i : ℕ) : Labels k →ₗ[Form k] Form k :=
  (Polynomial.lcoeff _ i).comp (Polynomial.taylor (cc (Polynomial.C z)))

theorem label_eq (z : k) (i : ℕ) (P : Labels k) :
    atLabel z i P=(Polynomial.taylor (cc (Polynomial.C z)) P).coeff i := rfl

theorem label_mul (z : k) (i : ℕ) (F : Form k) (P : Labels k) :
    atLabel z i (LC F*P)=F*atLabel z i P := by
  rw [label_eq,Polynomial.taylor_mul,Polynomial.taylor_C,Polynomial.coeff_C_mul,label_eq]

theorem label_line (z : k) (A B : Polynomial k) :
    atLabel z 0 (line A B)=cc (A*Polynomial.C z+B) := by
  rw [label_eq,Polynomial.taylor_coeff_zero,line,Polynomial.eval_add,Polynomial.eval_mul,
    Polynomial.eval_C,Polynomial.eval_C,Polynomial.eval_X,map_add,map_mul]

def labelRead (z : k) (φ : Form k →+* T) : Labels k →+* Polynomial T :=
  (Polynomial.mapRingHom φ).comp (Polynomial.taylorAlgHom (cc (Polynomial.C z))).toRingHom

theorem read_at (z : k) (φ : Form k →+* T) (P : Labels k) (i : ℕ) :
    (labelRead z φ P).coeff i=φ (atLabel z i P) :=
  Polynomial.coeff_map (p:=Polynomial.taylor (cc (Polynomial.C z)) P) φ i

theorem read_const (z : k) (φ : Form k →+* T) (F : Form k) :
    labelRead z φ (LC F)=Polynomial.C (φ F) := by
  change (Polynomial.taylor _ (LC F)).map φ=_
  rw [Polynomial.taylor_C,Polynomial.map_C]

namespace Axis
variable (A : Axis k)

def factorAt (z : k) := A.grad*Polynomial.C z + A.base

theorem label_gap (z : k) :
    atLabel z 0 A.gapLine=cc ((Polynomial.C A.anchor-Polynomial.C z)*A.unit)-xx 0*cc (A.factorAt z) := by
  rw [gapLine,map_sub,label_mul,numerator,denominator,label_line,label_line,factorAt]
  congr 2
  ring

end Axis
end Pine71.Banner
end
end

end
end UnitArc022

section UnitArc023
-- Adapted from the Koala 71.00 proof for Koala 71.01. This file incorporates selected, revised and regrouped proofs.

section
set_option autoImplicit false
set_option linter.unusedSectionVars false

/- AsterBannerPull71 -/
section
/-! After a label derivative of order i, the common pole still counts with exponent a minus i. -/
set_option maxHeartbeats 1000000
set_option maxRecDepth 16000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Pine71.Banner
open Finset Module
open scoped Classical
variable {k : Type} [Field k] {a b c d e f g h i j l m n p q r s t u v w : ℕ}
open Contact Biv
local notation "Coord" => Fin 4
variable {F G H R : Form k} {P Q S : Labels k} {D : Polynomial k}
local notation "cc" => MvPolynomial.C (σ:=Coord) (R:=Polynomial k)
local notation "xx" => MvPolynomial.X (R:=Polynomial k) (σ:=Coord)
local notation "LC" => Polynomial.C (R:=Form k)
local notation "LV" => (Polynomial.X : Labels k)

namespace Axis
variable {A : Axis k} {z : k} {g₀ : Polynomial k}

def residue (A : Axis k) (D : Polynomial k) (z : k) (g₀ : Polynomial k) :=
  D ∣ (Polynomial.C A.anchor-Polynomial.C z)*A.unit-g₀*A.factorAt z

variable {T : Type} [CommRing T] {φ : Form k →+* T}

theorem gap_trace (hr : A.residue D z g₀)
    (ht : φ (cc D) ∣ φ (xx 0)-φ (cc g₀)) :
    φ (cc D) ∣ (labelRead z φ A.gapLine).coeff 0 := by
  have hx := map_dvd φ (map_dvd cc hr)
  rw [map_sub,map_sub,map_mul cc g₀,map_mul φ (cc g₀)] at hx
  have hy := dvd_mul_of_dvd_left ht (φ (cc (A.factorAt z)))
  rw [sub_mul] at hy
  rw [read_at,A.label_gap,map_sub,map_mul φ (xx 0)]
  have hh := dvd_sub hx hy
  rwa [sub_sub_sub_cancel_right] at hh

theorem pull (hr : A.residue D z g₀)
    (ht : φ (cc D) ∣ φ (xx 0)-φ (cc g₀))
    (hp : P ∈ rack k l a w) (hq : Q.natDegree≤l)
    (hc : A.swap l P-LC H*Q ∈ atPole D a) (i : ℕ) :
    ∃ G,φ (cc D)^(a-i) ∣ φ (cc (A.determinant^l)*atLabel z i P-H*G) := by
  have he := A.lift (read_const z φ (cc D)) hp hq hc (gap_trace hr ht) i
  rw [read_at,map_sub (atLabel z i),←map_pow LC,label_mul,label_mul,←map_pow cc] at he
  exact ⟨_,he⟩

end Axis
end Pine71.Banner
end
end

/- AsterBannerLight71 -/
section
/-! Translation by the zeroth jet preserves the scalar residue space. -/
set_option maxHeartbeats 1000000
set_option maxRecDepth 16000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Pine71.Banner
open Finset Module
open scoped Classical
variable {k : Type} [Field k] {a b c d e f g h i j l m n p q r s t u v w : ℕ}
open Contact Biv
local notation "Coord" => Fin 4
variable {F G H R : Form k} {P Q S : Labels k} {D : Polynomial k}
local notation "cc" => MvPolynomial.C (σ:=Coord) (R:=Polynomial k)
local notation "xx" => MvPolynomial.X (R:=Polynomial k) (σ:=Coord)
local notation "LC" => Polynomial.C (R:=Form k)
local notation "LV" => (Polynomial.X : Labels k)

def Light (h : ℕ) (F : Form k) := ∀ x,(F.coeff x).natDegree<h

theorem Light.zero (hh : 0<h) : Light h (0 : Form k) := by
  intro x
  simp [hh]

theorem Light.add (hF : Light h F) (hG : Light h G) : Light h (F+G) := by
  intro x
  rw [AddMonoidAlgebra.coeff_add,Finsupp.add_apply]
  exact lt_of_le_of_lt (Polynomial.natDegree_add_le ..) (max_lt (hF _) (hG _))

theorem Light.sum {ι : Type} (hh : 0<h) (T : Finset ι) (f : ι → Form k)
    (hf : ∀ i ∈ T,Light h (f i)) : Light h (∑ i ∈ T,f i) := by
  induction T using Finset.induction_on with
  | empty => rw [sum_empty];exact zero hh
  | @insert a T ha ih =>
    rw [sum_insert ha]
    exact (hf a (mem_insert_self ..)).add (ih (fun i hi => hf i (mem_insert_of_mem hi)))

theorem Light.nat_mul (hh : 0<h) (hF : Light h F) (n : ℕ) : Light h ((n:Form k)*F) := by
  induction n with
  | zero => rw [Nat.cast_zero,zero_mul];exact zero hh
  | succ n ih => rw [Nat.cast_succ,add_mul,one_mul];exact ih.add hF

theorem Light.mul_var (hh : 0<h) (hF : Light h F) (i : Coord) : Light h (F*xx i) := by
  intro x
  rw [MvPolynomial.coeff_mul_X']
  split
  · exact hF _
  rw [Polynomial.natDegree_zero]
  exact hh

theorem Light.mul_pow (hh : 0<h) (hF : Light h F) (n : ℕ) : Light h (F*xx 0^n) := by
  induction n with
  | zero => rw [pow_zero,mul_one];exact hF
  | succ n ih => rw [pow_succ,←mul_assoc];exact ih.mul_var hh _

theorem slab_light (hh : 0<h) (hP : P ∈ slab k l a w h) (i : ℕ) : Light h (P.coeff i) :=
  ((thin_column hh).mp ((in_slab.mp hP).2 i)).2

theorem taylor_light (hh : 0<h) (hP : P ∈ slab k l a w h) (i : ℕ) :
    Light h ((Polynomial.taylor (xx 0) P).coeff i) := by
  rw [Polynomial.taylor_coeff,Polynomial.eval_eq_sum,Polynomial.sum_def]
  apply Light.sum hh
  intro j _
  rw [Polynomial.hasseDeriv_coeff]
  exact ((slab_light hh hP _).nat_mul hh _).mul_pow hh _

end Pine71.Banner
end
end

/- AsterBannerResidue71 -/
section
/-! In one residue layer, a contact is precisely divisibility by the translated label. -/
set_option maxHeartbeats 1000000
set_option maxRecDepth 16000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Pine71.Banner
open Finset Module
open scoped Classical
variable {k : Type} [Field k] {a b c d e f g h i j l m n p q r s t u v w : ℕ}
open Contact Biv
local notation "Coord" => Fin 4
variable {F G H R : Form k} {P Q S : Labels k} {D : Polynomial k}
local notation "cc" => MvPolynomial.C (σ:=Coord) (R:=Polynomial k)
local notation "xx" => MvPolynomial.X (R:=Polynomial k) (σ:=Coord)
local notation "LC" => Polynomial.C (R:=Form k)
local notation "LV" => (Polynomial.X : Labels k)

theorem Light.cancel (hF : Light D.natDegree F) (h : cc D ∣ F) : F=0 := by
  obtain ⟨G,rfl⟩ := h
  by_contra he
  obtain ⟨x,hx⟩ := MvPolynomial.support_nonempty.mpr he
  have hm : (cc D*G).coeff x ≠ 0 := MvPolynomial.mem_support_iff.mp hx
  have hd := hF x
  rw [MvPolynomial.coeff_C_mul] at hm hd
  exact (Polynomial.natDegree_le_of_dvd (dvd_mul_right _ _) hm).not_gt hd

theorem residue_dvd (hD : 0<D.natDegree) (hP : P ∈ slab k l a w D.natDegree)
    (he : P-LC (cc D)*Q ∈ atPole D b) : tangent k ^ b ∣ P := by
  have hz : LV^b ∣ Polynomial.taylor (xx 0) P := by
    refine Polynomial.X_pow_dvd_iff.mpr fun i hi => ?_
    have hh := (dvd_pow_self (cc D) (show b-i ≠ 0 by omega)).trans (he i hi)
    rw [map_sub,Polynomial.coeff_sub,Polynomial.taylor_mul,Polynomial.taylor_C,
      Polynomial.coeff_C_mul] at hh
    exact (taylor_light hD hP i).cancel ((dvd_sub_left (dvd_mul_right _ _)).mp hh)
  obtain ⟨S,hs⟩ := hz
  refine ⟨Polynomial.taylor (-(xx 0)) S,?_⟩
  apply Polynomial.taylor_injective (xx 0)
  rw [tangent,Polynomial.taylor_mul,Polynomial.taylor_pow,Polynomial.taylor_X_sub_C,
    Polynomial.taylor_taylor,add_neg_cancel,Polynomial.taylor_zero,hs]

theorem residue_pole (hD : 0<D.natDegree) (hP : P ∈ slab k l a w D.natDegree) :
    P ∈ atPole D b ↔ tangent k ^ b ∣ P := by
  constructor
  · intro h
    apply residue_dvd (Q:=(0:Labels k)) hD hP
    have hh : P-LC (cc D)*(0:Labels k)=P := by simp
    rw [hh]
    exact h
  rintro ⟨Q,rfl⟩
  exact tangent_mem D b Q

theorem pole_separate (hD : 0<D.natDegree) (hP : P ∈ slab k l a w D.natDegree)
    (he : P-LC (cc D)*Q ∈ atPole D b) : P ∈ atPole D b :=
  (residue_pole hD hP).mpr (residue_dvd hD hP he)

end Pine71.Banner
end
end

/- AsterBannerColumn71 -/
section
/-! The zeroth jet raises exactly the total cap and preserves the other two bounds. -/
set_option maxHeartbeats 1000000
set_option maxRecDepth 16000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Pine71.Banner
open Finset Module
open scoped Classical
variable {k : Type} [Field k] {a b c d e f g h i j l m n p q r s t u v w : ℕ}
open Contact Biv
local notation "Coord" => Fin 4
variable {F G H R : Form k} {P Q S : Labels k} {D : Polynomial k}
local notation "cc" => MvPolynomial.C (σ:=Coord) (R:=Polynomial k)
local notation "xx" => MvPolynomial.X (R:=Polynomial k) (σ:=Coord)
local notation "LC" => Polynomial.C (R:=Form k)
local notation "LV" => (Polynomial.X : Labels k)

theorem box_zero_var : xx 0 ∈ box k 1 0 0 := by
  refine mem_box.mpr fun x hx => ?_
  rw [MvPolynomial.support_X,mem_singleton] at hx
  subst x
  rw [entry,ord_eq,deg_eq]
  simp [Finsupp.single_apply]

theorem raise_column (hh : 0<h) (hF : F ∈ physical k a w w 0 h) :
    xx 0 * F ∈ physical k (a+1) w w 0 h := by
  obtain ⟨hb,hf⟩ := (thin_column hh).mp hF
  refine (thin_column hh).mpr ⟨?_,?_⟩
  · simpa only [zero_add,add_comm 1] using mul_box box_zero_var hb
  rw [mul_comm]
  exact Light.mul_var hh hf _

theorem drop_column (hh : 0<h) (hF : xx 0 * F ∈ physical k a w w 0 h) :
    F ∈ physical k (a-1) w w 0 h ∧ (a=0 → F=0) := by
  by_cases he : F=0
  · exact ⟨by rw [he];exact Submodule.zero_mem _,fun _ => he⟩
  obtain ⟨hb,hf⟩ := (thin_column hh).mp hF
  have hx : xx 0 ≠ 0 := MvPolynomial.X_ne_zero _
  rw [full_box,MvPolynomial.totalDegree_mul_of_isDomain hx he,MvPolynomial.totalDegree_X,
    Raw.index_mul hx he] at hb
  refine ⟨(thin_column hh).mpr ⟨full_box.mpr ⟨by omega,by omega⟩,fun x => ?_⟩,by omega⟩
  rw [←MvPolynomial.coeff_X_mul x 0 F]
  exact hf _

theorem column_mono (ha : a≤b) : physical k a w w 0 h ≤ physical k b w w 0 h := by
  intro F hF
  refine phys_mem.mpr fun x hx => ⟨?_,(phys_mem.mp hF x hx).2⟩
  exact mem_box.mp (box_mono ha le_rfl le_rfl (phys_le hF)) x hx

end Pine71.Banner
end
end

/- AsterBannerTangent71 -/
section
/-! Multiplication by the translated label consumes one unit of each ordinary degree. -/
set_option maxHeartbeats 1000000
set_option maxRecDepth 16000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Pine71.Banner
open Finset Module
open scoped Classical
variable {k : Type} [Field k] {a b c d e f g h i j l m n p q r s t u v w : ℕ}
open Contact Biv
local notation "Coord" => Fin 4
variable {F G H R : Form k} {P Q S : Labels k} {D : Polynomial k}
local notation "cc" => MvPolynomial.C (σ:=Coord) (R:=Polynomial k)
local notation "xx" => MvPolynomial.X (R:=Polynomial k) (σ:=Coord)
local notation "LC" => Polynomial.C (R:=Form k)
local notation "LV" => (Polynomial.X : Labels k)

theorem tangent_ne (k : Type) [Field k] : tangent k ≠ 0 := Polynomial.X_sub_C_ne_zero _

theorem tangent_degree (k : Type) [Field k] : (tangent k).natDegree=1 :=
  Polynomial.natDegree_X_sub_C _

theorem tangent_coeff (Q : Labels k) (i : ℕ) :
    (tangent k*Q).coeff i=(LV*Q).coeff i - xx 0 * Q.coeff i := by
  have he : tangent k * Q = LV*Q-LC (xx 0)*Q := _root_.sub_mul LV (LC (xx 0)) Q
  rw [he,Polynomial.coeff_sub,Polynomial.coeff_C_mul]

theorem raise_tangent (hh : 0<h) (hP : P ∈ slab k l a w h) :
    tangent k*P ∈ slab k (l+1) (a+1) w h := by
  obtain ⟨hd,hc⟩ := in_slab.mp hP
  refine in_slab.mpr ⟨Polynomial.natDegree_mul_le.trans ?_,fun i => ?_⟩
  · rw [tangent_degree]
    omega
  rw [tangent_coeff]
  refine Submodule.sub_mem _ ?_ (raise_column hh (hc i))
  cases i with
  | zero => rw [Polynomial.coeff_X_mul_zero];exact Submodule.zero_mem _
  | succ i => rw [Polynomial.coeff_X_mul];exact column_mono (by omega) (hc i)

theorem drop_rows (hh : 0<h) (hP : tangent k*P ∈ slab k l a w h) (i : ℕ) :
    P.coeff i ∈ physical k (a-1) w w 0 h ∧ (a=0 → P.coeff i=0) := by
  induction i with
  | zero =>
    apply drop_column hh
    have he := (in_slab.mp hP).2 0
    rw [tangent_coeff,Polynomial.coeff_X_mul_zero,zero_sub] at he
    exact (Submodule.neg_mem_iff _).mp he
  | succ i ih =>
    apply drop_column hh
    have he := (in_slab.mp hP).2 (i+1)
    rw [tangent_coeff,Polynomial.coeff_X_mul] at he
    exact (Submodule.sub_mem_iff_right _ (column_mono (Nat.sub_le _ _) ih.1)).mp he

theorem drop_tangent (hh : 0<h) (hP : tangent k*P ∈ slab k l a w h) :
    P ∈ slab k (l-1) (a-1) w h ∧ (a=0 → P=0) := by
  refine ⟨in_slab.mpr ⟨?_,fun i => (drop_rows hh hP i).1⟩,fun ha => ?_⟩
  · by_cases he : P=0
    · rw [he,Polynomial.natDegree_zero];omega
    have hd := (in_slab.mp hP).1
    rw [Polynomial.natDegree_mul (tangent_ne _) he,tangent_degree] at hd
    omega
  apply Polynomial.ext
  intro i
  rw [Polynomial.coeff_zero]
  exact (drop_rows hh hP i).2 ha

end Pine71.Banner
end
end

/- AsterBannerKernel71 -/
section
/-! An exact description of the kernel in one residue layer. -/
set_option maxHeartbeats 1000000
set_option maxRecDepth 16000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Pine71.Banner
open Finset Module
open scoped Classical
variable {k : Type} [Field k] {a b c d e f g h i j l m n p q r s t u v w : ℕ}
open Contact Biv
local notation "Coord" => Fin 4
variable {F G H R : Form k} {P Q S : Labels k} {D : Polynomial k}
local notation "cc" => MvPolynomial.C (σ:=Coord) (R:=Polynomial k)
local notation "xx" => MvPolynomial.X (R:=Polynomial k) (σ:=Coord)
local notation "LC" => Polynomial.C (R:=Form k)
local notation "LV" => (Polynomial.X : Labels k)

theorem raise_iterate (hh : 0<h) (hP : P ∈ slab k l a w h) (b : ℕ) :
    tangent k ^ b * P ∈ slab k (l+b) (a+b) w h := by
  induction b with
  | zero => simpa only [pow_zero,one_mul,add_zero] using hP
  | succ b ih =>
    rw [pow_succ',mul_assoc]
    exact raise_tangent hh ih

theorem drop_iterate (hh : 0<h) (hP : tangent k ^ b * P ∈ slab k l a w h) :
    P ∈ slab k (l-b) (a-b) w h ∧ (a < b → P=0) := by
  induction b generalizing l a with
  | zero =>
    rw [pow_zero,one_mul] at hP
    exact ⟨hP,by omega⟩
  | succ b ih =>
    rw [pow_succ',mul_assoc] at hP
    obtain ⟨hq,he⟩ := drop_tangent hh hP
    obtain ⟨hs,hz⟩ := ih hq
    rw [Nat.sub_sub,Nat.sub_sub,add_comm 1] at hs
    refine ⟨hs,fun ha => ?_⟩
    by_cases h₀ : a=0
    · exact (mul_eq_zero.mp (he h₀)).resolve_left (pow_ne_zero _ (tangent_ne k))
    exact hz (by omega)

def remainderBox (k : Type) [Field k] (l a w h b : ℕ) :=
  if b≤a then slab k (l-b) (a-b) w h else ⊥

theorem residue_kernel (hD : 0<D.natDegree) (hl : b≤l) (a w : ℕ) :
    slab k l a w D.natDegree ⊓ atPole D b =
      (remainderBox k l a w D.natDegree b).map (LinearMap.mulLeft k (tangent k ^ b)) := by
  apply le_antisymm
  · intro P hP
    obtain ⟨hp,he⟩ := Submodule.mem_inf.mp hP
    obtain ⟨Q,rfl⟩ := (residue_pole hD hp).mp he
    refine ⟨Q,?_,rfl⟩
    obtain ⟨hq,hz⟩ := drop_iterate hD hp
    rw [remainderBox]
    split
    · exact hq
    change Q=0
    exact hz (by omega)
  rintro _ ⟨P,hP,rfl⟩
  change tangent k ^ b * P ∈ _
  refine Submodule.mem_inf.mpr ⟨?_,tangent_mem D b P⟩
  rw [remainderBox] at hP
  split at hP
  · rename_i ha
    have hh := raise_iterate hD hP b
    rwa [Nat.sub_add_cancel hl,Nat.sub_add_cancel ha] at hh
  change P=0 at hP
  rw [hP,mul_zero]
  exact Submodule.zero_mem _

end Pine71.Banner
end
end

/- AsterBannerLinear71 -/
section
/-! Linear identities for one low residue and the shifted quotient. -/
set_option maxHeartbeats 1000000
set_option maxRecDepth 16000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Pine71.Banner
open Finset Module
open scoped Classical
variable {k : Type} [Field k] {a b c d e f g h i j l m n p q r s t u v w : ℕ}

variable {M N L : Type} [AddCommGroup M] [Module k M]
  [AddCommGroup N] [Module k N] [AddCommGroup L] [Module k L]

theorem same_finite (V : Submodule k M) (f : M →ₗ[k] N) (g : M →ₗ[k] L)
    (h : ∀ x,f x = 0 ↔ g x = 0) [Module.Finite k (V.map g)] :
    Module.Finite k (V.map f) := by
  have he : LinearMap.ker f = LinearMap.ker g := by
    ext x
    rw [LinearMap.mem_ker,LinearMap.mem_ker]
    exact h x
  have hg : Module.Finite k (LinearMap.range (g.domRestrict V)) := by
    rw [LinearMap.range_domRestrict]
    infer_instance
  rw [←LinearMap.range_domRestrict]
  have hh := Module.Finite.equiv (g.domRestrict V).quotKerEquivRange.symm
  have hg' : Module.Finite k (V ⧸ LinearMap.ker (f.domRestrict V)) := by
    rw [LinearMap.ker_domRestrict,he,←LinearMap.ker_domRestrict]
    exact hh
  exact Module.Finite.equiv (f.domRestrict V).quotKerEquivRange

theorem image_kernel (V W : Submodule k M) [Module.Finite k V] :
    finrank k (V.map W.mkQ)+finrank k (V ⊓ W : Submodule k M)=finrank k V := by
  have hg := (W.mkQ.domRestrict V).finrank_range_add_finrank_ker
  rw [LinearMap.range_domRestrict,LinearMap.ker_domRestrict,Submodule.ker_mkQ,
    ←Submodule.finrank_map_subtype_eq,Submodule.map_comap_eq,Submodule.range_subtype] at hg
  exact hg

theorem inj_map_dim (V : Submodule k M) {f : M →ₗ[k] N} (hf : Function.Injective f) :
    finrank k (V.map f) = finrank k V := by
  rw [←LinearMap.range_domRestrict,LinearMap.finrank_range_of_inj]
  exact fun _ _ he => Subtype.ext (hf he)

theorem add_dim (V W : Submodule k M) [Module.Finite k V] [Module.Finite k W]
    (h : Disjoint V W) :
    finrank k (V ⊔ W : Submodule k M)=finrank k V+finrank k W := by
  have he := Submodule.finrank_sup_add_finrank_inf_eq V W
  rw [disjoint_iff.mp h,finrank_bot,add_zero] at he
  exact he

end Pine71.Banner
end
end

/- AsterBannerImage71 -/
section
/-! Direct sum of the leading residue image and the image of all later layers. -/
set_option maxHeartbeats 1000000
set_option maxRecDepth 16000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Pine71.Banner
open Finset Module
open scoped Classical
variable {k : Type} [Field k] {a b c d e f g h i j l m n p q r s t u v w : ℕ}
open Contact Biv
local notation "Coord" => Fin 4
variable {F G H R : Form k} {P Q S : Labels k} {D : Polynomial k}
local notation "cc" => MvPolynomial.C (σ:=Coord) (R:=Polynomial k)
local notation "xx" => MvPolynomial.X (R:=Polynomial k) (σ:=Coord)
local notation "LC" => Polynomial.C (R:=Form k)
local notation "LV" => (Polynomial.X : Labels k)

def testPole (D : Polynomial k) (b : ℕ) :=
  Submodule.mkQ (R:=k) (M:=Labels k) (atPole D b)

def poleImage (D : Polynomial k) (l a w b : ℕ) :=
  (rack k l a w).map (testPole D b)

def poleHead (D : Polynomial k) (l a w b : ℕ) :=
  (slab k l a w D.natDegree).map (testPole D b)

def liftPole (D : Polynomial k) (b : ℕ) :=
  (testPole D b).comp (LinearMap.mulLeft k (LC (cc D)))

def poleTail (D : Polynomial k) (l a w b : ℕ) :=
  (rack k l a w).map (liftPole D b)

theorem pole_eq_zero : (testPole D b) P=0 ↔ P ∈ atPole D b := by
  unfold testPole
  rw [←LinearMap.mem_ker,Submodule.ker_mkQ (R:=k) (M:=Labels k) (atPole D b)]

theorem lift_apply (D : Polynomial k) (b : ℕ) (P : Labels k) :
    liftPole D b P=(testPole D b) (LC (cc D)*P) := rfl

theorem lift_zero (hD : D≠0) (b : ℕ) (P : Labels k) :
    liftPole D (b+1) P=0 ↔ (testPole D b) P=0 := by
  rw [lift_apply,pole_eq_zero,pole_eq_zero,pole_shift hD]

theorem pole_sum (hD : 0 < D.natDegree) (l a w b : ℕ) :
    poleImage D l a w b=poleHead D l a w b ⊔ poleTail D l a w b := by
  apply le_antisymm
  · rintro _ ⟨P,hP,rfl⟩
    obtain ⟨Q,hQ,S,hS,rfl⟩ := divide_labels hD hP
    rw [map_add]
    exact Submodule.add_mem_sup ⟨Q,hQ,rfl⟩ ⟨S,hS,rfl⟩
  refine sup_le (Submodule.map_mono slab_le) ?_
  rintro _ ⟨P,hP,rfl⟩
  exact ⟨_,rack_const D hP,rfl⟩

theorem pole_split (hD : 0 < D.natDegree) (l a w b : ℕ) :
    Disjoint (poleHead D l a w b) (poleTail D l a w b) := by
  rw [Submodule.disjoint_def]
  rintro _ ⟨P,hP,rfl⟩ ⟨Q,_,he⟩
  rw [lift_apply] at he
  rw [pole_eq_zero]
  apply pole_separate (Q:=Q) hD hP
  rw [←pole_eq_zero,map_sub,he,sub_self]

instance head_finite : Module.Finite k (poleHead D l a w b) := by
  unfold poleHead
  infer_instance

end Pine71.Banner
end
end

/- AsterBannerShift71 -/
section
/-! Transfer a finite rank to another kernel presentation before specializing the polynomial module. -/
set_option maxHeartbeats 1000000
set_option maxRecDepth 16000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Pine71.Banner
open Finset Module
open scoped Classical
variable {k : Type} [Field k] {a b c d e f g h i j l m n p q r s t u v w : ℕ}

variable {M : Type} [AddCommGroup M] [Module k M]

theorem shift_finite (V U W : Submodule k M) (f : M →ₗ[k] M)
    (h : ∀ x,f x ∈ U ↔ x ∈ W) (hg : Module.Finite k (V.map W.mkQ)) :
    Module.Finite k (V.map (U.mkQ.comp f)) := by
  refine same_finite V _ W.mkQ fun x => ?_
  rw [LinearMap.comp_apply,←LinearMap.mem_ker,←LinearMap.mem_ker,
    Submodule.ker_mkQ,Submodule.ker_mkQ]
  exact h x

theorem shift_rank (V U W : Submodule k M) (f : M →ₗ[k] M)
    (h : ∀ x,f x ∈ U ↔ x ∈ W) :
    finrank k (V.map (U.mkQ.comp f))=finrank k (V.map W.mkQ) := by
  apply Contact.same_rank
  intro x
  rw [LinearMap.comp_apply,←LinearMap.mem_ker,←LinearMap.mem_ker,
    Submodule.ker_mkQ,Submodule.ker_mkQ]
  exact h x

theorem finite_sup (V W : Submodule k M) (hV : Module.Finite k V) (hW : Module.Finite k W) :
    Module.Finite k (V ⊔ W : Submodule k M) := by infer_instance

end Pine71.Banner
end
end

/- AsterBannerContract71 -/
section
/-! Pull a quotient constraint back through a linear substitution with a fixed subspace of multiples. -/
set_option maxHeartbeats 1000000
set_option maxRecDepth 16000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Pine71.Banner
open Finset Module
open scoped Classical
variable {k : Type} [Field k] {a b c d e f g h i j l m n p q r s t u v w : ℕ}

variable {M : Type} [AddCommGroup M] [Module k M]

def contraction (U W : Submodule k M) (g : M →ₗ[k] M) := (U ⊔ W.map g).mkQ

theorem contract_zero (U W : Submodule k M) (g : M →ₗ[k] M) (x : M) :
    contraction U W g x=0 ↔ ∃ y ∈ W,x-g y ∈ U := by
  rw [contraction,←LinearMap.mem_ker,Submodule.ker_mkQ,Submodule.mem_sup]
  constructor
  · rintro ⟨u,hu,_,⟨y,hy,rfl⟩,rfl⟩
    exact ⟨y,hy,by rw [add_sub_cancel_right];exact hu⟩
  rintro ⟨y,hy,h⟩
  exact ⟨_,h,_,⟨y,hy,rfl⟩,sub_add_cancel _ _⟩

theorem contract_rank (V U W S : Submodule k M) (g f : M →ₗ[k] M)
    (hv : Module.Finite k (V.map U.mkQ))
    (hS : ∀ x ∈ S,f x ∈ V) (hw : ∀ x ∈ W,g x ∈ V) (hg : ∀ x,g x ∈ U ↔ x ∈ U) :
    finrank k (S.map ((contraction U W g).comp f))+finrank k (W.map U.mkQ)
      ≤ finrank k (V.map U.mkQ) := by
  let T := W.map (U.mkQ.comp g)
  let z := T.mkQ.comp U.mkQ
  have ht : T ≤ V.map U.mkQ := by
    rintro _ ⟨x,hx,rfl⟩
    exact ⟨_,hw x hx,rfl⟩
  have he : ∀ x,contraction U W g x=0 ↔ z x=0 := by
    intro x
    change _ ↔ T.mkQ (U.mkQ x)=0
    rw [contract_zero,←LinearMap.mem_ker,Submodule.ker_mkQ]
    constructor
    · rintro ⟨y,hy,hh⟩
      rw [←Submodule.ker_mkQ U,LinearMap.mem_ker,map_sub,sub_eq_zero] at hh
      exact ⟨y,hy,hh.symm⟩
    rintro ⟨y,hy,hh⟩
    refine ⟨y,hy,?_⟩
    rw [←Submodule.ker_mkQ U,LinearMap.mem_ker,map_sub,sub_eq_zero]
    exact hh.symm
  have hf : Module.Finite k (V.map z) := by
    unfold z
    rw [Submodule.map_comp]
    infer_instance
  have hs : S.map f ≤ V := by
    rintro _ ⟨x,hx,rfl⟩
    exact hS x hx
  rw [Contact.same_rank _ _ (z.comp f) (fun x => he (f x)),Submodule.map_comp,
    ←shift_rank W U U g hg]
  exact (Nat.add_le_add_right (Submodule.finrank_mono (Submodule.map_mono hs)) _).trans
    (Contact.cut_domain V _ T ht).le

end Pine71.Banner
end
end

/- AsterBannerCancel71 -/
section
/-! Removing a primitive jet equation does not change translated contact. -/
set_option maxHeartbeats 1000000
set_option maxRecDepth 16000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Pine71.Banner
open Finset Module
open scoped Classical
variable {k : Type} [Field k] {a b c d e f g h i j l m n p q r s t u v w : ℕ}
open Contact Biv
local notation "Coord" => Fin 4
variable {F G H R : Form k} {P Q S : Labels k} {D : Polynomial k}
local notation "cc" => MvPolynomial.C (σ:=Coord) (R:=Polynomial k)
local notation "xx" => MvPolynomial.X (R:=Polynomial k) (σ:=Coord)
local notation "LC" => Polynomial.C (R:=Form k)
local notation "LV" => (Polynomial.X : Labels k)

theorem pole_factor (hH : Raw.Atom R H) (hD : D≠0) (n : ℕ) :
    ¬ H ∣ cc D ^ n := by
  intro hd
  have hg := Raw.degree_factor (pow_ne_zero n (MvPolynomial.C_ne_zero.mpr hD)) hd
  rw [←map_pow,MvPolynomial.totalDegree_C] at hg
  exact hH.degree_pos.not_ge hg

theorem pole_cancel (hH : Raw.Atom R H) (hD : D≠0) :
    LC H*P ∈ atPole D b ↔ P ∈ atPole D b := by
  refine ⟨fun hh i hi => ?_,fun h => pole_mul h _⟩
  have h₁ := hh i hi
  rw [Polynomial.taylor_mul,Polynomial.taylor_C,Polynomial.coeff_C_mul] at h₁
  obtain ⟨F,hF⟩ := h₁
  have hg : H ∣ cc D ^ (b-i)*F := hF ▸ dvd_mul_right _ _
  obtain ⟨G,rfl⟩ := (hH.prime.dvd_or_dvd hg).resolve_left (pole_factor hH hD _)
  refine ⟨G,mul_left_cancel₀ hH.prime.ne_zero ?_⟩
  rw [hF,mul_left_comm]

theorem stretch (hh : H ∈ box k c u u) (hc : c≤a) (hu : u≤w)
    (hP : P ∈ rack k l (a-c) (w-u)) : LC H*P ∈ rack k l a w := by
  obtain ⟨hd,hp⟩ := in_rack.mp hP
  refine in_rack.mpr ⟨Polynomial.natDegree_C_mul_le _ _ |>.trans hd,fun i => ?_⟩
  rw [Polynomial.coeff_C_mul]
  have he := mul_box hh (hp i)
  rwa [Nat.add_sub_of_le hc,Nat.add_sub_of_le hu] at he

end Pine71.Banner
end
end

/- AsterBannerLoss71 -/
section
/-! A closed sum for the dimensions removed by the translated-label powers. -/
set_option maxHeartbeats 1000000
set_option maxRecDepth 16000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Pine71.Banner
open Finset Module
open scoped Classical
variable {k : Type} [Field k] {a b c d e f g h i j l m n p q r s t u v w : ℕ}

open Biv

def lost (l a w b : ℕ) :=
  if b≤a then (l-b+1)*sizeBox (a-b) w else 0

theorem lost_eq (hj : j < l) (a w : ℕ) :
    lost l a w (j+1) =
      ∑ x ∈ sheets w,(l-j)*(a-prefixDegree x-j) := by
  unfold lost
  split
  · rename_i ha
    rw [size_sheet,mul_sum]
    refine sum_congr rfl fun x _ => congrArg₂ Nat.mul (by omega) (by omega)
  symm
  refine sum_eq_zero fun x _ => ?_
  rw [show a-prefixDegree x-j=0 by omega,mul_zero]

theorem sum_choose2 (n : ℕ) : ∑ i ∈ range (n+1),i=(n+1).choose 2 := by
  induction n with
  | zero => decide
  | succ n ih =>
    rw [sum_range_succ,ih,Nat.choose_succ_succ' (n+1) 1,Nat.choose_one_right,add_comm]

theorem row_weight (hn : n≤l) (hb : n≤b) :
    (∑ j ∈ range b,(l-j)*(n-j))+(n+2).choose 3 =
      (l+1)*∑ i ∈ range (n+1),i := by
  induction n generalizing b l with
  | zero => simp
  | succ n ih =>
    cases b with
    | zero => omega
    | succ b =>
      cases l with
      | zero => omega
      | succ l =>
        have hh := ih (l:=l) (b:=b) (by omega) (by omega)
        rw [sum_range_succ',Nat.sub_zero,Nat.sub_zero]
        simp only [Nat.succ_sub_succ_eq_sub]
        rw [show n+1+2=n+2+1 by omega,Nat.choose_succ_succ',
          show (n+2).choose 2 = ∑ i ∈ range (n+2),i from (sum_choose2 _).symm,
          sum_range_succ (n:=n+1)]
        calc
          _ = ((∑ j ∈ range b,(l-j)*(n-j))+(n+2).choose 3)+
            ((l+1)*(n+1)+(∑ i ∈ range (n+1),i)+(n+1)) := by ring
          _ = _ := by rw [hh];ring

end Pine71.Banner
end
end

/- AsterBannerTail71 -/
section
/-! The full pole map is finite rank, with an exact recurrence over the contact depth. -/
set_option maxHeartbeats 250000
set_option synthInstance.maxHeartbeats 1190
set_option maxRecDepth 16000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Pine71.Banner
open Finset Module
open scoped Classical
variable {k : Type} [Field k] {a b c d e f g h i j l m n p q r s t u v w : ℕ}
open Contact Biv
local notation "Coord" => Fin 4
variable {F G H R : Form k} {P Q S : Labels k} {D : Polynomial k}
local notation "cc" => MvPolynomial.C (σ:=Coord) (R:=Polynomial k)
local notation "xx" => MvPolynomial.X (R:=Polynomial k) (σ:=Coord)
local notation "LC" => Polynomial.C (R:=Form k)
local notation "LV" => (Polynomial.X : Labels k)

theorem tail_finite (hn : D≠0) (ih : Module.Finite k (poleImage D l a w b)) :
    Module.Finite k (poleTail D l a w (b+1)) := by
  have hs := @shift_finite k _ (Labels k) _ _ (rack k l a w) (atPole D (b+1)) (atPole D b)
  have hh := hs (LinearMap.mulLeft k (LC (cc D)))
  have hp := hh (fun x => pole_shift (b:=b) (P:=x) hn)
  have ht := hp ih
  exact ht

theorem tail_rank (hn : D≠0) (l a w b : ℕ) :
    finrank k (poleTail D l a w (b+1))=finrank k (poleImage D l a w b) := by
  have hs := @shift_rank k _ (Labels k) _ _ (rack k l a w) (atPole D (b+1)) (atPole D b)
  have hh := hs (LinearMap.mulLeft k (LC (cc D)))
  have hp := hh (fun x => pole_shift (b:=b) (P:=x) hn)
  exact hp

end Pine71.Banner
end
end

/- AsterBannerRank71 -/
section
/-! The full pole map is finite rank, with an exact recurrence over the contact depth. -/
set_option maxHeartbeats 120000
set_option synthInstance.maxHeartbeats 1190
set_option maxRecDepth 16000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Pine71.Banner
open Finset Module
open scoped Classical
variable {k : Type} [Field k] {a b c d e f g h i j l m n p q r s t u v w : ℕ}
open Contact Biv
local notation "Coord" => Fin 4
variable {F G H R : Form k} {P Q S : Labels k} {D : Polynomial k}
local notation "cc" => MvPolynomial.C (σ:=Coord) (R:=Polynomial k)
local notation "xx" => MvPolynomial.X (R:=Polynomial k) (σ:=Coord)
local notation "LC" => Polynomial.C (R:=Form k)
local notation "LV" => (Polynomial.X : Labels k)

theorem pole_initial (D : Polynomial k) (l a w : ℕ) : poleImage D l a w 0=⊥ := by
  apply eq_bot_iff.mpr
  rintro _ ⟨P,hP,rfl⟩
  rw [Submodule.mem_bot,pole_eq_zero,pole_zero]
  exact Submodule.mem_top

theorem pole_finite (hD : 0<D.natDegree) (l a w b : ℕ) :
    Module.Finite k (poleImage D l a w b) := by
  induction b with
  | zero => rw [pole_initial];infer_instance
  | succ b ih =>
    have hn : D≠0 := Polynomial.ne_zero_of_natDegree_gt hD
    have ht : Module.Finite k (poleTail D l a w (b+1)) :=
      tail_finite hn ih
    rw [pole_sum hD]
    exact finite_sup (poleHead D l a w (b+1)) (poleTail D l a w (b+1)) head_finite ht

theorem step_rank (hD : 0<D.natDegree) (l a w b : ℕ) :
    finrank k (poleImage D l a w (b+1))=
      finrank k (poleHead D l a w (b+1))+finrank k (poleImage D l a w b) := by
  have hn := Polynomial.ne_zero_of_natDegree_gt hD
  have hi := pole_finite hD l a w b
  have ht : Module.Finite k (poleTail D l a w (b+1)) :=
    tail_finite hn hi
  rw [pole_sum hD]
  have he := @add_dim k _ _ _ _ (poleHead D l a w (b+1)) (poleTail D l a w (b+1))
    head_finite ht (pole_split hD l a w (b+1))
  rw [he]
  exact congrArg (finrank k (poleHead D l a w (b+1)) + ·) (tail_rank hn l a w b)

theorem head_rank (hD : 0<D.natDegree) (hl : b≤l) (a w : ℕ) :
    finrank k (poleHead D l a w b)+D.natDegree*lost l a w b =
      D.natDegree*((l+1)*sizeBox a w) := by
  have hr := image_kernel (M:=Labels k) (slab k l a w D.natDegree) (atPole D b)
  have hh : Function.Injective (LinearMap.mulLeft k (tangent k ^ b)) :=
    fun _ _ h => mul_left_cancel₀ (pow_ne_zero _ (tangent_ne k)) h
  rw [residue_kernel hD hl,inj_map_dim (k:=k) (M:=Labels k) (N:=Labels k) (remainderBox k l a w D.natDegree b) (f:=LinearMap.mulLeft k (tangent k^b)) hh,slab_dim] at hr
  change finrank k (poleHead D l a w b)+finrank k (remainderBox k l a w D.natDegree b)=_ at hr
  rw [mul_left_comm D.natDegree,←hr]
  apply congrArg (Nat.add _)
  rw [lost,remainderBox]
  by_cases hh : b≤a
  · rw [ite_eq_left hh,ite_eq_left hh,slab_dim];ring
  rw [ite_eq_right hh,ite_eq_right hh,mul_zero,finrank_bot]

end Pine71.Banner
end
end

/- AsterBannerSeries71 -/
section
/-! The local deficit sums to a linear term in the two jet weights and a fixed correction. -/
set_option maxHeartbeats 1000000
set_option maxRecDepth 16000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Pine71.Banner
open Finset Module
open scoped Classical
variable {k : Type} [Field k] {a b c d e f g h i j l m n p q r s t u v w : ℕ}

open Biv

theorem loss_total (hw : w≤a) (ha : a≤b) (hb : b≤l) :
    (∑ j ∈ range b,lost l a w (j+1))+poleBox a w+(l+1)*derBox a w =
      (l+1)*degBox a w := by
  have hq : ∑ j ∈ range b,lost l a w (j+1) =
      ∑ x ∈ sheets w,∑ j ∈ range b,(l-j)*(a-prefixDegree x-j) := by
    rw [sum_comm (s:=sheets w)]
    exact sum_congr rfl fun j hj => lost_eq ((mem_range.mp hj).trans_le hb) a w
  rw [hq,poleBox,der_sheet,deg_sheet,mul_sum,mul_sum,←sum_add_distrib,←sum_add_distrib]
  refine sum_congr rfl fun x hx => ?_
  have hp := (prefix_le hx).trans hw
  have hn : a-prefixDegree x≤b := by omega
  rw [row_weight (hn.trans hb) hn,show a+1-prefixDegree x=a-prefixDegree x+1 by omega,
    sum_add_distrib,sum_const,card_range,smul_eq_mul,mul_add]

end Pine71.Banner
end
end

/- AsterBannerTally71 -/
section
/-! Exact pole rank with the cubic deficit separated. -/
set_option maxHeartbeats 1000000
set_option maxRecDepth 16000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Pine71.Banner
open Finset Module
open scoped Classical
variable {k : Type} [Field k] {a b c d e f g h i j l m n p q r s t u v w : ℕ}
open Contact Biv
local notation "Coord" => Fin 4
variable {F G H R : Form k} {P Q S : Labels k} {D : Polynomial k}
local notation "cc" => MvPolynomial.C (σ:=Coord) (R:=Polynomial k)
local notation "xx" => MvPolynomial.X (R:=Polynomial k) (σ:=Coord)
local notation "LC" => Polynomial.C (R:=Form k)
local notation "LV" => (Polynomial.X : Labels k)

theorem depth_rank (hD : 0<D.natDegree) (hb : b≤l) (a w : ℕ) :
    finrank k (poleImage D l a w b)+D.natDegree*(∑ j ∈ range b,lost l a w (j+1))=
      D.natDegree*(b*((l+1)*sizeBox a w)) := by
  induction b with
  | zero => rw [pole_initial,finrank_bot,sum_range_zero,zero_mul,mul_zero,zero_add]
  | succ b ih =>
    rw [step_rank hD,sum_range_succ,mul_add,add_comm (D.natDegree * _),add_add_add_comm,
      head_rank hD hb,ih (by omega)]
    ring

theorem full_rank (hD : 0<D.natDegree) (hw : w≤a) (ha : a≤b) (hb : b≤l) :
    finrank k (poleImage D l a w b)+D.natDegree*((l+1)*degBox a w)=
      D.natDegree*((l+1)*(b*sizeBox a w+derBox a w)+poleBox a w) := by
  rw [←loss_total hw ha hb,mul_add,mul_add,←add_assoc,←add_assoc,depth_rank hD hb]
  ring

end Pine71.Banner
end
end

/- AsterContactDerivative71 -/
section
/-! Contact loss under differentiation in the top jet is at most one, even at singular points. -/
set_option maxHeartbeats 1000000
set_option maxRecDepth 16000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Pine71.Contact
open MvPolynomial Finset Module Koala73.Geometry Koala73.Loom Koala73.PinePivot16
open Layers Raw Census
open scoped Classical Pointwise
local notation "Coord" => Fin 4

variable {k : Type} [Field k] {a b c d e f h i j l m n p q r s t u v w : ℕ}
  {F G H Q R : Form k} {x y : Shape} {α β : k}
local notation "cc" => MvPolynomial.C (σ:=Coord) (R:=Polynomial k)
local notation "xx" => MvPolynomial.X (R:=Polynomial k) (σ:=Coord)

theorem partial_tube_var (α β : k) (i : Coord) :
    6*lineX α*tube α β (pderiv 3 (xx i)) =
      lineX α*pderiv 2 (tube α β (xx i)) - pderiv 3 (tube α β (xx i)) := by
  have h₂ (j : Coord) : pderiv j (2:Form k)=0 := by rw [←map_ofNat cc,pderiv_C]
  have h₆ (j : Coord) : pderiv j (6:Form k)=0 := by rw [←map_ofNat cc,pderiv_C]
  fin_cases i <;> simp [tube_X,lead,lineX,pderiv_X,h₂,h₆] <;> ring

theorem partial_tube (α β : k) (F : Form k) :
    6*lineX α*tube α β (pderiv 3 F) =
      lineX α*pderiv 2 (tube α β F) - pderiv 3 (tube α β F) := by
  induction F using MvPolynomial.induction_on with
  | C c => simp
  | add F G hf hg =>
    simp only [map_add]
    linear_combination hf + hg
  | mul_X F i hf =>
    simp only [map_mul,pderiv_mul,map_add]
    linear_combination tube α β (xx i)*hf + tube α β F*partial_tube_var α β i

theorem partial_local (i : Coord) (hh : lineX α^m ∣ F) :
    lineX α^m ∣ pderiv i F := by
  obtain ⟨G,rfl⟩ := hh
  rw [lineX,←map_pow,pderiv_C_mul]
  exact dvd_mul_right ..

theorem partial_drop [CharP k 2130706433] (hh : lineX α^m ∣ tube α β F) :
    lineX α^(m-1) ∣ tube α β (pderiv 3 F) := by
  have h : lineX α^m ∣ 6*lineX α*tube α β (pderiv 3 F) := by
    rw [partial_tube]
    exact dvd_sub (dvd_mul_of_dvd_right (partial_local 2 hh) _) (partial_local 3 hh)
  have h₆ := six_unit (cc)
  rw [mul_assoc] at h
  apply cancel_line
  rw [pow_one]
  obtain ⟨q,hq⟩ := h₆.exists_left_inv
  have ht := dvd_mul_of_dvd_right h q
  rwa [←mul_assoc,hq,one_mul] at ht

end Pine71.Contact
end
end

/- AsterOrbitLine71 -/
section
/-! A four-parameter perturbation using the chosen hit locator and its first three derivatives. -/
set_option maxHeartbeats 1000000
set_option maxRecDepth 16000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Pine71.Contact
open MvPolynomial Finset Module Koala73.Geometry Koala73.Loom Koala73.PinePivot16
open Layers Raw Census
open scoped Classical Pointwise
local notation "Coord" => Fin 4

variable {k : Type} [Field k] {a b c d e f h i j l m n p q r s t u v w : ℕ}
  {F G H Q R : Form k} {x y : Shape} {α β : k}
local notation "cc" => MvPolynomial.C (σ:=Coord) (R:=Polynomial k)
local notation "xx" => MvPolynomial.X (R:=Polynomial k) (σ:=Coord)

variable {M : Type} [CommRing M] {T : M} {v₁ : Coord → M}

def arc (v₁ x : Coord → M) : Coord → M :=
  (fun i => x 0*v₁ i)+(fun i => x 1*tick v₁ i)+
    (fun i => x 2*tick (tick v₁) i)+(fun i => x 3*tick (tick (tick v₁)) i)

theorem moves.arc (h : moves T 0 v₁) (x : Coord → M) : moves T 0 (arc v₁ x) := by
  simpa only [mul_zero,zero_add,Contact.arc] using (((h.scale (x 0)).add (h.shift.scale (x 1))).add
    (h.shift.shift.scale (x 2))).add (h.shift.shift.shift.scale (x 3))

theorem arc_eq (v₁ x : Coord → M) : arc v₁ x =
    ![x 0*v₁ 0,x 0*v₁ 1+x 1*v₁ 0,x 0*v₁ 2+2*x 1*v₁ 1+2*x 2*v₁ 0,
      x 0*v₁ 3+3*x 1*v₁ 2+6*x 2*v₁ 1+6*x 3*v₁ 0] := by
  ext i : 1
  fin_cases i <;> simp [arc,tick] <;> ring

def perturb (P Z₀ : Polynomial k) : Coord → Form k :=
  (fun i => cc (state P i)) + arc (fun i => cc (state Z₀ i)) xx

theorem perturb_moves {P Z₀ : Polynomial k} (hp : P.eval α = β) (hz : Z₀.eval α = 0) :
    moves (lineX α) (cc (Polynomial.C β)) (perturb P Z₀) := by
  have hh := (state_moves α P).map cc
  have he := (state_moves α Z₀).map cc
  rw [hp] at hh
  rw [hz,map_zero,map_zero] at he
  simpa only [add_zero,lineX,perturb] using hh.add (he.arc xx)

theorem perturb_pass [CharP k 2130706433] {P Z₀ : Polynomial k}
    (hp : P.eval α = β) (hz : Z₀.eval α = 0)
    (he : lineX α^m ∣ tube α β F) :
    lineX α^m ∣ aeval (perturb P Z₀) F :=
  (perturb_moves hp hz).passes cc he

end Pine71.Contact
end
end

/- AsterUndoArc71 -/
section
/-! The triangular parametrization covers every tuple in an ideal once the zeroth locator component is a unit. -/
set_option maxHeartbeats 1000000
set_option maxRecDepth 16000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Pine71.Contact
open MvPolynomial Finset Module Koala73.Geometry Koala73.Loom Koala73.PinePivot16
open Layers Raw Census
open scoped Classical Pointwise
local notation "Coord" => Fin 4

variable {k : Type} [Field k] {a b c d e f h i j l m n p q r s t u v w : ℕ}
  {F G H Q R : Form k} {x y : Shape} {α β : k}
local notation "cc" => MvPolynomial.C (σ:=Coord) (R:=Polynomial k)
local notation "xx" => MvPolynomial.X (R:=Polynomial k) (σ:=Coord)

variable {M : Type} [CommRing M] {v₀ v₁ : Coord → M} {J : Ideal M}

theorem solve_step {u b r : M} (hu : IsUnit u) (hb : b ∈ J) (hr : r ∈ J) :
    ∃ x ∈ J,b+u*x=r := by
  obtain ⟨t,he⟩ := hu.exists_right_inv
  refine ⟨t*(r-b),Ideal.mul_mem_left _ _ (Ideal.sub_mem J hr hb),?_⟩
  rw [←mul_assoc,he,one_mul]
  ring

theorem undo_arc (h₀ : IsUnit (v₀ 0)) (h₂ : IsUnit (2:M)) (h₆ : IsUnit (6:M))
    (hv : ∀ i,v₁ i ∈ J) : ∃ x : Coord → M,(∀ i,x i ∈ J) ∧ arc v₀ x = v₁ := by
  obtain ⟨x,hx,ex⟩ := solve_step h₀ (J.zero_mem) (hv 0)
  have hxi (i) := Ideal.mul_mem_right (v₀ i) J hx
  obtain ⟨y,hy,ey⟩ := solve_step h₀ (hxi 1) (hv 1)
  have hyi (n : M) (i) := Ideal.mul_mem_right (v₀ i) J (Ideal.mul_mem_left J n hy)
  obtain ⟨z,hz,ez⟩ := solve_step (h₂.mul h₀) (J.add_mem (hxi 2) (hyi 2 1)) (hv 2)
  have hzi := Ideal.mul_mem_right (v₀ 1) J (Ideal.mul_mem_left J 6 hz)
  obtain ⟨w,hw,ew⟩ := solve_step (h₆.mul h₀)
    (J.add_mem (J.add_mem (hxi 3) (hyi 3 2)) hzi) (hv 3)
  refine ⟨![x,y,z,w],?_,?_⟩
  · intro i
    fin_cases i
    · exact hx
    · exact hy
    · exact hz
    exact hw
  rw [arc_eq]
  ext i : 1
  fin_cases i <;> simp
  · linear_combination ex
  · linear_combination ey
  · linear_combination ez
  linear_combination ew

end Pine71.Contact
end
end

/- AsterAroundArc71 -/
section
/-! Recover ordinary Taylor coefficients over the rational function field by a linear reparametrization. -/
set_option maxHeartbeats 1000000
set_option maxRecDepth 16000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Pine71.Contact
open MvPolynomial Finset Module Koala73.Geometry Koala73.Loom Koala73.PinePivot16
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

def point (E : Type) [Field E] [Algebra (Polynomial k) E] (P : Polynomial k) : Coord → E :=
  fun i => algebraMap (Polynomial k) E (state P i)

theorem arc_map {U V : Type} [CommRing U] [CommRing V]
    (φ : U →+* V) (f g : Coord → U) (i : Coord) :
    φ (arc f g i) = arc (φ ∘ f) (φ ∘ g) i := by
  rw [arc_eq,arc_eq]
  fin_cases i <;> simp [map_ofNat]

theorem arrange {P Z₀ : Polynomial k} (y : Coord → MvPolynomial Coord E)
    (hy : arc (fun i => CE (point E Z₀ i)) y = XE) (F : Form k) :
    aeval y (toE (aeval (perturb P Z₀) F)) = around (point E P) (toE F) := by
  induction F using MvPolynomial.induction_on with
  | C p => simp [around]
  | add P Q hp hq => simp only [map_add,hp,hq]
  | mul_X Q i hq =>
    simp only [map_mul,hq,map_X,aeval_X]
    congr 1
    rw [perturb,Pi.add_apply,map_add,map_add,map_C,aeval_C,algebraMap_eq,
      arc_map,←AlgHom.coe_toRingHom,arc_map]
    have hC : ((aeval y : MvPolynomial Coord E →ₐ[E] MvPolynomial Coord E) : MvPolynomial Coord E →+* MvPolynomial Coord E) ∘ (toE ∘ fun i => cc (state Z₀ i)) =
        (fun i => CE (point E Z₀ i)) := by
      ext i : 1
      simp [point]
    have hX : ((aeval y : MvPolynomial Coord E →ₐ[E] MvPolynomial Coord E) : MvPolynomial Coord E →+* MvPolynomial Coord E) ∘ (toE ∘ xx) = y := by
      ext i : 1
      simp
    rw [hC,hX,hy,around,aeval_X]
    rfl

theorem inverse [CharP k 2130706433] {Z₀ : Polynomial k} (hz : Z₀ ≠ 0) :
    ∃ y : Coord → MvPolynomial Coord E, (∀ i,y i ∈ idealOfVars Coord E) ∧
      arc (fun i => CE (point E Z₀ i)) y = XE := by
  refine undo_arc ?_ ?_ (six_unit ((CE).comp ν)) ?_
  · exact (isUnit_iff_ne_zero.mpr ((map_ne_zero_iff ν (IsFractionRing.injective ..)).mpr hz)).map CE
  · have hh : (2:k) ≠ 0 := by
      simpa using (CharP.cast_eq_zero_iff k 2130706433 2).not.mpr (by decide)
    simpa only [map_ofNat] using (isUnit_iff_ne_zero.mpr hh).map (((CE).comp ν).comp Polynomial.C)
  exact fun i => Ideal.subset_span ⟨i,rfl⟩

end Pine71.Contact
end
end

/- AsterTiltBound71 -/
section
/-! Signed coefficient heights after introducing the four locator parameters. -/
set_option maxHeartbeats 1000000
set_option maxRecDepth 16000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Pine71.Contact
open MvPolynomial Finset Module Koala73.Geometry Koala73.Loom Koala73.PinePivot16
open Layers Raw Census
open scoped Classical Pointwise
local notation "Coord" => Fin 4

variable {k : Type} [Field k] {a b c d e f h i j l m n p q r s t u v w : ℕ}
  {F G H Q R : Form k} {x y : Shape} {α β : k}
local notation "cc" => MvPolynomial.C (σ:=Coord) (R:=Polynomial k)
local notation "xx" => MvPolynomial.X (R:=Polynomial k) (σ:=Coord)

def TiltBound (g h : ℕ) (F : Form k) :=
  ∀ x : Shape, (F.coeff x).natDegree ≤ h + g*x.degree

variable {g : ℕ}

theorem TiltBound.mono (hf : TiltBound g h F) (hh : h ≤ m) :
    TiltBound g m F := fun x => (hf x).trans (Nat.add_le_add_right hh _)

theorem TiltBound.add (hf : TiltBound g h F) (ht : TiltBound g h G) :
    TiltBound g h (F+G) := by
  intro x
  rw [AddMonoidAlgebra.coeff_add,Finsupp.add_apply]
  exact Polynomial.natDegree_add_le_of_degree_le (hf x) (ht x)

theorem TiltBound.mul (hf : TiltBound g h F) (ht : TiltBound g m G) :
    TiltBound g (h+m) (F*G) := by
  intro x
  rw [MvPolynomial.coeff_mul]
  apply Polynomial.natDegree_sum_le_of_forall_le
  rintro ⟨i,j⟩ hij
  have he : i+j=x := mem_antidiagonal.mp hij
  subst x
  rw [map_add,mul_add]
  exact Polynomial.natDegree_mul_le.trans ((Nat.add_le_add (hf i) (ht j)).trans (by omega))

theorem TiltBound.const {P : Polynomial k} (hp : P.natDegree ≤ h) (g : ℕ) :
    TiltBound g h (cc P) := by
  intro x
  rw [MvPolynomial.coeff_C]
  split
  · exact hp.trans (Nat.le_add_right ..)
  simp

theorem TiltBound.num (g r : ℕ) : TiltBound g 0 (r : Form k) := by
  simpa only [map_natCast] using TiltBound.const
    (P:=Polynomial.C (r:k)) (show (Polynomial.C (r:k)).natDegree ≤ 0 by simp) g

theorem TiltBound.pow (hf : TiltBound g h F) (n : ℕ) :
    TiltBound g (h*n) (F^n) := by
  induction n with
  | zero => simpa only [pow_zero,mul_zero,Nat.cast_one] using TiltBound.num (k:=k) g 1
  | succ n ih =>
    rw [pow_succ,mul_add,mul_one]
    exact ih.mul hf

theorem TiltBound.sum {ι : Type} {s : Finset ι} {f : ι → Form k}
    (hf : ∀ i ∈ s, TiltBound g h (f i)) :
    TiltBound g h (∑ i ∈ s,f i) := by
  intro x
  rw [MvPolynomial.coeff_sum]
  apply Polynomial.natDegree_sum_le_of_forall_le
  exact fun i hi => hf i hi x

theorem TiltBound.coord {P : Polynomial k} (hp : P.natDegree ≤ h+g) (i : Coord) :
    TiltBound g h (xx i*cc P) := by
  intro x
  rw [mul_comm,MvPolynomial.coeff_C_mul,MvPolynomial.coeff_X]
  split
  · rename_i he
    rw [←he,mul_one,Finsupp.degree_single,mul_one]
    exact hp
  simp

end Pine71.Contact
end
end

/- AsterArcHeight71 -/
section
/-! Control the extra height from the locator independently on each homogeneous part. -/
set_option maxHeartbeats 1000000
set_option maxRecDepth 16000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Pine71.Contact
open MvPolynomial Finset Module Koala73.Geometry Koala73.Loom Koala73.PinePivot16
open Layers Raw Census
open scoped Classical Pointwise
local notation "Coord" => Fin 4

variable {k : Type} [Field k] {a b c d e f h i j l m n p q r s t u v w : ℕ}
  {F G H Q R : Form k} {x y : Shape} {α β : k}
local notation "cc" => MvPolynomial.C (σ:=Coord) (R:=Polynomial k)
local notation "xx" => MvPolynomial.X (R:=Polynomial k) (σ:=Coord)

variable {g : ℕ} {P Z₀ : Polynomial k}

theorem state_deg (hp : P.natDegree ≤ d) (i : Coord) : (state P i).natDegree ≤ d := by
  have ht {Q : Polynomial k} (hq : Q.natDegree ≤ d) :
      (Polynomial.derivative Q).natDegree ≤ d :=
    (Polynomial.natDegree_derivative_le _).trans ((Nat.sub_le ..).trans hq)
  fin_cases i
  · exact hp
  · exact ht hp
  · exact ht (ht hp)
  · exact ht (ht (ht hp))

theorem TiltBound.scale (hf : TiltBound g h F) (m : ℕ) :
    TiltBound g h ((m:Form k)*F) := by
  simpa only [zero_add] using (TiltBound.num g m).mul hf

theorem perturb_height (hp : P.natDegree ≤ d) (hz : Z₀.natDegree ≤ d+g) (i : Coord) :
    TiltBound g d (perturb P Z₀ i) := by
  have hl (i j : Coord) := TiltBound.coord (state_deg hz j) i
  rw [perturb,Pi.add_apply,arc_eq]
  apply (TiltBound.const (state_deg hp i) _).add
  fin_cases i
  · exact hl 0 0
  · exact (hl 0 1).add (hl 1 0)
  · simp only [mul_assoc]
    exact_mod_cast
      ((hl 0 2).add ((hl 1 1).scale 2)).add ((hl 2 0).scale 2)
  · simp only [mul_assoc]
    exact_mod_cast
      (((hl 0 3).add ((hl 1 2).scale 3)).add ((hl 2 1).scale 6)).add ((hl 3 0).scale 6)

theorem perturb_total (hp : P.natDegree ≤ d) (hz : Z₀.natDegree ≤ d+g)
    (hf : altitude d F ≤ h) : TiltBound g h (aeval (perturb P Z₀) F) := by
  have ht := perturb_height hp hz
  rw [F.as_sum,map_sum]
  refine TiltBound.sum fun x hx => ?_
  have he := altitude_iff.mp hf x hx
  rw [deg_eq,mul_add,mul_add,mul_add,←add_assoc,←add_assoc,←add_assoc] at he
  rw [mono_eq]
  simp only [map_mul,map_pow,aeval_C,aeval_X,algebraMap_eq]
  exact (((((TiltBound.const (P:=F.coeff x) le_rfl g).mul ((ht 0).pow _)).mul
    ((ht 1).pow _)).mul ((ht 2).pow _)).mul ((ht 3).pow _)).mono he

end Pine71.Contact
end
end

/- AsterArcZero71 -/
section
/-! Divisibility at distinct pins forces the low homogeneous coefficients to vanish. -/
set_option maxHeartbeats 1000000
set_option maxRecDepth 16000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Pine71.Contact
open MvPolynomial Finset Module Koala73.Geometry Koala73.Loom Koala73.PinePivot16
open Layers Raw Census
open scoped Classical Pointwise
local notation "Coord" => Fin 4

variable {k : Type} [Field k] {a b c d e f h i j l m n p q r s t u v w : ℕ}
  {F G H Q R : Form k} {x y : Shape} {α β : k}
local notation "cc" => MvPolynomial.C (σ:=Coord) (R:=Polynomial k)
local notation "xx" => MvPolynomial.X (R:=Polynomial k) (σ:=Coord)

variable {ι : Type} {pin msg : ι → k}

variable {g : ℕ} {P : Polynomial k} {J : Finset ι}

theorem packet_dvd (hi : Function.Injective pin)
    (hF : ∀ i ∈ J, lineX (pin i)^m ∣ F) (x : Shape) :
    (locator pin J)^m ∣ F.coeff x := by
  rw [locator,←Finset.prod_pow]
  apply Finset.prod_dvd_of_coprime
  · intro i _ j _ hij
    exact (Polynomial.pairwise_coprime_X_sub_C hi hij).pow_left.pow_right
  intro i hi
  have he := hF i hi
  rw [lineX,←map_pow,C_dvd_iff_dvd_coeff] at he
  exact he x

theorem packet_zero (hi : Function.Injective pin)
    (hF : ∀ i ∈ J, lineX (pin i)^m ∣ F) (ht : TiltBound g h F)
    (hx : h+g*x.degree < J.card*m) : F.coeff x = 0 := by
  by_contra he
  have hh := Polynomial.natDegree_le_of_dvd (packet_dvd hi hF x) he
  rw [Polynomial.natDegree_pow,locator_degree,mul_comm] at hh
  exact hx.not_ge (hh.trans (ht x))

theorem perturb_zero [CharP k 2130706433] (hi : Function.Injective pin)
    (hp : P.natDegree ≤ d) (hz : J.card = d+g) (hits : ∀ i ∈ J,P.eval (pin i) = msg i)
    (hf : altitude d F ≤ h) (ha : accepts pin msg m F)
    (hx : h+g*x.degree < J.card*m) :
    (aeval (perturb P (locator pin J)) F).coeff x = 0 := by
  refine packet_zero hi (fun i hj => perturb_pass (hits i hj)
    ((locator_eval pin J hi i).mpr hj) (ha i)) ?_ hx
  exact perturb_total hp (by rw [locator_degree,hz]) hf

end Pine71.Contact
end
end

/- AsterContactOrder71 -/
section
/-! A polynomial with sufficient physical contact vanishes to the required order at every designated state. -/
set_option maxHeartbeats 1000000
set_option maxRecDepth 16000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Pine71.Contact
open MvPolynomial Finset Module Koala73.Geometry Koala73.Loom Koala73.PinePivot16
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

variable {ι : Type} {pin msg : ι → k}

variable [CharP k 2130706433] {g : ℕ} {P Z₀ : Polynomial k} {J : Finset ι}

theorem order_of_perturb (hz : Z₀ ≠ 0)
    (hf : ∀ x : Shape,x.degree < n → (aeval (perturb P Z₀) F).coeff x = 0) :
    toE F ∈ thick (point E P) n := by
  obtain ⟨y,hy,he⟩ := inverse (E:=E) hz
  change around (point E P) (toE F) ∈ idealOfVars Coord E ^ n
  rw [←arrange y he]
  refine map_origin (F:=aeval y) (fun i => by rw [aeval_X];exact hy i) ?_
  rw [mem_pow_idealOfVars_iff']
  intro x hx
  rw [coeff_map,hf x hx,map_zero]

theorem order_at (hi : Function.Injective pin)
    (hp : P.natDegree ≤ d) (hz : J.card = d+g) (hits : ∀ i ∈ J,P.eval (pin i) = msg i)
    (hf : altitude d F + g*j < m*J.card) (ha : accepts pin msg m F) :
    toE F ∈ thick (point E P) (j+1) := by
  refine order_of_perturb (locator_ne pin J) fun x hx =>
    perturb_zero hi hp hz hits le_rfl ha ?_
  rw [mul_comm J.card]
  exact (Nat.add_le_add_left (Nat.mul_le_mul_left g (Nat.le_of_lt_succ hx)) _).trans_lt hf

end Pine71.Contact
end
end

end
end UnitArc023

section UnitCroppedRank
set_option autoImplicit false

section
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1200000
set_option maxRecDepth 16000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Pine71.Clipped
open Pine71.Contact MvPolynomial Finset Module Koala73.Geometry Koala73.Loom Koala73.PinePivot16
open Layers Raw Census
open scoped Classical Pointwise
local notation "Coord" => Fin 4

variable {k : Type} [Field k] {a b c d e f h i j l m n p q r s t u v w z : ℕ}
  {F G H Q R : Form k} {x y : Shape} {α β : k}
local notation "cc" => MvPolynomial.C (σ:=Coord) (R:=Polynomial k)
local notation "xx" => MvPolynomial.X (R:=Polynomial k) (σ:=Coord)


def tag (i : Coord) := if i = 3 then 1 else 0

theorem tag_eq (x : Shape) : Finsupp.weight tag x = x 3 := by
  rw [Finsupp.weight_eq_sum]
  simp [smul_eq_mul,tag]

theorem caps : F ∈ box k a w l ↔ F ∈ box k a w w ∧ WeightCap tag l F := by
  constructor
  · intro hF
    constructor
    · refine mem_box.mpr fun x hx => ?_
      obtain ⟨hd,hw,_⟩ := entry.mp (mem_box.mp hF x hx)
      exact entry.mpr ⟨hd,hw,by rw [ord_eq] at hw;omega⟩
    · intro x hx
      rw [tag_eq]
      exact (entry.mp (mem_box.mp hF x hx)).2.2
  · rintro ⟨hf,hg⟩
    refine mem_box.mpr fun x hx => ?_
    obtain ⟨hd,hw,_⟩ := entry.mp (mem_box.mp hf x hx)
    exact entry.mpr ⟨hd,hw,by rw [← tag_eq];exact hg x hx⟩

theorem stable_cap {g : Form k →ₐ[Polynomial k] Form k}
    (hg : Contact.Stable g) (hF : F ∈ box k a w l) : g F ∈ box k a w l := by
  rw [caps] at hF ⊢
  refine ⟨hg.in_box hF.1,hF.2.substitute g.toRingHom (fun c => ?_) (fun i => ?_)⟩
  · exact (show g (cc c) = cc c from algHom_C ..).symm ▸ WeightCap.const c
  · intro x hx
    obtain ⟨hd,hw,_⟩ := entry.mp (mem_box.mp (hg i) x hx)
    rw [tag_eq]
    rw [ord_eq] at hw
    rw [deg_eq] at hd
    by_cases hi : i = 3
    · rw [tag, if_pos hi]; omega
    have hi' : i.val ≤ 2 := (by decide : ∀ j : Fin 4, j ≠ 3 → j.val ≤ 2) i hi
    rw [tag, if_neg hi]
    omega

theorem product (hF : F ∈ box k a w l) (hG : G ∈ box k b u z) :
    F*G ∈ box k (a+b) (w+u) (l+z) := by
  rw [caps] at hF hG ⊢
  exact ⟨mul_box hF.1 hG.1,hF.2.mul hG.2⟩

theorem series_cap {g : Shape → ℕ} (hf : F ∈ seriesSpace k (Contact.entries a w l) g) :
    F ∈ box k a w l :=
  mem_box.mpr fun x hx => (series_mem.mp hf x hx).1

theorem relax {g : Shape → ℕ} (hf : F ∈ seriesSpace k (Contact.entries a w l) g) :
    F ∈ seriesSpace k (Contact.entries a w w) g :=
  series_mem.mpr fun x hx => ⟨mem_box.mp (caps.mp (series_cap hf)).1 _ hx,(series_mem.mp hf _ hx).2⟩

theorem normal_cap (α β : k) (s₀ : Scales k) (hF : F ∈ box k a w l) :
    normalized α β s₀ F ∈ box k a w l :=
  stable_cap (g:=dilation α 0) (dilation_stable α 0)
    (stable_cap (g:=recover β s₀.A s₀.B) (recover_stable β s₀.A s₀.B) hF)

end Pine71.Clipped
end
end

section
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1200000
set_option maxRecDepth 16000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Pine71.Clipped
open Pine71.Contact MvPolynomial Finset Module Koala73.Geometry Koala73.Loom Koala73.PinePivot16
open Layers Raw Census
open scoped Classical Pointwise
local notation "Coord" => Fin 4

variable {k : Type} [Field k] {a b c d e f h i j l m n p q r s t u v w z : ℕ}
  {F G H Q R : Form k} {x y : Shape} {α β : k}
local notation "cc" => MvPolynomial.C (σ:=Coord) (R:=Polynomial k)
local notation "xx" => MvPolynomial.X (R:=Polynomial k) (σ:=Coord)

abbrev PairedC (k : Type) [Field k] (a w z m : ℕ) :=
  seriesSpace k (Contact.entries a w z) ord × seriesSpace k (Contact.entries a w z) (rest m)

def registerC (α β : k) (s₀ : Scales k) (a w z m : ℕ) :
    PairedC k a w z m →ₗ[k] Form k where
  toFun v := v.1.val+normalized α β s₀ v.2.val
  map_add' x y := by
    simp only [Prod.fst_add,Prod.snd_add,Submodule.coe_add,map_add,add_add_add_comm]
  map_smul' c x := by
    simp only [Prod.smul_fst,Prod.smul_snd,Submodule.coe_smul_of_tower,inner_smul,
      map_mul,algHom_C,algebraMap_eq,RingHom.id_apply,mul_add]

theorem register_applyC (α β : k) (s₀ : Scales k) (v : PairedC k a w z m) :
    registerC α β s₀ a w z m v = v.1.val+normalized α β s₀ v.2.val := rfl

theorem paired_dimC (k : Type) [Field k] (z : ℕ) (hm : a+2*w ≤ m) :
    finrank k (PairedC k a w z m) = columns a w z 1 m := by
  letI : Module.Free k (seriesSpace k (Contact.entries a w z) ord) := Module.Free.of_divisionRing k (seriesSpace k (Contact.entries a w z) ord)
  letI : Module.Free k (seriesSpace k (Contact.entries a w z) (rest m)) := Module.Free.of_divisionRing k (seriesSpace k (Contact.entries a w z) (rest m))
  unfold PairedC
  rw [Module.finrank_prod,series_dim,series_dim,←sum_add_distrib,columns]
  refine sum_congr rfl fun x hx => ?_
  obtain ⟨hd,hi,_⟩ := entry.mp hx
  rw [rest,one_mul]
  omega

theorem high_lowerC [CharP k 2130706433] (α β : k) (z : ℕ) (hm : a+2*w ≤ m) :
    columns a w z 1 m ≤ finrank k (rangeAt α β a w z m) := by
  obtain ⟨s₀⟩ := scales_exist k
  let f := (channel α β m).comp (registerC α β s₀ a w z m)
  have hf : Function.Injective f := by
    apply (injective_iff_map_eq_zero _).mpr
    intro v h
    have h₁ : registerC α β s₀ a w z m v ∈ LinearMap.ker (channel α β m) :=
      LinearMap.mem_ker.mpr h
    obtain ⟨he,hg⟩ := pair_unique s₀ hm (relax v.1.property) (relax v.2.property) (channel_ker.mp h₁)
    exact Prod.ext (Subtype.ext he) (Subtype.ext hg)
  have hs : LinearMap.range f ≤ rangeAt α β a w z m := by
    rintro _ ⟨v,rfl⟩
    exact ⟨registerC α β s₀ a w z m v,Submodule.add_mem _ (series_cap v.1.property)
      (normal_cap _ _ _ (series_cap v.2.property)),rfl⟩
  have h := Submodule.finrank_mono hs
  rw [LinearMap.finrank_range_of_inj hf,paired_dimC k z hm] at h
  exact h

end Pine71.Clipped
end
end

section
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1200000
set_option maxRecDepth 16000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Pine71.Clipped
open Pine71.Contact MvPolynomial Finset Module Koala73.Geometry Koala73.Loom Koala73.PinePivot16
open Layers Raw Census
open scoped Classical Pointwise
local notation "Coord" => Fin 4

variable {k : Type} [Field k] {a b c d e f h i j l m n p q r s t u v w z : ℕ}
  {F G H Q R : Form k} {x y : Shape} {α β : k}
local notation "cc" => MvPolynomial.C (σ:=Coord) (R:=Polynomial k)
local notation "xx" => MvPolynomial.X (R:=Polynomial k) (σ:=Coord)

def BalancedC (a w z n : ℕ) :=
  a+2*w ≤ n ∧ cost a w z n ≤ columns a w z 1 n

def columnListC (α : k) (a w z m : ℕ) (j : ↥(shifted a w z m)) :=
  col α m j.val.1 j.val.2

theorem loss_incC (hm : m ≤ n) (w z : ℕ) (x : Shape) : loss w z m x ≤ loss w z n x :=
  Nat.sub_le_sub_right hm _

variable [CharP k 2130706433]

theorem BalancedC.full (h : BalancedC a w z n) (α β : k) :
    rangeAt α β a w z n = Contact.selected α a w z n :=
  Submodule.eq_of_le_of_finrank_le (Contact.upper ..)
    ((Contact.selected_bound ..).trans (h.2.trans (high_lowerC α β z h.1)))

theorem BalancedC.free (h : BalancedC a w z n) (α : k) :
    LinearIndependent k (columnListC α a w z n) := by
  apply linearIndependent_iff_card_le_finrank_span.mpr
  change Fintype.card ↥(shifted a w z n) ≤ finrank k (Contact.selected α a w z n)
  rw [Fintype.card_coe,card_shifted,←h.full α α]
  exact h.2.trans (high_lowerC α α z h.1)

theorem BalancedC.smaller (h : BalancedC a w z n) (hm : m ≤ n) (α β : k) :
    rangeAt α β a w z m = Contact.selected α a w z m := by
  apply le_antisymm (Contact.upper ..)
  apply Submodule.span_le.mpr
  rintro _ ⟨j,rfl⟩
  obtain ⟨hx,hi⟩ := mem_sigma.mp j.property
  have hc := col_mem hx ((mem_range.mp hi).trans_le (loss_incC hm _ _ _)) α
  rw [←h.full α β] at hc
  obtain ⟨F,hF,he⟩ := hc
  exact ⟨F,hF,project_smaller hm he⟩

def liftColumnC (a w z : ℕ) (hm : m ≤ n) (j : ↥(shifted a w z m)) :
    ↥(shifted a w z n) :=
  ⟨⟨j.val.1,n-m+j.val.2⟩,by
    obtain ⟨hx,hi⟩ := mem_sigma.mp j.property
    refine mem_sigma.mpr ⟨hx,mem_range.mpr ?_⟩
    have hh := mem_range.mp hi
    change n-m+j.val.2 < loss w z n j.val.1
    unfold loss Tickets.fee at hh ⊢
    omega⟩

theorem column_injC (a w z : ℕ) (hm : m ≤ n) :
    Function.Injective (liftColumnC a w z hm) := by
  rintro ⟨⟨x,i⟩,hi⟩ ⟨⟨y,j⟩,hj⟩ he
  have hx : x=y := congrArg (fun j => j.val.1) he
  have hy : n-m+i=n-m+j := congrArg (fun j => j.val.2) he
  subst y
  obtain rfl := Nat.add_left_cancel hy
  rfl

theorem carry_eqC (α : k) (hm : m ≤ n) (j : ↥(shifted a w z m)) :
    columnListC α a w z n (liftColumnC a w z hm j) =
      project α n (lineX α^(n-m)*colForm α j.val.1 j.val.2) := by
  rw [←colForm_add]
  rfl

theorem lift_relationC (hm : m ≤ n) (c : ↥(shifted a w z m) → k)
    (hc : ∑ j, c j • columnListC α a w z m j = 0) :
    ∑ j, c j • columnListC α a w z n (liftColumnC a w z hm j) = 0 := by
  let u (j : ↥(shifted a w z m)) := colForm α j.val.1 j.val.2
  have h₀ := (project_rows α m c u).mp hc
  simp_rw [carry_eqC]
  apply (project_rows α n c (fun j => lineX α^(n-m)*u j)).mpr
  simp_rw [←mul_smul_comm,←mul_sum]
  have hh := mul_dvd_mul (dvd_rfl (a:=lineX α^(n-m))) h₀
  rw [←pow_add,Nat.sub_add_cancel hm] at hh
  exact hh

theorem BalancedC.independent (h : BalancedC a w z n) (hm : m ≤ n) (α : k) :
    LinearIndependent k (columnListC α a w z m) := by
  rw [Fintype.linearIndependent_iff]
  intro c hc
  exact Fintype.linearIndependent_iff.mp
    ((h.free α).comp _ (column_injC a w z hm)) c (lift_relationC hm c hc)

theorem BalancedC.rank (h : BalancedC a w z n) (hm : m ≤ n) (α β : k) :
    finrank k (rangeAt α β a w z m) = cost a w z m := by
  rw [h.smaller hm]
  have he := finrank_span_eq_card (h.independent hm α)
  rw [Fintype.card_coe,card_shifted] at he
  exact he

end Pine71.Clipped
end
end

section
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1200000
set_option maxRecDepth 16000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Pine71.Clipped
open Pine71.Contact MvPolynomial Finset Module Koala73.Geometry Koala73.Loom Koala73.PinePivot16
open Layers Raw Census
open scoped Classical Pointwise
local notation "Coord" => Fin 4

variable {k : Type} [Field k] {a b c d e f h i j l m n p q r s t u v w z : ℕ}
  {F G H Q R : Form k} {x y : Shape} {α β : k}
local notation "cc" => MvPolynomial.C (σ:=Coord) (R:=Polynomial k)
local notation "xx" => MvPolynomial.X (R:=Polynomial k) (σ:=Coord)

def shadowC (H : Form k) (α β : k) (a w z m : ℕ) : Submodule k (Image α m) :=
  (box k a w z).map ((channel α β m).comp (LinearMap.mulLeft k H))

def modTestC (H : Form k) (α β : k) (a w z m : ℕ) :=
  (shadowC H α β a w z m).mkQ.comp (channel α β m)

theorem shadow_leC (hb : H ∈ box k b u 2) (ha : b ≤ a) (hw : u ≤ w) (hz : 2 ≤ z) :
    shadowC H α β (a-b) (w-u) (z-2) m ≤ rangeAt α β a w z m := by
  rintro _ ⟨F,hF,rfl⟩
  refine ⟨H*F,?_,rfl⟩
  have hg := product hb hF
  rwa [Nat.add_sub_of_le ha,Nat.add_sub_of_le hw,Nat.add_sub_of_le hz] at hg

theorem modTest_zeroC : modTestC H α β a w z m F = 0 ↔
    ∃ G ∈ box k a w z,lineX α^m ∣ tube α β (F-H*G) := by
  rw [modTestC,LinearMap.comp_apply,←LinearMap.mem_ker,Submodule.ker_mkQ]
  constructor
  · rintro ⟨G,hG,he⟩
    refine ⟨G,hG,?_⟩
    rw [←channel_zero,map_sub,sub_eq_zero]
    exact he.symm
  rintro ⟨G,hG,he⟩
  rw [←channel_zero,map_sub,sub_eq_zero] at he
  exact ⟨G,hG,he.symm⟩

theorem shadow_dimC (hp : Precision α β H j) (a w z m : ℕ) :
    finrank k (shadowC H α β a w z m) = finrank k (rangeAt α β a w z (m-j)) := by
  apply same_rank
  intro F
  change channel α β m (H*F) = 0 ↔ channel α β (m-j) F = 0
  rw [channel_zero,channel_zero,hp.cancel]

theorem modTest_boundC [CharP k 2130706433] (hb : H ∈ box k b u 2) (ha : b ≤ a)
    (hw : u ≤ w) (hz : 2 ≤ z) (hp : Precision α β H j) (hB : BalancedC (a-b) (w-u) (z-2) n) (hm : m-j ≤ n)
    (P : Submodule k (Form k)) (hP : P ≤ box k a w z) :
    finrank k (P.map (modTestC H α β (a-b) (w-u) (z-2) m)) + cost (a-b) (w-u) (z-2) (m-j)
      ≤ cost a w z m := by
  let f := channel α β m
  let V := shadowC H α β (a-b) (w-u) (z-2) m
  have hl : V ≤ (box k a w z).map f := shadow_leC hb ha hw hz
  have h₁ : Module.Finite k ((box k a w z).map f) := finite_rangeAt
  have hg := cut_domain _ f _ hl
  rw [show finrank k V = cost (a-b) (w-u) (z-2) (m-j) from
    (shadow_dimC hp _ _ _ m).trans (hB.rank hm α β)] at hg
  have h₂ : Module.Finite k ((box k a w z).map (V.mkQ.comp f)) := by
    rw [Submodule.map_comp]
    infer_instance
  change finrank k (P.map (V.mkQ.comp f)) + _ ≤ _
  refine (Nat.add_le_add_right (Submodule.finrank_mono (Submodule.map_mono hP)) _).trans ?_
  exact hg.le.trans (upper_dim ..)

end Pine71.Clipped
end
end
end UnitCroppedRank

section UnitSliceSum
set_option autoImplicit false
set_option maxHeartbeats 1700000
set_option maxRecDepth 16000
noncomputable section
namespace Pine71.Contact.UpperCut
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

end Pine71.Contact.UpperCut
end
end UnitSliceSum

section UnitSliceCost
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1500000
set_option maxRecDepth 16000
noncomputable section
namespace Pine71.Contact.UpperCut
open MvPolynomial Finset Module Koala73.Geometry Koala73.Loom Koala73.PinePivot16
open Koala73.Geometry.HalyardP16
open scoped Classical Pointwise
local notation "Coord" => Fin 4
variable {k : Type} [Field k] {a b c d h i j l m n p q r s t u v w : ℕ}
  {F G H Q R : Form k} {x y : Shape} {α β : k}
local notation "cc" => MvPolynomial.C (σ:=Coord) (R:=Polynomial k)
local notation "xx" => MvPolynomial.X (R:=Polynomial k) (σ:=Coord)

@[irreducible] def allBox := entries 144500 63000 63000
def headroom (n g : ℕ) := n ≤ 129667 ∨ g ≤ 63000-notch (144500-n)
@[irreducible] def kept := allBox.filter fun x => headroom x.degree (x 1+x 2+x 3)
def old (x : Shape) := loss 63000 63000 107530 x
def newFee (x : Shape) :=
  if x.degree ≤ 129667 then old x else
  max (old x) (107530-(x 0+3*(63000-notch (144500-x.degree)-(x 1+x 2+x 3))))
def paid (x : Shape) := if x ∈ kept then newFee x else 0
def diff (x : Shape) : ℤ := (old x:ℤ)-(paid x:ℤ)

theorem full_cost (x : Shape) : 107530-(x 0+3*(63000-ord x)) ≤ old x := by
  rw [ord_eq,old,loss,Tickets.fee,Tickets.saved,Tickets.gain,Tickets.limit]
  exact Nat.sub_le_sub_left (Nat.add_le_add_left
    (le_trans (min_le_right _ _) (le_trans (min_le_left _ _) (le_trans (min_le_left _ _) (min_le_left _ _)))) _) _

abbrev Tag := Σ _i : ℕ, Σ _j : ℕ, ℕ × ℕ
@[irreducible] def gridSet : Finset Tag :=
  (range 14833).sigma fun i => (range (notch i)).sigma fun j =>
    range (j/2+1) ×ˢ range (30000-j)

def point (i j d s : ℕ) : Shape :=
  vec (81500-i+s+j) (63000-s-2*j+d) (j-2*d) d
def toPoint (z : Tag) := point z.1 z.2.1 z.2.2.1 z.2.2.2
def fromPoint (x : Shape) : Tag :=
  ⟨144500-x.degree,x 2+2*x 3,x 3,63000-ord x⟩

theorem box_iff : ⟨i,j,d,s⟩ ∈ gridSet ↔
    i < 14833 ∧ j < (notch i) ∧ d < j/2+1 ∧ s < (30000-j) := by
  unfold gridSet
  simp only [mem_sigma,mem_product,mem_range]

theorem point_props (hi : i < 14833) (hj : j < (notch i)) (hd : d < j/2+1)
    (hs : s < (30000-j)) :
    (point i j d s).degree = 144500-i ∧ ord (point i j d s)=63000-s ∧
    point i j d s 1+point i j d s 2+point i j d s 3=63000-s-j := by
  have hn := notch_hi i
  rw [deg_eq,ord_eq]
  change 81500-i+s+j+(63000-s-2*j+d)+(j-2*d)+d=144500-i ∧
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
  change (⟨144500-(144500-i),j-2*d+2*d,d,63000-(63000-s)⟩ : Tag) = _
  rw [show 144500-(144500-i)=i by omega,show j-2*d+2*d=j by omega,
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

theorem covered (hx : x ∈ allBox) (ht : 129667 < x.degree)
    (hj : x 2+2*x 3 < notch (144500-x.degree)) (hs : 63000-ord x < 30000-(x 2+2*x 3)) :
    x ∈ gridSet.image toPoint := by
  have hn := notch_hi (144500-x.degree)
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
  have hw := (entry.mp (show x ∈ entries 144500 63000 63000 by rwa [allBox] at hx)).2.1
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
    have hn := notch_hi (144500-x.degree)
    unfold headroom at hg
    have he := deg_eq x
    simp only [ord_eq] at h ho hw
    by_cases hj : x 2+2*x 3 < notch (144500-x.degree)
    · have hs : 30000-(x 2+2*x 3) ≤ 63000-(x 1+2*x 2+3*x 3) := le_of_not_gt (h hj)
      omega
    omega
  omega

theorem on_grid (hi : i < 14833) (hj : j < (notch i)) (hd : d < j/2+1)
    (hs : s < (30000-j)) :
    (release (26030+i) j s:ℤ)-(reserve (notch i) (26030+i) j s:ℤ) ≤ diff (point i j d s) := by
  obtain ⟨ha,hw,hg⟩ := point_props hi hj hd hs
  have ho := full_cost (point i j d s)
  rw [hw] at ho
  have hj₀ : point i j d s 0=81500-i+s+j := rfl
  rw [hj₀] at ho
  have h₀ : point i j d s ∈ allBox := mapped
    (mem_image.mpr ⟨⟨i,j,d,s⟩,box_iff.mpr ⟨hi,hj,hd,hs⟩,rfl⟩)
  have hn := notch_hi i
  have hi₀ : 144500-(144500-i) = i := by omega
  have hk : point i j d s ∈ kept ↔ (notch i) ≤ s+j := by
    rw [kept,mem_filter,headroom,ha,hg,hi₀]
    exact ⟨fun h => by omega,fun h => ⟨h₀,by omega⟩⟩
  rw [diff,paid,release,reserve,newFee,hj₀,hg,ha,hi₀,ite_eq_right (by omega : ¬144500-i ≤ 129667)]
  by_cases h : (notch i) ≤ s+j
  · rw [ite_eq_left h,ite_eq_left (hk.mpr h)]
    omega
  rw [ite_eq_right h,ite_eq_right (mt hk.mp h)]
  omega

theorem cost_drop :
    (28345171074405416078:ℤ) ≤ ∑ x ∈ allBox, diff x := by
  have hh : Set.InjOn toPoint ↑gridSet := fun x hx y hy h =>
    (grid_inverse hx).symm.trans ((congrArg fromPoint h).trans (grid_inverse hy))
  refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg (f:=diff)
    mapped (fun _ hx hn => off_grid hx hn))
  rw [sum_image hh]
  refine le_trans ?_ (show (∑ i ∈ range 14833, ∑ j ∈ range (notch i), ∑ d ∈ range (j/2+1), ∑ s ∈ range (30000-j), diff (point i j d s)) ≤ ∑ z ∈ gridSet, diff (toPoint z) from ?_)
  swap
  · unfold gridSet
    simp only [Finset.sum_sigma,Finset.sum_product,toPoint,le_refl]
  refine total_bound.trans (sum_le_sum fun i hi => sum_le_sum fun j hj =>
    sum_le_sum fun d hd => sum_le_sum fun s hs => ?_)
  exact on_grid (mem_range.mp hi) (mem_range.mp hj) (mem_range.mp hd) (mem_range.mp hs)

theorem charge_drop :
    28345171074405416078 + ∑ x ∈ kept, newFee x ≤ cost 144500 63000 63000 107530 := by
  have h := cost_drop
  have hp : ∑ x ∈ allBox, paid x = ∑ x ∈ kept, newFee x := by
    have hk : kept ⊆ allBox := by rw [kept];exact filter_subset _ _
    rw [←sum_subset hk (f:=paid) (fun x _ hx => by rw [paid,ite_eq_right hx])]
    exact sum_congr rfl fun x hx => by rw [paid,ite_eq_left hx]
  rw [show cost 144500 63000 63000 107530 = ∑ x ∈ allBox, old x from by rw [allBox];rfl,←hp]
  unfold diff at h
  rw [sum_sub_distrib,←Nat.cast_sum,←Nat.cast_sum] at h
  omega
end Pine71.Contact.UpperCut
end
end UnitSliceCost
end PackP16Arc022
