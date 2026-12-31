import Mathlib.Algebra.Polynomial.Homogenize
import ProximityPrize.SubmissionLower.FastScalar16
set_option linter.all false
set_option Elab.async false
set_option maxHeartbeats 12000000
set_option maxRecDepth 60000
section
section
set_option autoImplicit false
section
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Raw
open MvPolynomial Finset Koala73.Geometry Koala73.Loom Census
open scoped Classical
local notation "Coord" => Fin 4
variable {k E:Type} [Field k] [Field E] [Algebra (Polynomial k) E]
  [IsFractionRing (Polynomial k) E] {b u a w m n i j d:ℕ}
  {R S H F G Q:MvPolynomial Coord (Polynomial k)}
  {x:Coord→E}
local notation "ν" => algebraMap (Polynomial k) E
local notation "toE" => MvPolynomial.map (σ:=Coord) (algebraMap (Polynomial k) E)
def altitude (d:ℕ) (F:MvPolynomial Coord (Polynomial k)):=
  weightedTotalDegree (weight d) (wide F)
theorem altitude_iff :
    altitude d F≤m↔Height d m F:=by
  rw [altitude,cap_equiv]
  constructor
  · intro h a ha
    have hp:F.coeff a≠0:=mem_support_iff.mp ha
    have hi:a.optionElim (F.coeff a).natDegree∈(wide F).support:=by
      rw [mem_support_iff,wide_coeff,Polynomial.coeff_natDegree]
      exact Polynomial.leadingCoeff_ne_zero.mpr hp
    simpa only [weight_eq] using h _ hi
  intro h a ha
  have hx:=mem_support_iff.mp ha
  conv at hx=> lhs;rw [←Finsupp.optionElim_some a,wide_coeff]
  have hn:F.coeff a.some≠0:=by
    intro hz
    exact hx (by rw [hz,Polynomial.coeff_zero])
  have hn':=h _ (mem_support_iff.mpr hn)
  rw [←Finsupp.optionElim_some a,weight_eq]
  exact (Nat.add_le_add_right (Polynomial.le_natDegree_of_ne_zero hx) _).trans hn'
theorem ceiling (d:ℕ) (F:MvPolynomial Coord (Polynomial k)) :
    Height d (altitude d F) F:=
  altitude_iff.mp le_rfl
theorem altitude_mul (hF:F≠0) (hG:G≠0) (d:ℕ) :
    altitude d (F*G)=altitude d F+altitude d G:=by
  unfold altitude
  rw [map_mul,weight_mul _ (wide_ne hF) (wide_ne hG)]
end Aster71.Raw
end
end
section
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Raw
open MvPolynomial Finset Koala73.Geometry Koala73.Loom Census
open scoped Classical
local notation "Coord" => Fin 4
variable {k E:Type} [Field k] [Field E] [Algebra (Polynomial k) E]
  [IsFractionRing (Polynomial k) E] {b u a w m n i j d:ℕ}
  {R S H F G Q:MvPolynomial Coord (Polynomial k)}
  {x:Coord→E}
local notation "ν" => algebraMap (Polynomial k) E
local notation "toE" => MvPolynomial.map (σ:=Coord) (algebraMap (Polynomial k) E)
open Layers Koala73.Protocol
variable {f:Family} {y:K→Coord→E} {T S₀:Finset K}
  {W:Trial} {D:MvPolynomial Coord (Polynomial k)}
  [CharP E 2130706433] [Infinite E]
theorem index_mul (hf:F≠0) (hg:G≠0):index (F*G)=index F+index G:=by
  let L:=FractionRing (Polynomial k)
  rw [←base_index (E:=L),map_mul,idx,weight_mul _ (base_ne hf) (base_ne hg)]
  exact congrArg₂ Nat.add (base_index F) (base_index G)
theorem index_le_degree (F:MvPolynomial Coord (Polynomial k)) :
    index F≤3*F.totalDegree:=by
  let L:=FractionRing (Polynomial k)
  rw [←base_index (E:=L),←base_degree (E:=L) F]
  exact idx_le _
theorem degree_factor (hr:R≠0) (h:H∣R):H.totalDegree≤R.totalDegree:=by
  obtain ⟨G,rfl⟩:=h
  rw [totalDegree_mul_of_isDomain (left_ne_zero_of_mul hr) (right_ne_zero_of_mul hr)]
  exact Nat.le_add_right ..
structure Seed (f:Family) (y:K→Coord→E)
    (R:MvPolynomial Coord (Polynomial k)):Prop where
  ne:R≠0
  degree:R.totalDegree≤251
  order:index R≤109
  height:altitude 132062 R< 186*178315
  vanishes: ∀ z∈f.labels,eval (y z) (toE R)=0
  count:264940000000000000=f.labels.card
structure Atom (R H:MvPolynomial Coord (Polynomial k)):Prop where
  prime:Prime H
  divides:H∣R
  positive:0< index H
namespace Atom
variable (h:Atom R H)
include h
theorem degree_pos:0< H.totalDegree:=by
  have:=index_le_degree H
  have:=h.positive
  omega
end Atom
end Aster71.Raw
end
end
section
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Contact
open MvPolynomial Finset Module Koala73.Geometry Koala73.Loom Koala73.Pivot7101
open Layers Raw Census
open scoped Classical Pointwise
local notation "Coord" => Fin 4
abbrev Shape:=Coord →₀ ℕ
abbrev Form (k:Type) [Field k]:=MvPolynomial Coord (Polynomial k)
variable {k:Type} [Field k] {a b c d e f h i j l m n p q r s t u v w:ℕ}
  {F G H Q R:Form k} {x y:Shape} {α β:k}
local notation "cc" => MvPolynomial.C (σ:=Coord) (R:=Polynomial k)
local notation "xx" => MvPolynomial.X (R:=Polynomial k) (σ:=Coord)
def ord (x:Shape):=Finsupp.weight Fin.val x
theorem ord_eq (x:Shape):ord x=x 1+2*x 2+3*x 3:=by
  rw [ord,Finsupp.weight_eq_sum]
  simp [Fin.sum_univ_succ,smul_eq_mul]
  omega
theorem deg_eq (x:Shape):x.degree=x 0+x 1+x 2+x 3:=by
  rw [Finsupp.degree_eq_weight_one,Finsupp.weight_eq_sum]
  simp [Fin.sum_univ_succ,smul_eq_mul,add_assoc]
def entries (a w l:ℕ):Finset Shape:=
  (flat.region a w).toFinset.filter (fun x=> x 3≤l)
theorem entry:x∈entries a w l↔x.degree≤a∧ord x≤w∧x 3≤l:=by
  rw [entries,mem_filter,Set.mem_toFinset]
  unfold Box.region
  rw [Set.mem_ofPred_eq,q4.first,q4.second,←Finsupp.degree_eq_weight_one]
  unfold ord
  tauto
def box (k:Type) [Field k] (a w l:ℕ):Submodule k (Form k):=
  (restrictSupport (Polynomial k) (↑(entries a w l):Set Shape)).restrictScalars k
theorem mem_box:F∈box k a w l↔∀ x∈F.support,x∈entries a w l:=
  mem_restrictSupport_iff (Polynomial k)
theorem q155 {a' w' l':ℕ} (ha:a≤a') (hw:w≤w') (hl:l≤l') :
    box k a w l≤box k a' w' l':=by
  intro F hF
  refine mem_box.mpr fun x hx=> ?_
  obtain ⟨hb,hi,hj⟩:=entry.mp (mem_box.mp hF x hx)
  exact entry.mpr ⟨hb.trans ha,hi.trans hw,hj.trans hl⟩
theorem q20:F∈box k a w w↔F.totalDegree≤a∧Raw.index F≤w:=by
  rw [mem_box,totalDegree,Raw.index,weightedTotalDegree,Finset.sup_le_iff,Finset.sup_le_iff]
  constructor
  · intro h
    exact ⟨fun x hx=> (entry.mp (h x hx)).1,fun x hx=> (entry.mp (h x hx)).2.1⟩
  rintro ⟨ha,hw⟩ x hx
  have hi:ord x≤w:=hw _ hx
  exact entry.mpr ⟨ha _ hx,hi,by rw [ord_eq] at hi;omega⟩
end Aster71.Contact
end
end
section
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Contact
open MvPolynomial Finset Module Koala73.Geometry Koala73.Loom Koala73.Pivot7101
open Layers Raw Census
open scoped Classical Pointwise
local notation "Coord" => Fin 4
variable {k:Type} [Field k] {a b c d e f h i j l m n p q r s t u v w:ℕ}
  {F G H Q R:Form k} {x y:Shape} {α β:k}
local notation "cc" => MvPolynomial.C (σ:=Coord) (R:=Polynomial k)
local notation "xx" => MvPolynomial.X (R:=Polynomial k) (σ:=Coord)
def localX (α:k):=Polynomial.X - Polynomial.C α
def lineX (α:k):Form k:=cc (localX α)
theorem q321 (α:k):lineX α≠0:=
  (map_ne_zero_iff _ (C_injective _ _)).mpr (Polynomial.X_sub_C_ne_zero α)
def lead (α:k):Form k:=
  lineX α*xx 0+lineX α^2*xx 1+lineX α^3*xx 2+lineX α^4*xx 3
def unitJet (α:k):Jet (Form k):=
  ⟨lineX α,lead α,xx 0,-xx 1,xx 2⟩
theorem contact (α:k):(unitJet α).Hit:=by
  constructor
  · refine ⟨xx 0+lineX α*xx 1+lineX α^2*xx 2+lineX α^3*xx 3,?_⟩
    simp only [unitJet,lead]
    ring
  · refine ⟨xx 1+lineX α*xx 2+lineX α^2*xx 3,?_⟩
    simp only [Jet.L,unitJet,lead]
    ring
  · refine ⟨xx 2+lineX α*xx 3,?_⟩
    simp only [Jet.M,Jet.L,unitJet,lead]
    ring
  · refine ⟨xx 3,?_⟩
    simp only [Jet.N,Jet.M,Jet.L,unitJet,lead]
    ring
def tube (α β:k):Form k →ₐ[Polynomial k] Form k:=
  aeval ![cc (Polynomial.C β)+lead α,xx 0,-2*xx 1,6*xx 2]
theorem tube_C (α β:k) (P:Polynomial k):tube α β (cc P)=cc P:=
  algHom_C _ _
theorem tube_X (α β:k) (i:Coord):tube α β (xx i) =
    ![cc (Polynomial.C β)+lead α,xx 0,-2*xx 1,6*xx 2] i:=
  aeval_X _ _
def transfer (α β:k):Form k →ₗ[k] Form k:=
  (tube α β).toLinearMap.restrictScalars k
theorem q994 (α β:k) (F:Form k):transfer α β F=tube α β F:=rfl
def closed (α:k) (m:ℕ):Ideal (Form k):=
  Ideal.span {lineX α^m}
def channel (α β:k) (m:ℕ):Form k →ₗ[k] (Form k ⧸ closed α m):=
  (Ideal.Quotient.mkₐ k (closed α m)).toLinearMap.comp (transfer α β)
theorem q43 :
    F∈LinearMap.ker (channel α β m)↔lineX α^m∣tube α β F:=by
  rw [LinearMap.mem_ker]
  change Ideal.Quotient.mk (closed α m) (tube α β F)=0↔_
  rw [Ideal.Quotient.eq_zero_iff_mem,closed,Ideal.mem_span_singleton]
end Aster71.Contact
end
end
section
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Contact
open MvPolynomial Finset Module Koala73.Geometry Koala73.Loom Koala73.Pivot7101
open Layers Raw Census
open scoped Classical Pointwise
local notation "Coord" => Fin 4
variable {k:Type} [Field k] {a b c d e f h i j l m n p q r s t u v w:ℕ}
  {F G H Q R:Form k} {x y:Shape} {α β:k}
local notation "cc" => MvPolynomial.C (σ:=Coord) (R:=Polynomial k)
local notation "xx" => MvPolynomial.X (R:=Polynomial k) (σ:=Coord)
def loss (w l m:ℕ) (x:Shape):=
  Tickets.fee w l m (x 0) (x 1) (x 2) (x 3)
def shifted (a w l m:ℕ):=
  (entries a w l).sigma (fun x=> range (loss w l m x))
def cost (a w l m:ℕ):=
  ∑ x∈entries a w l,loss w l m x
theorem q118 (a w l m:ℕ):(shifted a w l m).card=cost a w l m:=by
  simp [shifted,card_sigma,cost]
abbrev Image (α:k) (m:ℕ):=Form k ⧸ closed α m
def project (α:k) (m:ℕ):Form k →ₗ[k] Image α m:=
  (Ideal.Quotient.mkₐ k (closed α m)).toLinearMap
theorem project_zero:project α m F=0↔lineX α^m∣F:=by
  change Ideal.Quotient.mk (closed α m) F=0↔_
  rw [Ideal.Quotient.eq_zero_iff_mem,closed,Ideal.mem_span_singleton]
def col (α:k) (m:ℕ) (x:Shape) (i:ℕ):Image α m:=
  project α m ((unitJet α).raw i (x 0) (x 1) (x 2) (x 3))
def selected (α:k) (a w l m:ℕ):Submodule k (Image α m):=
  Submodule.span k (Set.range fun j: ↥(shifted a w l m)=> col α m j.val.1 j.val.2)
instance finite_selected:Module.Finite k (selected α a w l m):=
  Module.Finite.span_of_finite _ (Set.finite_range _)
theorem q216 (α:k) (a w l m:ℕ) :
    finrank k (selected α a w l m)≤cost a w l m:=by
  rw [selected,←q118,←Fintype.card_coe]
  refine (finrank_span_le_card _).trans ?_
  rw [Set.toFinset_card]
  exact Fintype.card_range_le _
theorem col_mem (hx:x∈entries a w l) (hi:i< loss w l m x) (α:k) :
    col α m x i∈selected α a w l m:=
  Submodule.subset_span (Set.mem_range.mpr
    ⟨⟨⟨x,i⟩,mem_sigma.mpr ⟨hx,mem_range.mpr hi⟩⟩,rfl⟩)
end Aster71.Contact
end
end
section
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Contact
open MvPolynomial Finset Module Koala73.Geometry Koala73.Loom Koala73.Pivot7101
open Layers Raw Census
open scoped Classical Pointwise
local notation "Coord" => Fin 4
variable {k:Type} [Field k] {a b c d e f h i j l m n p q r s t u v w:ℕ}
  {F G H Q R:Form k} {x y:Shape} {α β:k}
local notation "cc" => MvPolynomial.C (σ:=Coord) (R:=Polynomial k)
local notation "xx" => MvPolynomial.X (R:=Polynomial k) (σ:=Coord)
open Koala73.Geometry.Halyard71
theorem q156 (α:k) (n:ℕ):IsHomogeneous (lineX α^n) 0:=by
  simpa only [zero_mul,lineX] using (isHomogeneous_C (σ:=Coord) (localX α)).pow n
theorem q501 (α:k):IsHomogeneous (lead α) 1:=by
  have h₀:IsHomogeneous (lineX α) 0:=isHomogeneous_C Coord _
  unfold lead
  exact (((h₀.mul (isHomogeneous_X (Polynomial k) _)).add
    ((q156 α 2).mul (isHomogeneous_X (Polynomial k) _))).add
      ((q156 α 3).mul (isHomogeneous_X (Polynomial k) _))).add ((q156 α 4).mul (isHomogeneous_X (Polynomial k) _))
theorem raw_hom (α:k) (h a b c d:ℕ) :
    IsHomogeneous ((unitJet α).raw h a b c d) (a+b+c+d):=by
  have hv:IsHomogeneous ((unitJet α).v) 1:=isHomogeneous_X (Polynomial k) _
  have hw:IsHomogeneous ((unitJet α).w) 1:=(isHomogeneous_X (Polynomial k) _).neg
  have hz:IsHomogeneous ((unitJet α).z) 1:=isHomogeneous_X (Polynomial k) _
  simpa only [Jet.raw,unitJet,one_mul,zero_add] using
    ((((q156 α h).mul ((q501 α).pow a)).mul (hv.pow b)).mul (hw.pow c)).mul (hz.pow d)
theorem raw_mem (α:k) (h m:ℕ) (ha:a+b+c+d≤n) (hw:b+2*c+3*d≤w)
    (hd:d≤l):project α m ((unitJet α).raw h a b c d)∈selected α n w l m:=by
  let q:=a+b+c+d
  let U:=(selected α n w l m).comap (project α m)
  let V:=U.comap ((homogeneousComponent q).restrictScalars k)
  have hz: ∀ v,(unitJet α).t^m∣v→v∈V:=by
    intro v hv
    change project α m (homogeneousComponent q v)∈selected α n w l m
    have hh:project α m (homogeneousComponent q v)=0:=by
      rw [project_zero]
      change lineX α^m∣v at hv
      rw [lineX,←map_pow,C_dvd_iff_dvd_coeff] at hv ⊢
      intro i
      rw [coeff_homogeneousComponent]
      split
      · exact hv i
      exact dvd_zero _
    rw [hh]
    exact Submodule.zero_mem _
  have hs: ∀ h a b c d,b+2*c+3*d≤w→d≤l→h< Tickets.fee w l m a b c d →
      (unitJet α).raw h a b c d∈V:=by
    intro h a b c d hw hd hh
    change project α m (homogeneousComponent q ((unitJet α).raw h a b c d))∈selected α n w l m
    rw [homogeneousComponent_of_mem (raw_hom ..)]
    split
    · rename_i he
      exact col_mem (x:=vec a b c d) (entry.mpr
        ⟨by rw [deg_eq];exact he ▸ ha,by rw [ord_eq];exact hw,hd⟩) hh α
    rw [map_zero]
    exact Submodule.zero_mem _
  have hh:=Tickets.reduce (h:=h) (a:=a) (contact α) hz hs hw hd
  change project α m (homogeneousComponent q ((unitJet α).raw h a b c d))∈selected α n w l m at hh
  rwa [homogeneousComponent_eq_self (raw_hom ..)] at hh
end Aster71.Contact
end
end
section
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Contact
open MvPolynomial Finset Module Koala73.Geometry Koala73.Loom Koala73.Pivot7101
open Layers Raw Census
open scoped Classical Pointwise
local notation "Coord" => Fin 4
variable {k:Type} [Field k] {a b c d e f h i j l m n p q r s t u v w:ℕ}
  {F G H Q R:Form k} {x y:Shape} {α β:k}
local notation "cc" => MvPolynomial.C (σ:=Coord) (R:=Polynomial k)
local notation "xx" => MvPolynomial.X (R:=Polynomial k) (σ:=Coord)
theorem q16 (β:k) (F:Form k) :
    β • F=cc (Polynomial.C β)*F:=by
  rw [Algebra.smul_def]
  rfl
theorem q119 (α:k) (h a b c d:ℕ) :
    (unitJet α).raw (h+1) a b c d=lineX α*(unitJet α).raw h a b c d:=by
  simp only [unitJet,Jet.raw,pow_succ]
  ring
theorem q504 (α:k) (h m:ℕ) (ha:a+b+c+d≤n) (hw:b+2*c+3*d≤w)
    (hd:d≤l) (P:Polynomial k) :
    project α m (cc P*(unitJet α).raw h a b c d)∈selected α n w l m:=by
  induction P using Polynomial.induction_on generalizing h with
  | C x =>
    rw [←q16,map_smul]
    exact Submodule.smul_mem _ _ (raw_mem α h m ha hw hd)
  | add P Q ih ih' =>
    rw [map_add,add_mul,map_add]
    exact Submodule.add_mem _ (ih h) (ih' h)
  | monomial i x ih =>
    rw [pow_succ,←mul_assoc,map_mul cc]
    have he (Q:Form k):Q*cc Polynomial.X*(unitJet α).raw h a b c d =
        Q*(unitJet α).raw (h+1) a b c d+α • (Q*(unitJet α).raw h a b c d):=by
      rw [q119,q16,lineX,localX,map_sub]
      ring
    rw [he,map_add,map_smul]
    exact Submodule.add_mem _ (ih _) (Submodule.smul_mem _ _ (ih _))
theorem q505 (α β:k) (m:ℕ) (ha:a+b+c+d≤n) (hw:b+2*c+3*d≤w)
    (hd:d≤l) (P:Polynomial k) :
    project α m (cc P*(cc (Polynomial.C β)+lead α)^a*(xx 0)^b*(-xx 1)^c*(xx 2)^d) ∈
      selected α n w l m:=by
  rw [add_comm _ (lead α),add_pow,mul_sum,sum_mul,sum_mul,sum_mul,map_sum]
  refine Submodule.sum_mem _ fun i hi=> ?_
  have hi':i≤a:=Nat.le_of_lt_succ (mem_range.mp hi)
  have ht:=q504 α 0 m (a:=i) (by omega:i+b+c+d≤n) hw hd
    (P*Polynomial.C β^(a-i)*(a.choose i:Polynomial k))
  rw [map_mul cc,map_mul cc,map_pow cc,map_natCast cc] at ht
  simp only [unitJet,Jet.raw,pow_zero,one_mul] at ht
  convert ht using 2
  ring
end Aster71.Contact
end
end
section
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Contact
open MvPolynomial Finset Module Koala73.Geometry Koala73.Loom Koala73.Pivot7101
open Layers Raw Census
open scoped Classical Pointwise
local notation "Coord" => Fin 4
variable {k:Type} [Field k] {a b c d e f h i j l m n p q r s t u v w:ℕ}
  {F G H Q R:Form k} {x y:Shape} {α β:k}
local notation "cc" => MvPolynomial.C (σ:=Coord) (R:=Polynomial k)
local notation "xx" => MvPolynomial.X (R:=Polynomial k) (σ:=Coord)
theorem mono_eq (x:Shape) (P:Polynomial k):monomial x P =
    cc P*xx 0^(x 0)*xx 1^(x 1)*xx 2^(x 2)*xx 3^(x 3):=by
  rw [monomial_eq,x.prod_fintype _ (fun _=> pow_zero _)]
  simp [Fin.prod_univ_succ,mul_assoc]
theorem q502 (α β:k) (m:ℕ) (hx:x∈entries a w l) (P:Polynomial k) :
    channel α β m (monomial x P)∈selected α a w l m:=by
  obtain ⟨ha,hw,hl⟩:=entry.mp hx
  rw [deg_eq] at ha
  rw [ord_eq] at hw
  change project α m (tube α β (monomial x P))∈_
  rw [mono_eq]
  simp only [map_mul (tube α β),map_pow (tube α β),tube_C,tube_X,Matrix.cons_val,
    Matrix.head_cons,Matrix.tail_cons]
  have ht:=q505 α β m ha hw hl (P*2^(x 2)*6^(x 3))
  rw [map_mul cc,map_mul cc,map_pow cc,map_pow cc,map_ofNat cc,map_ofNat cc] at ht
  change project α m (cc P*(cc (Polynomial.C β)+lead α)^(x 0)*xx 0^(x 1) *
    (-2*xx 1)^(x 2)*(6*xx 2)^(x 3))∈_
  rw [show -2*xx 1=2*(-xx 1) by ring,mul_pow,mul_pow]
  convert ht using 2
  ring
def rangeAt (α β:k) (a w l m:ℕ):Submodule k (Image α m):=
  (box k a w l).map (channel α β m)
theorem upper (α β:k) (a w l m:ℕ) :
    rangeAt α β a w l m≤selected α a w l m:=by
  rintro _ ⟨F,hF,rfl⟩
  rw [F.as_sum,map_sum]
  exact Submodule.sum_mem _ fun x hx=> q502 α β m (mem_box.mp hF x hx) _
instance finite_rangeAt:Module.Finite k (rangeAt α β a w l m):=
  Module.Finite.of_injective (Submodule.inclusion (upper ..))
    (Submodule.inclusion_injective _)
theorem q217 (α β:k) (a w l m:ℕ) :
    finrank k (rangeAt α β a w l m)≤cost a w l m:=
  (Submodule.finrank_mono (upper ..)).trans (q216 ..)
end Aster71.Contact
end
end
section
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Contact
open MvPolynomial Finset Module Koala73.Geometry Koala73.Loom Koala73.Pivot7101
open Layers Raw Census
open scoped Classical Pointwise
local notation "Coord" => Fin 4
variable {k:Type} [Field k] {a b c d e f h i j l m n p q r s t u v w:ℕ}
  {F G H Q R:Form k} {x y:Shape} {α β:k}
local notation "cc" => MvPolynomial.C (σ:=Coord) (R:=Polynomial k)
local notation "xx" => MvPolynomial.X (R:=Polynomial k) (σ:=Coord)
variable {S:Finset Shape} {g:Shape→ℕ}
abbrev Tape (k:Type) [Field k] (S:Finset Shape) (g:Shape→ℕ):=
  (x:S)→Polynomial.degreeLT k (g x.val)
def pack (k:Type) [Field k] (S:Finset Shape) (g:Shape→ℕ) :
    Tape k S g →ₗ[k] Form k where
  toFun v:= ∑ x:S,monomial x.val (v x).val
  map_add' v w:=by
    simp only [Pi.add_apply,Submodule.coe_add,map_add,sum_add_distrib]
  map_smul' c v:=by
    simp only [Pi.smul_apply,SetLike.mk_smul_mk,Submodule.coe_smul_of_tower,
      RingHom.id_apply,Finset.smul_sum,smul_monomial]
theorem q157 (v:Tape k S g) (x:S) :
    (pack k S g v).coeff x.val=(v x).val:=by
  simp only [pack,LinearMap.coe_mk,AddHom.coe_mk,coeff_sum,coeff_monomial,Subtype.val_inj]
  simp
theorem q322 (v:Tape k S g) (hx:x ∉ S) :
    (pack k S g v).coeff x=0:=by
  simp only [pack,LinearMap.coe_mk,AddHom.coe_mk,coeff_sum,coeff_monomial]
  refine sum_eq_zero fun y _=> ?_
  split
  · next he=> exact False.elim (hx (he ▸ y.property))
  rfl
theorem q503 (k:Type) [Field k] (S:Finset Shape) (g:Shape→ℕ) :
    Function.Injective (pack k S g):=by
  intro x y he
  ext i:1
  exact Subtype.ext (by rw [←q157,he,q157])
def seriesSpace (k:Type) [Field k] (S:Finset Shape) (g:Shape→ℕ):=
  LinearMap.range (pack k S g)
instance tape_finite:Module.Finite k (Tape k S g):=by
  have (x:S):Module.Finite k (Polynomial.degreeLT k (g x.val)):=
    Module.Finite.of_injective (Polynomial.degreeLTEquiv k (g x.val)).toLinearMap
      (Polynomial.degreeLTEquiv k (g x.val)).injective
  unfold Tape
  infer_instance
instance space_finite:Module.Finite k (seriesSpace k S g):=by
  unfold seriesSpace
  infer_instance
theorem q506 (k:Type) [Field k] (S:Finset Shape) (g:Shape→ℕ) :
    finrank k (Tape k S g)= ∑ x∈S,g x:=by
  unfold Tape
  rw [Module.finrank_pi_fintype]
  simp only [(Polynomial.degreeLTEquiv k _).finrank_eq,Module.finrank_pi,Fintype.card_fin]
  exact Finset.sum_attach _ _
theorem q34 (k:Type) [Field k] (S:Finset Shape) (g:Shape→ℕ) :
    finrank k (seriesSpace k S g)= ∑ x∈S,g x:=by
  rw [seriesSpace,LinearMap.finrank_range_of_inj (q503 ..),q506]
end Aster71.Contact
end
end
section
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Contact
open MvPolynomial Finset Module Koala73.Geometry Koala73.Loom Koala73.Pivot7101
open Layers Raw Census
open scoped Classical Pointwise
local notation "Coord" => Fin 4
variable {k:Type} [Field k] {a b c d e f h i j l m n p q r s t u v w:ℕ}
  {F G H Q R:Form k} {x y:Shape} {α β:k}
local notation "cc" => MvPolynomial.C (σ:=Coord) (R:=Polynomial k)
local notation "xx" => MvPolynomial.X (R:=Polynomial k) (σ:=Coord)
variable {S:Finset Shape} {g:Shape→ℕ}
theorem q13:F∈seriesSpace k S g ↔
    ∀ x∈F.support,x∈S∧(F.coeff x).natDegree< g x:=by
  constructor
  · rintro ⟨v,rfl⟩ x hx
    have he:=mem_support_iff.mp hx
    have hs:x∈S:=by
      by_contra hh
      exact he (q322 v hh)
    refine ⟨hs,?_⟩
    rw [Polynomial.natDegree_lt_iff_degree_lt he,←Polynomial.mem_degreeLT]
    have ht:=q157 v ⟨x,hs⟩
    exact ht.symm ▸ (v ⟨x,hs⟩).property
  intro h
  have hc (x:S):F.coeff x∈Polynomial.degreeLT k (g x):=by
    by_cases hx:x.val∈F.support
    · rw [Polynomial.mem_degreeLT,←Polynomial.natDegree_lt_iff_degree_lt (mem_support_iff.mp hx)]
      exact (h _ hx).2
    rw [notMem_support_iff.mp hx]
    exact Submodule.zero_mem _
  let v:Tape k S g:=fun x=> ⟨_,hc x⟩
  refine ⟨v,?_⟩
  ext x:1
  by_cases hx:x∈S
  · exact q157 v ⟨x,hx⟩
  rw [q322 v hx]
  exact (notMem_support_iff.mp (fun he=> hx (h _ he).1)).symm
def physical (k:Type) [Field k] (a w l d n:ℕ):=
  seriesSpace k (entries a w l) (fun x=> n-d*x.degree)
def columns (a w l d n:ℕ):=
  ∑ x∈entries a w l,(n-d*x.degree)
instance physical_finite:Module.Finite k (physical k a w l d n):=space_finite
theorem q49 (k:Type) [Field k] (a w l d n:ℕ) :
    finrank k (physical k a w l d n)=columns a w l d n:=q34 ..
theorem q10:F∈physical k a w l d n ↔
    ∀ x∈F.support,x∈entries a w l∧(F.coeff x).natDegree+d*x.degree< n:=by
  rw [physical,q13]
  exact forall_congr' fun x=> forall_congr' fun _=> and_congr_right' (by omega)
theorem phys_le:physical k a w l d n≤box k a w l:=
  fun _ hF=> mem_box.mpr fun x hx=> (q10.mp hF x hx).1
theorem q28 (hn:0< n) :
    F∈physical k a w l d n↔F∈box k a w l∧altitude d F< n:=by
  constructor
  · intro h
    refine ⟨phys_le h,?_⟩
    have he:altitude d F≤n-1:=by
      refine altitude_iff.mpr fun x hx=> ?_
      have:=(q10.mp h _ hx).2
      omega
    omega
  rintro ⟨h₁,h₂⟩
  exact q10.mpr fun x hx=> ⟨mem_box.mp h₁ x hx,(ceiling d F x hx).trans_lt h₂⟩
end Aster71.Contact
end
end
section
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Contact
open MvPolynomial Finset Module Koala73.Geometry Koala73.Loom Koala73.Pivot7101
open Layers Raw Census
open scoped Classical Pointwise
local notation "Coord" => Fin 4
variable {k:Type} [Field k] {a b c d e f h i j l m n p q r s t u v w:ℕ}
  {F G H Q R:Form k} {x y:Shape} {α β:k}
local notation "cc" => MvPolynomial.C (σ:=Coord) (R:=Polynomial k)
local notation "xx" => MvPolynomial.X (R:=Polynomial k) (σ:=Coord)
variable {M N I:Type} [AddCommGroup M] [Module k M] [AddCommGroup N] [Module k N]
  {V W:Submodule k M} [Module.Finite k V] [Module.Finite k W]
  {P:I→Type} [∀ i,AddCommGroup (P i)] [∀ i,Module k (P i)] [Fintype I]
theorem cut_dim (g:M →ₗ[k] N) (h: ∀ x∈V,g x=0→x∈W) :
    finrank k V≤finrank k (V.map g)+finrank k W:=by
  let f:=g.domRestrict V
  let b:=V.subtype.comp (LinearMap.ker f).subtype
  have hb:Function.Injective b:=
    (Submodule.injective_subtype _).comp (Submodule.injective_subtype _)
  have hf:LinearMap.range b≤W:=by
    rintro _ ⟨x,rfl⟩
    exact h x.val x.val.property (LinearMap.mem_ker.mp x.property)
  have hr:=Submodule.finrank_mono hf
  rw [LinearMap.finrank_range_of_inj hb] at hr
  rw [←LinearMap.range_domRestrict,←f.finrank_range_add_finrank_ker]
  exact Nat.add_le_add_left hr _
theorem pi_dim (g: ∀ i,M →ₗ[k] P i) (V:Submodule k M) [Module.Finite k V] :
    finrank k (V.map (LinearMap.pi g))≤∑ i,finrank k (V.map (g i)):=by
  let f (i:I):=(g i).domRestrict V
  let F:=LinearMap.pi fun i=> (f i).rangeRestrict
  let G:(∀ i,LinearMap.range (f i)) →ₗ[k] (∀ i,P i):=
    LinearMap.pi fun i=> (LinearMap.range (f i)).subtype.comp (LinearMap.proj i)
  have hh:V.map (LinearMap.pi g)≤LinearMap.range G:=by
    rintro _ ⟨x,hx,rfl⟩
    exact ⟨F ⟨x,hx⟩,rfl⟩
  have hr:=(Submodule.finrank_mono hh).trans G.finrank_range_le
  rw [Module.finrank_pi_fintype] at hr
  refine hr.trans_eq (sum_congr rfl fun i _=> ?_)
  rw [←LinearMap.range_domRestrict]
theorem simultaneous (g: ∀ i,M →ₗ[k] P i) (h: ∀ x∈V,(∀ i,g i x=0)→x∈W) :
    finrank k V≤(∑ i,finrank k (V.map (g i)))+finrank k W:=
  (cut_dim (LinearMap.pi g) (fun x hx he=> h x hx (fun i=> congrFun he i))).trans
    (Nat.add_le_add_right (pi_dim g V) _)
end Aster71.Contact
end
end
section
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Contact
open MvPolynomial Finset Module Koala73.Geometry Koala73.Loom Koala73.Pivot7101
open Layers Raw Census
open scoped Classical Pointwise
local notation "Coord" => Fin 4
variable {k:Type} [Field k] {a b c d e f h i j l m n p q r s t u v w:ℕ}
  {F G H Q R:Form k} {x y:Shape} {α β:k}
local notation "cc" => MvPolynomial.C (σ:=Coord) (R:=Polynomial k)
local notation "xx" => MvPolynomial.X (R:=Polynomial k) (σ:=Coord)
variable {ι:Type} {pin msg:ι→k}
def accepts (pin msg:ι→k) (m:ℕ) (F:Form k):=
  ∀ i,lineX (pin i)^m∣tube (pin i) (msg i) F
def vault (pin msg:ι→k) (m a w l d n:ℕ):=
  physical k a w l d n ⊓ LinearMap.ker (LinearMap.pi fun i=> channel (pin i) (msg i) m)
theorem q22 :
    F∈vault pin msg m a w l d n↔F∈physical k a w l d n∧accepts pin msg m F:=by
  rw [vault,Submodule.mem_inf,LinearMap.mem_ker]
  exact and_congr_right' (show _↔_ from
    ⟨fun he i=> q43.mp (LinearMap.mem_ker.mpr (congrFun he i)),
      fun hx=> funext fun i=> LinearMap.mem_ker.mp (q43.mpr (hx i))⟩)
instance vault_finite:Module.Finite k (vault pin msg m a w l d n):=by
  let h:IsNoetherian k (physical k a w l d n):=isNoetherian_of_isNoetherianRing_of_finite k (physical k a w l d n)
  exact Module.Finite.of_injective (Submodule.inclusion (inf_le_left :
    vault pin msg m a w l d n≤physical k a w l d n))
    (Submodule.inclusion_injective _)
theorem q218 (pin msg:ι→k) (m a w l d:ℕ) :
    vault pin msg m a w l d 0= ⊥:=by
  apply eq_bot_iff.mpr
  intro F hF
  obtain ⟨hp,_⟩:=q22.mp hF
  rw [Submodule.mem_bot]
  by_contra he
  obtain ⟨x,hx⟩:=support_nonempty.mpr he
  exact Nat.not_lt_zero _ (q10.mp hp _ hx).2
theorem q323 [Fintype ι] (pin msg:ι→k) (m a w l d n:ℕ) :
    columns a w l d n≤Fintype.card ι*cost a w l m+finrank k (vault pin msg m a w l d n):=by
  rw [←q49 k]
  refine (simultaneous (P:=fun i=> Image (pin i) m) (V:=physical k a w l d n)
    (W:=vault pin msg m a w l d n) (fun i=> channel (pin i) (msg i) m)
    (fun G hG he=> q22.mpr
      ⟨hG,fun i=> q43.mp (LinearMap.mem_ker.mpr (he i))⟩)).trans ?_
  apply Nat.add_le_add_right
  rw [←card_univ,←smul_eq_mul,←sum_const]
  exact sum_le_sum fun i _ =>
    (Submodule.finrank_mono (show _≤rangeAt (pin i) (msg i) a w l m from Submodule.map_mono phys_le)).trans (q217 ..)
theorem pick [Fintype ι] (pin msg:ι→k)
    (hh:Fintype.card ι*cost a w l m< columns a w l d n) :
    ∃ F∈vault pin msg m a w l d n,F≠0:=by
  by_contra! he
  have hz:vault pin msg m a w l d n= ⊥:=
    eq_bot_iff.mpr fun F hF=> (Submodule.mem_bot _).mpr (he F hF)
  have ht:=q323 pin msg m a w l d n
  rw [hz,finrank_bot,Nat.add_zero] at ht
  exact hh.not_ge ht
end Aster71.Contact
end
end
section
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Contact
open MvPolynomial Finset Module Koala73.Geometry Koala73.Loom Koala73.Pivot7101
open Layers Raw Census
open scoped Classical Pointwise
local notation "Coord" => Fin 4
variable {k:Type} [Field k] {a b c d e f h i j l m n p q r s t u v w:ℕ}
  {F G H Q R:Form k} {x y:Shape} {α β:k}
local notation "cc" => MvPolynomial.C (σ:=Coord) (R:=Polynomial k)
local notation "xx" => MvPolynomial.X (R:=Polynomial k) (σ:=Coord)
open Koala73.Geometry.Halyard71
def loop (f:ℕ→ℕ):ℕ→ℕ
  | 0=> 0
  | n+1=> loop f n+f n
theorem loop_eq (f:ℕ→ℕ) (n:ℕ):loop f n= ∑ x∈range n,f x:=by
  induction n with
  | zero=> simp [loop]
  | succ n ih=> rw [loop,ih,sum_range_succ]
def rows (w l:ℕ) (g:ℕ→ℕ→ℕ→ℕ):=
  loop (fun d=> if d≤l then
    loop (fun c=> loop (fun b=> g b c d) (w-3*d-2*c+1)) ((w-3*d)/2+1) else 0)
    (w/3+1)
theorem rows_eq {g:ℕ→ℕ→ℕ→ℕ} {f:Shape→ℕ}
    (he: ∀ b c d,b+2*c+3*d≤w→d≤l →
      g b c d= ∑ i∈range (a+1-(b+c+d)),f (vec i b c d)) :
    rows w l g= ∑ x∈entries a w l,f x:=by
  rw [entries,sum_filter,sum_subtype _ (p:=fun x=> x∈flat.region a w)
    (fun _=> Set.mem_toFinset)]
  rw [q452 (standardS q4) (standardT q4) (by decide) a w (fun x=> if x 3≤l then f x else 0)]
  simp only [rows,loop_eq,weights,one_mul]
  refine sum_congr rfl fun d hd=> ?_
  rw [mem_range] at hd
  split
  · rename_i hh
    refine sum_congr rfl fun c hc=> sum_congr rfl fun b hb=> ?_
    rw [mem_range] at hc hb
    rw [he _ _ _ (by omega) hh,show b+c+d=d+c+b by omega]
    refine sum_congr rfl fun i _=> ?_
    rw [ite_eq_left (show vec i b c d 3≤l from hh)]
  rename_i hh
  symm
  refine sum_eq_zero fun c _=> sum_eq_zero fun b _=> sum_eq_zero fun i _=> ?_
  exact ite_eq_right (show ¬vec i b c d 3≤l from hh)
end Aster71.Contact
end
end
section
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Biv
open Finset
open scoped Classical
variable {a b c d e f g h i j l m n p q r s t u v w:ℕ}
open Contact Koala73.Pivot7101
def stack (w:ℕ):=(range (w/3+1)).sigma fun d =>
  (range ((w-3*d)/2+1)).sigma fun c=> range (w-3*d-2*c+1)
theorem q500 (w:ℕ) (f:ℕ→ℕ→ℕ→ℕ) :
    Contact.rows w w f =
      ∑ x∈stack w,f x.2.2 x.2.1 x.1:=by
  simp only [stack,sum_sigma,Contact.rows,loop_eq]
  refine sum_congr rfl fun d hd=> ?_
  rw [mem_range] at hd
  rw [ite_eq_left (by omega)]
theorem q320 (w:ℕ) (f:ℕ→ℕ→ℕ→ℕ) (F:Cell→ℤ)
    (h: ∀ b c d s,b+2*c+3*d+s=w→(f b c d:ℤ)=F (b,c,d,s)) :
    (Contact.rows w w f:ℤ)= ∑ x∈sheets w,F x:=by
  rw [q500,Nat.cast_sum]
  symm
  refine sum_nbij' (fun x=> ⟨x.2.2.1,x.2.1,x.1⟩)
    (fun x=> (x.2.2,x.2.1,x.1,w-(x.2.2+2*x.2.1+3*x.1))) ?_ ?_ ?_ ?_ ?_
  · rintro ⟨b,c,d,s⟩ hx
    rw [q29] at hx
    simp only [stack,mem_sigma,mem_range]
    omega
  · rintro ⟨d,c,b⟩ hx
    simp only [stack,mem_sigma,mem_range] at hx
    rw [q29]
    change b+2*c+3*d+(w-(b+2*c+3*d))=w
    omega
  · rintro ⟨b,c,d,s⟩ hx
    rw [q29] at hx
    simp only [Prod.mk.injEq,true_and]
    omega
  · rintro ⟨d,c,b⟩ _
    rfl
  rintro ⟨b,c,d,s⟩ hx
  exact (h b c d s (q29.mp hx)).symm
theorem q497 (ha:w≤a) (m:ℕ) :
    (cost a w w m:ℤ)=pick w m mainCap - pick w (w+m-a) tailCap:=by
  rw [←fee_eq ha]
  let f b c d:= ∑ i∈range (a+1-(b+c+d)),Tickets.fee w w m i b c d
  have he:Contact.rows w w f=cost a w w m:=by
    refine rows_eq fun _ _ _ _ _=> rfl
  rw [←he]
  refine q320 _ _ _ fun b c d s hx=> ?_
  simp only [f,charge,Nat.cast_sum,Tickets.fee,Tickets.unbounded (by omega:b+2*c+3*d≤w),
    discount,gap,show w-(b+2*c+3*d)=s by omega]
end Aster71.Biv
end
end
section
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Biv
open Finset
open scoped Classical
variable {a b c d e f g h i j l m n p q r s t u v w:ℕ}
def asNat (x:Note):=x.1-x.2
theorem q495 {x:Note} (h:tone x=(n:ℤ)):asNat x=n:=by
  unfold asNat
  unfold tone at h
  omega
def costFast (a w m:ℕ):=
  let m1:=evalMain m w
  let t1:=evalTail w (Nat.sub (Nat.add w m) a)
  Nat.sub (Nat.add m1.1 t1.2) (Nat.add m1.2 t1.1)
theorem cost_fast (ha:w≤a) (m:ℕ) :
    Contact.cost a w w m=costFast a w m:=by
  have hg:pick w m mainCap=tone (report 4 mainNet m w):=
    Frame.read q660 q659 m w
  have hy:pick w (w+m-a) tailCap=tone (report 6 tailNet w (w+m-a)):=
    Frame.read q685 q684 w (w+m-a)
  have hdef:costFast a w m=asNat (blend (evalMain m w) (invert (evalTail w (w+m-a)))):=rfl
  rw [hdef]
  symm
  apply q495
  rw [tone_blend,tone_invert,q829,q830,q497 ha,hg,hy,sub_eq_add_neg]
theorem reserve_cost:Contact.cost 144500 63000 63000 107530=23712371000258606425945:=by
  rewrite [cost_fast (by decide)]
  decide +kernel
end Aster71.Biv
end
end
section
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Biv
open Finset
open scoped Classical
variable {a b c d e f g h i j l m n p q r s t u v w:ℕ}
open Contact Koala73.Geometry.Halyard71
theorem q89 {x:Cell} (hx:x∈sheets w):prefixDegree x≤w:=by
  rcases x with ⟨b,c,d,s⟩
  rw [q29] at hx
  change b+c+d≤w
  omega
theorem q214 (a w:ℕ) (f:Shape→ℕ) (F:Cell→ℕ)
    (h: ∀ b c d s,b+2*c+3*d+s=w →
      ∑ i∈range (a+1-(b+c+d)),f (vec i b c d)=F (b,c,d,s)) :
    ∑ x∈Contact.entries a w w,f x= ∑ x∈sheets w,F x:=by
  let g b c d:= ∑ i∈range (a+1-(b+c+d)),f (vec i b c d)
  have he:Contact.rows w w g= ∑ x∈Contact.entries a w w,f x:=rows_eq fun _ _ _ _ _=> rfl
  rw [←he]
  apply Nat.cast_injective (R:=ℤ)
  rw [Nat.cast_sum]
  exact q320 _ _ (fun x=> (F x:ℤ)) fun b c d s hx=> congrArg Nat.cast (h b c d s hx)
def sizeBox (a w:ℕ):=(Contact.entries a w w).card
def degBox (a w:ℕ):= ∑ x∈Contact.entries a w w,x.degree
def derBox (a w:ℕ):= ∑ x∈Contact.entries a w w,(x 1+x 2+x 3)
def poleBox (a w:ℕ):= ∑ x∈sheets w,(a-prefixDegree x+2).choose 3
theorem q215 (a w:ℕ) :
    sizeBox a w= ∑ x∈sheets w,(a+1-prefixDegree x):=by
  have hh:sizeBox a w=∑ _∈Contact.entries a w w,(1:ℕ):=by simp [sizeBox]
  rw [hh]
  refine q214 _ _ _ _ fun b c d s _=> ?_
  rw [sum_const,card_range,smul_eq_mul,mul_one]
  rfl
theorem q316 (a w:ℕ) :
    degBox a w= ∑ x∈sheets w,∑ i∈range (a+1-prefixDegree x),(i+prefixDegree x):=by
  refine q214 _ _ _ _ fun b c d s _=> ?_
  refine sum_congr rfl fun i _=> ?_
  rw [deg_eq]
  change i+b+c+d=i+(b+c+d)
  omega
theorem q317 (a w:ℕ) :
    derBox a w= ∑ x∈sheets w,(a+1-prefixDegree x)*prefixDegree x:=by
  refine q214 _ _ _ _ fun b c d s _=> ?_
  change ∑ _∈range (a+1-(b+c+d)),(b+c+d)=(a+1-(b+c+d))*(b+c+d)
  rw [sum_const,card_range,smul_eq_mul]
end Aster71.Biv
end
end
section
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Biv
open Finset
open scoped Classical
variable {a b c d e f g h i j l m n p q r s t u v w:ℕ}
theorem q498 (hp:p≤a) :
    2*(∑ i∈range (a+1-p),(i+p))+p^2=a*(a+1)+p:=by
  obtain ⟨k,rfl⟩:=Nat.exists_eq_add_of_le hp
  rw [show p+k+1-p=k+1 by omega,sum_add_distrib,sum_const,card_range,smul_eq_mul,
    Nat.mul_add 2,mul_comm 2 (∑ i∈range (k+1),i),sum_range_id_mul_two,Nat.add_sub_cancel]
  ring
theorem q496 (k:ℕ):6*(k+2).choose 3=k*(k+1)*(k+2):=by
  have hh:=Nat.descFactorial_eq_factorial_mul_choose (k+2) 3
  rw [show Nat.factorial 3=6 from rfl] at hh
  rw [←hh,Nat.descFactorial_succ,Nat.descFactorial_succ,Nat.descFactorial_succ,
    Nat.descFactorial_zero,show k+2-2=k by omega,show k+2-1=k+1 by omega,Nat.sub_zero]
  ring
theorem q499 (hp:p≤a) :
    6*(a-p+2).choose 3+(3*a^2+6*a+2)*p+p^3=a*(a+1)*(a+2)+(3*a+3)*p^2:=by
  obtain ⟨k,rfl⟩:=Nat.exists_eq_add_of_le hp
  rw [Nat.add_sub_cancel_left,q496]
  ring
def massFast (a w:ℕ):=(a+1)*momentN 0 w-momentN 1 w
def degFast (a w:ℕ):=(a*(a+1)*momentN 0 w+momentN 1 w-momentN 2 w)/2
def derFast (a w:ℕ):=(a+1)*momentN 1 w-momentN 2 w
def poleFast (a w:ℕ):=
  (a*(a+1)*(a+2)*momentN 0 w+(3*a+3)*momentN 2 w -
    ((3*a^2+6*a+2)*momentN 1 w+momentN 3 w))/6
theorem q63 (ha:w≤a):sizeBox a w=massFast a w:=by
  have he:sizeBox a w+momentN 1 w=(a+1)*momentN 0 w:=by
    rw [q215,←q21 (by decide),←q21 (by decide),mul_sum,←sum_add_distrib]
    refine sum_congr rfl fun x hx=> ?_
    have:=(q89 hx).trans ha
    rw [pow_one,pow_zero,mul_one]
    omega
  rw [massFast,←he,Nat.add_sub_cancel]
theorem q116 (ha:w≤a):degBox a w=degFast a w:=by
  have he:2*degBox a w+momentN 2 w=a*(a+1)*momentN 0 w+momentN 1 w:=by
    rw [q316,←q21 (by decide),←q21 (by decide),←q21 (by decide),
      mul_sum,mul_sum,←sum_add_distrib,←sum_add_distrib]
    refine sum_congr rfl fun x hx=> ?_
    rw [pow_zero,mul_one,pow_one]
    exact q498 ((q89 hx).trans ha)
  rw [degFast,←he,Nat.add_sub_cancel,Nat.mul_div_cancel_left _ (by decide)]
end Aster71.Biv
end
end
section
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Biv
open Finset
open scoped Classical
variable {a b c d e f g h i j l m n p q r s t u v w:ℕ}
theorem q213 (ha:w≤a):derBox a w=derFast a w:=by
  have he:derBox a w+momentN 2 w=(a+1)*momentN 1 w:=by
    rw [q317,←q21 (by decide),←q21 (by decide),mul_sum,←sum_add_distrib]
    refine sum_congr rfl fun x hx=> ?_
    have:=(q89 hx).trans ha
    rw [pow_one,sq,←add_mul,Nat.sub_add_cancel (by omega)]
  rw [derFast,←he,Nat.add_sub_cancel]
theorem q117 (ha:w≤a):poleBox a w=poleFast a w:=by
  have he:6*poleBox a w+((3*a^2+6*a+2)*momentN 1 w+momentN 3 w)=
      a*(a+1)*(a+2)*momentN 0 w+(3*a+3)*momentN 2 w:=by
    simp only [poleBox,←q21 (by decide:0≤3),←q21 (by decide:1≤3),
      ←q21 (by decide:2≤3),←q21 (by decide:3≤3),mul_sum,←sum_add_distrib,
      pow_zero,mul_one,pow_one]
    refine sum_congr rfl fun x hx=> ?_
    rw [←add_assoc,q499 ((q89 hx).trans ha)]
  rw [poleFast,←he,Nat.add_sub_cancel,Nat.mul_div_cancel_left _ (by decide)]
theorem q319 (a w d n:ℕ) :
    n*sizeBox a w≤Contact.columns a w w d n+d*degBox a w:=by
  rw [sizeBox,mul_comm,←smul_eq_mul,←sum_const,Contact.columns,degBox,mul_sum,←sum_add_distrib]
  exact sum_le_sum fun x _=> by omega
theorem q318 (hn:d*a≤n) (w:ℕ) :
    n*sizeBox a w=Contact.columns a w w d n+d*degBox a w:=by
  rw [sizeBox,mul_comm,←smul_eq_mul,←sum_const,Contact.columns,degBox,mul_sum,←sum_add_distrib]
  exact sum_congr rfl fun x hx =>
    (Nat.sub_add_cancel ((Nat.mul_le_mul_left d (Contact.entry.mp hx).1).trans hn)).symm
theorem linear_fast (ha:w≤a) (hn:d*a≤n) :
    Contact.columns a w w d n=n*massFast a w-d*degFast a w:=by
  rw [←q63 ha,←q116 ha,q318 hn,Nat.add_sub_cancel]
end Aster71.Biv
end
end
section
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Banner
open Finset Module
open scoped Classical
variable {k:Type} [Field k] {a b c d e f g h i j l m n p q r s t u v w:ℕ}
variable {R:Type} [CommRing R] [Algebra k R] {V W:Submodule k R} {P Q:Polynomial R}
def collect (l:ℕ) (V:Submodule k R):(Fin (l+1)→V) →ₗ[k] Polynomial R where
  toFun f:=Polynomial.ofFn (l+1) fun i=> (f i).val
  map_add' f g:=by
    change Polynomial.ofFn (l+1) ((fun i=> (f i).val)+(fun i=> (g i).val))=_
    rw [map_add]
  map_smul' c f:=by
    change Polynomial.ofFn (l+1) (c • (fun i=> (f i).val))=_
    rw [LinearMap.map_smul_of_tower]
    rfl
def palette (l:ℕ) (V:Submodule k R):Submodule k (Polynomial R):=
  LinearMap.range (collect l V)
theorem q8 :
    P∈palette l V↔P.natDegree≤l∧∀ i,P.coeff i∈V:=by
  constructor
  · rintro ⟨x,rfl⟩
    change (Polynomial.ofFn (l+1) (fun i=> (x i).val)).natDegree≤l∧_
    refine ⟨Nat.le_of_lt_succ (Polynomial.ofFn_natDegree_lt (by omega) _),fun i=> ?_⟩
    change (Polynomial.ofFn (l+1) (fun i=> (x i).val)).coeff i∈V
    rcases lt_or_ge i (l+1) with hi|hi
    · rw [Polynomial.ofFn_coeff_eq_val_of_lt _ hi]
      exact (x _).property
    rw [Polynomial.ofFn_coeff_eq_zero_of_ge _ hi]
    exact V.zero_mem
  rintro ⟨hd,h⟩
  refine ⟨fun i=> ⟨P.coeff i.val,h _⟩,?_⟩
  exact Polynomial.ofFn_comp_toFn_eq_id_of_natDegree_lt (n:=l+1) (Nat.lt_succ_of_le hd)
theorem palette_mono (hl:l≤m) (hv:V≤W):palette l V≤palette m W:=by
  intro P hP
  obtain ⟨hd,h⟩:=q8.mp hP
  exact q8.mpr ⟨hd.trans hl,fun i=> hv (h i)⟩
instance palette_finite [Module.Finite k V]:Module.Finite k (palette l V):=by
  unfold palette
  infer_instance
end Aster71.Banner
end
end
section
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Banner
open Finset Module
open scoped Classical
variable {k:Type} [Field k] {a b c d e f g h i j l m n p q r s t u v w:ℕ}
open Contact Biv
local notation "Coord" => Fin 4
abbrev Labels (k:Type) [Field k]:=Polynomial (Form k)
variable {F G H R:Form k} {P Q S:Labels k} {D:Polynomial k}
local notation "cc" => MvPolynomial.C (σ:=Coord) (R:=Polynomial k)
local notation "xx" => MvPolynomial.X (R:=Polynomial k) (σ:=Coord)
local notation "LC" => Polynomial.C (R:=Form k)
local notation "LV" => (Polynomial.X : Labels k)
def rack (k:Type) [Field k] (l a w:ℕ):=
  palette l (box k a w w)
def slab (k:Type) [Field k] (l a w h:ℕ):=
  palette l (physical k a w w 0 h)
def physically (k:Type) [Field k] (l a w d n:ℕ):=
  palette l (physical k a w w d n)
instance finite_phys:Module.Finite k (physically k l a w d n):=by
  unfold physically
  infer_instance
instance finite_slab:Module.Finite k (slab k l a w h):=finite_phys
end Aster71.Banner
end
end
section
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Banner
open Finset Module
open scoped Classical
variable {k:Type} [Field k] {a b c d e f g h i j l m n p q r s t u v w:ℕ}
variable {R:Type} [CommRing R] {P Q x y u v:Polynomial R}
local notation "CV" => Polynomial.C (R:=R)
local notation "XV" => (Polynomial.X : Polynomial R)
end Aster71.Banner
end
end
section
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Banner
open Finset Module
open scoped Classical
variable {k:Type} [Field k] {a b c d e f g h i j l m n p q r s t u v w:ℕ}
variable {R:Type} [CommRing R] {P Q x y u v:Polynomial R}
local notation "CV" => Polynomial.C (R:=R)
local notation "XV" => (Polynomial.X : Polynomial R)
end Aster71.Banner
end
end
section
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Contact
open MvPolynomial Finset Module Koala73.Geometry Koala73.Loom Koala73.Pivot7101
open Layers Raw Census
open scoped Classical Pointwise
local notation "Coord" => Fin 4
variable {k:Type} [Field k] {a b c d e f h i j l m n p q r s t u v w:ℕ}
  {F G H Q R:Form k} {x y:Shape} {α β:k}
local notation "cc" => MvPolynomial.C (σ:=Coord) (R:=Polynomial k)
local notation "xx" => MvPolynomial.X (R:=Polynomial k) (σ:=Coord)
def Stable (f:Form k →ₐ[Polynomial k] Form k):=
  ∀ i:Coord,f (xx i)∈box k 1 i.val i.val
theorem q64:F∈box k a w w ↔
    WeightCap (fun _=> 1) a F∧WeightCap Fin.val w F:=by
  rw [mem_box]
  constructor
  · intro h
    refine ⟨fun x hx=> ?_,fun x hx=> (entry.mp (h _ hx)).2.1⟩
    rw [←Finsupp.degree_eq_weight_one]
    exact (entry.mp (h _ hx)).1
  intro h x hx
  have hi:ord x≤w:=h.2 x hx
  exact entry.mpr ⟨by rw [Finsupp.degree_eq_weight_one];exact h.1 x hx,hi,
    by rw [ord_eq] at hi;omega⟩
theorem var_box (i:Coord):(xx i:Form k)∈box k 1 i.val i.val:=
  q64.mpr ⟨WeightCap.var _,WeightCap.var _⟩
theorem q90 (P:Polynomial k):cc P∈box k a w w:=
  q64.mpr ⟨(WeightCap.const _).mono (Nat.zero_le _),(WeightCap.const _).mono (Nat.zero_le _)⟩
theorem mul_box (hf:F∈box k a w w) (hg:G∈box k b u u) :
    F*G∈box k (a+b) (w+u) (w+u):=by
  rw [q64] at hf hg ⊢
  exact ⟨hf.1.mul hg.1,hf.2.mul hg.2⟩
theorem q65 (P:Polynomial k) (hf:F∈box k a w w) :
    cc P*F∈box k a w w:=by
  rw [q64] at hf ⊢
  exact ⟨hf.1.scal _,hf.2.scal _⟩
theorem Stable.in_box {f:Form k →ₐ[Polynomial k] Form k}
    (hf:Stable f) (hF:F∈box k a w w):f F∈box k a w w:=by
  rw [q64] at hF ⊢
  constructor
  · refine hF.1.substitute f.toRingHom (fun c=> ?_) (fun i=> (q64.mp (hf i)).1)
    exact (show f (cc c)=cc c from algHom_C ..).symm ▸ WeightCap.const c
  refine hF.2.substitute f.toRingHom (fun c=> ?_) (fun i=> (q64.mp (hf i)).2)
  exact (show f (cc c)=cc c from algHom_C ..).symm ▸ WeightCap.const c
end Aster71.Contact
end
end
end
end
section
set_option autoImplicit false
section
namespace Aster71.Trim
open Finset
open scoped Classical
variable {N a b c d i j k m n p r s t v w x y z:ℕ}
def series (p N:ℕ) (f:ℕ→ℕ) (x:ℕ):ℕ:=
  ∑ i∈range N,f (x-p*i)
theorem series_zero {f:ℕ→ℕ} (h:f 0=0) (p N:ℕ) :
    series p N f 0=0:=by
  simp [series,h]
theorem q66 {f:ℕ→ℕ} (hz:f 0=0)
    (hb: ∀ x,c*f x≤(x+s)^n)
    (hd: ∀ t,t^(n+1)+((n+1)*p)*t^n≤(t+p)^(n+1)) (N x:ℕ) :
    (((n+1)*p)*c)*series p N f x≤(x+s+p)^(n+1):=by
  induction N generalizing x with
  | zero=> simp [series]
  | succ N ih =>
    have hh:series p (N+1) f x=series p N f (x-p)+f x:=by
      unfold series
      rw [sum_range_succ']
      simp only [Nat.mul_succ,Nat.mul_zero,Nat.sub_zero]
      refine congrArg (·+f x) (sum_congr rfl fun i _=> ?_)
      rw [Nat.add_comm (p*i),Nat.sub_sub]
    have he:(((n+1)*p)*c)*series p N f (x-p)≤(x+s)^(n+1):=by
      by_cases h:p≤x
      · simpa only [show x-p+s+p=x+s by omega] using ih (x-p)
      · rw [Nat.sub_eq_zero_of_le (by omega:x≤p),series_zero hz,mul_zero]
        exact Nat.zero_le _
    rw [hh,Nat.mul_add,Nat.mul_assoc _ c (f x)]
    exact (Nat.add_le_add he (Nat.mul_le_mul_left _ (hb x))).trans (hd (x+s))
def correction (R k x:ℕ):ℕ:=
  ∑ e∈range (k+1),∑ r∈range (R+1),∑ y∈range (R+1),
    ∑ z∈range (R+1),
      let u:=R-(3*r+2*y+2*z)
      let h:=x-(2*e+4*r+3*y+z)
      if 3*r+2*y+2*z≤R then h+(if 0< u then h-2*u else 0) else 0
theorem q1018 (n k x:ℕ) :
    2880*series 2 k (series 4 n (series 3 n (series 1 n id))) x≤(x+10)^5:=by
  have h₁ (x:ℕ):2*series 1 n id x≤(x+1)^2:=by
    simpa using q66 (p:=1) (n:=1) (s:=0) (c:=1) (f:=id) rfl
      (fun _=> by simp) (fun t=> by ring_nf; omega) n x
  have h₂ (x:ℕ):18*series 3 n (series 1 n id) x≤(x+4)^3:=by
    simpa only [Nat.add_assoc] using q66 (p:=3) (series_zero rfl 1 n) h₁
      (fun t=> by ring_nf; omega) n x
  have h₃ (x:ℕ):288*series 4 n (series 3 n (series 1 n id)) x≤(x+8)^4:=by
    simpa only [Nat.add_assoc] using q66 (p:=4) (series_zero (series_zero rfl 1 n) 3 n) h₂
      (fun t=> by ring_nf; omega) n x
  simpa only [Nat.add_assoc] using q66 (p:=2)
    (series_zero (series_zero (series_zero rfl 1 n) 3 n) 4 n) h₃
    (fun t=> by ring_nf; omega) k x
def error (x:ℕ):=(x+10)^5/1440
theorem q509 (R k x:ℕ):correction R k x≤error x:=by
  have h:correction R k x ≤
      2*series 2 (k+1) (series 4 (R+1) (series 3 (R+1) (series 1 (R+1) id))) x:=by
    simp only [series,correction,mul_sum,id_eq,one_mul]
    refine sum_le_sum fun e _=> sum_le_sum fun r _ =>
      sum_le_sum fun y _=> sum_le_sum fun z _=> ?_
    split_ifs <;> omega
  rw [error,Nat.le_div_iff_mul_le (by decide),Nat.mul_comm]
  have:=q1018 (R+1) (k+1) x
  omega
end Aster71.Trim
end
section
set_option autoImplicit false
namespace Aster71.Trim
open Finset Tickets Biv
open scoped Classical
variable {a b c d e h i j k l m n p q r s t u v w x y z:ℕ}
def cut (b c s e:ℕ):=Tickets.limit b c s e
def raw (b c s:ℕ):=min (3*s) (min (s+b+c) ((6*s+3*b)/4))
def first (v u m a n j:ℕ):=
  if v< j∧j≤u then m+1-j-(j+2)/3 - (m+n-j-a) else 0
def extra (v e w:ℕ):ℕ:=
  ∑ i∈range (w+1),∑ j∈range (w+1),
    if j≤v∧2*i+e< j∧j≤3*i then 1 else 0
theorem q326 {N A B:ℕ} (hb:B≤N) :
    (∑ i∈range N,if A≤ i∧i< B then 1 else 0)=B-A:=by
  rw [←sum_filter]
  have h:(range N).filter (fun i=> A≤ i∧i< B)=Ico A B:=by
    ext i
    rw [mem_filter,mem_range,mem_Ico]
    omega
  rw [h]
  simp
theorem q1002 (hu:u≤w) (hv:v≤u) (e i m:ℕ) :
    m - (i+min (min (3*i) (2*i+e)) v) =
    m - (i+min (3*i) u) +
      (∑ j∈range (w+1),if v< j∧j≤u∧j≤3*i∧j+i≤m then 1 else 0) +
      (∑ j∈range (w+1),if j≤v∧2*i+e< j∧j≤3*i∧j+i≤m then 1 else 0):=by
  have h₁:=q326 (N:=w+1) (A:=v+1)
    (B:=min u (min (3*i) (m-i))+1) (by omega)
  have h₂:=q326 (N:=w+1) (A:=2*i+e+1)
    (B:=min v (min (3*i) (m-i))+1) (by omega)
  have t₁ (j:ℕ):(v< j∧j≤u∧j≤3*i∧j+i≤m) ↔
      v+1≤j∧j< min u (min (3*i) (m-i))+1:=by omega
  have t₂ (j:ℕ):(j≤v∧2*i+e< j∧j≤3*i∧j+i≤m) ↔
      2*i+e+1≤j∧j< min v (min (3*i) (m-i))+1:=by omega
  simp only [t₁,t₂,h₁,h₂]
  omega
theorem q1005 (hn:n≤w) (ha:2*w≤a) (hm:4*w≤3*m)
    (hu:u≤w) (v j:ℕ) :
    (∑ i∈range (a+1-n),if v< j∧j≤u∧j≤3*i∧j+i≤m then 1 else 0) =
    first v u m a n j:=by
  by_cases h:v< j∧j≤u
  · have hu':=q326 (N:=a+1-n) (A:=(j+2)/3) (B:=min (a+1-n) (m+1-j))
      (by omega)
    have hi:(∑ i∈range (a+1-n),if v< j∧j≤u∧j≤3*i∧j+i≤m then 1 else 0) =
        min (a+1-n) (m+1-j) - (j+2)/3:=by
      rw [←hu']
      refine sum_congr rfl fun i ih=> ?_
      rw [mem_range] at ih
      split_ifs <;> omega
    rw [hi,first,ite_eq_left h]
    omega
  · rw [first,ite_eq_right h]
    refine sum_eq_zero fun i _=> ?_
    split <;> omega
theorem q1008 (hn:n≤w) (ha:2*w≤a) (hm:3*v≤2*m+e)
    (hv:v≤w) :
    (∑ i∈range (a+1-n),∑ j∈range (w+1),
      if j≤v∧2*i+e< j∧j≤3*i∧j+i≤m then 1 else 0)=extra v e w:=by
  unfold extra
  have hx:range (w+1)⊆range (a+1-n):=range_mono (by omega)
  rw [←sum_subset hx]
  · refine sum_congr rfl fun i _=> sum_congr rfl fun j _=> ?_
    split_ifs <;> omega
  · intro i _ hi
    rw [mem_range] at hi
    refine sum_eq_zero fun j _=> ?_
    split <;> omega
theorem row (hW:b+2*c+3*d+s=w) (ha:2*w≤a)
    (hm:4*w≤3*m) (ht:3*w≤2*m+k) (hk:d≤k) :
    (∑ i∈range (a+1-(b+c+d)),Tickets.fee w k m i b c d) =
    (∑ i∈range (a+1-(b+c+d)),Tickets.fee w w m i b c d) +
    (∑ j∈range (w+1),first (cut b c s (k-d)) (raw b c s) m a (b+c+d) j) +
    extra (cut b c s (k-d)) (k-d) w:=by
  have hu:raw b c s≤w:=by unfold raw; omega
  have hv:cut b c s (k-d)≤raw b c s:=by unfold cut raw Tickets.limit; omega
  have hw:3*cut b c s (k-d)≤2*m+(k-d):=by unfold cut Tickets.limit; omega
  have hn:b+c+d≤w:=by omega
  have h (i:ℕ):Tickets.fee w k m i b c d =
      Tickets.fee w w m i b c d +
      (∑ j∈range (w+1),if cut b c s (k-d)<j∧j≤raw b c s∧j≤3*i∧j+i≤m then 1 else 0) +
      (∑ j∈range (w+1),if j≤cut b c s (k-d)∧2*i+(k-d)<j∧j≤3*i∧j+i≤m then 1 else 0):=by
    rw [Tickets.fee,Tickets.fee,Tickets.unbounded (show b+2*c+3*d≤w by omega)]
    unfold Tickets.saved Tickets.gain
    simp only [Koala73.Pivot7101.gap,show w-(b+2*c+3*d)=s by omega]
    exact q1002 hu hv (k-d) i m
  simp_rw [h]
  rw [sum_add_distrib,sum_add_distrib,q1008 hn ha hw (hv.trans hu)]
  congr 1
  congr 1
  rw [sum_comm]
  exact sum_congr rfl fun _ _=> q1005 hn ha hm hu _ _
end Aster71.Trim
end
section
set_option autoImplicit false
namespace Aster71.Trim
open Finset Tickets Biv
open scoped Classical
variable {a b c d e h i j k l m n p q r s t u v w x y z:ℕ}
def cells (R:ℕ):=face R 0 3 2 2 1
theorem q14 {R:ℕ}:(r,y,z,u)∈cells R↔3*r+2*y+2*z+u=R:=by
  rw [cells,q98 (by decide) (by decide) (by decide) (by decide)]
  simp [high]
def hit (W e:ℕ):=(cube W).filter fun x=> x.1+2*x.2.1+x.2.2.1=W ∧
  cut x.1 x.2.1 x.2.2.1 e< x.2.2.2∧x.2.2.2≤raw x.1 x.2.1 x.2.2.1
theorem hit_mem:(b,c,s,j)∈hit w e ↔
    b+2*c+s=w∧cut b c s e< j∧j≤raw b c s:=by
  simp only [hit,mem_filter,cube,mem_product,mem_range]
  unfold raw
  omega
def pos (R:ℕ):=(cells R).filter fun x=> 0<x.2.2.2
def front (W e:ℕ):=(hit W e).filter fun x=> x.2.2.2≤x.2.2.1+x.1
def back (W e:ℕ):=(hit W e).filter fun x=> x.2.2.2>x.2.2.1+x.1
def left (e:ℕ):Cell→Cell
 | (r,y,z,u) =>
    let n:=e+1+r
    (2*n+y+u,z,n+y,3*n+2*y)
def peel (e:ℕ):Cell→Cell
 | (b,c,s,j)=> (j-2*s-1-e,3*s-j,c,b+s-j)
def right (e:ℕ):Cell→Cell
 | (r,y,z,u) =>
    let n:=e+1+r
    (2*(n-u)+y,min n u+z,n+u+y,3*n+2*y+(u-n))
def strip (e:ℕ):Cell→Cell
 | (b,c,s,j) =>
    let q:=j-s-b
    let n:=max q (3*j-4*s-2*b)
    (n-1-e,b-2*(n-q),c-q,max q (2*s-j))
theorem q514:(b,c,s,j)∈front w e↔b+2*c+s=w ∧
    j≤s+b∧2*s+e<j∧j≤3*s:=by
  rw [front,mem_filter,hit_mem]
  unfold raw cut Tickets.limit
  dsimp only
  omega
theorem q325:(b,c,s,j)∈back w e↔b+2*c+s=w∧s+b<j ∧
    j≤s+b+c∧4*j≤6*s+3*b∧(s+b+e<j∨4*s+2*b+e<3*j):=by
  rw [back,mem_filter,hit_mem]
  unfold raw cut Tickets.limit
  dsimp only
  omega
theorem q533 (hx:(r,y,z,u)∈cells w) (e:ℕ) :
    left e (r,y,z,u)∈front (3*e+w+3) e:=by
  rw [q14] at hx
  simp only [left,q514]
  omega
theorem q534 (hx:(b,c,s,j)∈front (3*e+w+3) e) :
    peel e (b,c,s,j)∈cells w∧left e (peel e (b,c,s,j))=(b,c,s,j):=by
  rw [q514] at hx
  simp only [left,peel,q14,Prod.mk.injEq,true_and]
  omega
theorem q328 (hu:e+1+r≤u) :
    right e (r,y,z,u)=(y,e+1+r+z,e+1+r+u+y,2*(e+1+r)+2*y+u):=by
  simp only [right,Prod.mk.injEq,true_and]; omega
theorem q329 (hu:u≤e+1+r) :
    right e (r,y,z,u)=(2*(e+1+r-u)+y,u+z,e+1+r+u+y,3*(e+1+r)+2*y):=by
  simp only [right,Prod.mk.injEq,true_and]; omega
theorem q535 (hx:(r,y,z,u)∈pos w) (e:ℕ) :
    right e (r,y,z,u)∈back (3*e+w+3) e:=by
  simp only [pos,mem_filter,q14] at hx
  rcases le_total (e+1+r) u with h|h
  · rw [q328 h,q325]; omega
  · rw [q329 h,q325]; omega
theorem q536 (hx:(b,c,s,j)∈back (3*e+w+3) e) :
    strip e (b,c,s,j)∈pos w∧right e (strip e (b,c,s,j))=(b,c,s,j):=by
  rw [q325] at hx
  by_cases ht:2*j≤3*s+b
  · have hr:strip e (b,c,s,j)=(j-s-b-1-e,b,c-(j-s-b),2*s-j):=by
      simp only [strip,Prod.mk.injEq,true_and]
      rw [max_eq_left (show 3*j-4*s-2*b≤j-s-b by omega)]
      omega
    rw [hr,q328 (by omega)]
    simp only [pos,mem_filter,q14,Prod.mk.injEq,true_and]
    omega
  · have hr:strip e (b,c,s,j)=(3*j-4*s-2*b-1-e,6*s+3*b-4*j,c-(j-s-b),j-s-b):=by
      simp only [strip,Prod.mk.injEq,true_and]
      rw [max_eq_right (show j-s-b≤3*j-4*s-2*b by omega)]
      omega
    rw [hr,q329 (by omega)]
    simp only [pos,mem_filter,q14,Prod.mk.injEq]
    omega
theorem retract (e r y z u:ℕ):strip e (right e (r,y,z,u))=(r,y,z,u):=by
  rcases le_total (e+1+r) u with h|h
  · rw [q328 h]
    simp only [strip,Prod.mk.injEq]
    omega
  · rw [q329 h]
    simp only [strip,Prod.mk.injEq]
    omega
theorem q1021 (w e:ℕ) (f:Cell→ℤ) :
    ∑ x∈hit (3*e+w+3) e,f x =
      (∑ x∈cells w,f (left e x))+ ∑ x∈pos w,f (right e x):=by
  let A:=hit (3*e+w+3) e
  have he:(∑ x∈front (3*e+w+3) e,f x)+ ∑ x∈back (3*e+w+3) e,f x =
      ∑ x∈A,f x:=by
    simpa only [front,back,not_le] using
      sum_filter_add_sum_filter_not A (fun x=> x.2.2.2≤x.2.2.1+x.1) f
  rw [←he]
  apply congrArg₂ (·+ ·)
  · symm
    refine sum_nbij' (left e) (peel e) ?_ ?_ ?_ ?_ (fun _ _=> rfl)
    · rintro ⟨i,j,h,l⟩ hi
      exact q533 hi _
    · rintro ⟨i,j,h,l⟩ hi
      exact (q534 hi).1
    · rintro ⟨i,j,h,l⟩ _
      simp only [left,peel,Prod.mk.injEq,true_and]
      omega
    · rintro ⟨i,j,h,l⟩ hi
      exact (q534 hi).2
  · symm
    refine sum_nbij' (right e) (strip e) ?_ ?_ ?_ ?_ (fun _ _=> rfl)
    · rintro ⟨i,j,h,l⟩ hi
      exact q535 hi _
    · rintro ⟨i,j,h,l⟩ hi
      exact (q536 hi).1
    · rintro ⟨i,j,h,l⟩ _
      exact retract e i j h l
    · rintro ⟨i,j,h,l⟩ hi
      exact (q536 hi).2
end Aster71.Trim
end
section
set_option autoImplicit false
namespace Aster71.Trim
open Finset Biv
open scoped Classical
variable {b c d e i j k m n r s t u w x y z:ℕ}
abbrev Line:=ℕ × ℕ × ℕ
abbrev Tick:=Line × ℕ × ℕ
abbrev Dot:=Cell × ℕ
def lines (w:ℕ):Finset Line:=
  let a:=range (w+1)
  (a ×ˢ a ×ˢ a).filter fun x=> x.1+2*x.2.1+x.2.2=w
theorem q44:(b,c,s)∈lines w↔b+2*c+s=w:=by
  simp only [lines,mem_filter,mem_product,mem_range]; omega
def ticks (w e:ℕ):Finset Tick:=
  let a:=range (w+1)
  (lines w ×ˢ a ×ˢ a).filter fun t =>
    t.2.2≤cut t.1.1 t.1.2.1 t.1.2.2 e∧2*t.2.1+e< t.2.2∧t.2.2≤3*t.2.1
theorem q530:((b,c,s),i,j)∈ticks w e ↔
    b+2*c+s=w∧j≤cut b c s e∧2*i+e<j∧j≤3*i:=by
  rw [ticks,mem_filter,mem_product,mem_product,mem_range,mem_range,q44]
  simp only [cut,Tickets.limit]
  omega
def W (e w:ℕ):=3*e+w+3
def J (e r y:ℕ):=3*e+3+3*r+2*y
def I (e r y:ℕ):=e+1+r+y
def base (e r y:ℕ):=e+(4+3*r)/2+y
def size (e r y:ℕ):=2*e+(3+3*r)/2+y+1
theorem q529 :
    ((b,c,s),I e r y,J e r y)∈ticks (W e w) e ↔
    b+2*c+s=W e w∧3*r+2*y+c≤w∧3*r+2*y+2*c≤w+e ∧
      base e r y≤s∧base e r y+3*r+2*y+2*c≤s+w:=by
  rw [q530]
  unfold I J W base cut Tickets.limit
  omega
theorem q1024 (w e:ℕ) :
    (∑ x∈lines w,extra (cut x.1 x.2.1 x.2.2 e) e w)=(ticks w e).card:=by
  have h:(ticks w e).card= ∑ _∈ticks w e,(1:ℕ):=by simp
  rw [h,ticks,sum_filter,sum_product]
  simp only [sum_product,extra]
def sideA (w e:ℕ):=(ticks (W e w) e).filter fun x=> 2*x.1.2.1+x.2.2≤W e w
def sideB (w e:ℕ):=(ticks (W e w) e).filter fun x=> W e w< 2*x.1.2.1+x.2.2
def countA (e:ℕ) (x:Cell):=size e x.1 x.2.1+x.2.2.2
def countB (e:ℕ) (x:Cell):=if x.2.2.2≤e then size e x.1 x.2.1 - 2*x.2.2.2 else 0
def prism (a:Finset Cell) (f:Cell→ℕ):Finset Dot:=
  a.biUnion fun x=> ({x} ×ˢ range (f x))
theorem q221 {a:Finset Cell} {x:Cell} {f:Cell→ℕ} :
    (x,t)∈prism a f↔x∈a∧t< f x:=by
  simp [prism]
theorem q519 (a:Finset Cell) (f:Cell→ℕ) :
    (prism a f).card= ∑ x∈a,f x:=by
  rw [prism,card_biUnion]
  · simp
  · intro x _ y _ he
    refine disjoint_left.mpr fun t hx hy=> ?_
    simp only [mem_product,mem_singleton] at hx hy
    exact he (hx.1.symm.trans hy.1)
def paintA (e:ℕ):Dot→Tick
 | ((r,y,z,u),t)=> ((size e r y+u-1-t,z,base e r y+t),I e r y,J e r y)
def paintB (e:ℕ):Dot→Tick
 | ((r,y,z,u),t)=> ((size e r y-2*u-1-t,z+u,base e r y+u+t),I e r y,J e r y)
def readA (w e:ℕ):Tick→Dot
 | ((_,c,s),i,j) =>
    let r:=j-2*i-e-1
    let y:=3*i-j
    ((r,y,c,W e w-j-2*c),s-base e r y)
def readB (w e:ℕ):Tick→Dot
 | ((_,c,s),i,j) =>
    let r:=j-2*i-e-1
    let y:=3*i-j
    let u:=2*c+j-W e w
    ((r,y,c-u,u),s-base e r y-u)
theorem q522 :
    ((b,c,s),I e r y,J e r y)∈sideA w e ↔
      b+2*c+s=W e w∧3*r+2*y+2*c≤w∧base e r y≤s:=by
  simp only [sideA,mem_filter,q529]
  unfold J W
  omega
theorem q523 :
    ((b,c,s),I e r y,J e r y)∈sideB w e ↔
      b+2*c+s=W e w∧3*r+2*y+c≤w∧w<3*r+2*y+2*c ∧
      3*r+2*y+2*c≤w+e∧base e r y+3*r+2*y+2*c≤s+w:=by
  simp only [sideB,mem_filter,q529]
  unfold J W
  omega
theorem q528 (h:((b,c,s),i,j)∈ticks (W e w) e) :
    ∃ r y,i=I e r y∧j=J e r y:=by
  rw [q530] at h
  refine ⟨j-2*i-e-1,3*i-j,?_⟩
  unfold I J; omega
end Aster71.Trim
end
section
set_option autoImplicit false
namespace Aster71.Trim
open Finset Biv
open scoped Classical
variable {b c d e i j k m n r s t u w x y z:ℕ}
theorem q517 (h:((r,y,z,u),t)∈prism (cells w) (countA e)) :
    paintA e ((r,y,z,u),t)∈sideA w e∧readA w e (paintA e ((r,y,z,u),t))=((r,y,z,u),t):=by
  simp only [q221,q14,countA] at h
  rw [paintA]
  constructor
  · rw [q522]
    unfold W base size at *
    omega
  · simp only [readA,I,J,Prod.mk.injEq]
    have hr:(3*e+3+3*r+2*y)-2*(e+1+r+y)-e-1=r:=by omega
    have hy:3*(e+1+r+y)-(3*e+3+3*r+2*y)=y:=by omega
    rw [hr,hy]
    unfold W
    simp only [true_and]
    omega
theorem q518 (h:((r,y,z,u),t)∈prism (pos w) (countB e)) :
    paintB e ((r,y,z,u),t)∈sideB w e∧readB w e (paintB e ((r,y,z,u),t))=((r,y,z,u),t):=by
  simp only [q221,pos,mem_filter,q14,countB] at h
  split at h
  · rw [paintB]
    constructor
    · rw [q523]
      unfold W base size at *
      omega
    · simp only [readB,I,J,Prod.mk.injEq]
      have hr:(3*e+3+3*r+2*y)-2*(e+1+r+y)-e-1=r:=by omega
      have hy:3*(e+1+r+y)-(3*e+3+3*r+2*y)=y:=by omega
      rw [hr,hy]
      unfold W
      simp only [true_and]
      omega
  · omega
theorem q520 (h:((b,c,s),i,j)∈sideA w e) :
    readA w e ((b,c,s),i,j)∈prism (cells w) (countA e) ∧
      paintA e (readA w e ((b,c,s),i,j))=((b,c,s),i,j):=by
  obtain ⟨r,y,rfl,rfl⟩:=q528 (mem_filter.mp h).1
  rw [q522] at h
  have hr:J e r y-2*I e r y-e-1=r:=by unfold I J; omega
  have hy:3*I e r y-J e r y=y:=by unfold I J; omega
  simp only [readA,hr,hy,q221,q14,countA,paintA,Prod.mk.injEq,and_true,true_and]
  unfold W J base size at *
  omega
theorem q521 (h:((b,c,s),i,j)∈sideB w e) :
    readB w e ((b,c,s),i,j)∈prism (pos w) (countB e) ∧
      paintB e (readB w e ((b,c,s),i,j))=((b,c,s),i,j):=by
  obtain ⟨r,y,rfl,rfl⟩:=q528 (mem_filter.mp h).1
  rw [q523] at h
  have hr:J e r y-2*I e r y-e-1=r:=by unfold I J; omega
  have hy:3*I e r y-J e r y=y:=by unfold I J; omega
  simp only [readB,hr,hy,q221,pos,mem_filter,q14,countB,paintB,Prod.mk.injEq,and_true]
  unfold W J base size at *
  split <;> omega
theorem q1003 (w e:ℕ) :
    (∑ x∈lines (W e w),extra (cut x.1 x.2.1 x.2.2 e) e (W e w)) =
    (∑ x∈cells w,countA e x)+ ∑ x∈pos w,countB e x:=by
  rw [q1024,←q519,←q519]
  have hd:(sideA w e).card+(sideB w e).card=(ticks (W e w) e).card:=by
    simpa only [sideA,sideB,not_le] using
      card_filter_add_card_filter_not (s:=ticks (W e w) e)
        (fun x=> 2*x.1.2.1+x.2.2≤W e w)
  rw [←hd]
  symm
  apply congrArg₂ (·+·)
  · refine card_nbij' (paintA e) (readA w e) ?_ ?_ ?_ ?_
    · rintro ⟨⟨r,y,z,u⟩,t⟩ hx
      exact (q517 hx).1
    · rintro ⟨⟨b,c,s⟩,i,j⟩ hx
      exact (q520 hx).1
    · rintro ⟨⟨r,y,z,u⟩,t⟩ hx
      exact (q517 hx).2
    · rintro ⟨⟨b,c,s⟩,i,j⟩ hx
      exact (q520 hx).2
  · refine card_nbij' (paintB e) (readB w e) ?_ ?_ ?_ ?_
    · rintro ⟨⟨r,y,z,u⟩,t⟩ hx
      exact (q518 hx).1
    · rintro ⟨⟨b,c,s⟩,i,j⟩ hx
      exact (q521 hx).1
    · rintro ⟨⟨r,y,z,u⟩,t⟩ hx
      exact (q518 hx).2
    · rintro ⟨⟨b,c,s⟩,i,j⟩ hx
      exact (q521 hx).2
end Aster71.Trim
end
end
section
set_option autoImplicit false
section
noncomputable section
namespace Aster71.Trim
open Finset Biv
open scoped Classical
variable {a b c d e i j k l m n r s t u w x y z:ℕ}
abbrev SeqZ:=ℕ→ℤ
def part (w i:ℕ) (f:SeqZ):=
  ∑ u∈range (w+1),(f u:Series)*rune (i*u) 0
theorem q219 (hi:0< i) (w:ℕ) (f:SeqZ) :
    Agree w (strand i 0 f) (part w i f):=by
  intro n hn m
  have hp:Past i 0 n m (w+1):=
    Or.inl (lt_of_lt_of_le (by omega) (Nat.le_mul_of_pos_left (w+1) hi))
  simp only [part,Biv.picked hp,zero_mul,map_sum,q25]
theorem marks (hi:0< i) (hj:0< j) (hk:0< k) (hl:0< l)
    (w a:ℕ) (f g h p:SeqZ) :
    pick w 0 (strand i 0 f*strand j 0 g*strand k 0 h*strand l 0 p*rune a 0) =
      ∑ x∈face w a i j k l,f x.1*g x.2.1*h x.2.2.1*p x.2.2.2:=by
  have hh:=((((q219 hi w f).mul (q219 hj w g)).mul
    (q219 hk w h)).mul (q219 hl w p)).mul (Agree.self w (rune a 0))
  rw [hh w le_rfl,face,sum_filter]
  have rev (a b c d:Series):a*b*c*d=d*c*b*a:=by ring
  rw [rev (part w i f) (part w j g) (part w k h) (part w l p)]
  simp only [part,sum_mul,mul_sum,map_sum,cube,sum_product,high]
  refine sum_congr rfl fun b _=> sum_congr rfl fun c _=> sum_congr rfl fun d _ =>
    sum_congr rfl fun e _=> ?_
  have regroup (v u t s:ℤ) (A B C D:Series) :
      (s*D)*(t*C)*(u*B)*(v*A)*rune a 0=v*(u*(t*(s*(rune a 0*(A*B*C*D))))):=by ring
  rw [regroup,q25,q25,q25,q25]
  simp only [q36,Nat.zero_add,q53,and_true,Nat.add_assoc]
  split <;> ring
def unitZ:SeqZ:=fun _=> 1
def natZ:SeqZ:=fun n=> n
def G (i:ℕ):=geo i 0
def R (i:ℕ):=rune i 0
def M (i:ℕ):=R i*(G i)^2
theorem seq_one (i:ℕ):strand i 0 unitZ=G i:=rfl
theorem seq_nat (hi:0< i):strand i 0 natZ=M i:=by
  have h:=q39 (i:=i) (j:=0) (by omega) natZ
  have he:(fun x=> natZ (x+1))=(fun x=> natZ x+unitZ x):=by
    funext x; simp [natZ,unitZ]
  rw [he,q54,seq_one,show natZ 0=0 by rfl,Int.cast_zero,zero_add] at h
  have hg:G i*(1-R i)=1:=geo_inv (by omega)
  change _=(_+_)*R i at h
  have hn:strand i 0 natZ*(1-R i)=G i*R i:=by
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
noncomputable section
namespace Aster71.Trim
open Finset Biv
open scoped Classical
variable {i j n k:ℕ}
theorem R_add (i j:ℕ):R (i+j)=R i*R j:=by
  rw [R,R,R,q36,Nat.zero_add]
theorem R_pow (i n:ℕ):R (i*n)=R i ^ n:=by
  rw [R,R,q372,Nat.zero_mul]
theorem G_inv (h:0< i):G i*(1-R i)=1:=geo_inv (by omega)
theorem q525 {F A:Series} (hk:0< k) (h:F=A+F*R k):F=A*G k:=by
  have hf:F*(1-R k)=A:=by rw [mul_sub,mul_one,sub_eq_iff_eq_add]; exact h
  calc
    _=F*(G k*(1-R k)):=by rw [G_inv hk,mul_one]
    _=_:=by rw [←hf]; ring
theorem seq_two (hi:0< i) (f:SeqZ) (c:ℤ) (hf: ∀ x,f (x+2)=f x+c) :
    strand i 0 f=(f 0+f 1*R i+c*G i*R (i*2))*G (i*2):=by
  apply q525 (by omega)
  have a:=q39 (j:=0) (i:=i) (by omega) f
  have b:=q39 (j:=0) (i:=i) (by omega) (fun t=> f (t+1))
  have hl:(fun t=> f (t+1+1))=fun t=> f t+c*unitZ t:=by
    funext t
    simp only [unitZ,mul_one]; exact hf t
  rw [hl,q54,q139,seq_one] at b
  rw [b] at a
  rw [R_pow]
  unfold R
  linear_combination a
theorem q91 (hi:0< i) (f:SeqZ) (c:ℤ) (hf: ∀ x,f (x+3)=f x+c) :
    strand i 0 f=(f 0+f 1*R i+f 2*R (i*2)+c*G i*R (i*3))*G (i*3):=by
  apply q525 (by omega)
  have a:=q39 (j:=0) (i:=i) (by omega) f
  have b:=q39 (j:=0) (i:=i) (by omega) (fun t=> f (t+1))
  have d:=q39 (j:=0) (i:=i) (by omega) (fun t=> f (t+1+1))
  have hl:(fun t=> f (t+1+1+1))=fun t=> f t+c*unitZ t:=by
    funext t
    simp only [unitZ,mul_one]; exact hf t
  rw [hl,q54,q139,seq_one] at d
  rw [d] at b
  rw [b] at a
  rw [R_pow,R_pow]
  unfold R
  linear_combination a
def leftWeight:SeqZ:=fun r=> ((1+3*r)/2:ℕ)
def hWeight:SeqZ:=fun r=> ((5*r)/2:ℕ)
def yWeight:SeqZ:=fun y=> ((5*y+2)/3:ℕ)
def f0:SeqZ:=fun t=> ((t+3)/3:ℕ)
def f1:SeqZ:=fun t=> ((t+2)/3:ℕ)
def f2:SeqZ:=fun t=> ((t+1)/3:ℕ)
def oneMod (u:ℕ):SeqZ:=fun t=> if t%3=u then 1 else 0
theorem weights (y t:ℕ) :
    (((2*y+t+3)/3:ℕ):ℤ) - ((2*y+2)/3:ℕ) =
      oneMod 0 y*f0 t+oneMod 1 y*f1 t+oneMod 2 y*f2 t:=by
  unfold oneMod f0 f1 f2
  split_ifs <;> simp only [one_mul,zero_mul] <;> omega
end Aster71.Trim
end
end
section
set_option autoImplicit false
noncomputable section
namespace Aster71.Trim
open Finset Biv
open scoped Classical
variable {i j n k:ℕ}
theorem q1013 :
    strand 3 0 leftWeight=(2*R 3+3*G 3*R 6)*G 6:=by
  rw [seq_two (by decide) leftWeight 3 (fun x=> by unfold leftWeight; omega)]
  norm_num [leftWeight]
theorem q1012 :
    strand 3 0 hWeight=(2*R 3+5*G 3*R 6)*G 6:=by
  rw [seq_two (by decide) hWeight 5 (fun x=> by unfold hWeight; omega)]
  norm_num [hWeight]
theorem q1017 :
    strand 2 0 yWeight=(2*R 2+4*R 4+5*G 2*R 6)*G 6:=by
  rw [q91 (by decide) yWeight 5 (fun x=> by unfold yWeight; omega)]
  norm_num [yWeight]
theorem seq_f0 :
    strand 1 0 f0=(1+R 1+R 2+G 1*R 3)*G 3:=by
  rw [q91 (by decide) f0 1 (fun x=> by unfold f0; omega)]
  norm_num [f0]
theorem seq_f1 :
    strand 1 0 f1=(R 1+R 2+G 1*R 3)*G 3:=by
  rw [q91 (by decide) f1 1 (fun x=> by unfold f1; omega)]
  norm_num [f1]
theorem seq_f2 :
    strand 1 0 f2=(R 2+G 1*R 3)*G 3:=by
  rw [q91 (by decide) f2 1 (fun x=> by unfold f2; omega)]
  norm_num [f2]
theorem q1014 :
    strand 2 0 (oneMod 0)=(1)*G 6:=by
  rw [q91 (by decide) (oneMod 0) 0 (fun x=> by unfold oneMod; simp)]
  norm_num [oneMod]
theorem q1015 :
    strand 2 0 (oneMod 1)=(R 2)*G 6:=by
  rw [q91 (by decide) (oneMod 1) 0 (fun x=> by unfold oneMod; simp)]
  norm_num [oneMod]
theorem q1016 :
    strand 2 0 (oneMod 2)=(R 4)*G 6:=by
  rw [q91 (by decide) (oneMod 2) 0 (fun x=> by unfold oneMod; simp)]
  norm_num [oneMod]
end Aster71.Trim
end
end
section
set_option autoImplicit false
noncomputable section
namespace Aster71.Trim
open Finset Biv
open scoped Classical
def NX:Series:=G 1*G 2*G 3*G 1
def YX:Series:=
  M 1*G 2*G 3*G 1+G 1*M 2*G 3*G 1+2*(G 1*G 2*M 3*G 1)
def AX:Series:=
  strand 3 0 hWeight*G 2*G 2*G 1 +
  G 3*strand 2 0 yWeight*G 2*G 1
def BX:Series:=(G 3*G 2*G 2*M 1)
def CX:Series:=
  strand 3 0 leftWeight*G 2*G 2*G 1+G 3*M 2*G 2*G 1 -
    2*(G 3*G 2*G 2*M 1)
def DX:Series:=
  G 4*G 2*G 2*M 1+G 4*G 2*G 2*G 1 +
  G 4*strand 2 0 (oneMod 0)*G 2*strand 1 0 f0 +
  G 4*strand 2 0 (oneMod 1)*G 2*strand 1 0 f1 +
  G 4*strand 2 0 (oneMod 2)*G 2*strand 1 0 f2
theorem invOfG (i:ℕ) (hi:0< i) :
    G i*(1-R 1 ^ i)=1:=by
  rw [←R_pow,one_mul,G_inv hi]
theorem generated {i n:ℕ} {q:Series} (hn:0< n) (h:0< i) (he:(1-R 1 ^ i)*q=1-R 1^n) :
    G i=q*G n:=by
  rw [←mul_one (G i),←invOfG n hn,←he]
  calc
    _=(G i*(1-R 1 ^ i))*(q*G n):=by ring
    _=_:=by rw [invOfG i h,one_mul]
theorem R_eq (j:ℕ):R j=R 1 ^ j:=by rw [←R_pow,one_mul]
theorem oneTwo:G 1=(1+R 1)*G 2:=generated (by decide) (by decide) (by ring)
theorem twoSix:G 2=(1+R 1^2+R 1^4)*G 6:=generated (by decide) (by decide) (by ring)
theorem threeSix:G 3=(1+R 1^3)*G 6:=generated (by decide) (by decide) (by ring)
theorem q1025:G 3*G 2*G 2*G 1*(1+R 1)=NX:=by
  unfold NX
  rw [oneTwo]
  ring
theorem hw:strand 3 0 hWeight=(2*R 1^3+3*R 1^6)*G 3*G 6:=by
  rw [q1012,R_eq 3,R_eq 6]
  linear_combination -2*R 1^3*G 6*invOfG 3 (by decide)
theorem yw:strand 2 0 yWeight=(2*R 1^2+2*R 1^4+R 1^6)*G 2*G 6:=by
  rw [q1017,R_eq 2,R_eq 4,R_eq 6]
  linear_combination -(2*R 1^2+4*R 1^4)*G 6*invOfG 2 (by decide)
def meanY:Series:=
    (2*R 1^3+4*R 1^6+2*R 1^2+2*R 1^4)*G 6+R 1*G 2
theorem q1010:AX*(1+R 1)+BX=YX:=by
  calc
    _=NX*meanY:=by
      unfold AX BX NX meanY M
      rw [hw,yw,oneTwo]
      ring
    _=NX*(R 1*G 1+R 1^2*G 2+2*R 1^3*G 3):=by
      unfold meanY
      rw [oneTwo,twoSix,threeSix]
      ring
    _=YX:=by
      unfold NX YX M
      rw [R_eq 2,R_eq 3]
      ring
theorem lw:strand 3 0 leftWeight=(2*R 1^3+R 1^6)*G 3*G 6:=by
  rw [q1013,R_eq 3,R_eq 6]
  linear_combination -2*R 1^3*G 6*invOfG 3 (by decide)
theorem fz:strand 1 0 f0=G 1*G 3:=by
  rw [seq_f0,R_eq 2,R_eq 3]
  linear_combination -(1+R 1+R 1^2)*G 3*invOfG 1 (by decide)
theorem fo:strand 1 0 f1=R 1*G 1*G 3:=by
  rw [seq_f1,R_eq 2,R_eq 3]
  linear_combination -(R 1+R 1^2)*G 3*invOfG 1 (by decide)
theorem ft:strand 1 0 f2=R 1^2*G 1*G 3:=by
  rw [seq_f2,R_eq 2,R_eq 3]
  linear_combination -R 1^2*G 3*invOfG 1 (by decide)
def meanC:Series:=(2*R 1^3+R 1^6)*G 6+R 1^2*G 2 - 2*R 1*G 1
theorem cx_expr:CX=G 3*G 2^2*G 1*meanC:=by
  unfold CX M meanC
  rw [lw,R_eq 2]
  ring
theorem dx_expr:DX=G 4*G 2^2*G 1^2+G 4*G 2*G 6*G 1*G 3*(1+R 1^3+R 1^6):=by
  unfold DX M
  rw [q1014,q1015,q1016,fz,fo,ft,R_eq 2,R_eq 4]
  linear_combination -G 4*G 2^2*G 1*invOfG 1 (by decide)
theorem q995 :
    meanC*(1-R 1^4)+R 1*((1-R 1^3)*G 1+(1-R 1^2)*G 6*(1+R 1^3+R 1^6))=0:=by
  unfold meanC
  rw [oneTwo,twoSix]
  ring
theorem q996:CX+DX*R 1=0:=by
  rw [cx_expr,dx_expr]
  linear_combination G 3*G 2^2*G 1*G 4*q995 -
    G 3*G 2^2*G 1*meanC*invOfG 4 (by decide) -
    R 1*G 2^2*G 1^2*G 4*invOfG 3 (by decide) -
    R 1*G 3*G 2*G 1*G 4*G 6*(1+R 1^3+R 1^6)*invOfG 2 (by decide)
end Aster71.Trim
end
end
section
set_option autoImplicit false
noncomputable section
namespace Aster71.Trim
open Finset Biv
open scoped Classical
def gC (x:Cell):ℤ:=leftWeight x.1+x.2.1 - 2*x.2.2.2
def gD (x:Cell):ℤ:=
  (x.2.2.2:ℤ)+1+(((2*x.2.1+x.2.2.2+3)/3:ℕ):ℤ) - ((2*x.2.1+2)/3:ℕ)
def weight (x:Cell):ℤ:=hWeight x.1+yWeight x.2.1
def bias (x:Cell):ℤ:=x.2.2.2
def degMark (x:Cell):ℤ:=(x.1:ℤ)+x.2.1+2*x.2.2.1
def count (w:ℕ):ℕ:=(sheets w).card
def slope (w:ℕ):ℤ:= ∑ x∈sheets w,degMark x
theorem atC (w a:ℕ) :
    pick w 0 (CX*R a) =
      ∑ x∈face w a 3 2 2 1,gC x:=by
  have atC0:=marks (by decide:0< 3) (by decide:0< 2) (by decide:0< 2) (by decide:0< 1) w a leftWeight unitZ unitZ unitZ
  have atC1:=marks (by decide:0< 3) (by decide:0< 2) (by decide:0< 2) (by decide:0< 1) w a unitZ natZ unitZ unitZ
  have atC2:=marks (by decide:0< 3) (by decide:0< 2) (by decide:0< 2) (by decide:0< 1) w a unitZ unitZ unitZ natZ
  simp only [seq_one,seq_nat (by decide:0< 1),seq_nat (by decide:0< 2),
    seq_nat (by decide:0< 3),natZ,unitZ,one_mul,mul_one] at atC0 atC1 atC2
  unfold CX R
  simp only [add_mul,sub_mul,
    map_add,map_sub,show (2:Series)=1+1 by norm_num,one_mul,atC0,atC1,atC2]
  simp only [←sum_add_distrib,←sum_sub_distrib]
  refine sum_congr rfl fun x _=> ?_
  unfold gC
  ring
theorem atD (w a:ℕ) :
    pick w 0 (DX*R a) =
      ∑ x∈face w a 4 2 2 1,gD x:=by
  have atD0:=marks (by decide:0< 4) (by decide:0< 2) (by decide:0< 2) (by decide:0< 1) w a unitZ unitZ unitZ natZ
  have atD1:=marks (by decide:0< 4) (by decide:0< 2) (by decide:0< 2) (by decide:0< 1) w a unitZ unitZ unitZ unitZ
  have atD2:=marks (by decide:0< 4) (by decide:0< 2) (by decide:0< 2) (by decide:0< 1) w a unitZ (oneMod 0) unitZ f0
  have atD3:=marks (by decide:0< 4) (by decide:0< 2) (by decide:0< 2) (by decide:0< 1) w a unitZ (oneMod 1) unitZ f1
  have atD4:=marks (by decide:0< 4) (by decide:0< 2) (by decide:0< 2) (by decide:0< 1) w a unitZ (oneMod 2) unitZ f2
  simp only [seq_one,seq_nat (by decide:0< 1),seq_nat (by decide:0< 2),
    seq_nat (by decide:0< 3),natZ,unitZ,one_mul,mul_one] at atD0 atD1 atD2 atD3 atD4
  unfold DX R
  simp only [add_mul,sub_mul,
    map_add,map_sub,show (2:Series)=1+1 by norm_num,one_mul,atD0,atD1,atD2,atD3,atD4]
  simp only [←sum_add_distrib,←sum_sub_distrib]
  refine sum_congr rfl fun x _=> ?_
  unfold gD
  have h:=weights x.2.1 x.2.2.2
  linear_combination -h
theorem atA (w a:ℕ) :
    pick w 0 (AX*R a) =
      ∑ x∈face w a 3 2 2 1,weight x:=by
  have atA0:=marks (by decide:0< 3) (by decide:0< 2) (by decide:0< 2) (by decide:0< 1) w a hWeight unitZ unitZ unitZ
  have atA1:=marks (by decide:0< 3) (by decide:0< 2) (by decide:0< 2) (by decide:0< 1) w a unitZ yWeight unitZ unitZ
  simp only [seq_one,seq_nat (by decide:0< 1),seq_nat (by decide:0< 2),
    seq_nat (by decide:0< 3),natZ,unitZ,one_mul,mul_one] at atA0 atA1
  unfold AX R
  simp only [add_mul,sub_mul,
    map_add,map_sub,show (2:Series)=1+1 by norm_num,one_mul,atA0,atA1]
  simp only [←sum_add_distrib,←sum_sub_distrib]
  refine sum_congr rfl fun x _=> ?_
  unfold weight
  ring
theorem atB (w a:ℕ) :
    pick w 0 (BX*R a) =
      ∑ x∈face w a 3 2 2 1,bias x:=by
  have atB0:=marks (by decide:0< 3) (by decide:0< 2) (by decide:0< 2) (by decide:0< 1) w a unitZ unitZ unitZ natZ
  simp only [seq_one,seq_nat (by decide:0< 1),seq_nat (by decide:0< 2),
    seq_nat (by decide:0< 3),natZ,unitZ,one_mul,mul_one] at atB0
  unfold BX R
  simp only [add_mul,sub_mul,
    map_add,map_sub,show (2:Series)=1+1 by norm_num,one_mul,atB0]
  refine sum_congr rfl fun x _=> ?_
  unfold bias
  ring
theorem atY (w a:ℕ) :
    pick w 0 (YX*R a) =
      ∑ x∈face w a 1 2 3 1,degMark x:=by
  have atY0:=marks (by decide:0< 1) (by decide:0< 2) (by decide:0< 3) (by decide:0< 1) w a natZ unitZ unitZ unitZ
  have atY1:=marks (by decide:0< 1) (by decide:0< 2) (by decide:0< 3) (by decide:0< 1) w a unitZ natZ unitZ unitZ
  have atY2:=marks (by decide:0< 1) (by decide:0< 2) (by decide:0< 3) (by decide:0< 1) w a unitZ unitZ natZ unitZ
  simp only [seq_one,seq_nat (by decide:0< 1),seq_nat (by decide:0< 2),
    seq_nat (by decide:0< 3),natZ,unitZ,one_mul,mul_one] at atY0 atY1 atY2
  unfold YX R
  simp only [add_mul,sub_mul,
    map_add,map_sub,show (2:Series)=1+1 by norm_num,one_mul,atY0,atY1,atY2]
  simp only [←sum_add_distrib,←sum_sub_distrib]
  refine sum_congr rfl fun x _=> ?_
  unfold degMark
  ring
theorem atN (w a:ℕ) :
    pick w 0 (NX*R a) =
      ∑ x∈face w a 1 2 3 1,(1:ℤ):=by
  have atN0:=marks (by decide:0< 1) (by decide:0< 2) (by decide:0< 3) (by decide:0< 1) w a unitZ unitZ unitZ unitZ
  simp only [seq_one,seq_nat (by decide:0< 1),seq_nat (by decide:0< 2),
    seq_nat (by decide:0< 3),natZ,unitZ,one_mul,mul_one] at atN0
  unfold NX R
  simp only [add_mul,sub_mul,
    map_add,map_sub,show (2:Series)=1+1 by norm_num,one_mul,atN0]
end Aster71.Trim
end
end
section
set_option autoImplicit false
noncomputable section
namespace Aster71.Trim
open Finset Biv
open scoped Classical
variable {a b c d e i j k l m n r s t u w x y z:ℕ}
def liftT (a b:ℕ):Cell→Cell
 | (r,y,z,t)=> (r,y,z,t+(a+b*r))
def dropT (a b:ℕ):Cell→Cell
 | (r,y,z,t)=> (r,y,z,t-(a+b*r))
def rest (w a b:ℕ):=(cells w).filter fun x=> a+b*x.1≤x.2.2.2
theorem mapT (w a b:ℕ) (f:Cell→ℤ) :
    ∑ x∈face w a (3+b) 2 2 1,f x =
      ∑ x∈rest w a b,f (dropT a b x):=by
  have he (r y z t:ℕ) :
      (r,y,z,t)∈face w a (3+b) 2 2 1↔a+(3+b)*r+2*y+2*z+t=w:=by
    rw [q98 (by omega) (by decide) (by decide) (by decide)]
    simp only [high,one_mul,Nat.add_assoc]
  refine sum_nbij' (liftT a b) (dropT a b) ?_ ?_ ?_ ?_ ?_
  · rintro ⟨r,y,z,t⟩ h
    rw [he,Nat.add_mul] at h
    simp only [liftT,rest,mem_filter,q14]
    omega
  · rintro ⟨r,y,z,t⟩ h
    simp only [rest,mem_filter,q14] at h
    rw [dropT,he,Nat.add_mul]
    omega
  · rintro ⟨r,y,z,t⟩ _
    simp [dropT,liftT]
  · rintro ⟨r,y,z,t⟩ h
    simp only [rest,mem_filter,q14] at h
    simp [dropT,liftT,h.2]
  · rintro ⟨r,y,z,t⟩ _
    simp [dropT,liftT]
theorem pos_iff (w:ℕ):rest w 1 0=pos w:=by
  ext x
  simp only [rest,pos,mem_filter,zero_mul,add_zero]
  exact and_congr_right fun _=> by omega
theorem q511 (w:ℕ) :
    (∑ _∈cells w,(1:ℤ))+ ∑ _∈pos w,(1:ℤ)=count w:=by
  have h0:R 0=1:=rune_zero
  have h:=congrArg (pick w 0) q1025
  have hx:pick w 0 NX=(count w:ℤ):=by
    have ha:=atN w 0
    rw [h0,mul_one] at ha
    rw [ha]
    simp [count,sheets]
  have hc (a:ℕ):pick w 0 (G 3*G 2*G 2*G 1*R a) =
      ∑ _∈face w a 3 2 2 1,(1:ℤ):=by
    simpa only [seq_one,unitZ,one_mul,R] using
      marks (by decide:0<3) (by decide:0<2) (by decide:0<2) (by decide:0<1)
        w a unitZ unitZ unitZ unitZ
  have ht:=hc 0
  rw [h0,mul_one] at ht
  rw [mul_add,mul_one,map_add,ht,hc,hx] at h
  have hd:=mapT w 1 0 (fun _=> 1)
  rw [pos_iff] at hd
  exact (congrArg (fun j=> (∑ _∈cells w,(1:ℤ))+j) hd.symm).trans h
theorem q1020 (w:ℕ) :
    (∑ x∈cells w,weight x)+(∑ x∈pos w,weight x)+ ∑ x∈cells w,bias x =
      slope w:=by
  have h0:R 0=1:=rune_zero
  have h:=congrArg (pick w 0) q1010
  have hy:=atY w 0
  have ha:=atA w 0
  have hb:=atB w 0
  rw [h0,mul_one] at hy ha hb
  rw [mul_add,mul_one,map_add,map_add,ha,atA,hb,hy] at h
  have hd:=mapT w 1 0 weight
  rw [pos_iff] at hd
  have hx:(fun x=> weight (dropT 1 0 x))=weight:=by
    funext x
    rcases x with ⟨r,y,z,t⟩
    rfl
  change (∑ x∈face w 1 3 2 2 1,weight x)=∑ x∈pos w,weight (dropT 1 0 x) at hd
  rw [hd,hx] at h
  exact h
theorem q508 (w:ℕ):(∑ x∈pos w,bias x)=∑ x∈cells w,bias x:=by
  apply sum_subset (filter_subset ..)
  intro x hx hn
  simp only [mem_filter,hx,true_and,not_lt] at hn
  unfold bias
  omega
theorem canceled (w e:ℕ) :
    (∑ x∈rest w (e+1) 0,gC (dropT (e+1) 0 x)) +
      ∑ x∈rest w (e+2) 1,gD (dropT (e+2) 1 x)=0:=by
  rw [←mapT,←mapT,←atC,←atD,←map_add]
  have h:R (e+2)=R 1*R (e+1):=by
    rw [←R_add];congr 1;omega
  rw [h,←mul_assoc,←add_mul,q996,zero_mul,map_zero]
end Aster71.Trim
end
end
end
section
set_option autoImplicit false
section
namespace Aster71.Trim
open Finset Biv
open scoped Classical
variable {a b c d e i j k l m n r s t u w x y z:ℕ}
def firstVal (m a d:ℕ) (p:Cell):ℤ:=
  let j:=p.2.2.2
  ((m+1-j-(j+2)/3-(m+(p.1+p.2.1+d)-j-a):ℕ):ℤ)
theorem q1004 (ha:2*w≤a) (hm:4*w≤3*m)
    (hn:b+c+d≤w) (hj:j≤w) :
    firstVal m a d (b,c,s,j) =
      (m:ℤ)+1-j-((j+2)/3:ℕ) - ((m+b+c+d-j-a:ℕ):ℤ):=by
  unfold firstVal
  dsimp only
  omega
theorem q512 (ha:2*w≤a) (hm:4*w≤3*m)
    (hw:W e z+3*d=w) (h:(b,c,s,j)∈hit (W e z) e) :
    firstVal m a d (b,c,s,j) =
      (m:ℤ)+1-j-((j+2)/3:ℕ) - ((m+b+c+d-j-a:ℕ):ℤ):=by
  rw [hit_mem] at h
  unfold raw at h
  exact q1004 ha hm (by omega) (by omega)
def origin (m e:ℕ):ℤ:=(m:ℤ)-1-2*e
def tailA (x e:ℕ) (p:Cell):ℤ:=
  ((x-(2*e+4*p.1+3*p.2.1+p.2.2.1):ℕ):ℤ)
def tailB (x e:ℕ) (p:Cell):ℤ:=
  ((x-(2*e+4*p.1+3*p.2.1+p.2.2.1)-2*p.2.2.2:ℕ):ℤ)
def arg (w m a k:ℕ):=w+m-a-2*k-4
def subC (e:ℕ) (p:Cell):ℤ:=
  if e+1+0*p.1≤p.2.2.2 then gC (dropT (e+1) 0 p) else 0
def subD (e:ℕ) (p:Cell):ℤ:=
  if e+2+1*p.1≤p.2.2.2 then gD (dropT (e+2) 1 p) else 0
theorem incomeA (ha:2*w≤a) (hm:4*w≤3*m)
    (hw:W e n+3*d=w) (hp:(r,y,z,u)∈cells n) :
    firstVal m a d (left e (r,y,z,u))+countA e (r,y,z,u) =
      origin m e - weight (r,y,z,u)+bias (r,y,z,u) -
        tailA (arg w m a (d+e)) e (r,y,z,u):=by
  have hh:=q512 ha hm hw (mem_filter.mp (q533 hp e)).1
  rw [q14] at hp
  rw [left,hh]
  simp only [origin,weight,bias,countA,size,hWeight,yWeight,tailA,arg]
  have hr:(3+3*r)/2+(5*r)/2=1+4*r:=by omega
  have hr':(3+3*r)/2=(1+3*r)/2+1:=by omega
  have hy:(5*y+2)/3=y+(2*y+2)/3:=by omega
  have hj (t:ℕ):(3*(e+1+r)+2*y+t+2)/3=e+1+r+(2*y+t+2)/3:=by omega
  have h₀:(3*(e+1+r)+2*y+2)/3=e+1+r+(2*y+2)/3:=by simpa using hj 0
  unfold W at hw
  omega
theorem incomeB' (e m r y u:ℕ) :
    (m:ℤ)+1-(3*(e+1+r)+2*y+(u-(e+1+r)):ℕ) -
      ((3*(e+1+r)+2*y+(u-(e+1+r))+2)/3:ℕ)+ ↑(countB e (r,y,z,u)) =
      origin m e - weight (r,y,z,u) - 2*bias (r,y,z,u) - subC e (r,y,z,u) - subD e (r,y,z,u):=by
  simp only [origin,weight,bias,countB,size,hWeight,yWeight,subC,subD,dropT,gC,gD,leftWeight,
    Nat.zero_mul,one_mul,add_zero]
  have hr:(3+3*r)/2+(5*r)/2=1+4*r:=by omega
  have hr':(3+3*r)/2=(1+3*r)/2+1:=by omega
  have hy:(5*y+2)/3=y+(2*y+2)/3:=by omega
  have hj (t:ℕ):(3*(e+1+r)+2*y+t+2)/3=e+1+r+(2*y+t+2)/3:=by omega
  rw [hj]
  split_ifs <;> omega
theorem incomeB (ha:2*w≤a) (hm:4*w≤3*m)
    (hw:W e n+3*d=w) (hp:(r,y,z,u)∈pos n) :
    firstVal m a d (right e (r,y,z,u))+countB e (r,y,z,u) =
      origin m e - weight (r,y,z,u) - 2*bias (r,y,z,u) - subC e (r,y,z,u) - subD e (r,y,z,u) -
        tailB (arg w m a (d+e)) e (r,y,z,u):=by
  have hh:=q512 ha hm hw (mem_filter.mp (q535 hp e)).1
  simp only [pos,mem_filter,q14] at hp
  rw [right,hh,sub_add_eq_add_sub,incomeB']
  unfold W at hw
  simp only [tailB,arg]
  omega
end Aster71.Trim
end
section
set_option autoImplicit false
namespace Aster71.Trim
open Finset Biv
open scoped Classical
variable {a b c d e i j k l m n r s t u w x y z:ℕ}
theorem rem_sum (n e:ℕ) :
    (∑ x∈pos n,subC e x)+(∑ x∈pos n,subD e x)=0:=by
  have he (a b:ℕ) (ha:0<a) :
      rest n a b=(pos n).filter fun x=> a+b*x.1≤x.2.2.2:=by
    ext x
    simp only [rest,pos,mem_filter]
    constructor
    · rintro ⟨h,g⟩
      exact ⟨⟨h,by omega⟩,g⟩
    · exact fun h=> ⟨h.1.1,h.2⟩
  have h:=canceled n e
  rw [he _ _ (by omega),he _ _ (by omega),sum_filter,sum_filter] at h
  exact h
def tails (n e v:ℕ):=
  (∑ x∈cells n,tailA v e x)+ ∑ x∈pos n,tailB v e x
theorem incomes (ha:2*w≤a) (hm:4*w≤3*m) (hw:W e n+3*d=w) :
    (∑ x∈hit (W e n) e,firstVal m a d x) +
      ↑(∑ x∈lines (W e n),extra (cut x.1 x.2.1 x.2.2 e) e (W e n)) =
        origin m e*count n - slope n - tails n e (arg w m a (d+e)):=by
  rw [q1003,W,q1021,Nat.cast_add,Nat.cast_sum,Nat.cast_sum,add_add_add_comm,
    ←sum_add_distrib,←sum_add_distrib]
  have h₁ (p:Cell) (hp:p∈cells n) :
      firstVal m a d (left e p)+countA e p =
        origin m e - weight p+bias p - tailA (arg w m a (d+e)) e p:=by
    rcases p with ⟨r,y,z,u⟩
    exact incomeA ha hm hw hp
  have h₂ (p:Cell) (hp:p∈pos n) :
      firstVal m a d (right e p)+countB e p =
        origin m e - weight p - 2*bias p - subC e p - subD e p -
          tailB (arg w m a (d+e)) e p:=by
    rcases p with ⟨r,y,z,u⟩
    exact incomeB ha hm hw hp
  rw [sum_congr rfl h₁,sum_congr rfl h₂,←q511,←q1020,tails,mul_add]
  simp only [sum_add_distrib,sum_sub_distrib,←mul_sum,q508]
  simp only [sum_const,nsmul_eq_mul,mul_one]
  linear_combination -rem_sum n e
def ink (A:Line) (e m a d j:ℕ):=first (cut A.1 A.2.1 A.2.2 e)
  (raw A.1 A.2.1 A.2.2) m a (A.1+A.2.1+d) j
theorem hit_sum (w m a d e:ℕ) :
    ((∑ p∈lines w,∑ j∈range (w+1),ink p e m a d j:ℕ):ℤ) =
      ∑ p∈hit w e,firstVal m a d p:=by
  let S:=((lines w) ×ˢ (range (w+1))).filter fun x =>
    cut x.1.1 x.1.2.1 x.1.2.2 e< x.2∧x.2≤raw x.1.1 x.1.2.1 x.1.2.2
  have h:(∑ p∈hit w e,firstVal m a d p) =
      ∑ x∈S,firstVal m a d (x.1.1,x.1.2.1,x.1.2.2,x.2):=by
    refine sum_nbij' (fun x=> ((x.1,x.2.1,x.2.2.1),x.2.2.2))
      (fun x=> (x.1.1,x.1.2.1,x.1.2.2,x.2)) ?_ ?_ (fun _ _=>rfl) (fun _ _=>rfl) (fun _ _=>rfl)
    · rintro ⟨b,c,s,j⟩ h
      rw [hit_mem] at h
      simp only [S,mem_filter,mem_product,q44,mem_range]
      exact ⟨⟨h.1,by have hx:=h.2.2;unfold raw at hx;omega⟩,h.2⟩
    · rintro ⟨⟨b,c,s⟩,j⟩ h
      simp only [S,mem_filter,mem_product,q44,mem_range] at h
      exact hit_mem.mpr ⟨h.1.1,h.2⟩
  rw [h]
  simp only [S,sum_filter,sum_product,Nat.cast_sum,ink,first,firstVal]
  refine sum_congr rfl fun p _=> sum_congr rfl fun j _=> ?_
  split <;> simp
end Aster71.Trim
end
section
set_option autoImplicit false
namespace Aster71.Trim
open Finset Biv Contact
open scoped Classical
variable {a b c d e i j k l m n r s t u w x y z:ℕ}
theorem q327 (w:ℕ) (f:ℕ→ℕ→ℕ) :
    ∑ p∈lines w,f p.1 p.2.1 =
    ∑ c∈range (w/2+1),∑ b∈range (w-2*c+1),f b c:=by
  rw [sum_sigma']
  refine sum_nbij' (fun x=> ⟨x.2.1,x.1⟩)
    (fun x=> (x.2,x.1,w-2*x.1-x.2)) ?_ ?_ ?_ ?_ (fun _ _=> rfl)
  · rintro ⟨b,c,s⟩ h
    rw [q44] at h
    simp only [mem_sigma,mem_range]
    omega
  · rintro ⟨c,b⟩ h
    simp only [mem_sigma,mem_range] at h
    simp only [q44]; omega
  · rintro ⟨b,c,s⟩ h
    rw [q44] at h
    simp only [Prod.mk.injEq,true_and]; omega
  · rintro ⟨c,b⟩ _
    rfl
def layerCost (a w k m d:ℕ):=
  ∑ p∈lines (w-3*d),∑ i∈range (a+1-(p.1+p.2.1+d)),Tickets.fee w k m i p.1 p.2.1 d
theorem q526 (hk:k≤w/3) (a m:ℕ) :
    cost a w k m= ∑ d∈range (k+1),layerCost a w k m d:=by
  let f:=fun b c d=> ∑ i∈range (a+1-(b+c+d)),Tickets.fee w k m i b c d
  have hf:Contact.rows w k f=cost a w k m:=Contact.rows_eq fun _ _ _ _ _=> rfl
  rw [←hf]
  simp only [Contact.rows,loop_eq,←sum_filter]
  have hh:(range (w/3+1)).filter (fun d=> d≤k)=range (k+1):=by
    ext x
    rw [mem_filter,mem_range,mem_range];omega
  rw [hh]
  refine sum_congr rfl fun d _=> ?_
  exact (q327 (w-3*d) (fun b c=> f b c d)).symm
theorem q515 (a w m:ℕ) :
    cost a w w m= ∑ d∈range (w/3+1),layerCost a w w m d:=by
  let f:=fun b c d=> ∑ i∈range (a+1-(b+c+d)),Tickets.fee w w m i b c d
  have hf:Contact.rows w w f=cost a w w m:=Contact.rows_eq fun _ _ _ _ _=> rfl
  rw [←hf]
  simp only [Contact.rows,loop_eq]
  refine sum_congr rfl fun d hd=> ?_
  rw [mem_range] at hd
  rw [ite_eq_left (by omega)]
  exact (q327 (w-3*d) (fun b c=> f b c d)).symm
theorem q1009 (ha:2*w≤a) (hm:4*w≤3*m) (ht:3*w≤2*m+k)
    (hw:3*k+n+3=w) (hd:d≤k) :
    (layerCost a w k m d:ℤ)=layerCost a w w m d +
      (origin m (k-d)*count n - slope n - tails n (k-d) (arg w m a k)):=by
  have he:W (k-d) n=w-3*d:=by unfold W; omega
  have hp:layerCost a w k m d=layerCost a w w m d +
      (∑ p∈lines (W (k-d) n),∑ j∈range (w+1),ink p (k-d) m a d j) +
      (∑ p∈lines (W (k-d) n),extra (cut p.1 p.2.1 p.2.2 (k-d)) (k-d) w):=by
    unfold layerCost
    rw [he,←sum_add_distrib,←sum_add_distrib]
    refine sum_congr rfl ?_
    rintro ⟨b,c,s⟩ h
    rw [q44] at h
    exact row (by omega:b+2*c+3*d+s=w) ha hm ht hd
  rw [hp,Nat.cast_add,Nat.cast_add,add_assoc]
  have h:=incomes ha hm (show W (k-d) n+3*d=w by omega)
  rw [Nat.add_sub_of_le hd] at h
  rw [←h,←hit_sum]
  have hg:W (k-d) n≤w:=by omega
  have eqi (p:Line) (hx:p∈lines (W (k-d) n)) :
      (∑ j∈range (w+1),ink p (k-d) m a d j) =
      ∑ j∈range (W (k-d) n+1),ink p (k-d) m a d j:=by
    rcases p with ⟨b,c,s⟩
    rw [q44] at hx
    symm
    apply sum_subset (range_mono (by omega))
    intro j _ hj
    rw [mem_range] at hj
    simp only [ink,first,raw]
    exact ite_eq_right (by omega)
  have eqx (p:Line) (hx:p∈lines (W (k-d) n)) :
      extra (cut p.1 p.2.1 p.2.2 (k-d)) (k-d) w =
      extra (cut p.1 p.2.1 p.2.2 (k-d)) (k-d) (W (k-d) n):=by
    rcases p with ⟨b,c,s⟩
    rw [q44] at hx
    have hu:cut b c s (k-d)≤W (k-d) n:=by unfold cut Tickets.limit;omega
    simp only [extra]
    symm
    refine sum_subset_zero_on_sdiff (range_mono (by omega)) ?_ ?_
    · intro i hi
      have hi':=(mem_sdiff.mp hi).2
      rw [mem_range] at hi'
      refine sum_eq_zero fun j _=> ?_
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
namespace Aster71.Trim
open Finset Biv Contact
open scoped Classical
variable {a b c d e i j k l m n r s t u w x y z:ℕ}
theorem q1011 (hw:3*k+n+3=w) (ha:k<a) (hd:d≤n/3) (m:ℕ) :
    layerCost a w w m (k+1+d)=layerCost (a-k-1) n n m d:=by
  unfold layerCost
  rw [show w-3*(k+1+d)=n-3*d by omega]
  refine sum_congr rfl ?_
  rintro ⟨b,c,s⟩ h
  rw [q44] at h
  dsimp only
  rw [show a+1-(b+c+(k+1+d))=a-k-1+1-(b+c+d) by omega]
  refine sum_congr rfl fun i _=> ?_
  rw [Tickets.fee,Tickets.fee,Tickets.unbounded (show b+2*c+3*(k+1+d)≤w by omega),
    Tickets.unbounded (show b+2*c+3*d≤n by omega)]
  unfold Koala73.Pivot7101.gap
  rw [show w-(b+2*c+3*(k+1+d))=n-(b+2*c+3*d) by omega]
theorem q1007 (hw:3*k+n+3=w) (ha:k<a) (m:ℕ) :
    cost a w w m=(∑ d∈range (k+1),layerCost a w w m d)+cost (a-k-1) n n m:=by
  rw [q515,q515,show w/3+1=(k+1)+(n/3+1) by omega,sum_range_add]
  exact congrArg (_+ ·) (sum_congr rfl fun d h=> q1011 hw ha
    (Nat.le_of_lt_succ (mem_range.mp h)) m)
def triangle (n:ℕ):Finset Line:=
  let a:=range (n+1)
  (a ×ˢ a ×ˢ a).filter fun p=> 3*p.1+2*p.2.1+2*p.2.2≤n
theorem q532:(r,y,z)∈triangle n↔3*r+2*y+2*z≤n:=by
  simp only [triangle,mem_filter,mem_product,mem_range]
  omega
theorem q997 (w:ℕ) (f:Cell→ℤ) :
    ∑ p∈cells w,f p =
    ∑ p∈triangle w,f (p.1,p.2.1,p.2.2,w-(3*p.1+2*p.2.1+2*p.2.2)):=by
  refine sum_nbij' (fun x=> (x.1,x.2.1,x.2.2.1))
    (fun x=> (x.1,x.2.1,x.2.2,w-(3*x.1+2*x.2.1+2*x.2.2))) ?_ ?_ ?_ ?_ ?_
  · rintro ⟨r,y,z,u⟩ h
    rw [q14] at h
    simp only [q532]; omega
  · rintro ⟨r,y,z⟩ h
    rw [q532] at h
    simp only [q14]; omega
  · rintro ⟨r,y,z,u⟩ h
    rw [q14] at h
    simp only [Prod.mk.injEq,true_and]; omega
  · rintro ⟨r,y,z⟩ _; rfl
  · rintro ⟨r,y,z,u⟩ h
    rw [q14] at h
    simp only [show w-(3*r+2*y+2*z)=u by omega]
theorem q527 (n k x:ℕ) :
    ∑ e∈range (k+1),tails n e x=(correction n k x:ℤ):=by
  rw [correction,Nat.cast_sum]
  refine sum_congr rfl fun e _=> ?_
  rw [tails,pos,sum_filter,←sum_add_distrib,q997]
  simp only [triangle,sum_filter,sum_product,Nat.cast_sum]
  refine sum_congr rfl fun r _=> sum_congr rfl fun y _=> sum_congr rfl fun z _=> ?_
  simp only [tailA,tailB]
  split_ifs <;> omega
theorem q516 (m k:ℕ) :
    (∑ e∈range (k+1),origin m e)=(k+1:ℤ)*((m:ℤ)-(k+1)):=by
  induction k with
  | zero=> simp [origin]
  | succ k ih =>
    rw [sum_range_succ,ih,origin]
    push_cast
    ring
theorem gains (m k n x:ℕ) :
    (∑ d∈range (k+1),(origin m (k-d)*count n-slope n-tails n (k-d) x)) =
    (k+1:ℤ)*(((m:ℤ)-(k+1))*count n-slope n)-correction n k x:=by
  have hh:=sum_range_reflect (fun e=> origin m e*count n-slope n-tails n e x) (k+1)
  simp only [Nat.add_sub_cancel] at hh
  rw [hh,sum_sub_distrib,sum_sub_distrib,←sum_mul,q516,sum_const,nsmul_eq_mul,
      card_range,q527]
  push_cast
  ring
noncomputable def middle (a w k m n:ℕ):ℤ:=
  (cost a w w m:ℤ)-cost (a-k-1) n n m+(k+1:ℤ)*(((m:ℤ)-(k+1))*count n-slope n)
theorem q510 (ha:2*w≤a) (hm:4*w≤3*m) (ht:3*w≤2*m+k)
    (hw:3*k+n+3=w) :
    (cost a w k m:ℤ)=middle a w k m n - correction n k (arg w m a k):=by
  rw [q526 (by omega:k≤w/3),Nat.cast_sum]
  have hh (d:ℕ) (hd:d∈range (k+1)):=q1009 ha hm ht hw
    (Nat.le_of_lt_succ (mem_range.mp hd))
  rw [sum_congr rfl hh,sum_add_distrib,gains,middle,q1007 hw (by omega:k<a),
    Nat.cast_add,Nat.cast_sum]
  ring
end Aster71.Trim
end
set_option autoImplicit false
section
namespace Aster71.Trim
open Finset Biv Contact
open scoped Classical
variable {a b c d e i j k l m n r s t u w x y z:ℕ}
theorem q1001 (w:ℕ):count w=momentN 0 w:=by
  rw [←q21 (by decide)]
  simp [count]
theorem q531 (w:ℕ) :
    (∑ x∈sheets w,(prefixDegree x:ℤ))=momentN 1 w:=by
  rw [←q21 (by decide)]
  simp only [pow_one,Nat.cast_sum]
theorem slope_eq (w:ℕ) :
    slope w=(w:ℤ)*count w - momentN 1 w:=by
  have hh:(∑ x∈sheets w,(x.1:ℤ))= ∑ x∈sheets w,(x.2.2.2:ℤ):=by
    let sw:Cell→Cell:=fun (b,c,d,s)=> (s,c,d,b)
    have h: ∀ x∈sheets w,sw x∈sheets w:=by
      rintro ⟨b,c,d,s⟩ hx
      rw [q29] at hx
      rw [show sw (b,c,d,s)=(s,c,d,b) by rfl,q29]
      omega
    refine sum_nbij' sw sw h h ?_ ?_ ?_ <;> rintro ⟨b,c,d,s⟩ _ <;> rfl
  have hm:(w:ℤ)*count w= ∑ _∈sheets w,(w:ℤ):=by
    rw [sum_const,nsmul_eq_mul,mul_comm]; rfl
  rw [eq_sub_iff_add_eq,←q531,hm,slope]
  have hz:=sub_eq_zero.mpr hh
  rw [←sum_sub_distrib] at hz
  conv_rhs=> rw [←add_zero (∑ _∈sheets w,(w:ℤ)),←hz]
  rw [←sum_add_distrib,←sum_add_distrib]
  refine sum_congr rfl ?_
  rintro ⟨b,c,d,s⟩ hx
  rw [q29] at hx
  simp only [degMark,prefixDegree]
  omega
theorem r_eq (w:ℕ) :
    (∑ x∈cells w,(x.1:ℤ))+ ∑ x∈pos w,(x.1:ℤ) =
      slope w - momentN 1 w:=by
  have hm:M 3*G 2*G 2*G 1*(1+R 1)=G 1*G 2*M 3*G 1:=by
    rw [oneTwo]; ring
  have h0:R 0=1:=rune_zero
  have hc (a:ℕ):pick w 0 (M 3*G 2*G 2*G 1*R a) =
      ∑ x∈face w a 3 2 2 1,(x.1:ℤ):=by
    simpa only [seq_one,seq_nat (by decide:0<3),natZ,unitZ,mul_one,R] using
      marks (by decide:0<3) (by decide:0<2) (by decide:0<2) (by decide:0<1)
        w a natZ unitZ unitZ unitZ
  have hd:pick w 0 (G 1*G 2*M 3*G 1*R 0)= ∑ x∈sheets w,(x.2.2.1:ℤ):=by
    simpa only [seq_one,seq_nat (by decide:0<3),natZ,unitZ,one_mul,mul_one,R,sheets] using
      marks (by decide:0<1) (by decide:0<2) (by decide:0<3) (by decide:0<1)
        w 0 unitZ unitZ natZ unitZ
  have h:=congrArg (pick w 0) hm
  have ht:=hc 0
  rw [h0,mul_one] at ht hd
  rw [mul_add,mul_one,map_add,ht,hc,hd] at h
  have hx:=mapT w 1 0 (fun x=> (x.1:ℤ))
  rw [pos_iff] at hx
  rw [hx] at h
  refine h.trans ?_
  rw [slope,←q531,←sum_sub_distrib]
  refine sum_congr rfl fun x _=> ?_
  simp only [prefixDegree,degMark]
  omega
end Aster71.Trim
end
section
set_option autoImplicit false
namespace Aster71.Trim
open Finset Biv Contact
open scoped Classical
variable {a b c d e i j k l m n r s t u w x y z:ℕ}
def skew (x:Cell):ℤ:=(x.2.2.1:ℤ)-x.2.1
def flipYZ:Cell→Cell:=fun (r,y,z,u)=> (r,z,y,u)
theorem q524 {S:Finset Cell} (h: ∀ x∈S,flipYZ x∈S) :
    ∑ x∈S,skew x=0:=by
  have hh:(∑ x∈S,(x.2.2.1:ℤ))= ∑ x∈S,(x.2.1:ℤ):=by
    refine sum_nbij' flipYZ flipYZ h h ?_ ?_ ?_ <;> rintro ⟨r,y,z,u⟩ _ <;> rfl
  unfold skew
  rw [sum_sub_distrib,hh,sub_self]
theorem q513 (n:ℕ): ∀ x∈cells n,flipYZ x∈cells n:=by
  rintro ⟨r,y,z,u⟩ hx
  rw [q14] at hx
  rw [flipYZ,q14]
  omega
theorem q1006 (n:ℕ): ∀ x∈pos n,flipYZ x∈pos n:=by
  rintro ⟨r,y,z,u⟩ hx
  rw [pos,mem_filter] at hx ⊢
  exact ⟨q513 n _ hx.1,hx.2⟩
theorem q1023 (hh:2*e+2*n≤x) :
    tails n e x=((x:ℤ)-2*e-n)*count n - (slope n - momentN 1 n):=by
  let L:=(x:ℤ)-2*e-n
  have ha:(∑ p∈cells n,tailA x e p) =
      L*(∑ _∈cells n,(1:ℤ)) - ∑ p∈cells n,(p.1:ℤ) +
      (∑ p∈cells n,skew p)+ ∑ p∈cells n,bias p:=by
    rw [mul_sum,←sum_sub_distrib,←sum_add_distrib,←sum_add_distrib]
    refine sum_congr rfl ?_
    rintro ⟨r,y,z,u⟩ hp
    rw [q14] at hp
    simp only [mul_one,L,tailA,skew,bias]
    omega
  have hb:(∑ p∈pos n,tailB x e p) =
      L*(∑ _∈pos n,(1:ℤ)) - ∑ p∈pos n,(p.1:ℤ) +
      (∑ p∈pos n,skew p) - ∑ p∈pos n,bias p:=by
    rw [mul_sum,←sum_sub_distrib,←sum_add_distrib,←sum_sub_distrib]
    refine sum_congr rfl ?_
    rintro ⟨r,y,z,u⟩ hp
    rw [pos,mem_filter,q14] at hp
    simp only [mul_one,L,tailB,skew,bias]
    omega
  rw [tails,ha,hb,q508,q524 (q513 _),q524 (q1006 _),←r_eq,←q511]
  unfold L
  ring
theorem q999 (hh:2*k+2*n≤x) :
    (correction n k x:ℤ) =
      (k+1:ℤ)*(((x:ℤ)-k-n)*count n - (slope n - momentN 1 n)):=by
  rw [←q527]
  have he (e:ℕ) (he:e∈range (k+1)) :
      tails n e x=origin (x+1) e*count n-((n:ℤ)*count n+slope n-momentN 1 n):=by
    rw [q1023 (by rw [mem_range] at he;omega),origin]
    push_cast
    ring
  rw [sum_congr rfl he,sum_sub_distrib,←sum_mul,q516,sum_const,card_range,nsmul_eq_mul]
  push_cast
  ring
end Aster71.Trim
end
section
set_option autoImplicit false
namespace Aster71.Trim
open Finset Biv Contact
open scoped Classical
variable {a b c d e i j k l m n r s t u w x y z:ℕ}
noncomputable def add3 (k:ℕ) (p:Shape):Shape:=p+Finsupp.single 3 k
noncomputable def sub3 (k:ℕ) (p:Shape):Shape:=p - Finsupp.single 3 k
theorem slot3 (p:Shape) (k:ℕ):add3 k p 3=p 3+k:=by
  simp [add3]
theorem q158 (p:Shape) (k:ℕ):(add3 k p).degree=p.degree+k:=by
  simp [add3,Finsupp.degree_single]
theorem q324 (p:Shape) (k:ℕ):ord (add3 k p)=ord p+3*k:=by
  rw [ord_eq,ord_eq,slot3]
  simp only [add3,Finsupp.add_apply,Finsupp.single_apply]
  norm_num
  omega
theorem q1022 (p:Shape) (k:ℕ):sub3 k (add3 k p)=p:=by
  exact add_tsub_cancel_right _ _
theorem q507 (p:Shape) (h:k≤p 3):add3 k (sub3 k p)=p:=by
  apply tsub_add_cancel_of_le
  intro j
  by_cases hj:j=3
  · subst j
    simpa using h
  · simp [Ne.symm hj]
theorem q220 (hw:3*k+n+3=w) (ha:k<a) {M:Type} [AddCommMonoid M]
    (f:Shape→M) :
    ∑ p∈Contact.entries a w w,f p= ∑ p∈Contact.entries a w k,f p +
      ∑ p∈Contact.entries (a-k-1) n n,f (add3 (k+1) p):=by
  have he:(Contact.entries a w w).filter (fun p=> p 3≤k)=Contact.entries a w k:=by
    ext p
    simp only [mem_filter,entry]
    omega
  rw [←sum_filter_add_sum_filter_not (Contact.entries a w w) (fun p=> p 3≤k),he]
  congr 1
  symm
  have hd (p:Shape) (hp:p∈(Contact.entries a w w).filter fun p=> ¬ p 3≤k) :
      add3 (k+1) (sub3 (k+1) p)=p:=q507 p (by have:=(mem_filter.mp hp).2;omega)
  refine sum_nbij' (add3 (k+1)) (sub3 (k+1)) ?_ ?_ (fun _ _=> q1022 ..) hd ?_
  · intro p hp
    simp only [mem_filter,entry,slot3,q158,q324] at hp ⊢
    omega
  · intro p hp
    have h:=hd p hp
    have ho:=q324 (sub3 (k+1) p) (k+1)
    have he:=q158 (sub3 (k+1) p) (k+1)
    rw [h] at ho he
    rw [entry]
    rw [mem_filter,entry] at hp
    have hv:=ord_eq (sub3 (k+1) p)
    omega
  · intro p _
    rfl
end Aster71.Trim
end
section
set_option autoImplicit false
namespace Aster71.Trim
open Finset Biv Contact
open scoped Classical
variable {a b c d e i j k l m n r s t u w x y z:ℕ}
theorem q1019 (ha:w≤a) :
    (sizeBox a w:ℤ)=((a:ℤ)+1)*count w - momentN 1 w:=by
  have hh:sizeBox a w+momentN 1 w=(a+1)*count w:=by
    rw [q215,←q21 (by decide)]
    have he:(a+1)*count w= ∑ _∈sheets w,(a+1):=by
      rw [sum_const,smul_eq_mul,mul_comm]; rfl
    rw [he,←sum_add_distrib]
    refine sum_congr rfl fun p hp=> ?_
    have:=(q89 hp).trans ha
    rw [pow_one]
    omega
  rw [eq_sub_iff_add_eq]
  exact_mod_cast hh
theorem q1000 (ha:2*w≤a) (hw:3*k+n+3=w) (hm:m=a+2*w) :
    (cost a w k m:ℤ)=(cost a w w m:ℤ)-cost (a-k-1) n n m +
      (k+1:ℤ)*sizeBox (a-k-1) n:=by
  have he:(arg w m a k:ℤ)-k-n=(m:ℤ)-a-1:=by
    unfold arg;omega
  rw [q510 ha (by omega) (by omega) hw,middle,
    q999 (by unfold arg;omega),he,q1019 (by omega:n≤a-k-1)]
  rw [show ((a-k-1:ℕ):ℤ)=(a:ℤ)-k-1 by omega]
  ring
theorem q998 (ha:2*w≤a) (hw:3*k+n+3=w) (hd:d*a≤m) :
    (columns a w k d m:ℤ)=(columns a w w d m:ℤ) - columns (a-k-1) n n d m +
      d*(k+1:ℤ)*sizeBox (a-k-1) n:=by
  have ht:columns a w w d m+d*(k+1)*sizeBox (a-k-1) n =
      columns a w k d m+columns (a-k-1) n n d m:=by
    have hs:d*(k+1)*sizeBox (a-k-1) n =
        ∑ _∈Contact.entries (a-k-1) n n,d*(k+1):=by
      rw [sum_const,smul_eq_mul,mul_comm];rfl
    unfold columns
    rw [q220 hw (by omega),hs,add_assoc,←sum_add_distrib]
    congr 1
    refine sum_congr rfl fun p hp=> ?_
    have hb:=(entry.mp hp).1
    have hc:=(Nat.mul_le_mul_left d (show p.degree+(k+1)≤a by omega)).trans hd
    rw [q158,Nat.mul_add]
    rw [Nat.mul_add] at hc
    omega
  have ht':=congrArg (Nat.cast:ℕ→ℤ) ht
  push_cast at ht'
  omega
theorem balance (ha:2*w≤a) (hw:3*k+n+3=w) (hm:m=a+2*w)
    (hf:costFast a w m=m*massFast a w-1*degFast a w)
    (ht:costFast (a-k-1) n m=m*massFast (a-k-1) n-1*degFast (a-k-1) n) :
    cost a w k m≤columns a w k 1 m:=by
  apply Int.ofNat_le.mp
  rw [q1000 ha hw hm,q998 ha hw (by omega),
    cost_fast (by omega:w≤a),cost_fast (by omega:n≤a-k-1),hf,ht,
    linear_fast (by omega:w≤a) (by omega),linear_fast (by omega:n≤a-k-1) (by omega)]
  simp only [Nat.cast_one,one_mul]
  exact le_rfl
end Aster71.Trim
end
section
set_option autoImplicit false
namespace Aster71.Trim
open Finset Biv Contact
open scoped Classical
variable {a b c d e i j k l m n r s t u w x y z:ℕ}
def price (a w k m:ℕ):ℤ:=
  let K:=k+1
  let n:=w-3*K
  (costFast a w m:ℤ) - costFast (a-K) n m +
    K*(((m:ℤ)-K)*momentN 0 n-((n:ℤ)*momentN 0 n-momentN 1 n))
noncomputable def errorFix (a w k m:ℕ):=correction (w-3*(k+1)) k (arg w m a k)
theorem q120 (ha:2*w≤a) (hw:3*(k+1)≤w) (hm:4*w≤3*m) (ht:3*w≤2*m+k) :
    (cost a w k m:ℤ)=price a w k m - errorFix a w k m:=by
  rw [q510 ha hm ht (n:=w-3*(k+1)) (by omega),middle,price,errorFix,
    cost_fast (by omega:w≤a),cost_fast (by omega:w-3*(k+1)≤a-k-1),slope_eq,q1001]
  simp only [Nat.sub_sub,Nat.cast_add,Nat.cast_one]
end Aster71.Trim
end
end
