import ProximityPrize.SubmissionLower.Solve14Bank
import ProximityPrize.SubmissionLower.LowGlue
import ProximityPrize.SubmissionLower.Proof05Linear

/-!
# Early incidence over the original generic field

The finite head represents the whole delay-at-most-ten locus at rational
marks. Changing representatives, passing to a physical row, saturating
on the graph and using the lower section preserve the indicated fibres.
No disjointness is required between distinct factors.
-/
set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option maxRecDepth 12000
set_option backward.isDefEq.respectTransparency false

variable [regime87 : ContactRegime87]

namespace Koala6979.Solve14
noncomputable section
open Finset
open scoped Classical
open P1 (K I)
open K1_13 (Geom Row shape extend atJet TrueWeightLE PoleData)
open K1_13_6 (GenericField separant)
open Koala6978.Jet4.Subcase2bCore (shape4 shape4_b_eq)
open Koala6978.Jet4.AlgGeo (cycleWeight)
open MvPolynomial (pderiv)
open Join03 (Head mark incident delay)
open Part23 (pairIdeal four delta)
open Proof04 (rowMap deg idx slope direct_pos)
open Proof05 (Represents)

local instance:CharP Geom K1.p:=charP_of_injective_ringHom K1_13.embed.injective K1.p
local instance:CharP (Polynomial Geom) K1.p:=
  charP_of_injective_ringHom (Polynomial.C_injective (R:=Geom)) K1.p
local instance:CharP GenericField K1.p:=
  charP_of_injective_ringHom (IsFractionRing.injective (Polynomial Geom) GenericField) K1.p

variable {Γ Δ E:Labels} {w:I → K} {s:Scalar}
  {H:Head w} {f:Four} {F:Row 4} {a:K}

def genericUnion (w:I → K) (Γ E:Labels) (s:Scalar):Labels:=
  (Γ \ E).filter fun a =>
    ∃ f:Four,Irreducible f ∧ 0 < (shape4 f).t ∧ delay w f ≤ (if 9 ≤ (shape4 f).j ∧ (shape4 f).j≠11 then 14 else 13) ∧ f ∈ mark s a

private theorem product_mem_iff (S:Finset Four) (P:Ideal Four) (hp:P.IsPrime) :
    (∏ f ∈ S,f) ∈ P ↔ ∃ f ∈ S,f ∈ P:=by
  refine ⟨?_,fun ⟨f,hf,h⟩ => P.mem_of_dvd (dvd_prod_of_mem (fun g:Four => g) hf) h⟩
  induction S using Finset.induction_on with
  | empty =>
    intro h
    rw [prod_empty] at h
    exact (hp.ne_top (P.eq_top_of_isUnit_mem h isUnit_one)).elim
  | @insert f S hf ih =>
    rw [prod_insert hf]
    intro h
    rcases hp.mem_or_mem h with h₁ | h₂
    · exact ⟨f,mem_insert_self _ _,h₁⟩
    · obtain ⟨g,hg,hm⟩:=ih h₂
      exact ⟨g,mem_insert_of_mem hg,hm⟩

theorem head_product (H:Head w) (Γ E:Labels) (s:Scalar) :
    H.factors.biUnion (incident Γ E s) = incident Γ E s H.product:=by
  ext a
  rw [mem_biUnion]
  change _ ↔ a ∈ (Γ \ E).filter (fun a => H.product ∈ mark s a)
  rw [mem_filter]
  refine ⟨fun ⟨f,hf,ha⟩ => ⟨(mem_filter.mp ha).1,
    (product_mem_iff H.factors _ (Join03.mark_prime s a)).mpr ⟨f,hf,(mem_filter.mp ha).2⟩⟩,?_⟩
  rintro ⟨ha,h⟩
  obtain ⟨f,hf,hm⟩:= (product_mem_iff H.factors _ (Join03.mark_prime s a)).mp h
  exact ⟨f,hf,mem_filter.mpr ⟨ha,hm⟩⟩

theorem generic_eq (full:H.Full) (Γ E:Labels) (s:Scalar) :
    genericUnion w Γ E s = H.factors.biUnion (incident Γ E s):=by
  ext a
  rw [genericUnion,mem_filter,mem_biUnion]
  constructor
  · rintro ⟨ha,f,hi,ht,hd,hm⟩
    obtain ⟨g,hg,h⟩:= (product_mem_iff H.factors _ (Join03.mark_prime s a)).mp
      ((mark s a).mem_of_dvd (full f hi ht hd) hm)
    exact ⟨g,hg,mem_filter.mpr ⟨ha,h⟩⟩
  · rintro ⟨f,hf,ha⟩
    exact ⟨(mem_filter.mp ha).1,f,H.irr f hf,(H.top f hf).1,(Nat.find_min' (Join03.delay_exists w f) (H.selected f hf)),
      (mem_filter.mp ha).2⟩

def regular (Γ E:Labels) (s:Scalar) (f:Four):=
  (incident Γ E s f).filter fun a => pderiv 3 f ∉ mark s a

def singular (Γ E:Labels) (s:Scalar) (f:Four):=
  (incident Γ E s f).filter fun a => pderiv 3 f ∈ mark s a

theorem split_incident (Γ E:Labels) (s:Scalar) (f:Four) :
    incident Γ E s f = singular Γ E s f ∪ regular Γ E s f:=by
  ext a
  simp only [singular,regular,mem_union,mem_filter]
  by_cases h:pderiv 3 f ∈ mark s a <;> simp [h]

theorem split_count (Γ E:Labels) (s:Scalar) (f:Four) :
    (incident Γ E s f).card = (singular Γ E s f).card + (regular Γ E s f).card:=
  (card_filter_add_card_filter_not (s:=incident Γ E s f)
    (fun a => pderiv 3 f ∈ mark s a)).symm

theorem incident_sub (Γ E:Labels) (s:Scalar) (f:Four):incident Γ E s f ⊆ Γ:=
  (filter_subset _ _).trans sdiff_subset

theorem row_iff (h:Represents f F) (s:Scalar) (a:K) :
    atJet F (extend (s a)) = 0 ↔ f ∈ mark s a:=by
  obtain ⟨u,hu,e⟩:=h.eq
  rw [← Proof05.row_mem,e]
  exact Ideal.unit_mul_mem_iff_mem _ ((isUnit_iff_ne_zero.mpr hu).map MvPolynomial.C)

theorem slope_iff (h:Represents f F) (s:Scalar) (a:K) :
    atJet (slope F) (extend (s a)) = 0 ↔ pderiv 3 f ∈ mark s a:=by
  have hc: ((3+1:ℕ):Polynomial Geom) ≠ 0:=fun e =>
    (show 3+1 < K1.p by decide).not_ge (Nat.le_of_dvd (by decide)
      ((CharP.cast_eq_zero_iff (Polynomial Geom) K1.p (3+1)).mp e))
  have he:atJet (slope F) (extend (s a)) =
      ((3+1:ℕ):Polynomial Geom) * atJet (separant F) (extend (s a)):=by
    unfold atJet Proof04.slope separant
    rw [map_mul,MvPolynomial.eval_C] <;> rfl
  obtain ⟨u,hu,e⟩:=h.eq
  rw [he,mul_eq_zero,or_iff_right hc,← Proof05.row_mem,Proof05.row_sep,e,
    MvPolynomial.pderiv_mul,MvPolynomial.pderiv_C,zero_mul,zero_add]
  exact Ideal.unit_mul_mem_iff_mem _ ((isUnit_iff_ne_zero.mpr hu).map MvPolynomial.C)

theorem Pair.regular_iff (A:Pair Γ E s) (h:Represents f F) :
    a ∈ regular Γ E s f ↔ a ∈ Γ \ E ∧ Through s F (Solve14.original A.u) a:=by
  simp only [regular,incident,mem_filter]
  rw [and_assoc]
  refine and_congr_right fun ha => ?_
  rw [A.through_iff ha,row_iff h]
  exact and_congr_right fun _ => (not_congr (slope_iff h s a)).symm

theorem singular_iff :
    a ∈ singular Γ E s f ↔ a ∈ Γ \ E ∧
      ∃ P ∈ (pairIdeal f (pderiv 3 f)).minimalPrimesFinset,P ≤ mark s a:=by
  letI:=Join03.mark_prime s a
  simp only [singular,incident,mem_filter]
  rw [and_assoc]
  refine and_congr_right fun _ => ?_
  have e:pairIdeal f (pderiv 3 f) ≤ mark s a ↔
      f ∈ mark s a ∧ pderiv 3 f ∈ mark s a:=by
    rw [pairIdeal,sup_le_iff,Ideal.span_singleton_le_iff_mem,Ideal.span_singleton_le_iff_mem]
  rw [← e]
  constructor
  · intro h
    obtain ⟨P,hP,hle⟩:=Ideal.exists_minimalPrimes_le h
    exact ⟨P,Ideal.mem_minimalPrimesFinset.mpr hP,hle⟩
  · rintro ⟨P,hP,h⟩
    exact (Ideal.mem_minimalPrimesFinset.mp hP).le.trans h

/-- The regular and singular targets use the same primes as the two
mixed-size sums. The comparison also holds with shared or repeated
labels in fibres of different irreducibles. -/
def sites (Γ E:Labels) (s:Scalar) (u:Solve14.SectionData) (f:Four) (F:Row 4):Labels:=
  (Γ \ E).filter fun a => Through s F u a ∨
    ∃ P ∈ (pairIdeal f (pderiv 3 f)).minimalPrimesFinset,P ≤ mark s a

theorem Pair.sites_eq (A:Pair Γ E s) (h:Represents f F) :
    sites Γ E s (Solve14.original A.u) f F = incident Γ E s f:=by
  rw [split_incident]
  ext a
  simp only [sites,mem_filter,mem_union,singular_iff,A.regular_iff h]
  exact ⟨fun ⟨ha,hp⟩ => hp.elim (fun p => Or.inr ⟨ha,p⟩) (fun p => Or.inl ⟨ha,p⟩),
    fun hp => hp.elim (fun h => ⟨h.1,Or.inr h.2⟩) (fun h => ⟨h.1,Or.inl h.2⟩)⟩

theorem Pair.actual_union (A:Pair Γ E s) (full:H.Full) (rows:Four → Row 4)
    (rep: ∀ f ∈ H.factors,Represents f (rows f)) :
    genericUnion w Γ E s = H.factors.biUnion (fun f => sites Γ E s (Solve14.original A.u) f (rows f)):=by
  rw [generic_eq full]
  ext a
  rw [mem_biUnion,mem_biUnion]
  exact exists_congr fun f => and_congr_right fun hf => by rw [A.sites_eq (rep f hf)]

theorem early_sum (H:Head w) (Γ E:Labels) (s:Scalar) (p:ℕ → ℕ → ℕ)
    (first: ∀ f ∈ H.factors,(incident Γ E s f).card ≤ p (shape4 f).b (shape4 f).j)
    (merge: ∀ x y u v,H.state x y → H.state u v → H.state (x+u) (y+v) →
      p x y + p u v ≤ p (x+u) (y+v)) :
    (∑ f ∈ H.factors,(incident Γ E s f).card) ≤ p (shape4 H.product).b (shape4 H.product).j:=by
  rw [H.shape.1,H.shape.2.1]
  exact Part28.early_bound H.factors (fun f => (shape4 f).b) (fun f => (shape4 f).j)
    (fun f => (incident Γ E s f).card) H.state p
    (fun S sub => ⟨H.feasible S sub,S,sub,rfl,rfl⟩) first merge

theorem generic_bound (full:H.Full) (Γ E:Labels) (s:Scalar) (p:ℕ → ℕ → ℕ)
    (first: ∀ f ∈ H.factors,(incident Γ E s f).card ≤ p (shape4 f).b (shape4 f).j)
    (merge: ∀ x y u v,H.state x y → H.state u v → H.state (x+u) (y+v) →
      p x y + p u v ≤ p (x+u) (y+v)) :
    (genericUnion w Γ E s).card ≤ p (shape4 H.product).b (shape4 H.product).j:=by
  rw [generic_eq full]
  exact card_biUnion_le.trans (early_sum H Γ E s p first merge)

theorem linear (hm:Part19.Messages6979 w Γ s) (hf:f ∈ H.factors)
    (hb: (shape4 f).b ≤ 1): (incident Γ E s f).card ≤ 8:=
  Proof05.linear_fibre hm (incident_sub Γ E s f) (H.irr f hf) hb
    (H.top f hf).1 (fun _ ha => (mem_filter.mp ha).2)

theorem shape_deg (f:Four): (shape4 f).b = deg f:=shape4_b_eq f

theorem index_lower (hf:f ∈ H.factors):3 ≤ (shape4 f).j:=
  (Proof04.support_range (f:=f) (H.top f hf).1).1

theorem singular_sizes (hf:f ∈ H.factors) (hb:0 < deg f) :
    let J:=pairIdeal f (pderiv 3 f)
    (∀ P ∈ J.minimalPrimesFinset,P.height = 2) ∧
    ∑ P ∈ J.minimalPrimesFinset,(cycleWeight J P:ℝ) *
      delta (four.along GenericField _ (direct_pos hb (idx f))) P 2 ≤
        Proof04.Y (deg f) (idx f):=
  Proof04.singular (H.irr f hf).prime (H.top f hf).1 (H.top f hf).2 hb

theorem representative_shape (h:Represents f F):shape4 (rowMap F) = shape4 f:=
  (Proof05.row_shape F).trans h.shape_eq

theorem row_deg (h:Represents f F):deg (rowMap F) = (shape4 f).b:=
  (shape_deg _).symm.trans (congrArg K1_13.Shape.b (representative_shape h))

theorem row_idx (h:Represents f F):idx (rowMap F) = (shape4 f).j:=
  congrArg K1_13.Shape.j (representative_shape h)

theorem Geometry.reindex {u:Solve14.SectionData} {b j b' j' :ℕ}
    {hb:2 ≤ b} {hj:3 ≤ j} (h:Geometry F u hb hj)
    (eb:b = b') (ej:j = j') (hb' :2 ≤ b') (hj' :3 ≤ j') :
    Geometry F u hb' hj' :=by
  subst b' j'
  exact h

theorem Pair.early_geometry (A:Pair Γ E s) (hf:f ∈ H.factors)
    (h:Represents f F) (hb:2 ≤ (shape4 f).b) (hj:3 ≤ (shape4 f).j) :
    Geometry F (Solve14.original A.u) hb hj:=by
  obtain ⟨W,hn,hW,_⟩:=Part21.deep_generator w
  have hd:f ∣ H.product:=dvd_prod_of_mem (fun g:Four => g) hf
  have hp:f^276 ∣ Part21.generic W:=
    (pow_dvd_pow_of_dvd hd 276).trans (H.early 290 W hW)
  have ht:0 < F.degreeOf 3:=by
    change 0 < (shape F).t
    rw [h.shape_eq]
    exact (H.top f hf).1
  have dv:rowMap F ∣ Part21.generic W:=
    h.dvd.trans ((dvd_pow_self f (by decide:276 ≠ 0)).trans hp)
  have hbox:=Join03.columns_fits
    (Part21.support_spanAt (w:=w) (t:=Part21.limit 290) (Part21.generator_mem hW))
  have hgeo:=A.geometry h.irr ht (Proof05.row_nonzero hn) dv hbox
    (by rw [row_deg h]; exact hb) (by rw [row_idx h]; exact hj)
  exact hgeo.reindex (row_deg h) (row_idx h) hb hj

theorem physical (hf:f ∈ H.factors) (h:Represents f F) :
    (shape4 f).b ≤ 116 ∧ TrueWeightLE F 31140849 ∧ TrueWeightLE F (K1.p-1):=by
  obtain ⟨W,hn,hW,_⟩:=Part21.deep_generator w
  have hd:f ^ 276 ∣ Part21.generic W:=
    (pow_dvd_pow_of_dvd (dvd_prod_of_mem (fun g:Four => g) hf) 276).trans
      (H.early 290 W hW)
  obtain ⟨_,hb,hl,hp⟩:=h.early_weight (H.top f hf).1 hn hd
    (Part21.generator_weight (r:=290) hW) (Part21.generator_shape hW).1
  rw [h.shape_eq] at hb
  exact ⟨hb,hl,hp⟩

end
end Koala6979.Solve14
