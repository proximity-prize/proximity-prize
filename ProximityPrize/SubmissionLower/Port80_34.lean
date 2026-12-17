import ProximityPrize.SubmissionLower.Pack_K1_14_3_2_7Proof
import ProximityPrize.SubmissionLower.R6966ProofPadeCoverage
import ProximityPrize.SubmissionLower.R6966ProofTerminalProjection
import Mathlib.RingTheory.Polynomial.UniqueFactorization

/-! Terminal graph branch of the middle and upper 6980 windows. -/
namespace Koala6980.Part34
noncomputable section
open Polynomial Finset
open K1 (K)
open K1_14 (Jet Equation Seeds FX Shape Banks SeedBound jetAt atMark atX seedHasse)
open K1_14_3 (Surface Parent SeedClosure SeedField OrderAt OnSeedFibre ProjectedProduct
  seedGeneric fibrePoint fibreRow RowCaps)
open Research6966.Pade
open Research6966.TerminalProjection (cleared)
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 900000
set_option maxRecDepth 5000
set_option maxSynthPendingDepth 16
set_option backward.isDefEq.respectTransparency false

section Selections
variable {k:Type*} [Field k] [DecidableEq k]

/-- Upgrade a uniform descended control to the actual miss allowance at its
degree. The padding retains the offending slopes even at shared ordinates. -/
theorem sharpenControl {sheet:k → k → Prop} {e c:ℕ} (limit:ℕ → ℕ)
    (gap:2*c < e)
    (start: ∃ (s:Finset k) (v:k → k),s.card = e ∧ ∀ x ∈ s,sheet x (v x))
    (tests: ∀ (s:Finset k) (v:k → k),s.card = e → (∀ x ∈ s,sheet x (v x)) →
      ∃ G:Row k,G.primitive ∧ (misses G v s).card + G.graphDegree ≤ c ∧
        (misses G v s).card ≤ limit G.graphDegree)
    {F:Row k} (fp:F.primitive) (ctl:Controls F sheet c) :
    Controls F sheet (limit F.graphDegree + F.graphDegree):=by
  intro t w bad
  obtain ⟨s,v,size,known⟩:=start
  have few:=ctl t w bad
  have room:e - t.card ≤ (s \ t).card:=by
    have h:=card_sdiff_add_card_inter s t
    have l:=card_le_card (show s ∩ t ⊆ t from inter_subset_right)
    omega
  obtain ⟨r,sub,cr⟩:=exists_subset_card_eq room
  have dis:Disjoint t r:=disjoint_left.mpr fun x hx hr => (mem_sdiff.mp (sub hr)).2 hx
  let a:=t ∪ r
  let u:=fun x:k => if x ∈ t then w x else v x
  have ca:a.card = e:=by
    dsimp only [a]
    rw [card_union_of_disjoint dis,cr]
    omega
  have sel: ∀ x ∈ a,sheet x (u x):=by
    intro x hx
    by_cases ht:x ∈ t
    · simpa only [u,ite_eq_left ht] using (bad x ht).1
    · have hr:= (mem_union.mp hx).resolve_left ht
      simpa only [u,ite_eq_right ht] using known x (mem_sdiff.mp (sub hr)).1
  obtain ⟨G,gp,gc,sharp⟩:=tests a u ca sel
  let one:k → k → Prop:=fun x z => x ∈ a ∧ z = u x
  have fc:Controls F one c:=by
    intro b f h
    apply ctl b f
    intro x hx
    obtain ⟨⟨ha,eq⟩,err⟩:=h x hx
    exact ⟨eq.symm ▸ sel x ha,err⟩
  have gc' :Controls G one c:=by
    intro b f h
    have sub' :b ⊆ misses G u a:=by
      intro x hx
      obtain ⟨⟨ha,eq⟩,err⟩:=h x hx
      exact mem_filter.mpr ⟨ha,by simpa only [Row.err,eq] using err⟩
    exact (Nat.add_le_add_right (card_le_card sub') _).trans gc
  obtain ⟨z,zn,rfl⟩:=Research6966.Pade.unique_control one e c gap
    ⟨a,u,ca,fun _ hx => ⟨hx,rfl⟩⟩ fp gp fc gc'
  have sub' :t ⊆ misses (F.scale z) u a:=by
    intro x hx
    refine mem_filter.mpr ⟨mem_union_left _ hx,?_⟩
    rw [Row.err_scale]
    exact mul_ne_zero zn (by simpa only [Row.err,u,ite_eq_left hx] using (bad x hx).2)
  rw [Row.degree_scale F zn] at sharp
  exact Nat.add_le_add_right ((card_le_card sub').trans sharp) _

end Selections

/-- The outer indeterminate represents slope. Its coefficients are equations
in the ordinate, kept even at a singular mark. -/
def graph (d n:Equation):Jet:=
  C d * Polynomial.X (R:=Equation) - C n

private theorem graph_coeff_one (d n:Equation): (graph d n).coeff 1 = d:=by
  rw [graph,coeff_sub,coeff_C_mul]
  simp

private theorem graph_coeff_zero (d n:Equation): (graph d n).coeff 0 = -n:=by
  rw [graph,coeff_sub,coeff_C_mul]
  simp

def owners (S:Finset Surface) (d n:Equation):=
  S.filter fun q => graph d n ∈ q.asIdeal

def others (S:Finset Surface) (d n:Equation):=
  S.filter fun q => graph d n ∉ q.asIdeal

variable {S:Finset Surface} {d n H J f:Equation}

section Sheets
variable {k:Type*} [Field k] (ι:k →+* SeedClosure)

/-- Use the separable chart by taking its inclusion as ι. -/
def sheet (S:Finset Surface) (y v:k):Prop:=
  ∃ q ∈ S,OnSeedFibre q (ι y) (ι v)

/-- The projection input is independent of any choice of graph or bank.
It is the conclusion of projected_sheets with sheets_iff applied. -/
def Projections (S:Finset Surface):Prop:=
  ∀ T ⊆ S,T.Nonempty → ∃ (g:Equation) (t:Finset k) (v:k → k),
    ProjectedProduct T g ∧ t.card = g.natDegree ∧ ∀ y ∈ t,sheet ι T y (v y)

/-- Native denominator clearing multiplies both coefficients by one scalar. -/
structure Lifted (F:Row k) (d n:Equation):Prop where
  primitive: (graph d n).IsPrimitive
  scales: ∃ c:SeedClosure,c ≠ 0 ∧
    d.map seedGeneric = C c * F.a.map ι ∧ n.map seedGeneric = C c * F.b.map ι

variable {ι} {F:Row k}

/-- Extract both coefficients from the native fibre identity. Equality of
the input polynomial with the graph is retained for ideal membership. -/
theorem lifted_of_native {P:Jet} (prim:P.IsPrimitive) {c:SeedClosure} (nz:c ≠ 0)
    (eq:fibreRow P = C (C c) *
      (C (F.a.map ι) * Polynomial.X (R:=Polynomial SeedClosure) - C (F.b.map ι))) :
    P = graph (P.coeff 1) (-P.coeff 0) ∧ Lifted ι F (P.coeff 1) (-P.coeff 0):=by
  have da: (P.coeff 1).map seedGeneric = C c * F.a.map ι:=by
    have h:=congrArg (fun Q:K1_14_3.FibreJet => Q.coeff 1) eq
    simpa [fibreRow,coeff_C_mul] using h
  have nb: (-P.coeff 0).map seedGeneric = C c * F.b.map ι:=by
    have h:=congrArg (fun Q:K1_14_3.FibreJet => -Q.coeff 0) eq
    simpa [fibreRow,coeff_C_mul] using h
  have inj:Function.Injective seedGeneric:=
    (algebraMap SeedField SeedClosure).injective.comp (IsFractionRing.injective Seeds SeedField)
  have id:P = graph (P.coeff 1) (-P.coeff 0):=by
    apply map_injective (mapRingHom seedGeneric) (map_injective seedGeneric inj)
    change fibreRow P = _
    rw [eq]
    simp only [graph,Polynomial.map_sub,Polynomial.map_mul,Polynomial.map_C,Polynomial.map_X,
      coe_mapRingHom,da,nb,map_mul,mul_sub,mul_assoc]
  refine ⟨id,?_,c,nz,da,nb⟩
  rw [← id]
  exact prim

theorem owner_iff (lift:Lifted ι F d n) {q:Surface} {y v:k}
    (pt:OnSeedFibre q (ι y) (ι v)) :
    graph d n ∈ q.asIdeal ↔ F.a.eval y * v - F.b.eval y = 0:=by
  obtain ⟨c,nz,da,nb⟩:=lift.scales
  rw [← pt,RingHom.mem_ker]
  change (graph d n).eval₂ (eval₂RingHom seedGeneric (ι y)) (ι v) = 0 ↔ _
  simp only [graph,eval₂_sub,eval₂_mul,eval₂_C,eval₂_X,coe_eval₂RingHom]
  rw [← eval_map,← eval_map,da,nb]
  simp only [eval_mul,eval_C,eval_map_apply,mul_assoc,← mul_sub,
    mul_eq_zero,or_iff_right nz,← map_mul,← map_sub,map_eq_zero_iff ι ι.injective]

end Sheets

/-- Apply the public leading-coefficient condition to a polynomial constant
in slope. It then loses *zero* orders. -/
theorem power_of_fibres (pr:ProjectedProduct S H) {D:Equation} {k:ℕ}
    (roots: ∀ q ∈ S,∀ y v,OnSeedFibre q y v →
      (Polynomial.X (R:=SeedClosure) - C y)^k ∣ D.map seedGeneric):H^k ∣ D:=by
  by_cases z:D = 0
  · simp [z]
  have ord: ∀ q ∈ S,OrderAt q (C D) k:=by
    intro q hq y v pt
    obtain ⟨g,hg⟩:=roots q hq y v pt
    have gen:C (R:=Polynomial SeedClosure) (Polynomial.X (R:=SeedClosure) - C y)
        ∈ fibrePoint y v:=
      Ideal.subset_span (Set.mem_insert _ _)
    simp only [fibreRow,Polynomial.map_C,coe_mapRingHom,hg,map_mul,map_pow]
    exact Ideal.mul_mem_right _ _ (Ideal.pow_mem_pow gen k)
  simpa only [natDegree_C,Nat.sub_zero,leadingCoeff_C] using
    pr.divides_leading (C D) k (C_ne_zero.mpr z) ord

theorem divides (pr:ProjectedProduct S H) {D:Equation}
    (van: ∀ q ∈ S,C D ∈ q.asIdeal):H ∣ D:=by
  have h:H^1 ∣ D:=by
    apply power_of_fibres pr
    intro q hq y v pt
    have h:=van q hq
    rw [← pt,RingHom.mem_ker] at h
    rw [pow_one,dvd_iff_isRoot]
    simpa only [IsRoot,eval_map,K1_14_3.seedFibreEval,coe_eval₂RingHom,eval₂_C] using h
  simpa only [pow_one] using h

/-- Two products can share an ordinate. Their product need only be a multiple
of the full projection. Both divide it individually. -/
structure Split (S:Finset Surface) (d n f H J:Equation) (b:ℕ):Prop where
  onProj:ProjectedProduct (owners S d n) H
  offProj:ProjectedProduct (others S d n) J ∨ others S d n = ∅ ∧ J = 1
  onDvd:H ∣ f
  offDvd:J ∣ f
  covers:f ∣ H * J
  miss:J.natDegree ≤ b
  grade:f.natDegree ≤ H.natDegree + J.natDegree

theorem splitProjection {k:Type*} [Field k] {ι:k →+* SeedClosure} {F:Row k}
    {b:ℕ} (projs:Projections ι S) (full:ProjectedProduct S f)
    (lift:Lifted ι F d n) (large:b < f.natDegree)
    (ctl:Controls F (sheet ι S) (b + F.graphDegree)) :
    ∃ H J,Split S d n f H J b:=by
  have os:others S d n ⊆ S:=filter_subset _ _
  have isub:owners S d n ⊆ S:=filter_subset _ _
  obtain ⟨J,jp,jle⟩: ∃ J:Equation,
      (ProjectedProduct (others S d n) J ∨ others S d n = ∅ ∧ J = 1) ∧
      J.natDegree ≤ b:=by
    by_cases non: (others S d n).Nonempty
    · obtain ⟨J,t,v,jp,card,pts⟩:=projs _ os non
      have bound:=ctl t v (by
        intro y hy
        obtain ⟨q,hq,pt⟩:=pts y hy
        exact ⟨⟨q,os hq,pt⟩,fun eq => (mem_filter.mp hq).2 ((owner_iff lift pt).mpr eq)⟩)
      exact ⟨J,Or.inl jp,by omega⟩
    · exact ⟨1,Or.inr ⟨not_nonempty_iff_eq_empty.mp non,rfl⟩,by simp⟩
  have vanish: ∀ q ∈ others S d n,C J ∈ q.asIdeal:=by
    intro q hq
    rcases jp with p | ⟨empty,_⟩
    · exact p.vanishes q hq
    · rw [empty] at hq
      exact (notMem_empty q hq).elim
  have jn:J ≠ 0:=by
    rcases jp with p | ⟨_,rfl⟩
    · exact p.primitive.ne_zero
    · exact one_ne_zero
  have non: (owners S d n).Nonempty:=by
    by_contra empty
    have rel:f ∣ J:=by
      apply divides full
      intro q hq
      exact vanish q (mem_filter.mpr ⟨hq,fun hit => empty ⟨q,mem_filter.mpr ⟨hq,hit⟩⟩⟩)
    exact large.not_ge ((natDegree_le_of_dvd rel jn).trans jle)
  obtain ⟨H,_,_,hp,_,_⟩:=projs _ isub non
  have cover:f ∣ H*J:=by
    apply divides full
    intro q hq
    rw [map_mul]
    by_cases own:graph d n ∈ q.asIdeal
    · exact Ideal.mul_mem_right _ _ (hp.vanishes q (mem_filter.mpr ⟨hq,own⟩))
    · exact Ideal.mul_mem_left _ _ (vanish q (mem_filter.mpr ⟨hq,own⟩))
  have degree:=natDegree_le_of_dvd cover (mul_ne_zero hp.primitive.ne_zero jn)
  rw [natDegree_mul hp.primitive.ne_zero jn] at degree
  refine ⟨H,J,hp,jp,divides hp (fun q hq => full.vanishes q (isub hq)),?_,cover,jle,degree⟩
  rcases jp with p | ⟨_,rfl⟩
  · exact divides p fun q hq => full.vanishes q (os hq)
  · exact one_dvd _

private theorem ownerGrade {b e:ℕ} (sp:Split S d n f H J b)
    (large:e ≤ f.natDegree):e - b ≤ H.natDegree:=
  Nat.sub_le_of_le_add (large.trans (sp.grade.trans (Nat.add_le_add_left sp.miss H.natDegree)))

section Marks
variable {a h:ℕ} {u:P1.Words} {deleted:Finset K1.I}
  {M:P1.ModelAt h u deleted} {Γ T:Finset K} (F:P1.FamilyAt a M Γ)

def Incident (q:Surface) (z:K):Prop:=
  ∀ P ∈ q.asIdeal,jetAt P (M.label z) (F.scalar z) = 0

/-- Each side keeps original labels and their actual incidents. The weight
identity also counts repeated occurrences of any given label. -/
structure Routing (S:Finset Surface) (d n H J:Equation)
    (T onLabels offLabels:Finset K):Prop where
  onSub:onLabels ⊆ T
  offSub:offLabels ⊆ T
  apart:Disjoint onLabels offLabels
  count:onLabels.card + offLabels.card = T.card
  weight: ∀ w:K → ℕ,(∑ z ∈ onLabels,w z) + (∑ z ∈ offLabels,w z) = ∑ z ∈ T,w z
  owned: ∀ z ∈ onLabels,∃ q ∈ owners S d n,graph d n ∈ q.asIdeal ∧ Incident F q z
  outside: ∀ z ∈ offLabels,∃ q ∈ others S d n,Incident F q z
  roots: ∀ z ∈ onLabels,atMark H (M.label z) (F.scalar z) = 0
  offRoots: ∀ z ∈ offLabels,atMark J (M.label z) (F.scalar z) = 0
  law: ∀ z ∈ onLabels,atMark d (M.label z) (F.scalar z) * atX (F.scalar z).derivative =
    atMark n (M.label z) (F.scalar z)

/-- A mark incident to both kinds of parent is billed to an owner once.
No division by a specialized denominator occurs. -/
theorem route {b:ℕ} (sp:Split S d n f H J b)
    (hits: ∀ z ∈ T,∃ q ∈ S,Incident F q z) :
    ∃ onLabels offLabels,Routing F S d n H J T onLabels offLabels:=by
  let p:K → Prop:=fun z => ∃ q ∈ owners S d n,Incident F q z
  let onLabels:=T.filter p
  let offLabels:=T.filter fun z => ¬ p z
  have yes: ∀ z ∈ onLabels,∃ q ∈ owners S d n,graph d n ∈ q.asIdeal ∧ Incident F q z:=by
    intro z hz
    obtain ⟨q,hq,mark⟩:= (mem_filter.mp hz).2
    exact ⟨q,hq,(mem_filter.mp hq).2,mark⟩
  have no: ∀ z ∈ offLabels,∃ q ∈ others S d n,Incident F q z:=by
    intro z hz
    obtain ⟨ht,notOn⟩:=mem_filter.mp hz
    obtain ⟨q,hq,mark⟩:=hits z ht
    exact ⟨q,mem_filter.mpr ⟨hq,fun own => notOn ⟨q,mem_filter.mpr ⟨hq,own⟩,mark⟩⟩,mark⟩
  have root {q:Surface} {z:K} {D:Equation} (mark:Incident F q z)
      (van:C D ∈ q.asIdeal):atMark D (M.label z) (F.scalar z) = 0:=by
    simpa only [jetAt,atMark,eval₂_C,coe_eval₂RingHom] using mark _ van
  refine ⟨onLabels,offLabels,filter_subset _ _,filter_subset _ _,?_,
    T.card_filter_add_card_filter_not p,fun w => Finset.sum_filter_add_sum_filter_not T p w,
    yes,no,?_,?_,?_⟩
  · exact disjoint_left.mpr fun z hy hz => (mem_filter.mp hz).2 (mem_filter.mp hy).2
  · intro z hz
    obtain ⟨q,hq,_,mark⟩:=yes z hz
    exact root mark (sp.onProj.vanishes q hq)
  · intro z hz
    obtain ⟨q,hq,mark⟩:=no z hz
    rcases sp.offProj with pJ | ⟨empty,_⟩
    · exact root mark (pJ.vanishes q hq)
    · rw [empty] at hq
      exact (notMem_empty q hq).elim
  · intro z hz
    obtain ⟨q,_,own,mark⟩:=yes z hz
    exact sub_eq_zero.mp (by
      simpa only [graph,jetAt,atMark,eval₂_sub,eval₂_mul,eval₂_C,eval₂_X,coe_eval₂RingHom]
        using mark _ own)
end Marks

/-- Regularity here is on the generic graph. It imposes no condition on
the denominator at the actual labels. -/
structure GraphData (d n:Equation) (a:ℕ):Prop where
  nz:d ≠ 0
  primitive: (graph d n).IsPrimitive
  reduced:IsCoprime (d.map seedGeneric) (n.map seedGeneric)
  degree:max (d.natDegree + 1) n.natDegree = a

theorem Lifted.data {k:Type*} [Field k] {ι:k →+* SeedClosure} {F:Row k}
    (lift:Lifted ι F d n) (fp:F.primitive):GraphData d n F.graphDegree:=by
  have inj:Function.Injective seedGeneric:=
    (algebraMap SeedField SeedClosure).injective.comp (IsFractionRing.injective Seeds SeedField)
  obtain ⟨c,nz,da,nb⟩:=lift.scales
  refine ⟨?_,lift.primitive,?_,?_⟩
  · intro zero
    have fn:F.a.map ι ≠ 0:=
      (map_ne_zero_iff (mapRingHom ι) (map_injective ι ι.injective)).mpr fp.1
    apply mul_ne_zero (C_ne_zero.mpr nz) fn
    rw [← da,zero,Polynomial.map_zero]
  · have cop:IsCoprime (F.a.map ι) (F.b.map ι):=by
      simpa only [Polynomial.isCoprime_map] using fp.2
    obtain ⟨u,w,bez⟩:=cop
    rw [da,nb]
    refine ⟨u*C c⁻¹,w*C c⁻¹,?_⟩
    calc
      _ = (C c⁻¹*C c)*(u*F.a.map ι + w*F.b.map ι):=by ring
      _ = 1:=by rw [bez,← C_mul,inv_mul_cancel₀ nz,C_1,one_mul]
  · unfold Row.graphDegree
    rw [← natDegree_map_eq_of_injective inj d,← natDegree_map_eq_of_injective inj n,da,nb,
      natDegree_C_mul nz,natDegree_C_mul nz,natDegree_map_eq_of_injective ι.injective,
      natDegree_map_eq_of_injective ι.injective]

private theorem mappedClear (Q:Jet) (j:ℕ) (cap:Q.natDegree ≤ j) :
    (cleared d n Q j).map seedGeneric =
      cleared (d.map seedGeneric) (n.map seedGeneric) (fibreRow Q) j:=by
  have low: (fibreRow Q).natDegree ≤ j:=by
    change (Q.map (mapRingHom seedGeneric)).natDegree ≤ j
    exact natDegree_map_le.trans cap
  unfold cleared
  rw [Q.sum_over_range' (fun _ => by simp) (j+1) (by omega),
      (fibreRow Q).sum_over_range' (fun _ => by simp) (j+1) (by omega),Polynomial.map_sum]
  apply sum_congr rfl
  intro i _
  simp only [Polynomial.map_mul,Polynomial.map_pow,fibreRow,coeff_map,coe_mapRingHom]

/-- Any projected product on the owner set works for *all* subsequent
rows. In particular the product used for routing never needs replacing. -/
theorem contactPower {a k j:ℕ} (g:GraphData d n a)
    (pr:ProjectedProduct (owners S d n) H) {Q:Jet} (cap:Q.natDegree ≤ j)
    (ord: ∀ q ∈ owners S d n,OrderAt q Q k) :
    H^k ∣ cleared d n Q j:=by
  apply power_of_fibres pr
  intro q hq y v pt
  have mem:graph d n ∈ q.asIdeal:= (mem_filter.mp hq).2
  rw [← pt,RingHom.mem_ker] at mem
  have law: (d.map seedGeneric).eval y * v = (n.map seedGeneric).eval y:=by
    apply sub_eq_zero.mp
    simpa only [graph,K1_14_3.seedFibreEval,coe_eval₂RingHom,eval₂_C,eval₂_sub,eval₂_mul,
      eval₂_X,eval_map] using mem
  have unit: (d.map seedGeneric).eval y ≠ 0:=by
    intro zero
    obtain ⟨u,w,bez⟩:=g.reduced
    have absurd:=congrArg (eval y) bez
    simp [← law,zero] at absurd
  have low: (fibreRow Q).natDegree ≤ j:=by
    change (Q.map (mapRingHom seedGeneric)).natDegree ≤ j
    exact natDegree_map_le.trans cap
  rw [mappedClear Q j cap]
  exact Research6966.TerminalProjection.restriction_order
    (d.map seedGeneric) (n.map seedGeneric) (fibreRow Q) y v j k low unit law (ord q hq y v pt)

section SeedWidth

/-- Change the outer variable to a coefficient before measuring total seed
degree. This agrees definitionally with the downstream seed view. -/
def transposeSeeds:Equation ≃ₐ[FX] MvPolynomial (Fin 2) (Polynomial FX):=
  (MvPolynomial.optionEquivLeft FX (Fin 2)).symm.trans (MvPolynomial.optionEquivRight FX (Fin 2))

def width (H:Equation):= (transposeSeeds H).totalDegree

theorem width_le (H:Equation) (u:ℕ):width H ≤ u ↔ SeedBound H u:=by
  have coeff (e:Fin 2 →₀ ℕ) (i:ℕ) :
      ((transposeSeeds H).coeff e).coeff i = (H.coeff i).coeff e:=by
    change ((MvPolynomial.optionEquivRight FX (Fin 2)
      ((MvPolynomial.optionEquivLeft FX (Fin 2)).symm H)).coeff e).coeff i = _
    rw [MvPolynomial.optionEquivRight_coeff_coeff,← MvPolynomial.optionEquivLeft_coeff_coeff]
    simp
  unfold width SeedBound
  simp only [MvPolynomial.totalDegree,Finset.sup_le_iff]
  constructor
  · intro cap i e he
    apply cap e
    rw [MvPolynomial.mem_support_iff] at he ⊢
    intro zero
    exact he (by rw [← coeff,zero,Polynomial.coeff_zero])
  · intro cap e he
    obtain ⟨i,hi⟩:=Polynomial.support_nonempty.mpr (MvPolynomial.mem_support_iff.mp he)
    apply cap i e
    rwa [MvPolynomial.mem_support_iff,← coeff,← Polynomial.mem_support_iff]

theorem width_dvd {D:Equation} (nz:D ≠ 0) (div:H ∣ D):width H ≤ width D:=
  MvPolynomial.totalDegree_le_of_dvd_of_isDomain (map_dvd transposeSeeds div)
    ((map_ne_zero_iff _ transposeSeeds.injective).mpr nz)

theorem Split.widths {b u:ℕ} (sp:Split S d n f H J b)
    (full:ProjectedProduct S f) (mass:SeedBound f u):SeedBound H u ∧ SeedBound J u:=by
  have cap:= (width_le f u).mpr mass
  exact ⟨(width_le H u).mp ((width_dvd full.primitive.ne_zero sp.onDvd).trans cap),
    (width_le J u).mp ((width_dvd full.primitive.ne_zero sp.offDvd).trans cap)⟩

private theorem width_pow (nz:H ≠ 0) (k:ℕ):width (H^k) = k * width H:=by
  have nn:= (map_ne_zero_iff _ transposeSeeds.injective).mpr nz
  unfold width
  rw [map_pow]
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ,MvPolynomial.totalDegree_mul_of_isDomain (pow_ne_zero _ nn) nn,ih,Nat.succ_mul]

private theorem clearWidth {Q:Jet} {j u s:ℕ}
    (cap:Q.natDegree ≤ j) (row: ∀ i,SeedBound (Q.coeff i) u)
    (sd:SeedBound d s) (sn:SeedBound n s):width (cleared d n Q j) ≤ u + j*s:=by
  have mul (x y:Equation):width (x*y) ≤ width x + width y:=by
    unfold width
    rw [map_mul]
    exact MvPolynomial.totalDegree_mul _ _
  have power {x:Equation} (hx:SeedBound x s) (t:ℕ):width (x^t) ≤ t*s:=by
    unfold width
    rw [map_pow]
    exact (MvPolynomial.totalDegree_pow _ _).trans (Nat.mul_le_mul_left _ ((width_le x s).mpr hx))
  unfold width cleared
  rw [Polynomial.sum_def,map_sum]
  apply MvPolynomial.totalDegree_finsetSum_le
  intro i hi
  have ij:= (le_natDegree_of_mem_supp i hi).trans cap
  calc
    _ ≤ (u + i*s) + (j-i)*s:=
      (mul _ _).trans (Nat.add_le_add ((mul _ _).trans
        (Nat.add_le_add ((width_le _ u).mpr (row i)) (power sn i))) (power sd (j-i)))
    _ = _:=by rw [Nat.add_assoc,← Nat.add_mul,Nat.add_sub_of_le ij]
end SeedWidth

/-- The graph width is the larger of the two *total* seed degrees. -/
def graphWidth (d n:Equation):=max (width d) (width n)

theorem GraphData.slope {a:ℕ} (g:GraphData d n a): (graph d n).natDegree = 1:=by
  apply natDegree_eq_of_le_of_coeff_ne_zero
  · unfold graph
    apply (natDegree_sub_le ..).trans
    apply max_le
    · rw [natDegree_C_mul g.nz,natDegree_X]
    · simp
  · rw [graph_coeff_one]
    exact g.nz

theorem GraphData.prime {a:ℕ} (g:GraphData d n a):Prime (graph d n):=by
  let _:=UniqueFactorizationMonoid.strongNormalizationMonoid (α:=Equation)
  let _:=UniqueFactorizationMonoid.toNormalizedGCDMonoid Equation
  let _:UniqueFactorizationMonoid Jet:=Polynomial.uniqueFactorizationMonoid (D:=Equation)
  let L:=FractionRing Equation
  have inj:=IsFractionRing.injective Equation L
  suffices Irreducible (graph d n) from this.prime
  apply (Polynomial.IsPrimitive.irreducible_iff_irreducible_map_fraction_map
    (R:=Equation) (K:=L) (p:=graph d n) g.primitive).mpr
  apply irreducible_of_degree_eq_one
  have ne: (graph d n).map (algebraMap Equation L) ≠ 0:=
    (map_ne_zero_iff (mapRingHom _) (map_injective _ inj)).mpr g.primitive.ne_zero
  rw [degree_eq_natDegree ne,natDegree_map_eq_of_injective inj,g.slope]
  rfl

theorem GraphData.width_iff {a:ℕ} (g:GraphData d n a) (s:ℕ) :
    graphWidth d n ≤ s ↔ ∀ j,SeedBound ((graph d n).coeff j) s:=by
  have one:=graph_coeff_one d n
  have zero:=graph_coeff_zero d n
  rw [graphWidth,max_le_iff,width_le,width_le]
  constructor
  · rintro ⟨hd,hn⟩ j i
    rcases j with _ | _ | j
    · simpa [zero,coeff_neg] using hn i
    · rw [one]
      exact hd i
    · have lt: (graph d n).natDegree < j+2:=by rw [g.slope]; omega
      rw [coeff_eq_zero_of_natDegree_lt lt]
      simp
  · intro cap
    refine ⟨by rw [← one]; exact cap 1,fun i => ?_⟩
    simpa [zero,coeff_neg] using cap 0 i

/-- Formulate degree lower bounds using just coefficients, so that the
larger source module can instantiate these with jetDegree_le and seedDegree_le. -/
def AtLeast (G:Jet) (a x:ℕ):Prop:=
  (∀ b:ℕ,(∀ j i,(G.coeff j).coeff i ≠ 0 → i+j ≤ b) → a ≤ b) ∧
  (∀ s:ℕ,(∀ j,SeedBound (G.coeff j) s) → x ≤ s)

theorem GraphData.lower {a:ℕ} (g:GraphData d n a) {x:ℕ} (hx:x ≤ graphWidth d n) :
    AtLeast (graph d n) a x:=by
  have one:=graph_coeff_one d n
  have zero:=graph_coeff_zero d n
  constructor
  · intro b cap
    rw [← g.degree]
    apply max_le
    · exact cap 1 d.natDegree (by rw [one,coeff_natDegree]; exact leadingCoeff_ne_zero.mpr g.nz)
    · by_cases z:n = 0
      · simp [z]
      · have h:=cap 0 n.natDegree (by
          rw [zero,coeff_neg,coeff_natDegree]
          exact neg_ne_zero.mpr (leadingCoeff_ne_zero.mpr z))
        simpa using h
  · exact fun s cap => hx.trans ((g.width_iff s).mpr cap)

structure Pitch (H:Equation) (a s k:ℕ) (box:Shape):Prop where
  grade:k * H.natDegree ≤ box.B + (a-1)*box.J
  seed:k * width H ≤ box.U + box.J*s

private theorem rowDegrees {box:Shape} {Q:Jet} (caps:RowCaps Q box)
    (j:ℕ) (hj:j ∈ Q.support) :
    (Q.coeff j).natDegree + j ≤ box.B ∧ j ≤ box.J:=by
  have lead: (Q.coeff j).coeff (Q.coeff j).natDegree ≠ 0:=by
    rw [coeff_natDegree]
    exact leadingCoeff_ne_zero.mpr (mem_support_iff.mp hj)
  have bounds:=caps j _ lead
  exact ⟨bounds.1,bounds.2.1⟩

private theorem liveClear {a j:ℕ} {Q:Jet} (g:GraphData d n a)
    (cap:Q.natDegree ≤ j) (avoid: ¬ graph d n ∣ Q):cleared d n Q j ≠ 0:=by
  let _:=UniqueFactorizationMonoid.strongNormalizationMonoid (α:=Equation)
  let _:=UniqueFactorizationMonoid.toNormalizedGCDMonoid Equation
  have prim:=g.primitive
  unfold graph at prim avoid
  exact Research6966.TerminalProjection.integral_nonzero_of_avoids
    (S:=Equation) d n Q j cap g.nz prim avoid

private theorem clearGrade {a:ℕ} {box:Shape} {Q:Jet} (g:GraphData d n a)
    (caps:RowCaps Q box) (cap:Q.natDegree ≤ box.J) :
    (cleared d n Q box.J).natDegree ≤ box.B + (a-1)*box.J:=by
  have hd:= (le_max_left (d.natDegree + 1) n.natDegree).trans g.degree.le
  have hn:= (le_max_right (d.natDegree + 1) n.natDegree).trans g.degree.le
  have pos:0 < a:=lt_of_lt_of_le (Nat.zero_lt_succ d.natDegree) hd
  exact Research6966.TerminalProjection.ordinate_width (F:=Seeds) d n Q box.J a box.B
    cap pos (Nat.le_sub_of_add_le hd) hn (fun i hi => (rowDegrees caps i hi).1)

private theorem clearSeed (d n:Equation) {box:Shape} {Q:Jet}
    (caps:RowCaps Q box) (cap:Q.natDegree ≤ box.J) :
    width (cleared d n Q box.J) ≤ box.U + box.J * graphWidth d n:=by
  have row (j:ℕ):SeedBound (Q.coeff j) box.U:=by
    intro i
    by_cases z: (Q.coeff j).coeff i = 0
    · simp [z]
    · exact (caps j i z).2.2
  have sd:SeedBound d (graphWidth d n):=
    (width_le d (graphWidth d n)).mp (le_max_left (width d) (width n))
  have sn:SeedBound n (graphWidth d n):=
    (width_le n (graphWidth d n)).mp (le_max_right (width d) (width n))
  exact clearWidth (d:=d) (n:=n) (s:=graphWidth d n) cap row sd sn

/-- Transfer both caps without reducing the polynomial used as a multiple. -/
private theorem pitchOfMultiple {a s k:ℕ} {box:Shape} {D:Equation}
    (hn:H ≠ 0) (nz:D ≠ 0) (div:H^k ∣ D)
    (grade:D.natDegree ≤ box.B + (a-1)*box.J)
    (seed:width D ≤ box.U + box.J*s):Pitch H a s k box:=by
  have dg:=natDegree_le_of_dvd div nz
  have sw:=width_dvd nz div
  rw [natDegree_pow] at dg
  rw [width_pow hn] at sw
  exact ⟨dg.trans grade,sw.trans seed⟩

theorem pitch {a k:ℕ} {box:Shape} (g:GraphData d n a)
    (pr:ProjectedProduct (owners S d n) H) {Q:Jet}
    (caps:RowCaps Q box) (avoid: ¬ graph d n ∣ Q)
    (ord: ∀ q ∈ owners S d n,OrderAt q Q k) :
    Pitch H a (graphWidth d n) k box:=by
  have nz:Q ≠ 0:=fun e => avoid (e ▸ dvd_zero _)
  have cap:Q.natDegree ≤ box.J:=
    (rowDegrees caps Q.natDegree (natDegree_mem_support_of_ne_zero nz)).2
  exact pitchOfMultiple (H:=H) (a:=a) (s:=graphWidth d n) (k:=k)
    (box:=box) (D:=cleared d n Q box.J) pr.primitive.ne_zero
    (liveClear g cap avoid) (contactPower g pr cap ord)
    (clearGrade g caps cap) (clearSeed d n caps cap)

theorem Pitch.bounds {a s k y:ℕ} {box:Shape} (p:Pitch H a s k box)
    (pos:0 < k) (upper:s ≤ y) :
    H.natDegree ≤ (box.B + (a-1)*box.J) / k ∧ SeedBound H ((box.U + box.J*y) / k):=by
  constructor
  · rw [Nat.le_div_iff_mul_le pos,Nat.mul_comm H.natDegree k]
    exact p.grade
  · rw [← width_le,Nat.le_div_iff_mul_le pos,Nat.mul_comm (width H) k]
    exact p.seed.trans (Nat.add_le_add_left (Nat.mul_le_mul_left _ upper) _)

/-- Hypotheses on an evaluated bank. The last field is the general
mixed-Hasse-to-fibre theorem K1_14_3R_1.proof, for arbitrary parents. -/
structure BankRules (rows:Banks) (h:ℕ):Prop where
  caps: ∀ (s:Shape) (W:ℕ) (Q:Jet),Q ∈ rows s W → RowCaps Q s
  nested: ∀ (s:Shape) (w t:ℕ),w ≤ t → rows s w ≤ rows s t
  shift: ∀ s,K1_14_3.SeedShift h rows s
  reverseContact: ∀ (q:Surface) (Q:Jet) (k:ℕ),Parent q → k < K1.p →
    (∀ i j:ℕ,i+j < k → seedHasse 1 j (seedHasse 0 i Q) ∈ q.asIdeal) → OrderAt q Q k

def Inside (s env:Shape):Prop:=
  0 < s.m ∧ s.B ≤ env.B ∧ s.J ≤ env.J ∧ s.U ≤ env.U

def Pass (rows:Banks) (A:ℕ) (env:Shape) (q:Surface):Prop:=
  ∀ s,Inside s env → ∀ Q ∈ rows s (s.m*A-1),Q ∈ q.asIdeal

section Bank
variable {rows:Banks} {h A W r:ℕ} {env box:Shape}

/-- Take *both* seed shifts before using the full cutoff of this parent.
Testing the same derivatives at its marked points alone would be insufficient. -/
theorem retainedOrder (rules:BankRules rows h) {q:Surface} (geo:Parent q)
    (pass:Pass rows A env q) (inside:Inside box env)
    (small:r+1 < K1.p) (cut:W + 2*h*r < box.m*A)
    {Q:Jet} (row:Q ∈ rows box W):OrderAt q Q (r+1):=by
  apply rules.reverseContact q Q _ geo small
  intro i j ij
  have both:=rules.shift box _ _ (rules.shift box W Q row 0 i) 1 j
  have spent:=Nat.mul_le_mul_left (2*h) (show i+j ≤ r by omega)
  rw [Nat.mul_add] at spent
  exact pass box inside _ (rules.nested box (W+2*h*i+2*h*j) (box.m*A-1) (by omega) both)

/-- One genuine avoiding row at any paid subshape suffices. -/
theorem bankPitch {a:ℕ} (rules:BankRules rows h)
    (geo: ∀ q ∈ S,Parent q) (pass: ∀ q ∈ S,Pass rows A env q)
    (g:GraphData d n a) (pr:ProjectedProduct (owners S d n) H)
    (inside:Inside box env) (small:r+1 < K1.p) (cut:W + 2*h*r < box.m*A)
    (supply: ∃ Q ∈ rows box W,¬ graph d n ∣ Q) :
    Pitch H a (graphWidth d n) (r+1) box:=by
  obtain ⟨Q,row,avoid⟩:=supply
  apply pitch g pr (rules.caps box W Q row) avoid
  intro q hq
  have mem:q ∈ S:= (mem_filter.mp hq).1
  exact retainedOrder rules (geo q mem) (pass q mem) inside small cut row

/-- The source estimate at a lower seed endpoint. It knows nothing
about the selected graph, the owner product or the labels. -/
def Avoids (rows:Banks) (box:Shape) (W a x:ℕ):Prop:=
  ∀ G:Jet,Prime G → K1_14_2.UsesSeed G → G.natDegree = 1 → AtLeast G a x →
    ∃ Q ∈ rows box W,¬ G ∣ Q

/-- The same lower-endpoint test works up to any upper endpoint y.
Use Pitch.bounds on the result to obtain the two floored caps at y. -/
theorem intervalPitch {a x:ℕ} (rules:BankRules rows h)
    (geo: ∀ q ∈ S,Parent q) (pass: ∀ q ∈ S,Pass rows A env q)
    (g:GraphData d n a) (pr:ProjectedProduct (owners S d n) H)
    (inside:Inside box env) (small:r+1 < K1.p) (room:2*h*r < box.m*A)
    (positive:0 < x) (lower:x ≤ graphWidth d n)
    (supply:Avoids rows box (box.m*A-1-2*h*r) a x) :
    Pitch H a (graphWidth d n) (r+1) box:=by
  have bounds:=g.lower lower
  have used:K1_14_2.UsesSeed (graph d n):=by
    by_contra none
    exact positive.not_ge (bounds.2 0 (fun j l => le_of_not_gt fun hh => none ⟨j,l,hh⟩))
  exact bankPitch (W:=box.m*A-1-2*h*r) rules geo pass g pr inside small (by omega)
    (supply _ g.prime used g.slope bounds)

end Bank

/-- Four exclusion rows for the middle window and one for the upper window.
Each row restricts the seed cap of its window's paid envelope. -/
inductive Tail
  | mid1 | mid2 | mid3 | mid4 | upper

structure Window where
  first:ℕ
  last:ℕ
  hits:ℕ
  envelope:Shape
  sheets:ℕ
  cost:ℕ

def middle:Window:= ⟨2704,3130,179497,⟨2103,2921,644,277280⟩,34,10⟩
def high:Window:= ⟨2734,33599,179613,⟨2000,2788,592,400000⟩,40,2⟩

structure Test where
  win:Window
  deg:ℕ
  threshold:ℕ
  seeds:ℕ
  reserve:ℕ

def Tail.test:Tail → Test
  | .mid1 => ⟨middle,1,160,45000,116⟩
  | .mid2 => ⟨middle,2,161,45000,127⟩
  | .mid3 => ⟨middle,3,176,45000,135⟩
  | .mid4 => ⟨middle,4,211,45000,147⟩
  | .upper => ⟨high,1,45,25000,71⟩

/-- In the middle window this reduces to the same allowance as Part44. -/
def Window.limit (w:Window) (a:ℕ):ℕ:=
  if w.sheets = 40 then 1 else
    if a = 1 then 9 else if a = 2 then 6 else if a = 3 then 3 else if a = 4 then 1 else 0

def Test.box (t:Test):Shape:= { t.win.envelope with U:=t.seeds }
def Test.cutoff (t:Test) (h:ℕ):=t.box.m*t.win.hits - 1 - 2*h*t.reserve
def Test.misses (t:Test):=t.win.limit t.deg

theorem tailArithmetic (i:Tail) :
    let t:=i.test
    2*t.win.cost < t.win.sheets ∧ t.misses < t.win.sheets ∧ 0 < t.threshold ∧
    Inside t.box t.win.envelope ∧ t.reserve+1 < K1.p ∧
    2*t.win.last*t.reserve < t.box.m*t.win.hits ∧
    t.box.B + (t.deg-1)*t.box.J < (t.reserve+1)*(t.win.sheets-t.misses):=by
  cases i <;> simp only [Inside] <;> decide

/-- A bank property independent of sheets, owner products and marks. -/
def Tail.Supply (i:Tail) (rows:Banks) (h:ℕ):Prop:=
  Avoids rows i.test.box (i.test.cutoff h) i.test.deg i.test.threshold

variable {rows:Banks} {h:ℕ}

theorem excludeTail (i:Tail) (rules:BankRules rows h) (hi:h ≤ i.test.win.last)
    (geo: ∀ q ∈ S,Parent q)
    (pass: ∀ q ∈ S,Pass rows i.test.win.hits i.test.win.envelope q)
    (g:GraphData d n i.test.deg) (sp:Split S d n f H J i.test.misses)
    (large:i.test.win.sheets ≤ f.natDegree) (supply:i.Supply rows h) :
    graphWidth d n < i.test.threshold:=by
  obtain ⟨_,_,positive,inside,small,room,strict⟩:=tailArithmetic i
  have pos:=lt_of_le_of_lt (Nat.mul_le_mul_right i.test.reserve (Nat.mul_le_mul_left 2 hi)) room
  apply Nat.lt_of_not_ge
  intro big
  have price:=intervalPitch (box:=i.test.box) (r:=i.test.reserve)
    (x:=i.test.threshold) rules geo pass g sp.onProj inside small pos positive big supply
  exact strict.not_ge ((Nat.mul_le_mul_left (i.test.reserve+1) (ownerGrade sp large)).trans
    price.grade)

/-- Recover an initial selection directly from the full product. -/
theorem selection {k:Type*} [Field k] {ι:k →+* SeedClosure} {e:ℕ}
    (projs:Projections ι S) (full:ProjectedProduct S f) (large:e ≤ f.natDegree) :
    ∃ (s:Finset k) (v:k → k),s.card = e ∧ ∀ y ∈ s,sheet ι S y (v y):=by
  have non:S.Nonempty:=by
    by_contra empty
    have div:f ∣ 1:=divides full (fun q hq => (empty ⟨q,hq⟩).elim)
    have bound:=natDegree_le_of_dvd div one_ne_zero
    rw [natDegree_one] at bound
    exact full.positive.not_ge bound
  obtain ⟨g,t,v,p,card,pts⟩:=projs S (fun _ hx => hx) non
  have fg:=divides full p.vanishes
  have le:=natDegree_le_of_dvd fg p.primitive.ne_zero
  obtain ⟨s,sub,size⟩:=exists_subset_card_eq (show e ≤ t.card by omega)
  exact ⟨s,v,size,fun x hx => pts x (sub hx)⟩

/-- Joint terminal conclusion on the original family. Only the bank uses the
weakened agreement in the upper window. The returned H is also the input
to bankPitch on any finite seed interval. -/
theorem terminal6979 {k:Type*} [Field k] [DecidableEq k] {ι:k →+* SeedClosure}
    {G:Row k} {u:P1.Words} {del:Finset K1.I} {M:P1.ModelAt 34221 u del}
    {Γ T:Finset K} (F:P1.FamilyAt 179497 M Γ) (i:Tail)
    (rules:BankRules rows M.overhead.toNat) (hi:M.overhead.toNat ≤ i.test.win.last)
    (geo: ∀ q ∈ S,Parent q) (pass: ∀ q ∈ S,Pass rows i.test.win.hits i.test.win.envelope q)
    (sub:T ⊆ Γ) (hits: ∀ z ∈ T,∃ q ∈ S,Incident F q z)
    (projs:Projections ι S) (full:ProjectedProduct S f)
    (large:i.test.win.sheets ≤ f.natDegree)
    (gp:G.primitive) (deg:G.graphDegree = i.test.deg) (lift:Lifted ι G d n)
    (ctl:Controls G (sheet ι S) i.test.win.cost)
    (tests: ∀ (s:Finset k) (v:k → k),s.card = i.test.win.sheets →
      (∀ y ∈ s,sheet ι S y (v y)) → ∃ B:Row k,B.primitive ∧
        (misses B v s).card + B.graphDegree ≤ i.test.win.cost ∧
        (misses B v s).card ≤ i.test.win.limit B.graphDegree)
    (supply:i.Supply rows M.overhead.toNat) :
    GraphData d n i.test.deg ∧ graphWidth d n < i.test.threshold ∧
      ∃ (H J:Equation) (onLabels offLabels:Finset K),
        Split S d n f H J i.test.misses ∧ i.test.win.sheets - i.test.misses ≤ H.natDegree ∧
        onLabels ⊆ Γ ∧ offLabels ⊆ Γ ∧ Routing F S d n H J T onLabels offLabels:=by
  have ar:=tailArithmetic i
  have start:=selection projs full large
  have sharp:=sharpenControl i.test.win.limit ar.1 start tests gp ctl
  have missEq:i.test.win.limit G.graphDegree = i.test.misses:=
    congrArg i.test.win.limit deg
  rw [missEq] at sharp
  obtain ⟨H,J,sp⟩:=splitProjection (b:=i.test.misses) projs full lift
    (lt_of_lt_of_le ar.2.1 large) sharp
  have data:=lift.data gp
  rw [deg] at data
  obtain ⟨onLabels,offLabels,rt⟩:=route F sp hits
  exact ⟨data,excludeTail i rules hi geo pass data sp large supply,H,J,onLabels,offLabels,
    sp,ownerGrade sp large,rt.onSub.trans sub,rt.offSub.trans sub,rt⟩


end
end Koala6980.Part34
