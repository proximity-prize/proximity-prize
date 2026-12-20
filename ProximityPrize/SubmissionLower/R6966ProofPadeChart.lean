import ProximityPrize.SubmissionLower.R6966ProofPadeCoverage
import Mathlib.FieldTheory.Galois.Infinite
import Mathlib.FieldTheory.IsSepClosed
import Mathlib.RingTheory.Polynomial.GaussLemma
import ProximityPrize.SubmissionLower.PortHighFinish
import Mathlib.FieldTheory.Minpoly.IsConjRoot
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.Tactic
import ProximityPrize.SubmissionLower.R6966ProofPadeRank
import ProximityPrize.SubmissionLower.R6966ProofTerminalBanks

section ZMerged_R6966ProofPadeDescent
set_option Elab.async false

namespace Research6966.Pade
open Polynomial Finset
open scoped Polynomial
noncomputable section
variable {K E : Type*} [Field K] [Field E]

def Row.map (f:K→+*E) (G:Row K) : Row E := ⟨G.a.map f,G.b.map f⟩

theorem Row.degree_map (f:K→+*E) (G:Row K) :
    (G.map f).graphDegree=G.graphDegree := by
  simp [Row.map,Row.graphDegree,natDegree_map_eq_of_injective f.injective]

theorem Row.primitive_map (f:K→+*E) {G:Row K} :
    (G.map f).primitive ↔ G.primitive := by
  simp only [Row.primitive,Row.map,Polynomial.isCoprime_map]
  rw [show G.a.map f≠0 ↔ G.a≠0 from map_ne_zero_iff (mapRingHom f) (map_injective f f.injective)]

private theorem err_at_map (f:K→+*E) (G:Row K) (x z:K) :
    (G.map f).a.eval (f x)*f z-(G.map f).b.eval (f x) =
      f (G.a.eval x*z-G.b.eval x) := by
  simp only [Row.map,eval_map_apply,map_sub,map_mul]

variable [Algebra K E]

theorem Controls.conjugate {sheet:E→E→Prop} {c:ℕ} {G:Row E} (h:Controls G sheet c)
    (stable : ∀ (σ:E≃ₐ[K]E) x y,sheet x y → sheet (σ x) (σ y))
    (σ:E≃ₐ[K]E) : Controls (G.map σ.toRingHom) sheet c := by
  classical
  intro s v hv
  let t:=s.image σ.symm
  let w (x:E):=σ.symm (v (σ x))
  have cnt := h t w (by
    intro x hx
    obtain ⟨y,hy,rfl⟩:=mem_image.mp hx
    have hy':=hv y hy
    refine ⟨by simpa [w] using stable σ.symm _ _ hy'.1,?_⟩
    intro zero
    apply hy'.2
    have eq:=err_at_map σ.toRingHom G (σ.symm y) (w (σ.symm y))
    change G.a.eval (σ.symm y)*w (σ.symm y)-G.b.eval (σ.symm y)=0 at zero
    rw [zero,map_zero] at eq
    simpa [Row.err,w] using eq)
  have eq:t.card=s.card:=card_image_of_injective _ σ.symm.injective
  rwa [eq,←Row.degree_map σ.toRingHom G] at cnt

private theorem polynomial_descent [IsGalois K E] (p:E[X])
    (fixed : ∀ σ:E≃ₐ[K]E,p.map σ.toRingHom=p) :
    ∃ q:K[X],q.map (algebraMap K E)=p := by
  apply (mem_lifts p).mp
  apply (lifts_iff_coeff_lifts p).mpr
  intro j
  apply (InfiniteGalois.mem_range_algebraMap_iff_fixed (k:=K) _).mpr
  intro σ
  change σ.toRingHom (p.coeff j)=p.coeff j
  rw [←coeff_map]
  exact congrArg (fun v:E[X]=>v.coeff j) (fixed σ)

/-- Descent uses the actual unique normalized graph over a Galois field.
In positive characteristic this is applied to separable sheet coordinates. -/
theorem descend_control [IsGalois K E] (sheet:E→E→Prop) (e c:ℕ) (gap:2*c<e)
    (initial : ∃ (s:Finset E) (v:E→E),s.card=e ∧ ∀x∈s,sheet x (v x))
    (stable : ∀ (σ:E≃ₐ[K]E) x y,sheet x y → sheet (σ x) (σ y))
    {F:Row E} (fp:F.primitive) (control:Controls F sheet c) :
    ∃ G:Row K,G.primitive ∧ G.graphDegree=F.graphDegree ∧
      Controls (G.map (algebraMap K E)) sheet c := by
  let t:=F.a.leadingCoeff⁻¹
  have tn:t≠0 := inv_ne_zero (leadingCoeff_ne_zero.mpr fp.1)
  let G:=F.scale t
  have monic:G.a.Monic := by simpa [G,Row.scale,t,mul_comm] using monic_mul_leadingCoeff_inv fp.1
  have gp:G.primitive := Row.primitive_scale fp tn
  have gc:Controls G sheet c := control.scale tn
  have invariant (σ:E≃ₐ[K]E) : G.map σ.toRingHom=G :=
    unique_monic_control sheet e c gap initial gp ((Row.primitive_map σ.toRingHom).mpr gp)
      monic (monic.map σ.toRingHom) gc (gc.conjugate stable σ)
  obtain ⟨a,ha⟩:=polynomial_descent (K:=K) G.a (fun σ=>congrArg Row.a (invariant σ))
  obtain ⟨b,hb⟩:=polynomial_descent (K:=K) G.b (fun σ=>congrArg Row.b (invariant σ))
  let H:Row K:=⟨a,b⟩
  have actual:H.map (algebraMap K E)=G := by
    change Row.mk (a.map _) (b.map _) = G
    rw [ha,hb]
  refine ⟨H,(Row.primitive_map _).mp (actual ▸ gp),?_,actual ▸ gc⟩
  rw [←Row.degree_map (algebraMap K E) H,actual]
  exact Row.degree_scale F tn

#print axioms descend_control
end
end Research6966.Pade

end ZMerged_R6966ProofPadeDescent

section ZMerged_R6966ProofPadePacket
set_option Elab.async false

namespace Research6966.Pade
open Polynomial Finset
open scoped Polynomial
noncomputable section
variable {K E : Type*} [Field K] [Field E]

/-- Exactly the two types of graph tested by the interpolation rank receipts.
The ordinates in the witness are pairwise distinct by construction. -/
def Spread (sheet:E→E→Prop) (e c amax:ℕ) : Prop :=
  ∃ (G:Row E) (s:Finset E) (v:E→E), G.primitive ∧
    (∀y∈s,sheet y (v y) ∧ G.err v y=0) ∧
    ((amax<G.graphDegree ∧ G.graphDegree≤c ∧ e-c+G.graphDegree≤s.card) ∨
     (e+1-(e+1)/2≤G.graphDegree ∧ G.graphDegree≤e-c ∧ e≤s.card))

theorem native_or_spread [Algebra K E] [IsGalois K E] [Infinite E]
    (sheet:E→E→Prop) (e c amax:ℕ) (large:2≤e) (gap:2*c<e)
    (initial:∃ (s:Finset E) (v:E→E),s.card=e ∧ ∀y∈s,sheet y (v y))
    (stable : ∀ (σ:E≃ₐ[K]E) x y,sheet x y → sheet (σ x) (σ y)) :
    Spread sheet e c amax ∨
      ∃ G:Row K,G.primitive ∧ G.graphDegree≤amax ∧ Controls (G.map (algebraMap K E)) sheet c := by
  classical
  by_cases prohibited:Spread sheet e c amax
  · exact Or.inl prohibited
  right
  obtain ⟨F,fp,degree,ctrl⟩ := global_of_local sheet e c amax gap initial (by
    intro s v se allSheets
    obtain ⟨l,lp,upper,⟨G,t,gp,sub,gdeg,kept,gh⟩,⟨H,hp,full,hits⟩⟩ :=
      interpolation_alternatives s v (by omega)
    have small : l≤c := by
      by_contra! above
      exact prohibited ⟨H,s,v,hp,fun y hy=> ⟨allSheets y hy,hits y hy⟩,Or.inr (by omega)⟩
    have maxdeg:G.graphDegree≤amax := by
      by_contra! above
      exact prohibited ⟨G,t,v,gp,fun y hy=>⟨allSheets y (sub hy),gh y hy⟩,
        Or.inl ⟨above,by omega,by omega⟩⟩
    have outside : misses G v s ⊆ s\t := by
      intro x hx
      obtain ⟨xs,no⟩:=mem_filter.mp hx
      exact mem_sdiff.mpr ⟨xs,fun xt=>no (gh x xt)⟩
    have bound:=card_le_card outside
    have sum:=card_sdiff_add_card_eq_card sub
    exact ⟨G,gp,maxdeg,by omega⟩)
  obtain ⟨G,gp,size,gc⟩:=descend_control (K:=K) sheet e c gap initial stable fp ctrl
  exact ⟨G,gp,size.le.trans degree,gc⟩

namespace Native
open K1_14 (Jet Seeds)
open K1_14_3 (SeedField SeedClosure OnSeedFibre Surface Parent)
abbrev Sep := separableClosure SeedField SeedClosure

private def jetEval {L:Type*} [Field L] [Algebra SeedField L] (y v:L) : Jet →+* L :=
  eval₂RingHom (eval₂RingHom ((algebraMap SeedField L).comp (algebraMap Seeds SeedField)) y) v

private theorem natural_eval {L M : Type*} [Field L] [Field M]
    [Algebra SeedField L] [Algebra SeedField M] (f:L→ₐ[SeedField]M) (y v:L) :
    f.toRingHom.comp (jetEval y v)=jetEval (f y) (f v) := by
  apply Polynomial.ringHom_ext'
  · apply Polynomial.ringHom_ext
    · intro z
      simp [jetEval,RingHom.comp_apply,AlgHom.commutes]
    · simp [jetEval,RingHom.comp_apply]
  · simp [jetEval,RingHom.comp_apply]

private theorem kernel_natural {L M : Type*} [Field L] [Field M]
    [Algebra SeedField L] [Algebra SeedField M] (f:L→ₐ[SeedField]M) (y v:L) :
    RingHom.ker (jetEval (f y) (f v))=RingHom.ker (jetEval y v) := by
  rw [←natural_eval f y v]
  ext Q
  change f (jetEval y v Q)=0 ↔ jetEval y v Q=0
  exact map_eq_zero_iff f f.injective

def sheets (parents:Finset Surface) (y v:Sep) : Prop :=
  ∃ q∈parents,RingHom.ker (jetEval y v)=q.asIdeal

theorem sheets_iff (parents:Finset Surface) (y v:Sep) :
    sheets parents y v ↔ ∃ q∈parents,OnSeedFibre q (y:SeedClosure) (v:SeedClosure) := by
  have eq := kernel_natural (IntermediateField.val (separableClosure SeedField SeedClosure)) y v
  change (∃ q∈parents,RingHom.ker (jetEval y v)=q.asIdeal) ↔
    (∃ q∈parents,RingHom.ker (jetEval (y:SeedClosure) (v:SeedClosure))=q.asIdeal)
  rw [←eq]
  rfl

/-- Every actual parent supplies a point on the separable fibre used by
the interpolation argument. No perfection of the seed field is required. -/
theorem parent_witness {parents:Finset Surface} {q:Surface} (mem:q∈parents) (geo:Parent q) :
    ∃ y v:Sep, sheets parents y v ∧ OnSeedFibre q (y:SeedClosure) (v:SeedClosure) := by
  obtain ⟨y,v,fibre,ys,vs⟩ := geo.seed_side
  let y':Sep:=⟨y,mem_separableClosure_iff.mpr ys⟩
  let v':Sep:=⟨v,mem_separableClosure_iff.mpr vs⟩
  exact ⟨y',v',(sheets_iff ..).mpr ⟨q,mem,fibre⟩,fibre⟩

theorem stable (parents:Finset Surface) (σ:Sep≃ₐ[SeedField]Sep) {y v:Sep}
    (h:sheets parents y v) : sheets parents (σ y) (σ v) := by
  obtain ⟨q,mem,hq⟩:=h
  exact ⟨q,mem,(kernel_natural σ.toAlgHom y v).trans hq⟩

/-- The native projected degree is precisely the size of a selection with
distinct separable ordinates and genuine parent slopes at every one. -/
theorem projected_sheets (parents:Finset Surface) (nonempty:parents.Nonempty)
    (geo:∀ q∈parents,Parent q) :
    ∃ (f:K1_14.Equation) (s:Finset Sep) (v:Sep→Sep),
      K1_14_3.ProjectedProduct parents f ∧ s.card=f.natDegree ∧
        ∀ x∈s,sheets parents x (v x) := by
  classical
  choose y v witnessed using fun q : ↥parents=>parent_witness q.property (geo q q.property)
  let m (q:↥parents):=minpoly SeedField ((y q):SeedClosure)
  let factors:=parents.attach.image m
  let g : Polynomial SeedField := ∏ p∈factors,p
  obtain ⟨f,pf,model⟩ := K1_14_3_7.projected_from_points parents nonempty
    (fun q=>(y q:SeedClosure)) (fun q=>(v q:SeedClosure))
    (fun q=>(witnessed q).2) (fun q=>mem_separableClosure_iff.mp (y q).property)
  change Associated (f.map (algebraMap Seeds SeedField)) g at model
  have sep : g.Separable := pf.separable.of_dvd model.dvd'
  have mf : ∀ q,m q=minpoly SeedField (y q) :=
    fun q=>minpoly.algHom_eq (IntermediateField.val (separableClosure SeedField SeedClosure))
              (fun _ _ eq=>Subtype.ext eq) (y q)
  have pre {p:Polynomial SeedField} (hp:p∈factors) : ∃ q,m q=p := by
    obtain ⟨q,_,hq⟩:=mem_image.mp hp
    exact ⟨q,hq⟩
  have split : (g.map (algebraMap SeedField Sep)).Splits := by
    dsimp only [g];rw [Polynomial.map_prod]
    apply Polynomial.Splits.prod
    intro p hp
    obtain ⟨q,rfl⟩:=pre hp
    rw [mf]
    exact Normal.splits (inferInstance:Normal SeedField Sep) _
  let s:Finset Sep:=(g.aroots Sep).toFinset
  have cs:s.card=g.natDegree := by
    dsimp only [s,aroots_def]
    rw [Multiset.toFinset_card_of_nodup (nodup_roots sep.map),←split.natDegree_eq_card_roots,
      natDegree_map_eq_of_injective (algebraMap SeedField Sep).injective]
  have deg:g.natDegree=f.natDegree := by
    have fn : f.map (algebraMap Seeds SeedField)≠0 :=
      (map_ne_zero_iff (mapRingHom _) (map_injective _ (IsFractionRing.injective Seeds SeedField))).mpr pf.primitive.ne_zero
    have de := le_antisymm (natDegree_le_of_dvd model.dvd' fn) (natDegree_le_of_dvd model.dvd sep.ne_zero)
    rwa [natDegree_map_eq_of_injective (IsFractionRing.injective Seeds SeedField)] at de
  have each (x:Sep) (hx:x∈s) : ∃ t,sheets parents x t := by
    have root := (mem_aroots.mp (Multiset.mem_toFinset.mp hx)).2
    change aeval x (∏ p∈factors,p)=0 at root
    rw [map_prod,prod_eq_zero_iff] at root
    obtain ⟨p,hp,hz⟩:=root
    obtain ⟨q,rfl⟩:=pre hp
    rw [mf] at hz
    have conj := (isConjRoot_iff_aeval_eq_zero (Algebra.IsIntegral.isIntegral (R:=SeedField) (y q))).mpr hz
    obtain ⟨σ,actual⟩:=conj.symm.exists_algEquiv
    exact ⟨σ (v q),actual ▸ stable parents σ (witnessed q).1⟩
  let slope (x:Sep):=if hx:x∈s then Classical.choose (each x hx) else 0
  exact ⟨f,s,slope,pf,cs.trans deg,fun x hx=>by simpa [slope,hx] using Classical.choose_spec (each x hx)⟩

/-- Terminal packet dichotomy on the actual native seed fraction field. -/
theorem classify (parents:Finset Surface) (e c amax:ℕ) (large:2≤e) (gap:2*c<e)
    (initial:∃ (s:Finset Sep) (v:Sep→Sep),s.card=e ∧ ∀y∈s,sheets parents y (v y)) :
    Spread (sheets parents) e c amax ∨ ∃ G:Row SeedField,
      G.primitive ∧ G.graphDegree≤amax ∧ Controls (G.map (algebraMap SeedField Sep)) (sheets parents) c := by
  let emb:K1_14.L→+*SeedField := ((algebraMap Seeds SeedField).comp MvPolynomial.C).comp
    (algebraMap K1_14.L K1_14.FX)
  have : Infinite SeedField:=Infinite.of_injective emb emb.injective
  have : Infinite Sep:=Infinite.of_injective (algebraMap SeedField Sep) (algebraMap SeedField Sep).injective
  exact native_or_spread (sheets parents) e c amax large gap initial (fun σ _ _ h=>stable parents σ h)


/-- No extra assumption about the size or realizability of the seed fibre
is needed at the terminal consumer. -/
theorem packet_cases (parents:Finset Surface) (nonempty:parents.Nonempty)
    (geo:∀ q∈parents,Parent q) (e c amax:ℕ) (large:2≤e) (gap:2*c<e) :
    ∃ f:K1_14.Equation, K1_14_3.ProjectedProduct parents f ∧
      (f.natDegree<e ∨ Spread (sheets parents) e c amax ∨ ∃ G:Row SeedField,
       G.primitive ∧ G.graphDegree≤amax ∧ Controls (G.map (algebraMap SeedField Sep)) (sheets parents) c) := by
  classical
  obtain ⟨f,s,v,pf,size,all_sheets⟩:=projected_sheets parents nonempty geo
  refine ⟨f,pf,?_⟩
  by_cases small:f.natDegree<e
  · exact Or.inl small
  obtain ⟨T,sub,n⟩:=exists_subset_card_eq (show e≤s.card by omega)
  exact Or.inr (classify parents e c amax large gap ⟨T,v,n,fun x hx=>all_sheets x (sub hx)⟩)

/-- Project on the actual parents off the graph. This pays only the
exceptional ordinates even if several parents share an ordinate. -/
theorem off_graph_product {Kset S:Finset Surface} (sub:S⊆Kset) (nonempty:S.Nonempty)
    (geo:∀ q∈S,Parent q) (G:Row SeedField) (c:ℕ)
    (control:Controls (G.map (algebraMap SeedField Sep)) (sheets Kset) c)
    (off:∀ y v:Sep,sheets S y v → (G.map (algebraMap SeedField Sep)).a.eval y*v ≠
      (G.map (algebraMap SeedField Sep)).b.eval y) :
    ∃ f:K1_14.Equation,K1_14_3.ProjectedProduct S f ∧ f.natDegree+G.graphDegree≤c := by
  obtain ⟨f,t,v,hf,size,pts⟩:=projected_sheets S nonempty geo
  refine ⟨f,hf,?_⟩
  have paid := control t v (by
    intro x hx
    obtain ⟨q,hq,hp⟩:=pts x hx
    exact ⟨⟨q,sub hq,hp⟩,sub_ne_zero.mpr (off _ _ (pts x hx))⟩)
  rwa [size,Row.degree_map] at paid

end Native
end
end Research6966.Pade

end ZMerged_R6966ProofPadePacket

section ZMerged_R6966ProofBoundaryRank
set_option Elab.async false

namespace Research6966.BoundaryRank
open Module Submodule
universe u
variable {k L ι : Type u} [Field k] [Field L] [Algebra k L]
variable (slots : Submodule k L) [FiniteDimensional k slots]

/-- A boundary of fraction-field rank r costs at most r times the native
seed-slot dimension. A row reduction need not preserve the individual slot
space under arbitrary fraction-field coefficients. -/
theorem slots_times_rank (r : ℕ) :
    ∀ (U V : Type u) [AddCommGroup U] [Module L U] [FiniteDimensional L U]
      [Module k U] [IsScalarTower k L U] [AddCommGroup V] [Module k V] [FiniteDimensional k V],
      finrank L U = r → ∀ (coord : U →ₗ[L] (ι → L)) (embed : V →ₗ[k] U),
      Function.Injective coord → Function.Injective embed →
      (∀ x i,coord (embed x) i ∈ slots) → finrank k V ≤ r * finrank k slots := by
  classical
  induction r using Nat.strong_induction_on with
  | ind r smaller =>
    intro U V _ _ _ _ _ _ _ _ dim coord embed coords_inj embed_inj fits
    by_cases trivial : ∀ x : V, x=0
    · rw [Module.finrank_zero_iff.mpr (show Subsingleton V from
        ⟨fun x y=> (trivial x).trans (trivial y).symm⟩)]
      exact Nat.zero_le _
    push Not at trivial
    obtain ⟨x,xnz⟩:=trivial
    have vx : embed x ≠ 0 := fun h=>xnz (embed_inj (h.trans embed.map_zero.symm))
    have ux : coord (embed x) ≠ 0 := fun h=>vx (coords_inj (h.trans coord.map_zero.symm))
    obtain ⟨i,ix⟩ : ∃ i, coord (embed x) i ≠ 0 := by
      by_contra! hz
      exact ux (funext hz)
    let axis : U →ₗ[L] L := (LinearMap.proj i).comp coord
    let f : V →ₗ[k] slots := ((axis.restrictScalars k).comp embed).codRestrict slots (fun y=>fits y i)
    have pos : 0<finrank L axis.range := by
      let value : axis.range := ⟨axis (embed x),⟨embed x,rfl⟩⟩
      have ne : value≠0 := fun eq=>ix (congrArg Subtype.val eq)
      have : Nontrivial axis.range := ⟨⟨value,0,ne⟩⟩
      exact Module.finrank_pos
    have Udim:=axis.finrank_range_add_finrank_ker
    have lt : finrank L axis.ker < r := by omega
    let component : axis.ker →ₗ[L] (ι→L) := coord.comp axis.ker.subtype
    let sub : f.ker →ₗ[k] axis.ker :=
      (embed.comp f.ker.subtype).codRestrict (axis.ker.restrictScalars k) (by
        intro z
        change axis (embed z.val)=0
        exact congrArg Subtype.val (LinearMap.mem_ker.mp z.property))
    have remain:=smaller _ lt axis.ker f.ker rfl component sub
      (coords_inj.comp Subtype.val_injective)
      (fun x y eq=>Subtype.ext (embed_inj (congrArg Subtype.val eq)))
      (fun z j=>fits z.val j)
    have Vdim:=f.finrank_range_add_finrank_ker
    have rank:=f.range.finrank_le
    have rest := Nat.mul_le_mul_right (finrank k slots) (show finrank L axis.ker + 1 ≤ r by omega)
    rw [Nat.add_mul,one_mul] at rest
    omega

#print axioms slots_times_rank
end Research6966.BoundaryRank

end ZMerged_R6966ProofBoundaryRank

section ZMerged_R6966ProofPadeChart
set_option Elab.async false

-- merged module R6966ProofPadeBankRank
section Merged_R6966ProofPadeBankRank

namespace Research6966.PadeBankRank
set_option maxSynthPendingDepth 24
set_option backward.isDefEq.respectTransparency false
open Polynomial Finset Module
open K1_14 (FX Seeds Jet Shape)
open K1_14_3 (SeedClosure SeedField fibreRow Surface Parent)
open K1_14_1 (CRTLift PoleData)
open PadeRank (Plane)
noncomputable section

private abbrev E := SeedClosure

private def seed : Seeds →ₐ[FX] E :=
  IsScalarTower.toAlgHom FX Seeds E

private theorem seed_eq : seed.toRingHom=K1_14_3.seedGeneric := by
  apply RingHom.ext
  exact IsScalarTower.algebraMap_apply Seeds SeedField E

def fibre : Jet →ₗ[FX] Plane E where
  toFun := fibreRow
  map_add' := by intro x y;simp [fibreRow]
  map_smul' := by
    intro r p
    ext j i
    simp only [fibreRow,coeff_map,coe_mapRingHom,AddMonoidAlgebra.coeff_smul_apply,RingHom.id_apply,←seed_eq]
    exact seed.toLinearMap.map_smul r _

private theorem fibre_inj : Function.Injective fibre :=
  map_injective _ (map_injective _ ((algebraMap SeedField E).injective.comp
    (IsFractionRing.injective Seeds SeedField)))

private def axes (U : Fin 2 → ℕ) (i:KoalaRect.AxisIndex U) : E :=
  seed (MvPolynomial.monomial (KoalaRect.axisExponent i) (1:FX))

def slots (U:Fin 2→ℕ) : Submodule FX E := Submodule.span FX (Set.range (axes U))

instance (U:Fin 2→ℕ) : FiniteDimensional FX (slots U) :=
  Module.Finite.span_of_finite _ (Set.finite_range _)

theorem slot_count (U:Fin 2→ℕ) : finrank FX (slots U)≤KoalaRect.area U := by
  classical
  refine (finrank_span_le_card _).trans ?_
  rw [Set.toFinset_card,←KoalaRect.axis_card]
  exact Fintype.card_range_le _

theorem seed_in_slots {U:Fin 2→ℕ} {p:Seeds} (cap:∀ z,p.degreeOf z≤U z) : seed p∈slots U := by
  classical
  have expand := congrArg seed (MvPolynomial.as_sum p)
  rw [map_sum] at expand
  rw [expand]
  apply Submodule.sum_mem
  intro e he
  obtain ⟨i,eq⟩:=KoalaRect.exists_axisIndex (U:=U) e
    (fun z=>(MvPolynomial.le_degreeOf_of_mem_support z he).trans (cap z))
  have member : axes U i∈slots U:=Submodule.subset_span ⟨i,rfl⟩
  have mul := (slots U).smul_mem (p.coeff e) member
  change (p.coeff e) • seed.toLinearMap (MvPolynomial.monomial _ 1) ∈ _ at mul
  rwa [←LinearMap.map_smul,MvPolynomial.smul_monomial,smul_eq_mul,mul_one,eq] at mul

/-- Generic scalar span of the genuine rectangular evaluated bank. -/
def rows {h} {D:PoleData h} (Crt:CRTLift D) (word:K1.I→K1_14.L)
    (s:Shape) (W:ℕ) (U:Fin 2→ℕ) : Submodule E (Plane E) :=
  Submodule.span E (fibre '' (KoalaRect.rectEvaluated Crt word s W U : Set Jet))

theorem rows_shape {h} {D:PoleData h} (Crt:CRTLift D) (word:K1.I→K1_14.L)
    (s:Shape) (W:ℕ) (U:Fin 2→ℕ) : rows Crt word s W U ≤ PadeRank.box E (s.B+1) (s.J+1) := by
  apply Submodule.span_le.mpr
  rintro _ ⟨P,mem,rfl⟩ j i outside
  change ((fibreRow P).coeff j).coeff i = 0
  simp only [fibreRow,coeff_map,coe_mapRingHom]
  suffices orig: (P.coeff j).coeff i=0 by rw [orig,map_zero]
  by_contra ne
  obtain ⟨degree,slope,_⟩:=K1_14_1.evaluated_shape Crt word (KoalaRect.rectEvaluated_le Crt word s W U mem) j i ne
  exact outside (by simp [PadeRank.positions];omega)

instance {h} {D:PoleData h} (Crt:CRTLift D) (word:K1.I→K1_14.L)
    (s:Shape) (W:ℕ) (U:Fin 2→ℕ) : FiniteDimensional E (rows Crt word s W U) := by
  exact Submodule.finiteDimensional_of_le (rows_shape Crt word s W U)

/-- The native axis rectangle is charged only once per independent generic jet. -/
theorem bank_dimension {h} {D:PoleData h} (Crt:CRTLift D) (word:K1.I→K1_14.L)
    (s:Shape) (W:ℕ) (U:Fin 2→ℕ) : finrank FX (KoalaRect.rectEvaluated Crt word s W U) ≤
      finrank E (rows Crt word s W U) * KoalaRect.area U := by
  classical
  let V:=KoalaRect.rectEvaluated Crt word s W U
  let H:=rows Crt word s W U
  by_cases finite:FiniteDimensional FX ↥V
  · let f:↥V→ₗ[FX]H := (fibre.comp V.subtype).codRestrict (H.restrictScalars FX)
      (fun x=>Submodule.subset_span ⟨x.val,x.property,rfl⟩)
    let L:Plane E →ₗ[E] (ℕ×ℕ→E) := LinearMap.pi (fun t=>
      (Polynomial.lcoeff E t.2).comp ((Polynomial.lcoeff E[X] t.1).restrictScalars E))
    have inject:Function.Injective L := by
      intro x y eq
      ext j i
      exact congrFun eq (j,i)
    apply le_trans (BoundaryRank.slots_times_rank (slots U) _ H V rfl (L.comp H.subtype) f
      (inject.comp Subtype.val_injective) (fun _ _ eq=>Subtype.ext (fibre_inj (congrArg Subtype.val eq))) ?_)
    · exact Nat.mul_le_mul_left _ (slot_count U)
    · intro x t
      change ((fibreRow x.val).coeff t.1).coeff t.2 ∈ slots U
      simp only [fibreRow,coeff_map,coe_mapRingHom]
      rw [←seed_eq]
      exact seed_in_slots (KoalaRect.rectEvaluated_axis Crt word x.property t.1 t.2)
  · rw [show finrank FX (KoalaRect.rectEvaluated Crt word s W U)=0 from Module.finrank_of_not_finite finite]
    exact Nat.zero_le _

/-- Every vector of the generic span carries the certified order of the
actual bank at each genuine retained parent sheet. -/
theorem rows_contact {h A} {D:PoleData h} (Crt:CRTLift D) (word:K1.I→K1_14.L)
    {s envelope:Shape} {W r:ℕ} (U:Fin 2→ℕ) (fits:TerminalBanks.inside s envelope)
    (small:r+1<K1.p) (cut:W+2*h*r<s.m*A)
    {parents:Finset Surface} (geo:∀ q∈parents,Parent q)
    (pass:∀ q∈parents,TerminalBanks.Pass Crt word A envelope q)
    {y v:E} (sheet:∃ q∈parents,K1_14_3.OnSeedFibre q y v) :
    ∀ Q∈rows Crt word s W U,Q∈(TerminalProjection.fibrePoint y v)^(r+1) := by
  obtain ⟨parent,mem,fiber⟩:=sheet
  let I:Ideal (Plane E):=(TerminalProjection.fibrePoint y v)^(r+1)
  apply (show rows Crt word s W U ≤ I.restrictScalars E from ?_)
  apply Submodule.span_le.mpr
  rintro _ ⟨P,inBank,rfl⟩
  exact TerminalBanks.retained_order Crt word (geo _ mem) (pass _ mem) fits small cut
    (KoalaRect.rectEvaluated_le Crt word s W U inBank) y v fiber

end
end Research6966.PadeBankRank

end Merged_R6966ProofPadeBankRank

-- merged module R6966ProofPadeChart
section Merged_R6966ProofPadeChart

namespace Research6966.PadeChart
set_option maxHeartbeats 1000000
open Polynomial Finset Module
open PadeRank (Plane box)
open Pade (totalJet)
open K1_14_1_4 (substitute substitute_C substitute_X doubleMap)
open scoped Polynomial
noncomputable section
variable {K:Type*} [Field K]

def chart (a b u d:K) : Plane K →ₐ[K] Plane K where
  toRingHom := substitute (RingHom.id K) (C (C a*Polynomial.X+C b)) (C (C a)*Polynomial.X+C (C u*Polynomial.X+C d))
  commutes' r := by change substitute _ _ _ (C (C r))=C (C r);simp [substitute,K1_14_1.jetConstant]

private theorem linear_total (a b:K) : totalJet (C (C a*Polynomial.X+C b):Plane K)≤1 := by
  apply (Pade.totalJet_le _ 1).mpr
  intro j i nonzero
  by_cases j0:j=0
  · subst j
    have n : (C a*Polynomial.X+C b:K[X]).coeff i≠0 := by simpa using nonzero
    have cap:=le_natDegree_of_ne_zero n
    have lim := (natDegree_add_le (C a*Polynomial.X) (C b)).trans
      (max_le_max (natDegree_mul_le ..) le_rfl)
    simp only [natDegree_C,natDegree_X] at lim
    omega
  · exact False.elim (nonzero (by simp [coeff_C,j0]))

private theorem slope_total (a u d:K) : totalJet (C (C a)*Polynomial.X+C (C u*Polynomial.X+C d):Plane K)≤1 := by
  unfold totalJet
  rw [map_add]
  apply (MvPolynomial.totalDegree_add ..).trans (max_le _ (linear_total u d))
  apply (Pade.totalJet_le _ 1).mpr
  intro j i nz
  by_cases j1:j=1
  · subst j
    by_cases i0:i=0
    · omega
    · exact False.elim (nz (by simp [coeff_C_mul,coeff_C,i0]))
  · exact False.elim (nz (by simp [coeff_C_mul,coeff_X,Ne.symm j1,j1]))

theorem chart_box (a b u d:K) (B J:ℕ) {P:Plane K} (hp:P∈box K B J) :
    chart a b u d P∈box K B J := by
  classical
  let y : Plane K:=C (C a*Polynomial.X+C b)
  let v : Plane K:=C (C a)*Polynomial.X+C (C u*Polynomial.X+C d)
  change substitute (RingHom.id K) y v P ∈ _
  rw [P.as_sum_support_C_mul_X_pow,map_sum]
  apply Submodule.sum_mem
  intro j hj
  rw [map_mul,map_pow,(P.coeff j).as_sum_support_C_mul_X_pow]
  simp only [substitute_C,substitute_X,map_sum,map_mul,map_pow,Finset.sum_mul]
  simp only [coe_eval₂RingHom,eval₂_C,eval₂_X,RingHom.comp_apply,RingHom.id_apply]
  apply Submodule.sum_mem
  intro i hi
  let c := (P.coeff j).coeff i
  let m : Plane K := C (C c)*y^i*v^j
  change m∈_
  by_cases z:m=0
  · rw [z];exact Submodule.zero_mem _
  have active : (j,i)∈PadeRank.positions B J := by
    by_contra no
    exact (mem_support_iff.mp hi) (hp j i no)
  have caps:j<J ∧ j+i<B := by simp [PadeRank.positions] at active;omega
  apply (PadeRank.mem_box z).mpr
  constructor
  · have k0 : totalJet (C (C c):Plane K) ≤ 0 := by
      apply (Pade.totalJet_le _ _).mpr
      intro l t nz
      by_cases h:l=0
      · subst l
        by_cases g:t=0
        · omega
        · exact False.elim (nz (by simp [coeff_C,g]))
      · exact False.elim (nz (by simp [coeff_C,h]))
    have mul (p q:Plane K) : totalJet (p*q)≤totalJet p+totalJet q := by
      unfold totalJet;rw [map_mul];exact MvPolynomial.totalDegree_mul _ _
    have power (p:Plane K) (k:ℕ) : totalJet (p^k)≤totalJet p*k := by
      unfold totalJet;rw [map_pow];simpa only [Nat.mul_comm] using MvPolynomial.totalDegree_pow (Pade.jetVars p) k
    have hy:totalJet y≤1 := linear_total a b
    have hv:totalJet v≤1 := slope_total a u d
    have left:totalJet (y^i) ≤ i := (power y i).trans (by simpa only [one_mul] using Nat.mul_le_mul_right i hy)
    have right:totalJet (v^j) ≤ j := (power v j).trans (by simpa only [one_mul] using Nat.mul_le_mul_right j hv)
    have e:=mul (C (C c)*y^i) (v^j)
    have f:=mul (C (C c)) (y^i)
    change totalJet (C (C c)*y^i*v^j)<B
    omega
  · have vel:v.natDegree≤1 :=
      (natDegree_add_le (C (C a)*Polynomial.X:Plane K) (C (C u*Polynomial.X+C d))).trans
        (max_le ((show (C (C a)*Polynomial.X:Plane K).natDegree≤
          (C (C a):Plane K).natDegree+(Polynomial.X:Plane K).natDegree from natDegree_mul_le).trans (by simp))
          (by rw [natDegree_C];decide))
    have dy:y.natDegree=0:=natDegree_C _
    have cap: m.natDegree≤(C (C c)*y^i:Plane K).natDegree+(v^j).natDegree:=natDegree_mul_le ..
    have first: (C (C c)*y^i:Plane K).natDegree≤0 := (natDegree_mul_le ..).trans (by simp [dy,natDegree_pow])
    have second:(v^j).natDegree ≤ j := by rw [natDegree_pow];simpa using Nat.mul_le_mul_left j vel
    omega


set_option backward.isDefEq.respectTransparency false in
theorem chart_equiv (a b u d:K) (ne:a≠0) : Function.Bijective (chart a b u d) := by
  let T:=chart a b u d
  have inj:Function.Injective T := by
    apply (injective_iff_map_eq_zero T.toRingHom).mpr
    intro p zero
    by_contra pn
    exact (K1_14_1_4.affine_leading (RingHom.id K) Function.injective_id ne (b:=b)
      (C u*Polynomial.X+C d) pn).2.2 zero
  refine ⟨inj,fun P=>?_⟩
  by_cases zero:P=0
  · exact ⟨0,(map_zero _).trans zero.symm⟩
  let M:=box K (totalJet P+1) (P.natDegree+1)
  have inM:P∈M:=(PadeRank.mem_box zero).mpr ⟨Nat.lt_succ_self _,Nat.lt_succ_self _⟩
  let F:↥M→ₗ[K]M:=T.toLinearMap.restrict (fun Q hQ=>chart_box a b u d _ _ hQ)
  have : FiniteDimensional K ↥M := by dsimp only [M];infer_instance
  have injF:Function.Injective F:=fun x y eq=>Subtype.ext (inj (congrArg Subtype.val eq))
  have onto:Function.Surjective F:=LinearMap.surjective_of_injective (K:=K) (V:=↥M) (f:=F) injF
  obtain ⟨R,eq⟩:=onto ⟨P,inM⟩
  exact ⟨R.val,congrArg Subtype.val eq⟩

theorem chart_graph_primitive (a b u d:K) (ne:a≠0) {G:Pade.Row K} (gp:G.primitive) :
    (chart a b u d G.polynomial).IsPrimitive := by
  let e:=AlgEquiv.ofBijective (chart a b u d) (chart_equiv a b u d ne)
  let F:=FractionRing K[X]
  let f:=algebraMap K[X] F
  have inj:=IsFractionRing.injective K[X] F
  have ir:Irreducible G.polynomial := by
    apply (G.polynomial_primitive gp).irreducible_iff_irreducible_map_fraction_map (K:=F) |>.mpr
    apply Polynomial.irreducible_of_degree_eq_one
    have nz:G.polynomial.map f≠0:=(map_ne_zero_iff (mapRingHom f) (map_injective f inj)).mpr (G.polynomial_ne gp)
    change (G.polynomial.map f).degree=1
    rw [degree_eq_natDegree nz,
      natDegree_map_eq_of_injective inj,G.slope_degree gp]
    rfl
  have ir':Irreducible (e G.polynomial):=(MulEquiv.irreducible_iff e).mpr ir
  apply ir'.isPrimitive
  have cap:=K1_14_1_4.affine_leading (RingHom.id K) Function.injective_id ne (b:=b)
    (C u*Polynomial.X+C d) (G.polynomial_ne gp)
  change (chart a b u d G.polynomial).natDegree≠0
  exact (cap.1.trans (G.slope_degree gp)) ▸ one_ne_zero


def window (K:Type*) [Field K] (S:Finset (ℕ×ℕ)) : Submodule K (Plane K) where
  carrier := {Q | ∀ j i,(j,i)∉S → (Q.coeff j).coeff i=0}
  zero_mem' := by simp
  add_mem' := by intro P Q hp hq j i outside;simp [hp j i outside,hq j i outside]
  smul_mem' := by intro r Q mem j i outside;simp [mem j i outside]

private def read (S:Finset (ℕ×ℕ)) : window K S→ₗ[K](S→K) where
  toFun Q t:=(Q.val.coeff t.val.1).coeff t.val.2
  map_add' := by intro P Q;funext t;simp
  map_smul' := by intro r P;funext t;simp

private theorem read_injective (S:Finset (ℕ×ℕ)) : Function.Injective (read (K:=K) S) := by
  intro P Q eq
  apply Subtype.ext
  ext j i
  by_cases yes:(j,i)∈S
  · exact congrFun eq ⟨(j,i),yes⟩
  · rw [P.property j i yes,Q.property j i yes]

/-- Only the unweighted inner rectangle is needed to measure the gain.
The whole physical window can have a ragged top edge. -/
theorem filtered_gain {G:Pade.Row K} (gp:G.primitive) (ys:Finset K) (v:K→K)
    (hits:∀ y∈ys,G.err v y=0) (k b j:ℕ) (S:Finset (ℕ×ℕ))
    (V:Submodule K (Plane K)) [FiniteDimensional K V]
    (T:Plane K→ₗ[K]Plane K) (inj:Function.Injective T)
    (bank:V≤(window K S).comap T) (inner:box K b j≤(window K S).comap T)
    (contact:∀ Q∈V,∀ y∈ys,Q∈(TerminalProjection.fibrePoint y (v y))^k) :
    finrank K V + PadeRank.gain G.graphDegree ys.card k b j ≤ S.card := by
  classical
  let full:=V ⊔ box K b j
  have fits:full≤(window K S).comap T:=sup_le bank inner
  let F:full→ₗ[K]window K S:=(T.comp full.subtype).codRestrict _ (fun q=>fits q.property)
  have recov:Function.Injective ((read S).comp F) :=
    (read_injective S).comp (fun _ _ eq=>Subtype.ext (inj (congrArg Subtype.val eq)))
  have width := LinearMap.finrank_le_finrank_of_injective recov
  rw [Module.finrank_pi,Fintype.card_coe] at width
  have gain:=PadeRank.gain_bound gp ys v hits k b j (V ⊓ box K b j) inf_le_right
    (fun Q h=>contact Q h.1)
  have dim:=Submodule.finrank_sup_add_finrank_inf_eq V (box K b j)
  rw [PadeRank.box_dimension] at dim
  change finrank K ↥(V ⊔ box K b j)≤S.card at width
  omega

end
end Research6966.PadeChart

end Merged_R6966ProofPadeChart

end ZMerged_R6966ProofPadeChart
