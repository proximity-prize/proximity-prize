import ProximityPrize.SubmissionLower.R6966ProofNativeSeedDegree
import ProximityPrize.SubmissionLower.R6960MarkedEvaluationLedger
import ProximityPrize.SubmissionLower.Band2351_ZPack0424
import ProximityPrize.SubmissionLower.Z6969Pack0096
import ProximityPrize.SubmissionLower.PortHighFinish
import ProximityPrize.SubmissionLower.R6966ProofFarChart
import ProximityPrize.SubmissionLower.R6960RetainedSurfaceClass
import ProximityPrize.SubmissionLower.R6960RetainedCrossingLift
import ProximityPrize.SubmissionLower.R6960MarkedProtocol
import ProximityPrize.SubmissionLower.R6960RetainedCompressionPureNodes
import ProximityPrize.SubmissionLower.R6960ExceptionalStage
import ProximityPrize.SubmissionLower.HighCore82258PrefixProcess


set_option Elab.async false

namespace B2351

section ZMerged_R6966ProofNativeMarkedTariff
set_option Elab.async false

namespace Research6966.NativeMarkedTariff
open _root_.Research6966
open Finset Polynomial
open K1 (K p)
open K1_14 (FX L Seeds Equation liftPoly atX graphEval seedEmbedding)
open K1_14_2 (SeedField)
open KoalaRect (axisDegree axisDegree_le_iff)
open _root_.Lower6960.TerminalMarked (determinant det_axis)
open _root_.Lower6960.RetainedCompression (project incl specialize MarkedFiber integral_project_with_width)
open CurvatureSquares (Ordinate zView)
noncomputable section
set_option maxHeartbeats 1100000
set_option backward.isDefEq.respectTransparency false

def width (total u v:ℕ) := min (p*total) (u+p*v)
private abbrev graph : Seeds→+*FX[X] := (K1_14.frobeniusGraph (F:=FX) p).toRingHom

private theorem frob_total (Q:Seeds) : (graph Q).natDegree≤p*Q.totalDegree := by
  apply (MvPolynomial.natDegree_aeval_le_weightedTotalDegree ![Polynomial.X,Polynomial.X^p] Q).trans
  apply Finset.sup_le
  intro m hm
  have bound:=MvPolynomial.le_totalDegree hm
  rw [Finsupp.sum_fintype _ _ (fun _=>rfl)] at bound
  simp only [Fin.sum_univ_two] at bound
  simp [Finsupp.weight_apply,Finsupp.sum_fintype,Fin.sum_univ_succ,smul_eq_mul]
  change m 0+m 1*2130706433 ≤ 2130706433*Q.totalDegree
  omega

theorem coeff_cap {f:Equation} {total u v:ℕ} (t:∀i,(f.coeff i).totalDegree≤total)
    (h0:axisDegree f 0≤u) (h1:axisDegree f 1≤v) (i:ℕ) :
    ((project f).coeff i).natDegree≤width total u v := by
  change ((f.map graph).coeff i).natDegree≤_
  rw [coeff_map]
  exact le_min ((frob_total _).trans (Nat.mul_le_mul_left _ (t i)))
    (K1_14.frobeniusGraph_degree p u v _ ((axisDegree_le_iff ..).mp h0 i) ((axisDegree_le_iff ..).mp h1 i))

private theorem determinant_degree {f:Equation} (pos:0<f.natDegree) {w:ℕ}
    (cap:∀i,((project f).coeff i).natDegree≤w) :
    (graph (determinant f)).natDegree≤(2*f.natDegree-1)*w := by
  unfold determinant
  rw [←resultant_map_map]
  have hd j : ((f.derivative.map graph).coeff j).natDegree≤w := by
    rw [coeff_map,coeff_derivative,map_mul]
    have c:=cap (j+1)
    change ((f.map graph).coeff (j+1)).natDegree≤w at c
    rw [coeff_map] at c
    calc
      _ ≤ (graph (f.coeff (j+1))).natDegree+(graph ((j:Seeds)+1)).natDegree := natDegree_mul_le
      _ ≤ w+0 := Nat.add_le_add c (by simp)
      _ = _ := Nat.add_zero _
  have bh : ∀ j,((f.map graph).coeff j).natDegree≤w := cap
  apply (Polynomial.natDegree_resultant_le_of_coeff_natDegree_le _ _ _ _ w w bh hd).trans
  rw [←Nat.add_mul]
  exact Nat.mul_le_mul_right _ (by omega)

private theorem graph_eval (Q:Seeds) (z:K) : (graph Q).eval (seedEmbedding z)=graphEval z Q := by
  have eh : (evalRingHom (seedEmbedding z)).comp graph=graphEval z := by
    apply MvPolynomial.ringHom_ext
    · intro c;simp [graph,K1_14.frobeniusGraph,graphEval]
    · intro i;fin_cases i <;> simp [graph,K1_14.frobeniusGraph,graphEval]
  exact DFunLike.congr_fun eh Q

/-- The same physical parameter width pays for the determinant and the
good-label factor tariff. It can be certified either by the seeded
ordinate section or by the two separate rectangular witness bounds. -/
theorem split {T:Finset K} (label:K→K) (s:K→K[X]) (inj:Set.InjOn label (T:Set K))
    {f:Equation} (pos:0<f.natDegree) (sep:(f.map (algebraMap Seeds SeedField)).Separable)
    {w:ℕ} (cap:∀i,((project f).coeff i).natDegree≤w)
    (small:(2*f.natDegree-1)*axisDegree f 0<p)
    (roots:∀γ∈T,(f.map (graphEval (label γ))).eval (atX (s γ))=0) :
    ∃ (S:Finset K) (P:Ordinate), S⊆T ∧ P≠0 ∧ P.natDegree=f.natDegree ∧
      (zView P).natDegree≤w ∧
      (∀γ∈S,MarkedFiber P (algebraMap K L (label γ)) (liftPoly (s γ))) ∧
      T.card≤(2*f.natDegree-1)*w+S.card := by
  classical
  let B:=T.filter (fun γ=>graphEval (label γ) (determinant f)=0)
  let S:=T\B
  have nz:determinant f≠0:=resultant_derivative_ne_zero_of_separable_map_fractionField f sep
  have ne:graph (determinant f)≠0:=K1_14.frobeniusGraph_ne_zero p (by decide) _ nz
    ((det_axis f 0).trans_lt small)
  have eq:(B.image (fun γ=>seedEmbedding (label γ))).card=B.card :=
    card_image_of_injOn (fun x hx y hy h=>inj (mem_filter.mp hx).1 (mem_filter.mp hy).1 (seedEmbedding.injective h))
  have bad:B.card≤(2*f.natDegree-1)*w:=by
    rw [←eq]
    apply le_trans _ (determinant_degree pos cap)
    apply Polynomial.card_le_degree_of_subset_roots
    rintro _ hz
    obtain ⟨γ,hγ,rfl⟩:=mem_image.mp hz
    exact (mem_roots ne).mpr ((graph_eval _ _).trans (mem_filter.mp hγ).2)
  have axisSmall:axisDegree f 0<p:=
    (Nat.le_mul_of_pos_left _ (by omega : 0<2*f.natDegree-1)).trans_lt small
  have fn:f≠0:=by intro eq;simp [eq] at pos
  obtain ⟨d,P,dn,pn,de,wd,called⟩:=integral_project_with_width f fn axisSmall w cap
  refine ⟨S,P,sdiff_subset,pn,de,wd,?_,?_⟩
  · intro γ hγ
    have hT:γ∈T:=(mem_sdiff.mp hγ).1
    have safe:graphEval (label γ) (determinant f)≠0 := fun zero=>(mem_sdiff.mp hγ).2 (mem_filter.mpr ⟨hT,zero⟩)
    have full:=natDegree_map_eq_of_resultant_derivative_padded_ne_zero _ _ le_rfl safe
    have sg:=separable_map_of_resultant_derivative_padded_ne_zero _ _ le_rfl (by omega) safe
    have nz':incl d≠0:=(map_ne_zero_iff incl (IsFractionRing.injective (Polynomial L) FX)).mpr dn
    have eq:=called (label γ)
    refine ⟨?_,?_,?_⟩
    · rw [←natDegree_map_eq_of_injective (IsFractionRing.injective (Polynomial L) FX),eq,natDegree_C_mul nz',full,de]
    · rw [eq];exact sg.unit_mul (isUnit_C.mpr nz'.isUnit)
    · apply (IsFractionRing.injective (Polynomial L) FX)
      rw [← Polynomial.eval_map_apply,eq,map_zero,eval_mul,eval_C]
      exact mul_eq_zero.mpr (Or.inr (roots γ hT))
  · have partition:=card_sdiff_add_card_eq_card (show B⊆T from filter_subset ..)
    change T.card≤_+(T\B).card
    omega

end
end Research6966.NativeMarkedTariff

end ZMerged_R6966ProofNativeMarkedTariff

section ZMerged_R6966ProofNearBook
set_option Elab.async false

-- merged module Z6969Pack0427
section Merged_Z6969Pack0427

set_option Elab.async false

-- Source: Research6969.NearMarked
section Z6969Source0436
set_option autoImplicit true
namespace Research6969.NearMarked
open _root_.Research6969
open Polynomial Finset
open K1 (K)
open K1_14 (FX Seeds Equation graphEval atX)
open K1_14_2 (SeedField)
open KoalaRect (axisDegree)
open Research6966.NativeMarkedTariff (width)
noncomputable section

/-- A retained root of degree at most 47 can use the same field-theoretic
price at every transition height, including roots reassigned across packets. -/
theorem count {u deleted} {M:P1.ModelAt 33911 u deleted} {Γ T:Finset K}
    (F:P1.FamilyAt 179662 M Γ) (sub:T⊆Γ) (hi:M.overhead.toNat≤2733)
    {f:Equation} (positive:0<f.natDegree) (separable:(f.map (algebraMap Seeds SeedField)).Separable)
    (n v x y:ℕ) (large:3≤n) (legal:n<48) (deg:f.natDegree≤n)
    (total:∀ i,(f.coeff i).totalDegree≤v) (xc:axisDegree f 0≤x) (yc:axisDegree f 1≤y)
    (small:(2*f.natDegree-1)*axisDegree f 0<K1.p)
    (roots:∀γ∈T,(f.map (graphEval (M.label γ))).eval (atX (F.scalar γ))=0) :
    T.card≤(Far6969FactorPrice.rate n+2*f.natDegree-1)*width v x y+(n-1)*f.natDegree := by
  classical
  have inject:Function.Injective M.label:=fun _ _ h=>sub_left_inj.mp h
  obtain ⟨S,P,inside,pn,pe,wide,marks,split⟩:=Research6966.NativeMarkedTariff.split M.label F.scalar
    inject.injOn positive separable (Research6966.NativeMarkedTariff.coeff_cap total xc yc) small roots
  have domain:S⊆Γ:=inside.trans sub
  have words:RetainedShortening.Word 179662 133804 M.word F.scalar S:=by
    refine ⟨F.distinct.mono domain,?_,?_⟩
    · intro γ hγ
      rcases (F.mark γ (domain hγ)).scalar_degree with zero|bd
      · simp [zero]
      · change ((F.scalar γ).natDegree:ℤ)≤131071+M.overhead at bd
        omega
    · intro γ hγ
      let m:=F.mark γ (domain hγ)
      exact ⟨m.bad.support,m.bad.agreement,m.scalar_hits⟩
  have pay:=B2351.Research6969.Near6969FactorPrice.price words (fun γ=>algebraMap K K1_14.L (M.label γ))
    ((algebraMap K K1_14.L).injective.comp inject) P pn n _ large (legal.trans (by decide)) (pe.le.trans deg) wide marks
  rw [pe] at pay
  apply split.trans
  calc _ ≤ (2*f.natDegree-1)*width v x y+
        (Far6969FactorPrice.rate n*width v x y+(n-1)*f.natDegree) := Nat.add_le_add_left pay _
    _ = _ := by
      rw [show Far6969FactorPrice.rate n+2*f.natDegree-1=
        Far6969FactorPrice.rate n+(2*f.natDegree-1) by omega,Nat.add_mul]
      omega

end
end Research6969.NearMarked
end Z6969Source0436

-- Source: Research6969.NearMarked64
section Z6969Source0437
set_option autoImplicit true
-- Adapted from the promoted lower-track proof at 2a99570fe043b6dabeac1e52f807826c8859d717.
set_option Elab.async false
set_option maxRecDepth 18000
set_option maxHeartbeats 2600000
namespace Research6969.NearMarked
open _root_.Research6969
open Polynomial Finset
open K1 (K)
open K1_14 (FX Seeds Equation graphEval atX)
open K1_14_2 (SeedField)
open KoalaRect (axisDegree)
open Research6966.NativeMarkedTariff (width)
noncomputable section

/-- A retained root of degree at most 63 can use the same field-theoretic
price at every transition height, including roots reassigned across packets. -/
theorem count64 {u deleted} {M:P1.ModelAt 33911 u deleted} {Γ T:Finset K}
    (F:P1.FamilyAt 179662 M Γ) (sub:T⊆Γ) (hi:M.overhead.toNat≤2733)
    {f:Equation} (positive:0<f.natDegree) (separable:(f.map (algebraMap Seeds SeedField)).Separable)
    (n v x y:ℕ) (large:3≤n) (legal:n<64) (deg:f.natDegree≤n)
    (total:∀ i,(f.coeff i).totalDegree≤v) (xc:axisDegree f 0≤x) (yc:axisDegree f 1≤y)
    (small:(2*f.natDegree-1)*axisDegree f 0<K1.p)
    (roots:∀γ∈T,(f.map (graphEval (M.label γ))).eval (atX (F.scalar γ))=0) :
    T.card≤(B2351.Research6969.Near6969FactorPrice.rate n+2*f.natDegree-1)*width v x y+(n-1)*f.natDegree := by
  classical
  have inject:Function.Injective M.label:=fun _ _ h=>sub_left_inj.mp h
  obtain ⟨S,P,inside,pn,pe,wide,marks,split⟩:=Research6966.NativeMarkedTariff.split M.label F.scalar
    inject.injOn positive separable (Research6966.NativeMarkedTariff.coeff_cap total xc yc) small roots
  have domain:S⊆Γ:=inside.trans sub
  have words:RetainedShortening.Word 179662 133804 M.word F.scalar S:=by
    refine ⟨F.distinct.mono domain,?_,?_⟩
    · intro γ hγ
      rcases (F.mark γ (domain hγ)).scalar_degree with zero|bd
      · simp [zero]
      · change ((F.scalar γ).natDegree:ℤ)≤131071+M.overhead at bd
        omega
    · intro γ hγ
      let m:=F.mark γ (domain hγ)
      exact ⟨m.bad.support,m.bad.agreement,m.scalar_hits⟩
  have pay:=B2351.Research6969.Near6969FactorPrice.price words (fun γ=>algebraMap K K1_14.L (M.label γ))
    ((algebraMap K K1_14.L).injective.comp inject) P pn n _ large legal (pe.le.trans deg) wide marks
  rw [pe] at pay
  apply split.trans
  calc _ ≤ (2*f.natDegree-1)*width v x y+
        (B2351.Research6969.Near6969FactorPrice.rate n*width v x y+(n-1)*f.natDegree) := Nat.add_le_add_left pay _
    _ = _ := by
      rw [show B2351.Research6969.Near6969FactorPrice.rate n+2*f.natDegree-1=
        B2351.Research6969.Near6969FactorPrice.rate n+(2*f.natDegree-1) by omega,Nat.add_mul]
      omega

end
end Research6969.NearMarked
end Z6969Source0437

-- Source: Research6969.JointMarked
section Z6969Source0438
set_option autoImplicit true
namespace Research6969.JointMarked
open _root_.Research6969
noncomputable section
open K1 (K I p)
open K1_14 (Equation Jet Seeds FX graphEval atX jetAt)
open K1_14_3 (Surface ProjectedProduct SeedField)
open Finset Polynomial
open scoped Classical

def price (e v:ℕ):ℕ:=
  if e=0 then 0 else
    (B2351.Research6969.Near6969FactorPrice.rate (max 3 e)+2*e-1)*(p*v)+(max 3 e-1)*e

theorem owned_count {u del} {M:P1.ModelAt 33911 u del} {Γ S:Finset K}
    (F:P1.FamilyAt 179662 M Γ) (sub:S⊆Γ) (hi:M.overhead.toNat≤2733) (f:Equation)
    (prim:f.IsPrimitive) (sep:(f.map (algebraMap Seeds SeedField)).Separable) (grade:f.natDegree<64)
    {v:ℕ} (cap:K1_14_4.seedDegree f≤v) (small:(2*f.natDegree-1)*v<p)
    (roots:∀γ∈S,(f.map (graphEval (M.label γ))).eval (atX (F.scalar γ))=0) :
    S.card≤price f.natDegree v := by
  classical
  by_cases zero:f.natDegree=0
  · have unit:=JointOwnership.zero_grade_unit prim zero
    have empty:S=∅:=by
      apply eq_empty_iff_forall_notMem.mpr
      intro z hz
      have nu:IsUnit ((f.map (graphEval (M.label z))).eval (atX (F.scalar z))):=
        (unit.map (mapRingHom (graphEval (M.label z)))).map (evalRingHom (atX (F.scalar z)))
      exact nu.ne_zero (roots z hz)
    simp [empty]
  have all:∀i,(f.coeff i).totalDegree≤v := (K1_14_4.seedDegree_le_iff ..).mp cap
  have axis (j:Fin 2):KoalaRect.axisDegree f j≤v:=
    (KoalaRect.axisDegree_le_iff ..).mpr fun i=>(MvPolynomial.degreeOf_le_totalDegree _ _).trans (all i)
  have actual:=NearMarked.count64 F sub hi (Nat.pos_of_ne_zero zero) sep (max 3 f.natDegree) v v v
    (le_max_left ..) (max_lt (by decide) grade) (le_max_right ..) all (axis 0) (axis 1)
    ((Nat.mul_le_mul_left _ (axis 0)).trans_lt small) roots
  exact actual.trans (by
    rw [price,if_neg zero]
    apply Nat.add_le_add_right
    exact Nat.mul_le_mul_left _ (min_le_left _ _))

/-- Count the union of the two actual projected families, assigning every
mark on their common part to the primary projection exactly once. -/
theorem both {u del} {M:P1.ModelAt 33911 u del} {Γ S:Finset K}
    (F:P1.FamilyAt 179662 M Γ) (sub:S⊆Γ) (hi:M.overhead.toNat≤2733)
    {A B:Finset Surface} {primary rescue whole:Equation} (main:ProjectedProduct A primary)
    (other:ProjectedProduct B rescue) (union:ProjectedProduct (A∪B) whole)
    {v w:ℕ} (cmain:K1_14_4.seedDegree primary≤v) (cother:K1_14_4.seedDegree rescue≤w)
    (grade:whole.natDegree<64)
    (smallV:(2*whole.natDegree-1)*v<p) (smallW:(2*whole.natDegree-1)*w<p)
    (owners:∀z∈S,∃Q∈A∪B,∀P∈Q.asIdeal,jetAt P (M.label z) (F.scalar z)=0) :
    ∃ i j:ℕ,i=primary.natDegree ∧ i+j=whole.natDegree ∧
      S.card≤price i v+price j w := by
  classical
  obtain ⟨e,eq,dvd,_,degrees,sep,_⟩:=JointOwnership.exclusive main other union
  obtain ⟨prim,seed,_⟩:=JointOwnership.rescue_caps other dvd
  let ev (z:K):Equation→+*FX:=eval₂RingHom (graphEval (M.label z)) (atX (F.scalar z))
  let P:=S.filter fun z=>ev z primary=0
  let E:=S\P
  have actual (z:K) (hz:z∈S):ev z whole=0:=by
    obtain ⟨Q,hQ,hit⟩:=owners z hz
    simpa [ev,jetAt] using hit (C whole) (union.vanishes Q hQ)
  have read (z:K) (f:Equation):ev z f=(f.map (graphEval (M.label z))).eval (atX (F.scalar z)):=by
    simp [ev,Polynomial.eval_map]
  have mainSub:P⊆S:=filter_subset _ _
  have exclSub:E⊆S:=sdiff_subset
  have lp:primary.natDegree≤whole.natDegree:=by omega
  have le':e.natDegree≤whole.natDegree:=by omega
  have priceP:=owned_count F (mainSub.trans sub) hi primary main.primitive main.separable (lp.trans_lt grade) cmain
    ((Nat.mul_le_mul_right v (Nat.sub_le_sub_right (Nat.mul_le_mul_left 2 lp) 1)).trans_lt smallV) (by
      intro z hz;rw [←read];exact (mem_filter.mp hz).2)
  have priceE:=owned_count F (exclSub.trans sub) hi e prim sep (le'.trans_lt grade) (seed.trans cother)
    ((Nat.mul_le_mul_right w (Nat.sub_le_sub_right (Nat.mul_le_mul_left 2 le') 1)).trans_lt smallW) (by
      intro z hz
      have atZ:=actual z (exclSub hz)
      rw [eq,map_mul] at atZ
      rw [←read]
      exact (mul_eq_zero.mp atZ).resolve_left (fun zero=>(mem_sdiff.mp hz).2 (mem_filter.mpr ⟨exclSub hz,zero⟩)))
  refine ⟨_,_,rfl,degrees,?_⟩
  have split:E.card+P.card=S.card:=card_sdiff_add_card_eq_card mainSub
  omega

end
end Research6969.JointMarked
end Z6969Source0438

-- Source: Research6969.MixedSectionCredit
section Z6969Source0439
set_option autoImplicit true
namespace Research6969.MixedSectionCredit
open _root_.Research6969
noncomputable section
open K1 K1_14 K1_14_2 K1_14_2_2 K1_14_2_2_7_2
open Finset

/-- The mixed generic line pays for at least the ordinate section on every active surface. -/
theorem section_le (I : Ideal Ambient) (active : Active I) :
    sectionDegree I 1 ≤ sectionDegree I 2 := by
  classical
  obtain ⟨nonempty,dimension⟩ := K1_14_2_2_7_2_1.proof I active
  obtain ⟨prime,_⟩ := K1_14_2_2_7_2_5.proof I active.prime nonempty
  let _ : (seedIdeal I).IsPrime := prime
  let _ : IsDomain (JetSeedSection I) := inferInstanceAs (IsDomain (SeedAmbient ⧸ seedIdeal I))
  have ids : K1_14_2_2_7_2.c2 := K1_14_2_2_7_2_2.of_children
    K1_14_2_2_7_2_2_1.proof K1_14_2_2_7_2_2_2.proof K1_14_2_2_7_2_2_3.proof
  obtain ⟨seed,y,mixed⟩ := ids I active
  let _ : CharP SeedField p := charP_of_injective_ringHom
    ((algebraMap FX SeedField).comp seedEmbedding).injective p
  obtain ⟨places⟩ := K1_14_2_2_7_2_3.proof p SeedField (JetSeedSection I) dimension
    (seedCoord I 1) (seedCoord I 2) (seedCoord I 3)
    (by rw [seed]; exact active.seed_size.1) (by rw [seed]; exact active.seed_size.2)
  rw [← y, ← mixed, places.degree_eq (seedCoord I 2), places.line_eq]
  exact sum_le_sum fun i _ => Nat.mul_le_mul_right _ (le_max_left _ _)

/-- This is the mass comparison used on both lists of terminal parents. -/
theorem mass_le (S : Finset (Ideal Ambient)) (active : ∀ I ∈ S, Active I) :
    mass S 1 ≤ mass S 2 :=
  sum_le_sum fun I h => section_le I (active I h)

/-- A slope-free cut on a production surface has exactly the two mixed
coefficients in the shortened surface price on its moving curve components. -/
theorem moving_cut (I : Ideal Ambient) (active : Active I) (P : Jet) (y seed : ℕ)
    (caps : RowCaps P (⟨0,y,0,seed⟩ : Shape)) (proper : toJet P ∉ I) :
    curveSeedMass (K1_14_2_2_7.movingComponents I P) ≤
        seed * sectionDegree I 0 + y * sectionDegree I 1 ∧
    curveYMass (K1_14_2_2_7.movingComponents I P) ≤ seed * sectionDegree I 1 := by
  have a:=P0_10R.Bridge.cut_seed_mass (⟨0,y,0,seed⟩ : Shape) I P (Nat.zero_le _) active caps proper
  have b:=P0_10R.Bridge.cut_ordinate_mass (⟨0,y,0,seed⟩ : Shape) I P (Nat.zero_le _) active caps proper
  constructor
  · simpa [dot,weight,Fin.sum_univ_succ] using a
  · simpa [dot,weight,Fin.sum_univ_succ] using b

end
end Research6969.MixedSectionCredit
end Z6969Source0439

end Merged_Z6969Pack0427

-- merged module R6966ProofNearBook
section Merged_R6966ProofNearBook

set_option Elab.async false

namespace Research6966.NearBook
open _root_.Research6966
open Finset
open K1 (K)
open K1_14 (Jet Equation)
open K1_14_1 (CRTLift PoleData)
open K1_14_2 (Ambient toJet)
open K1_14_2_2 (Active mass mass_mono sectionDegree)
open K1_14_3 (Surface Parent ProjectedProduct)

open KoalaRect (axisDegree axisDegree_le_iff)
open scoped Classical
noncomputable section
set_option backward.isDefEq.respectTransparency false

















































def owning (G:Jet) (S:Finset Surface) := S.filter (fun q=>G∈q.asIdeal)
def outside (G:Jet) (S:Finset Surface) := S.filter (fun q=>G∉q.asIdeal)
def ownerSources (G:Jet) (J:Finset (Ideal Ambient)) := J.filter (fun j=>toJet G∈j)
def otherSources (G:Jet) (J:Finset (Ideal Ambient)) := J.filter (fun j=>toJet G∉j)

theorem split_mass (G:Jet) (J:Finset (Ideal Ambient)) (k:Fin 4) :
    mass (ownerSources G J) k+mass (otherSources G J) k=mass J k :=
  sum_filter_add_sum_filter_not ..























theorem axis_total {f:Equation} {d:ℕ} (cap:∀ i,(f.coeff i).totalDegree≤d) (z:Fin 2) :
    axisDegree f z≤d := (axisDegree_le_iff ..).mpr (fun i=>(MvPolynomial.degreeOf_le_totalDegree ..).trans (cap i))









end
end Research6966.NearBook

end Merged_R6966ProofNearBook

end ZMerged_R6966ProofNearBook

end B2351
