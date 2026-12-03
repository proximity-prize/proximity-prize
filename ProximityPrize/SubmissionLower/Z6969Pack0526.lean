import ProximityPrize.SubmissionLower.R6966ProofPhysicalChartAtMark
import ProximityPrize.SubmissionLower.R6966ProofNativeWitnessBank
import ProximityPrize.SubmissionLower.R6966ProofNativeGraphExceptional
import Mathlib.Algebra.MvPolynomial.Nilpotent
import ProximityPrize.SubmissionLower.R6966ProofPhysicalSeparant
import ProximityPrize.SubmissionLower.R6966ProofNonlinearMarkDegrees
import ProximityPrize.SubmissionLower.FrontBranch3
set_option Elab.async false

-- merge9 module R6966ProofPhysicalHelperTariff
section Merged_R6966ProofPhysicalHelperTariff

section ZMerged_R6966ProofFixedNodeTariff
set_option Elab.async false

-- merged module R6966ProofIntegralGraphModels
section Merged_R6966ProofIntegralGraphModels

set_option Elab.async false

namespace Research6966.IntegralGraphModels
open Polynomial Finset
open K1_14 (Jet Seeds)
open K1_14_1 (PoleData CRTLift Source RawSource jetConstant)
open K1_14_1_4 (doubleMap evalRaw specialized)
open PhysicalPrimitiveCoeffs (R rawCoeff)
open scoped Polynomial
noncomputable section
set_option maxHeartbeats 750000
set_option maxSynthPendingDepth 24
set_option backward.isDefEq.respectTransparency false

private theorem deg_associated {S:Type*} [CommRing S] [IsDomain S] {A B:S[X]}
    (ab:Associated A B) (bn:B≠0) : A.natDegree=B.natDegree :=
  le_antisymm (natDegree_le_of_dvd ab.dvd bn) (natDegree_le_of_dvd ab.dvd' (ab.ne_zero_iff.mpr bn))

private theorem linear_prime {S:Type*} [CommRing S] [IsDomain S] [UniqueFactorizationMonoid S]
    {A:S[X]} (p:A.IsPrimitive) (deg:A.natDegree=1) : Prime A := by
  classical
  let := UniqueFactorizationMonoid.strongNormalizationMonoid (α:=S)
  let := UniqueFactorizationMonoid.toNormalizedGCDMonoid S
  let F:=FractionRing S
  have irr:Irreducible A := by
    apply (Polynomial.IsPrimitive.irreducible_iff_irreducible_map_fraction_map (R:=S) (K:=F) (p:=A) p).mpr
    apply irreducible_of_degree_eq_one
    let f:=algebraMap S F
    have inj:=IsFractionRing.injective S F
    have an:A.map f≠0:=(map_ne_zero_iff (mapRingHom f) (map_injective _ inj)).mpr p.ne_zero
    change (A.map f).degree=1
    rw [degree_eq_natDegree an,natDegree_map_eq_of_injective inj,deg];rfl
  exact irr.prime

/-- These two polynomial equations are chosen globally, before any label
or evaluation node. Each is prime in the ring with all variables integral. -/
structure Model {h} {D:PoleData h} {Crt:CRTLift D} {N:Jet} (M:HelperPhysicalModel.Model Crt N) where
  original : Source
  raw : Source
  original_prime : Prime original
  raw_prime : Prime raw
  original_slope : original.natDegree=1
  raw_slope : raw.natDegree=1
  original_eq : Associated (doubleMap K1_14_1_4.centerBase original) N
  raw_eq : Associated (doubleMap rawCoeff raw) M.raw

theorem exists_model {h} {D:PoleData h} {Crt:CRTLift D} {N:Jet} (M:HelperPhysicalModel.Model Crt N)
    (prime:Prime N) (slope:N.natDegree=1) : Nonempty (Model M) := by
  obtain ⟨P,pp,pa⟩:=PhysicalPrimitiveCoeffs.global_native prime
  have ps:P.natDegree=1:=by
    have eq:=deg_associated pa prime.ne_zero
    change (P.map (mapRingHom K1_14_1_4.centerBase)).natDegree=_ at eq
    rwa [natDegree_map_eq_of_injective (map_injective _ PadeRawField.center_injective),slope] at eq
  have rdeg:M.raw.natDegree=1:=by
    let f:=mapRingHom evalRaw
    have inj:Function.Injective f:=map_injective _ PadeRawField.eval_injective
    have ne: (jetConstant M.c:K1_14_3.SeedField[X][X])≠0:=C_ne_zero.mpr (C_ne_zero.mpr M.unit_c)
    have native:=K1_14_1_4.specialized_leading Crt prime.ne_zero
    have top:=(natDegree_map_eq_of_injective inj M.raw).symm
    change M.raw.natDegree=(doubleMap evalRaw M.raw).natDegree at top
    rw [top,M.eq,natDegree_mul ne native.2.2,native.1,slope]
    simp [jetConstant]
  obtain ⟨Q,qp,qa⟩:=PhysicalPrimitiveCoeffs.global_raw (linear_prime M.primitive rdeg)
  have qs:Q.natDegree=1:=by
    have eq:=deg_associated qa M.primitive.ne_zero
    change (Q.map (mapRingHom rawCoeff)).natDegree=_ at eq
    rw [natDegree_map_eq_of_injective (map_injective _ (map_injective _ (IsFractionRing.injective K1_14_1.SeedPoly K1_14_1.SeedField))),rdeg] at eq
    exact eq
  exact ⟨⟨P,Q,pp,qp,ps,qs,pa,qa⟩⟩

private theorem assoc_scalar {S:Type*} [CommRing S] [IsDomain S] {P Q:S[X][X]} (eq:Associated P Q) :
    ∃ c:S,IsUnit c ∧ P=jetConstant c*Q := by
  obtain ⟨v,id⟩:=eq.symm
  obtain ⟨c,unit,val⟩:=GlobalPrimitive.unit_constant v.isUnit
  exact ⟨c,unit,id.symm.trans (val ▸ mul_comm _ _)⟩

theorem Model.native_scalar {h} {D:PoleData h} {Crt:CRTLift D} {N:Jet} {M:HelperPhysicalModel.Model Crt N}
    (data:Model M) : ∃ c:Seeds,IsUnit c ∧ doubleMap K1_14_1_4.centerBase data.original=jetConstant c*N :=
  assoc_scalar data.original_eq

theorem Model.raw_weight {h} {D:PoleData h} {Crt:CRTLift D} {N:Jet} {M:HelperPhysicalModel.Model Crt N}
    (data:Model M) (w j i n:ℕ) (nz:(((data.raw.coeff j).coeff i).coeff n)≠0) :
    n+w*i+(w-1)*j≤RawPhysicalDegree.weight w (w-1) M.raw := by
  obtain ⟨d,unit,id⟩:=assoc_scalar data.raw_eq
  obtain ⟨c,cu,dc⟩:=Polynomial.isUnit_iff.mp unit
  rw [←dc] at id
  have eq:=congrArg (fun P:RawSource=>((P.coeff j).coeff i).coeff n) id
  simp only [doubleMap,PhysicalPrimitiveCoeffs.rawCoeff,coe_mapRingHom,coeff_map,jetConstant,
    RingHom.comp_apply,coeff_C_mul] at eq
  have alive:((M.raw.coeff j).coeff i).coeff n ≠ 0 := by
    intro z;rw [z,mul_zero] at eq
    exact nz ((map_eq_zero_iff _ (IsFractionRing.injective K1_14_1.SeedPoly K1_14_1.SeedField)).mp eq)
  exact (RawPhysicalDegree.bounded_iff ..).mpr le_rfl j i n alive

end
end Research6966.IntegralGraphModels

end Merged_R6966ProofIntegralGraphModels

-- merged module R6966ProofFixedNodeTariff
section Merged_R6966ProofFixedNodeTariff

set_option Elab.async false

namespace Research6966.FixedNodeTariff
open Polynomial Finset Module WordSurfaceMarks
open scoped Polynomial
noncomputable section
set_option maxHeartbeats 600000
variable {K I ι:Type*} [Field K] [Fintype I] [DecidableEq I] [Fintype ι]

/-- Count all marked words from their regular agreement nodes. The
per-word polynomial controls which nodes are regular. Each individual
node is priced in the two-seed plane, with the sharp total-degree constant. -/
theorem count (p:ι→Fin 2→K) (words:ι→K[X]) (distinct:Function.Injective words)
    (nodes:I→K) (inj:Function.Injective nodes) (received:I→K)
    (A B:FixedNodeRows.Row (Fin 2) K) (d u a singular:ℕ)
    (ha:∀ i,(A.coeff i).totalDegree≤u) (hb:∀ i,(B.coeff i).totalDegree≤u)
    (fac:∀ j≤d,(j.factorial:K)≠0) (gap:d<a) (deg:∀ z,(words z).natDegree≤d)
    (law:∀ z,FixedNodeRows.evaluate (p z) (words z) A*(words z).derivative=FixedNodeRows.evaluate (p z) (words z) B)
    (enough:∀ z,∃ T:Finset I,a≤T.card ∧ ∀i∈T,(words z).eval (nodes i)=received i)
    (witness:∀ z,∃ S:K[X],S≠0 ∧ S.natDegree≤singular ∧ ∀i,S.eval (nodes i)≠0 →
      (FixedNodeRows.evaluate (p z) (words z) A).eval (nodes i)≠0) :
    Fintype.card ι*(a-singular) ≤ Fintype.card I*
      ((((Fintype.card I-a)*((2*d-1)*u)+(a-d))^2)/(a-d)^2) := by
  classical
  let reg (z:ι) (i:I):Prop := (words z).eval (nodes i)=received i ∧
    (FixedNodeRows.evaluate (p z) (words z) A).eval (nodes i)≠0
  let good (i:I):=univ.filter (fun z=>reg z i)
  let price:=(((Fintype.card I-a)*((2*d-1)*u)+(a-d))^2)/(a-d)^2
  have column (i:I):(good i).card≤price := by
    let cut (j:I):=FixedNodeRows.test A B d (nodes i) (received i) (nodes j) (received j)
    let pp (z:↥(good i)):=p z.val
    have hitTest (z:↥(good i)) (j:I):MvPolynomial.eval (pp z) (cut j)=0 ↔
        (words z.val).eval (nodes j)=received j := by
      have t:reg z.val i:=(mem_filter.mp z.property).2
      exact FixedNodeRows.test_detects _ _ _ _ _ _ t.1 _ _ (law z) t.2 _ (deg z) fac
    have height (j:I):cut j∈MvPolynomial.restrictWeightAtMost (fun _:Fin 2=>1) ((2*d-1)*u) := by
      apply MvPolynomial.mem_restrictWeightAtMost.mpr
      intro e he
      have b:=MvPolynomial.le_totalDegree he
      have eq:e.weight (fun _:Fin 2=>1)=e.degree := by rw [Finsupp.degree_eq_weight_one]
      rw [eq]
      exact b.trans (FixedNodeRows.test_degree A B d u _ _ _ _ ha hb)
    have bound:=WordUnconstrainedPrice.plane pp cut ((2*d-1)*u) a d gap height (by
      intro z
      obtain ⟨T,size,hits⟩:=enough z.val
      exact size.trans (card_le_card (fun j mem=>hit.mpr ((hitTest z j).mpr (hits j mem)))))
      (WordSurfacePrice.word_overlap pp cut nodes inj received (fun z=>words z.val)
        (distinct.comp Subtype.val_injective) d (fun z=>deg z.val) hitTest)
    apply (Nat.le_div_iff_mul_le (pow_pos (by omega : 0<a-d) 2)).mpr
    simpa only [Fintype.card_coe] using bound
  have row (z:ι):a-singular≤(univ.filter (reg z)).card := by
    obtain ⟨T,size,agree⟩:=enough z
    obtain ⟨S,sn,sd,regular⟩:=witness z
    have hits:=QuadraticWeight.regular_hits nodes inj T S sn
    have sub:T.filter (fun i=>S.eval (nodes i)≠0)⊆univ.filter (reg z) := by
      intro i hi
      obtain ⟨mem,unit⟩:=mem_filter.mp hi
      exact mem_filter.mpr ⟨mem_univ _,agree i mem,regular i unit⟩
    have cnt:=card_le_card sub
    omega
  have balance:(∑ z:ι,(univ.filter (reg z)).card)=(∑ i:I,(good i).card) := by
    simp only [good,card_filter];rw [sum_comm]
  have left:=sum_le_sum (s:=univ) (fun z _=>row z)
  have right:=sum_le_sum (s:=univ) (fun i _=>column i)
  rw [balance] at left
  simpa only [sum_const,card_univ,smul_eq_mul] using left.trans right

end
end Research6966.FixedNodeTariff

end Merged_R6966ProofFixedNodeTariff

end ZMerged_R6966ProofFixedNodeTariff

section ZMerged_R6966ProofPhysicalOriginal
set_option Elab.async false

namespace Research6966.PhysicalOriginal
open Polynomial Finset Module
open K1_14 (L FX Seeds Jet graphEval atX liftPoly seedEmbedding)
open K1_14_1 (PoleData CRTLift Source seedPair jetConstant)
open K1_14_1_4 (doubleMap centerBase)
open PhysicalPrimitiveCoeffs (R transpose)
open scoped Polynomial
noncomputable section
set_option maxHeartbeats 800000
set_option maxSynthPendingDepth 20
set_option backward.isDefEq.respectTransparency false

def evalSeed (t:Fin 2→L) : R→+*L[X]:=mapRingHom (MvPolynomial.eval t)
def param (t:Fin 2→L) : Fin 2→FX:=fun i=>algebraMap L FX (t i)
def atWord (t:Fin 2→L) (S:L[X]): R[X]→+*L[X] := eval₂RingHom (evalSeed t) S
def integralA (P:Source) : FixedNodeRows.Row (Fin 2) L:=(P.coeff 1).map transpose.toRingHom
def integralB (P:Source) : FixedNodeRows.Row (Fin 2) L:=-(P.coeff 0).map transpose.toRingHom

theorem transpose_eval (t:Fin 2→L) :
    (MvPolynomial.eval (fun i=>C (t i))).comp transpose.toRingHom=evalSeed t := by
  apply Polynomial.ringHom_ext'
  · apply MvPolynomial.ringHom_ext
    · intro c
      have k:(MvPolynomial.optionEquivLeft L (Fin 2)).symm (C (MvPolynomial.C c))=MvPolynomial.C c :=
        (MvPolynomial.optionEquivLeft L (Fin 2)).symm_apply_eq.mpr (MvPolynomial.optionEquivLeft_C L _ c).symm
      change MvPolynomial.eval _ ((MvPolynomial.optionEquivRight L _) ((MvPolynomial.optionEquivLeft L _).symm (C (MvPolynomial.C c))))=_
      rw [k,MvPolynomial.optionEquivRight_C,MvPolynomial.eval_C]
      simp [evalSeed]
    · intro i
      change MvPolynomial.eval _ ((MvPolynomial.optionEquivRight L _) ((MvPolynomial.optionEquivLeft L _).symm (C (MvPolynomial.X i))))=_
      rw [MvPolynomial.optionEquivLeft_symm_C_X,MvPolynomial.optionEquivRight_X_some,MvPolynomial.eval_X]
      simp [evalSeed]
  · change MvPolynomial.eval _ ((MvPolynomial.optionEquivRight L _) ((MvPolynomial.optionEquivLeft L _).symm Polynomial.X))=_
    rw [MvPolynomial.optionEquivLeft_symm_X,MvPolynomial.optionEquivRight_X_none,MvPolynomial.eval_C]
    simp [evalSeed]

theorem integral_slope (P:Source) (t:Fin 2→L) (S:L[X]) :
    FixedNodeRows.evaluate t S (integralA P)=atWord t S (P.coeff 1) := by
  change ((P.coeff 1).map transpose.toRingHom).eval₂ _ S=_
  rw [eval₂_map,transpose_eval];rfl

theorem integral_rhs (P:Source) (t:Fin 2→L) (S:L[X]) :
    FixedNodeRows.evaluate t S (integralB P) = -atWord t S (P.coeff 0) := by
  change (-((P.coeff 0).map transpose.toRingHom)).eval₂ _ S=_
  rw [eval₂_neg,eval₂_map,transpose_eval];rfl

private theorem at_fraction (t:Fin 2→L) :
    (algebraMap L[X] FX).comp (evalSeed t)=(MvPolynomial.eval (param t)).comp centerBase := by
  have move:(algebraMap L[X] FX).comp (MvPolynomial.eval (fun i=>C (t i)))=
      (MvPolynomial.eval (param t)).comp (MvPolynomial.map (algebraMap L[X] FX)) := by
    apply MvPolynomial.ringHom_ext
    · intro c;simp
    · intro i;simp [param,IsScalarTower.algebraMap_apply L L[X] FX]
  apply RingHom.ext
  intro x
  change algebraMap L[X] FX (evalSeed t x)=MvPolynomial.eval (param t) (centerBase x)
  rw [←PhysicalPrimitiveCoeffs.transpose_agrees]
  have a:=RingHom.congr_fun move (transpose x)
  rw [←transpose_eval]
  exact a

private theorem pair_map {A B:Type*} [CommRing A] [CommRing B] (f:A→+*B) (x:A) (n:ℕ) :
    (fun i=>f ((![x,x^n]:Fin 2→A) i))=![f x,(f x)^n] := by
  funext i;fin_cases i
  · rfl
  · exact map_pow f x n

private theorem pair (z:K1.K) : MvPolynomial.eval (param (seedPair z))=graphEval z := by
  apply congrArg MvPolynomial.eval
  have e:algebraMap L FX (algebraMap K1.K L z)=seedEmbedding z:=
    IsScalarTower.algebraMap_apply L L[X] FX _
  exact (pair_map (algebraMap L FX) (algebraMap K1.K L z) K1.p).trans
    (congrArg (fun x:FX=>(![x,x^K1.p]:Fin 2→FX)) e)

theorem evaluates_at_mark (z:K1.K) (S:L[X]) (P:R[X]) :
    algebraMap L[X] FX (atWord (seedPair z) S P)=
    (P.map centerBase).eval₂ (graphEval z) (algebraMap L[X] FX S) := by
  have compare:(algebraMap L[X] FX).comp (atWord (seedPair z) S)=
      (eval₂RingHom (graphEval z) (algebraMap L[X] FX S)).comp (mapRingHom centerBase) := by
    apply Polynomial.ringHom_ext
    · intro c
      simp only [RingHom.comp_apply,atWord,coe_eval₂RingHom,eval₂_C,coe_mapRingHom,Polynomial.map_C]
      have eq:=RingHom.congr_fun (at_fraction (seedPair z)) c
      rwa [pair] at eq
    · simp [atWord]
  exact RingHom.congr_fun compare P

theorem word_law {h} {D:PoleData h} {Crt:CRTLift D} {N:Jet} {M:HelperPhysicalModel.Model Crt N}
    (data:IntegralGraphModels.Model M) (z:K1.K) (S:K1.K[X])
    (law:(N.coeff 1).eval₂ (graphEval z) (atX S)*atX S.derivative=
      (-N.coeff 0).eval₂ (graphEval z) (atX S)) :
    FixedNodeRows.evaluate (seedPair z) (liftPoly S) (integralA data.original)*(liftPoly S).derivative=
      FixedNodeRows.evaluate (seedPair z) (liftPoly S) (integralB data.original) := by
  obtain ⟨c,_,rel⟩:=data.native_scalar
  have coefficients (j:ℕ):(data.original.coeff j).map centerBase=C c*N.coeff j := by
    simpa only [doubleMap,jetConstant,coe_mapRingHom,RingHom.comp_apply,coeff_map,coeff_C_mul]
      using congrArg (fun P:Jet=>P.coeff j) rel
  rw [integral_slope,integral_rhs]
  apply IsFractionRing.injective L[X] FX
  rw [map_mul,map_neg,evaluates_at_mark,evaluates_at_mark,coefficients,coefficients,eval₂_mul,eval₂_C,eval₂_mul,eval₂_C]
  have der:algebraMap L[X] FX (liftPoly S).derivative=atX S.derivative:=by rw [liftPoly,derivative_map];rfl
  rw [der,eval₂_neg] at *
  change (graphEval z c)*(N.coeff 1).eval₂ (graphEval z) (atX S)*atX S.derivative=
    -((graphEval z c)*(N.coeff 0).eval₂ (graphEval z) (atX S))
  linear_combination (graphEval z c)*law

theorem generically_regular {h} {D:PoleData h} {Crt:CRTLift D} {N:Jet} {M:HelperPhysicalModel.Model Crt N}
    (data:IntegralGraphModels.Model M) (z:K1.K) (S:K1.K[X])
    (reg:(N.coeff 1).eval₂ (graphEval z) (atX S)≠0) :
    atWord (seedPair z) (liftPoly S) (data.original.coeff 1)≠0 := by
  obtain ⟨c,unit,id⟩:=data.native_scalar
  have co:(data.original.coeff 1).map centerBase=C c*N.coeff 1 := by
    simpa only [doubleMap,jetConstant,coe_mapRingHom,RingHom.comp_apply,coeff_map,coeff_C_mul]
      using congrArg (fun P:Jet=>P.coeff 1) id
  intro zero
  have eq:=evaluates_at_mark z (liftPoly S) (data.original.coeff 1)
  rw [zero,map_zero,co,eval₂_mul,eval₂_C] at eq
  exact (mul_ne_zero (unit.map (graphEval z)).ne_zero reg) eq.symm

theorem coefficient_height {h} {D:PoleData h} {Crt:CRTLift D} {N:Jet} {M:HelperPhysicalModel.Model Crt N}
    (data:IntegralGraphModels.Model M) (j i:ℕ) :
    (transpose ((data.original.coeff j).coeff i)).totalDegree≤((N.coeff j).coeff i).totalDegree := by
  obtain ⟨c,unit,id⟩:=data.native_scalar
  have co:centerBase ((data.original.coeff j).coeff i)=c*((N.coeff j).coeff i) := by
    simpa only [doubleMap,jetConstant,coe_mapRingHom,RingHom.comp_apply,coeff_map,coeff_C_mul]
      using congrArg (fun P:Jet=>(P.coeff j).coeff i) id
  let T:=transpose ((data.original.coeff j).coeff i)
  have inj:=IsFractionRing.injective L[X] FX
  have deg:(MvPolynomial.map (algebraMap L[X] FX) T).totalDegree=T.totalDegree:=by
    unfold MvPolynomial.totalDegree;rw [MvPolynomial.support_map_of_injective _ inj]
  rw [←PhysicalPrimitiveCoeffs.transpose_agrees] at co
  change T.totalDegree≤_
  rw [←deg,show MvPolynomial.map (algebraMap L[X] FX) T=_ from co]
  exact (MvPolynomial.totalDegree_mul ..).trans (by rw [(MvPolynomial.isUnit_iff_totalDegree_of_isReduced.mp unit).2,zero_add])

end
end Research6966.PhysicalOriginal

end ZMerged_R6966ProofPhysicalOriginal

section ZMerged_R6966ProofPhysicalHelperTariff
set_option Elab.async false

-- merged module R6966ProofPhysicalMonitor
section Merged_R6966ProofPhysicalMonitor

set_option Elab.async false

namespace Research6966.PhysicalMonitor
open Polynomial Finset
open K1_14 (L FX Jet liftPoly graphEval atX)
open K1_14_1 (PoleData CRTLift Source seedPair poleProduct MarkResidues)
open K1_14_1_2 (markedLift markedLift_residue localLift)
open K1_14_1_4 (doubleMap)
open PhysicalChartAtMark (Chart AtSeeds H into atSeeds)
open PhysicalOriginal (atWord evalSeed)
open scoped Polynomial
noncomputable section
set_option maxHeartbeats 900000
set_option maxSynthPendingDepth 24
set_option backward.isDefEq.respectTransparency false

private abbrev inc {h} (D:PoleData h) (t:Fin 2→L):=algebraMap (AtSeeds t) (Chart D t)
private def sample {F:Type*} [Field F] {h} (D:PoleData h) (t:Fin 2→L) (e:L[X]→+*F)
    (nz:e (poleProduct D)≠0) : Chart D t→+*F :=
  IsLocalization.Away.lift (H D t) (g:=e.comp (atSeeds t)) (by
    change IsUnit (e (atSeeds t (H D t)));rw [PhysicalChartAtMark.actual_H];exact nz.isUnit)

private theorem sample_base {F:Type*} [Field F] {h} (D:PoleData h) (t:Fin 2→L) (e:L[X]→+*F)
    (nz:e (poleProduct D)≠0) (x:AtSeeds t) : sample D t e nz (inc D t x)=e (atSeeds t x) :=
  IsLocalization.Away.lift_eq _ _ _

private theorem sample_src {F:Type*} [Field F] {h} (D:PoleData h) (t:Fin 2→L) (e:L[X]→+*F)
    (nz:e (poleProduct D)≠0) : (sample D t e nz).comp (into D t)=e.comp (evalSeed t) := by
  apply RingHom.ext
  intro x
  change sample D t e nz (inc D t (PhysicalChartAtMark.embed t x))=_
  rw [sample_base]
  exact congrArg e (RingHom.congr_fun (PhysicalChartAtMark.actual_comp t) x)

private theorem read_slope {F:Type*} [Field F] {h} (D:PoleData h) (t:Fin 2→L) (e:L[X]→+*F)
    (nz:e (poleProduct D)≠0) (P:Source) (ord:L[X]) :
    ((doubleMap (into D t) P).coeff 1).eval₂ (sample D t e nz) (e ord)=e (atWord t ord (P.coeff 1)) := by
  simp only [doubleMap,coe_mapRingHom,coeff_map,eval₂_map,sample_src]
  exact (Polynomial.hom_eval₂ _ _ _ _).symm

/-- The global raw separant detects the native separant both at the
generic physical coordinate and at each regular code node. -/
theorem detects {F:Type*} [Field F] {h} {D:PoleData h} {Crt:CRTLift D} {N:Jet}
    {M:HelperPhysicalModel.Model Crt N} (data:IntegralGraphModels.Model M) (t:Fin 2→L)
    (ok:∀ i,(Crt.denominator i).eval (t i)≠0) (S T:L[X])
    (word:poleProduct D*T+markedLift Crt t=S) (e:L[X]→+*F) (nz:e (poleProduct D)≠0) :
    e (atWord t T (data.raw.coeff 1))≠0 ↔ e (atWord t S (data.original.coeff 1))≠0 := by
  let read:=sample D t e nz
  let a:=CRTChartSpecialization.diag D t
  let b:=inc D t (localLift Crt t ok)
  let u:=inc D t (H D t).derivative
  let d:=inc D t (localLift Crt t ok).derivative
  obtain ⟨c,unit,eq⟩:=CRTChartSpecialization.chart_unit Crt t ok M data.original_prime data.raw_prime
    (data.original_slope ▸ Nat.zero_lt_one) (data.raw_slope ▸ Nat.zero_lt_one) data.original_eq data.raw_eq
  have pcap:(doubleMap (into D t) data.original).natDegree≤1:=
    natDegree_map_le.trans data.original_slope.le
  have qcap:(doubleMap (into D t) data.raw).natDegree≤1:=natDegree_map_le.trans data.raw_slope.le
  have compare:=PhysicalSeparant.nonzero_iff read (a:Chart D t) b u d c a.isUnit unit
    (doubleMap (into D t) data.original) (doubleMap (into D t) data.raw) pcap qcap eq (e T)
  have diagonal:read (a:Chart D t)=e (poleProduct D):=by
    change sample D t e nz ((CRTChartSpecialization.diag D t):Chart D t)=_
    rw [show (↑(CRTChartSpecialization.diag D t):Chart D t)=inc D t (H D t) from IsUnit.unit_spec _,
      sample_base,PhysicalChartAtMark.actual_H]
  have shift:read b=e (markedLift Crt t):=by
    change sample D t e nz (inc D t (localLift Crt t ok))=_
    rw [sample_base];exact congrArg e (K1_14_1_2.specialize_localLift Crt t ok)
  have value:read (a:Chart D t)*e T+read b=e S:=by rw [diagonal,shift,←map_mul,←map_add,word]
  rw [value] at compare
  exact (read_slope D t e nz data.raw T) ▸ (read_slope D t e nz data.original S) ▸ compare

private theorem lift_degree {h} {D:PoleData h} (Crt:CRTLift D) (t:Fin 2→L) :
    (markedLift Crt t).natDegree≤2*h := by
  apply natDegree_sum_le_of_forall_le
  intro i _
  exact (natDegree_C_mul_le ..).trans (natDegree_map_le.trans
    (natDegree_le_iff_degree_le.mpr (Crt.numerator_degree i).le))

private theorem monitor_degree {h} {D:PoleData h} {Crt:CRTLift D} {N:Jet}
    {M:HelperPhysicalModel.Model Crt N} (data:IntegralGraphModels.Model M)
    (t:Fin 2→L) (w:ℕ) (T:L[X]) (degree:T.natDegree≤w) :
    (atWord t T (data.raw.coeff 1)).natDegree≤RawPhysicalDegree.weight w (w-1) M.raw-(w-1) := by
  change ((data.raw.coeff 1).eval₂ (evalSeed t) T).natDegree≤_
  rw [eval₂_eq_sum,Polynomial.sum_def]
  apply natDegree_sum_le_of_forall_le
  intro i hi
  have nz:((data.raw.coeff 1).coeff i)≠0:=mem_support_iff.mp hi
  have bound:=data.raw_weight w 1 i _ (by rw [coeff_natDegree];exact leadingCoeff_ne_zero.mpr nz)
  have nat:((evalSeed t) ((data.raw.coeff 1).coeff i)).natDegree≤((data.raw.coeff 1).coeff i).natDegree:=natDegree_map_le
  have product:=natDegree_mul_le.trans (Nat.add_le_add nat ((natDegree_pow_le ..).trans (Nat.mul_le_mul_left i degree)))
  apply product.trans
  rw [Nat.mul_comm i w];simp only [mul_one] at bound;omega

/-- A low-weight quadratic on an actual marked word supplies one nonzero
physical polynomial of the priced degree, valid at every code node. -/
theorem witness {h} (hp:0<h) (hl:h≤131070) {D:PoleData h} {Crt:CRTLift D} {N:Jet}
    {M:HelperPhysicalModel.Model Crt N} (data:IntegralGraphModels.Model M)
    (z:K1.K) (S:K1.K[X]) (res:MarkResidues D z S) (degree:(liftPoly S).natDegree≤131071+h)
    (regular:(N.coeff 1).eval₂ (graphEval z) (atX S)≠0) :
    let w:=131071-h
    ∃ P:L[X],P≠0 ∧ P.natDegree≤RawPhysicalDegree.weight w (w-1) M.raw-(w-1) ∧
      ∀ x:L,(poleProduct D).eval x≠0 → P.eval x≠0 →
        (FixedNodeRows.evaluate (seedPair z) (liftPoly S) (PhysicalOriginal.integralA data.original)).eval x≠0 := by
  let t:=seedPair z
  let w:=131071-h
  have ok (i:Fin 2):(Crt.denominator i).eval (t i)≠0:=Crt.regular i _ (res i).1
  obtain ⟨T,divide⟩:=markedLift_residue Crt res
  have word:poleProduct D*T+markedLift Crt t=liftPoly S:=by rw [←divide];abel
  have hn:(poleProduct D)≠0:=((D.monic 0).mul (D.monic 1)).ne_zero
  have height:T.natDegree≤w := by
    by_cases zero:T=0
    · simp [zero]
    have top:=natDegree_sub_le (liftPoly S) (markedLift Crt t)
    rw [divide,natDegree_mul hn zero] at top
    have dh:(poleProduct D).natDegree=2*h:=by
      rw [poleProduct,natDegree_mul (D.monic 0).ne_zero (D.monic 1).ne_zero,D.degree,D.degree,two_mul]
    have fcap:=lift_degree Crt t
    rw [dh] at top;dsimp only [w];omega
  let P:=atWord t T (data.raw.coeff 1)
  have orig:=PhysicalOriginal.generically_regular data z S regular
  have embed:=IsFractionRing.injective L[X] FX
  have survives:=detects data t ok (liftPoly S) T word (algebraMap L[X] FX)
    ((map_ne_zero_iff _ embed).mpr hn)
  have nz:P≠0:=by
    have val:=survives.mpr ((map_ne_zero_iff _ embed).mpr orig)
    change algebraMap L[X] FX P≠0 at val
    exact (map_ne_zero_iff _ embed).mp val
  refine ⟨P,nz,monitor_degree data t w T height,?_⟩
  intro x good seen
  rw [PhysicalOriginal.integral_slope]
  exact (detects data t ok (liftPoly S) T word (evalRingHom x) good).mp seen

end
end Research6966.PhysicalMonitor

end Merged_R6966ProofPhysicalMonitor

-- merged module R6966ProofPhysicalHelperTariff
section Merged_R6966ProofPhysicalHelperTariff

set_option Elab.async false

namespace Research6966.PhysicalHelperTariff
open Polynomial Finset
open K1 (I K p)
open K1_14 (Jet L FX Seeds seedEmbedding atX graphEval liftPoly jetAt)
open K1_14_1 (PoleData CRTLift MarkResidues poleProduct seedPair)
open K1_14_3 (SeedField SeedClosure)
open PadeNativeQuotient (Native)
open scoped Polynomial Classical
noncomputable section
set_option maxHeartbeats 950000
set_option maxSynthPendingDepth 20
set_option backward.isDefEq.respectTransparency false

private abbrev f:=algebraMap Seeds SeedField

def graphOf (N:Jet) : Pade.Row SeedField:=⟨(N.coeff 1).map f,-(N.coeff 0).map f⟩

private theorem equation {N:Jet} (deg:N.natDegree=1) :
    (graphOf N).polynomial=K1_14_1_4.doubleMap f N := by
  have eq:=congrArg (K1_14_1_4.doubleMap f) (eq_X_add_C_of_natDegree_le_one deg.le)
  simpa only [graphOf,Pade.Row.polynomial,map_neg,sub_neg_eq_add,K1_14_1_4.doubleMap,coe_mapRingHom,
    Polynomial.map_C,Polynomial.map_X,Polynomial.map_mul,Polynomial.map_add] using eq.symm

theorem primitive {N:Jet} (prime:Prime N) (deg:N.natDegree=1) : (graphOf N).primitive := by
  have fi:=IsFractionRing.injective Seeds SeedField
  have ir:=HelperPhysicalModel.generic_prime prime (show 0<N.natDegree from deg ▸ Nat.zero_lt_one)
  have nde:(K1_14_1_4.doubleMap f N).natDegree=1:=(natDegree_map_eq_of_injective (map_injective f fi) N).trans deg
  have prim:(graphOf N).polynomial.IsPrimitive := (equation deg) ▸ ir.isPrimitive (nde.trans_ne one_ne_zero)
  constructor
  · change (N.coeff 1).map f≠0
    apply (map_ne_zero_iff (mapRingHom f) (map_injective f fi)).mpr
    rw [←deg,coeff_natDegree];exact leadingCoeff_ne_zero.mpr prime.ne_zero
  · apply isRelPrime_iff_isCoprime.mp
    intro d da db
    apply prim d
    exact dvd_sub ((_root_.map_dvd C da).mul_right _) (_root_.map_dvd C db)

def realization {N:Jet} (prime:Prime N) (deg:N.natDegree=1) : Native (graphOf N) where
  poly:=N
  primitive:=prime.irreducible.isPrimitive (deg.trans_ne one_ne_zero)
  scalar:=1
  nonzero:=one_ne_zero
  eq:=by
    have eq:=congrArg (K1_14_1_4.doubleMap K1_14_3.seedGeneric) (eq_X_add_C_of_natDegree_le_one deg.le)
    simp only [graphOf,Pade.Row.map,Pade.Row.polynomial,K1_14_1.jetConstant,RingHom.comp_apply,map_one,one_mul,
      Polynomial.map_neg,map_neg,sub_neg_eq_add,Polynomial.map_map,K1_14_1_4.doubleMap,K1_14_3.fibreRow,coe_mapRingHom,
      Polynomial.map_add,Polynomial.map_mul,Polynomial.map_C,Polynomial.map_X,K1_14_3.seedGeneric] at eq ⊢
    exact eq

private theorem root_law {N:Jet} (nd:N.natDegree=1) {S:K[X]} {z:K} (root:jetAt N z S=0) :
    (N.coeff 1).eval₂ (graphEval z) (atX S)*atX S.derivative=(-N.coeff 0).eval₂ (graphEval z) (atX S) := by
  let ev:=eval₂RingHom (eval₂RingHom (graphEval z) (atX S)) (atX S.derivative)
  change ev N=0 at root
  have id:=congrArg ev (eq_X_add_C_of_natDegree_le_one nd.le)
  simp only [ev,map_add,map_mul,coe_eval₂RingHom,eval₂_C,eval₂_X] at id
  rw [eval₂_neg];apply eq_neg_of_add_eq_zero_left
  exact id.symm.trans root

/-- Word-level price on the quadratic helper before terminal selection.
The CRT residues, physical graph weight, node count and seed degree all
refer to the same original helper and the same marked P1 words. -/
theorem price {u deleted maxHeight a} {anchor:P1.ModelAt maxHeight u deleted} {Γ T:Finset K}
    (fam:P1.FamilyAt a anchor Γ) (sub:T⊆Γ) {h:ℕ} (hp:0<h) (hl:h≤131070) {D:PoleData h}
    {Crt:CRTLift D} {N:Jet} (M:HelperPhysicalModel.Model Crt N) (prime:Prime N) (ns:N.natDegree=1)
    (quad:K1_14_2_2_2_1.jetDegree N=2) (width d:ℕ)
    (cap:∀ j i,((N.coeff j).coeff i).totalDegree≤width) (small:3*width<p)
    (physical:(131071:ℤ)+anchor.overhead≤d) (dCap:d≤131071+h) (dp:d<p) (gap:d<a)
    (nodes:∀i:I,(poleProduct D).eval (algebraMap K L (K1.node i))≠0)
    (res:∀ γ∈T,MarkResidues D (anchor.label γ) (fam.scalar γ))
    (belongs:∀ γ∈T,jetAt N (anchor.label γ) (fam.scalar γ)=0) :
    let w:=131071-h
    let Lw:=RawPhysicalDegree.weight w (w-1) M.raw
    let votes:=a-(Lw-(w-1))
    let target:=((Fintype.card I-a)*((2*d-1)*width)+(a-d))^2/(a-d)^2
    T.card*votes ≤ (3*(width+p*width))*votes+Fintype.card I*target := by
  classical
  let G:=graphOf N
  let N₀:=realization prime ns
  have gp:=primitive prime ns
  obtain ⟨data⟩:=IntegralGraphModels.exists_model M prime ns
  have graph:G.graphDegree=2 := (HelperWeightCap.native_degree N₀ gp).symm.trans quad
  let y (z:K):=atX (fam.scalar z)
  let evalAt (z:K) (P:K1_14.Equation):=P.eval₂ (graphEval (anchor.label z)) (y z)
  let bad:=T.filter (fun z=>evalAt z (N.coeff 1)=0)
  let good:=T\bad
  have good_sub:good⊆T:=sdiff_subset
  have nz (z:↥good):evalAt z.val (N.coeff 1)≠0 :=
    fun eq=>(mem_sdiff.mp z.property).2 (mem_filter.mpr ⟨good_sub z.property,eq⟩)
  have law (z:K) (mem:z∈T):evalAt z (N.coeff 1)*atX (fam.scalar z).derivative=evalAt z (-N.coeff 0) :=
    root_law ns (belongs z mem)
  have inj:Function.Injective anchor.label:=fun _ _ eq=>sub_left_injective (b:=anchor.shift) eq
  have badBudget:bad.card≤3*(width+p*width) := by
    have bound:=NativeGraphExceptional.singular_count N₀ gp (fun _=>width)
      (fun j i z=>(((N.coeff j).coeff i).degreeOf_le_totalDegree z).trans (cap j i))
      (by change (2*G.graphDegree-1)*width<p;rw [graph];exact small)
      bad anchor.label inj.injOn y (fun z mem=>(mem_filter.mp mem).2) (by
        intro z mem
        obtain ⟨orig,den⟩:=mem_filter.mp mem
        have step:=law z orig;rw [den,zero_mul] at step;exact step.symm)
    change bad.card≤(2*G.graphDegree-1)*(width+p*width) at bound
    rwa [graph] at bound
  let words (z:↥good):=liftPoly (fam.scalar z.val)
  have mark (z:↥good):=fam.mark z.val (sub (good_sub z.property))
  have deg (z:↥good):(words z).natDegree≤d := by
    change ((fam.scalar z.val).map (algebraMap K L)).natDegree≤d
    rw [natDegree_map_eq_of_injective (algebraMap K L).injective]
    rcases (mark z).scalar_degree with zero|limit
    · simp [zero]
    · change ((fam.scalar z.val).natDegree:ℤ)≤131071+anchor.overhead at limit;omega
  let n (i:I):L:=algebraMap K L (K1.node i)
  let ans (i:I):L:=algebraMap K L (anchor.word i)
  have unique:Function.Injective words:=fun x z eq=>Subtype.ext (fam.distinct (sub (good_sub x.property))
    (sub (good_sub z.property)) ((map_injective _ (algebraMap K L).injective) eq))
  have weights:=FixedNodeTariff.count (fun z:↥good=>seedPair (anchor.label z.val)) words unique n
    ((algebraMap K L).injective.comp ProximityPrize.Benchmark.IRSProfile.domain.injective) ans
    (PhysicalOriginal.integralA data.original) (PhysicalOriginal.integralB data.original)
    d width a (RawPhysicalDegree.weight (131071-h) (131071-h-1) M.raw-(131071-h-1))
    (fun i=>by rw [PhysicalOriginal.integralA,coeff_map];exact (PhysicalOriginal.coefficient_height data 1 i).trans (cap 1 i))
    (fun i=>by rw [PhysicalOriginal.integralB,coeff_neg,MvPolynomial.totalDegree_neg,coeff_map];exact (PhysicalOriginal.coefficient_height data 0 i).trans (cap 0 i))
    (fun i hi=>by
      intro zero
      have badInt:=congrArg (algebraMap L FX) zero
      simp only [map_natCast,map_zero] at badInt
      exact K1_14_2_4_2.factorial_ne_zero (hi.trans_lt dp) badInt)
    gap deg (fun z=>PhysicalOriginal.word_law data _ _ (law z (good_sub z.property))) (by
      intro z;let b:=mark z
      exact ⟨b.bad.support,b.bad.agreement,fun i mem=>(Polynomial.eval_map_apply (algebraMap K L) _).trans (congrArg _ (b.scalar_hits i mem))⟩)
    (by
      intro z
      obtain ⟨P,pn,pd,whenGood⟩:=PhysicalMonitor.witness hp hl data (anchor.label z.val) (fam.scalar z.val)
        (res z (good_sub z.property)) ((deg z).trans dCap) (nz z)
      exact ⟨P,pn,pd,fun i=>whenGood _ (nodes i)⟩)
  rw [Fintype.card_coe] at weights
  have size:good.card+bad.card=T.card:=card_sdiff_add_card_eq_card (filter_subset _ _)
  dsimp only
  rw [←size,Nat.add_mul]
  exact (Nat.add_le_add weights (Nat.mul_le_mul_right _ badBudget)).trans_eq (Nat.add_comm _ _)

end
end Research6966.PhysicalHelperTariff

end Merged_R6966ProofPhysicalHelperTariff

end ZMerged_R6966ProofPhysicalHelperTariff

end Merged_R6966ProofPhysicalHelperTariff

-- merge9 module Z6969Pack0526
section Merged_Z6969Pack0526

set_option Elab.async false

-- Source: Research6969.ShortenedOdeRows
set_option autoImplicit true
namespace Research6969.ShortenedOdeRows
noncomputable section
open K1 (K I p node)
open K1_14 (L FX atX liftPoly seedEmbedding)
open K1_14_2_4_2 (center eval_center factorial_ne_zero)
open Research6966 Research6966.NonlinearMarkRows Research6966.NonlinearMarkDegrees
open Polynomial Finset
open scoped Polynomial Differential BigOperators
attribute [local instance] GenericPhysicalCentre.physical GenericPhysicalCentre.seeds

private theorem jet_factor (S:K[X]) (j:ℕ) :
    Differential.deriv^[j] (atX S) =
        (j.factorial:FX)*(Polynomial.taylor center (S.map seedEmbedding)).coeff j := by
  rw [show Differential.deriv^[j] (atX S) = atX (Polynomial.derivative^[j] S) from by
    rw [atX,GenericPhysicalCentre.physical_iterate]
    simp [atX,liftPoly]]
  rw [Polynomial.taylor_coeff, Polynomial.hasseDeriv_map, eval_center]
  have h:=congrFun (Polynomial.factorial_smul_hasseDeriv (R:=K) j) S
  rw [← h, LinearMap.smul_apply]
  simp only [nsmul_eq_mul, atX, liftPoly, Polynomial.map_mul, Polynomial.map_natCast,
    map_mul, map_natCast]

/-- Concrete tests on regular solutions of the original ODE. The number of
Taylor orders used is the degree left after the common agreement nodes. -/
theorem exists_test {σ:Type*} (sites:Finset I) (recv:I→K) (d t:ℕ) (short:d≤sites.card+t)
    (tame:t<p) {r:ℕ} (rp:1≤r) (A B:Eqn σ FX)
    (ay:A.natDegree≤r) (byDeg:B.natDegree≤r+1) (i:I) :
    ∃ Q:Eqn σ FX, Q.natDegree≤(2*t-1)*r+1 ∧
      (∀ (axis:σ→ℕ) (u:ℕ), cap axis u A → cap axis u B → cap axis ((2*t-1)*u) Q) ∧
      ∀ (z:σ→FX) (S:K[X]), (∀ j,Differential.deriv (z j)=0) → S.natDegree≤d →
        (∀ k∈sites,S.eval (node k)=recv k) →
        evaluate z (atX S) A * atX S.derivative = evaluate z (atX S) B →
        evaluate z (atX S) A ≠ 0 →
        (evaluate z (atX S) Q=0 ↔ S.eval (node i)=recv i) := by
  obtain ⟨c,v,interpolate⟩:=P1_7_3.interpolation_weights sites d t short recv (node i)
  let weights (j:Fin (t+1)):=v j/(j.val.factorial:FX)
  refine ⟨weightedRow A B t (c-seedEmbedding (recv i)) weights,
    weightedRow_ordinate rp ay byDeg t _ weights,
    fun _ _ az bz=>weightedRow_seeds az bz t _ weights,?_⟩
  intro z S fixed deg common law regular
  have dx:Differential.deriv (atX S)=atX S.derivative := by
    rw [atX,GenericPhysicalCentre.physical_poly]
    simp [atX,liftPoly]
  have identity:=interpolate (S.map seedEmbedding) (natDegree_map_le.trans deg)
    (fun k hk=>by rw [Polynomial.eval_map_apply,common k hk])
  rw [Polynomial.eval_map_apply] at identity
  have jets (j:Fin (t+1)) : weights j*Differential.deriv^[j.val] (atX S) =
      v j*(Polynomial.taylor center (S.map seedEmbedding)).coeff j.val := by
    rw [jet_factor,show weights j=v j/(j.val.factorial:FX) from rfl,←mul_assoc]
    rw [div_mul_cancel₀ _ (factorial_ne_zero ((Nat.le_of_lt_succ j.isLt).trans_lt tame))]
  have ode : evaluate z (atX S) A * Differential.deriv (atX S) = evaluate z (atX S) B := by
    rwa [dx]
  rw [weightedRow_at z fixed (atX S) A B ode]
  simp_rw [jets]
  rw [mul_eq_zero,or_iff_right (pow_ne_zero _ regular)]
  rw [← seedEmbedding.injective.eq_iff (a:=S.eval (node i)) (b:=recv i), identity]
  constructor <;> intro h <;> linear_combination h

end
end Research6969.ShortenedOdeRows

end Merged_Z6969Pack0526
