import ProximityPrize.SubmissionLower.R6966ProofPhysicalSeparant
import ProximityPrize.SubmissionLower.R6966ProofPhysicalOriginal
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
