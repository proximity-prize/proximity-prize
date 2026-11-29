import ProximityPrize.SubmissionBinaryLower.BetaKernelExteriorRoots
import ProximityPrize.SubmissionBinaryLower.BetaKernelJ0NodeTotals
import ProximityPrize.SubmissionBinaryLower.NativePlaceBetaNativeBudgets6407
import ProximityPrize.SubmissionBinaryLower.NativePlaceBetaLevelZeroBudget6407
set_option Elab.async false

-- merged module BetaKernelJ0PlaceSets
section Merged_BetaKernelJ0PlaceSets
set_option Elab.async false

namespace ProximityPrize.SubmissionBinaryLower.BetaKernel.NativeTypes

open Polynomial B6401Params B6407Table4Common B6407NativePlace
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open scoped Classical BigOperators

set_option maxRecDepth 6200
set_option maxHeartbeats 3200000

local notation "Fld" => BinaryIRSProfile.Field
local notation "L" => AlgebraicClosure Fld
local notation "I" => BinaryIRSProfile.Index
local notation "j" => algebraMap Fld L

variable {D : KerD45Data} {S : KerD45Syzygy D} {p q r : Fld[X]}

noncomputable def nodeRoots (data : NativeFlatBetaData S p q r) : Finset I :=
  Finset.univ.filter fun i => 0<nodeTau data i

noncomputable def betaRoots (data : NativeFlatBetaData S p q r) : Finset L :=
  (data.d.map j).roots.toFinset

noncomputable def exteriorRoots (data : NativeFlatBetaData S p q r) : Finset L :=
  betaRoots data \ Finset.univ.map nativeDomainEmbedding

noncomputable def nodePoles (data : NativeFlatBetaData S p q r) (small : Bool) : Finset I :=
  Finset.univ.filter fun i =>
    nodeTau data i=0 ∧ nodeROrder data i<0 ∧ decide (-12≤nodeROrder data i)=small

noncomputable def exteriorPoles (data : NativeFlatBetaData S p q r) (small : Bool) : Finset L :=
  ((ratModel (extend j data.R)).denom.roots.toFinset).filter fun x =>
    Outside x ∧ tauOrder data x=0 ∧ decide (-12≤ROrder data x)=small

noncomputable def offRootZeros (data : NativeFlatBetaData S p q r) : Finset L :=
  (ratModel (extend j data.R)).num.roots.toFinset \ betaRoots data

theorem mem_betaRoots (data : NativeFlatBetaData S p q r) (x : L) :
    x∈betaRoots data ↔ 0<tauOrder data x := by
  have ne := (Polynomial.map_ne_zero_iff (j).injective).mpr data.d_ne
  unfold betaRoots tauOrder
  rw [Multiset.mem_toFinset,mem_roots ne,←rootMultiplicity_pos ne]
  exact_mod_cast (Iff.rfl : (0 < (data.d.map j).rootMultiplicity x) ↔ _)

theorem node_tau_mapped (data : NativeFlatBetaData S p q r) (i : I) :
    tauOrder data (nativeDomainEmbedding i)=nodeTau data i := by
  unfold tauOrder nodeTau
  rw [show nativeDomainEmbedding i=j (BinaryIRSProfile.domain i) from rfl]
  rw [←eq_rootMultiplicity_map (j).injective]

theorem node_rOrder_mapped (data : NativeFlatBetaData S p q r) (i : I) :
    ROrder data (nativeDomainEmbedding i)=nodeROrder data i := by
  exact ord_extend j _ _ data.R_ne

theorem betaRoots_partition (data : NativeFlatBetaData S p q r) :
    betaRoots data=exteriorRoots data ∪ (nodeRoots data).map nativeDomainEmbedding := by
  ext x
  simp only [exteriorRoots,Finset.mem_union,Finset.mem_sdiff,Finset.mem_map]
  constructor
  · intro root
    by_cases orig : ∃ i : I, i∈Finset.univ ∧ nativeDomainEmbedding i=x
    · obtain ⟨i,_,rfl⟩ := orig
      refine Or.inr ⟨i,?_,rfl⟩
      have ht := (mem_betaRoots data _).mp root
      rw [node_tau_mapped] at ht
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,ht⟩
    · exact Or.inl ⟨root,orig⟩
  · rintro (h | ⟨i,hi,rfl⟩)
    · exact h.1
    · apply (mem_betaRoots data _).mpr
      rw [node_tau_mapped]
      exact (Finset.mem_filter.mp hi).2

theorem exteriorRoots_outside (data : NativeFlatBetaData S p q r) (x : L)
    (hx : x∈exteriorRoots data) : Outside x := by
  intro i eq
  exact (Finset.mem_sdiff.mp hx).2 (Finset.mem_map.mpr ⟨i,Finset.mem_univ _,eq⟩)

theorem exterior_pole_negative (data : NativeFlatBetaData S p q r) (small : Bool) (x : L)
    (hx : x∈exteriorPoles data small) : ROrder data x<0 := by
  let R := extend j data.R
  have hroot := (mem_roots (ratModel R).denom_ne_zero).mp
    (Multiset.mem_toFinset.mp (Finset.mem_filter.mp hx).1)
  have hm := (rootMultiplicity_pos (ratModel R).denom_ne_zero).mpr hroot
  rw [←neg_ord_eq_denom_mult] at hm
  change ROrder data x<0
  change 0<(-ROrder data x).toNat at hm
  omega

noncomputable def nativeNodeRoots (data : NativeFlatBetaData S p q r)
    (G : PlaceInputs D p q r) (cap : ∀ i,D.k i≤4) : NodeRootAssignment data (nodeRoots data) :=
  nodeRootAssignment data G (nodeRoots data) cap fun _ h => (Finset.mem_filter.mp h).2

noncomputable def nativeExteriorRoots (data : NativeFlatBetaData S p q r)
    (G : PlaceInputs D p q r) : ExteriorRootAssignment data (exteriorRoots data) :=
  exteriorRootAssignment data G _ (exteriorRoots_outside data)
    fun x hx => (mem_betaRoots data x).mp (Finset.mem_sdiff.mp hx).1

noncomputable def nativeNodeSmall (data : NativeFlatBetaData S p q r)
    (G : PlaceInputs D p q r) (cap : ∀ i,D.k i≤4) : NodeAssignment data (nodePoles data true) :=
  nodeAssignment data G _ (fun i _ => cap i)
    (fun i hi => by
      have e := (Finset.mem_filter.mp hi).2.1
      change (data.d.rootMultiplicity (BinaryIRSProfile.domain i):ℤ)=0 at e
      exact_mod_cast e)
    (fun i hi => by
      obtain ⟨_,hn,hs⟩ := (Finset.mem_filter.mp hi).2
      exact ⟨of_decide_eq_true hs,hn⟩)

noncomputable def nativeExteriorSmall (data : NativeFlatBetaData S p q r)
    (G : PlaceInputs D p q r) : ExteriorAssignment data (exteriorPoles data true) :=
  exteriorAssignment data G _ (fun _ hi => (Finset.mem_filter.mp hi).2.1)
    (fun x hi => by
      have e := (Finset.mem_filter.mp hi).2.2.1
      change (((data.d.map j).rootMultiplicity x):ℤ)=0 at e
      exact_mod_cast e)
    (fun x hi => ⟨of_decide_eq_true (Finset.mem_filter.mp hi).2.2.2,exterior_pole_negative data true x hi⟩)


end ProximityPrize.SubmissionBinaryLower.BetaKernel.NativeTypes

end Merged_BetaKernelJ0PlaceSets

-- merged module BetaKernelJ0BigPoles
section Merged_BetaKernelJ0BigPoles
set_option Elab.async false

namespace ProximityPrize.SubmissionBinaryLower.BetaKernel.NativeTypes

open Polynomial B6407NativePlace B6407Table4Common
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open scoped Classical BigOperators

set_option maxRecDepth 6200
set_option maxHeartbeats 2600000

local notation "Fld" => BinaryIRSProfile.Field
local notation "L" => AlgebraicClosure Fld
local notation "I" => BinaryIRSProfile.Index
local notation "j" => algebraMap Fld L

variable {D : KerD45Data} {S : KerD45Syzygy D} {p q r : Fld[X]}

structure BigPoleTotals where
  count : ℤ
  leading : ℤ
  middle : ℤ
  pole : ℤ

noncomputable def exteriorBigTotals (data : NativeFlatBetaData S p q r) : BigPoleTotals :=
  let sites := exteriorPoles data false
  ⟨sites.card,∑ x∈sites,leadingOrder D x,∑ x∈sites,middleExteriorOrder D x,∑ x∈sites,-ROrder data x⟩

noncomputable def nodeBigGroup (data : NativeFlatBetaData S p q r) (k : Fin 3) : Finset I :=
  (nodePoles data false).filter fun i => nodeKindIndex (D.k i)=k

noncomputable def nodeBigTotals (data : NativeFlatBetaData S p q r) (k : Fin 3) : BigPoleTotals :=
  let sites := nodeBigGroup data k
  ⟨sites.card,∑ i∈sites,nodeLeading D i,∑ i∈sites,(nodeMiddle D i+nodeShift k),∑ i∈sites,-nodeROrder data i⟩

def nodeBigAllowance (k : Fin 3) : ℤ := ![0,11,13] k

theorem exterior_big_budgets (data : NativeFlatBetaData S p q r) (G : PlaceInputs D p q r) :
    let t := exteriorBigTotals data
    0≤t.count ∧ 0≤t.leading ∧ 0≤t.middle ∧ 0≤t.pole ∧
      13*t.count≤t.pole ∧ 20*t.pole≤7*t.leading+3*t.count := by
  dsimp only [exteriorBigTotals]
  let sites := exteriorPoles data false
  have factAt (x : L) (hx : x∈sites) :
      0≤leadingOrder D x ∧ 0≤middleExteriorOrder D x ∧
      13≤-ROrder data x ∧ 20*(-ROrder data x)≤7*leadingOrder D x+3 := by
    obtain ⟨outside,off,big⟩ := (Finset.mem_filter.mp hx).2
    have offN : (data.d.map j).rootMultiplicity x=0 := by
      change ((data.d.map j).rootMultiplicity x:ℤ)=0 at off
      exact_mod_cast off
    have neg := exterior_pole_negative data false x hx
    have big' := of_decide_eq_false big
    obtain ⟨_,_,rows⟩ := native_beta_exterior_orders data G.middle G.qNonzero G.pSquare
      G.qSquare G.rSquare x outside
    have a : 0≤leadingOrder D x := rows.leading_nonnegative
    have H : 0≤middleExteriorOrder D x := rows.middle_nonnegative
    have y := rows.source_order
    have bp := native_beta_exterior_off_numerator_pole_bound data G.middle G.qNonzero
      G.pSquare G.qSquare G.rSquare x outside offN neg
    change 3*(-ROrder data x)≤leadingOrder D x ∨
      20*(-ROrder data x)+3*middleExteriorOrder D x-3*((data.source.map j).rootMultiplicity x:ℤ)
        ≤7*leadingOrder D x at bp
    refine ⟨a,H,by omega,?_⟩
    rcases bp with h | h <;> omega
  have hs := Finset.sum_le_sum fun x hx => (factAt x hx).2.2.1
  have ho := Finset.sum_le_sum fun x hx => (factAt x hx).2.2.2
  refine ⟨Int.natCast_nonneg _,Finset.sum_nonneg (fun x hx => (factAt x hx).1),
    Finset.sum_nonneg (fun x hx => (factAt x hx).2.1),
    Finset.sum_nonneg (fun x hx => by have e := (factAt x hx).2.2.1; omega),?_,?_⟩
  · simpa [mul_comm] using hs
  · simpa [Finset.sum_add_distrib,Finset.mul_sum,Finset.sum_mul,mul_comm] using ho

private theorem bigKind (n : ℕ) (H : ℤ)
    (low : -1≤H) (high : 2≤n → 0≤H) :
    0≤H+nodeShift (nodeKindIndex n) ∧
    betaNodePoleAllowance n=nodeBigAllowance (nodeKindIndex n) ∧
    (1≤n → nodeDetAllowance (nodeKindIndex n)=0) ∧
    (n=0 → nodeDetAllowance (nodeKindIndex n)=1) := by
  unfold nodeKindIndex betaNodePoleAllowance
  split_ifs <;> norm_num [nodeShift,nodeBigAllowance,nodeDetAllowance] <;> omega

theorem node_big_budgets (data : NativeFlatBetaData S p q r) (G : PlaceInputs D p q r)
    (cap : ∀ i,D.k i≤4) (k : Fin 3) :
    let t := nodeBigTotals data k
    0≤t.count ∧ 0≤t.leading ∧ 0≤t.middle ∧ 0≤t.pole ∧ 13*t.count≤t.pole ∧
      20*t.pole≤7*t.leading+nodeBigAllowance k*t.count ∧
      2*t.pole≤t.leading+nodeDetAllowance k*t.count := by
  dsimp only [nodeBigTotals]
  let sites := nodeBigGroup data k
  have factAt (i : I) (hi : i∈sites) :
      0≤nodeLeading D i ∧ 0≤nodeMiddle D i+nodeShift k ∧
      13≤-nodeROrder data i ∧ 20*(-nodeROrder data i)≤7*nodeLeading D i+nodeBigAllowance k ∧
      2*(-nodeROrder data i)≤nodeLeading D i+nodeDetAllowance k := by
    obtain ⟨hp,kind⟩ := Finset.mem_filter.mp hi
    obtain ⟨off,neg,big⟩ := (Finset.mem_filter.mp hp).2
    obtain ⟨_,_,_,_,row⟩ := native_beta_node_orders data i (cap i) G.middle G.qNonzero
      G.pSquare G.qSquare G.rSquare
    have lo : -1≤nodeMiddle D i := row.middle_lower
    have h : 2≤D.k i → 0≤nodeMiddle D i := row.middle_high
    have pars := bigKind (D.k i) (nodeMiddle D i) lo h
    rw [kind] at pars
    have big' := of_decide_eq_false big
    have pole : 20*(-nodeROrder data i)≤7*nodeLeading D i+betaNodePoleAllowance (D.k i) :=
      row.off_numerator_pole off neg
    rw [pars.2.1] at pole
    refine ⟨row.leading_nonnegative,pars.1,by omega,pole,?_⟩
    have geo : ord (BinaryIRSProfile.domain i) data.rootK=nodeLeading D i+2*nodeROrder data i :=
      row.determinant_order
    by_cases high : 1≤D.k i
    · have hh := row.determinant_regular_high high
      rw [pars.2.2.1 high]
      omega
    · have hh := row.determinant_low
      rw [pars.2.2.2 (by omega)]
      omega
  have hp := Finset.sum_le_sum fun i hi => (factAt i hi).2.2.1
  have p20 := Finset.sum_le_sum fun i hi => (factAt i hi).2.2.2.1
  have p2 := Finset.sum_le_sum fun i hi => (factAt i hi).2.2.2.2
  refine ⟨Int.natCast_nonneg _,Finset.sum_nonneg (fun i hi => (factAt i hi).1),
    Finset.sum_nonneg (fun i hi => (factAt i hi).2.1),
    Finset.sum_nonneg (fun i hi => by have e := (factAt i hi).2.2.1; omega),?_,?_,?_⟩
  · change 13*(sites.card:ℤ)≤∑ i∈sites,-nodeROrder data i
    simp only [Finset.sum_const,nsmul_eq_mul] at hp
    linarith only [hp]
  · change 20*(∑ i∈sites,-nodeROrder data i)≤7*(∑ i∈sites,nodeLeading D i)+nodeBigAllowance k*sites.card
    simp only [Finset.sum_add_distrib,←Finset.mul_sum,Finset.sum_const,nsmul_eq_mul] at p20
    linarith only [p20,mul_comm (sites.card:ℤ) (nodeBigAllowance k)]
  · change 2*(∑ i∈sites,-nodeROrder data i)≤(∑ i∈sites,nodeLeading D i)+nodeDetAllowance k*sites.card
    simp only [Finset.sum_add_distrib,←Finset.mul_sum,Finset.sum_const,nsmul_eq_mul] at p2
    linarith only [p2,mul_comm (sites.card:ℤ) (nodeDetAllowance k)]


end ProximityPrize.SubmissionBinaryLower.BetaKernel.NativeTypes

end Merged_BetaKernelJ0BigPoles
