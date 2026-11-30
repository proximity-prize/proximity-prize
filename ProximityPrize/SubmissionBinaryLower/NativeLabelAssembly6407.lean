import ProximityPrize.SubmissionBinaryLower.ZeroP0Protocol6407
import ProximityPrize.SubmissionBinaryLower.GateOrdinarySmallBudget6407
import ProximityPrize.SubmissionBinaryLower.AffineFamily6407
import ProximityPrize.SubmissionBinaryLower.TangentGenericSupply6407
set_option Elab.async false

namespace ProximityPrize.SubmissionBinaryLower.B6407NativeLabelAssembly

open Polynomial ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open B6401Params (wY N)
open B6401ContactKerD B6401QuotInterp B6401ResLineOrd B6407Table4Common
open B6402HardFactor B6402MixedDegree B6402PrimarySystem B6402LocalInput P64LineOrder
open B6407HybridP64 (A linePow BadOn6407)
open B6401ListAndMCA (evalZBiPoly)
open B6401PointSurplus (evalZContact_sum_kerD resY_f0_f1_ne_zero_of_irred_deg1)
open B6401FactorBound (G_val resultant_54_ne_zero card_evalZBiPoly_natDegree_lt_le
  card_evalZ_poly_eq_zero_le degZ_resultant_biPoly_le)
open B6407LabelFibre (exceptional leading leading_ne leading_seed_cap order_three_fits order_three_exceptional)
open B6407TangentInterpolation (pivot pivot_exists pivot_degree)
open scoped Classical BigOperators

set_option autoImplicit false
set_option maxHeartbeats 2600000
set_option maxRecDepth 5600
set_option Elab.async false
local notation "K" => BinaryIRSProfile.Field
local notation "I" => BinaryIRSProfile.Index
local notation (priority := high) "X" => Polynomial.X

/-- Native inputs for one actual retained witness. The profile, fit set, and
specialization are fixed by the generic factor and the chosen label. -/
structure NativeAt {u₀ u₁ : I→K} {q : ℕ} (f : Model u₀ u₁ q)
    (z : K) (P : K[X]) (Az : Finset I) where
  D : KerD45Data
  weight : D.W_F=f.WF
  orders : D.k=f.k
  received : ∀ i,D.y i=u₀ i+z^q*u₁ i
  contact : D.F=evalZContact f.F z
  coord : ∀ e : KerDIdx wY f.WF 1,
    (f.fc e).eval z=D.f_coord ⟨e.val,by rw [weight]; exact e.property⟩
  message : D.P=P
  fitSet : D.Az=Az
  exactOrder : ∀ i,¬twOrdGE
    (∑ e,locC (D.f_coord e)*kerDLocalPoly (BinaryIRSProfile.domain i) (D.y i) e.val) (D.k i+1)
  slopeFibre : ∀ i,D.f1.map (evalRingHom (BinaryIRSProfile.domain i))=0 ↔ exceptional f i
  primitiveFibre : ∀ i,D.f0.map (evalRingHom (BinaryIRSProfile.domain i))≠0 ∨
    D.f1.map (evalRingHom (BinaryIRSProfile.domain i))≠0
  forcedFits : ∀ i,D.k i=3 → i∈D.Az
  fullFits : ∀ i,i∈D.Az ↔ D.P.eval (BinaryIRSProfile.domain i)=D.y i

private theorem fibre_swap {F : Type*} [Field F] (g : BiPoly (Polynomial F)) (x z : F) :
    (evalXAt g x).map (evalRingHom z)=(evalZBiPoly g z).map (evalRingHom x) := by
  apply Polynomial.ext_iff.mpr
  intro j
  simpa only [evalXAt,evalZBiPoly,Polynomial.coeff_map,Polynomial.coe_mapRingHom,
    Polynomial.coe_evalRingHom,eval_C] using
    (Polynomial.eval_map_apply (p:=g.coeff j) (evalRingHom z) (C x)).symm

private theorem slope_seed_cap {u₀ u₁ : I→K} {q H : ℕ} (f : Model u₀ u₁ q)
    (height : mixed q f.F≤H) (x : K) :
    (evalXAt (f.F.coeff 1) x).leadingCoeff.natDegree≤H := by
  let g := evalXAt (f.F.coeff 1) x
  let b := (f.F.coeff 1).coeff g.natDegree
  change g.leadingCoeff.natDegree≤H
  rw [←coeff_natDegree,show g.coeff g.natDegree=Polynomial.eval (C x) b by
    unfold g at ⊢
    simp only [evalXAt,coeff_map,Polynomial.coe_evalRingHom]
    rfl]
  rw [b.eval_eq_sum_range' (Nat.lt_succ_self b.natDegree)]
  apply natDegree_sum_le_of_forall_le
  intro j _
  apply natDegree_mul_le.trans
  have hp : ((C x : K[X])^j).natDegree=0 := by rw [←map_pow,natDegree_C]
  rw [hp,add_zero]
  by_cases n : b.coeff j=0
  · simp [n]
  exact ((mixed_le_iff q H f.F).mp height 1 g.natDegree j n).trans' (Nat.le_add_right _ _)

private theorem nonzero_mapped_of_coeff {p : K[X][X]} {z : K}
    (live : p.leadingCoeff.eval z≠0) : p.map (evalRingHom z)≠0 := by
  intro hz
  have h := congrArg (fun a : K[X] => a.coeff p.natDegree) hz
  rw [coeff_map,coeff_zero,Polynomial.coe_evalRingHom,coeff_natDegree] at h
  exact live h

private theorem roots_union_count (p : I→K[X]) (q : ℕ)
    (h : ∀ i,(p i).natDegree≤106*q) :
    (Finset.univ.biUnion fun i => (p i).roots.toFinset).card≤2097152*(106*q) := by
  classical
  calc
    _ ≤ ∑ i : I,(p i).roots.toFinset.card := Finset.card_biUnion_le
    _ ≤ ∑ _i : I,106*q := by
      apply Finset.sum_le_sum
      intro i _
      exact (Multiset.toFinset_card_le _).trans ((card_roots' _).trans (h i))
    _ = _ := by simp [BinaryIRSProfile.card_index,nsmul_eq_mul]

private theorem exact_local_of_pivot {u₀ u₁ : I→K} {q : ℕ} (f : Model u₀ u₁ q)
    (lo : 5242874≤f.WF) (hi : f.WF≤5872020)
    (z : K) (P : K[X]) (Az : Finset I)
    (pd : P.natDegree≤wY) (pa : A≤Az.card)
    (fit : ∀ i∈Az,P.eval (BinaryIRSProfile.domain i)=u₀ i+z^q*u₁ i)
    (van : evalContact (evalZContact f.F z) P=0)
    (quart : (evalZBiPoly (f.F.coeff 1) z).natDegree=4)
    (res : resultant (evalZBiPoly (f.F.coeff 0) z) (evalZBiPoly (f.F.coeff 1) z) 5 4≠0)
    (i : I) (j₁ j₂ j₃ : ℕ) (tot : j₁+j₂=f.k i) (pivotLive : (pivot f i j₁ j₂ j₃).eval z≠0) :
    let D := (B6407ZeroMiddle.retained_data f lo hi z P Az pd pa fit van quart res).val
    ¬twOrdGE (∑ e,locC (D.f_coord e)*kerDLocalPoly
      (BinaryIRSProfile.domain i) (D.y i) e.val) (D.k i+1) := by
  let D := (B6407ZeroMiddle.retained_data f lo hi z P Az pd pa fit van quart res).val
  have kd : D.k i=f.k i := rfl
  have evalLocal :
      evalZLocal (localized (BinaryIRSProfile.domain i) (linePow u₀ u₁ q i) f.fc) z=
        ∑ e,locC (D.f_coord e)*kerDLocalPoly (BinaryIRSProfile.domain i) (D.y i) e.val := by
    unfold localized
    rw [show (∑ e,locC (D.f_coord e)*kerDLocalPoly (BinaryIRSProfile.domain i) (D.y i) e.val)=
        ∑ e : KerDIdx wY f.WF 1,locC ((f.fc e).eval z)*
          kerDLocalPoly (BinaryIRSProfile.domain i) (u₀ i+z^q*u₁ i) e.val from rfl]
    unfold evalZLocal
    rw [Polynomial.map_sum]
    apply Finset.sum_congr rfl
    intro e _
    change evalZLocal (locC (f.fc e)*kerDLocalPoly (C (BinaryIRSProfile.domain i)) (linePow u₀ u₁ q i) e.val) z=_
    rw [evalZLocal_mul,evalZLocal_locC,
      evalZLocal_kerDLocalPoly,B6407HybridP64.eval_linePow]
  have ep := congrArg (fun Q : LocalPoly K => (twCoeff Q j₁ j₂).coeff j₃) evalLocal
  have px :
      (pivot f i j₁ j₂ j₃).eval z=
        (twCoeff (∑ e,locC (D.f_coord e)*kerDLocalPoly (BinaryIRSProfile.domain i) (D.y i) e.val)
          j₁ j₂).coeff j₃ := by
    simpa only [evalZLocal,twCoeff,pivot,coeff_map,Polynomial.coe_mapRingHom,Polynomial.coe_evalRingHom] using ep
  change ¬twOrdGE _ (D.k i+1)
  intro o
  apply pivotLive
  rw [px,o j₁ j₂ (by rw [kd,←tot]; omega),coeff_zero]

private theorem live_of_no_union_root {F J : Type*} [Field F] [Fintype J] [DecidableEq F]
    (p : J→F[X]) (z : F) (out : z∉Finset.univ.biUnion (fun i => (p i).roots.toFinset))
    (i : J) (pn : p i≠0) : (p i).eval z≠0 := by
  classical
  intro e
  exact out (Finset.mem_biUnion.mpr
    ⟨i,Finset.mem_univ _,Multiset.mem_toFinset.mpr ((mem_roots pn).mpr e)⟩)

private theorem avoid_four {F : Type*} [DecidableEq F] (z : F) (A B C D : Finset F)
    (h : z∉(A∪B)∪(C∪D)) : z∉A ∧ z∉B ∧ z∉C ∧ z∉D := by
  simpa [not_or] using h

/-- Simultaneous seed exclusions for the quartic, resultant, local pivots,
and the surviving generic fibre coefficient at each original site. -/
theorem retained_supply {u₀ u₁ : I→K} {q : ℕ} (hq : q=1 ∨ q=2) (f : Model u₀ u₁ q)
    (lo : 5242874≤f.WF) (hi : f.WF≤5872020) (seed : wYZ q f.F≤1755) (ht : mixed q f.F≤106*q)
    (S : Finset K) (P : K→K[X]) (Az : K→Finset I)
    (pd : ∀ z∈S,(P z).natDegree≤wY)
    (van : ∀ z∈S,evalContact (evalZContact f.F z) (P z)=0)
    (pa : ∀ z∈S,A≤(Az z).card)
    (agree : ∀ z∈S,∀ i,i∈Az z ↔ (P z).eval (BinaryIRSProfile.domain i)=u₀ i+z^q*u₁ i) :
    ∃ E : Finset K,E.card≤500000000*q ∧ ∀ z∈S\E, Nonempty (NativeAt f z (P z) (Az z)) := by
  classical
  obtain ⟨a,b,j,piv⟩ := pivot_exists f
  let α (i : I) := pivot f i (a i) (b i) (j i)
  let β (i : I) := if exceptional f i then leading f i
    else (evalXAt (f.F.coeff 1) (BinaryIRSProfile.domain i)).leadingCoeff
  have βne (i : I) : β i≠0 := by
    unfold β
    split_ifs with h
    · exact leading_ne f i h
    · exact leadingCoeff_ne_zero.mpr h
  have βcap (i : I) : (β i).natDegree≤106*q := by
    unfold β
    split_ifs
    · exact leading_seed_cap f ht i
    · exact slope_seed_cap f ht _
  let B₀ := Finset.univ.biUnion fun i => (α i).roots.toFinset
  let B₁ := Finset.univ.biUnion fun i => (β i).roots.toFinset
  have c₀ : B₀.card≤2097152*(106*q) := roots_union_count α q (fun i => pivot_degree f ht i _ _ _)
  have c₁ : B₁.card≤2097152*(106*q) := roots_union_count β q βcap
  let f₀ := f.F.coeff 0
  let f₁ := f.F.coeff 1
  have ne : f₁≠0 := by
    change f.F.coeff 1≠0
    rw [←f.slope,coeff_natDegree]
    exact leadingCoeff_ne_zero.mpr f.irreducible.ne_zero
  obtain ⟨_,_,rel⟩ := resY_f0_f1_ne_zero_of_irred_deg1 f.F f.lifted f.slope (by rw [f.quartic]; decide)
  rw [f.quartic] at rel
  let R := resultant f₀ f₁ 5 4
  have Rn : R≠0 := resultant_54_ne_zero (f.degree 0) f.quartic ne rel
  have h0 : ∀ j a,((f₀.coeff j).coeff a).natDegree≤1755 := fun j a => natDegree_Z_le_of_wYZ seed 0 j a
  have h1 : ∀ j a,((f₁.coeff j).coeff a).natDegree≤1755 := fun j a => natDegree_Z_le_of_wYZ seed 1 j a
  let B₂ := S.filter fun z => (evalZBiPoly f₁ z).natDegree≠4
  let B₃ := S.filter fun z => R.map (evalRingHom z)=0
  have c₂ : B₂.card≤1755 := by
    simpa only [B₂,show f₁.natDegree=4 from f.quartic] using card_evalZBiPoly_natDegree_lt_le f₁ ne h1 S
  have c₃ : B₃.card≤9*1755 := card_evalZ_poly_eq_zero_le R Rn
    (degZ_resultant_biPoly_le f₀ f₁ 5 4 1755 h0 h1) S
  let E := (B₀∪B₁)∪(B₂∪B₃)
  refine ⟨E,?_,?_⟩
  · have e := (Finset.card_union_le (B₀∪B₁) (B₂∪B₃)).trans
      (Nat.add_le_add (Finset.card_union_le B₀ B₁) (Finset.card_union_le B₂ B₃))
    change E.card≤_ at e
    omega
  intro z hz
  have mem := (Finset.mem_sdiff.mp hz).1
  have out := (Finset.mem_sdiff.mp hz).2
  obtain ⟨out₀,out₁,out₂,out₃⟩ := avoid_four z B₀ B₁ B₂ B₃ out
  have live₀ (i : I) : (α i).eval z≠0 := live_of_no_union_root α z out₀ i (piv i).2
  have live₁ (i : I) : (β i).eval z≠0 := live_of_no_union_root β z out₁ i (βne i)
  have quart : (evalZBiPoly f₁ z).natDegree=4 := by
    by_contra h
    exact out₂ (Finset.mem_filter.mpr ⟨mem,h⟩)
  have hzR : R.map (evalRingHom z)≠0 := fun e => out₃ (Finset.mem_filter.mpr ⟨mem,e⟩)
  have r : resultant (evalZBiPoly f₀ z) (evalZBiPoly f₁ z) 5 4≠0 := by
    have e := resultant_map_map f₀ f₁ 5 4 (Polynomial.mapRingHom (evalRingHom z))
    change (resultant f₀ f₁ 5 4).map (evalRingHom z)≠0 at hzR
    rw [←Polynomial.coe_mapRingHom,←e] at hzR
    simpa only [evalZBiPoly] using hzR
  let fit : ∀ i∈Az z,(P z).eval (BinaryIRSProfile.domain i)=u₀ i+z^q*u₁ i :=
    fun i hi => (agree z mem i).mp hi
  let d := B6407ZeroMiddle.retained_data f lo hi z (P z) (Az z)
    (pd z mem) (pa z mem) fit (van z mem) quart r
  let D := d.val
  have eqF : D.F=evalZContact f.F z := by
    rw [f.eq,evalZContact_sum_kerD,KerD45Data.F]
    rfl
  have eq₀ : D.f0=evalZBiPoly f₀ z := by
    rw [KerD45Data.f0,eqF]
    simp only [evalZContact,evalZBiPoly,coeff_map,Polynomial.coe_mapRingHom]
    rfl
  have eq₁ : D.f1=evalZBiPoly f₁ z := d.property.2.2.1
  have slope (i : I) : D.f1.map (evalRingHom (BinaryIRSProfile.domain i))=0 ↔ exceptional f i := by
    rw [eq₁,←fibre_swap]
    constructor
    · intro z0
      by_contra h
      have l := live₁ i
      simp only [β,ite_eq_right h] at l
      exact (nonzero_mapped_of_coeff l) z0
    · intro h
      change evalXAt f₁ (BinaryIRSProfile.domain i)=0 at h
      rw [h,Polynomial.map_zero]
  refine ⟨{
    D:=D, weight:=d.property.1, orders:=d.property.2.1,
    received:=fun _ => rfl, contact:=eqF, coord:=fun _ => rfl, message:=d.property.2.2.2.1, fitSet:=d.property.2.2.2.2,
    exactOrder:=fun i => exact_local_of_pivot f lo hi z (P z) (Az z)
      (pd z mem) (pa z mem) fit (van z mem) quart r i (a i) (b i) (j i) (piv i).1 (live₀ i),
    slopeFibre:=slope,
    primitiveFibre:=?_, forcedFits:=?_, fullFits:=fun i => agree z mem i }⟩
  · intro i
    by_cases ex : exceptional f i
    · left
      rw [eq₀,←fibre_swap]
      exact nonzero_mapped_of_coeff (by simpa only [β,ite_eq_left ex,leading,f₀] using live₁ i)
    · exact Or.inr (fun e => ex ((slope i).mp e))
  · intro i th
    have t : f.k i=3 := by rw [←d.property.2.1]; exact th
    have be := order_three_exceptional f i t
    have lead : (leading f i).eval z≠0 := by simpa only [β,ite_eq_left be] using live₁ i
    exact (agree z mem i).mpr (order_three_fits f i t z lead (P z) (van z mem))

end ProximityPrize.SubmissionBinaryLower.B6407NativeLabelAssembly
