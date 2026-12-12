import ProximityPrize.SubmissionBinaryLower.LowTangentNative6407
import ProximityPrize.SubmissionBinaryLower.LowTangent6410
import ProximityPrize.SubmissionBinaryLower.TangentGenericSupply6407
import ProximityPrize.SubmissionBinaryLower.BetaMarkedProfile6407
import ProximityPrize.SubmissionBinaryLower.NativeDenominatorProtocol6407
import ProximityPrize.SubmissionBinaryLower.NativePlaceLowRepresentative6407
set_option Elab.async false

namespace ProximityPrize.SubmissionBinaryLower.B6407LowTangent

open Polynomial ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open B6401Params (wY Ndom)
open B6401ContactKerD B6401QuotInterp B6402HardFactor B6402MixedDegree B6407Table4Common
open B6407NativeLabelAssembly B6407TangentInterpolation B6410TangentPrice B6407TerminalResultant
open B6407GradedTailBox (InBox)
open B6407LabelFibre (exceptional)
open B6407HybridP64 (A linePow eval_linePow arklibBoundPowQ)
open B6407IntFarkas (CapWitness)
open P64LineOrder P64Caps.Weighted
open scoped Classical BigOperators
set_option autoImplicit false
set_option maxHeartbeats 2200000
set_option maxRecDepth 5500
local notation "K" => BinaryIRSProfile.Field
local notation "I" => BinaryIRSProfile.Index
local notation "L" => FractionRing K[X]

noncomputable def zeroSites {u₀ u₁ : I→K} {q : ℕ} (f : Model u₀ u₁ q) : Finset I :=
  Finset.univ.filter (fun i => f.k i=0)

noncomputable def regularOnes {u₀ u₁ : I→K} {q : ℕ} (f : Model u₀ u₁ q) : Finset I :=
  Finset.univ.filter (fun i => f.k i=1 ∧ ¬exceptional f i)

def TangentCeiling {u₀ u₁ : I→K} {q : ℕ} (f : Model u₀ u₁ q) : Prop :=
  6*(zeroSites f).card+3*(regularOnes f).card≤46760

private theorem complement_card {ι : Type*} [Fintype ι] [DecidableEq ι] (s : Finset ι) :
    Fintype.card {i : ι // i∉s}+s.card=Fintype.card ι := by
  have h := Fintype.card_congr (Equiv.sumCompl (fun i => i∈s))
  rw [Fintype.card_sum,Fintype.card_coe,add_comm] at h
  exact h

private def tangentWitness (q : ℕ) : CapWitness :=
  if q=1 then ⟨true,448,7585516225,250,278,432693,4560341438,7585629258,0,0⟩ else ⟨true,448,7585516225,250,278,432693,4560341438,15171258516,0,0⟩

private theorem tangentPrice (q : ℕ) (hq : q=1 ∨ q=2) :
    Binary6407NativeCaps.allowance 10000 ordinate spatial 77940000 q (seed q)
      (3000000000000000000*q) (tangentWitness q)=true := by
  rcases hq with rfl|rfl <;> decide +kernel

private theorem reserved_room {u₀ u₁ : I→K} {q : ℕ} (f : Model u₀ u₁ q) :
    3000000000000000000*q≤5000000000000000000*q-500000000*q-escapeReserve q-denominatorReserve q := by
  unfold escapeReserve denominatorReserve
  omega

theorem regular_one_count {u₀ u₁ : I→K} {q : ℕ} (f : Model u₀ u₁ q) :
    (regularOnes f).card=B6407GateOrdinary.count f.k 1-(B6407BetaMarked.finiteOnes f).card := by
  classical
  let allOnes := Finset.univ.filter (fun i : I => f.k i=1)
  have h := Finset.card_filter_add_card_filter_not (s:=allOnes) (exceptional f)
  have e₀ : allOnes.filter (exceptional f)=B6407BetaMarked.finiteOnes f := by
    simp only [allOnes,B6407BetaMarked.finiteOnes,Bool.true_eq,ite_true,Finset.filter_filter]
  have e₁ : allOnes.filter (fun i => ¬exceptional f i)=regularOnes f := by
    simp only [allOnes,regularOnes,Finset.filter_filter]
  rw [e₀,e₁] at h
  change (B6407BetaMarked.finiteOnes f).card+(regularOnes f).card=B6407GateOrdinary.count f.k 1 at h
  omega

private theorem fee_of_two_classes {J : Type} [Fintype J] [DecidableEq J]
    (zeros ones : Finset J) (dis : Disjoint zeros ones)
    (g : J→ℕ) (g₀ g₁ ord mark cols N : ℕ)
    (index : Fintype.card J=N)
    (h₀ : ∀ i∈zeros,g i=g₀) (h₁ : ∀ i∈ones,g i=g₁)
    (price : (N-(zeros.card+ones.card))*ord+(zeros.card+ones.card)*mark <
      cols+zeros.card*g₀+ones.card*g₁) :
    let E := zeros∪ones
    Fintype.card {i : J // i∉E}*ord+E.card*mark<cols+∑ i : E,g i.val := by
  let E := zeros∪ones
  have es : E.card=zeros.card+ones.card := Finset.card_union_of_disjoint dis
  have cc := complement_card E
  rw [index,es] at cc
  have cb : Fintype.card {i : J // i∉E}=N-(zeros.card+ones.card) := by omega
  have s : (∑ i : E,g i.val)=zeros.card*g₀+ones.card*g₁ := by
    rw [Finset.sum_coe_sort E g,Finset.sum_union dis]
    have z : (∑ i∈zeros,g i)=zeros.card*g₀ := by
      calc
        _=∑ _i∈zeros,g₀ := Finset.sum_congr rfl (fun i hi => h₀ i hi)
        _=_ := by simp only [Finset.sum_const,nsmul_eq_mul,Nat.cast_id]
    have o : (∑ i∈ones,g i)=ones.card*g₁ := by
      calc
        _=∑ _i∈ones,g₁ := Finset.sum_congr rfl (fun i hi => h₁ i hi)
        _=_ := by simp only [Finset.sum_const,nsmul_eq_mul,Nat.cast_id]
    rw [z,o]
  change Fintype.card {i : J // i∉E}*ord+E.card*mark<cols+∑ i : E,g i.val
  rw [cb,es,s,←Nat.add_assoc]
  exact price

private theorem cols_eq_card_aux (w q W T d : ℕ) :
    (∑ j∈Finset.range (d+1),(W-w*j+1)*(T-q*j+1)) =
      Fintype.card (B6407GradedTailSource.Columns w q W T d) := by
  unfold B6407GradedTailSource.Columns
  simp only [Fintype.card_sigma, Fintype.card_prod, Fintype.card_fin]
  exact (Fin.sum_univ_eq_sum_range (fun j => (W - w * j + 1) * (T - q * j + 1)) (d + 1)).symm

private theorem cols_eq_card (q : ℕ) :
    B6410TangentPrice.cols q =
      Fintype.card (B6407GradedTailSource.Columns wY q spatial (seed q) ordinate) :=
  cols_eq_card_aux wY q spatial (seed q) ordinate

private theorem fee {u₀ u₁ : I→K} {q : ℕ} (f : Model u₀ u₁ q) (hq : q=1 ∨ q=2)
    (zeros ones : Finset I) (zs : zeros⊆zeroSites f) (os : ones⊆regularOnes f)
    (m : 46761≤6*zeros.card+3*ones.card) :
    let E := zeros∪ones
    Fintype.card {i : I // i∉E}*B6407TangentInterpolation.ordinaryCost B6410TangentPrice.multiplicity q (seed q)+
      E.card*B6407TangentInterpolation.markedCost B6410TangentPrice.multiplicity (seed q) <
      Fintype.card (B6407GradedTailSource.Columns wY q spatial (seed q) ordinate)+
        ∑ i : E,B6407TangentInterpolation.multiplierGain B6410TangentPrice.multiplicity (cutoff f i.val+1) (seed q) (coeffCap q) := by
  classical
  have zj (i : I) (h : i∈zeros) : f.k i=0 := (Finset.mem_filter.mp (zs h)).2
  have oj (i : I) (h : i∈ones) : f.k i=1 := (Finset.mem_filter.mp (os h)).2.1
  have dj : Disjoint zeros ones := Finset.disjoint_left.mpr (fun i hz ho =>
    (by decide : (0:ℕ)≠1) ((zj i hz).symm.trans (oj i ho)))
  have total : (zeros∪ones).card≤2097152 := (Finset.card_le_univ _).trans (le_of_eq BinaryLargeGap.index_card)
  have n : zeros.card+ones.card≤2097152 := by rw [←Finset.card_union_of_disjoint dj]; exact total
  have hsur := mixed_price_surplus q zeros.card ones.card hq n m
  rw [cols_eq_card q] at hsur
  exact fee_of_two_classes zeros ones dj
    (fun i => B6407TangentInterpolation.multiplierGain B6410TangentPrice.multiplicity (cutoff f i+1) (seed q) (coeffCap q))
    (B6407TangentInterpolation.multiplierGain B6410TangentPrice.multiplicity 1 (seed q) (coeffCap q))
    (B6407TangentInterpolation.multiplierGain B6410TangentPrice.multiplicity 3 (seed q) (coeffCap q))
    _ _ _ 2097152 BinaryLargeGap.index_card
    (fun i hi => by simp only [cutoff,zj i hi,ite_true,zero_add])
    (fun i hi => by simp only [cutoff,oj i hi,one_ne_zero,ite_false])
    hsur

theorem payment_of_large_tangent_charge {u₀ u₁ : I→K} {q : ℕ} (f : Model u₀ u₁ q)
    (hq : q=1 ∨ q=2) (window : ResidualWindow f)
    (S : Finset K) (P : K→K[X]) (Az : K→Finset I)
    (native : ∀ z∈S,Nonempty (NativeAt f z (P z) (Az z)))
    {z : K} (d : NativeAt f z (P z) (Az z)) (clean : LowerJetsStable f z)
    (s : KerD45Syzygy d.D) (p0 : s.P0=0)
    (R T : L) (normal : (d.D.f1.map planeMap).eval (planeValue s) / planeMap (d.D.gj 2) =
      (planeMap Ndom)^3*R^4+(planeMap Ndom)^4*T^4)
    (many : ¬TangentCeiling f) :
    FamilyPayment u₀ u₁ q S P Az (5000000000000000000*q-500000000*q-escapeReserve q-denominatorReserve q) := by
  classical
  have big : 15587 ≤ 2*(zeroSites f).card + (regularOnes f).card := by
    unfold TangentCeiling at many
    omega
  let a := min 7794 (zeroSites f).card
  obtain ⟨zeros,zs,zc⟩ := Finset.exists_subset_card_eq (show a ≤ (zeroSites f).card from min_le_right _ _)
  obtain ⟨ones,os,oc⟩ := Finset.exists_subset_card_eq
    (show 15587-2*a ≤ (regularOnes f).card by unfold a; omega)
  have total : 2*zeros.card + ones.card ≤ 15588 := by unfold a at *; omega
  have enough : 46761 ≤ 6*zeros.card + 3*ones.card := by omega
  let E := zeros∪ones
  let y := linePow u₀ u₁ q
  have prop (i : I) (hi : i∈E) : siteTangent f i≠0 ∧ SiteOrder f i := by
    apply native_site d clean s p0 R T normal
    rcases Finset.mem_union.mp hi with hz|ho
    · exact Or.inl (Finset.mem_filter.mp (zs hz)).2
    · exact Or.inr (Finset.mem_filter.mp (os ho)).2
  have box (i : I) : InBox (siteTangent f i) (cutoff f i+1) (coeffCap q) :=
    tangentAt_box f.F _ _ q _ _ (window.height.le.trans (Nat.mul_le_mul_right q (by decide)))
      (B6407HybridP64.linePow_natDegree_le u₀ u₁ q i)
  obtain ⟨G,gn,gd,sz,sp,weight,ord,lower,jets⟩ := interpolate_with_variable_orders
    (w:=wY) (q:=q) (W:=spatial) (T:=seed q) (d:=ordinate) (m:=B6410TangentPrice.multiplicity) (H:=coeffCap q)
    BinaryIRSProfile.domain y (B6407HybridP64.linePow_natDegree_le u₀ u₁ q)
    E (fun i => cutoff f i+1) (siteTangent f)
    (fun i hi => (prop i hi).1) (fun i _ => box i)
    (by decide) (by unfold seed ordinate; omega) (by unfold coeffCap seed B6410TangentPrice.multiplicity; omega) (fee f hq zeros ones zs os enough)
  have root (z : K) (hz : z∈S) : BCHKSSubstitutionVanish.triEval G z (P z)=0 := by
    obtain ⟨b⟩ := native z hz
    have pd : (P z).natDegree≤wY := b.message ▸ b.D.hPdeg
    have pa : A≤(Az z).card := b.fitSet ▸ b.D.hAz_card
    have fits (i : I) (hi : i∈Az z) : (P z).eval (BinaryIRSProfile.domain i)=(y i).eval z := by
      rw [show (y i).eval z=u₀ i+z^q*u₁ i from eval_linePow ..,←b.message,←b.received]
      apply (b.fullFits i).mp
      rwa [b.fitSet]
    exact B6407TangentInterpolation.capture BinaryIRSProfile.domain y G z (P z) B6410TangentPrice.multiplicity spatial (Az z) E
      (siteTangent f) fits ord jets
      (fun i hi hit => tangent_roots b i (prop i hi).2 hit)
      (sp z (P z) pd) ((by decide : spatial<B6410TangentPrice.multiplicity*A).trans_le (Nat.mul_le_mul_left _ pa))
  let c := 3000000000000000000*q
  have pos (z : K) (hz : z∈S) :
      (weightedSupportDegree G wY:ℤ)-
      (∑ i∈Az z,(lineOrd G (BinaryIRSProfile.domain i) (linePow u₀ u₁ q i):ℤ))+
      (2*(10000:ℤ))*((Az z).card-(A:ℤ))≤77940000 := by
    let lost (i : I) : ℤ := (if i∈zeros then 10000 else 0) + (if i∈ones then 5000 else 0)
    have site (i : I) : (20000:ℤ) ≤ (lineOrd G (BinaryIRSProfile.domain i) (y i):ℤ)+lost i := by
      have hmul : B6410TangentPrice.multiplicity=20000 := by decide
      by_cases ie : i∈E
      · have h := (ordGE_iff gn _ _ _).mp (lower i ie)
        rcases Finset.mem_union.mp ie with iz|io
        · have k : f.k i=0 := (Finset.mem_filter.mp (zs iz)).2
          simp only [cutoff,k,ite_true] at h
          unfold lost
          split_ifs <;> omega
        · have k : f.k i=1 := (Finset.mem_filter.mp (os io)).2.1
          simp only [cutoff,k,one_ne_zero,ite_false] at h
          unfold lost
          split_ifs <;> omega
      · have h := (ordGE_iff gn _ _ _).mp (ord i ie)
        unfold lost
        split_ifs <;> omega
    have bound := Finset.sum_le_sum (s:=Az z) (fun i _ => site i)
    have cap : (∑ i∈Az z,lost i) ≤ ∑ i : I,lost i :=
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun i _ _ => by unfold lost; split_ifs <;> decide)
    have tot : (∑ i : I,lost i) = (zeros.card:ℤ)*10000+ones.card*5000 := by
      simp [lost,Finset.sum_add_distrib,←Finset.sum_filter]
    rw [tot] at cap
    simp only [Finset.sum_const,nsmul_eq_mul,Finset.sum_add_distrib] at bound
    change weightedSupportDegree G wY≤29630919999 at weight
    change (weightedSupportDegree G wY:ℤ)-
      (∑ i∈Az z,(lineOrd G (BinaryIRSProfile.domain i) (y i):ℤ))+
      20000*((Az z).card-1481546)≤77940000
    omega
  have ticket : SliceTicket u₀ u₁ q S P Az c :=
    SliceTicket.lineOrder G 10000 ordinate (seed q) spatial 77940000 (tangentWitness q)
      (tangentPrice q hq) gn gd sz weight root pos
  refine ⟨∅,1,fun _ => S,fun _ => c,fun _ => le_rfl,?_,fun _ => ticket,?_⟩
  · exact fun z hz => Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨0,Finset.mem_univ _,hz⟩)
  · simpa only [Finset.card_empty,zero_add,Fin.sum_univ_one] using reserved_room f

theorem payment_or_ceiling {u₀ u₁ : I→K} {q : ℕ} (f : Model u₀ u₁ q)
    (hq : q=1 ∨ q=2) (window : ResidualWindow f)
    (S : Finset K) (P : K→K[X]) (Az : K→Finset I)
    (native : ∀ z∈S,Nonempty (NativeAt f z (P z) (Az z)))
    {z : K} (d : NativeAt f z (P z) (Az z)) (clean : LowerJetsStable f z)
    (s : KerD45Syzygy d.D) (p0 : s.P0=0)
    (R T : L) (normal : (d.D.f1.map planeMap).eval (planeValue s) / planeMap (d.D.gj 2) =
      (planeMap Ndom)^3*R^4+(planeMap Ndom)^4*T^4) :
    FamilyPayment u₀ u₁ q S P Az (5000000000000000000*q-500000000*q-escapeReserve q-denominatorReserve q) ∨
    TangentCeiling f :=
  (Classical.em (TangentCeiling f)).elim Or.inr
    (fun many => Or.inl (payment_of_large_tangent_charge f hq window S P Az native d clean s p0 R T normal many))

theorem native_ceiling {u₀ u₁ : I→K} {q : ℕ} {f : Model u₀ u₁ q}
    {z : K} {P : K[X]} {Az : Finset I} (d : NativeAt f z P Az) (low : LowRepresentative d)
    (small : TangentCeiling f) :
    6*d.D.n0+3*(d.D.n1-(B6407NativePlace.nativeFiniteOneSites d.D).card)≤46760 := by
  have cap (i : I) : f.k i≤3 := d.orders ▸ low.orderCap i
  obtain ⟨n0,n1,_,_⟩ := B6407GateOrdinary.same_counts d cap
  rw [n0,n1,(B6407NativePlace.native_representative_marker_sites d).1]
  unfold TangentCeiling at small
  rw [regular_one_count] at small
  exact small

end ProximityPrize.SubmissionBinaryLower.B6407LowTangent
