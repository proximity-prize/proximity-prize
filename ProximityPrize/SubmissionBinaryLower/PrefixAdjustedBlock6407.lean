import ProximityPrize.SubmissionBinaryLower.PrefixNativeProfile6407
import ProximityPrize.SubmissionBinaryLower.PrefixProfileSiteSum6407
import ProximityPrize.SubmissionBinaryLower.UniformPrefixProtocol6407
set_option Elab.async false

-- merged module PrefixProfileModel6407
section Merged_PrefixProfileModel6407
set_option Elab.async false

namespace ProximityPrize.SubmissionBinaryLower.B6407PrefixProfile

open Polynomial ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open B6401Params (wY)
open B6401ContactKerD B6401QuotInterp B6402HardFactor B6407Table4Common
open B6401FactorBound (G_val cLiftZ)
open B6407HybridP64 (A)
open B6407HardScalarResidual (fits)
open B6407ScalarShell (LowFits)
open B6407SphericalTensor
open scoped Classical BigOperators
set_option autoImplicit false
set_option maxHeartbeats 2600000
set_option maxRecDepth 5500
set_option Elab.async false
local notation "K" => BinaryIRSProfile.Field
local notation "I" => BinaryIRSProfile.Index

/-- The exact affine profile bounds for a native factor with a sufficiently
large low-fit list. A single member provides the native row point. -/
theorem profile_bounds_for_model {u : I→K} (F : ContactPoly K)
    (f : Model u (fun _=>0) 1) (lift : f.F=cLiftZ F)
    (lo : 5242874≤f.WF) (hi : (f.WF:ℚ)/wY<28/5)
    (res : resultant (F.coeff 0) (F.coeff 1) 5 4≠0)
    (S : Finset (K[X])) (big : 91681≤S.card)
    (degree : ∀ P∈S,P.natDegree≤wY)
    (fitCount : ∀ P∈S,A≤(fits u P).card ∧ (fits u P).card≤1482749)
    (roots : ∀ P∈S,evalContact F P=0)
    (gap : ∀ P∈S,G_val f.WF f.k (fits u P)<20972)
    (dense : ∀ P∈S,2*(f.WF:ℤ)-6*wY+2<B6407Density.density f.k (fits u P)) :
    ∃ D : KerD45Data,D.W_F=f.WF ∧ D.F=F ∧ D.k=f.k ∧ D.y=u ∧
      Counts.feasible (countsOf D) ∧
      ∀ b : Bool,envelope D.n0 D.n1 D.n3 D.W_F b≤458 := by
  classical
  have hiN : f.WF≤5872020 := by
    change (f.WF:ℚ)/1048575<28/5 at hi
    have h := (div_lt_iff₀ (by norm_num : (0:ℚ)<1048575)).mp hi
    have h' : (f.WF:ℚ)<5872021 := by linarith only [h]
    exact Nat.le_of_lt_succ (by exact_mod_cast h')
  obtain ⟨T,sub,size⟩ := Finset.exists_subset_card_eq big
  have ne : T.Nonempty := Finset.card_pos.mp (by omega)
  obtain ⟨P,here⟩ := ne
  have hP := sub here
  let v := B6407Prefix.scalarData F f lift lo hiN res P (degree P hP)
    (fitCount P hP).1 (roots P hP)
  let D := v.val
  have wf : D.W_F=f.WF := v.property.1
  have Fd : D.F=F := v.property.2.1
  have kd : D.k=f.k := v.property.2.2.2.1
  have az : D.Az=fits u P :=
    B6407Prefix.scalarData_fit_set F f lift lo hiN res P (degree P hP) (fitCount P hP).1 (roots P hP)
  have cap (i : I) : D.k i≤3 := by
    rw [kd]
    exact BinaryOrderCap.order_le_three (by decide) _ _ f.fc f.F f.eq f.irreducible f.slope f.degree (f.ord i)
  have force (i : I) (three : D.k i=3) : i∈D.Az := by
    rw [kd] at three
    rw [az]
    unfold fits
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,
      B6407ScalarFibre.order_three_fits f lift i three P (roots P hP)⟩
  have feas : (countsOf D).feasible := by
    apply native_feasible D cap force
    · rw [wf]; exact hi.le
    · rw [az]; exact (fitCount P hP).2
    · rw [wf,kd,az]; exact gap P hP
    · rw [wf,kd,az]; exact dense P hP
  have alph := B6407ScalarAlphabetNative.native_exceptional_count f lift T size
    (fun Q hQ => degree Q (sub hQ)) (fun Q hQ => (fitCount Q (sub hQ)).1)
    (fun Q hQ => roots Q (sub hQ))
  have n3 : D.n3=(Finset.univ.filter fun i : I => f.k i=3).card := by
    unfold KerD45Data.n3
    apply congrArg Finset.card
    apply Finset.ext
    intro i
    simp only [Finset.mem_filter,Finset.mem_univ,true_and]
    have h := cap i
    rw [kd] at h ⊢
    omega
  have t3 : 3*D.n3≤28072 := by
    rw [n3]
    exact (Nat.le_add_left _ _).trans alph
  exact ⟨D,wf,Fd,kd,v.property.2.2.1,feas,native_envelopes D feas t3⟩

end ProximityPrize.SubmissionBinaryLower.B6407PrefixProfile

end Merged_PrefixProfileModel6407

-- merged module PrefixProfileProtocol6407
section Merged_PrefixProfileProtocol6407
set_option Elab.async false

namespace ProximityPrize.SubmissionBinaryLower.B6407PrefixProfile

open Polynomial ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open B6401Params (wY)
open B6401ContactKerD B6401QuotInterp B6402HardFactor B6407Table4Common
open B6401FactorBound (G_val cLiftZ)
open B6407HybridP64 (A)
open B6407HardScalarResidual (fits)
open B6407ScalarShell (LowFits)
open B6407ExteriorIncidence (LowFactorCap)
open B6407SphericalTensor
open scoped Classical BigOperators
set_option autoImplicit false
set_option maxHeartbeats 3100000
set_option maxRecDepth 5500
set_option Elab.async false
local notation "K" => BinaryIRSProfile.Field
local notation "I" => BinaryIRSProfile.Index

/-- The remaining realization problem for the verified profile count.
Coordinates are the original incidences and the patched finite Taylor keys. -/
structure CenterReceipt (u : I→K) (S : Finset (K[X])) (v : Counts) where
  J : Type
  finite : Fintype J
  decidableEq : DecidableEq J
  raw : S→J→ℝ
  center : J→ℝ
  referenceCross : ℝ
  dimension_l : 2097152≤@Fintype.card J finite
  dimension_u : @Fintype.card J finite≤100000000
  binary : ∀ P j,raw P j=0 ∨ raw P j=1
  centerMagnitude : ∀ j,|center j|≤2
  distinct : ∀ P,∃ j,raw P j≠center j
  fitNorm : ∀ P,(fits u P.val).card≤@dot J finite (raw P) (raw P)
  pair : ∀ P Q,P≠Q → @dot J finite (raw P) (raw Q)≤1048575
  cross : ∀ P,@dot J finite (raw P) center=referenceCross+
    (p-3*t)*(((fits u P.val).card:ℝ)-1482269)
  bound : ∀ b,1048575-2*referenceCross+@dot J finite center center+
    multiplier b*((@Fintype.card J finite:ℝ)-2359047)≤elementary_envelope v.n0 v.n1 v.n3 v.W b

theorem list_of_center {u : I→K} {S : Finset (K[X])} {v : Counts}
    (r : CenterReceipt u S v) (arithmetic : ∀ b,envelope v.n0 v.n1 v.n3 v.W b≤458)
    (shell : ∀ P∈S,A≤(fits u P).card ∧ (fits u P).card≤1482749) :
    S.card≤19248242900000000 := by
  letI : Fintype r.J := r.finite
  letI : DecidableEq r.J := r.decidableEq
  have h := certified_center_count r.raw r.center (fun P : S => (fits u P.val).card)
    r.referenceCross v arithmetic r.dimension_l r.dimension_u (fun P => shell P.val P.property)
    r.binary r.centerMagnitude r.distinct r.fitNorm r.pair r.cross r.bound
  simpa only [Fintype.card_coe] using h

def NativeCenterSupply : Prop :=
  ∀ (u : I→K) (F : ContactPoly K) (f : Model u (fun _=>0) 1),
    f.F=cLiftZ F →
    ¬B6407UniformPrefixProtocol.UniformRegular F f →
    resultant (F.coeff 0) (F.coeff 1) 5 4≠0 →
    ∀ (S : Finset (K[X])),
      (∀ P∈S,P.natDegree≤wY) →
      (∀ P∈S,A≤(fits u P).card ∧ (fits u P).card≤1482749) →
      (∀ P∈S,evalContact F P=0) →
      ∀ D : KerD45Data,D.W_F=f.WF → D.F=F → D.k=f.k → D.y=u →
        Counts.feasible (countsOf D) → Nonempty (CenterReceipt u S (countsOf D))

theorem strict_scalar_of_center (supply : NativeCenterSupply) :
    B6407Density.StrictScalarOnAt LowFactorCap LowFits := by
  intro u F f lift lo hi res S deg many roots gap dense fitHi
  have shell (P : K[X]) (hP : P∈S) : A≤(fits u P).card ∧ (fits u P).card≤1482749 :=
    ⟨many P hP,Nat.le_of_lt_succ (fitHi P hP)⟩
  by_cases uniform : B6407UniformPrefixProtocol.UniformRegular F f
  · exact (B6407Prefix.uniform_low_shell_all_weights F f lift lo uniform.1 uniform.2
      res S deg shell roots).trans (by decide)
  · by_cases small : S.card<91681
    · exact (Nat.le_of_lt_succ small).trans (by decide : 91680≤LowFactorCap)
    · obtain ⟨D,w,eq,kd,yd,v,dual⟩ := profile_bounds_for_model F f lift lo hi res S
        (Nat.le_of_not_gt small) deg shell roots gap dense
      obtain ⟨r⟩ := supply u F f lift uniform res S deg shell roots D w eq kd yd v
      exact list_of_center r dual shell

theorem protocol_of_center (labels : B6407TotalDegreeLabel.RemainingLabels)
    (supply : NativeCenterSupply) : ProtocolClaim 6408 78705151 268435456 :=
  B6407PricedScalarProtocol.protocol_of_strict (B6407TotalDegreeLabel.labels_reduction labels)
    (strict_scalar_of_center supply)

end ProximityPrize.SubmissionBinaryLower.B6407PrefixProfile

end Merged_PrefixProfileProtocol6407

-- merged module PrefixProfileKeys6407
section Merged_PrefixProfileKeys6407
set_option Elab.async false

namespace ProximityPrize.SubmissionBinaryLower.B6407PrefixProfile

open Polynomial ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open B6407Prefix B6407SphericalTensor
open B6407HardScalarResidual (fits)
open B6407ExteriorIncidence (indicator indicator_sum indicator_product)
open scoped Classical BigOperators
set_option autoImplicit false
set_option maxHeartbeats 2400000
set_option maxRecDepth 5500
set_option Elab.async false
local notation "K" => BinaryIRSProfile.Field
local notation "I" => BinaryIRSProfile.Index

variable {L J : Type} [Field L] [CharP L 2] [Fintype J] [DecidableEq J]

/-- Geometry-to-Gram assembly using canonical Taylor keys.
A receiver singleton is included even at a site where it does not occur
in the raw common-root forest. -/
theorem center_from_keys (ι : K→+*L) (u : I→K) (S : Finset (K[X])) (v : Counts)
    (pd : ∀ P∈S,P.natDegree≤1048575)
    (shell : ∀ P∈S,(fits u P).card≤1482749)
    (places : J→Option L) (keys : J→List L) (origin : I↪J)
    (inj : Function.Injective (fun j => (places j,keys j)))
    (positive : ∀ j,0<(keys j).length)
    (atReceiver : ∀ i,places (origin i)=some (ι (BinaryIRSProfile.domain i)) ∧ keys (origin i)=[ι (u i)])
    (c : J→ℝ) (μ : ℝ)
    (cu : ∀ j,|c j|≤2) (cl : ∀ i,0<c (origin i))
    (di : Fintype.card J≤100000000)
    (cross : ∀ P∈S,(∑ j,if eventMatches ι 1048575 places keys P j then c j else 0) =
      μ+(p-3*t)*(((fits u P).card:ℝ)-1482269))
    (receipts : ∀ b,1048575-2*μ+dot c c+
      multiplier b*((Fintype.card J:ℝ)-2359047)≤elementary_envelope v.n0 v.n1 v.n3 v.W b) :
    Nonempty (CenterReceipt u S v) := by
  classical
  let has (P : S) := Finset.univ.filter (eventMatches ι 1048575 places keys P.val)
  let raw (P : S) (j : J) := indicator (has P) j
  have bool (P : S) (j : J) : raw P j=0 ∨ raw P j=1 := by
    by_cases h : j∈has P <;> simp [raw,indicator,h]
  have receipt (P : S) (i : I) : i∈fits u P.val ↔ origin i∈has P := by
    have pr := atReceiver i
    simp only [has,Finset.mem_filter,Finset.mem_univ,true_and,eventMatches,pr.1,pr.2]
    change (i∈Finset.univ.filter _) ↔ _
    simp only [Finset.mem_filter,Finset.mem_univ,true_and]
    have e : ((taylor (ι (BinaryIRSProfile.domain i))) (P.val.map ι)).eval 0 =
         ι (P.val.eval (BinaryIRSProfile.domain i)) := by
      rw [taylor_eval,zero_add,eval_map,eval₂_at_apply]
    rw [matches_cons]
    simp [keyMatches,e,ι.injective.eq_iff,eq_comm]
  have lower : 2097152≤Fintype.card J := by
    have a := Fintype.card_le_of_injective origin origin.injective
    simpa only [BinaryIRSProfile.card_index] using a
  have gap (P : S) : ∃ j,raw P j≠c j := by
    have absent : ∃ i : I,i∉fits u P.val := by
      by_contra! all
      have ea : fits u P.val=Finset.univ := Finset.eq_univ_of_forall all
      have cd := shell P.val P.property
      rw [ea,Finset.card_univ,BinaryIRSProfile.card_index] at cd
      omega
    obtain ⟨i,hi⟩ := absent
    have no : origin i∉has P := fun e => hi ((receipt P i).mpr e)
    exact ⟨origin i,by simpa [raw,indicator,no] using (cl i).ne⟩
  have self (P : S) : ((fits u P.val).card:ℝ)≤dot (raw P) (raw P) := by
    have sub : (fits u P.val).map origin⊆has P := by
      intro a ha
      obtain ⟨i,here,rfl⟩ := Finset.mem_map.mp ha
      exact (receipt P i).mp here
    have num := Finset.card_le_card sub
    rw [Finset.card_map] at num
    unfold dot
    simp only [raw,indicator_product,indicator_sum,Finset.inter_self]
    exact_mod_cast num
  have pair (P Q : S) (ne : P≠Q) : dot (raw P) (raw Q)≤1048575 := by
    have ne' : P.val.map ι≠Q.val.map ι := fun h =>
      ne (Subtype.ext (Polynomial.map_injective ι ι.injective h))
    let E := has P∩has Q
    let d : Fin 0↪L := ⟨Fin.elim0,fun {a} => Fin.elim0 a⟩
    have hi : E.card≤1048575 := by
      have bound := matched_incidence_pair (P.val.map ι) (Q.val.map ι) 1048575
        (natDegree_map_le.trans (pd P.val P.property)) (natDegree_map_le.trans (pd Q.val Q.property))
        ne' (∅ : Finset (Fin 0)) d (by simp) E places keys inj.injOn
        (fun j _ => positive j) (by simp) (by
          intro j hj
          obtain ⟨l,r⟩ := Finset.mem_inter.mp hj
          have le := (Finset.mem_filter.mp l).2
          have re := (Finset.mem_filter.mp r).2
          unfold eventMatches at le re
          cases h : places j <;> rw [h] at le re <;> exact ⟨le,re⟩)
      simpa only [Finset.card_empty,zero_add] using bound
    unfold dot
    simp only [raw,indicator_product,indicator_sum]
    exact_mod_cast hi
  have cr (P : S) : dot (raw P) c=μ+(p-3*t)*(((fits u P.val).card:ℝ)-1482269) := by
    rw [←cross P.val P.property]
    unfold dot
    apply Finset.sum_congr rfl
    intro j _
    by_cases h : eventMatches ι 1048575 places keys P.val j <;>
      simp [raw,has,indicator,h]
  exact ⟨⟨J,inferInstance,inferInstance,raw,c,μ,lower,di,bool,cu,gap,self,pair,cr,receipts⟩⟩

end ProximityPrize.SubmissionBinaryLower.B6407PrefixProfile

end Merged_PrefixProfileKeys6407

-- merged module PrefixProfileBlocks6407
section Merged_PrefixProfileBlocks6407
set_option Elab.async false

namespace ProximityPrize.SubmissionBinaryLower.B6407PrefixProfile

open Polynomial ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open B6407Prefix B6407SphericalTensor
open B6407HardScalarResidual (fits)
open scoped Classical BigOperators
set_option autoImplicit false
set_option maxHeartbeats 2600000
set_option maxRecDepth 5500
set_option Elab.async false
local notation "K" => BinaryIRSProfile.Field
local notation "I" => BinaryIRSProfile.Index

variable {L V : Type} [Field L] [CharP L 2] [Fintype V]

private theorem section_key (ι : K→+*L) (P : K[X]) (x : Option L) (k : List L) :
    (match x with
      | none => keyMatches k (reflect 1048575 (P.map ι))
      | some x => keyMatches k (taylor x (P.map ι))) ↔
        keyMatches k (chartSection ι P x) := by
  cases x <;> rfl

/-- One spatial place after adjusting its original, wrong-ordinate and
tangent indicators. The adjustment changes every witness cross term by
the same constant. -/
structure CenterBlock (S : Finset (K[X])) (sectionAt : K[X] → L[X])
    (order : Option (Fin 4)) (spent : ℕ) (rawOrd fit : K[X] → ℕ) where
  keys : Finset (List L)
  center : keys→ℝ
  shift : ℝ
  magnitude : ∀ i,|center i|≤2
  positive : ∀ i : keys,0 < i.val.length
  cross : ∀ P∈S,
    (∑ j : keys,if keyMatches j.val (sectionAt P) then center j else 0)=
      t*rawOrd P+(p-3*t)*fit P+shift
  energy : ∀ b,(∑ i : keys,(center i)^2)-2*shift+multiplier b*keys.card≤
    (t^2+multiplier b)*spent+order.elim 0 (fun j => siteCenterBudget j b)
  dimension : keys.card≤spent+(if order.isSome then 6 else 0)

/-- Reduce the full incidence realization to local chart receipts with
the exact linear and quadratic costs. -/
theorem center_from_blocks (ι : K→+*L) (u : I→K) (S : Finset (K[X])) (v : Counts)
    (pd : ∀ P∈S,P.natDegree≤1048575)
    (fitHi : ∀ P∈S,(fits u P).card≤1482749)
    (mass : v.n0+v.n1+v.n2+v.n3=2097152) (lo : 5242874≤v.W) (hi : v.W≤5872020)
    (whereAt : V↪Option L) (orders : V→Option (Fin 4))
    (spent : V→ℕ) (ord fit : V→K[X] → ℕ)
    (B : ∀ s, CenterBlock S (fun P => chartSection ι P (whereAt s)) (orders s) (spent s) (ord s) (fit s))
    (origin : I↪((s : V) × (B s).keys))
    (originEq : ∀ i,whereAt (origin i).1=some (ι (BinaryIRSProfile.domain i)) ∧
      (origin i).2.val=[ι (u i)])
    (originPos : ∀ i,0<(B (origin i).1).center (origin i).2)
    (ss : (∑ s,spent s)≤9*v.W-25*1048575+5)
    (dimA : (∑ s,if (orders s).isSome then (1:ℕ) else 0)=2097152)
    (moment : ∀ b : Bool,
      (∑ s,(orders s).elim 0 (fun j => siteCenterBudget j b)) =
        siteCenterBudget 0 b*v.n0+siteCenterBudget 1 b*v.n1+
          siteCenterBudget 2 b*v.n2+siteCenterBudget 3 b*v.n3)
    (earned : ∀ P∈S,(∑ s,ord s P)=v.W-1048575+1)
    (fitSum : ∀ P∈S,(∑ s,fit s P)=(fits u P).card) :
    Nonempty (CenterReceipt u S v) := by
  classical
  let J := (s : V) × (B s).keys
  let places (j : J) := whereAt j.1
  let keys (j : J) := j.2.val
  let c (j : J) := (B j.1).center j.2
  let sumShift := ∑ s,(B s).shift
  let H : ℝ := (v.W:ℝ)-1048575+1
  let μ : ℝ := t*H+(p-3*t)*1482269+sumShift
  have unique : Function.Injective (fun j : J => (places j,keys j)) := by
    rintro ⟨s,i⟩ ⟨q,j⟩ e
    have eq : s=q := whereAt.injective (congrArg Prod.fst e)
    subst q
    exact congrArg (Sigma.mk s) (Subtype.ext (congrArg Prod.snd e))
  have dim_eq : Fintype.card J=∑ s,(B s).keys.card := by
    rw [Fintype.card_sigma]
    simp
  have dim : Fintype.card J≤100000000 := by
    rw [dim_eq]
    have e := Finset.sum_le_sum (fun s (_ : s∈Finset.univ) => (B s).dimension)
    rw [Finset.sum_add_distrib] at e
    have n : (∑ s,if (orders s).isSome then 6 else 0) = 6*2097152 := by
      rw [←dimA,Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro s _
      split <;> simp
    rw [n] at e
    omega
  have cross (P : K[X]) (hP : P∈S) :
      (∑ j : J,if eventMatches ι 1048575 places keys P j then c j else 0) =
        μ+(p-3*t)*(((fits u P).card:ℝ)-1482269) := by
    rw [Fintype.sum_sigma]
    have e (s : V) : (∑ j : (B s).keys,
        if eventMatches ι 1048575 places keys P ⟨s,j⟩ then c ⟨s,j⟩ else 0)=
          t*ord s P+(p-3*t)*fit s P+(B s).shift := by
      have q := (B s).cross P hP
      convert q using 1
      apply Finset.sum_congr rfl
      intro j _
      have k : eventMatches ι 1048575 places keys P ⟨s,j⟩ ↔
          keyMatches j.val (chartSection ι P (whereAt s)) := by
        unfold eventMatches places keys
        exact section_key ι P (whereAt s) j.val
      simp only [k,c]
    simp_rw [e,Finset.sum_add_distrib,←Finset.mul_sum]
    have r : (∑ s,(ord s P:ℝ))=H := by
      rw [←Nat.cast_sum,earned P hP]
      unfold H
      rw [Nat.cast_add,Nat.cast_sub (show 1048575≤v.W by omega),Nat.cast_one]
      norm_num
    have q : (∑ s,(fit s P:ℝ))=(fits u P).card := by rw [←Nat.cast_sum,fitSum P hP]
    rw [r,q]
    unfold μ sumShift
    ring
  apply center_from_keys ι u S v pd fitHi places keys origin unique
    (fun j => (B j.1).positive j.2) originEq c μ
    (fun j => (B j.1).magnitude j.2) originPos dim cross
  intro b
  have bd (s : V) := (B s).energy b
  have sum := Finset.sum_le_sum (fun s (_ : s∈Finset.univ) => bd s)
  simp only [Finset.sum_add_distrib,Finset.sum_sub_distrib,←Finset.mul_sum,moment] at sum
  have fee : (∑ s,(spent s:ℝ))≤9*(v.W:ℝ)-25*1048575+5 := by
    have h : 25*1048575≤9*v.W := by omega
    rw [←Nat.cast_sum]
    exact (by exact_mod_cast ss : (↑(∑ s,spent s):ℝ)≤↑(9*v.W-25*1048575+5)).trans_eq
      (by push_cast [Nat.cast_sub h]; ring)
  have non : 0≤t^2+multiplier b :=
    add_nonneg (sq_nonneg _) (by cases b <;> norm_num [multiplier])
  have sp := mul_le_mul_of_nonneg_left fee non
  rw [←center_site_sum v.n0 v.n1 v.n2 v.n3 v.W mass b]
  have eq : dot c c=∑ s,∑ j : (B s).keys,((B s).center j)^2 := by
    unfold dot
    rw [Fintype.sum_sigma]
    simp [c,pow_two]
  rw [eq,dim_eq,Nat.cast_sum]
  unfold μ H sumShift
  linarith only [sum,sp]

end ProximityPrize.SubmissionBinaryLower.B6407PrefixProfile

end Merged_PrefixProfileBlocks6407

-- merged module PrefixBlockWeights6407
section Merged_PrefixBlockWeights6407
set_option Elab.async false

namespace ProximityPrize.SubmissionBinaryLower.B6407PrefixProfile

open Polynomial ProximityPrize.Benchmark
open B6407Prefix B6407SphericalTensor
open scoped Classical BigOperators
set_option autoImplicit false
set_option maxHeartbeats 2000000
set_option Elab.async false
local notation "K" => BinaryIRSProfile.Field

section Generic
variable {J : Type*} [Fintype J] [DecidableEq J]

noncomputable def baseCenter (w : J→ℕ) (orig : Option J) (k : J) : ℝ :=
  t*(w k:ℝ)+if orig=some k then p-3*t else 0

theorem base_center_cross (w : J→ℕ) (orig : Option J) (hit : J→Prop) [DecidablePred hit] :
    (∑ j,if hit j then baseCenter w orig j else 0)=
      t*(∑ j,if hit j then (w j:ℝ) else 0)+(p-3*t)*
        (orig.elim 0 (fun i => if hit i then 1 else 0)) := by
  have e (j : J) : (if hit j then baseCenter w orig j else 0)=
      t*(if hit j then (w j:ℝ) else 0)+(if orig=some j ∧ hit j then p-3*t else 0) := by
    unfold baseCenter
    split_ifs <;> simp_all
  simp_rw [e,Finset.sum_add_distrib,←Finset.mul_sum]
  congr 1
  cases orig with
  | none => simp
  | some i =>
    simp only [Option.some.injEq,Option.elim]
    rw [Finset.sum_eq_single i]
    · by_cases h : hit i <;> simp [h]
    · intro j _ nej
      simp [Ne.symm nej]
    · simp

theorem no_origin_center_norm (w : J→ℕ) :
    dot (baseCenter w none) (baseCenter w none)=t^2*(∑ j,(w j:ℝ)^2) := by
  unfold dot
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  simp [baseCenter]
  ring

theorem origin_center_norm (w : J→ℕ) (o : J) :
    dot (baseCenter w (some o)) (baseCenter w (some o))=
       (p+t*((w o:ℝ)-3))^2+t^2*(∑ j∈Finset.univ.erase o,(w j:ℝ)^2) := by
  unfold dot
  rw [←Finset.sum_erase_add Finset.univ _ (Finset.mem_univ o),Finset.mul_sum]
  rw [add_comm]
  congr 1
  · simp [baseCenter]
    ring
  · apply Finset.sum_congr rfl
    intro j hj
    have ne : o≠j := Ne.symm (Finset.mem_erase.mp hj).1
    simp [baseCenter,ne]
    ring

theorem center_magnitude_subadd (c a : J→ℝ) (γ : ℝ)
    (bc : ∀ j,|c j|≤1) (dir : ∀ j,|a j|≤1) (shift : |γ|≤1) :
    ∀ j,|c j+γ*a j|≤2 := by
  intro j
  have h := abs_add_le (c j) (γ*a j)
  rw [abs_mul] at h
  have r := mul_le_mul shift (dir j) (abs_nonneg _) (by norm_num : (0:ℝ)≤1)
  linarith [bc j]

end Generic

section Weights
variable {L : Type} [Field L] [CharP L 2]

/-- Convert a single weighted Taylor chart, with an optional center
adjustment, to the local block consumed by the global assembly. -/
theorem weighted_block (S : Finset (K[X])) (sec : K[X] → L[X]) (ord : Option (Fin 4))
    (cost : ℕ) (evalOrd fit : K[X] → ℕ)
    (keys : Finset (List L)) (w : keys→ℕ) (orig : Option keys)
    (nonempty : ∀ j : keys,0<j.val.length)
    (weightRule : ∀ P∈S,(∑ j : keys,if keyMatches j.val (sec P) then w j else 0)=evalOrd P)
    (fitRule : ∀ P∈S,orig.elim 0 (fun j => if keyMatches j.val (sec P) then (1:ℝ) else 0)=fit P)
    (c : keys→ℝ) (shift : ℝ)
    (adj : ∀ P∈S,(∑ j : keys,if keyMatches j.val (sec P) then c j else 0)=
      (∑ j : keys,if keyMatches j.val (sec P) then baseCenter w orig j else 0)+shift)
    (norm : ∀ j,|c j|≤2)
    (budget : ∀ b,dot c c-2*shift+multiplier b*keys.card≤
      (t^2+multiplier b)*cost+ord.elim 0 (fun j => siteCenterBudget j b))
    (dimension : keys.card≤cost+(if ord.isSome then 6 else 0)) :
    ∃ blk : CenterBlock S sec ord cost evalOrd fit,
      ∃ same : blk.keys=keys, ∀ j : keys,blk.center (same.symm ▸ j)=c j := by
  classical
  let B : CenterBlock S sec ord cost evalOrd fit := {
    keys := keys
    center := c
    shift := shift
    magnitude := norm
    positive := nonempty
    cross := fun P pP => by
      have ew := congrArg (fun n : ℕ => (n:ℝ)) (weightRule P pP)
      push_cast at ew
      rw [adj P pP,base_center_cross,fitRule P pP,ew]
    energy := fun b => by simpa only [dot,pow_two] using budget b
    dimension := dimension
  }
  exact ⟨B,rfl,fun _ => rfl⟩

end Weights

end ProximityPrize.SubmissionBinaryLower.B6407PrefixProfile

end Merged_PrefixBlockWeights6407

-- merged module PrefixPlainBlocks6407
section Merged_PrefixPlainBlocks6407
set_option Elab.async false

namespace ProximityPrize.SubmissionBinaryLower.B6407PrefixProfile

open Polynomial ProximityPrize.Benchmark
open B6407Prefix B6407SphericalTensor
open scoped Classical BigOperators
set_option autoImplicit false
set_option maxHeartbeats 2800000
set_option Elab.async false
local notation "K" => BinaryIRSProfile.Field

variable {L : Type} [Field L] [CharP L 2]

theorem no_origin_block (S : Finset (K[X])) (sec : K[X] → L[X])
    (spent : ℕ) (rawOrd : K[X] → ℕ)
    (keys : Finset (List L)) (w : keys→ℕ)
    (wpos : ∀ j,1≤w j) (wcap : ∀ j,w j≤5)
    (positive : ∀ j : keys,0 < j.val.length)
    (weightRule : ∀ P∈S,(∑ j : keys,if keyMatches j.val (sec P) then w j else 0)=rawOrd P)
    (cost : (∑ j : keys,(w j)^2)≤spent) :
    ∃ blk : CenterBlock S sec none spent rawOrd (fun _ => 0),blk.keys=keys := by
  classical
  have size : keys.card≤spent := by
    have a := Finset.sum_le_sum (fun j (_ : j∈Finset.univ) =>
      show 1≤w j^2 by have := wpos j; nlinarith)
    exact (by simpa only [Finset.sum_const,Finset.card_univ,nsmul_eq_mul,mul_one,
      Fintype.card_coe,Nat.cast_id] using a : keys.card≤∑ j : keys,w j^2).trans cost
  have c (j : keys) : |baseCenter w none j|≤2 := by
    have a : (w j:ℝ)≤5 := by exact_mod_cast wcap j
    have z : (0:ℝ)≤w j := Nat.cast_nonneg _
    norm_num [baseCenter,t]
    linarith only [a]
  have bd b : dot (baseCenter w none) (baseCenter w none)-2*0+multiplier b*keys.card≤
      (t^2+multiplier b)*spent+0 := by
    rw [no_origin_center_norm]
    have z : (∑ j : keys,(w j:ℝ)^2)≤spent := by exact_mod_cast cost
    have y : (keys.card:ℝ)≤spent := by exact_mod_cast size
    have nn : 0≤multiplier b := by cases b <;> norm_num [multiplier]
    have t1 := mul_le_mul_of_nonneg_left z (sq_nonneg t)
    have t2 := mul_le_mul_of_nonneg_left y nn
    linarith
  obtain ⟨B,e,_⟩ := weighted_block S sec none spent rawOrd (fun _ => 0)
    keys w none positive weightRule (by simp) (baseCenter w none) 0 (by simp) c bd (by simpa using size)
  exact ⟨B,e⟩

private theorem single_center_change {J : Type*} [Fintype J] [DecidableEq J] (o : J)
    (c : J→ℝ) (new : ℝ) :
    dot (fun i => if i=o then new else c i) (fun i => if i=o then new else c i)=
      dot c c+new^2-(c o)^2 := by
  unfold dot
  rw [←Finset.sum_erase_add Finset.univ (fun i => (if i=o then new else c i)*
    (if i=o then new else c i)) (Finset.mem_univ o),
    ←Finset.sum_erase_add Finset.univ (fun i => c i*c i) (Finset.mem_univ o)]
  have e : (∑ i∈Finset.univ.erase o,(if i=o then new else c i)*(if i=o then new else c i))=
      ∑ i∈Finset.univ.erase o,c i*c i := by
    apply Finset.sum_congr rfl
    intro j hj
    rw [if_neg (Finset.mem_erase.mp hj).1]
  rw [e]
  simp [pow_two]
  ring

/-- Normal blocks use the raw weights. At a forced order-three point the
received key is centered at one, with no change elsewhere. -/
theorem plain_origin_block (S : Finset (K[X])) (sec : K[X] → L[X])
    (j : Fin 4) (cost : ℕ) (evalOrd fit : K[X] → ℕ)
    (keys : Finset (List L)) (origin : keys) (w : keys→ℕ)
    (origW : w origin=orderWeight j)
    (wpos : ∀ i : keys,i≠origin → 1≤w i) (wcap : ∀ i,w i≤5)
    (positive : ∀ i : keys,0 < i.val.length)
    (weightRule : ∀ P∈S,(∑ i : keys,if keyMatches i.val (sec P) then w i else 0)=evalOrd P)
    (fitRule : ∀ P∈S,(if keyMatches origin.val (sec P) then (1:ℝ) else 0)=fit P)
    (forced : j=3 → ∀ P∈S,keyMatches origin.val (sec P))
    (budget : (∑ i∈Finset.univ.erase origin,(w i)^2)+orderDebit j≤cost) :
    ∃ blk : CenterBlock S sec (some j) cost evalOrd fit,
      ∃ same : blk.keys=keys,0<blk.center (same.symm ▸ origin) := by
  classical
  let base := baseCenter w (some origin)
  let adj := if j=3 then (1:ℝ) else base origin
  let c (i : keys) := if i=origin then adj else base i
  let added := adj-base origin
  have bOrig : base origin = p+t*((orderWeight j:ℝ)-3) := by
    simp [base,baseCenter,origW]
    ring
  have bp : 0<base origin := by rw [bOrig]; fin_cases j <;> norm_num [orderWeight,p,t]
  have bu : base origin≤1 := by rw [bOrig]; fin_cases j <;> norm_num [orderWeight,p,t]
  have ap : 0<adj := by unfold adj; split <;> linarith
  have au : adj≤1 := by unfold adj; split <;> linarith
  have other (i : keys) (not : i≠origin) : 0≤base i ∧ base i≤1 := by
    have wi : (w i:ℝ)≤5 := by exact_mod_cast wcap i
    simp only [base,baseCenter,Option.some.injEq,if_neg (Ne.symm not),add_zero]
    constructor
    · exact mul_nonneg (by norm_num [t]) (Nat.cast_nonneg _)
    · norm_num [t]
      linarith only [wi]
  have cn (i : keys) : |c i|≤2 := by
    by_cases h : i=origin
    · unfold c
      rw [if_pos h,abs_of_nonneg ap.le]
      linarith
    · unfold c
      rw [if_neg h,abs_of_nonneg (other i h).1]
      linarith [(other i h).2]
  have nonzero : 0<keys.card := Finset.card_pos.mpr ⟨origin.val,origin.property⟩
  have cd : keys.card≤cost+1 := by
    have h := Finset.sum_le_sum (s:=Finset.univ.erase origin) (fun i hi =>
      show (1:ℕ)≤w i^2 by have hh := wpos i (Finset.mem_erase.mp hi).1; nlinarith)
    simp only [Finset.sum_const,Finset.card_erase_of_mem (Finset.mem_univ origin),
      Finset.card_univ,Fintype.card_coe,nsmul_eq_mul,mul_one,Nat.cast_id] at h
    omega
  have moved (P : K[X]) (hP : P∈S) :
      (∑ i : keys,if keyMatches i.val (sec P) then c i else 0) =
       (∑ i : keys,if keyMatches i.val (sec P) then base i else 0)+added := by
    rw [←Finset.sum_erase_add Finset.univ _ (Finset.mem_univ origin),
      ←Finset.sum_erase_add Finset.univ (fun i => if keyMatches i.val (sec P) then base i else 0)
        (Finset.mem_univ origin)]
    have eq : (∑ i∈Finset.univ.erase origin,if keyMatches i.val (sec P) then c i else 0) =
      ∑ i∈Finset.univ.erase origin,if keyMatches i.val (sec P) then base i else 0 := by
      apply Finset.sum_congr rfl
      intro i hi
      simp [c,(Finset.mem_erase.mp hi).1]
    rw [eq]
    by_cases k : j=3
    · simp only [c,if_pos rfl,if_pos (forced k P hP),added]
      ring
    · by_cases h : keyMatches origin.val (sec P) <;> simp [h,added,c,adj,k]
  have cy : dot c c-2*added=dot base base-(if j=3 then (1-p-2*t)^2 else 0) := by
    rw [single_center_change]
    by_cases k : j=3
    · rw [if_pos k]
      have o : base origin=p+2*t := by rw [bOrig,k]; norm_num [orderWeight] <;> ring
      simp [added,adj,k,o]
      ring
    · rw [if_neg k]
      simp [added,adj,k]
  have qs : (∑ i∈Finset.univ.erase origin,(w i:ℝ)^2)+(orderDebit j:ℝ)≤cost := by exact_mod_cast budget
  have ds : (keys.card:ℝ)+(orderDebit j:ℝ)≤cost+1 := by
    have h := Finset.sum_le_sum (s:=Finset.univ.erase origin) (fun i hi =>
      show (1:ℕ)≤w i^2 by have hh := wpos i (Finset.mem_erase.mp hi).1; nlinarith)
    simp only [Finset.sum_const,Finset.card_erase_of_mem (Finset.mem_univ origin),
      Finset.card_univ,Fintype.card_coe,nsmul_eq_mul,mul_one,Nat.cast_id] at h
    exact_mod_cast (show keys.card+orderDebit j≤cost+1 by omega)
  have est b : dot c c-2*added+multiplier b*keys.card≤
      (t^2+multiplier b)*cost+siteCenterBudget j b := by
    rw [cy,origin_center_norm,origW]
    unfold siteCenterBudget
    have nn : 0≤multiplier b := by cases b <;> norm_num [multiplier]
    have h := mul_le_mul_of_nonneg_left qs (sq_nonneg t)
    have g := mul_le_mul_of_nonneg_left ds nn
    linarith only [h,g]
  obtain ⟨B,e,h⟩ := weighted_block S sec (some j) cost evalOrd fit keys w (some origin)
    positive weightRule (by simpa using fitRule) c added moved cn (by simpa using est)
    (by exact cd.trans (by simp))
  refine ⟨B,e,?_⟩
  rw [h origin]
  simpa [c] using ap

end ProximityPrize.SubmissionBinaryLower.B6407PrefixProfile

end Merged_PrefixPlainBlocks6407

-- merged module PrefixAdjustedBlock6407
section Merged_PrefixAdjustedBlock6407
set_option Elab.async false

namespace ProximityPrize.SubmissionBinaryLower.B6407PrefixProfile

open Polynomial ProximityPrize.Benchmark
open B6407Prefix B6407SphericalTensor
open scoped Classical BigOperators
set_option autoImplicit false
set_option maxHeartbeats 2600000
set_option Elab.async false
local notation "K" => BinaryIRSProfile.Field

variable {L : Type} [Field L] [CharP L 2]

/-- Shared constructor for the order-one/two tangent edits and the
order-two wrong-ordinate edit. -/
theorem adjusted_origin_block (S : Finset (K[X])) (sec : K[X] → L[X])
    (j : Fin 4) (small : j≠3) (cost : ℕ) (evalOrd fit : K[X] → ℕ)
    (keys : Finset (List L)) (origin : keys) (w : keys→ℕ)
    (origW : w origin=orderWeight j) (wcap : ∀ i,w i≤6)
    (positive : ∀ i : keys,0 < i.val.length)
    (weightRule : ∀ P∈S,(∑ i : keys,if keyMatches i.val (sec P) then w i else 0)=evalOrd P)
    (fitRule : ∀ P∈S,(if keyMatches origin.val (sec P) then (1:ℝ) else 0)=fit P)
    (dir : keys→ℝ) (ν : ℝ)
    (direction : ∀ i,|dir i|≤1)
    (observed : ∀ P∈S,(∑ i : keys,if keyMatches i.val (sec P) then dir i else 0)=ν)
    (dirNorm : 0<dot dir dir)
    (step : |(ν-dot (baseCenter w (some origin)) dir)/dot dir dir|≤1)
    (originPos : 0<baseCenter w (some origin) origin+
      ((ν-dot (baseCenter w (some origin)) dir)/dot dir dir)*dir origin)
    (extraSq extraDim : ℕ)
    (energy : (∑ i∈Finset.univ.erase origin,(w i)^2)+orderDebit j≤cost+extraSq)
    (dimension : keys.card+orderDebit j≤cost+1+extraDim)
    (totalDim : keys.card≤cost+6)
    (gain : ∀ b,t^2*extraSq+multiplier b*extraDim≤
      (ν-dot (baseCenter w (some origin)) dir)^2/dot dir dir) :
    ∃ blk : CenterBlock S sec (some j) cost evalOrd fit,
      ∃ same : blk.keys=keys,0<blk.center (same.symm ▸ origin) := by
  classical
  let base := baseCenter w (some origin)
  let δ := (ν-dot base dir)/dot dir dir
  let c (i : keys) := base i+δ*dir i
  have baseline (i : keys) : |base i|≤1 := by
    by_cases x : i=origin
    · subst i
      simp only [base,baseCenter,if_pos rfl,origW]
      fin_cases j <;> norm_num [orderWeight,p,t]
    · have la : (w i:ℝ)≤6 := by exact_mod_cast wcap i
      have nn : (0:ℝ)≤w i := Nat.cast_nonneg _
      simp only [base,baseCenter,Option.some.injEq,if_neg (Ne.symm x),add_zero]
      rw [abs_of_nonneg (mul_nonneg (by norm_num [t]) nn)]
      norm_num [t]
      linarith only [la]
  have cBound (i : keys) : |c i|≤2 :=
    center_magnitude_subadd base dir δ baseline direction step i
  have actual (P : K[X]) (hP : P∈S) :
      (∑ i : keys,if keyMatches i.val (sec P) then c i else 0)=
        (∑ i : keys,if keyMatches i.val (sec P) then base i else 0)+δ*ν := by
    have eq (i : keys) : (if keyMatches i.val (sec P) then c i else 0)=
        (if keyMatches i.val (sec P) then base i else 0)+
          δ*(if keyMatches i.val (sec P) then dir i else 0) := by
      by_cases h : keyMatches i.val (sec P) <;> simp [c,h]
    simp_rw [eq,Finset.sum_add_distrib,←Finset.mul_sum,observed P hP]
  have eq : dot c c-2*(δ*ν)=dot base base-(ν-dot base dir)^2/dot dir dir := by
    have hs := optimized_center_adjustment base dir 0 ν dirNorm
    dsimp only at hs
    change -(2:ℝ)*(0+δ*ν)+dot c c=-(2:ℝ)*0+dot base base-_ at hs
    linarith only [hs]
  have qs : (∑ i∈Finset.univ.erase origin,(w i:ℝ)^2)+(orderDebit j:ℝ)≤cost+extraSq :=
    by exact_mod_cast energy
  have ds : (keys.card:ℝ)+(orderDebit j:ℝ)≤cost+1+extraDim := by exact_mod_cast dimension
  have bd b : dot c c-2*(δ*ν)+multiplier b*keys.card≤
      (t^2+multiplier b)*cost+siteCenterBudget j b := by
    rw [eq,origin_center_norm,origW]
    unfold siteCenterBudget
    rw [if_neg small]
    have nn : 0≤multiplier b := by cases b <;> norm_num [multiplier]
    have g := mul_le_mul_of_nonneg_left qs (sq_nonneg t)
    have d := mul_le_mul_of_nonneg_left ds nn
    linarith only [g,d,gain b]
  obtain ⟨B,e,witness⟩ := weighted_block S sec (some j) cost evalOrd fit keys w (some origin)
    positive weightRule (by simpa using fitRule) c (δ*ν) actual cBound
    (by simpa using bd) (by simpa using totalDim)
  exact ⟨B,e,(witness origin).symm ▸ originPos⟩

end ProximityPrize.SubmissionBinaryLower.B6407PrefixProfile

end Merged_PrefixAdjustedBlock6407
