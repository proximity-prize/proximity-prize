import ProximityPrize.SubmissionBinaryLower.NativePlaceOddDegree6407
import ProximityPrize.SubmissionBinaryLower.P0Profile6407
import ProximityPrize.SubmissionBinaryLower.GroupOfNativePlaceSquareBranch6407
import ProximityPrize.SubmissionBinaryLower.NativePlaceNormalize6407
import ProximityPrize.SubmissionBinaryLower.GroupOfNativePlaceBetaSource6407
import ProximityPrize.SubmissionBinaryLower.GroupOfNativePlaceBeta6407
import ProximityPrize.SubmissionBinaryLower.GroupOfNativePlaceBetaNormal6407

-- Source unit NativePlaceOddGlobal6407.lean
section UnitOfNativePlaceOddGlobal6407
set_option Elab.async false

namespace ProximityPrize.SubmissionBinaryLower.B6407NativePlace

open Polynomial B6407Table4Common B6407Table4Common.KerD45Data B6407P0Profile B6407ExteriorNative
open B6407ScaledShearPullback B6401Params
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open scoped Classical BigOperators

set_option autoImplicit false
set_option maxHeartbeats 1700000
set_option maxRecDepth 5000

local notation "K" => BinaryIRSProfile.Field
local notation "L" => AlgebraicClosure K
local notation "I" => BinaryIRSProfile.Index
local notation "ι" => (algebraMap K L)



end ProximityPrize.SubmissionBinaryLower.B6407NativePlace
end UnitOfNativePlaceOddGlobal6407

-- Source unit NativePlaceOddExterior6407.lean
section UnitOfNativePlaceOddExterior6407
set_option Elab.async false

namespace ProximityPrize.SubmissionBinaryLower.B6407NativePlace

open Polynomial B6407Table4Common B6407Table4Common.KerD45Data B6407ExteriorNative
open B6407ExteriorHasse B6407TerminalResultant B6401Params
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open scoped Classical

set_option autoImplicit false
set_option maxRecDepth 5200
set_option maxHeartbeats 2300000

local notation (priority := high) "X" => Polynomial.X
local notation "K" => BinaryIRSProfile.Field
local notation "L" => AlgebraicClosure K
local notation "I" => BinaryIRSProfile.Index
local notation "E" => FractionRing K[X]
local notation "F" => FractionRing L[X]
local notation "embedK" => (algebraMap K L)
local notation "J" => (algebraMap L[X] F)



end ProximityPrize.SubmissionBinaryLower.B6407NativePlace
end UnitOfNativePlaceOddExterior6407

-- Source unit NativePlaceOddClassify6407.lean
section UnitOfNativePlaceOddClassify6407
set_option Elab.async false

namespace ProximityPrize.SubmissionBinaryLower.B6407NativePlace

open Polynomial B6407Table4Common B6407Table4Common.KerD45Data B6407HighThreeProfile
open B6407OrderOneProfile B6407TerminalResultant B6407P0Profile B6407ScaledShearPullback
open B6401ContactKerD
open B6401Params ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open scoped Classical BigOperators

set_option autoImplicit false
set_option maxHeartbeats 2200000
set_option maxRecDepth 5200

local notation (priority := high) "X" => Polynomial.X
local notation "K" => BinaryIRSProfile.Field
local notation "I" => BinaryIRSProfile.Index




theorem slope_fibre_zero_iff_of_positive {D : KerD45Data} (i : I) (pos : 1≤ D.k i) (small : D.k i≤4) :
    let x := BinaryIRSProfile.domain i
    D.f1.map (evalRingHom x)=0 ↔ (D.gj 2).eval x=0 ∧ (D.gj 1).eval x=0 := by
  dsimp only
  let x := BinaryIRSProfile.domain i
  let y := D.y i
  have coeff2 : (D.f1.map (evalRingHom x)).coeff 2=(D.gj 1).eval x := by
    rw [coeff_map,D.f1_eq_sum,Fin.sum_univ_three]
    norm_num [coeff_add,coeff_C_mul_X_pow]
  have coeff4 : (D.f1.map (evalRingHom x)).coeff 4=(D.gj 2).eval x := by
    rw [coeff_map,D.f1_eq_sum,Fin.sum_univ_three]
    norm_num [coeff_add,coeff_C_mul_X_pow]
  constructor
  · intro fz
    rw [fz,coeff_zero] at coeff2 coeff4
    exact ⟨coeff4.symm,coeff2.symm⟩
  · rintro ⟨az,bz⟩
    have dv := native_horizontal_slope_contact_flat_lift (D := D) i small (C y)
      (by change (X-C x)^8 ∣ C y-C y; rw [sub_self]; exact dvd_zero _)
    have d : X-C x ∣ D.f1.eval (C y) := by
      rw [←pow_one (X-C x)]
      exact (pow_dvd_pow _ (by omega : 1≤2*D.k i-1)).trans dv
    have e := dvd_iff_isRoot.mp d
    change (D.f1.eval (C y)).eval x=0 at e
    have form : D.f1.eval (C y)=D.gj 2*(C y)^4+D.gj 1*(C y)^2+D.gj 0 := by
      rw [D.f1_eq_sum,Fin.sum_univ_three]
      simp [eval_add,eval_mul,eval_C,eval_pow,eval_X]
      ring
    rw [form,eval_add,eval_add,eval_mul,eval_mul,az,bz,zero_mul,zero_mul,zero_add,zero_add] at e
    change (D.gj 0).eval (BinaryIRSProfile.domain i)=0 at e
    rw [D.f1_eq_sum,Fin.sum_univ_three]
    simp [Polynomial.map_add,Polynomial.map_mul,Polynomial.map_pow,Polynomial.map_X,
      Polynomial.map_C,Polynomial.coe_evalRingHom,az,bz,e]




noncomputable def nativeFiniteOneSites (D : KerD45Data) : Finset I :=
  Finset.univ.filter (fun i => D.k i=1 ∧ D.f1.map (evalRingHom (BinaryIRSProfile.domain i))=0)

noncomputable def nativeExceptionalTwoSites (D : KerD45Data) : Finset I :=
  Finset.univ.filter (fun i => D.k i=2 ∧ (D.gj 2).eval (BinaryIRSProfile.domain i)=0)

theorem nativeExceptionalTwoSites_fibre (D : KerD45Data) : nativeExceptionalTwoSites D=
    Finset.univ.filter (fun i => D.k i=2 ∧ D.f1.map (evalRingHom (BinaryIRSProfile.domain i))=0) := by
  ext i
  simp only [nativeExceptionalTwoSites,Finset.mem_filter,Finset.mem_univ,true_and]
  constructor
  · rintro ⟨two,a⟩
    have b := native_middle_root_of_high_site (D := D) i (by omega)
    exact ⟨two,(slope_fibre_zero_iff_of_positive (D := D) i (by omega) (by omega)).mpr ⟨a,b⟩⟩
  · rintro ⟨two,fibre⟩
    exact ⟨two,((slope_fibre_zero_iff_of_positive (D := D) i (by omega) (by omega)).mp fibre).1⟩






end ProximityPrize.SubmissionBinaryLower.B6407NativePlace
end UnitOfNativePlaceOddClassify6407

-- Source unit NativePlaceBetaNativeBudgets6407.lean
section UnitOfNativePlaceBetaNativeBudgets6407
set_option Elab.async false

namespace ProximityPrize.SubmissionBinaryLower.B6407NativePlace

open Polynomial B6407Table4Common B6407Table4Common.KerD45Data B6407ExteriorNative
open B6407HighThreeProfile B6401Params ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open scoped Classical BigOperators

set_option autoImplicit false
set_option maxRecDepth 5200
set_option maxHeartbeats 1900000

local notation "K" => BinaryIRSProfile.Field
local notation "L" => AlgebraicClosure K
local notation "I" => BinaryIRSProfile.Index
local notation "jK" => (algebraMap K L)
local notation (priority := high) "X" => Polynomial.X
local notation "J" => (algebraMap L[X] (FractionRing L[X]))

noncomputable def nativeDomainEmbedding : I ↪ L := ⟨fun i => jK (BinaryIRSProfile.domain i),
  (jK).injective.comp BinaryIRSProfile.domain.injective⟩








/-- Exact geometric source-root partition for the native beta numerator and
its squarefree source. An original source root is exactly an original root
of the numerator, while exterior source roots are disjoint from it. -/
theorem native_beta_source_root_partition {D : KerD45Data} {S : KerD45Syzygy D}
    {p q r : K[X]} (data : NativeFlatBetaData S p q r) :
    let dom := (Finset.univ : Finset I).map nativeDomainEmbedding
    let d := data.d.map jK
    let source := data.source.map jK
    let dr := d.roots.toFinset
    let sr := source.roots.toFinset
    sr.card=data.source.natDegree ∧ sr∩dom=dr∩dom ∧ Disjoint (sr\dom) dr ∧
      (∑ x ∈ dr, d.rootMultiplicity x)=data.d.natDegree := by
  dsimp only
  let dom := (Finset.univ : Finset I).map nativeDomainEmbedding
  let d := data.d.map jK
  let e := data.e.map jK
  let src := data.source.map jK
  let M := Ndom.map jK
  let dr := d.roots.toFinset
  let sr := src.roots.toFinset
  have df : src=M*e^8+d^8 := by
    simpa only [src,M,d,e,Polynomial.map_mul,Polynomial.map_pow,Polynomial.map_add] using
      congrArg (Polynomial.map jK) data.source_form
  have derivative : src.derivative=C (jK (Ndom.coeff 1))*e^8 := by
    simpa only [src,e,Polynomial.map_mul,Polynomial.map_pow,Polynomial.map_C,←derivative_map] using
      congrArg (Polynomial.map jK) data.source_derivative
  have lamN : jK (Ndom.coeff 1)≠0 := (_root_.map_ne_zero jK).mpr locator_structure.2.1
  have dn : d≠0 := (Polynomial.map_ne_zero_iff (jK).injective).mpr data.d_ne
  have en : e≠0 := (Polynomial.map_ne_zero_iff (jK).injective).mpr data.e_ne
  have srcDer : src.derivative≠0 := by rw [derivative]; exact mul_ne_zero (C_ne_zero.mpr lamN) (pow_ne_zero 8 en)
  have srcn : src≠0 := fun z => srcDer (by rw [z,derivative_zero])
  have hsep : src.Separable := (PerfectField.separable_iff_squarefree.mpr data.source_squarefree).map
  have c : sr.card=data.source.natDegree := by
    unfold sr
    rw [Multiset.toFinset_card_of_nodup (nodup_roots hsep),IsAlgClosed.card_roots_eq_natDegree]
    exact natDegree_map_eq_of_injective (jK).injective _
  have roots (x : L) : x∈sr ↔ src.eval x=0 := (Multiset.mem_toFinset.trans (mem_roots srcn))
  have dRoots (x : L) : x∈dr ↔ d.eval x=0 := (Multiset.mem_toFinset.trans (mem_roots dn))
  have inter : sr∩dom=dr∩dom := by
    ext x
    simp only [Finset.mem_inter,roots,dRoots]
    have h (hx : x∈dom) : M.eval x=0 := by
      obtain ⟨i,_,rfl⟩ := Finset.mem_map.mp hx
      change (Ndom.map jK).eval (jK (BinaryIRSProfile.domain i))=0
      rw [eval_map,←map_zero jK,eval₂_at_apply,locator_root]
    constructor <;> rintro ⟨p,inD⟩ <;> refine ⟨?_,inD⟩
    · rw [df,eval_add,eval_mul,eval_pow,eval_pow,h inD,zero_mul,zero_add] at p
      by_contra z
      exact pow_ne_zero 8 z p
    · rw [df,eval_add,eval_mul,eval_pow,eval_pow,h inD,p,zero_mul,zero_pow (by decide : 8≠0),zero_add]
  have apart : Disjoint (sr\dom) dr := by
    apply Finset.disjoint_left.mpr
    intro x hx hd
    obtain ⟨hs,ho⟩ := Finset.mem_sdiff.mp hx
    have out (i : I) : jK (BinaryIRSProfile.domain i)≠x := fun z =>
      ho (Finset.mem_map.mpr ⟨i,Finset.mem_univ _,z⟩)
    have Munit := map_locator_at x out
    have cop : IsCoprime d e := data.coprime.map (mapRingHom jK)
    have localRow := (beta_source_root_classification M d e src (jK (Ndom.coeff 1)) lamN cop df derivative x).1
      ((dRoots x).mp hd)
    exact mul_ne_zero Munit (pow_ne_zero 8 localRow.1) (localRow.2.1.symm.trans ((roots x).mp hs))
  have deg : (∑ x∈dr,d.rootMultiplicity x)=data.d.natDegree := by
    rw [sum_multiplicities_eq_degree d dr Finset.Subset.rfl]
    exact natDegree_map_eq_of_injective (jK).injective _
  exact ⟨c,inter,apart,deg⟩


end ProximityPrize.SubmissionBinaryLower.B6407NativePlace
end UnitOfNativePlaceBetaNativeBudgets6407
