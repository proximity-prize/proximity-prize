import ProximityPrize.SubmissionBinaryLower.NativePlaceBeta6407
import ProximityPrize.SubmissionBinaryLower.NativePlaceOddClassify6407
import ProximityPrize.SubmissionBinaryLower.NativePlaceDegree6407
import ProximityPrize.SubmissionBinaryLower.NativePlaceSquareBranch6407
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
